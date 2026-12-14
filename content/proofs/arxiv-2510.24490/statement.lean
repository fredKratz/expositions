import Mathlib

namespace OMA.S_arxiv_2510_24490

open scoped BigOperators

/-- A rectangle is specified by its number of rows and columns. -/
abbrev Rectangle := ℕ × ℕ

abbrev Filling (n : ℕ) (R : Rectangle) := Fin R.1 → Fin R.2 → Fin n

def IsSemistandard {n : ℕ} {R : Rectangle} (T : Filling n R) : Prop :=
  (∀ r c d, c ≤ d → T r c ≤ T r d) ∧
    (∀ r s c, r < s → T r c < T s c)

def rowWord {n : ℕ} {R : Rectangle} (T : Filling n R) : List ℕ :=
  (List.finRange R.1).reverse.flatMap fun r =>
    (List.finRange R.2).map fun c => (T r c).val

/-- Replace the first entry strictly larger than the inserted letter.
The replaced entry, if any, is passed to the following row. -/
def bump (a : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([a], none)
  | b :: row =>
      if a < b then (a :: row, some b)
      else
        let (newRow, next) := bump a row
        (b :: newRow, next)

def rowInsert : ℕ → List (List ℕ) → List (List ℕ)
  | a, [] => [[a]]
  | a, row :: rows =>
      let (newRow, next) := bump a row
      newRow :: (match next with
        | none => rows
        | some b => rowInsert b rows)

def localCharge (height : ℕ) (u v : List ℕ) : ℕ :=
  ((((u ++ v).foldl (fun rows a => rowInsert a rows) []).drop height).map
    List.length).sum

def semichargeFrom : ℕ → List (Rectangle × List ℕ) → ℕ
  | i, a :: b :: rest =>
      (if a.1 = b.1 then i * localCharge a.1.1 a.2 b.2 else 0) +
        semichargeFrom (i + 1) (b :: rest)
  | _, _ => 0

abbrev TensorFilling (n : ℕ) (R : List Rectangle) :=
  (j : Fin R.length) → Filling n (R.get j)

def tensorWords {n : ℕ} {R : List Rectangle} (T : TensorFilling n R) :
    List (Rectangle × List ℕ) :=
  (List.finRange R.length).map fun j => (R.get j, rowWord (T j))

/-- The fundamental quasisymmetric polynomial using the ordinary descents.
Letters and variable indices are numbered from zero. -/
noncomputable def fundamental (n : ℕ) {v : ℕ} (word : List ℕ)
    (x : Fin v → ℂ) : ℂ := by
  classical
  exact ∑ f : Fin n → Fin v,
    if Monotone f ∧
      (∀ i j : Fin n, j.val = i.val + 1 →
        word.idxOf j.val < word.idxOf i.val → f i < f j)
    then ∏ i : Fin n, x (f i)
    else 0

/-- For grouped shapes, Theorem 4.1 and Lemma 4.5 identify the charge
component by the residue of the semicharge. The weight-zero vertices
are the semistandard tensor fillings with each letter used once. -/
noncomputable def componentCharacter {v : ℕ} (R : List Rectangle)
    (d residue : ℕ) (x : Fin v → ℂ) : ℂ := by
  classical
  let n := (R.map fun S => S.1 * S.2).sum
  exact ∑ T : TensorFilling n R,
    let words := tensorWords T
    let word := words.flatMap Prod.snd
    if (∀ j : Fin R.length, IsSemistandard (T j)) ∧ word.Nodup ∧
      semichargeFrom 1 words % d = residue
    then fundamental n word x
    else 0

noncomputable def rectangularSchur {v : ℕ} (R : Rectangle) (x : Fin v → ℂ) : ℂ := by
  classical
  exact ∑ T : Filling v R,
    if IsSemistandard T then ∏ r : Fin R.1, ∏ c : Fin R.2, x (T r c) else 0

def groupedShapes {k : ℕ} (R : Fin k → Rectangle) (m : Fin k → ℕ) :
    List Rectangle :=
  (List.finRange k).flatMap fun j => List.replicate (m j) (R j)

def multiplicityGcd {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ((List.finRange k).map m).foldl Nat.gcd 0

/-- The cyclic isotypic projection of Section 2.4. Rotation by j positions
has gcd(d,j) cycles, each of length d / gcd(d,j), so each cycle evaluates
the Schur product at that power of the variables. -/
noncomputable def cyclicPlethysm {k v : ℕ} (R : Fin k → Rectangle)
    (m : Fin k → ℕ) (d residue : ℕ) (x : Fin v → ℂ) : ℂ :=
  (∑ j ∈ Finset.range d,
    let cycles := Nat.gcd d j
    let cycleLength := d / cycles
    let phase := Complex.exp
      (-(2 * (Real.pi : ℂ) * Complex.I) * ((residue * j : ℕ) : ℂ) / (d : ℂ))
    phase * (∏ a : Fin k,
      rectangularSchur (R a) (fun b => x b ^ cycleLength) ^ (m a / d)) ^ cycles) / (d : ℂ)

/-- Conjecture 5.2 of *Kirillov–Reshetikhin Dual Equivalence Graphs*
(https://arxiv.org/abs/2510.24490v2), evaluated on every finite alphabet.
Grouping equal rectangles is allowed by the combinatorial R-matrices
used in Section 4, which preserve the ordinary descents and charge.
The plethysm is written via the cyclic character projection. -/
theorem main :
    ∀ k : ℕ, 0 < k → ∀ (R : Fin k → Rectangle) (m : Fin k → ℕ),
      Function.Injective R → (∀ j, 0 < (R j).1 ∧ 0 < (R j).2 ∧ 0 < m j) →
      ∀ residue < multiplicityGcd m, ∀ (v : ℕ) (x : Fin v → ℂ),
        componentCharacter (groupedShapes R m) (multiplicityGcd m) residue x =
          cyclicPlethysm R m (multiplicityGcd m) residue x := by
  sorry

end OMA.S_arxiv_2510_24490
