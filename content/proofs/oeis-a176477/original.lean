import OMAStatements.S_oeis_a176477
import Mathlib


/-!
  Sun's conjectures for OEIS A176477.
  The even-index sum formula was used in the prior Epoch Research proof of the recurrence clauses
  (LeanOpenProblems-results, commit fd09021e79869476ef83cda231312f1a2a89c8d7). Its derivation here uses
  Sun's two-step recurrence and a directly generated telescoping certificate. The denominator proof
  uses the classical limit of Andrews' multiseries transformation, as stated in Vyas and Fatawat,
  Eq. (1.2), through the finite Pfaff–Saalschütz and Bailey identities. The floor data come from the
  displayed specialization of Andrews' formula. The supercongruence uses Dougall's terminating
  evaluation (DLMF 16.4.10), a fourth-root deformation and harmonic-sum cancellations.
  Sources: https://oeis.org/A176477, https://arxiv.org/abs/0911.5665,
  https://real.mtak.hu/153562/1/3427.pdf, https://dlmf.nist.gov/16.4.E10
  Prior run: https://github.com/epoch-research/LeanOpenProblems-results/tree/fd09021e79869476ef83cda231312f1a2a89c8d7/runs/oeis-open-lite-gpt6astra-37ly1phzfwj2ech4/oeis_a176477_conjecture
  -/

namespace A176477.FloorCertificate

open Finset

/-- A constant term followed by coefficients of q, x, y, z and the scaled floors. -/
abbrev Form := ℕ → ℤ

def coordinate (i : ℕ) : Form := fun j => if j = i then 1 else 0

def evaluate (size : ℕ) (values : ℕ → ℤ) (form : Form) : ℤ :=
  ∑ i ∈ range size, form i * values i

theorem evaluate_coordinate (size i : ℕ) (hi : i < size) (values : ℕ → ℤ) :
    evaluate size values (coordinate i) = values i := by
  unfold evaluate coordinate
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · intro h
    exact (h (mem_range.mpr hi)).elim

@[simp] theorem evaluate_add (size : ℕ) (values : ℕ → ℤ) (f g : Form) :
    evaluate size values (f + g) = evaluate size values f + evaluate size values g := by
  simp only [evaluate, Pi.add_apply, add_mul, sum_add_distrib]

@[simp] theorem evaluate_sub (size : ℕ) (values : ℕ → ℤ) (f g : Form) :
    evaluate size values (f - g) = evaluate size values f - evaluate size values g := by
  simp only [evaluate, Pi.sub_apply, sub_mul, sum_sub_distrib]

@[simp] theorem evaluate_neg (size : ℕ) (values : ℕ → ℤ) (f : Form) :
    evaluate size values (-f) = -evaluate size values f := by
  simp only [evaluate, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem evaluate_smul (size : ℕ) (values : ℕ → ℤ) (c : ℤ) (f : Form) :
    evaluate size values (c • f) = c * evaluate size values f := by
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem evaluate_zero (size : ℕ) (values : ℕ → ℤ) : evaluate size values 0 = 0 := by
  simp [evaluate]

inductive CaseTree where
  | leaf (entries : List ℕ)
  | branch (index : ℕ) (threshold : ℤ) (left right : CaseTree)

private def decodeWords : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count + 1, bits => bits % 4096 :: decodeWords count (bits / 4096)

/-- Each natural number contains the given count of 12-bit words, low words first. -/
def decodeChunks (chunks : List (ℕ × ℕ)) : List ℕ :=
  chunks.flatMap (fun (count, bits) => decodeWords count bits)

/-- Leaves store a length and weighted row addresses. A nonzero header
specifies a floor index and threshold, followed by its two subtrees. -/
def readTree : ℕ → List ℕ → CaseTree × List ℕ
  | 0, words => (.leaf [], words)
  | _ + 1, [] => (.leaf [], [])
  | _ + 1, [0] => (.leaf [], [])
  | _ + 1, 0 :: count :: words => (.leaf (words.take count), words.drop count)
  | fuel + 1, header :: words =>
      let (left, middle) := readTree fuel words
      let (right, stop) := readTree fuel middle
      (.branch ((header - 1) / 16) (((header - 1) % 16 : ℕ) - (3 : ℤ)) left right, stop)

def treeFromChunks (chunks : List (ℕ × ℕ)) : CaseTree :=
  (readTree 128 (decodeChunks chunks)).1

def certLeaf (count data : ℕ) : CaseTree := .leaf (decodeWords count data)

def certBranch (header : ℕ) (left right : CaseTree) : CaseTree :=
  .branch ((header - 1) / 16) (((header - 1) % 16 : ℕ) - (3 : ℤ)) left right

def rowAt (rows : Array Form) (i : ℕ) : Form := rows[i]?.getD 0

def combine (rows : Array Form) : List ℕ → Form
  | [] => 0
  | a :: rest => ((a / 128 : ℕ) : ℤ) • rowAt rows (a % 128) + combine rows rest

def leftBound (i : ℕ) (threshold : ℤ) : Form := threshold • coordinate 1 - coordinate (i + 5)
def rightBound (i : ℕ) (threshold : ℤ) : Form := coordinate (i + 5) - (threshold + 1) • coordinate 1

def check (floors : ℕ) (rows : Array Form) : CaseTree → Bool
  | .leaf entries =>
    decide (combine rows entries 0 < 0) &&
      (List.range (floors + 5)).all (fun i => i == 0 || decide (combine rows entries i = 0))
  | .branch i threshold left right =>
    decide (i < floors) && check floors (rows.push (leftBound i threshold)) left &&
      check floors (rows.push (rightBound i threshold)) right

def pathRows (rows : Array Form) (count code : ℕ) : Array Form :=
  (decodeWords count code).foldl (fun rs word =>
    let i := word / 32
    let bound := ((word / 2 % 16 : ℕ) : ℤ) - 3
    rs.push (if word % 2 = 0 then leftBound i bound else rightBound i bound)) rows

theorem check_branch {floors rows i threshold left right} (hi : i < floors)
    (hl : check floors (rows.push (leftBound i threshold)) left = true)
    (hr : check floors (rows.push (rightBound i threshold)) right = true) :
    check floors rows (.branch i threshold left right) = true := by
  simp [check, hi, hl, hr]

def GoodRows (size : ℕ) (values : ℕ → ℤ) (rows : Array Form) : Prop :=
  ∀ i : ℕ, 0 ≤ evaluate size values (rowAt rows i)

theorem good_push {size : ℕ} {values : ℕ → ℤ} {rows : Array Form} {row : Form}
    (h : GoodRows size values rows) (hr : 0 ≤ evaluate size values row) :
    GoodRows size values (rows.push row) := by
  intro i
  by_cases he : i = rows.size
  · subst i
    simpa [rowAt, Array.getElem?_push] using hr
  · simpa [rowAt, Array.getElem?_push, he] using h i

theorem combine_nonneg {size : ℕ} {values : ℕ → ℤ} {rows : Array Form}
    (h : GoodRows size values rows) (entries : List ℕ) : 0 ≤ evaluate size values (combine rows entries) := by
  induction entries with
  | nil => simp [combine]
  | cons a rest ih =>
    rw [combine, evaluate_add, evaluate_smul]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (h _)) ih

def assignment (q x y z : ℤ) (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => q
  | 2 => x
  | 3 => y
  | 4 => z
  | i + 5 => q * v i

theorem sound (floors : ℕ) (q x y z : ℤ) (v : ℕ → ℤ) (hq : 0 ≤ q) (tree : CaseTree)
    (rows : Array Form) (hrows : GoodRows (floors + 5) (assignment q x y z v) rows)
    (hc : check floors rows tree = true) : False := by
  induction tree generalizing rows with
  | leaf entries =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hc
    have hn := combine_nonneg hrows entries
    unfold evaluate at hn
    rw [Finset.sum_eq_single 0] at hn
    · simpa [assignment, not_le.mpr hc.1] using hn
    · intro j hj hne
      simp [(hc.2 j (List.mem_range.mpr (mem_range.mp hj))).resolve_left hne]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  | branch i bound left right ihl ihr =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, hl⟩, hr⟩ := hc
    by_cases h : v i ≤ bound
    · apply ihl _ (good_push hrows ?_) hl
      rw [leftBound, evaluate_sub, evaluate_smul, evaluate_coordinate _ _ (by omega),
        evaluate_coordinate _ _ (by omega)]
      change 0 ≤ bound * q - q * v i
      exact sub_nonneg.mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h hq)
    · apply ihr _ (good_push hrows ?_) hr
      rw [rightBound, evaluate_sub, evaluate_smul, evaluate_coordinate _ _ (by omega),
        evaluate_coordinate _ _ (by omega)]
      change 0 ≤ q * v i - (bound + 1) * q
      exact sub_nonneg.mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (by omega) hq)

structure FloorTerm where
  x : ℤ
  y : ℤ
  z : ℤ
  offset : ℤ
  weight : ℤ
  deriving Inhabited

def affine (term : FloorTerm) (x y z : ℤ) : ℤ := term.x*x + term.y*y + term.z*z + term.offset

def affineRow (term : FloorTerm) : Form :=
  term.x • coordinate 2 + term.y • coordinate 3 + term.z • coordinate 4 + term.offset • coordinate 0

def weightsRow (terms : Array FloorTerm) : Form :=
  ∑ j ∈ range terms.size, (terms[j]?.getD default).weight • coordinate (j + 5)

def baseRow (terms : Array FloorTerm) (i : ℕ) : Form :=
  if i = 0 then coordinate 1 - (2 : ℤ) • coordinate 0 else
  if i = 1 then coordinate 2 else
  if i = 2 then coordinate 1 - coordinate 0 - coordinate 2 else
  if i = 3 then coordinate 3 else
  if i = 4 then coordinate 1 - coordinate 0 - coordinate 3 else
  if i = 5 then coordinate 4 else
  if i = 6 then coordinate 1 - coordinate 0 - coordinate 4 else
  if i = 7 + 2 * terms.size then -coordinate 1 - weightsRow terms else
  let j := (i - 7) / 2
  let f := affineRow (terms[j]?.getD default)
  if (i - 7) % 2 = 0 then f - coordinate (j + 5) else
    coordinate (j + 5) + coordinate 1 - coordinate 0 - f

def baseRows (terms : Array FloorTerm) : Array Form :=
  Array.ofFn (fun i : Fin (8 + 2 * terms.size) => baseRow terms i)

def floorSum (terms : Array FloorTerm) (q x y z : ℤ) : ℤ :=
  ∑ j ∈ range terms.size, (terms[j]?.getD default).weight * (affine (terms[j]?.getD default) x y z / q)

private def evaluateHom (size : ℕ) (values : ℕ → ℤ) : Form →+ ℤ where
  toFun := evaluate size values
  map_zero' := evaluate_zero size values
  map_add' := evaluate_add size values

theorem evaluate_weights (terms : Array FloorTerm) (q x y z : ℤ) (v : ℕ → ℤ) :
    evaluate (terms.size + 5) (assignment q x y z v) (weightsRow terms) =
      q * ∑ j ∈ range terms.size, (terms[j]?.getD default).weight * v j := by
  unfold weightsRow
  change evaluateHom (terms.size + 5) (assignment q x y z v) _ = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change evaluate (terms.size + 5) (assignment q x y z v) _ = _
  rw [evaluate_smul, evaluate_coordinate _ _ (by omega)]
  change (terms[j]?.getD default).weight * (q * v j) = _
  ring

theorem evaluate_affine (term : FloorTerm) (size : ℕ) (hs : 5 ≤ size) (q x y z : ℤ) (v : ℕ → ℤ) :
    evaluate size (assignment q x y z v) (affineRow term) = affine term x y z := by
  simp only [affineRow, evaluate_add, evaluate_smul, evaluate_coordinate size 0 (by omega),
    evaluate_coordinate size 2 (by omega), evaluate_coordinate size 3 (by omega),
    evaluate_coordinate size 4 (by omega), assignment, mul_one, affine]

theorem floor_bounds (q l : ℤ) (hq : 0 < q) : q * (l / q) ≤ l ∧ l ≤ q * (l / q) + q - 1 := by
  have h₁ := Int.emod_nonneg l (ne_of_gt hq)
  have h₂ := Int.emod_lt_of_pos l hq
  have h₃ := Int.emod_add_ediv_mul l q
  constructor <;> nlinarith only [h₁, h₂, h₃]

theorem baseRows_good (terms : Array FloorTerm) (q x y z : ℤ) (hq : 2 ≤ q)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ q - 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ q - 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ q - 1)
    (hbad : floorSum terms q x y z ≤ -1) :
    GoodRows (terms.size + 5) (assignment q x y z (fun j => affine (terms[j]?.getD default) x y z / q))
      (baseRows terms) := by
  intro i
  by_cases hi : i < 8 + 2 * terms.size
  · have he : rowAt (baseRows terms) i = baseRow terms i := by
      have hi' : i < (baseRows terms).size := by simpa [baseRows] using hi
      rw [rowAt, Array.getElem?_eq_getElem hi']
      simp [baseRows]
    rw [he]
    by_cases hfront : i < 7
    · interval_cases i
      · change 0 ≤ evaluate (terms.size + 5) _ (coordinate 1 - (2 : ℤ) • coordinate 0)
        rw [evaluate_sub, evaluate_smul, evaluate_coordinate _ _ (by omega),
          evaluate_coordinate _ _ (by omega)]
        change 0 ≤ q - 2 * 1
        omega
      all_goals
        simp [baseRow, evaluate_sub, evaluate_smul,
          evaluate_coordinate (terms.size + 5) 0 (by omega), evaluate_coordinate (terms.size + 5) 1 (by omega),
          evaluate_coordinate (terms.size + 5) 2 (by omega), evaluate_coordinate (terms.size + 5) 3 (by omega),
          evaluate_coordinate (terms.size + 5) 4 (by omega), assignment, mul_one] <;> omega
    · simp only [baseRow, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1),
        if_neg (by omega : i ≠ 2), if_neg (by omega : i ≠ 3), if_neg (by omega : i ≠ 4),
        if_neg (by omega : i ≠ 5), if_neg (by omega : i ≠ 6)]
      by_cases hlast : i = 7 + 2 * terms.size
      · rw [if_pos hlast, evaluate_sub, evaluate_neg, evaluate_coordinate _ _ (by omega), evaluate_weights]
        have hv := mul_le_mul_of_nonneg_left hbad (show 0 ≤ q by omega)
        change 0 ≤ -q - q * floorSum terms q x y z
        linarith
      · rw [if_neg hlast]
        let j := (i - 7) / 2
        have hj : j < terms.size := by dsimp [j]; omega
        have hb := floor_bounds q (affine (terms[j]?.getD default) x y z) (by omega)
        have ha := evaluate_affine (terms[(i - 7) / 2]?.getD default) (terms.size + 5) (by omega) q x y z
          (fun m => affine (terms[m]?.getD default) x y z / q)
        have hv := evaluate_coordinate (terms.size + 5) ((i - 7) / 2 + 5) (by dsimp [j] at hj; omega)
          (assignment q x y z (fun m => affine (terms[m]?.getD default) x y z / q))
        split <;> simp only [evaluate_sub, evaluate_add, ha, hv,
          evaluate_coordinate (terms.size + 5) 0 (by omega),
          evaluate_coordinate (terms.size + 5) 1 (by omega), assignment]
        · exact sub_nonneg.mpr hb.1
        · exact sub_nonneg.mpr hb.2
  · rw [rowAt, Array.getElem?_eq_none (by simpa [baseRows] using hi), Option.getD_none, evaluate_zero]

theorem certifiedFloors (terms : Array FloorTerm) (tree : CaseTree)
    (hd : check terms.size (baseRows terms) tree = true)
    (q x y z : ℤ) (hq : 2 ≤ q) (hx₀ : 0 ≤ x) (hx₁ : x ≤ q - 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ q - 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ q - 1) : 0 ≤ floorSum terms q x y z := by
  by_contra h
  have hbad : floorSum terms q x y z ≤ -1 := by omega
  have hrows := baseRows_good terms q x y z hq hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hbad
  exact sound terms.size q x y z _ (by omega) tree (baseRows terms) hrows hd

end A176477.FloorCertificate

namespace A176477.FloorCertificate

open Finset

private def radix : ℤ := 16777216

def packed (size : ℕ) (f : Form) : ℤ := evaluate size (fun i => radix ^ i) f

theorem packed_succ (n : ℕ) (f : Form) :
    packed (n + 1) f = f 0 + radix * packed n (fun j => f (j + 1)) := by
  simp only [packed, evaluate, Finset.sum_range_succ', pow_succ', Finset.mul_sum, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem packed_unique (n : ℕ) (f : Form) (c : ℤ) (hc : -8388608 < c ∧ c < 8388608)
    (hb : ∀ j < n, -8388608 < f j ∧ f j < 8388608) (he : packed n f = c) :
    ∀ j < n, f j = if j = 0 then c else 0 := by
  induction n generalizing f c with
  | zero => omega
  | succ n ih =>
    have h0 := hb 0 (by omega)
    rw [packed_succ] at he
    have h' : f 0 = c ∧ packed n (fun j => f (j + 1)) = 0 := by
      unfold radix at he
      omega
    intro j hj
    cases j with
    | zero => simpa using h'.1
    | succ j =>
      have hz := ih (fun k => f (k + 1)) 0 (by decide) (fun k hk => hb (k + 1) (by omega))
        h'.2 j (by omega)
      simpa using hz

theorem packed_add (n : ℕ) (f g : Form) : packed n (f + g) = packed n f + packed n g :=
  evaluate_add _ _ _ _

theorem packed_sub (n : ℕ) (f g : Form) : packed n (f - g) = packed n f - packed n g :=
  evaluate_sub _ _ _ _

theorem packed_neg (n : ℕ) (f : Form) : packed n (-f) = -packed n f := evaluate_neg _ _ _

theorem packed_smul (n : ℕ) (a : ℤ) (f : Form) : packed n (a • f) = a * packed n f :=
  evaluate_smul _ _ _ _

theorem packed_coordinate (n i : ℕ) (h : i < n) : packed n (coordinate i) = radix ^ i :=
  evaluate_coordinate _ _ h _

theorem packed_coordinate_of_ge (n i : ℕ) (h : n ≤ i) : packed n (coordinate i) = 0 := by
  unfold packed evaluate
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp [coordinate, show j ≠ i by omega]

private def digit (n i : ℕ) : ℤ := if i < n then radix ^ i else 0

theorem packed_coordinate_eq (n i : ℕ) : packed n (coordinate i) = digit n i := by
  by_cases h : i < n
  · simp [digit, h, packed_coordinate n i h]
  · simp [digit, h, packed_coordinate_of_ge n i (by omega)]

theorem packed_zero (n : ℕ) : packed n 0 = 0 := evaluate_zero _ _

def fastAffine (n : ℕ) (term : FloorTerm) : ℤ :=
  term.x * digit n 2 + term.y * digit n 3 + term.z * digit n 4 + term.offset * digit n 0

theorem fastAffine_eq (n : ℕ) (term : FloorTerm) :
    fastAffine n term = packed n (affineRow term) := by
  simp only [fastAffine, affineRow, packed_add, packed_smul, packed_coordinate_eq]

def fastWeights (n : ℕ) (terms : Array FloorTerm) : ℤ :=
  ∑ j ∈ range terms.size, (terms[j]?.getD default).weight * digit n (j + 5)

theorem fastWeights_eq (n : ℕ) (terms : Array FloorTerm) :
    fastWeights n terms = packed n (weightsRow terms) := by
  let toInt : Form →+ ℤ := {
    toFun := packed n
    map_zero' := packed_zero n
    map_add' := packed_add n
  }
  unfold fastWeights weightsRow
  change _ = toInt (∑ j ∈ range terms.size, (terms[j]?.getD default).weight • coordinate (j + 5))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change _ = packed n ((terms[j]?.getD default).weight • coordinate (j + 5))
  rw [packed_smul, packed_coordinate_eq]

def fastBaseRow (terms : Array FloorTerm) (i : ℕ) : ℤ :=
  let n := terms.size + 5
  if i = 0 then digit n 1 - 2 * digit n 0 else
  if i = 1 then digit n 2 else
  if i = 2 then digit n 1 - digit n 0 - digit n 2 else
  if i = 3 then digit n 3 else
  if i = 4 then digit n 1 - digit n 0 - digit n 3 else
  if i = 5 then digit n 4 else
  if i = 6 then digit n 1 - digit n 0 - digit n 4 else
  if i = 7 + 2 * terms.size then -digit n 1 - fastWeights n terms else
  let j := (i - 7) / 2
  let f := fastAffine n (terms[j]?.getD default)
  if (i - 7) % 2 = 0 then f - digit n (j + 5) else
    digit n (j + 5) + digit n 1 - digit n 0 - f

theorem fastBaseRow_eq (terms : Array FloorTerm) (i : ℕ) :
    fastBaseRow terms i = packed (terms.size + 5) (baseRow terms i) := by
  unfold fastBaseRow baseRow
  split <;> try (split <;> done)
  all_goals
    repeat' first | split
    all_goals simp only [packed_add, packed_sub, packed_neg, packed_smul, packed_coordinate_eq,
      fastWeights_eq, fastAffine_eq]

def fastBaseRows (terms : Array FloorTerm) : Array ℤ :=
  Array.ofFn (fun i : Fin (8 + 2 * terms.size) => fastBaseRow terms i)

structure PackedRows where
  size : ℕ
  read : ℕ → ℤ

namespace PackedRows

def ofArray (a : Array ℤ) : PackedRows := ⟨a.size, fun i => a[i]?.getD 0⟩

def push (r : PackedRows) (value : ℤ) : PackedRows :=
  ⟨r.size + 1, fun i => if i = r.size then value else r.read i⟩

end PackedRows

def compressedRows (size : ℕ) (rows : Array Form) (numbers : PackedRows) : Prop :=
  rows.size = numbers.size ∧ ∀ i, numbers.read i = packed size (rowAt rows i)

theorem compressedBaseRows (terms : Array FloorTerm) :
    compressedRows (terms.size + 5) (baseRows terms) (PackedRows.ofArray (fastBaseRows terms)) := by
  refine ⟨by simp [baseRows, fastBaseRows, PackedRows.ofArray], ?_⟩
  intro i
  change (fastBaseRows terms)[i]?.getD 0 = _
  by_cases hi : i < 8 + 2 * terms.size
  · have h₁ : i < (baseRows terms).size := by simpa [baseRows] using hi
    have h₂ : i < (fastBaseRows terms).size := by simpa [fastBaseRows] using hi
    rw [rowAt, Array.getElem?_eq_getElem h₁, Array.getElem?_eq_getElem h₂]
    simp [baseRows, fastBaseRows, fastBaseRow_eq]
  · have h₁ : (baseRows terms)[i]? = none := Array.getElem?_eq_none (by simpa [baseRows] using hi)
    have h₂ : (fastBaseRows terms)[i]? = none := Array.getElem?_eq_none (by simpa [fastBaseRows] using hi)
    simp [rowAt, h₁, h₂, packed_zero]

theorem compressed_push {n : ℕ} {rows : Array Form} {numbers : PackedRows}
    (h : compressedRows n rows numbers) (r : Form) (number : ℤ) (he : number = packed n r) :
    compressedRows n (rows.push r) (numbers.push number) := by
  refine ⟨by simpa [PackedRows.push] using h.1, ?_⟩
  intro i
  by_cases hi : i = rows.size
  · simp only [rowAt, PackedRows.push, Array.getElem?_push, hi, h.1, if_true, Option.getD_some, he]
  · have hi' : i ≠ numbers.size := by rwa [← h.1]
    simpa only [rowAt, PackedRows.push, Array.getElem?_push, if_neg hi, if_neg hi'] using h.2 i

def fastLeft (n i : ℕ) (bound : ℤ) : ℤ := bound * digit n 1 - digit n (i + 5)
def fastRight (n i : ℕ) (bound : ℤ) : ℤ := digit n (i + 5) - (bound + 1) * digit n 1

theorem fastLeft_eq (n i : ℕ) (bound : ℤ) : fastLeft n i bound = packed n (leftBound i bound) := by
  simp only [fastLeft, leftBound, packed_sub, packed_smul, packed_coordinate_eq]

theorem fastRight_eq (n i : ℕ) (bound : ℤ) : fastRight n i bound = packed n (rightBound i bound) := by
  simp only [fastRight, rightBound, packed_sub, packed_smul, packed_coordinate_eq]

def fastCombine (numbers : PackedRows) : List ℕ → ℤ
  | [] => 0
  | a :: rest => (a / 128 : ℕ) * numbers.read (a % 128) + fastCombine numbers rest

theorem fastCombine_eq {n : ℕ} {rows : Array Form} {numbers : PackedRows}
    (h : compressedRows n rows numbers) (entries : List ℕ) :
    fastCombine numbers entries = packed n (combine rows entries) := by
  induction entries with
  | nil => simp [fastCombine, combine, packed_zero]
  | cons a rest ih => simp only [fastCombine, combine, packed_add, packed_smul, h.2, ih]

def leafWeight (entries : List ℕ) : ℤ :=
  match entries with
  | [] => 0
  | a :: rest => (a / 128 : ℕ) + leafWeight rest

def boundedRows (n : ℕ) (rows : Array Form) : Prop := ∀ i j, j < n → |rowAt rows i j| ≤ 512

theorem coordinate_bound (i j : ℕ) : |coordinate i j| ≤ (1 : ℤ) := by
  unfold coordinate
  split <;> decide

theorem bound_push {n : ℕ} {rows : Array Form} (h : boundedRows n rows) (f : Form)
    (hf : ∀ i, |f i| ≤ 512) : boundedRows n (rows.push f) := by
  intro i j hj
  by_cases hi : i = rows.size
  · simpa [rowAt, Array.getElem?_push, hi] using hf j
  · simpa [rowAt, Array.getElem?_push, hi] using h i j hj

theorem bound_left (i : ℕ) (bound : ℤ) (hb : |bound| ≤ 16) (j : ℕ) :
    |leftBound i bound j| ≤ 512 := by
  change |bound * coordinate 1 j - coordinate (i + 5) j| ≤ _
  grw [abs_sub, abs_mul, coordinate_bound, coordinate_bound]
  linarith

theorem bound_right (i : ℕ) (bound : ℤ) (hb : |bound| ≤ 16) (j : ℕ) :
    |rightBound i bound j| ≤ 512 := by
  change |coordinate (i + 5) j - (bound + 1) * coordinate 1 j| ≤ _
  grw [abs_sub, abs_mul, coordinate_bound, coordinate_bound, abs_add_le]
  norm_num at *
  linarith

theorem bound_combine {n : ℕ} {rows : Array Form} (h : boundedRows n rows) (entries : List ℕ) (j : ℕ) (hj : j < n) :
    |combine rows entries j| ≤ 512 * leafWeight entries := by
  induction entries with
  | nil => simp [combine, leafWeight]
  | cons a rest ih =>
    rw [leafWeight]
    change |(a / 128 : ℕ) * rowAt rows (a % 128) j + combine rows rest j| ≤ _
    calc
      _ ≤ |(a / 128 : ℕ) * (rowAt rows (a % 128) j)| + |combine rows rest j| := abs_add_le _ _
      _ ≤ (a / 128 : ℕ) * 512 + 512 * leafWeight rest := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact add_le_add (mul_le_mul_of_nonneg_left (h _ _ hj) (Int.natCast_nonneg _)) ih
      _ = _ := by ring

def checkFast (floors : ℕ) (numbers : PackedRows) : CaseTree → Bool
  | .leaf entries =>
    let c := fastCombine numbers entries
    decide (-8388608 < c ∧ c < 0 ∧ leafWeight entries ≤ 10000)
  | .branch i threshold left right =>
    decide (i < floors ∧ |threshold| ≤ 16) &&
      checkFast floors (numbers.push (fastLeft (floors + 5) i threshold)) left &&
      checkFast floors (numbers.push (fastRight (floors + 5) i threshold)) right

theorem checkFast_sound (floors : ℕ) (tree : CaseTree) (rows : Array Form) (numbers : PackedRows)
    (hr : compressedRows (floors + 5) rows numbers) (hb : boundedRows (floors + 5) rows)
    (hc : checkFast floors numbers tree = true) : check floors rows tree = true := by
  induction tree generalizing rows numbers with
  | leaf entries =>
    simp only [checkFast, decide_eq_true_eq, fastCombine_eq hr] at hc
    have hd (j : ℕ) (hj : j < floors + 5) :
        combine rows entries j = if j = 0 then packed (floors + 5) (combine rows entries) else 0 := by
      apply packed_unique _ _ _ ⟨hc.1, by omega⟩ _ rfl j hj
      intro k hk
      have h := abs_le.mp (bound_combine hb entries k hk)
      omega
    simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · simpa [hd 0 (by omega)] using hc.2.1
    · intro j hj
      by_cases hj' : j = 0
      · exact Or.inl hj'
      · exact Or.inr (by simpa [hj'] using hd j (List.mem_range.mp hj))
  | branch i threshold left right ihl ihr =>
    simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hi, ht⟩, hl⟩, hri⟩ := hc
    exact check_branch hi
      (ihl _ _ (compressed_push hr _ _ (fastLeft_eq _ _ _)) (bound_push hb _ (bound_left _ _ ht)) hl)
      (ihr _ _ (compressed_push hr _ _ (fastRight_eq _ _ _)) (bound_push hb _ (bound_right _ _ ht)) hri)

theorem checkFast_branch {floors numbers i threshold left right} (hi : i < floors ∧ |threshold| ≤ 16)
    (hl : checkFast floors (numbers.push (fastLeft (floors + 5) i threshold)) left = true)
    (hr : checkFast floors (numbers.push (fastRight (floors + 5) i threshold)) right = true) :
    checkFast floors numbers (.branch i threshold left right) = true := by
  simp [checkFast, hi, hl, hr]

def pathFast (n : ℕ) (rows : PackedRows) (count code : ℕ) : PackedRows :=
  (decodeChunks [(count, code)]).foldl (fun rs word =>
    let i := word / 32
    let bound := ((word / 2 % 16 : ℕ) : ℤ) - 3
    rs.push (if word % 2 = 0 then fastLeft n i bound else fastRight n i bound)) rows

def boundBaseTest (terms : Array FloorTerm) : Bool :=
  let rows := baseRows terms
  (List.range rows.size).all (fun i => (List.range (terms.size + 5)).all (fun j => decide (|rowAt rows i j| ≤ 512)))

theorem boundBaseTest_sound (terms : Array FloorTerm) (h : boundBaseTest terms = true) :
    boundedRows (terms.size + 5) (baseRows terms) := by
  intro i j hj
  by_cases hi : i < (baseRows terms).size
  · simp only [boundBaseTest, List.all_eq_true, decide_eq_true_eq] at h
    exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  · simp [rowAt, Array.getElem?_eq_none (by omega : (baseRows terms).size ≤ i)]

theorem certifyFast (terms : Array FloorTerm) (tree : CaseTree) (hb : boundBaseTest terms = true)
    (hc : checkFast terms.size (PackedRows.ofArray (fastBaseRows terms)) tree = true) :
    check terms.size (baseRows terms) tree = true :=
  checkFast_sound _ _ _ _ (compressedBaseRows terms) (boundBaseTest_sound terms hb) hc

end A176477.FloorCertificate

namespace A176477

def unitDenominators (p : ℕ) : Submonoid ℤ :=
  (IsUnit.submonoid (ZMod (p ^ 5))).comap (Int.castRingHom (ZMod (p ^ 5))).toMonoidHom

abbrev LocalIntegers (p : ℕ) : Type := Localization (unitDenominators p)

noncomputable def modHom (p : ℕ) : LocalIntegers p →+* ZMod (p ^ 5) :=
  IsLocalization.lift (M := unitDenominators p) (g := Int.castRingHom (ZMod (p ^ 5)))
    (fun y => y.property)

private theorem rat_unit (p : ℕ) (hp : 1 < p) (y : unitDenominators p) :
    IsUnit ((y : ℤ) : ℚ) := by
  let : Fact (1 < p ^ 5) := ⟨lt_of_lt_of_le hp (Nat.le_self_pow (by decide) p)⟩
  have hy : IsUnit ((y : ℤ) : ZMod (p ^ 5)) := y.property
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' : (y : ℤ) = 0 := by exact_mod_cast hz
  rw [hz', Int.cast_zero] at hy
  exact not_isUnit_zero hy

noncomputable def ratHom (p : ℕ) (hp : 1 < p) : LocalIntegers p →+* ℚ :=
  IsLocalization.lift (M := unitDenominators p) (g := Int.castRingHom ℚ) (rat_unit p hp)

theorem ratHom_injective (p : ℕ) (hp : 1 < p) : Function.Injective (ratHom p hp) := by
  unfold ratHom
  refine (IsLocalization.lift_injective_iff _).2 (fun a b => ⟨?_, ?_⟩)
  · intro h
    have he := congrArg (ratHom p hp) h
    simpa only [ratHom, IsLocalization.lift_eq] using he
  · intro h
    change (a : ℚ) = (b : ℚ) at h
    have he : a = b := by exact_mod_cast h
    rw [he]

noncomputable def localFraction (p : ℕ) (x y : ℤ) (hy : IsUnit (y : ZMod (p ^ 5))) : LocalIntegers p :=
  IsLocalization.mk' (LocalIntegers p) x (⟨y, hy⟩ : unitDenominators p)

@[simp]
theorem ratHom_fraction (p : ℕ) (hp : 1 < p) (x y : ℤ) (hy : IsUnit (y : ZMod (p ^ 5))) :
    ratHom p hp (localFraction p x y hy) = (x : ℚ) / (y : ℚ) := by
  unfold ratHom localFraction
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  have h := rat_unit p hp ⟨y, hy⟩
  change (x : ℚ) = (y : ℚ) * ((x : ℚ) / (y : ℚ))
  exact (mul_div_cancel₀ _ (isUnit_iff_ne_zero.mp h)).symm

@[simp]
theorem modHom_fraction (p : ℕ) (x y : ℤ) (hy : IsUnit (y : ZMod (p ^ 5))) :
    modHom p (localFraction p x y hy) = (x : ZMod (p ^ 5)) * (y : ZMod (p ^ 5))⁻¹ := by
  unfold modHom localFraction
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  change (x : ZMod (p ^ 5)) = (y : ZMod (p ^ 5)) * ((x : ZMod (p ^ 5)) * (y : ZMod (p ^ 5))⁻¹)
  rw [mul_left_comm, ZMod.mul_inv_of_unit _ hy, mul_one]

theorem isUnit_of_nonzero_reduce (p : ℕ) (hp : p.Prime) (z : ℤ)
    (hz : (z : ZMod p) ≠ 0) : IsUnit (z : ZMod (p ^ 5)) := by
  have hnat (n : ℕ) (hn : (n : ZMod p) ≠ 0) : IsUnit (n : ZMod (p ^ 5)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (5 : ℕ))).2
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hn
  by_cases h : 0 ≤ z
  · rw [← Int.toNat_of_nonneg h, Int.cast_natCast] at hz ⊢
    exact hnat z.toNat hz
  · have hpos : 0 ≤ -z := by omega
    have he : z = -((-z).toNat : ℤ) := by rw [Int.toNat_of_nonneg hpos, neg_neg]
    rw [he, Int.cast_neg, Int.cast_natCast] at hz ⊢
    exact (hnat _ (fun hzero => hz (by rw [hzero, neg_zero]))).neg

end A176477

open Finset

namespace A176477

section
variable {R : Type*} [CommRing R]

/-- Combine the four perturbations by `u`, `-u`, `i * u`, and `-i * u`. -/
theorem quartet (z u i : R) (hi : i ^ 2 = -1) :
    (z + u) * (z - u) * (z + i * u) * (z - i * u) = z ^ 4 - u ^ 4 := by
  linear_combination (norm := ring) (u ^ 4 - z ^ 2 * u ^ 2) * hi

/-- For interior terms, the existing factor `P` absorbs every quartic
perturbation. -/
theorem scale_prod_sub_quartic {ι : Type*} (P a : R) (hp : P ^ 5 = 0)
    (s : Finset ι) (f : ι → R) :
    P * (∏ j ∈ s, (f j - P ^ 4 * a)) = P * ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h : P * (P ^ 4 * a) = 0 := by rw [← mul_assoc, ← pow_succ', hp, zero_mul]
    calc
      _ = f j * (P * (∏ i ∈ s, (f i - P ^ 4 * a))) -
          P * (P ^ 4 * a) * (∏ i ∈ s, (f i - P ^ 4 * a)) := by ring
      _ = _ := by rw [ih, h, zero_mul, sub_zero, mul_left_comm]

/-- At the endpoint, pair the normalized quartic correction with the
correction at the reflected lower parameter. -/
theorem quartic_corrections_eq (P a x y u v : R) (hp : P ^ 5 = 0)
    (hx : x * u = 1) (hy : y * v = 1) (hxy : x + y = P * a) :
    P ^ 4 * u ^ 4 = P ^ 4 * v ^ 4 := by
  have hs : u + v = P * a * u * v := by
    linear_combination (norm := ring) -v * hx - u * hy + u * v * hxy
  have hz : P ^ 4 * (u + v) = 0 := by
    rw [hs]
    linear_combination (norm := ring) (a * u * v) * hp
  linear_combination (norm := ring) (u ^ 3 - u ^ 2 * v + u * v ^ 2 - v ^ 3) * hz

def oldQuarticProduct {ι : Type*} (s : Finset ι) (f : ι → R) : R := ∏ j ∈ s, f j ^ 4

def newQuarticProduct {ι : Type*} (P a : R) (s : Finset ι) (f : ι → R) : R :=
  ∏ j ∈ s, (f j ^ 4 - P ^ 4 * a)

theorem interiorCrossProduct {ι : Type*} (P a : R) (hp : P ^ 5 = 0)
    (s : Finset ι) (f g : ι → R) :
    P * (newQuarticProduct P a s f * oldQuarticProduct s g) =
      P * (oldQuarticProduct s f * newQuarticProduct P a s g) := by
  have he (u : ι → R) : P * newQuarticProduct P a s u = P * oldQuarticProduct s u :=
    scale_prod_sub_quartic P a hp s (fun j => u j ^ 4)
  calc
    _ = (P * newQuarticProduct P a s f) * oldQuarticProduct s g := by ring
    _ = oldQuarticProduct s f * (P * oldQuarticProduct s g) := by rw [he f]; ring
    _ = _ := by rw [← he g]; ring

private theorem factorQuarticProduct {ι : Type*} (P a : R) (s : Finset ι) (f u : ι → R)
    (h : ∀ j ∈ s, f j * u j = 1) :
    newQuarticProduct P a s f = oldQuarticProduct s f * ∏ j ∈ s, (1 - P ^ 4 * a * u j ^ 4) := by
  unfold newQuarticProduct oldQuarticProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have he : f j ^ 4 * u j ^ 4 = 1 := by rw [← mul_pow, h j hj, one_pow]
  linear_combination (norm := ring) P ^ 4 * a * he

theorem endpointCrossProduct (P a r : R) (hp : P ^ 5 = 0) (t : ℕ) (f g u v : ℕ → R)
    (hf : ∀ j ∈ range t, f j * u j = 1) (hg : ∀ j ∈ range t, g j * v j = 1)
    (hreflect : ∀ j ∈ range t, f j + g (t - 1 - j) = P * r) :
    newQuarticProduct P a (range t) f * oldQuarticProduct (range t) g =
      oldQuarticProduct (range t) f * newQuarticProduct P a (range t) g := by
  have hv : (∏ j ∈ range t, (1 - P ^ 4 * a * u j ^ 4)) =
      ∏ j ∈ range t, (1 - P ^ 4 * a * v j ^ 4) := by
    rw [← Finset.prod_range_reflect (fun j => 1 - P ^ 4 * a * v j ^ 4) t]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : t - 1 - j ∈ range t := by
      have h := mem_range.mp hj
      exact mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos))
    have he := quartic_corrections_eq P r (f j) (g (t - 1 - j)) (u j) (v (t - 1 - j))
      hp (hf j hj) (hg _ hj') (hreflect j hj)
    linear_combination (norm := ring) -a * he
  rw [factorQuarticProduct P a _ f u hf, factorQuarticProduct P a _ g v hg, hv]
  ring

end

end A176477

namespace A176477

section
variable {R : Type*} [CommRing R]

private theorem inverse_square (P z w : R) (hP : P ^ 5 = 0)
    (h : (1 - P * z) * w = 1) :
    P ^ 2 * w ^ 2 = P ^ 2 * (1 + 2 * P * z + 3 * P ^ 2 * z ^ 2) := by
  let T := P ^ 2 * (1 + 2 * P * z + 3 * P ^ 2 * z ^ 2)
  have hT : (1 - P * z)^2 * T = P ^ 2 := by
    unfold T
    linear_combination (norm := ring) (-4 * z ^ 3 + 3 * P * z ^ 4) * hP
  calc
    P ^ 2 * w ^ 2 = ((1 - P * z)^2 * T) * w ^ 2 := by rw [hT]
    _ = T * ((1 - P * z) * w)^2 := by ring
    _ = T := by rw [h, one_pow, mul_one]

/-- The inverse square of `r * P - e`, through the precision needed after
multiplication by `P ^ 2`. Both inverse relations are supplied in the ambient ring. -/
theorem reflected_inverse_square (P r e u w : R) (hP : P ^ 5 = 0) (he : e * u = 1)
    (hw : (r * P - e) * w = 1) :
    P ^ 2 * w ^ 2 = P ^ 2 * u ^ 2 + 2 * r * P ^ 3 * u ^ 3 + 3 * r ^ 2 * P ^ 4 * u ^ 4 := by
  have h : (1 - P * (r * u)) * (-(e * w)) = 1 := by
    calc
      _ = (r * P - e) * w + r * P * w * (e * u - 1) := by ring
      _ = 1 := by rw [hw, he, sub_self, mul_zero, add_zero]
  have hw' : u * (-(e * w)) = -w := by
    rw [mul_neg, ← mul_assoc, mul_comm u e, he, one_mul]
  calc
    _ = P ^ 2 * (u * (-(e * w))) ^ 2 := by rw [hw', neg_sq]
    _ = u ^ 2 * (P ^ 2 * (-(e * w)) ^ 2) := by ring
    _ = _ := by rw [inverse_square P (r * u) (-(e * w)) hP h]; ring

/-- Eliminate the complete-range inverse-square sum from the two parity
decompositions. The hypotheses have already been multiplied by `P ^ 2`. -/
theorem half_harmonic_relation (P E₂ E₃ E₄ H₂ : R) (hunit : IsUnit (2 : R))
    (hfirst : P ^ 2 * H₂ = 2 * P ^ 2 * E₂ + 2 * P ^ 3 * E₃ + 3 * P ^ 4 * E₄)
    (hsecond : 3 * P ^ 2 * H₂ = -8 * P ^ 3 * E₃ - 36 * P ^ 4 * E₄)
    (hfourth : P ^ 4 * E₄ = 0) : P ^ 2 * (3 * E₂ + 7 * P * E₃) = 0 := by
  apply hunit.mul_left_cancel
  rw [mul_zero]
  linear_combination (norm := ring) hsecond - 3 * hfirst - 45 * hfourth

end

end A176477

open Finset

namespace A176477

private theorem sum_parity {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t : ℕ) :
    (∑ j ∈ range (2 * t), f (j + 1)) =
      (∑ j ∈ range t, f (2 * (j + 1))) + ∑ j ∈ range t, f (2 * j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    rw [ht, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := t), Finset.sum_range_succ (n := t)]
    rw [← ht]
    ac_rfl

theorem sum_parity_reflect {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p t : ℕ)
    (h : p = 2 * t + 1) :
    (∑ j ∈ range (p - 1), f (j + 1)) =
      (∑ j ∈ range t, f (2 * (j + 1))) + ∑ j ∈ range t, f (p - 2 * (j + 1)) := by
  rw [show p - 1 = 2 * t by omega, sum_parity]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (2 * j + 1)) t]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show 2 * (t - 1 - j) + 1 = p - 2 * (j + 1) by omega]

theorem sum_midpoint_reflect {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p t : ℕ)
    (h : p = 2 * t + 1) :
    (∑ j ∈ range (p - 1), f (j + 1)) =
      (∑ j ∈ range t, f (j + 1)) + ∑ j ∈ range t, f (p - (j + 1)) := by
  rw [show p - 1 = t + t by omega, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (t + j + 1)) t]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show t + (t - 1 - j) + 1 = p - (j + 1) by omega]

def reduceToPrime (p : ℕ) : ZMod (p ^ 5) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)

theorem annihilate_of_reduce_zero {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 5))
    (hx : reduceToPrime p x = 0) : (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  let : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ∣ x.val := by
    rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨u, hu⟩ := hd
  rw [← ZMod.natCast_zmod_val x, hu, Nat.cast_mul, ← mul_assoc, ← pow_succ,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem reduce_inv_of_unit (p : ℕ) (x : ZMod (p ^ 5)) (hx : IsUnit x) :
    reduceToPrime p (x⁻¹) = (reduceToPrime p x)⁻¹ := by
  have h := congrArg (reduceToPrime p) (ZMod.mul_inv_of_unit x hx)
  rw [map_mul, map_one] at h
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h).symm

private theorem full_inverse_fourth (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (∑ j ∈ range (p - 1), ((j + 1 : ℕ) : ZMod p)⁻¹ ^ 4) = 0 := by
  let f (x : ZMod p) : ZMod p := x⁻¹ ^ 4
  have hf : (∑ x : ZMod p, f x) = 0 := by
    calc
      _ = ∑ x : ZMod p, x ^ 4 :=
        Equiv.sum_comp (Equiv.inv (ZMod p)) (fun z : ZMod p => z ^ 4)
      _ = 0 := by
        apply FiniteField.sum_pow_lt_card_sub_one
        rw [ZMod.card]
        omega
  have hreindex : (∑ j ∈ range p, f j) = ∑ x : ZMod p, f x := by
    refine Finset.sum_bij (fun j _ => (j : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j hj k hk h
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] using hv
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intros
      rfl
  rw [show range p = range ((p - 1) + 1) by congr 1; omega, Finset.sum_range_succ'] at hreindex
  rw [hf] at hreindex
  simpa [f] using hreindex

theorem half_inverse_fourth (p t : ℕ) (hp : p.Prime) (hbig : 5 < p) (ht : p = 2 * t + 1) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ j ∈ range t, (((2 * (j + 1) : ℕ) : ZMod (p ^ 5))⁻¹) ^ 4) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply annihilate_of_reduce_zero hp
  rw [map_sum]
  have hf := full_inverse_fourth p hbig
  rw [sum_parity_reflect (fun j : ℕ => ((j : ZMod p)⁻¹)^4) p t ht] at hf
  have heq : (∑ j ∈ range t, ((p - 2 * (j + 1) : ℕ) : ZMod p)⁻¹ ^ 4) =
      ∑ j ∈ range t, ((2 * (j + 1) : ℕ) : ZMod p)⁻¹ ^ 4 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [inv_neg, Even.neg_pow (by decide : Even 4)]
  rw [heq, ← two_mul] at hf
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [Finset.sum_congr rfl (fun j hj => ?_)]
  · exact (mul_eq_zero.mp hf).resolve_left h2
  · have hj' := Finset.mem_range.mp hj
    rw [map_pow, reduce_inv_of_unit, map_natCast]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

def evenInverseSum (p t m : ℕ) : ZMod (p ^ 5) :=
  ∑ j ∈ range t, (((2 * (j + 1) : ℕ) : ZMod (p ^ 5))⁻¹) ^ m

theorem even_inverse_harmonic_relation (p t : ℕ) (hp : p.Prime)
    (hbig : 5 < p) (ht : p = 2 * t + 1) :
    (p : ZMod (p ^ 5)) ^ 2 * (3 * evenInverseSum p t 2 +
      7 * (p : ZMod (p ^ 5)) * evenInverseSum p t 3) = 0 := by
  let P : ZMod (p ^ 5) := p
  let E (m : ℕ) : ZMod (p ^ 5) := evenInverseSum p t m
  let f (a : ℕ) : ZMod (p ^ 5) := (a : ZMod (p ^ 5))⁻¹ ^ 2
  let H : ZMod (p ^ 5) := ∑ j ∈ range (p - 1), f (j + 1)
  let O (r : ℕ) : ZMod (p ^ 5) := ∑ j ∈ range t, P ^ 2 * f (r * p - 2 * (j + 1))
  have hP : P ^ 5 = 0 := by
    change (p : ZMod (p ^ 5)) ^ 5 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hunit (a : ℕ) (ha : ¬ p ∣ a) : IsUnit (a : ZMod (p ^ 5)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (5 : ℕ))).2 ha
  have hsmall (a : ℕ) (ha : 0 < a) (hap : a < p) : IsUnit (a : ZMod (p ^ 5)) :=
    hunit a (Nat.not_dvd_of_pos_of_lt ha hap)
  have hone (a : ℕ) (h : IsUnit (a : ZMod (p ^ 5))) : (a : ZMod (p ^ 5)) * (a : ZMod (p ^ 5))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ h
  have htwop : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have htwice (a : ℕ) (ha : 0 < a) (hap : a < p) :
      P ^ 2 * f a = 4 * (P ^ 2 * f (2 * a)) := by
    have h2 := hone (2 * a) (hunit _ (fun h =>
      (hp.dvd_mul.mp h).elim htwop (Nat.not_dvd_of_pos_of_lt ha hap)))
    have he : (a : ZMod (p ^ 5)) * (2 * (((2 * a : ℕ) : ZMod (p ^ 5))⁻¹)) = 1 := by
      rw [← mul_assoc, ← Nat.cast_two, ← Nat.cast_mul, Nat.mul_comm a 2, h2]
    have hq := ZMod.inv_eq_of_mul_eq_one (p ^ 5) (a : ZMod (p ^ 5)) _ he
    dsimp [f]
    rw [hq]
    ring
  have hO (r : ℕ) (hr : 0 < r) :
      O r = P ^ 2 * E 2 + 2 * (r : ZMod (p ^ 5)) * P ^ 3 * E 3 + 3 * (r : ZMod (p ^ 5)) ^ 2 * P ^ 4 * E 4 := by
    unfold O E evenInverseSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    let e := 2 * (j + 1)
    have hj' := Finset.mem_range.mp hj
    have he₀ : 0 < e := by dsimp [e]; omega
    have hep : e < p := by dsimp [e]; omega
    have her : e ≤ r * p := hep.le.trans (Nat.le_mul_of_pos_left p hr)
    have hdiv : ¬ p ∣ r * p - e := by
      rw [Nat.dvd_sub_iff_right her (dvd_mul_left p r)]
      exact Nat.not_dvd_of_pos_of_lt he₀ hep
    have hv := hone (r * p - e) (hunit _ hdiv)
    have hpe : ((r * p - e : ℕ) : ZMod (p ^ 5)) = (r : ZMod (p ^ 5)) * P - (e : ZMod (p ^ 5)) := by
      rw [Nat.cast_sub her, Nat.cast_mul]
    have he := reflected_inverse_square P (r : ZMod (p ^ 5)) (e : ZMod (p ^ 5)) ((e : ZMod (p ^ 5))⁻¹)
      (((r * p - e : ℕ) : ZMod (p ^ 5))⁻¹) hP (hone e (hsmall e he₀ hep)) (hpe ▸ hv)
    simpa only [f, e, mul_assoc] using he
  have hpair : P ^ 2 * H = P ^ 2 * E 2 + O 1 := by
    unfold H
    rw [sum_parity_reflect f p t ht, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp [O, E, evenInverseSum, f, Finset.mul_sum]
  have hdouble : P ^ 2 * H = 4 * (P ^ 2 * E 2 + O 2) := by
    unfold H
    rw [sum_midpoint_reflect f p t ht, mul_add]
    unfold O E evenInverseSum
    simp only [Finset.mul_sum, mul_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact htwice (j + 1) (by omega) (by omega)
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show 2 * p - (2 * j + 2 * 1) = 2 * (p - (j + 1)) by omega]
      exact htwice (p - (j + 1)) (by omega) (by omega)
  have h1 := hO 1 (by decide)
  have h2 := hO 2 (by decide)
  simp only [Nat.cast_one, Nat.cast_two] at h1 h2
  have hfirst : P ^ 2 * H = 2 * P ^ 2 * E 2 + 2 * P ^ 3 * E 3 + 3 * P ^ 4 * E 4 := by
    linear_combination (norm := ring) hpair + h1
  have hsecond : 3 * P ^ 2 * H = -8 * P ^ 3 * E 3 - 36 * P ^ 4 * E 4 := by
    linear_combination (norm := ring) 4 * hpair - hdouble + 4 * h1 - 4 * h2
  exact half_harmonic_relation P (E 2) (E 3) (E 4) H (by exact_mod_cast hunit 2 htwop)
    hfirst hsecond (half_inverse_fourth p t hp hbig ht)

end A176477

open Finset

namespace A176477

section
variable {R : Type*} [CommRing R]

def numerator (y : R) : R :=
  (1 - 8 * y) * (1 - 4 * y + 8 * y ^ 2) * (1 + 2 * y) ^ 7 *
    (1 - 4 * y) ^ 2 * (1 - y) ^ 8

def denominator (y : R) : R :=
  (1 + 4 * y) * (1 + 4 * y + 8 * y ^ 2) * (1 - 2 * y) ^ 11

private def exponent (y : R) : R := -18 * y ^ 2 - 84 * y ^ 3 - 537 * y ^ 4

private def exponential (u : R) : R := 1 + 2 * u + 2 * u ^ 2

private theorem numerator_eq (y : R) (hy : y ^ 5 = 0) :
    numerator y = denominator y * exponential (exponent y) := by
  unfold numerator denominator exponential exponent
  linear_combination (norm := ring)
    (-6952 + 45220 * y + 91312 * y ^ 2 - 1312865 * y ^ 3 + 3689494 * y ^ 4 -
      10645940 * y ^ 5 + 37244680 * y ^ 6 + 65624752 * y ^ 7 - 910880480 * y ^ 8 +
      2437759680 * y ^ 9 - 3419358592 * y ^ 10 + 14694522368 * y ^ 11 -
      76364756992 * y ^ 12 + 212732614656 * y ^ 13 - 339834507264 * y ^ 14 +
      320537214976 * y ^ 15 - 167711440896 * y ^ 16 + 37797101568 * y ^ 17) * hy

private theorem exponential_add (P a b : R) (hP : P ^ 5 = 0) :
    exponential (P ^ 2 * a) * exponential (P ^ 2 * b) =
      exponential (P ^ 2 * (a + b)) := by
  unfold exponential
  linear_combination (norm := ring)
    (4 * P * a ^ 2 * b + 4 * P * a * b ^ 2 + 4 * P ^ 3 * a ^ 2 * b ^ 2) * hP

private theorem exponential_prod {ι : Type*} (P : R) (hP : P ^ 5 = 0)
    (s : Finset ι) (a : ι → R) :
    (∏ j ∈ s, exponential (P ^ 2 * a j)) = exponential (P ^ 2 * ∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exponential]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, exponential_add P _ _ hP]

theorem harmonic_product {ι : Type*} (P : R) (hP : P ^ 5 = 0)
    (s : Finset ι) (f : ι → R)
    (h23 : P ^ 2 * (3 * (∑ j ∈ s, f j ^ 2) + 14 * P * (∑ j ∈ s, f j ^ 3)) = 0)
    (h4 : P ^ 4 * (∑ j ∈ s, f j ^ 4) = 0) :
    (∏ j ∈ s, numerator (P * f j)) = ∏ j ∈ s, denominator (P * f j) := by
  let a (j : ι) : R := -18 * f j ^ 2 - 84 * P * f j ^ 3 - 537 * P ^ 2 * f j ^ 4
  have ha (j : ι) : exponent (P * f j) = P ^ 2 * a j := by unfold exponent a; ring
  have hsum : P ^ 2 * (∑ j ∈ s, a j) = 0 := by
    simp only [a, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination (norm := ring) -6 * h23 - 537 * h4
  calc
    _ = ∏ j ∈ s, denominator (P * f j) * exponential (P ^ 2 * a j) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← ha j, numerator_eq _ (by rw [mul_pow, hP, zero_mul])]
    _ = _ := by
      rw [Finset.prod_mul_distrib, exponential_prod P hP, hsum]
      simp [exponential]

def linearProduct {ι : Type*} (P : R) (s : Finset ι) (f : ι → R) (r : R) : R :=
  ∏ j ∈ s, (1 + r * P * f j)

def quadraticProduct {ι : Type*} (P : R) (s : Finset ι) (f : ι → R) (r : R) : R :=
  ∏ j ∈ s, ((1 + r * P * f j) ^ 2 + (P * f j) ^ 2)

/-- The closed products in Dougall's evaluation after clearing unit denominators. -/
theorem harmonic_product_factors {ι : Type*} (P h : R) (hP : P ^ 5 = 0) (hh : 2 * h = 1)
    (s : Finset ι) (f : ι → R)
    (h23 : P ^ 2 * (3 * (∑ j ∈ s, f j ^ 2) + 7 * P * (∑ j ∈ s, f j ^ 3)) = 0)
    (h4 : P ^ 4 * (∑ j ∈ s, f j ^ 4) = 0) :
    linearProduct P s f (-4) * quadraticProduct P s f (-1) * linearProduct P s f 1 ^ 7 *
        linearProduct P s f (-2) ^ 2 * linearProduct P s f (-h) ^ 8 =
      linearProduct P s f 2 * quadraticProduct P s f 1 * linearProduct P s f (-1) ^ 11 := by
  have hh23 : P ^ 2 * (3 * (∑ j ∈ s, (h * f j) ^ 2) +
      14 * P * (∑ j ∈ s, (h * f j) ^ 3)) = 0 := by
    simp only [mul_pow, ← Finset.mul_sum]
    linear_combination (norm := ring) h ^ 2 * h23 +
      7 * P ^ 3 * h ^ 2 * (∑ j ∈ s, f j ^ 3) * hh
  have hh4 : P ^ 4 * (∑ j ∈ s, (h * f j) ^ 4) = 0 := by
    simp only [mul_pow, ← Finset.mul_sum]
    linear_combination (norm := ring) h ^ 4 * h4
  have hp := harmonic_product P hP s (fun j => h * f j) hh23 hh4
  have kn (x : R) :
      (1 + (-4) * P * x) * ((1 + (-1) * P * x) ^ 2 + (P * x) ^ 2) * (1 + P * x) ^ 7 *
        (1 + (-2) * P * x) ^ 2 * (1 + (-h) * P * x) ^ 8 = numerator (P * (h * x)) := by
    have hx : 2 * (P * (h * x)) = P * x := by
      linear_combination (norm := ring) P * x * hh
    generalize hy : P * (h * x) = y at hx ⊢
    unfold numerator
    have h₁ : (1 + (-4) * P * x) = 1 - 8 * y := by linear_combination 4 * hx
    have h₂ : ((1 + (-1) * P * x) ^ 2 + (P * x) ^ 2) = 1 - 4 * y + 8 * y ^ 2 := by
      linear_combination (norm := ring) -(2 * (P * x + 2 * y) - 2) * hx
    have h₃ : (1 + P * x) = 1 + 2 * y := by rw [hx]
    have h₄ : (1 + (-2) * P * x) = 1 - 4 * y := by linear_combination 2 * hx
    have h₅ : (1 + (-h) * P * x) = 1 - y := by
      rw [show (-h) * P * x = -(P * (h * x)) by ring]
      rw [hy, sub_eq_add_neg]
    rw [h₁, h₂, h₃, h₄, h₅]
  have kd (x : R) :
      (1 + 2 * P * x) * ((1 + P * x) ^ 2 + (P * x) ^ 2) * (1 + (-1) * P * x) ^ 11 =
        denominator (P * (h * x)) := by
    have hx : 2 * (P * (h * x)) = P * x := by
      linear_combination (norm := ring) P * x * hh
    generalize P * (h * x) = y at hx ⊢
    unfold denominator
    have h₁ : (1 + 2 * P * x) = 1 + 4 * y := by linear_combination -2 * hx
    have h₂ : ((1 + P * x) ^ 2 + (P * x) ^ 2) = 1 + 4 * y + 8 * y ^ 2 := by
      linear_combination (norm := ring) -(2 * (P * x + 2 * y) + 2) * hx
    have h₃ : (1 + (-1) * P * x) = 1 - 2 * y := by linear_combination hx
    rw [h₁, h₂, h₃]
  unfold linearProduct quadraticProduct
  simp only [one_mul, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simpa only [kn, kd] using hp

/-- Substitute the central-binomial and power-of-four identities into the
product congruence. The two factors used for cancellation are units. -/
theorem close_product (U J A E H B K V C G : R)
    (hV : IsUnit V) (hH : IsUnit H) (hC : C * V = A * E) (hG : G * H ^ 2 = E * V)
    (hprod : U * J * A ^ 7 * E ^ 2 * H ^ 8 = B * K * V ^ 11) :
    U * J * C ^ 7 = G ^ 4 * B * E * K := by
  apply ((hV.pow 7).mul (hH.pow 8)).mul_right_cancel
  calc
    _ = U * J * (C * V) ^ 7 * H ^ 8 := by ring
    _ = (U * J * A ^ 7 * E ^ 2 * H ^ 8) * E ^ 5 := by rw [hC]; ring
    _ = (B * K * V ^ 11) * E ^ 5 := by rw [hprod]
    _ = (E * V) ^ 4 * (B * E * K * V ^ 7) := by ring
    _ = _ := by rw [← hG]; ring

end

end A176477

namespace A176477

open Finset

section
variable {R : Type*} [CommMonoid R]

theorem prod_parity (f : ℕ → R) (t : ℕ) :
    (∏ j ∈ range (2 * t), f (j + 1)) =
      (∏ j ∈ range t, f (2 * (j + 1))) * ∏ j ∈ range t, f (2 * j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    rw [ht, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ (n := t), Finset.prod_range_succ (n := t), ← ht]
    ac_rfl

theorem prod_parity_reflect (f : ℕ → R) (p t : ℕ) (h : p = 2 * t + 1) :
    (∏ j ∈ range (p - 1), f (j + 1)) =
      (∏ j ∈ range t, f (2 * (j + 1))) * ∏ j ∈ range t, f (p - 2 * (j + 1)) := by
  rw [show p - 1 = 2 * t by omega, prod_parity]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => f (2 * j + 1)) t]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show 2 * (t - 1 - j) + 1 = p - 2 * (j + 1) by omega]

theorem prod_midpoint_reflect (f : ℕ → R) (p t : ℕ) (h : p = 2 * t + 1) :
    (∏ j ∈ range (p - 1), f (j + 1)) =
      (∏ j ∈ range t, f (j + 1)) * ∏ j ∈ range t, f (p - (j + 1)) := by
  rw [show p - 1 = t + t by omega, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => f (t + j + 1)) t]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show t + (t - 1 - j) + 1 = p - (j + 1) by omega]

end

theorem centralBinom_product (p : ℕ) (hp : 0 < p) :
    Nat.centralBinom p * (∏ j ∈ range (p - 1), (j + 1)) =
      2 * ∏ j ∈ range (p - 1), (p + j + 1) := by
  have hfac (n : ℕ) : (∏ j ∈ range n, (j + 1)) = n.factorial := by
    rw [← Nat.one_ascFactorial, Nat.ascFactorial_eq_prod_range]
    simp only [Nat.add_comm]
  have hcentral := Nat.choose_mul_factorial_mul_factorial (n := 2 * p) (k := p) (by omega)
  rw [show 2 * p - p = p by omega] at hcentral
  have hring : Nat.centralBinom p * p.factorial = ∏ j ∈ range p, (p + j + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p)
    rw [show (∏ j ∈ range p, (p + j + 1)) = (p + 1).ascFactorial p by
      rw [Nat.ascFactorial_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      omega, Nat.factorial_mul_ascFactorial]
    rw [mul_comm p.factorial, Nat.centralBinom_eq_two_mul_choose, ← two_mul]
    exact hcentral
  have hpred : p - 1 + 1 = p := by omega
  conv at hring => lhs; rw [← hfac p]
  have hf (f : ℕ → ℕ) : (∏ j ∈ range p, f j) =
      (∏ j ∈ range (p - 1), f j) * f (p - 1) := by
    rw [← Finset.prod_range_succ, hpred]
  rw [hf, hf, hpred, show p + (p - 1) + 1 = 2 * p by omega] at hring
  apply Nat.eq_of_mul_eq_mul_right hp
  simpa [mul_assoc, mul_comm, mul_left_comm] using hring

theorem double_shift_product {R : Type*} [CommRing R] (p t : ℕ) (hp : p = 2 * t + 1)
    (hunit : IsUnit (∏ j ∈ range t, ((j : R) + 1))) :
    (∏ j ∈ range t, (2 * ((j : R) + 1) - (p : R))) *
      (∏ j ∈ range t, (2 * ((j : R) + 1) - 2 * (p : R))) =
      (4 : R) ^ t * (∏ j ∈ range t, (4 * ((j : R) + 1) - (p : R))) ^ 2 := by
  let T : R := ∏ j ∈ range t, ((j : R) + 1)
  let O : R := ∏ j ∈ range t, ((p : R) - 2 * ((j : R) + 1))
  let X : R := ∏ j ∈ range t, ((p : R) - ((j : R) + 1))
  let B₁ : R := ∏ j ∈ range t, (2 * ((j : R) + 1) - (p : R))
  let B₂ : R := ∏ j ∈ range t, (2 * ((j : R) + 1) - 2 * (p : R))
  let D : R := ∏ j ∈ range t, (4 * ((j : R) + 1) - (p : R))
  have hmul (c : R) (f : ℕ → R) :
      (∏ j ∈ range t, c * f j) = c ^ t * ∏ j ∈ range t, f j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hsub (r : ℕ) (hr : r ≤ p) : ((p - r : ℕ) : R) = (p : R) - (r : R) := Nat.cast_sub hr
  have he : (∏ j ∈ range t, ((2 * (j + 1) : ℕ) : R)) = (2 : R) ^ t * T := by
    push_cast
    exact hmul 2 (fun j => (j : R) + 1)
  have ho : (∏ j ∈ range t, ((p - 2 * (j + 1) : ℕ) : R)) = O := by
    unfold O
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hsub _ (by omega)]
    push_cast
    rfl
  have hx : (∏ j ∈ range t, ((p - (j + 1) : ℕ) : R)) = X := by
    unfold X
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hsub _ (by omega), Nat.cast_add, Nat.cast_one]
  have hTx : X = (2 : R) ^ t * O := by
    apply hunit.mul_left_cancel
    calc
      T * X = ∏ j ∈ range (p - 1), ((j + 1 : ℕ) : R) := by
        rw [prod_midpoint_reflect (fun n : ℕ => (n : R)) p t hp, hx]
        simp only [T, Nat.cast_add, Nat.cast_one]
      _ = T * ((2 : R) ^ t * O) := by
        rw [prod_parity_reflect (fun n : ℕ => (n : R)) p t hp, he, ho]
        ring
  have hB₁ : B₁ = (-1 : R) ^ t * O := by
    unfold B₁ O
    rw [← hmul]
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hB₂ : B₂ = (-2 : R) ^ t * X := by
    unfold B₂ X
    rw [← hmul]
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hrelation : B₂ = (4 : R) ^ t * B₁ := by
    rw [hB₁, hB₂, hTx, ← mul_assoc, ← mul_pow, ← mul_assoc, ← mul_pow]
    norm_num
  let f (r : ℕ) : R := 2 * (r : R) - p
  have hmid : (∏ j ∈ range (p - 1), f (j + 1)) = (-1 : R) ^ t * B₁ ^ 2 := by
    rw [prod_midpoint_reflect f p t hp]
    have hneg : (∏ j ∈ range t, f (p - (j + 1))) = (-1 : R) ^ t * B₁ := by
      unfold B₁
      rw [← hmul]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      unfold f
      rw [hsub _ (by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [hneg]
    simp only [f, B₁, Nat.cast_add, Nat.cast_one]
    ring
  have hpar : (∏ j ∈ range (p - 1), f (j + 1)) = (-1 : R) ^ t * D ^ 2 := by
    rw [prod_parity_reflect f p t hp]
    have hpos : (∏ j ∈ range t, f (2 * (j + 1))) = D := by
      unfold D
      apply Finset.prod_congr rfl
      intro j _
      unfold f
      push_cast
      ring
    have hneg : (∏ j ∈ range t, f (p - 2 * (j + 1))) = (-1 : R) ^ t * D := by
      unfold D
      rw [← hmul]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      unfold f
      rw [hsub _ (by omega)]
      push_cast
      ring
    rw [hpos, hneg]
    ring
  have hsign : IsUnit ((-1 : R) ^ t) := isUnit_one.neg.pow t
  have hsq : B₁ ^ 2 = D ^ 2 := hsign.mul_left_cancel (hmid.symm.trans hpar)
  change B₁ * B₂ = (4 : R) ^ t * D ^ 2
  rw [hrelation, ← hsq]
  ring

end A176477

open Finset

namespace A176477.Dougall

section
variable {K : Type*} [Field K]
variable (a b c d n k : K)

def upper : K := 1 + a + n
def balanced : K := upper a n + a - b - c - d
def scale : K := (n + 1) * (upper a n - b) * (upper a n - c) * (upper a n - d)
def slope : K := -(2 * upper a n - b - c - d)

def certificate : K :=
  slope a b c d n * k * (a - b + k) * (a - c + k) * (a - d + k) * (upper a n + k) /
    (scale a b c d n * (a + 2 * k) * (balanced a b c d n + k))

def nextCertificate : K :=
  slope a b c d n * (a + k) * (b + k) * (c + k) * (d + k) * (k - n - 1) /
    (scale a b c d n * (a + 2 * k) * (a - balanced a b c d n + k))

def previousRatio : K :=
  -balanced a b c d n * (upper a n - b - c) * (upper a n - b - d) * (upper a n - c - d) *
    (n + 1 - k) * (upper a n + k) /
    (scale a b c d n * (balanced a b c d n + k) * (a - balanced a b c d n + k))

private def cubic (s t u x : K) : K := x ^ 3 + s * x ^ 2 + t * x + u

private theorem cubic_eq (x : K) :
    (x + b) * (x + c) * (x + d) = cubic (b + c + d) (b * c + b * d + c * d) (b * c * d) x := by
  unfold cubic
  ring

private theorem cubic_neg_eq (x : K) :
    (x - b) * (x - c) * (x - d) =
      cubic (-(b + c + d)) (b * c + b * d + c * d) (-(b * c * d)) x := by
  unfold cubic
  ring

private theorem combine_cubics (J G B L x y A s t u : K)
    (h₀ : J * (x ^ 3 + s * x ^ 2) - G * (y ^ 3 - s * y ^ 2) =
      B * (A ^ 3 - s * A ^ 2) + L * ((A - s) ^ 3 + s * (A - s) ^ 2))
    (h₁ : J * x - G * y = B * A + L * (A - s)) (h₂ : J + G = -B + L) :
    J * cubic s t u x - G * cubic (-s) t (-u) y =
      B * cubic (-s) t (-u) A + L * cubic s t u (A - s) := by
  unfold cubic
  linear_combination (norm := ring) h₀ + t * h₁ + u * h₂

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem polynomial_certificate (x y A s t u : K) :
    -(2 * A - s) * y * cubic s t u x * (y - A) * (A + y - s) -
        -(2 * A - s) * x * cubic (-s) t (-u) y * (A + x) * (s - A + x) =
      (A + x - y) * cubic (-s) t (-u) A * (x + y) * (A + y - s) * (s - A + x) -
        (-(A + y - x - s) * cubic s t u (A - s) * (A - y) * (A + x)) * (x + y) := by
  let J := -(2 * A - s) * y * (y - A) * (A + y - s)
  let G := -(2 * A - s) * x * (A + x) * (s - A + x)
  let B := (A + x - y) * (x + y) * (A + y - s) * (s - A + x)
  let L := (A + y - x - s) * (A - y) * (A + x) * (x + y)
  have h₀ : J * (x ^ 3 + s * x ^ 2) - G * (y ^ 3 - s * y ^ 2) =
      B * (A ^ 3 - s * A ^ 2) + L * ((A - s) ^ 3 + s * (A - s) ^ 2) := by
    unfold J G B L
    ring
  have h₁ : J * x - G * y = B * A + L * (A - s) := by unfold J G B L; ring
  have h₂ : J + G = -B + L := by unfold J G B L; ring
  calc
    _ = J * cubic s t u x - G * cubic (-s) t (-u) y := by unfold J G; ring
    _ = B * cubic (-s) t (-u) A + L * cubic s t u (A - s) := combine_cubics J G B L x y A s t u h₀ h₁ h₂
    _ = _ := by unfold B L; ring

private theorem difference_of_ratios (S A B C J G E : K)
    (hs : S ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (h : J * B - G * C = S * A * B * C - E * A) :
    J / (S * A * C) - G / (S * A * B) = 1 - E / (S * B * C) := by
  let D := S * A * B * C
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs ha) hb) hc
  have hJ : J / (S * A * C) = J * B / D := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hs ha) hc) hD).2
    unfold D
    ring
  have hG : G / (S * A * B) = G * C / D := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hs ha) hb) hD).2
    unfold D
    ring
  have hE : E / (S * B * C) = E * A / D := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hs hb) hc) hD).2
    unfold D
    ring
  rw [hJ, hG, hE, ← sub_div, ← div_self hD, ← sub_div]
  exact congrArg (fun value : K => value / D) h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem certificate_eq (hs : scale a b c d n ≠ 0) (ha : a + 2 * k ≠ 0)
    (hb : balanced a b c d n + k ≠ 0) (hc : a - balanced a b c d n + k ≠ 0) :
    nextCertificate a b c d n k - certificate a b c d n k = 1 - previousRatio a b c d n k := by
  let S := scale a b c d n
  let A := a + 2 * k
  let B := balanced a b c d n + k
  let C := a - balanced a b c d n + k
  let J := slope a b c d n * (a + k) * (b + k) * (c + k) * (d + k) * (k - n - 1)
  let G := slope a b c d n * k * (a - b + k) * (a - c + k) * (a - d + k) * (upper a n + k)
  let E := -balanced a b c d n * (upper a n - b - c) * (upper a n - b - d) *
    (upper a n - c - d) * (n + 1 - k) * (upper a n + k)
  change J / (S * A * C) - G / (S * A * B) = 1 - E / (S * B * C)
  apply difference_of_ratios S A B C J G E hs ha hb hc
  let x := k
  let y := a + k
  let z := upper a n
  let s := b + c + d
  let t := b * c + b * d + c * d
  let u := b * c * d
  have hS : S = (z + x - y) * cubic (-s) t (-u) z := by
    change (n + 1) * (z - b) * (z - c) * (z - d) = _
    rw [← cubic_neg_eq b c d z, show n + 1 = z + x - y by unfold z x y upper; ring]
    ring
  have hA : A = x + y := by unfold A x y; ring
  have hB : B = z + y - s := by unfold B balanced y s z; ring
  have hC : C = s - z + x := by unfold C balanced s z x; ring
  have hJ' : J = -(2 * z - s) * y * cubic s t u x * (y - z) := by
    rw [← cubic_eq b c d x]
    unfold J slope z s x y upper
    ring
  have hG' : G = -(2 * z - s) * x * cubic (-s) t (-u) y * (z + x) := by
    rw [← cubic_neg_eq b c d y]
    unfold G slope z s x y
    ring
  have hE' : E = -(z + y - x - s) * cubic s t u (z - s) * (z - y) * (z + x) := by
    rw [← cubic_eq b c d (z - s)]
    unfold E balanced z s x y upper
    ring
  rw [hS, hA, hB, hC, hJ', hG', hE']
  exact polynomial_certificate x y z s t u

private theorem telescope (g : ℕ → K) (m : ℕ) :
    (∑ k ∈ range m, (g (k + 1) - g k)) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Apply the certificate once both ratios for the normalized summand have
been verified. The support condition gives the endpoints of the telescope. -/
theorem normalized_sum (N : ℕ) (F : ℕ → ℕ → K)
    (hbase : F 0 0 = 1) (hzero : ∀ n k, n < k → F n k = 0)
    (hden : ∀ n k : ℕ, n < N → k ≤ n + 1 →
      scale a b c d n ≠ 0 ∧ a + 2 * (k : K) ≠ 0 ∧
      balanced a b c d n + k ≠ 0 ∧ a - balanced a b c d n + k ≠ 0)
    (hprev : ∀ n k : ℕ, n < N → k ≤ n + 1 →
      F n k = previousRatio a b c d n k * F (n + 1) k)
    (hnext : ∀ n k : ℕ, n < N → k ≤ n + 1 →
      certificate a b c d n (k + 1 : ℕ) * F (n + 1) (k + 1) =
        nextCertificate a b c d n k * F (n + 1) k) :
    (∑ k ∈ range (N + 1), F N k) = 1 := by
  have hind (m : ℕ) (hm : m ≤ N) : (∑ k ∈ range (m + 1), F m k) = 1 := by
    induction m with
    | zero => simpa using hbase
    | succ n ih =>
      let g (k : ℕ) := certificate a b c d (n : K) (k : K) * F (n + 1) k
      have hn : n < N := Nat.lt_of_succ_le hm
      have hg₀ : g 0 = 0 := by simp [g, certificate]
      have hg₁ : g (n + 2) = 0 := by simp [g, hzero (n + 1) (n + 2) (Nat.lt_succ_self _)]
      have hsum : (∑ k ∈ range (n + 2), (F (n + 1) k - F n k)) = 0 := by
        calc
          _ = ∑ k ∈ range (n + 2), (g (k + 1) - g k) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            obtain ⟨hs, ha, hb, hc⟩ := hden n k hn hk'
            unfold g
            rw [hnext n k hn hk', hprev n k hn hk', ← sub_mul, certificate_eq a b c d n k hs ha hb hc]
            ring
          _ = _ := by rw [telescope, hg₀, hg₁, sub_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ (f := F n),
        hzero n (n + 1) (Nat.lt_succ_self n), add_zero, ih (Nat.le_of_lt hn), sub_eq_zero] at hsum
      exact hsum
  exact hind N le_rfl

end

end A176477.Dougall

namespace A176477.Dougall

open Finset

section
variable {K : Type*} [Field K]

def rising (x : K) : ℕ → K
  | 0 => 1
  | m + 1 => rising x m * (x + m)

@[simp] theorem rising_zero (x : K) : rising x 0 = 1 := rfl

theorem rising_succ (x : K) (m : ℕ) : rising x (m + 1) = rising x m * (x + m) := rfl

theorem rising_shift (x : K) (m : ℕ) : x * rising (x + 1) m = rising x m * (x + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, rising_succ, ← mul_assoc, ih]
    push_cast
    ring

theorem rising_ne_zero (x : K) (m : ℕ) (h : ∀ j : ℕ, j < m → x + j ≠ 0) : rising x m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ]
    exact mul_ne_zero (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h m (Nat.lt_succ_self m))

variable (a b c d : K)

def numeratorTerm (n k : ℕ) : K :=
  (-1)^k * (n.choose k : K) * (a + 2 * (k : K)) * rising a k * rising b k * rising c k *
    rising d k * rising (1 + 2 * a - b - c - d + n) k

def denominatorTerm (n k : ℕ) : K :=
  a * rising (1 + a - b) k * rising (1 + a - c) k * rising (1 + a - d) k *
    rising (b + c + d - a - n) k * rising (1 + a + n) k

def closedNumerator (n : ℕ) : K :=
  rising (1 + a) n * rising (1 + a - b - c) n * rising (1 + a - b - d) n * rising (1 + a - c - d) n

def closedDenominator (n : ℕ) : K :=
  rising (1 + a - b) n * rising (1 + a - c) n * rising (1 + a - d) n * rising (1 + a - b - c - d) n

def normalizedTerm (n k : ℕ) : K :=
  (numeratorTerm a b c d n k * closedDenominator a b c d n) /
    (denominatorTerm a b c d n k * closedNumerator a b c d n)

theorem normalized_base (ha : a ≠ 0) : normalizedTerm a b c d 0 0 = 1 := by
  simp [normalizedTerm, numeratorTerm, denominatorTerm, closedNumerator, closedDenominator, ha]

theorem normalized_support (n k : ℕ) (h : n < k) : normalizedTerm a b c d n k = 0 := by
  simp [normalizedTerm, numeratorTerm, Nat.choose_eq_zero_of_lt h]

theorem choose_step_row (n k : ℕ) (hk : k ≤ n + 1) :
    ((n : K) + 1) * (n.choose k : K) =
      ((n : K) + 1 - (k : K)) * ((n + 1).choose k : K) := by
  have h := congrArg (fun x : ℕ => (x : K)) (Nat.choose_mul_succ_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  simpa only [mul_comm] using h

theorem choose_step_col (n k : ℕ) (hk : k ≤ n) :
    ((k : K) + 1) * (n.choose (k + 1) : K) = ((n : K) - (k : K)) * (n.choose k : K) := by
  have h := congrArg (fun x : ℕ => (x : K)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  simpa only [mul_comm] using h

theorem closed_numerator_step (n : ℕ) : closedNumerator a b c d (n + 1) =
    closedNumerator a b c d n * (1 + a + n) * (1 + a + n - b - c) *
      (1 + a + n - b - d) * (1 + a + n - c - d) := by
  simp only [closedNumerator, rising_succ]
  ring

theorem closed_denominator_step (n : ℕ) : closedDenominator a b c d (n + 1) =
    closedDenominator a b c d n * (1 + a + n - b) * (1 + a + n - c) * (1 + a + n - d) *
      (1 + a + n - b - c - d) := by
  simp only [closedDenominator, rising_succ]
  ring

theorem numerator_row (n k : ℕ) (hk : k ≤ n + 1) :
    ((n : K) + 1) * (1 + 2 * a - b - c - d + n + k) * numeratorTerm a b c d n k =
      (1 + 2 * a - b - c - d + n) * ((n : K) + 1 - k) * numeratorTerm a b c d (n + 1) k := by
  let e := 1 + 2 * a - b - c - d + (n : K)
  let common := (-1 : K)^k * (a + 2 * (k : K)) * rising a k * rising b k * rising c k * rising d k
  have hcommon (m : ℕ) : numeratorTerm a b c d m k =
      common * (m.choose k : K) * rising (1 + 2 * a - b - c - d + m) k := by
    unfold numeratorTerm common
    ring
  rw [hcommon, hcommon, Nat.cast_add, Nat.cast_one]
  rw [show 1 + 2 * a - b - c - d + ((n : K) + 1) = e + 1 by unfold e; ring]
  change ((n : K) + 1) * (e + k) * (common * (n.choose k : K) * rising e k) =
    e * ((n : K) + 1 - k) * (common * ((n + 1).choose k : K) * rising (e + 1) k)
  calc
    _ = common * (((n : K) + 1) * (n.choose k : K)) * (rising e k * (e + k)) := by ring
    _ = _ := by rw [choose_step_row n k hk, ← rising_shift]; ring

theorem denominator_row (n k : ℕ) :
    (b + c + d - a - n - 1 + k) * (1 + a + n) * denominatorTerm a b c d (n + 1) k =
      (b + c + d - a - n - 1) * (1 + a + n + k) * denominatorTerm a b c d n k := by
  let q := b + c + d - a - (n : K) - 1
  let A := 1 + a + (n : K)
  let common := a * rising (1 + a - b) k * rising (1 + a - c) k * rising (1 + a - d) k
  have h₀ : denominatorTerm a b c d n k = common * rising (q + 1) k * rising A k := by
    have hq : q + 1 = b + c + d - a - (n : K) := by unfold q; ring
    rw [hq]
    rfl
  have h₁ : denominatorTerm a b c d (n + 1) k = common * rising q k * rising (A + 1) k := by
    have hq : b + c + d - a - ((n + 1 : ℕ) : K) = q := by unfold q; push_cast; ring
    have hA : 1 + a + ((n + 1 : ℕ) : K) = A + 1 := by unfold A; push_cast; ring
    unfold denominatorTerm
    rw [hq, hA]
  rw [h₀, h₁]
  change (q + k) * A * (common * rising q k * rising (A + 1) k) =
    q * (A + k) * (common * rising (q + 1) k * rising A k)
  calc
    _ = common * (rising q k * (q + k)) * (A * rising (A + 1) k) := by ring
    _ = _ := by rw [← rising_shift q k, rising_shift A k]; ring

theorem numerator_col (n k : ℕ) (hk : k ≤ n) :
    ((k : K) + 1) * (a + 2 * (k : K)) * numeratorTerm a b c d n (k + 1) =
      (a + 2 * (k : K) + 2) * (a + k) * (b + k) * (c + k) * (d + k) *
        (1 + 2 * a - b - c - d + n + k) * ((k : K) - n) * numeratorTerm a b c d n k := by
  simp only [numeratorTerm, rising_succ, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination (norm := ring) -((-1 : K)^k) * (a + 2 * (k : K)) * (a + 2 * (k : K) + 2) *
    (a + k) * (b + k) * (c + k) * (d + k) * (1 + 2 * a - b - c - d + n + k) *
    rising a k * rising b k * rising c k * rising d k * rising (1 + 2 * a - b - c - d + n) k *
    choose_step_col (K := K) n k hk

theorem denominator_col (n k : ℕ) : denominatorTerm a b c d n (k + 1) =
    denominatorTerm a b c d n k * (1 + a - b + k) * (1 + a - c + k) * (1 + a - d + k) *
      (b + c + d - a - n + k) * (1 + a + n + k) := by
  simp only [denominatorTerm, rising_succ]
  ring

def columnTop (n k : ℕ) : K :=
  (a + 2 * (k : K) + 2) * (a + k) * (b + k) * (c + k) * (d + k) *
    (1 + 2 * a - b - c - d + n + k) * ((k : K) - n)

def columnBottom (n k : ℕ) : K :=
  (((k : K) + 1) * (a + 2 * (k : K))) *
    ((1 + a - b + k) * (1 + a - c + k) * (1 + a - d + k) *
      (b + c + d - a - n + k) * (1 + a + n + k))

theorem normalized_col (n k : ℕ) (hk : k ≤ n) (h : ((k : K) + 1) * (a + 2 * (k : K)) ≠ 0) :
    normalizedTerm a b c d n (k + 1) =
      (columnTop a b c d n k / columnBottom a b c d n k) * normalizedTerm a b c d n k := by
  have hnum : numeratorTerm a b c d n (k + 1) =
      columnTop a b c d n k * numeratorTerm a b c d n k / (((k : K) + 1) * (a + 2 * (k : K))) := by
    apply (eq_div_iff h).2
    rw [mul_comm]
    exact numerator_col a b c d n k hk
  unfold normalizedTerm columnBottom
  rw [hnum, denominator_col]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

def rowNumFactor (n k : ℕ) : K :=
  (1 + 2 * a - b - c - d + n) * ((n : K) + 1 - k) /
    (((n : K) + 1) * (1 + 2 * a - b - c - d + n + k))

def rowDenFactor (n k : ℕ) : K :=
  (b + c + d - a - n - 1) * (1 + a + n + k) /
    ((b + c + d - a - n - 1 + k) * (1 + a + n))

def rowClosedNumFactor (n : ℕ) : K :=
  (1 + a + n) * (1 + a + n - b - c) * (1 + a + n - b - d) * (1 + a + n - c - d)

def rowClosedDenFactor (n : ℕ) : K :=
  (1 + a + n - b) * (1 + a + n - c) * (1 + a + n - d) * (1 + a + n - b - c - d)

private theorem row_algebra (N D Q R u v M L : K) (hv : v ≠ 0) (hM : M ≠ 0) (hL : L ≠ 0) :
    u * N * R / (D * Q) = u * v * M / L * ((N * (R * L)) / ((v * D) * (Q * M))) := by
  symm
  calc
    _ = (u * N * R / (D * Q)) * (v * v⁻¹) * (M * M⁻¹) * (L * L⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hv, mul_inv_cancel₀ hM, mul_inv_cancel₀ hL]; simp

theorem normalized_row (n k : ℕ) (hk : k ≤ n + 1)
    (hN : ((n : K) + 1) * (1 + 2 * a - b - c - d + n + k) ≠ 0)
    (hD : (b + c + d - a - n - 1 + k) * (1 + a + n) ≠ 0)
    (hv : rowDenFactor a b c d n k ≠ 0) (hM : rowClosedNumFactor a b c d n ≠ 0)
    (hL : rowClosedDenFactor a b c d n ≠ 0) :
    normalizedTerm a b c d n k =
      (rowNumFactor a b c d n k * rowDenFactor a b c d n k * rowClosedNumFactor a b c d n /
        rowClosedDenFactor a b c d n) * normalizedTerm a b c d (n + 1) k := by
  have hnum : numeratorTerm a b c d n k = rowNumFactor a b c d n k * numeratorTerm a b c d (n + 1) k := by
    unfold rowNumFactor
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hN).2
    rw [mul_comm]
    simpa only [mul_assoc] using numerator_row a b c d n k hk
  have hden : denominatorTerm a b c d (n + 1) k = rowDenFactor a b c d n k * denominatorTerm a b c d n k := by
    unfold rowDenFactor
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hD).2
    rw [mul_comm]
    simpa only [mul_assoc] using denominator_row a b c d n k
  have hqn : closedNumerator a b c d (n + 1) = closedNumerator a b c d n * rowClosedNumFactor a b c d n := by
    rw [closed_numerator_step, rowClosedNumFactor]
    simp only [mul_assoc]
  have hqd : closedDenominator a b c d (n + 1) = closedDenominator a b c d n * rowClosedDenFactor a b c d n := by
    rw [closed_denominator_step, rowClosedDenFactor]
    simp only [mul_assoc]
  unfold normalizedTerm
  rw [hnum, hden, hqn, hqd]
  exact row_algebra _ _ _ _ _ _ _ _ hv hM hL

end

end A176477.Dougall

namespace A176477.Dougall

open Finset

section
variable {K : Type*} [Field K]

private theorem forward_cancel (X Y Z S L C : K) (hX : X ≠ 0) (hY : Y ≠ 0) :
    L * X / (S * Y) * (Y * C / (X * Z)) = L * C / (S * Z) := by
  calc
    _ = (L * C / (S * Z)) * (X * X⁻¹) * (Y * Y⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hX, mul_inv_cancel₀ hY, mul_one, mul_one]

private theorem row_cancel (e N k A q L M : K) (hA : A ≠ 0) (hq : q ≠ 0) :
    (e * (N - k) / (N * (e + k))) * (q * (A + k) / ((q + k) * A)) * (A * M) / (L * -q) =
      (-e * M * (N - k) * (A + k)) / ((N * L) * (e + k) * (q + k)) := by
  calc
    _ = ((-e * M * (N - k) * (A + k)) / ((N * L) * (e + k) * (q + k))) *
        (A * A⁻¹) * (q * q⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, neg_mul, mul_neg]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hA, mul_inv_cancel₀ hq, mul_one, mul_one]

variable (a b c d : K)

theorem row_factor (n k : ℕ) (hA : upper a n ≠ 0) (hq : a - balanced a b c d n ≠ 0) :
    rowNumFactor a b c d n k * rowDenFactor a b c d n k * rowClosedNumFactor a b c d n /
      rowClosedDenFactor a b c d n = previousRatio a b c d n k := by
  have he : (1 + 2 * a - b - c - d + n) = balanced a b c d n := by unfold balanced upper; ring
  have hq' : b + c + d - a - n - 1 = a - balanced a b c d n := by unfold balanced upper; ring
  have h1 : 1 + a + (n : K) - b - c - d = -(a - balanced a b c d n) := by unfold balanced upper; ring
  unfold rowNumFactor rowDenFactor rowClosedNumFactor rowClosedDenFactor previousRatio scale
  rw [he, hq', h1]
  simpa only [upper, mul_assoc] using row_cancel (balanced a b c d n) ((n : K) + 1) (k : K)
    (upper a n) (a - balanced a b c d n)
    ((upper a n - b) * (upper a n - c) * (upper a n - d))
    ((upper a n - b - c) * (upper a n - b - d) * (upper a n - c - d)) hA hq

def forwardX (n k : ℕ) : K :=
  ((k : K) + 1) * (1 + a - b + k) * (1 + a - c + k) * (1 + a - d + k) * (upper a n + 1 + k)

def forwardY (n k : ℕ) : K := (a + 2 * (k : K) + 2) * (balanced a b c d n + 1 + k)

theorem forward_factor (n k : ℕ) (hX : forwardX a b c d n k ≠ 0) (hY : forwardY a b c d n k ≠ 0) :
    certificate a b c d n (k + 1 : ℕ) *
      (columnTop a b c d (n + 1) k / columnBottom a b c d (n + 1) k) = nextCertificate a b c d n k := by
  let W := (a + k) * (b + k) * (c + k) * (d + k) * ((k : K) - n - 1)
  let Z := (a + 2 * (k : K)) * (a - balanced a b c d n + k)
  have hc : certificate a b c d n (k + 1 : ℕ) =
      slope a b c d n * forwardX a b c d n k / (scale a b c d n * forwardY a b c d n k) := by
    unfold certificate forwardX forwardY
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show a + 2 * ((k : K) + 1) = a + 2 * (k : K) + 2 by ring,
      show balanced a b c d n + ((k : K) + 1) = balanced a b c d n + 1 + k by ring]
    congr 1 <;> ring
  have htop : columnTop a b c d (n + 1) k = forwardY a b c d n k * W := by
    unfold columnTop forwardY W
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show 1 + 2 * a - b - c - d + ((n : K) + 1) + k = balanced a b c d n + 1 + k by
      unfold balanced upper; ring]
    ring
  have hbot : columnBottom a b c d (n + 1) k = forwardX a b c d n k * Z := by
    unfold columnBottom forwardX Z
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show b + c + d - a - ((n : K) + 1) + k = a - balanced a b c d n + k by
      unfold balanced upper; ring]
    rw [show 1 + a + ((n : K) + 1) + k = upper a n + 1 + k by unfold upper; ring]
    ring
  have hn : nextCertificate a b c d n k = slope a b c d n * W / (scale a b c d n * Z) := by
    unfold nextCertificate W Z
    simp only [mul_assoc]
  rw [hc, htop, hbot, hn]
  exact forward_cancel _ _ _ _ _ _ hX hY

structure StepDenominators (n k : ℕ) : Prop where
  scale_ne : scale a b c d n ≠ 0
  main_ne : a + 2 * (k : K) ≠ 0
  e_ne : balanced a b c d n + k ≠ 0
  q_ne : a - balanced a b c d n + k ≠ 0
  upper_ne : upper a n ≠ 0
  aq_ne : a - balanced a b c d n ≠ 0
  n_ne : (n : K) + 1 ≠ 0
  k_ne : (k : K) + 1 ≠ 0
  rowDen_ne : rowDenFactor a b c d n k ≠ 0
  rowClosedNum_ne : rowClosedNumFactor a b c d n ≠ 0
  rowClosedDen_ne : rowClosedDenFactor a b c d n ≠ 0
  forwardX_ne : forwardX a b c d n k ≠ 0
  forwardY_ne : forwardY a b c d n k ≠ 0

theorem evaluation (N : ℕ) (ha : a ≠ 0)
    (hstep : ∀ n k : ℕ, n < N → k ≤ n + 1 → StepDenominators a b c d n k)
    (hnum : closedNumerator a b c d N ≠ 0) (hden : closedDenominator a b c d N ≠ 0) :
    (∑ k ∈ range (N + 1), numeratorTerm a b c d N k / denominatorTerm a b c d N k) =
      closedNumerator a b c d N / closedDenominator a b c d N := by
  have hs : (∑ k ∈ range (N + 1), normalizedTerm a b c d N k) = 1 := by
    apply normalized_sum a b c d N _ (normalized_base a b c d ha) (normalized_support a b c d)
    · intro n k hn hk
      have h := hstep n k hn hk
      exact ⟨h.scale_ne, h.main_ne, h.e_ne, h.q_ne⟩
    · intro n k hn hk
      have h := hstep n k hn hk
      have he : (1 + 2 * a - b - c - d + n) = balanced a b c d n := by unfold balanced upper; ring
      have hq : b + c + d - a - n - 1 = a - balanced a b c d n := by unfold balanced upper; ring
      have hN : ((n : K) + 1) * (1 + 2 * a - b - c - d + n + k) ≠ 0 := by
        rw [he]
        exact mul_ne_zero h.n_ne h.e_ne
      have hD : (b + c + d - a - n - 1 + k) * (1 + a + n) ≠ 0 := by
        rw [hq]
        exact mul_ne_zero h.q_ne h.upper_ne
      rw [normalized_row a b c d n k hk hN hD h.rowDen_ne h.rowClosedNum_ne h.rowClosedDen_ne,
        row_factor a b c d n k h.upper_ne h.aq_ne]
    · intro n k hn hk
      have h := hstep n k hn hk
      rw [normalized_col a b c d (n + 1) k hk (mul_ne_zero h.k_ne h.main_ne), ← mul_assoc,
        forward_factor a b c d n k h.forwardX_ne h.forwardY_ne]
  let D := closedDenominator a b c d N
  let C := closedNumerator a b c d N
  let T (k : ℕ) := numeratorTerm a b c d N k / denominatorTerm a b c d N k
  have hterm (k : ℕ) : normalizedTerm a b c d N k = (D / C) * T k := by
    unfold normalizedTerm T D C
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hs
  apply (eq_div_iff hden).2
  change (∑ k ∈ range (N + 1), T k) * D = C
  calc
    _ = C * ((D / C) * (∑ k ∈ range (N + 1), T k)) := by
      rw [← mul_assoc, mul_div_cancel₀ D hnum, mul_comm]
    _ = _ := by rw [hs, mul_one]

end

end A176477.Dougall

namespace A176477.Dougall

open Finset

section
variable {K : Type*} [Field K]

theorem rising_prod (x : K) (k : ℕ) : rising x k = ∏ j ∈ range k, (x + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ, Finset.prod_range_succ, ih]

theorem rising_one (k : ℕ) : rising (1 : K) k = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem rising_neg_nat (n k : ℕ) (hk : k ≤ n) :
    rising (-(n : K)) k = (-1) ^ k * (k.factorial : K) * (n.choose k : K) := by
  rw [rising_prod]
  have hprod : (∏ j ∈ range k, ((n - j : ℕ) : K)) = (n.descFactorial k : K) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ = ∏ j ∈ range k, (-1 : K) * ((n - j : ℕ) : K) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.cast_sub (le_trans hj'.le hk)]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

theorem rising_quartet (z u i : K) (hi : i ^ 2 = -1) (k : ℕ) :
    rising (z + u) k * rising (z - u) k * rising (z + i * u) k * rising (z - i * u) k =
      ∏ j ∈ range k, ((z + (j : K)) ^ 4 - u ^ 4) := by
  simp only [rising_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have he := A176477.quartet (z + j) u i hi
  convert he using 1 <;> ring

theorem rising_scale (x s : K) (hs : s ≠ 0) (k : ℕ) :
    rising (x / s) k * s ^ k = ∏ j ∈ range k, (x + s * j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, pow_succ, Finset.prod_range_succ, ← ih]
    have h : (x / s + (k : K)) * s = x + s * k := by
      rw [add_mul, div_mul_cancel₀ _ hs, mul_comm s]
    linear_combination (norm := ring) rising (x / s) k * s ^ k * h

end

end A176477.Dougall

namespace A176477.Dougall

open Finset

def alpha (t : ℕ) : ℂ := ((3 * (t : ℝ) + 2 : ℝ) : ℂ)
def beta (t : ℕ) : ℂ := (((t : ℝ) + 1 : ℝ) : ℂ)
noncomputable def gamma (t : ℕ) : ℂ :=
  ((2 * (t : ℝ) + 3 / 2 : ℝ) : ℂ) + Complex.I * (((t : ℝ) + 1 / 2 : ℝ) : ℂ)
noncomputable def delta (t : ℕ) : ℂ :=
  ((2 * (t : ℝ) + 3 / 2 : ℝ) : ℂ) - Complex.I * (((t : ℝ) + 1 / 2 : ℝ) : ℂ)

private theorem ne_of_re_ne {a : ℂ} (ha : a.re ≠ 0) : a ≠ 0 := by
  intro h
  exact ha (by simp [h])

private theorem specializedDenominators (t n k : ℕ) (hn : n < t) :
    StepDenominators (alpha t) (beta t) (gamma t) (delta t) n k := by
  have hn' : (n : ℝ) < (t : ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ (t : ℝ) := by positivity
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  constructor
  all_goals try simp only [scale, rowDenFactor, rowClosedNumFactor, rowClosedDenFactor,
    forwardX, forwardY, upper, balanced]
  all_goals repeat' (first | apply div_ne_zero | apply mul_ne_zero)
  all_goals
    apply ne_of_re_ne
    simp [alpha, beta, gamma, delta, Complex.mul_re]
    intro h
    linarith

theorem specializedClosedNumerator (t : ℕ) :
    closedNumerator (alpha t) (beta t) (gamma t) (delta t) t ≠ 0 := by
  unfold closedNumerator
  repeat' apply mul_ne_zero
  all_goals
    apply rising_ne_zero
    intro j hj
    have hj' : (j : ℝ) < (t : ℝ) := by exact_mod_cast hj
    have hj₀ : 0 ≤ (j : ℝ) := by positivity
    have ht : 0 ≤ (t : ℝ) := by positivity
    apply ne_of_re_ne
    simp [alpha, beta, gamma, delta, Complex.mul_re]
    intro h
    linarith

theorem specializedClosedDenominator (t : ℕ) :
    closedDenominator (alpha t) (beta t) (gamma t) (delta t) t ≠ 0 := by
  unfold closedDenominator
  repeat' apply mul_ne_zero
  all_goals
    apply rising_ne_zero
    intro j hj
    have hj' : (j : ℝ) < (t : ℝ) := by exact_mod_cast hj
    have hj₀ : 0 ≤ (j : ℝ) := by positivity
    have ht : 0 ≤ (t : ℝ) := by positivity
    apply ne_of_re_ne
    simp [alpha, beta, gamma, delta, Complex.mul_re]
    intro h
    linarith

theorem specialized_evaluation (t : ℕ) :
    (∑ k ∈ range (t + 1), numeratorTerm (alpha t) (beta t) (gamma t) (delta t) t k /
      denominatorTerm (alpha t) (beta t) (gamma t) (delta t) t k) =
      closedNumerator (alpha t) (beta t) (gamma t) (delta t) t /
       closedDenominator (alpha t) (beta t) (gamma t) (delta t) t := by
  apply evaluation
  · apply ne_of_re_ne
    simp only [alpha, Complex.ofReal_re]
    positivity
  · intro n k hn _
    exact specializedDenominators t n k hn
  · exact specializedClosedNumerator t
  · exact specializedClosedDenominator t

end A176477.Dougall

namespace A176477.Dougall

open Finset

def deformedTerm (t k : ℕ) : ℚ :=
  let a : ℚ := 3 * (t : ℚ) + 2
  let u : ℚ := (t : ℚ) + 1 / 2
  let x : ℚ := 2 * (t : ℚ) + 3 / 2
  let y : ℚ := (t : ℚ) + 3 / 2
  let U := ∏ j ∈ range k, ((x + (j : ℚ)) ^ 4 - u ^ 4)
  let V := ∏ j ∈ range k, ((y + (j : ℚ)) ^ 4 - u ^ 4)
  (a + 2 * k) * rising (-(t : ℚ)) k * rising (2 * (t : ℚ) + 1) k * U /
    (a * rising (4 * (t : ℚ) + 3) k * rising ((t : ℚ) + 2) k * V)

private theorem cast_rising (z : ℚ) (k : ℕ) : ((rising z k : ℚ) : ℂ) = rising (z : ℂ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, rising_succ]
    push_cast
    rw [ih]

private theorem upper_quartic (t k : ℕ) :
    rising (alpha t) k * rising (beta t) k * rising (gamma t) k * rising (delta t) k =
      ∏ j ∈ range k, ((2 * (t : ℂ) + 3 / 2 + j) ^ 4 - ((t : ℂ) + 1 / 2) ^ 4) := by
  let x : ℂ := 2 * (t : ℂ) + 3 / 2
  let u : ℂ := (t : ℂ) + 1 / 2
  have ha : alpha t = x + u := by unfold alpha x u; push_cast; ring
  have hb : beta t = x - u := by unfold beta x u; push_cast; ring
  have hc : gamma t = x + Complex.I * u := by unfold gamma x u; push_cast; ring
  have hd : delta t = x - Complex.I * u := by unfold delta x u; push_cast; ring
  rw [ha, hb, hc, hd]
  exact rising_quartet x u Complex.I Complex.I_sq k

private theorem lower_quartic (t k : ℕ) :
    rising (1 : ℂ) k * rising (1 + alpha t - beta t) k * rising (1 + alpha t - gamma t) k *
      rising (1 + alpha t - delta t) k =
      ∏ j ∈ range k, (((t : ℂ) + 3 / 2 + j) ^ 4 - ((t : ℂ) + 1 / 2) ^ 4) := by
  let y : ℂ := (t : ℂ) + 3 / 2
  let u : ℂ := (t : ℂ) + 1 / 2
  have h1 : (1 : ℂ) = y - u := by unfold y u; ring
  have hb : 1 + alpha t - beta t = y + u := by unfold alpha beta y u; push_cast; ring
  have hc : 1 + alpha t - gamma t = y - Complex.I * u := by unfold alpha gamma y u; push_cast; ring
  have hd : 1 + alpha t - delta t = y + Complex.I * u := by unfold alpha delta y u; push_cast; ring
  rw [hb, hc, hd, show rising (1 : ℂ) k = rising (y - u) k from congrArg (rising · k) h1]
  calc
    _ = rising (y + u) k * rising (y - u) k * rising (y + Complex.I * u) k *
        rising (y - Complex.I * u) k := by ring
    _ = _ := rising_quartet y u Complex.I Complex.I_sq k

theorem deformedTerm_cast (t k : ℕ) (hk : k ≤ t) :
    (deformedTerm t k : ℂ) = numeratorTerm (alpha t) (beta t) (gamma t) (delta t) t k /
      denominatorTerm (alpha t) (beta t) (gamma t) (delta t) t k := by
  have ha : alpha t = 3 * (t : ℂ) + 2 := by unfold alpha; push_cast <;> rfl
  have he : 1 + 2 * alpha t - beta t - gamma t - delta t + (t : ℂ) = 2 * (t : ℂ) + 1 := by
    unfold alpha beta gamma delta; push_cast; ring
  have hq : beta t + gamma t + delta t - alpha t - (t : ℂ) = (t : ℂ) + 2 := by
    unfold alpha beta gamma delta; push_cast; ring
  have hA : 1 + alpha t + (t : ℂ) = 4 * (t : ℂ) + 3 := by rw [ha]; ring
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  symm
  rw [← mul_div_mul_right _ _ hfac]
  have hn : numeratorTerm (alpha t) (beta t) (gamma t) (delta t) t k * (k.factorial : ℂ) =
      (alpha t + 2 * (k : ℂ)) * rising (-(t : ℂ)) k * rising (2 * (t : ℂ) + 1) k *
        (rising (alpha t) k * rising (beta t) k * rising (gamma t) k * rising (delta t) k) := by
    unfold numeratorTerm
    rw [he, rising_neg_nat t k hk]
    ring
  have hd : denominatorTerm (alpha t) (beta t) (gamma t) (delta t) t k * (k.factorial : ℂ) =
      alpha t * rising (4 * (t : ℂ) + 3) k * rising ((t : ℂ) + 2) k *
        (rising (1 : ℂ) k * rising (1 + alpha t - beta t) k * rising (1 + alpha t - gamma t) k *
          rising (1 + alpha t - delta t) k) := by
    unfold denominatorTerm
    rw [hq, hA, rising_one]
    ring
  rw [hn, hd, upper_quartic, lower_quartic, ha]
  unfold deformedTerm
  push_cast [cast_rising]
  rfl

end A176477.Dougall

namespace A176477.Dougall

open Finset

section
variable {K : Type*} [CommRing K]

def evenLinear (p t : ℕ) (s : K) : K := ∏ j ∈ range t, (2 * ((j : K) + 1) + s * p)

def oddLinear (p t : ℕ) (s : K) : K := ∏ j ∈ range t, (2 * (j : K) + 1 + s * p)

def conjugateQuadratic (p t : ℕ) (s : K) : K :=
  ∏ j ∈ range t, ((2 * ((j : K) + 1) + s * p) ^ 2 + (p : K) ^ 2)

end

section
variable {K : Type*} [Field K] [CharZero K]

theorem odd_reflection (p t : ℕ) (h : p = 2 * t + 1) (s : K) :
    oddLinear p t s = (-1) ^ t * evenLinear p t (-1 - s) := by
  unfold oddLinear evenLinear
  rw [← Finset.prod_range_reflect (fun j => 2 * (j : K) + 1 + s * p) t]
  have hconst : (∏ _ ∈ range t, (-1 : K)) = (-1) ^ t := by simp
  rw [← hconst, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hp : (p : K) = 2 * (t : K) + 1 := by exact_mod_cast h
  rw [Nat.cast_sub (show j ≤ t - 1 by omega), Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one, hp]
  ring

theorem rising_evenLinear (p t : ℕ) (s : K) :
    rising (1 + s * p / 2) t * 2 ^ t = evenLinear p t s := by
  have hstart : 1 + s * p / 2 = (2 + s * p) / 2 := by ring
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  rw [hstart, rising_scale _ _ h2, evenLinear]
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem rising_oddLinear (p t : ℕ) (s : K) :
    rising ((1 + s * p) / 2) t * 2 ^ t = oddLinear p t s := by
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  rw [rising_scale _ _ h2, oddLinear]
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem even_conjugatePair (p t : ℕ) (s i : K) (hi : i ^ 2 = -1) :
    evenLinear p t (s + i) * evenLinear p t (s - i) = conjugateQuadratic p t s := by
  unfold evenLinear conjugateQuadratic
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  linear_combination (norm := ring) -((p : K) ^ 2) * hi

theorem rising_alphaShift (p t : ℕ) (h : p = 2 * t + 1) (s : K) :
    rising ((3 + s * p) / 2) t * 2 ^ t * (1 + s * p) = oddLinear p t s * ((1 + s) * p) := by
  have hs : (3 + s * p) / 2 = (1 + s * p) / 2 + 1 := by ring
  have hp : (p : K) = 2 * (t : K) + 1 := by exact_mod_cast h
  have hshift := rising_shift ((1 + s * p) / 2) t
  rw [hs, ← rising_oddLinear]
  linear_combination (norm := ring) 2 * 2 ^ t * hshift -
    rising ((1 + s * p) / 2) t * 2 ^ t * hp

theorem rising_minusPrime (p t : ℕ) (h : p = 2 * t + 1) :
    rising (-(p : K)) t * 2 ^ t * ((p : K) + 1) = evenLinear p t (-2) * (2 * (p : K)) := by
  have hs : 1 + (-2 : K) * p / 2 = -(p : K) + 1 := by ring
  rw [← rising_evenLinear, hs]
  have hp : (p : K) = 2 * (t : K) + 1 := by exact_mod_cast h
  have hshift := rising_shift (-(p : K)) t
  linear_combination (norm := ring) 2 * 2 ^ t * hshift - rising (-(p : K)) t * 2 ^ t * hp

end

end A176477.Dougall

namespace A176477.Dougall

open Finset

def rationalProduct (p t : ℕ) : ℚ :=
  evenLinear p t (-4 : ℚ) * evenLinear p t 0 * conjugateQuadratic p t (-1) /
    (evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t 1)

private theorem quotient_of_scaled {K : Type*} [Field K] (X Y M N S p A B : K)
    (hp : 2 * p ≠ 0) (hA : A ≠ 0) (hY : Y ≠ 0) (hN : N ≠ 0)
    (h₁ : X * S * A = 4 * p * M) (h₂ : Y * S * B = 2 * p * N) :
    X / Y = 2 * B / A * (M / N) := by
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hY (mul_ne_zero hA hN)).2
  apply mul_left_cancel₀ hp
  linear_combination (norm := ring) Y * B * h₁ - X * A * h₂

theorem specialized_closedNumerator (p t : ℕ) (hp : p = 2 * t + 1) :
    closedNumerator (alpha t) (beta t) (gamma t) (delta t) t * (2 : ℂ) ^ (4 * t) * (1 + 3 * (p : ℂ)) =
      (4 * (p : ℂ)) * (evenLinear p t (-4 : ℂ) * evenLinear p t 0 * conjugateQuadratic p t (-1)) := by
  let i := Complex.I
  let a := alpha t
  let b := beta t
  let c := gamma t
  let d := delta t
  have hp' : (p : ℂ) = 2 * (t : ℂ) + 1 := by exact_mod_cast hp
  have h₁ : 1 + a = (3 + 3 * (p : ℂ)) / 2 := by unfold a alpha; push_cast; rw [hp']; ring
  have h₂ : 1 + a - b - c = (1 + (-i) * (p : ℂ)) / 2 := by
    unfold a b c alpha beta gamma i
    push_cast
    rw [hp']
    ring
  have h₃ : 1 + a - b - d = (1 + i * (p : ℂ)) / 2 := by
    unfold a b d alpha beta delta i
    push_cast
    rw [hp']
    ring
  have h₄ : 1 + a - c - d = (1 + (-1) * (p : ℂ)) / 2 := by
    unfold a c d alpha gamma delta
    push_cast
    rw [hp']
    ring
  have hs₁ := rising_alphaShift p t hp (3 : ℂ)
  have hs₂ := rising_oddLinear p t (-i)
  have hs₃ := rising_oddLinear p t i
  have hs₄ := rising_oddLinear p t (-1 : ℂ)
  have hpow : (2 : ℂ) ^ (4 * t) = ((2 : ℂ) ^ t) ^ 4 := by rw [Nat.mul_comm, pow_mul]
  change closedNumerator a b c d t * _ * _ = _
  unfold closedNumerator
  rw [h₄, h₂, h₃, h₁, hpow]
  calc
    _ = (rising ((3 + 3 * (p : ℂ)) / 2) t * 2 ^ t * (1 + 3 * (p : ℂ))) *
        (rising ((1 + (-i) * (p : ℂ)) / 2) t * 2 ^ t) *
        (rising ((1 + i * (p : ℂ)) / 2) t * 2 ^ t) *
        (rising ((1 + (-1 : ℂ) * p) / 2) t * 2 ^ t) := by ring
    _ = ((-1 : ℂ) ^ t) ^ 4 * (4 * (p : ℂ)) *
        (evenLinear p t (-4 : ℂ) * evenLinear p t 0 *
          (evenLinear p t (-1 + i) * evenLinear p t (-1 - i))) := by
      rw [hs₁, hs₂, hs₃, hs₄, odd_reflection p t hp, odd_reflection p t hp,
        odd_reflection p t hp, odd_reflection p t hp]
      have hn : (-1 : ℂ) - 3 = -4 := by norm_num
      rw [hn, sub_neg_eq_add, sub_self]
      norm_num
      ring
    _ = _ := by
      rw [even_conjugatePair p t (-1) i Complex.I_sq, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num

theorem specialized_closedDenominator (p t : ℕ) (hp : p = 2 * t + 1) :
    closedDenominator (alpha t) (beta t) (gamma t) (delta t) t * (2 : ℂ) ^ (4 * t) * ((p : ℂ) + 1) =
      (2 * (p : ℂ)) * (evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t 1) := by
  let i := Complex.I
  let a := alpha t
  let b := beta t
  let c := gamma t
  let d := delta t
  have hp' : (p : ℂ) = 2 * (t : ℂ) + 1 := by exact_mod_cast hp
  have h₁ : 1 + a - b = 1 + 2 * (p : ℂ) / 2 := by unfold a b alpha beta; push_cast; rw [hp']; ring
  have h₂ : 1 + a - c = 1 + (1 - i) * (p : ℂ) / 2 := by
    unfold a c alpha gamma i
    push_cast
    rw [hp']
    ring
  have h₃ : 1 + a - d = 1 + (1 + i) * (p : ℂ) / 2 := by
    unfold a d alpha delta i
    push_cast
    rw [hp']
    ring
  have h₄ : 1 + a - b - c - d = -(p : ℂ) := by
    unfold a b c d alpha beta gamma delta
    push_cast
    rw [hp']
    ring
  have hpow : (2 : ℂ) ^ (4 * t) = ((2 : ℂ) ^ t) ^ 4 := by rw [Nat.mul_comm, pow_mul]
  change closedDenominator a b c d t * _ * _ = _
  unfold closedDenominator
  rw [h₄, h₁, h₂, h₃, hpow]
  calc
    _ = (rising (1 + 2 * (p : ℂ) / 2) t * 2 ^ t) *
        (rising (1 + (1 - i) * (p : ℂ) / 2) t * 2 ^ t) *
        (rising (1 + (1 + i) * (p : ℂ) / 2) t * 2 ^ t) *
        (rising (-(p : ℂ)) t * 2 ^ t * ((p : ℂ) + 1)) := by ring
    _ = (2 * (p : ℂ)) * (evenLinear p t 2 * evenLinear p t (-2) *
        (evenLinear p t (1 + i) * evenLinear p t (1 - i))) := by
      rw [rising_evenLinear, rising_evenLinear, rising_evenLinear, rising_minusPrime p t hp]
      ring
    _ = _ := by rw [even_conjugatePair p t 1 i Complex.I_sq]

theorem rational_evaluation (p t : ℕ) (hp : p = 2 * t + 1) :
    (∑ k ∈ range (t + 1), deformedTerm t k) =
      2 * ((p : ℚ) + 1) / (1 + 3 * (p : ℚ)) * rationalProduct p t := by
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum]
  have ht : ∀ k ∈ range (t + 1), (deformedTerm t k : ℂ) =
      numeratorTerm (alpha t) (beta t) (gamma t) (delta t) t k /
        denominatorTerm (alpha t) (beta t) (gamma t) (delta t) t k :=
    fun k hk => deformedTerm_cast t k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Finset.sum_congr rfl ht, specialized_evaluation]
  unfold rationalProduct
  push_cast [evenLinear, conjugateQuadratic]
  have hNum := specialized_closedNumerator p t hp
  have hDen := specialized_closedDenominator p t hp
  have hY := Dougall.specializedClosedDenominator t
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hA : (1 + 3 * (p : ℂ)) ≠ 0 := by
    intro h
    apply absurd (congrArg Complex.re h)
    simp
    linarith
  have hB : ((p : ℂ) + 1) ≠ 0 := by
    intro h
    apply absurd (congrArg Complex.re h)
    simp
    linarith
  have hpC : (2 * (p : ℂ)) ≠ 0 := by exact_mod_cast (show 2 * p ≠ 0 by omega)
  have hS : (2 : ℂ) ^ (4 * t) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
  have hN : evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t (1 : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hDen
    exact (mul_ne_zero (mul_ne_zero hY hS) hB) hDen
  exact quotient_of_scaled _ _ _ _ _ _ _ _ hpC hA hY hN hNum hDen

end A176477.Dougall

namespace A176477.Dougall

open Finset

private theorem isUnit_one_add_of_pow_five {R : Type*} [CommRing R] (x : R) (hx : x ^ 5 = 0) :
    IsUnit (1 + x) := by
  let y := 1 - x + x ^ 2 - x ^ 3 + x ^ 4
  have hy : (1 + x) * y = 1 := by unfold y; linear_combination (norm := ring) hx
  exact ⟨⟨1 + x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private theorem scaled_even {R : Type*} [CommRing R] (p t : ℕ) (s : R) (f : ℕ → R)
    (hf : ∀ j ∈ range t, 2 * ((j : R) + 1) * f j = 1) :
    evenLinear p t s = evenLinear p t 0 * linearProduct (p : R) (range t) f s := by
  unfold evenLinear linearProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  linear_combination (norm := ring) -s * (p : R) * hf j hj

private theorem scaled_quadratic {R : Type*} [CommRing R] (p t : ℕ) (s : R) (f : ℕ → R)
    (hf : ∀ j ∈ range t, 2 * ((j : R) + 1) * f j = 1) :
    conjugateQuadratic p t s = (evenLinear p t 0) ^ 2 * quadraticProduct (p : R) (range t) f s := by
  unfold conjugateQuadratic evenLinear quadraticProduct
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  let e : R := 2 * ((j : R) + 1)
  have h₁ : e + s * (p : R) = e * (1 + s * (p : R) * f j) := by
    linear_combination (norm := ring) -s * (p : R) * hf j hj
  have h₂ : (p : R) = e * ((p : R) * f j) := by
    linear_combination (norm := ring) -(p : R) * hf j hj
  change (e + s * p) ^ 2 + (p : R) ^ 2 = (e + 0 * p) ^ 2 * _
  calc
    _ = (e * (1 + s * p * f j)) ^ 2 + (e * ((p : R) * f j)) ^ 2 := by rw [← h₁, ← h₂]
    _ = _ := by ring

private theorem scaled_double {R : Type*} [CommRing R] (p t : ℕ) (half : R) (f : ℕ → R)
    (hh : 2 * half = 1) (hf : ∀ j ∈ range t, 2 * ((j : R) + 1) * f j = 1) :
    (∏ j ∈ range t, (4 * ((j : R) + 1) - (p : R))) =
      2 ^ t * evenLinear p t 0 * linearProduct (p : R) (range t) f (-half) := by
  have hconst : (∏ _ ∈ range t, (2 : R)) = (2 : R) ^ t := by simp
  unfold evenLinear linearProduct
  rw [← hconst, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hh' := hf j hj
  linear_combination (norm := ring) (p : R) * (2 * half) * hh' + (p : R) * hh

private theorem centralBinom_shift {R : Type*} [CommRing R] (p t : ℕ) (h : p = 2 * t + 1) :
    (Nat.centralBinom p : R) * evenLinear p t 0 * evenLinear p t (-1) =
      2 * evenLinear p t 1 * evenLinear p t (-2) := by
  have hh := congrArg (fun n : ℕ => (n : R)) (centralBinom_product p (by omega))
  push_cast at hh
  have h₁ : (∏ j ∈ range (p - 1), ((j : R) + 1)) =
      evenLinear p t 0 * ((-1 : R)^t * evenLinear p t (-1)) := by
    have hsplit := prod_parity_reflect (fun n : ℕ => (n : R)) p t h
    have hpos : (∏ j ∈ range t, ((2 * (j + 1) : ℕ) : R)) = evenLinear p t 0 := by
      unfold evenLinear
      push_cast
      simp
    have hneg : (∏ j ∈ range t, ((p - 2 * (j + 1) : ℕ) : R)) =
        (-1 : R)^t * evenLinear p t (-1) := by
      have hconst : (∏ _ ∈ range t, (-1 : R)) = (-1 : R)^t := by simp
      unfold evenLinear
      rw [← hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [Nat.cast_sub (show 2 * (j + 1) ≤ p by omega)]
      push_cast
      ring
    rw [hpos, hneg] at hsplit
    simpa only [Nat.cast_add, Nat.cast_one] using hsplit
  have h₂ : (∏ j ∈ range (p - 1), ((p : R) + j + 1)) =
      evenLinear p t 1 * ((-1 : R)^t * evenLinear p t (-2)) := by
    have hsplit := prod_parity_reflect (fun n : ℕ => (p : R) + (n : R)) p t h
    have hpos : (∏ j ∈ range t, ((p : R) + ((2 * (j + 1) : ℕ) : R))) = evenLinear p t 1 := by
      unfold evenLinear
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    have hneg : (∏ j ∈ range t, ((p : R) + ((p - 2 * (j + 1) : ℕ) : R))) =
        (-1 : R)^t * evenLinear p t (-2) := by
      have hconst : (∏ _ ∈ range t, (-1 : R)) = (-1 : R)^t := by simp
      unfold evenLinear
      rw [← hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [Nat.cast_sub (show 2 * (j + 1) ≤ p by omega)]
      push_cast
      ring
    rw [hpos, hneg] at hsplit
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hsplit
  rw [h₁, h₂] at hh
  apply (isUnit_one.neg.pow t).mul_left_cancel
  linear_combination (norm := ring) hh

theorem modular_closed_product (p t : ℕ) (hp : p.Prime) (hbig : 5 < p) (ht : p = 2 * t + 1) :
    IsUnit (evenLinear p t (2 : ZMod (p ^ 5)) * evenLinear p t (-2) * conjugateQuadratic p t 1) ∧
      (Nat.centralBinom p : ZMod (p ^ 5)) ^ 7 *
        (evenLinear p t (-4) * evenLinear p t 0 * conjugateQuadratic p t (-1)) =
      (2 : ZMod (p ^ 5)) ^ 7 * 256 ^ (p - 1) *
        (evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t 1) := by
  let P : ZMod (p ^ 5) := p
  let half : ZMod (p ^ 5) := (2 : ZMod (p ^ 5))⁻¹
  let f (j : ℕ) : ZMod (p ^ 5) := ((2 * (j + 1) : ℕ) : ZMod (p ^ 5))⁻¹
  let B₀ : ZMod (p ^ 5) := evenLinear p t 0
  let F := linearProduct P (range t) f
  let J := quadraticProduct P (range t) f
  let C := (Nat.centralBinom p : ZMod (p ^ 5)) * half
  let G := (4 : ZMod (p ^ 5)) ^ (p - 1)
  have hP : P ^ 5 = 0 := by
    change (p : ZMod (p ^ 5)) ^ 5 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu (n : ℕ) (hn : 0 < n) (hnp : n < p) : IsUnit (n : ZMod (p ^ 5)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (5 : ℕ))).2
      (Nat.not_dvd_of_pos_of_lt hn hnp)
  have hhalf : 2 * half = 1 := by
    apply ZMod.mul_inv_of_unit
    simpa using hu 2 (by decide) (by omega)
  have hF (j : ℕ) (hj : j ∈ range t) : 2 * ((j : ZMod (p ^ 5)) + 1) * f j = 1 := by
    have hj' := mem_range.mp hj
    have h := ZMod.mul_inv_of_unit _ (hu (2 * (j + 1)) (by omega) (by omega))
    simpa only [f, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using h
  have hB₀ : IsUnit B₀ := by
    unfold B₀ evenLinear
    apply IsUnit.prod_iff.mpr
    intro j hj
    have hj' := mem_range.mp hj
    simp only [zero_mul, add_zero]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      hu (2 * (j + 1)) (by omega) (by omega)
  have hfe (s : ZMod (p ^ 5)) : evenLinear p t s = B₀ * F s := scaled_even p t s f hF
  have hfj (s : ZMod (p ^ 5)) : conjugateQuadratic p t s = B₀ ^ 2 * J s := scaled_quadratic p t s f hF
  have hfu (s : ZMod (p ^ 5)) : IsUnit (F s) := by
    unfold F linearProduct
    apply IsUnit.prod_iff.mpr
    intro j _
    apply isUnit_one_add_of_pow_five
    rw [mul_pow, mul_pow, hP, mul_zero, zero_mul]
  have hju (s : ZMod (p ^ 5)) : IsUnit (J s) := by
    unfold J quadraticProduct
    apply IsUnit.prod_iff.mpr
    intro j _
    let x := s * P * f j
    let y := P * f j
    have he : (1 + x)^2 + y^2 = 1 + P * (2 * (s * f j) + P * (s * f j)^2 + P * (f j)^2) := by
      unfold x y
      ring
    change IsUnit ((1 + x)^2 + y^2)
    rw [he]
    apply isUnit_one_add_of_pow_five
    rw [mul_pow, hP, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hfe 2, hfe (-2), hfj 1]
    exact ((hB₀.mul (hfu 2)).mul (hB₀.mul (hfu (-2)))).mul ((hB₀.pow 2).mul (hju 1))
  have hC : C * F (-1) = F 1 * F (-2) := by
    have hbase := centralBinom_shift (R := ZMod (p ^ 5)) p t ht
    change (Nat.centralBinom p : ZMod (p ^ 5)) * B₀ * evenLinear p t (-1) = _ at hbase
    rw [hfe (-1), hfe 1, hfe (-2)] at hbase
    have h : (Nat.centralBinom p : ZMod (p ^ 5)) * F (-1) = 2 * F 1 * F (-2) := by
      apply (hB₀.pow 2).mul_right_cancel
      linear_combination (norm := ring) hbase
    unfold C
    linear_combination (norm := ring) half * h + F 1 * F (-2) * hhalf
  have hG : G * F (-half) ^ 2 = F (-2) * F (-1) := by
    have htunit : IsUnit (∏ j ∈ range t, ((j : ZMod (p ^ 5)) + 1)) := by
      apply IsUnit.prod_iff.mpr
      intro j hj
      have hj' := mem_range.mp hj
      simpa only [Nat.cast_add, Nat.cast_one] using hu (j + 1) (by omega) (by omega)
    have hd := double_shift_product p t ht htunit
    have hb₁ : (∏ j ∈ range t, (2 * ((j : ZMod (p ^ 5)) + 1) - P)) = evenLinear p t (-1) := by
      simp [evenLinear, P, sub_eq_add_neg]
    have hb₂ : (∏ j ∈ range t, (2 * ((j : ZMod (p ^ 5)) + 1) - 2 * P)) = evenLinear p t (-2) := by
      unfold evenLinear P
      apply Finset.prod_congr rfl
      intro j _
      ring
    change (∏ j ∈ range t, (2 * ((j : ZMod (p ^ 5)) + 1) - P)) *
      (∏ j ∈ range t, (2 * ((j : ZMod (p ^ 5)) + 1) - 2 * P)) = _ at hd
    have hdouble := scaled_double p t half f hhalf hF
    rw [hb₁, hb₂, hfe (-1), hfe (-2), hdouble] at hd
    change (B₀ * F (-1)) * (B₀ * F (-2)) = 4 ^ t * (2 ^ t * B₀ * F (-half)) ^ 2 at hd
    have hscalar : (4 : ZMod (p ^ 5)) ^ t * ((2 : ZMod (p ^ 5)) ^ t)^2 = G := by
      have he : ((2 : ZMod (p ^ 5)) ^ t)^2 = (4 : ZMod (p ^ 5)) ^ t := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [he]
      unfold G
      rw [show p - 1 = t + t by omega, pow_add]
    apply (hB₀.pow 2).mul_right_cancel
    calc
      _ = (4 : ZMod (p ^ 5))^t * (2 ^ t * B₀ * F (-half)) ^ 2 := by rw [← hscalar]; ring
      _ = (B₀ * F (-1)) * (B₀ * F (-2)) := hd.symm
      _ = _ := by ring
  have hprod := harmonic_product_factors P half hP hhalf (range t) f
    (even_inverse_harmonic_relation p t hp hbig ht) (half_inverse_fourth p t hp hbig ht)
  have hclose := close_product (F (-4)) (J (-1)) (F 1) (F (-2)) (F (-half)) (F 2) (J 1) (F (-1)) C G
    (hfu (-1)) (hfu (-half)) hC hG hprod
  have hc : 2 * C = (Nat.centralBinom p : ZMod (p ^ 5)) := by
    unfold C
    linear_combination (norm := ring) (Nat.centralBinom p : ZMod (p ^ 5)) * hhalf
  have hg : G ^ 4 = (256 : ZMod (p ^ 5)) ^ (p - 1) := by
    unfold G
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hfe (-4), hfe 2, hfe (-2), hfj (-1), hfj 1, ← hg, ← hc]
  change (2 * C)^7 * ((B₀ * F (-4)) * B₀ * (B₀^2 * J (-1))) =
    2^7 * G^4 * ((B₀ * F 2) * (B₀ * F (-2)) * (B₀^2 * J 1))
  linear_combination (norm := ring) (2 : ZMod (p ^ 5)) ^ 7 * B₀ ^ 4 * hclose

end A176477.Dougall

namespace A176477.Dougall

open Finset

def intUpperQuartic (p k m : ℕ) : ℤ :=
  ∏ j ∈ range k, ((2 * (p : ℤ) + 1 + 2 * j) ^ 4 - (m : ℤ) * (p : ℤ)^4)

def intLowerQuartic (p k m : ℕ) : ℤ :=
  ∏ j ∈ range k, (((p : ℤ) + 2 + 2 * j) ^ 4 - (m : ℤ) * (p : ℤ)^4)

def rationalQuartic (p k m : ℕ) (z : ℚ) : ℚ :=
  ∏ j ∈ range k, ((z + j)^4 - (m : ℚ) * ((p : ℚ) / 2)^4)

private theorem scaleUpperQuartic (p k m : ℕ) :
    (intUpperQuartic p k m : ℚ) = 2 ^ (4 * k) * rationalQuartic p k m ((p : ℚ) + 1 / 2) := by
  have hc : (∏ _ ∈ range k, ((2 : ℚ) ^ 4)) = (2 : ℚ) ^ (4 * k) := by simp [pow_mul]
  unfold intUpperQuartic rationalQuartic
  rw [Int.cast_prod, ← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  ring

private theorem scaleLowerQuartic (p k m : ℕ) :
    (intLowerQuartic p k m : ℚ) = 2 ^ (4 * k) * rationalQuartic p k m (1 + (p : ℚ) / 2) := by
  have hc : (∏ _ ∈ range k, ((2 : ℚ) ^ 4)) = (2 : ℚ) ^ (4 * k) := by simp [pow_mul]
  unfold intLowerQuartic rationalQuartic
  rw [Int.cast_prod, ← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  ring

def commonNumerator (p t k : ℕ) : ℤ :=
  (3 * (p : ℤ) + 1 + 4 * k) * (∏ j ∈ range k, ((j : ℤ) - t)) *
    (∏ j ∈ range (k - 1), ((p : ℤ) + 1 + j)) * (if k = 0 ∨ k = t then 1 else (p : ℤ))

def commonDenominator (p t k : ℕ) : ℕ :=
  (3 * p + 1) * (∏ j ∈ range k, (2 * p + 1 + j)) *
    ∏ j ∈ range (min k (t - 1)), (t + 2 + j)

def rationalCommon (p t k : ℕ) : ℚ :=
  ((3 * (p : ℚ) + 1 + 4 * k) / (3 * (p : ℚ) + 1)) * rising (-(t : ℚ)) k * rising (p : ℚ) k /
    (rising (2 * (p : ℚ) + 1) k * rising ((t : ℚ) + 2) k)

def analyticSummand (p t k m : ℕ) : ℚ :=
  rationalCommon p t k * (rationalQuartic p k m ((p : ℚ) + 1 / 2) /
    rationalQuartic p k m (1 + (p : ℚ) / 2))

theorem rationalCommon_scaled (p t k : ℕ) (ht : 0 < t) (hp : p = 2 * t + 1) (hk : k ≤ t) :
    rationalCommon p t k = (commonNumerator p t k : ℚ) / (commonDenominator p t k : ℚ) := by
  have hneg (m : ℕ) : (∏ j ∈ range m, (-(t : ℚ) + (j : ℚ))) = ∏ j ∈ range m, ((j : ℚ) - t) := by
    apply Finset.prod_congr rfl
    intro j _
    ring
  cases k with
  | zero =>
    unfold rationalCommon commonNumerator commonDenominator
    push_cast
    simp [show (3 * (p : ℚ) + 1) ≠ 0 by positivity]
  | succ k =>
    have hstart : rising (p : ℚ) (k + 1) = (p : ℚ) * rising ((p : ℚ) + 1) k := by
      rw [rising_succ, rising_shift]
    by_cases hlast : k + 1 = t
    · have hden : rising ((t : ℚ) + 2) (k + 1) = rising ((t : ℚ) + 2) k * (p : ℚ) := by
        rw [rising_succ]
        congr 1
        exact_mod_cast (show t + 2 + k = p by omega)
      have hmin : min (k + 1) (t - 1) = k := by omega
      have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      have he : rationalCommon p t (k + 1) =
          ((commonNumerator p t (k + 1) : ℚ) / (commonDenominator p t (k + 1) : ℚ)) *
            ((p : ℚ) * (p : ℚ)⁻¹) := by
        unfold rationalCommon commonNumerator commonDenominator
        rw [hstart, hden, hmin, Nat.add_sub_cancel, if_pos (Or.inr hlast)]
        simp only [rising_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
          Nat.cast_prod, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat,
          Int.cast_natCast, Int.cast_prod, Int.cast_sub, hneg, div_eq_mul_inv, mul_inv_rev]
        ring
      simpa only [mul_inv_cancel₀ hn, mul_one] using he
    · have hmin : min (k + 1) (t - 1) = k + 1 := by omega
      unfold rationalCommon commonNumerator commonDenominator
      rw [hstart, hmin, Nat.add_sub_cancel, if_neg (by omega)]
      simp only [rising_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_prod, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_prod, Int.cast_sub]
      rw [hneg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem commonDenominator_unit (p t k : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    IsUnit (commonDenominator p t k : ZMod (p ^ 5)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu (n : ℕ) (hn : ((n : ℕ) : ZMod p) ≠ 0) : IsUnit (n : ZMod (p ^ 5)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (5 : ℕ))).2
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hn
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hnp
  unfold commonDenominator
  push_cast
  apply IsUnit.mul (IsUnit.mul ?_ ?_) ?_
  · have h := hu (3 * p + 1) (by simp)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  · apply IsUnit.prod_iff.mpr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hb : ((2 * p + 1 + j : ℕ) : ZMod p) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, mul_zero, zero_add, add_comm]
        using hsmall (j + 1) (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hu (2 * p + 1 + j) hb
  · apply IsUnit.prod_iff.mpr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hu (t + 2 + j) (hsmall _ (by omega) (by omega))

private theorem upper_nonzero (p t j : ℕ) (hpt : p = 2 * t + 1) (hj : j < t) :
    (2 * (p : ZMod p) + 1 + 2 * (j : ZMod p)) ≠ 0 := by
  rw [ZMod.natCast_self, mul_zero, zero_add, ← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one,
    ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem lower_nonzero (p t j : ℕ) (hpt : p = 2 * t + 1) (hj : j < t) :
    ((p : ZMod p) + 2 + 2 * (j : ZMod p)) ≠ 0 := by
  rw [ZMod.natCast_self, zero_add, ← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_add,
    ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem lowerQuartic_unit (p t k m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    IsUnit (intLowerQuartic p k m : ZMod (p ^ 5)) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [intLowerQuartic, Int.cast_prod]
  apply IsUnit.prod_iff.mpr
  intro j hj
  apply A176477.isUnit_of_nonzero_reduce p hp
  have h := lower_nonzero p t j hpt ((mem_range.mp hj).trans_le hk)
  push_cast
  simpa [ZMod.natCast_self] using pow_ne_zero (4 : ℕ) h

def intTermNum (p t k m : ℕ) : ℤ := commonNumerator p t k * intUpperQuartic p k m
def intTermDen (p t k m : ℕ) : ℤ := (commonDenominator p t k : ℤ) * intLowerQuartic p k m

theorem termDen_unit (p t k m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    IsUnit (intTermDen p t k m : ZMod (p ^ 5)) := by
  rw [intTermDen, Int.cast_mul, Int.cast_natCast]
  exact (commonDenominator_unit p t k hp hpt hk).mul (lowerQuartic_unit p t k m hp hpt hk)

noncomputable def localSummand (p t k m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    A176477.LocalIntegers p :=
  A176477.localFraction p (intTermNum p t k m) (intTermDen p t k m) (termDen_unit p t k m hp hpt hk)

theorem rationalSummand (p t k m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    A176477.ratHom p hp.one_lt (localSummand p t k m hp hpt hk) =
      (intTermNum p t k m : ℚ) / (intTermDen p t k m : ℚ) := by
  simp [localSummand]

theorem rationalSummand_analytic (p t k m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    A176477.ratHom p hp.one_lt (localSummand p t k m hp hpt hk) = analyticSummand p t k m := by
  rw [rationalSummand]
  unfold intTermNum intTermDen analyticSummand
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, scaleUpperQuartic, scaleLowerQuartic,
    rationalCommon_scaled p t k (by have := hp.two_le; omega) hpt hk]
  rw [div_mul_div_comm]
  let s : ℚ := 2 ^ (4 * k)
  let A : ℚ := commonNumerator p t k
  let B : ℚ := commonDenominator p t k
  let U : ℚ := rationalQuartic p k m ((p : ℚ) + 1 / 2)
  let V : ℚ := rationalQuartic p k m (1 + (p : ℚ) / 2)
  change A * (s * U) / (B * (s * V)) = A * U / (B * V)
  have hs : s ≠ 0 := by unfold s; positivity
  rw [show A * (s * U) = s * (A * U) by ring, show B * (s * V) = s * (B * V) by ring]
  exact mul_div_mul_left _ _ hs

theorem projectedSummands_agree (p t k : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) (hk : k ≤ t) :
    A176477.modHom p (localSummand p t k 0 hp hpt hk) =
      A176477.modHom p (localSummand p t k 1 hp hpt hk) := by
  unfold localSummand
  rw [A176477.modHom_fraction, A176477.modHom_fraction]
  let P : ZMod (p ^ 5) := p
  let U (j : ℕ) : ZMod (p ^ 5) := 2 * P + 1 + 2 * j
  let V (j : ℕ) : ZMod (p ^ 5) := P + 2 + 2 * j
  let C : ZMod (p ^ 5) := commonNumerator p t k
  let D : ZMod (p ^ 5) := commonDenominator p t k
  have hP : P ^ 5 = 0 := by
    change (p : ZMod (p ^ 5)) ^ 5 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdu (m : ℕ) (hm : m = 0 ∨ m = 1) :
      (intUpperQuartic p k m : ZMod (p ^ 5)) =
        if m = 0 then oldQuarticProduct (range k) U else newQuarticProduct P 1 (range k) U := by
    rcases hm with rfl | rfl <;>
      simp [intUpperQuartic, oldQuarticProduct, newQuarticProduct, P, U, Int.cast_prod]
  have hdv (m : ℕ) (hm : m = 0 ∨ m = 1) :
      (intLowerQuartic p k m : ZMod (p ^ 5)) =
        if m = 0 then oldQuarticProduct (range k) V else newQuarticProduct P 1 (range k) V := by
    rcases hm with rfl | rfl <;>
      simp [intLowerQuartic, oldQuarticProduct, newQuarticProduct, P, V, Int.cast_prod]
  have heq : C * (newQuarticProduct P 1 (range k) U * oldQuarticProduct (range k) V) =
      C * (oldQuarticProduct (range k) U * newQuarticProduct P 1 (range k) V) := by
    by_cases h0 : k = 0
    · simp [h0, newQuarticProduct, oldQuarticProduct]
    by_cases ht : k = t
    · subst k
      apply congrArg (fun a => C * a)
      apply endpointCrossProduct P 1 4 hP t U V (fun j => (U j)⁻¹) (fun j => (V j)⁻¹)
      · intro j hj
        apply ZMod.mul_inv_of_unit
        have hu := A176477.isUnit_of_nonzero_reduce p hp
          (2 * (p : ℤ) + 1 + 2 * (j : ℤ))
        push_cast at hu
        exact hu (upper_nonzero p t j hpt (mem_range.mp hj))
      · intro j hj
        apply ZMod.mul_inv_of_unit
        have hv := A176477.isUnit_of_nonzero_reduce p hp
          ((p : ℤ) + 2 + 2 * (j : ℤ))
        push_cast at hv
        exact hv (lower_nonzero p t j hpt (mem_range.mp hj))
      · intro j hj
        have hj' := mem_range.mp hj
        unfold U V P
        rw [Nat.cast_sub (show j ≤ t - 1 by omega), Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one]
        have hp' := congrArg (fun n : ℕ => (n : ZMod (p ^ 5))) hpt
        push_cast at hp'
        linear_combination (norm := ring) -hp'
    · let W : ZMod (p ^ 5) := (3 * (p : ZMod (p ^ 5)) + 1 + 4 * k) *
        (∏ j ∈ range k, ((j : ZMod (p ^ 5)) - t)) *
        (∏ j ∈ range (k - 1), ((p : ZMod (p ^ 5)) + 1 + j))
      have hc : C = W * P := by
        unfold C W P commonNumerator
        rw [if_neg (by simp [h0, ht])]
        push_cast <;> rfl
      rw [hc]
      simpa only [mul_assoc] using congrArg (fun x => W * x) (interiorCrossProduct P 1 hP (range k) U V)
  have hun : IsUnit (intTermDen p t k 0 : ZMod (p ^ 5)) := termDen_unit p t k 0 hp hpt hk
  have hvn : IsUnit (intTermDen p t k 1 : ZMod (p ^ 5)) := termDen_unit p t k 1 hp hpt hk
  have heq' : (intTermNum p t k 1 : ZMod (p ^ 5)) * (intTermDen p t k 0 : ZMod (p ^ 5)) =
      (intTermNum p t k 0 : ZMod (p ^ 5)) * (intTermDen p t k 1 : ZMod (p ^ 5)) := by
    unfold intTermNum intTermDen
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hdu 1 (Or.inr rfl), hdu 0 (Or.inl rfl), hdv 1 (Or.inr rfl), hdv 0 (Or.inl rfl)]
    simp only [if_pos rfl, if_neg one_ne_zero]
    change (C * newQuarticProduct P 1 (range k) U) * (D * oldQuarticProduct (range k) V) =
      (C * oldQuarticProduct (range k) U) * (D * newQuarticProduct P 1 (range k) V)
    linear_combination (norm := ring) D * heq
  apply (hun.mul hvn).mul_right_cancel
  calc
    _ = ((intTermNum p t k 0 : ZMod (p ^ 5)) * (intTermDen p t k 1 : ZMod (p ^ 5))) *
        ((intTermDen p t k 0 : ZMod (p ^ 5))⁻¹ * (intTermDen p t k 0 : ZMod (p ^ 5))) := by ring
    _ = (intTermNum p t k 1 : ZMod (p ^ 5)) * (intTermDen p t k 0 : ZMod (p ^ 5)) := by
      rw [ZMod.inv_mul_of_unit _ hun, mul_one, heq']
    _ = _ := by
      symm
      calc
        _ = ((intTermNum p t k 1 : ZMod (p ^ 5)) * (intTermDen p t k 0 : ZMod (p ^ 5))) *
            ((intTermDen p t k 1 : ZMod (p ^ 5))⁻¹ * (intTermDen p t k 1 : ZMod (p ^ 5))) := by ring
        _ = _ := by rw [ZMod.inv_mul_of_unit _ hvn, mul_one]

end A176477.Dougall

open Finset

namespace A176477

def polynomial (n : ℕ) : ℕ := 21 * n ^ 3 + 22 * n ^ 2 + 8 * n + 1

def scaledSum (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), polynomial k * Nat.centralBinom k ^ 7 * 256 ^ (n - k)

private theorem scaledSum_succ (n : ℕ) : scaledSum (n + 1) =
    256 * scaledSum n + polynomial (n + 1) * Nat.centralBinom (n + 1) ^ 7 := by
  unfold scaledSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

private theorem centralBinom_twice (n : ℕ) :
    Nat.centralBinom (n + 1) = 2 * (2 * (n + 1) - 1).choose (n + 1) := by
  rw [Nat.centralBinom, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    show (2 * n + 1) + 1 - 1 = 2 * n + 1 by omega, Nat.choose_succ_succ]
  have h := Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega)
  rw [show 2 * n + 1 - n = n + 1 by omega] at h
  simpa [h] using (two_mul ((2 * n + 1).choose n)).symm

theorem scaledSum_eq (n : ℕ) :
    (scaledSum (n + 1) : ℚ) = 16 * (2 * ((n + 1 : ℕ) : ℚ) + 1) ^ 3 *
      (Nat.centralBinom (n + 1) : ℚ) ^ 3 * OMA.S_oeis_a176477.a (n + 1) := by
  induction n with
  | zero => norm_num [scaledSum, polynomial, Nat.centralBinom, Finset.sum_range_succ,
      OMA.S_oeis_a176477.a]
  | succ n ih =>
    rw [scaledSum_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ih]
    have hc := congrArg (fun k : ℕ => (k : ℚ)) (Nat.succ_mul_centralBinom_succ (n + 1))
    push_cast at hc
    have hb := congrArg (fun k : ℕ => (k : ℚ)) (centralBinom_twice (n + 1))
    push_cast at hb
    have hp : (polynomial (n + 1 + 1) : ℚ) =
        21 * ((n + 2 : ℕ) : ℚ) ^ 3 + 22 * ((n + 2 : ℕ) : ℚ) ^ 2 +
        8 * ((n + 2 : ℕ) : ℚ) + 1 := by
      simp [polynomial]
      ring
    have hs : n + 1 + 1 = n + 2 := by omega
    rw [hs] at hc hb hp ⊢
    rw [hp, OMA.S_oeis_a176477.a]
    have hn : (2 * ((n + 2 : ℕ) : ℚ) + 1) ^ 3 ≠ 0 := by positivity
    rw [mul_right_comm (16 : ℚ) _ ((Nat.centralBinom (n + 2) : ℚ)^3),
      mul_assoc (16 * (Nat.centralBinom (n + 2) : ℚ)^3), mul_div_cancel₀ _ hn]
    have hc3 := congrArg (fun x : ℚ => x ^ 3) hc
    have hb4 := congrArg (fun x : ℚ => x ^ 4) hb
    push_cast
    linear_combination (norm := ring) -512 * OMA.S_oeis_a176477.a (n + 1) * hc3 +
      (21 * ((n : ℚ) + 2) ^ 3 + 22 * ((n : ℚ) + 2) ^ 2 + 8 * ((n : ℚ) + 2) + 1) *
      (Nat.centralBinom (n + 2) : ℚ) ^ 3 * hb4

theorem congruence_iff (p m : ℕ) (hp : 2 ≤ p) (hm : OMA.S_oeis_a176477.a (p - 1) = m) :
    ((p : ℤ) ^ 8 ∣ (scaledSum (p - 1) : ℤ) - (p : ℤ) ^ 3 * 256 ^ (p - 1)) ↔
      ((p : ℤ) ^ 5 ∣ 2 * (Nat.centralBinom p : ℤ) ^ 3 * m - 256 ^ (p - 1)) := by
  have hpred : p - 1 + 1 = p := by omega
  have hindex : p - 2 + 1 = p - 1 := by omega
  have hb := Nat.succ_mul_centralBinom_succ (p - 1)
  rw [hpred] at hb
  have hbc := congrArg (fun x : ℕ => (x : ℚ)) hb
  push_cast at hbc
  have hbc3 := congrArg (fun x : ℚ => x ^ 3) hbc
  have hsq : (scaledSum (p - 1) : ℚ) =
      (p : ℚ) ^ 3 * (2 * (Nat.centralBinom p : ℚ) ^ 3 * m) := by
    rw [← hindex, scaledSum_eq, hindex, hm]
    linear_combination (norm := ring) -2 * (m : ℚ) * hbc3
  have hsi : (scaledSum (p - 1) : ℤ) =
      (p : ℤ) ^ 3 * (2 * (Nat.centralBinom p : ℤ) ^ 3 * m) := by
    exact_mod_cast hsq
  rw [hsi, ← mul_sub, show (p : ℤ) ^ 8 = (p : ℤ) ^ 3 * (p : ℤ) ^ 5 by ring]
  exact mul_dvd_mul_iff_left (by positivity)

/-- The additional prime in Sun's paper version of the first congruence in A42. -/
theorem congruence_at_three : (3 : ℤ) ^ 8 ∣
    (scaledSum 2 : ℤ) - (3 : ℤ) ^ 3 * 256 ^ 2 := by
  norm_num [scaledSum, Finset.sum_range_succ, polynomial, Nat.centralBinom, Nat.choose]

end A176477

namespace A176477.Independent

open OMA.S_oeis_a176477 (a)

def coefficient (n : ℕ) : ℕ := 21 * n ^ 3 + 22 * n ^ 2 + 8 * n + 1

def binomial (n : ℕ) : ℕ := (2 * n - 1).choose n

def numeratorFactor (n : ℕ) : ℕ := coefficient n * binomial n ^ 4

def oddDenominator : ℕ → ℕ
  | 0 | 1 => 1
  | n + 2 => oddDenominator (n + 1) * (2 * (n + 2) + 1) ^ 3

def numerator : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => 32 * (n + 2) ^ 3 * numerator (n + 1) +
      numeratorFactor (n + 2) * oddDenominator (n + 1)

theorem denominator_odd (n : ℕ) : Odd (oddDenominator n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n _ ih =>
    rw [oddDenominator, Nat.odd_mul, Nat.odd_pow_iff (by decide : 3 ≠ 0)]
    exact ⟨ih, Nat.odd_iff.mpr (by omega)⟩

theorem denominator_pos (n : ℕ) : 0 < oddDenominator n := by
  have h := Nat.odd_iff.mp (denominator_odd n)
  omega

theorem cleared_recurrence (n : ℕ) : (oddDenominator n : ℚ) * a n = numerator n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [oddDenominator, a, numerator]
  | one => norm_num [oddDenominator, a, numerator]
  | more n _ ih =>
    rw [oddDenominator, a, numerator]
    unfold numeratorFactor coefficient binomial
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
    rw [← ih]
    ring

theorem recurrence_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      have ha : 0 < a (n + 1) := ih (by omega)
      change 0 < a (n + 2)
      rw [a]
      positivity

private theorem odd_centralBinom_iff_zero (n : ℕ) : Odd ((2 * n).choose n) ↔ n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    constructor
    · intro h
      have h₂ : 2 ∣ (2 * n.succ).choose n.succ := Nat.two_dvd_centralBinom_succ n
      have hz := Nat.mod_eq_zero_of_dvd h₂
      have ho := Nat.odd_iff.mp h
      exact False.elim ((by decide : (0 : ℕ) ≠ 1) (hz.symm.trans ho))
    · omega

private theorem odd_binomial_even_index (m : ℕ) (hm : 0 < m) :
    Odd (binomial (2 * m)) ↔ Odd (binomial m) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (2 * m) - 1) (k := 2 * m) (p := 2)
  have hk : 2 * m / 2 = m := by omega
  have ht : (2 * (2 * m) - 1) / 2 = 2 * m - 1 := by omega
  rw [hk, ht, show 2 * m % 2 = 0 by omega, Nat.choose_zero_right, one_mul] at hl
  simp only [Nat.odd_iff, binomial]
  rw [hl]

private theorem odd_binomial_odd_index (m : ℕ) :
    Odd (binomial (2 * m + 1)) ↔ m = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (2 * m + 1) - 1) (k := 2 * m + 1) (p := 2)
  rw [show (2 * (2 * m + 1) - 1) % 2 = 1 by omega,
    show (2 * (2 * m + 1) - 1) / 2 = 2 * m by omega,
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega,
    Nat.choose_self, one_mul] at hl
  unfold binomial
  rw [Nat.odd_iff, hl, ← Nat.odd_iff, odd_centralBinom_iff_zero]

theorem odd_binomial (n : ℕ) (hn : 0 < n) :
    Odd (binomial n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 2 = 0
    · let m := n / 2
      have hm : 0 < m := by dsimp [m]; omega
      have hlt : m < n := by dsimp [m]; omega
      have he : n = 2 * m := by dsimp [m]; omega
      rw [he, odd_binomial_even_index m hm, ih m hlt hm]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [hk, pow_succ, mul_comm]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk <;> omega
        | succ k =>
          rw [pow_succ, mul_comm (2 ^ k)] at hk
          exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide) hk⟩
    · let m := n / 2
      have he : n = 2 * m + 1 := by dsimp [m]; omega
      rw [he, odd_binomial_odd_index]
      constructor
      · intro hm
        exact ⟨0, by simp [hm]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk <;> omega
        | succ k => rw [pow_succ] at hk; omega

private theorem coefficient_odd (n : ℕ) : Odd (coefficient n) ↔ Even n := by
  have hpow : n ^ 3 ≡ n [MOD 2] := by
    change n ^ 3 % 2 = n % 2
    rw [Nat.pow_mod]
    have h : n % 2 < 2 := Nat.mod_lt n (by decide)
    interval_cases h₀ : n % 2 <;> decide
  have hcoeff : coefficient n ≡ n + 1 [MOD 2] := by
    have h21 : 21 ≡ 1 [MOD 2] := by decide
    have h22 : 22 ≡ 0 [MOD 2] := by decide
    have h8 : 8 ≡ 0 [MOD 2] := by decide
    have hh := (((h21.mul hpow).add (h22.mul (Nat.ModEq.refl (n ^ 2)))).add
      (h8.mul (Nat.ModEq.refl n))).add (Nat.ModEq.refl 1)
    simpa [coefficient] using hh
  rw [Nat.odd_iff, hcoeff, ← Nat.odd_iff, Nat.odd_add_one, Nat.not_odd_iff_even]

theorem numerator_odd (n : ℕ) (hn : 1 ≤ n) :
    Odd (numerator n) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  rcases n with _ | (_ | n)
  · omega
  · simp only [numerator, show ¬Odd (2 : ℕ) by decide, false_iff]
    rintro ⟨k, hk, he⟩
    cases k with
    | zero => omega
    | succ k => rw [pow_succ] at he; omega
  · have ha : Even (32 * (n + 2) ^ 3 * numerator (n + 1)) :=
      ((by decide : Even (32 : ℕ)).mul_right _).mul_right _
    rw [numerator, Nat.odd_add']
    simp only [ha, iff_true]
    rw [Nat.odd_mul, and_iff_left (denominator_odd _),
      numeratorFactor, Nat.odd_mul, Nat.odd_pow_iff (by decide : 4 ≠ 0),
      coefficient_odd, odd_binomial _ (by omega)]
    constructor
    · rintro ⟨_, k, hk⟩
      exact ⟨k, by cases k with | zero => simp at hk | succ k => omega, hk⟩
    · rintro ⟨k, hk, he⟩
      refine ⟨?_, k, he⟩
      cases k with
      | zero => omega
      | succ k => rw [he, pow_succ]; exact (by decide : Even (2 : ℕ)).mul_left _

theorem recurrence_parity (n m : ℕ) (hn : 1 ≤ n) (hm : a n = m) :
    Odd m ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  have ht := cleared_recurrence n
  rw [hm] at ht
  have he : oddDenominator n * m = numerator n := by exact_mod_cast ht
  rw [← numerator_odd n hn, ← he, Nat.odd_mul, and_iff_right (denominator_odd n)]

end A176477.Independent

namespace A176477.Independent

open OMA.S_oeis_a176477 (a)

def stepDivisor (n : ℕ) : ℕ := (2 * n + 1) ^ 3

def stepMultiplier (n : ℕ) : ℕ := 32 * n ^ 3

theorem step_mul (n : ℕ) (hn : 2 ≤ n) :
    (stepDivisor n : ℚ) * a n = (stepMultiplier n : ℚ) * a (n - 1) + numeratorFactor n := by
  rcases n with _ | (_ | n)
  · omega
  · omega
  · change (stepDivisor (n + 2) : ℚ) * a (n + 2) =
        (stepMultiplier (n + 2) : ℚ) * a (n + 2 - 1) + numeratorFactor (n + 2)
    rw [a, show n + 2 - 1 = n + 1 by omega]
    unfold stepDivisor stepMultiplier numeratorFactor coefficient binomial
    push_cast
    rw [mul_div_cancel₀ _ (show (2 * ((n : ℚ) + 2) + 1) ^ 3 ≠ 0 by positivity)]

theorem denominator_dvd_of_scaled (x : ℚ) (d : ℕ) (hd : 0 < d) (z : ℤ)
    (he : (d : ℚ) * x = z) : x.den ∣ d := by
  have hn : (d : ℚ) ≠ 0 := by positivity
  have hx : x = (z : ℚ) / d := (eq_div_iff hn).2 (by simpa [mul_comm] using he)
  have h := Rat.den_dvd z (d : ℤ)
  have hq : Rat.divInt z (d : ℤ) = x := by
    rw [hx]
    simp [Rat.divInt_eq_div]
  rw [hq] at h
  exact_mod_cast h

private theorem adjacent_coprime (n : ℕ) : (stepDivisor n).Coprime (stepMultiplier (n + 1)) := by
  have hodd : Odd (2 * n + 1) := Nat.odd_iff.mpr (by omega)
  have hleft : (2 * n + 1).Coprime 32 := by
    rw [show (32 : ℕ) = 2 ^ 5 by decide]
    exact (Nat.coprime_two_right.mpr hodd).pow_right _
  have hright : (2 * n + 1).Coprime (n + 1) := by
    have h₁ := Nat.gcd_dvd_left (2 * n + 1) (n + 1)
    have h₂ := Nat.gcd_dvd_right (2 * n + 1) (n + 1)
    have h₃ := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ 2) h₁
    rw [show 2 * (n + 1) - (2 * n + 1) = 1 by omega] at h₃
    exact Nat.dvd_one.mp h₃
  exact (hleft.mul_right (hright.pow_right 3)).pow_left 3

theorem odd_index_den_eq_one (t : ℕ) (ht : 0 < t) (u v : ℤ)
    (hu : a (2 * t) = u) (hv : a (2 * (t + 1)) = v) : (a (2 * t + 1)).den = 1 := by
  have hpre := step_mul (2 * t + 1) (by omega)
  rw [show 2 * t + 1 - 1 = 2 * t by omega, hu] at hpre
  have hpost := step_mul (2 * t + 1 + 1) (by omega)
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, hv,
    show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
    show 2 * (t + 1) = 2 * t + 1 + 1 by omega] at hpost
  have hpost' := (eq_sub_iff_add_eq).2 hpost.symm
  have h₁ := denominator_dvd_of_scaled (a (2 * t + 1)) (stepDivisor (2 * t + 1))
    (by unfold stepDivisor; positivity)
    ((stepMultiplier (2 * t + 1) : ℤ) * u + numeratorFactor (2 * t + 1)) (by push_cast; exact hpre)
  have h₂ := denominator_dvd_of_scaled (a (2 * t + 1)) (stepMultiplier (2 * t + 1 + 1))
    (by unfold stepMultiplier; positivity)
    ((stepDivisor (2 * t + 1 + 1) : ℤ) * v - numeratorFactor (2 * t + 1 + 1))
    (by push_cast; exact hpost')
  have hm := Nat.dvd_gcd h₁ h₂
  rw [(adjacent_coprime (2 * t + 1)).gcd_eq_one] at hm
  exact Nat.dvd_one.mp hm

theorem integrality_from_even (hEven : ∀ t : ℕ, ∃ z : ℤ, a (2 * t) = z)
    (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, 0 < m ∧ a n = m := by
  have hden : (a n).den = 1 := by
    rcases Nat.even_or_odd n with hnEven | hnOdd
    · rcases even_iff_exists_two_mul.mp hnEven with ⟨t, rfl⟩
      rcases hEven t with ⟨z, hz⟩
      rw [hz, Rat.den_intCast]
    · rcases odd_iff_exists_bit1.mp hnOdd with ⟨t, rfl⟩
      by_cases ht : t = 0
      · subst t
        norm_num [a]
      · rcases hEven t with ⟨u, hu⟩
        rcases hEven (t + 1) with ⟨v, hv⟩
        exact odd_index_den_eq_one t (Nat.pos_of_ne_zero ht) u v hu hv
  have ha : ((a n).num : ℚ) = a n := (Rat.den_eq_one_iff _).mp hden
  have hpos : 0 < (a n).num := by
    exact_mod_cast (ha.symm ▸ recurrence_pos n hn : 0 < ((a n).num : ℚ))
  refine ⟨(a n).num.toNat, Int.pos_iff_toNat_pos.mp hpos, ?_⟩
  calc
    a n = ((a n).num : ℚ) := ha.symm
    _ = ((a n).num.toNat : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm

end A176477.Independent

namespace A176477.Independent.EvenCertificate

open Finset

def affineProduct (x d : ℚ) (k : ℕ) : ℚ := ∏ j ∈ range k, (x + d * j)

@[simp] theorem affineProduct_zero (x d : ℚ) : affineProduct x d 0 = 1 := by simp [affineProduct]

theorem affineProduct_succ (x d : ℚ) (k : ℕ) :
    affineProduct x d (k + 1) = affineProduct x d k * (x + d * k) := by
  simp only [affineProduct, Finset.prod_range_succ]

theorem affineProduct_pos (x d : ℚ) (hx : 0 < x) (hd : 0 ≤ d) (k : ℕ) :
    0 < affineProduct x d k := by
  unfold affineProduct
  apply Finset.prod_pos
  intro j hj
  positivity

theorem affineProduct_add (x d : ℚ) (m k : ℕ) :
    affineProduct x d (m + k) = affineProduct x d m * affineProduct (x + d * m) d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = m + k + 1 by omega, affineProduct_succ, ih, affineProduct_succ]
    push_cast
    ring

theorem affineProduct_shift (x d : ℚ) (m k : ℕ) :
    affineProduct x d m * affineProduct (x + d * m) d k =
      affineProduct x d k * affineProduct (x + d * k) d m := by
  rw [← affineProduct_add, ← affineProduct_add, add_comm m k]

theorem affineProduct_shift_forward (x d : ℚ) (m k : ℕ) (h : affineProduct x d m ≠ 0) :
    affineProduct (x + d * m) d k =
      affineProduct x d k * (affineProduct (x + d * k) d m / affineProduct x d m) := by
  rw [← mul_div_assoc]
  exact (eq_div_iff h).2 (by rw [mul_comm _ (affineProduct x d m), affineProduct_shift])

theorem affineProduct_shift_backward (x d : ℚ) (m k : ℕ)
    (h : affineProduct (x + d * k) d m ≠ 0) :
    affineProduct x d k =
      affineProduct (x + d * m) d k * (affineProduct x d m / affineProduct (x + d * k) d m) := by
  rw [← mul_div_assoc]
  exact (eq_div_iff h).2 (by rw [mul_comm (affineProduct (x + d * m) d k), affineProduct_shift])

theorem affineProduct_one (x d : ℚ) : affineProduct x d 1 = x := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, affineProduct_succ]
  simp

theorem rising_one (k : ℕ) : affineProduct 1 1 k = (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affineProduct_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem rising_extend (x : ℚ) (k : ℕ) :
    affineProduct x 1 (k + 1) = x * affineProduct (x + 1) 1 k := by
  rw [show k + 1 = 1 + k by omega, affineProduct_add, affineProduct_one]
  simp

theorem rising_prefix_ne (x : ℚ) {n k : ℕ} (hk : k ≤ n) (hn : affineProduct x 1 n ≠ 0) :
    affineProduct x 1 k ≠ 0 := by
  rw [← Nat.add_sub_of_le hk, affineProduct_add] at hn
  exact left_ne_zero_of_mul hn

theorem rising_terminates (n : ℕ) : affineProduct (-(n : ℚ)) 1 (n + 1) = 0 := by
  rw [affineProduct_succ]
  simp

end A176477.Independent.EvenCertificate

namespace A176477.Independent.EvenCertificate

def scale (t : ℚ) : ℚ := (2 * t + 1) * (4 * t - 1) * (4 * t + 1)

def leftFactor (t k : ℚ) : ℚ := (k + 4 * t + 2) * (k + t + 1) * (2 * k + 2 * t + 1) ^ 4

def rightFactor (t k : ℚ) : ℚ := (k - t) * (k + 2 * t - 1) * (2 * k + 4 * t - 1) ^ 4

def denominator (t k : ℚ) : ℚ :=
  (k + 2 * t - 1) * (k + 2 * t) * (2 * k + 4 * t - 1) ^ 4 * (2 * k + 4 * t + 1) ^ 4

def leading (t : ℚ) : ℚ := (4 * t + 1) ^ 3 * (4 * t - 1) ^ 3

def lagProduct (t k : ℚ) : ℚ :=
  leftFactor t k * (k + 4 * t - 1) * (k + 4 * t) * (k + 4 * t + 1)

def certificate (t k : ℚ) : ℚ :=
  let c8 := ((((((-419840 * t + (260096)) * t + (-12288)) * t + (-18432)) * t + (2432)) * t + (384)) * t + (-64))
  let c7 := (((((((-7137280 * t + (5261312)) * t + (-729088)) * t + (-288768)) * t + (78208)) * t + (1664)) * t + (-1856)) * t + (128))
  let c6 := ((((((((-53145600 * t + (45699072)) * t + (-9794560)) * t + (-1762304)) * t + (860672)) * t + (-39424)) * t + (-17984)) * t + (2240)) * t + (-48))
  let c5 := (((((((((-226381824 * t + (223694848)) * t + (-62995456)) * t + (-4945920)) * t + (5047552)) * t + (-490752)) * t + (-98112)) * t + (18816)) * t + (-416)) * t + (-48))
  let c4 := ((((((((((-603310080 * t + (677107712)) * t + (-233505792)) * t + (-3429376)) * t + (18184448)) * t + (-2683392)) * t + (-334080)) * t + (100032)) * t + (-2856)) * t + (-680)) * t + (36))
  let c3 := (((((((((((-1029949440 * t + (1300621312)) * t + (-529308672)) * t + (17547264)) * t + (41830656)) * t + (-8507136)) * t + (-675840)) * t + (339840)) * t + (-15336)) * t + (-3624)) * t + (316)) * t + (0))
  let c2 := ((((((((((((-1099653120 * t + (1550245888)) * t + (-728410112)) * t + (53934080)) * t + (59891456)) * t + (-16058368)) * t + (-676864)) * t + (704000)) * t + (-49504)) * t + (-10064)) * t + (1288)) * t + (16)) * t + (-5))
  let c1 := (((((((((((((-670924800 * t + (1048739840)) * t + (-560838656)) * t + (63174656)) * t + (48350208)) * t + (-16658688)) * t + (-115968)) * t + (804864)) * t + (-84384)) * t + (-14000)) * t + (2712)) * t + (16)) * t + (-24)) * t + (1))
  let c0 := ((((((((((((((-178913280 * t + (308150272)) * t + (-185556992)) * t + (28073984)) * t + (16670720)) * t + (-7259136)) * t + (199680)) * t + (387072)) * t + (-57984)) * t + (-7392)) * t + (2224)) * t + (-32)) * t + (-28)) * t + (2)) * t + (0))
  ((((((((c8 * k + c7) * k + c6) * k + c5) * k + c4) * k + c3) * k + c2) * k + c1) * k + c0)

set_option maxHeartbeats 4000000 in
theorem polynomial_identity (t k : ℚ) :
    rightFactor t k * certificate t (k + 1) - leftFactor t k * certificate t k =
      scale t * leading t * (3 * t + 2 + 2 * k) * denominator t k +
        128 * t ^ 5 * (2 * t - 1) ^ 4 * (3 * t - 1 + 2 * k) * (k - t) * lagProduct t k := by
  unfold rightFactor leftFactor certificate scale leading denominator lagProduct leftFactor
  ring

end A176477.Independent.EvenCertificate

namespace A176477.Independent.EvenCertificate

def walk (t k : ℚ) : ℚ :=
  leftFactor t k * certificate t k / (scale t * denominator t k)

def nextRatio (t k : ℚ) : ℚ :=
  (k - t) * (k + 2 * t + 1) * (2 * k + 4 * t + 3) ^ 4 /
    ((k + 4 * t + 3) * (k + t + 2) * (2 * k + 2 * t + 3) ^ 4)

def lagContribution (t k : ℚ) : ℚ :=
  -(128 * t ^ 5 * (2 * t - 1) ^ 4 * (k - t) * lagProduct t k) /
    (scale t * denominator t k)

def recurrencePolynomial (x : ℚ) : ℚ := 21 * x ^ 3 + 22 * x ^ 2 + 8 * x + 1

def centralRatio (t : ℚ) : ℚ :=
  (2 * t) * (2 * t + 1) / (4 * (4 * t - 1) * (4 * t + 1))

def boundary (t : ℚ) : ℚ :=
  32 * (t + 1) * (32 * (2 * t) ^ 3 * recurrencePolynomial (2 * t - 1) * (centralRatio t) ^ 4 +
    (4 * t - 1) ^ 3 * recurrencePolynomial (2 * t) * ((2 * t + 1) / (2 * (4 * t + 1))) ^ 4)

theorem scale_pos (t : ℚ) (ht : 1 ≤ t) : 0 < scale t := by
  unfold scale
  have h : 0 < 4 * t - 1 := by linarith
  positivity

theorem denominator_pos (t k : ℚ) (ht : 1 ≤ t) (hk : 0 ≤ k) : 0 < denominator t k := by
  unfold denominator
  have h₁ : 0 < k + 2 * t - 1 := by linarith
  have h₂ : 0 < 2 * k + 4 * t - 1 := by linarith
  positivity

private theorem next_walk (t k : ℚ) (ht : 1 ≤ t) (hk : 0 ≤ k) :
    nextRatio t k * walk t (k + 1) =
      rightFactor t k * certificate t (k + 1) / (scale t * denominator t k) := by
  have hs := ne_of_gt (scale_pos t ht)
  have h₁ : k + 2 * t - 1 ≠ 0 := by linarith
  have h₂ : 2 * k + 4 * t - 1 ≠ 0 := by linarith
  unfold nextRatio walk leftFactor rightFactor denominator
  field_simp (disch := first | positivity | linarith | assumption)
  ring

theorem telescope_step (t k : ℚ) (ht : 1 ≤ t) (hk : 0 ≤ k) :
    nextRatio t k * walk t (k + 1) - walk t k =
      leading t * (3 * t + 2 + 2 * k) - lagContribution t k * (3 * t - 1 + 2 * k) := by
  have hd := mul_ne_zero (ne_of_gt (scale_pos t ht)) (ne_of_gt (denominator_pos t k ht hk))
  rw [next_walk t k ht hk]
  unfold walk lagContribution
  rw [← sub_div, polynomial_identity]
  rw [add_div]
  have hcancel :
      scale t * leading t * (3 * t + 2 + 2 * k) * denominator t k /
          (scale t * denominator t k) = leading t * (3 * t + 2 + 2 * k) := by
    rw [show scale t * leading t * (3 * t + 2 + 2 * k) * denominator t k =
      (leading t * (3 * t + 2 + 2 * k)) * (scale t * denominator t k) by ring]
    exact mul_div_cancel_right₀ _ hd
  rw [hcancel]
  ring

theorem telescope_start (t : ℚ) (ht : 1 ≤ t) : -(walk t 0) = boundary t := by
  unfold walk boundary centralRatio recurrencePolynomial
  have h₁ : 0 < 4 * t - 1 := by linarith
  have h₂ : 0 < 2 * t - 1 := by linarith
  unfold scale denominator leftFactor certificate
  field_simp (disch := first | positivity | linarith)
  ring

end A176477.Independent.EvenCertificate

namespace A176477.Independent.EvenCertificate

open Finset

def kernel (t : ℚ) (k : ℕ) : ℚ :=
  (affineProduct (-t) 1 k * affineProduct (2 * t + 1) 1 k * affineProduct (4 * t + 3) 2 k ^ 4) /
    (affineProduct (4 * t + 3) 1 k * affineProduct (t + 2) 1 k * affineProduct (2 * t + 3) 2 k ^ 4)

@[simp] theorem kernel_zero (t : ℚ) : kernel t 0 = 1 := by simp [kernel]

theorem kernel_terminates (t : ℕ) : kernel t (t + 1) = 0 := by
  have hz : affineProduct (-(t : ℚ)) 1 (t + 1) = 0 := by
    rw [affineProduct_succ]
    simp
  simp [kernel, hz]

theorem kernel_step (t : ℚ) (k : ℕ) (ht : 1 ≤ t) :
    kernel t (k + 1) = nextRatio t k * kernel t k := by
  have hx₀ : 0 < 4 * t + 3 := by positivity
  have hx₁ : 0 < t + 2 := by positivity
  have hx₂ : 0 < 2 * t + 3 := by positivity
  have h₀ := affineProduct_pos (4 * t + 3) 1 hx₀ (by norm_num) k
  have h₁ := affineProduct_pos (t + 2) 1 hx₁ (by norm_num) k
  have h₂ := affineProduct_pos (2 * t + 3) 2 hx₂ (by norm_num) k
  simp only [kernel, affineProduct_succ, one_mul]
  unfold nextRatio
  field_simp (disch := positivity)
  ring

def shiftRatio (t k : ℚ) : ℚ :=
  ((k - t) / (-t)) * ((2 * t - 1) * (2 * t) / ((k + 2 * t - 1) * (k + 2 * t))) *
    (((4 * t - 1) * (4 * t + 1)) / ((2 * k + 4 * t - 1) * (2 * k + 4 * t + 1))) ^ 4 *
    (((k + 4 * t - 1) * (k + 4 * t) * (k + 4 * t + 1) * (k + 4 * t + 2)) /
      ((4 * t - 1) * (4 * t) * (4 * t + 1) * (4 * t + 2))) *
    ((k + t + 1) / (t + 1)) * ((2 * k + 2 * t + 1) / (2 * t + 1)) ^ 4

private theorem affineProduct_two (x d : ℚ) : affineProduct x d 2 = x * (x + d) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, affineProduct_succ, affineProduct_one]
  simp

private theorem affineProduct_four (x d : ℚ) :
    affineProduct x d 4 = x * (x + d) * (x + 2 * d) * (x + 3 * d) := by
  rw [show (4 : ℕ) = (2 + 1) + 1 by decide, affineProduct_succ, affineProduct_succ, affineProduct_two]
  push_cast
  ring

theorem kernel_shift (t : ℚ) (k : ℕ) (ht : 2 ≤ t) :
    kernel (t - 1) k = shiftRatio t k * kernel t k := by
  have hk : (0 : ℚ) ≤ k := by positivity
  have hb : 0 < 2 * t - 1 + 1 * k := by linarith
  have hc : 0 < 4 * t - 1 + 2 * k := by linarith
  have hd : 0 < 4 * t - 1 := by linarith
  have he : 0 < t + 1 := by linarith
  have hf : 0 < 2 * t + 1 := by linarith
  have hx := affineProduct_shift_forward (-t) 1 1 k (by rw [affineProduct_one]; linarith)
  have hy := affineProduct_shift_backward (2 * t - 1) 1 2 k
    (ne_of_gt (affineProduct_pos _ _ hb (by norm_num) _))
  have hz := affineProduct_shift_backward (4 * t - 1) 2 2 k
    (ne_of_gt (affineProduct_pos _ _ hc (by norm_num) _))
  have hu := affineProduct_shift_backward (4 * t - 1) 1 4 k
    (ne_of_gt (affineProduct_pos _ _ (by linarith) (by norm_num) _))
  have hv := affineProduct_shift_backward (t + 1) 1 1 k
    (ne_of_gt (affineProduct_pos _ _ (by linarith) (by norm_num) _))
  have hw := affineProduct_shift_backward (2 * t + 1) 2 1 k
    (ne_of_gt (affineProduct_pos _ _ (by linarith) (by norm_num) _))
  simp only [Nat.cast_one, Nat.cast_ofNat, affineProduct_one, affineProduct_two, affineProduct_four] at hx hy hz hu hv hw
  have hxa : -(t - 1) = -t + 1 * 1 := by ring
  have hya : 2 * (t - 1) + 1 = 2 * t - 1 := by ring
  have hza : 4 * (t - 1) + 3 = 4 * t - 1 := by ring
  have hva : t - 1 + 2 = t + 1 := by ring
  have hwa : 2 * (t - 1) + 3 = 2 * t + 1 := by ring
  have hys : 2 * t - 1 + 1 * 2 = 2 * t + 1 := by ring
  have hzs : 4 * t - 1 + 2 * 2 = 4 * t + 3 := by ring
  have hus : 4 * t - 1 + 1 * 4 = 4 * t + 3 := by ring
  have hvs : t + 1 + 1 * 1 = t + 2 := by ring
  have hws : 2 * t + 1 + 2 * 1 = 2 * t + 3 := by ring
  rw [hys] at hy
  rw [hzs] at hz
  rw [hus] at hu
  rw [hvs] at hv
  rw [hws] at hw
  unfold kernel shiftRatio
  -- Freeze the shifted lower factors before rewriting the two copies of 4t - 1.
  calc
    _ =
      (affineProduct (-t + 1 * 1) 1 k * affineProduct (2 * t - 1) 1 k *
        affineProduct (4 * t - 1) 2 k ^ 4) /
        (affineProduct (4 * t - 1) 1 k * affineProduct (t + 1) 1 k * affineProduct (2 * t + 1) 2 k ^ 4) := by
      rw [hxa, hya, hza, hva, hwa]
    _ = _ := by
      rw [hx, hy, hz, hu, hv, hw]
      have hp₀ := affineProduct_pos (4 * t + 3) 1 (by positivity) (by norm_num) k
      have hp₁ := affineProduct_pos (t + 2) 1 (by positivity) (by norm_num) k
      have hp₂ := affineProduct_pos (2 * t + 3) 2 (by positivity) (by norm_num) k
      field_simp (disch := first | positivity | linarith)
      ring

def lagAmplitude (t : ℚ) : ℚ :=
  32 ^ 2 * (2 * t) ^ 3 * (2 * t - 1) ^ 3 * centralRatio t ^ 4 * ((t + 1) / t)

theorem lag_scaled (t k : ℚ) (ht : 2 ≤ t) (hk : 0 ≤ k) :
    lagAmplitude t * shiftRatio t k = lagContribution t k := by
  unfold lagAmplitude shiftRatio lagContribution lagProduct leftFactor denominator scale centralRatio
  have h₁ : 0 < 4 * t - 1 := by linarith
  have h₂ : 0 < 2 * t - 1 := by linarith
  have h₃ : 0 < 2 * k + 4 * t - 1 := by linarith
  have h₄ : 0 < k + 2 * t - 1 := by linarith
  field_simp (disch := first | positivity | linarith)
  ring

end A176477.Independent.EvenCertificate

namespace A176477.Independent.EvenCertificate

open Finset

def weightedTerm (t : ℚ) (k : ℕ) : ℚ := (3 * t + 2 + 2 * k) * kernel t k

def weightedSum (t : ℕ) : ℚ := ∑ k ∈ range (t + 1), weightedTerm t k

private theorem sum_differences (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range n, (f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem weightedSum_step (t : ℕ) (ht : 2 ≤ t) :
    leading t * weightedSum t - lagAmplitude t * weightedSum (t - 1) = boundary t := by
  have htq : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have ht1 : (1 : ℚ) ≤ t := by linarith
  have hlast : weightedTerm (↑(t - 1) : ℚ) t = 0 := by
    unfold weightedTerm
    have h := kernel_terminates (t - 1)
    rw [show t - 1 + 1 = t by omega] at h
    rw [h, mul_zero]
  have hlag : ∑ k ∈ range (t + 1), weightedTerm (↑(t - 1) : ℚ) k = weightedSum (t - 1) := by
    rw [Finset.sum_range_succ, hlast, add_zero, weightedSum, show t - 1 + 1 = t by omega]
  let accum (k : ℕ) : ℚ := walk t k * kernel t k
  calc
    _ = ∑ k ∈ range (t + 1),
        (leading t * weightedTerm t k - lagAmplitude t * weightedTerm (↑(t - 1) : ℚ) k) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlag, weightedSum]
    _ = ∑ k ∈ range (t + 1), (accum (k + 1) - accum k) := by
      apply Finset.sum_congr rfl
      intro k _
      have hkq : 0 ≤ (k : ℚ) := by positivity
      unfold accum weightedTerm
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, kernel_shift t k htq,
        kernel_step t k ht1]
      push_cast
      have h₁ := telescope_step t k ht1 hkq
      have h₂ := lag_scaled t k htq hkq
      linear_combination (norm := ring) -kernel t k * h₁ -
        (3 * (t : ℚ) - 1 + 2 * k) * kernel t k * h₂
    _ = boundary t := by
      rw [sum_differences]
      simp [accum, kernel_terminates, telescope_start t ht1]

end A176477.Independent.EvenCertificate

namespace A176477.Independent

open EvenCertificate

def amplitude (t : ℕ) : ℚ := (Nat.centralBinom (2 * t + 1) : ℚ) ^ 4 / (512 * ((t : ℚ) + 1))

def evenValue (t : ℕ) : ℚ := amplitude t * weightedSum t

end A176477.Independent

namespace A176477.Independent

open OMA.S_oeis_a176477 (a)
open EvenCertificate

private theorem central_previous (m : ℕ) :
    (Nat.centralBinom m : ℚ) =
      (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) / (2 * (2 * (m : ℚ) + 1)) := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.succ_mul_centralBinom_succ m)
  push_cast at h
  apply (eq_div_iff (by positivity)).2
  linear_combination (norm := ring) -h

private theorem central_even (t : ℕ) :
    (Nat.centralBinom (2 * t) : ℚ) =
      (Nat.centralBinom (2 * t + 1) : ℚ) * ((2 * (t : ℚ) + 1) / (2 * (4 * (t : ℚ) + 1))) := by
  rw [central_previous (2 * t), ← mul_div_assoc]
  push_cast
  ring

private theorem central_odd (t : ℕ) (ht : 1 ≤ t) :
    (Nat.centralBinom (2 * t - 1) : ℚ) = (Nat.centralBinom (2 * t + 1) : ℚ) * centralRatio t := by
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have h₁ : 0 < 4 * (t : ℚ) - 1 := by linarith
  rw [central_previous (2 * t - 1), show 2 * t - 1 + 1 = 2 * t by omega, central_even t]
  rw [Nat.cast_sub (show 1 ≤ 2 * t by omega)]
  push_cast
  unfold centralRatio
  field_simp (disch := first | positivity | linarith)
  ring

private theorem choose_half (n : ℕ) (hn : 1 ≤ n) :
    (binomial n : ℚ) = (Nat.centralBinom n : ℚ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hi : 1 + m = m + 1 := by omega
  rw [hi]
  have h₁ : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    simpa only [show 2 * m + 1 - m = m + 1 by omega] using
      (Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)).symm
  unfold Nat.centralBinom binomial
  have hpascal := Nat.choose_succ_succ (2 * m + 1) m
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.add_sub_cancel,
    hpascal, h₁, Nat.cast_add]
  ring

private theorem amplitude_lag (t : ℕ) (ht : 2 ≤ t) :
    amplitude t * lagAmplitude t =
      (stepMultiplier (2 * t) : ℚ) * (stepMultiplier (2 * t - 1) : ℚ) * amplitude (t - 1) := by
  have htq : (2 : ℚ) ≤ t := by exact_mod_cast ht
  unfold amplitude stepMultiplier lagAmplitude
  rw [show 2 * (t - 1) + 1 = 2 * t - 1 by omega, central_odd t (by omega),
    Nat.cast_sub (by omega : 1 ≤ t)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * t)]
  field_simp (disch := first | positivity | linarith)
  ring

private theorem forcing_normalization (t : ℕ) (ht : 1 ≤ t) :
    amplitude t * boundary t =
      (stepMultiplier (2 * t) : ℚ) * numeratorFactor (2 * t - 1) +
      (stepDivisor (2 * t - 1) : ℚ) * numeratorFactor (2 * t) := by
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have h₁ : 0 < 4 * (t : ℚ) - 1 := by linarith
  unfold amplitude boundary stepDivisor stepMultiplier numeratorFactor coefficient recurrencePolynomial
  push_cast
  rw [choose_half _ (by omega), choose_half _ (by omega), central_even t, central_odd t ht,
    Nat.cast_sub (by omega : 1 ≤ 2 * t)]
  push_cast
  field_simp (disch := first | positivity | linarith)
  ring

private theorem step_two (n : ℕ) (hn : 3 ≤ n) :
    (stepDivisor n : ℚ) * (stepDivisor (n - 1) : ℚ) * a n -
      (stepMultiplier n : ℚ) * (stepMultiplier (n - 1) : ℚ) * a (n - 2) =
      (stepMultiplier n : ℚ) * numeratorFactor (n - 1) +
      (stepDivisor (n - 1) : ℚ) * numeratorFactor n := by
  have hn₀ := step_mul n (by omega)
  have hn₁ := step_mul (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hn₁
  linear_combination (norm := ring) (stepDivisor (n - 1) : ℚ) * hn₀ + (stepMultiplier n : ℚ) * hn₁

theorem evenValue_eq (t : ℕ) (ht : 1 ≤ t) : evenValue t = a (2 * t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht₀ : t = 0
    · subst t
      norm_num [evenValue, amplitude, weightedSum, weightedTerm, kernel, affineProduct, a,
        Finset.sum_range_succ, Finset.prod_range_succ, Nat.centralBinom, Nat.choose]
    · have ht₂ : 2 ≤ t + 1 := by omega
      have htq : (2 : ℚ) ≤ (t + 1 : ℕ) := by exact_mod_cast ht₂
      have hs := weightedSum_step (t + 1) ht₂
      have hb := forcing_normalization (t + 1) (by omega)
      have hl := amplitude_lag (t + 1) ht₂
      have hr := step_two (2 * (t + 1)) (by omega)
      rw [show 2 * (t + 1) - 2 = 2 * t by omega] at hr
      have hi := ih (by omega)
      change amplitude t * weightedSum t = _ at hi
      simp only [Nat.add_sub_cancel] at hs hl
      have hprod : (stepDivisor (2 * (t + 1)) : ℚ) * (stepDivisor (2 * (t + 1) - 1) : ℚ) =
          leading (↑(t + 1) : ℚ) := by
        unfold stepDivisor leading
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * (t + 1))]
        ring
      rw [hprod] at hr
      change amplitude (t + 1) * weightedSum (t + 1) = a (2 * (t + 1))
      apply mul_left_cancel₀ (a := leading (↑(t + 1) : ℚ)) (by
        unfold leading
        have hp : 0 < 4 * (↑(t + 1) : ℚ) - 1 := by linarith
        positivity)
      linear_combination (norm := ring) amplitude (t + 1) * hs - hr + hb + weightedSum t * hl +
        ((stepMultiplier (2 * (t + 1)) : ℚ) * stepMultiplier (2 * (t + 1) - 1)) * hi

end A176477.Independent

/-!
Algebraic certificate for the terminating Pfaff–Saalschütz identity.
Here n is the current length and d = 1 + a + b - c.
-/

namespace A176477.Independent.Saalschutz

def offset (a b c : ℚ) : ℚ := 1 + a + b - c

def leading (a b c n : ℚ) : ℚ := (c + n - 1) * (c - a - b + n - 1)

def lagged (a b c n : ℚ) : ℚ := (c - a + n - 1) * (c - b + n - 1)

def walk (a b c n k : ℚ) : ℚ := (offset a b c - n) / n * k * (c + k - 1)

theorem polynomial_step (a b c n k : ℚ) :
    let d := offset a b c
    n * (d - n + k) * leading a b c n - lagged a b c n * (n - k) * (d - n) =
      (d - n) * ((k - n) * (k + a) * (k + b) - k * (c + k - 1) * (d - n + k)) := by
  dsimp [offset, leading, lagged]
  ring

theorem lower_endpoint (a b c n : ℚ) : walk a b c n 0 = 0 := by simp [walk]

theorem last_term (a b c n : ℚ) (hn : n ≠ 0) :
    -(walk a b c n n) = leading a b c n := by
  unfold walk leading offset
  rw [div_mul_cancel₀ _ hn]
  ring

end A176477.Independent.Saalschutz

namespace A176477.Independent.Saalschutz

open Finset EvenCertificate


def summand (a b c : ℚ) (n k : ℕ) : ℚ :=
  (fun a k => affineProduct a 1 k) (-(n : ℚ)) k * (fun a k => affineProduct a 1 k) a k * (fun a k => affineProduct a 1 k) b k /
    ((fun a k => affineProduct a 1 k) c k * (fun a k => affineProduct a 1 k) (offset a b c - n) k * (fun a k => affineProduct a 1 k) 1 k)

def total (a b c : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), summand a b c n k

private theorem next_summand (a b c : ℚ) (n k : ℕ)
    (hc : (fun a k => affineProduct a 1 k) c (k + 1) ≠ 0) (hd : (fun a k => affineProduct a 1 k) (offset a b c - n) (k + 1) ≠ 0) :
    summand a b c n (k + 1) =
      ((k - (n : ℚ)) * (a + k) * (b + k) /
        ((c + k) * (offset a b c - n + k) * (1 + k))) * summand a b c n k := by
  have hc₀ := rising_prefix_ne c (Nat.le_succ k) hc
  have hd₀ := rising_prefix_ne (offset a b c - n) (Nat.le_succ k) hd
  have hf : (fun a k => affineProduct a 1 k) 1 k ≠ 0 := ne_of_gt (affineProduct_pos 1 1 (by norm_num) (by norm_num) k)
  simp only [affineProduct_succ, one_mul] at hc hd
  have hc₁ := right_ne_zero_of_mul hc
  have hd₁ := right_ne_zero_of_mul hd
  have hk : (1 : ℚ) + k ≠ 0 := by positivity
  simp only [summand, affineProduct_succ, one_mul, sub_eq_add_neg]
  field_simp [hc₀, hd₀, hc₁, hd₁, hf, hk, sub_eq_add_neg] <;> ring

private theorem previous_summand (a b c : ℚ) (n k : ℕ)
    (hc : (fun a k => affineProduct a 1 k) c (k + 1) ≠ 0) (hd : (fun a k => affineProduct a 1 k) (offset a b c - (n + 1 : ℕ)) (k + 1) ≠ 0) :
    summand a b c n k =
      (((n : ℚ) + 1 - k) / ((n : ℚ) + 1) *
        ((offset a b c - (n + 1 : ℕ)) / (offset a b c - (n + 1 : ℕ) + k))) *
        summand a b c (n + 1) k := by
  let d := offset a b c - ((n + 1 : ℕ) : ℚ)
  let z : ℚ := -((n + 1 : ℕ) : ℚ)
  have hzn : z ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hdc : d ≠ 0 := by
    simpa only [affineProduct_one] using rising_prefix_ne d (show 1 ≤ k + 1 by omega) hd
  have hd₀ := rising_prefix_ne d (Nat.le_succ k) hd
  have hc₀ := rising_prefix_ne c (Nat.le_succ k) hc
  have hdk : d + k ≠ 0 := by
    change affineProduct d 1 (k + 1) ≠ 0 at hd
    rw [affineProduct_succ, one_mul] at hd
    exact right_ne_zero_of_mul hd
  have hf : (fun a k => affineProduct a 1 k) 1 k ≠ 0 := ne_of_gt (affineProduct_pos 1 1 (by norm_num) (by norm_num) k)
  have shift (u : ℚ) (hu : u ≠ 0) :
      (fun a k => affineProduct a 1 k) (u + 1) k = (fun a k => affineProduct a 1 k) u k * ((u + k) / u) := by
    simpa only [Nat.cast_one, mul_one, one_mul, affineProduct_one] using
      affineProduct_shift_forward u 1 1 k (by rwa [affineProduct_one])
  have hz : -(n : ℚ) = z + 1 := by dsimp [z]; push_cast; ring
  have hδ : offset a b c - (n : ℚ) = d + 1 := by dsimp [d]; push_cast; ring
  have hq : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold summand
  change (fun a k => affineProduct a 1 k) (-(n : ℚ)) k * (fun a k => affineProduct a 1 k) a k * (fun a k => affineProduct a 1 k) b k / ((fun a k => affineProduct a 1 k) c k * (fun a k => affineProduct a 1 k) (offset a b c - n) k * (fun a k => affineProduct a 1 k) 1 k) =
    (((n : ℚ) + 1 - k) / ((n : ℚ) + 1) * (d / (d + k))) *
      ((fun a k => affineProduct a 1 k) z k * (fun a k => affineProduct a 1 k) a k * (fun a k => affineProduct a 1 k) b k / ((fun a k => affineProduct a 1 k) c k * (fun a k => affineProduct a 1 k) d k * (fun a k => affineProduct a 1 k) 1 k))
  rw [hz, hδ, shift z hzn, shift d hdc]
  have hz' : z = -((n : ℚ) + 1) := by simp [z]
  rw [hz']
  field_simp [hdc, hd₀, hdk, hc₀, hf, hq] <;> ring

private theorem coefficient_step (a b c n k : ℚ)
    (hn : n ≠ 0) (hd : offset a b c - n + k ≠ 0) (hc : c + k ≠ 0) (hk : 1 + k ≠ 0) :
    leading a b c n - lagged a b c n * ((n - k) / n *
      ((offset a b c - n) / (offset a b c - n + k))) =
    walk a b c n (k + 1) *
      ((k - n) * (a + k) * (b + k) / ((c + k) * (offset a b c - n + k) * (1 + k))) -
      walk a b c n k := by
  have h := polynomial_step a b c n k
  dsimp only at h
  unfold walk
  field_simp [hn, hd, hc, hk]
  linear_combination (norm := ring) (c + k) * (1 + k) * h

private theorem terminal (a b c : ℚ) (n : ℕ) : summand a b c n (n + 1) = 0 := by
  simp [summand, rising_terminates]

private theorem sum_forward_difference (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range n, (f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem total_step (a b c : ℚ) (n : ℕ)
    (hc : (fun a k => affineProduct a 1 k) c (n + 1) ≠ 0) (hd : (fun a k => affineProduct a 1 k) (offset a b c - (n + 1 : ℕ)) (n + 1) ≠ 0) :
    leading a b c (n + 1 : ℕ) * total a b c (n + 1) =
      lagged a b c (n + 1 : ℕ) * total a b c n := by
  let m := n + 1
  let v (k : ℕ) := walk a b c (m : ℚ) k * summand a b c m k
  have hm : (m : ℚ) ≠ 0 := by dsimp [m]; positivity
  have hd' : (fun a k => affineProduct a 1 k) (offset a b c - (m : ℚ)) m ≠ 0 := hd
  have hsum : ∑ k ∈ range (m + 1), summand a b c n k = total a b c n := by
    rw [Finset.sum_range_succ]
    change total a b c n + summand a b c n (n + 1) = total a b c n
    rw [terminal, add_zero]
  have h : leading a b c (m : ℚ) * total a b c m -
      lagged a b c (m : ℚ) * total a b c n =
      ∑ k ∈ range (m + 1), (v (k + 1) - v k) := by
    nth_rw 1 [total]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkₘ : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases he : k = m
    · subst k
      have hz : summand a b c n m = 0 := terminal a b c n
      simp only [v, hz, terminal, mul_zero, sub_zero, zero_sub, ← neg_mul, last_term a b c _ hm]
    have hk' : k + 1 ≤ m := by omega
    have hck := rising_prefix_ne c hk' hc
    have hdk := rising_prefix_ne (offset a b c - (m : ℚ)) hk' hd'
    have hck₁ : c + k ≠ 0 := by
      rw [affineProduct_succ, one_mul] at hck
      exact right_ne_zero_of_mul hck
    have hdk₁ : offset a b c - (m : ℚ) + k ≠ 0 := by
      rw [affineProduct_succ, one_mul] at hdk
      exact right_ne_zero_of_mul hdk
    have heq := coefficient_step a b c m k hm hdk₁ hck₁ (by positivity)
    have hprev : summand a b c n k =
        (((m : ℚ) - k) / (m : ℚ) * ((offset a b c - m) / (offset a b c - m + k))) *
          summand a b c m k := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using
        previous_summand a b c n k (rising_prefix_ne c hk' hc) (rising_prefix_ne _ hk' hd')
    unfold v
    rw [next_summand a b c m k (rising_prefix_ne c hk' hc)
      (rising_prefix_ne _ hk' hd'), hprev]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination (norm := ring) summand a b c m k * heq
  rw [sum_forward_difference] at h
  simpa only [v, terminal, Nat.cast_zero, lower_endpoint, mul_zero, zero_mul, sub_zero, sub_eq_zero] using h

theorem total_cleared (a b c : ℚ) (n : ℕ)
    (hc : (fun a k => affineProduct a 1 k) c n ≠ 0) (hd : (fun a k => affineProduct a 1 k) (offset a b c - n) n ≠ 0) :
    total a b c n * ((fun a k => affineProduct a 1 k) c n * (fun a k => affineProduct a 1 k) (c - a - b) n) = (fun a k => affineProduct a 1 k) (c - a) n * (fun a k => affineProduct a 1 k) (c - b) n := by
  induction n with
  | zero => simp [total, summand]
  | succ n ih =>
    have hstep := total_step a b c n hc hd
    change affineProduct (offset a b c - (n + 1 : ℕ)) 1 (n + 1) ≠ 0 at hd
    rw [rising_extend, show offset a b c - ((n + 1 : ℕ) : ℚ) + 1 =
      offset a b c - (n : ℚ) by push_cast; ring] at hd
    have hp := ih (rising_prefix_ne c (Nat.le_succ n) hc) (right_ne_zero_of_mul hd)
    simp only [affineProduct_succ, one_mul]
    unfold leading lagged at hstep
    push_cast at hstep
    linear_combination (norm := ring)
      ((fun a k => affineProduct a 1 k) c n * (fun a k => affineProduct a 1 k) (c - a - b) n) * hstep + ((c - a + n) * (c - b + n)) * hp

end A176477.Independent.Saalschutz

namespace A176477.Independent.Saalschutz

open Finset EvenCertificate


theorem rising_reflect (x : ℚ) (n k : ℕ) (hk : k ≤ n) :
    affineProduct (1 - x - (n : ℚ)) 1 k * affineProduct x 1 (n - k) = (-1 : ℚ) ^ k * affineProduct x 1 n := by
  have hr : affineProduct (1 - x - (n : ℚ)) 1 k =
      (-1 : ℚ) ^ k * affineProduct (x + ((n - k : ℕ) : ℚ)) 1 k := by
    unfold affineProduct
    calc
      _ = ∏ j ∈ range k, (-1 : ℚ) * (x + ((n - k : ℕ) : ℚ) + 1 * ↑(k - 1 - j)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        push_cast [Nat.cast_sub hk, Nat.cast_sub (show j ≤ k - 1 by omega),
          Nat.cast_sub (show 1 ≤ k by omega)]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Finset.prod_range_reflect (fun j : ℕ => x + ((n - k : ℕ) : ℚ) + 1 * j) k]
  have h := affineProduct_add x 1 (n - k) k
  rw [Nat.sub_add_cancel hk, one_mul] at h
  rw [hr, h]
  ring

theorem convolution (a b c : ℚ) (n : ℕ)
    (hc : affineProduct c 1 n ≠ 0) (hx : affineProduct (c - a - b) 1 n ≠ 0) :
    ∑ k ∈ range (n + 1),
      affineProduct a 1 k * affineProduct b 1 k * affineProduct (c - a - b) 1 (n - k) / (affineProduct c 1 k * affineProduct 1 1 k * affineProduct 1 1 (n - k)) =
      affineProduct (c - a) 1 n * affineProduct (c - b) 1 n / (affineProduct c 1 n * affineProduct 1 1 n) := by
  let x := c - a - b
  have hdx : 1 - x - (n : ℚ) = offset a b c - n := by unfold x offset; ring
  have hd : affineProduct (offset a b c - n) 1 n ≠ 0 := by
    have he := rising_reflect x n n le_rfl
    rw [hdx, Nat.sub_self, affineProduct_zero, mul_one] at he
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hx
  have hf (j : ℕ) : affineProduct 1 1 j ≠ 0 := ne_of_gt (affineProduct_pos 1 1 (by norm_num) (by norm_num) j)
  have hsum : total a b c n * (affineProduct x 1 n / affineProduct 1 1 n) =
      ∑ k ∈ range (n + 1),
        affineProduct a 1 k * affineProduct b 1 k * affineProduct x 1 (n - k) / (affineProduct c 1 k * affineProduct 1 1 k * affineProduct 1 1 (n - k)) := by
    rw [total, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hl := rising_reflect (1 : ℚ) n k hk'
    rw [sub_self, zero_sub] at hl
    have hr := rising_reflect x n k hk'
    rw [hdx] at hr
    have hck := rising_prefix_ne c hk' hc
    have hdk := rising_prefix_ne (offset a b c - n) hk' hd
    have ha : affineProduct (-(n : ℚ)) 1 k / affineProduct (offset a b c - n) 1 k * (affineProduct x 1 n / affineProduct 1 1 n) =
        affineProduct x 1 (n - k) / affineProduct 1 1 (n - k) := by
      field_simp [hdk, hf n, hf (n - k)]
      linear_combination (norm := ring) affineProduct x 1 n * hl - affineProduct 1 1 n * hr
    calc
      _ = affineProduct a 1 k * affineProduct b 1 k / (affineProduct c 1 k * affineProduct 1 1 k) *
          (affineProduct (-(n : ℚ)) 1 k / affineProduct (offset a b c - n) 1 k * (affineProduct x 1 n / affineProduct 1 1 n)) := by
        unfold summand
        ring
      _ = _ := by rw [ha]; ring
  change _ = affineProduct (c - a) 1 n * affineProduct (c - b) 1 n / (affineProduct c 1 n * affineProduct 1 1 n)
  rw [← hsum]
  have hs := total_cleared a b c n hc hd
  field_simp [hc, hf n]
  linear_combination (norm := ring) hs

end A176477.Independent.Saalschutz

namespace A176477.Independent.Bailey

open Finset EvenCertificate Saalschutz


def kernel (A : ℚ) (n r : ℕ) : ℚ := 1 / (affineProduct 1 1 (n - r) * affineProduct A 1 (n + r))

def upper (A b c : ℚ) (r : ℕ) : ℚ :=
  affineProduct b 1 r * affineProduct c 1 r / (affineProduct (A - b) 1 r * affineProduct (A - c) 1 r)

def lower (A b c : ℚ) (n j : ℕ) : ℚ :=
  affineProduct b 1 j * affineProduct c 1 j * affineProduct (A - b - c) 1 (n - j) /
    (affineProduct (A - b) 1 n * affineProduct (A - c) 1 n * affineProduct 1 1 (n - j))

def IsPair (A : ℚ) (cap : ℕ) (α β : ℕ → ℚ) : Prop :=
  ∀ n ≤ cap, β n = ∑ r ∈ range (n + 1), kernel A n r * α r

theorem rising_ne_of_pos (a : ℚ) (ha : 0 < a) (n : ℕ) : affineProduct a 1 n ≠ 0 :=
  ne_of_gt (affineProduct_pos _ _ ha (by norm_num) n)

theorem rising_add (a : ℚ) (r n : ℕ) : affineProduct a 1 (r + n) = affineProduct a 1 r * affineProduct (a + r) 1 n := by
  simpa only [one_mul] using affineProduct_add a 1 r n

private theorem kernel_convolution (A b c : ℚ) (r m : ℕ)
    (hA : 0 < A) (hb : b < A) (hc : c < A) (hx : affineProduct (A - b - c) 1 m ≠ 0) :
    ∑ k ∈ range (m + 1), lower A b c (r + m) (r + k) * kernel A (r + k) r =
      upper A b c r * kernel A (r + m) r := by
  have hA' : 0 < A + ↑(r + r) := by positivity
  have hX : A + ↑(r + r) - (b + r) - (c + r) = A - b - c := by push_cast; ring
  have hB : A + ↑(r + r) - (b + r) = A - b + r := by push_cast; ring
  have hC : A + ↑(r + r) - (c + r) = A - c + r := by push_cast; ring
  have he := convolution (b + r) (c + r) (A + ↑(r + r)) m
    (rising_ne_of_pos _ hA' _) (by rwa [hX])
  rw [hX, hB, hC] at he
  let F := affineProduct b 1 r * affineProduct c 1 r / (affineProduct (A - b) 1 (r + m) * affineProduct (A - c) 1 (r + m) * affineProduct A 1 (r + r))
  calc
    _ = F * ∑ k ∈ range (m + 1),
        affineProduct (b + r) 1 k * affineProduct (c + r) 1 k * affineProduct (A - b - c) 1 (m - k) /
          (affineProduct (A + ↑(r + r)) 1 k * affineProduct 1 1 k * affineProduct 1 1 (m - k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      unfold lower kernel F
      rw [show r + m - (r + k) = m - k by omega,
        show r + k - r = k by omega, show r + k + r = (r + r) + k by omega,
        rising_add b r k, rising_add c r k, rising_add A (r + r) k]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [he]
      unfold F upper kernel
      rw [show r + m - r = m by omega, show r + m + r = (r + r) + m by omega,
        rising_add A (r + r) m, rising_add (A - b) r m, rising_add (A - c) r m]
      have h₁ (j : ℕ) : affineProduct (A - b) 1 j ≠ 0 := rising_ne_of_pos _ (sub_pos.mpr hb) j
      have h₂ (j : ℕ) : affineProduct (A - c) 1 j ≠ 0 := rising_ne_of_pos _ (sub_pos.mpr hc) j
      have hr : (0 : ℚ) ≤ r := by positivity
      have h₃ : affineProduct (A - b + r) 1 m ≠ 0 := rising_ne_of_pos (A - b + r) (by linarith) m
      have h₄ : affineProduct (A - c + r) 1 m ≠ 0 := rising_ne_of_pos (A - c + r) (by linarith) m
      field_simp [h₁, h₂, h₃, h₄, rising_ne_of_pos A hA,
        rising_ne_of_pos (A + ↑(r + r)) hA', rising_ne_of_pos 1 (by norm_num) m] <;> ring

theorem lower_kernel (A b c : ℚ) (n r : ℕ) (hr : r ≤ n)
    (hA : 0 < A) (hb : b < A) (hc : c < A) (hx : affineProduct (A - b - c) 1 (n - r) ≠ 0) :
    ∑ j ∈ Ico r (n + 1), lower A b c n j * kernel A j r =
      upper A b c r * kernel A n r := by
  rw [Finset.sum_Ico_eq_sum_range,
    show n + 1 - r = n - r + 1 by omega]
  have he := kernel_convolution A b c r (n - r) hA hb hc hx
  rw [Nat.add_sub_of_le hr] at he
  simpa [add_comm, add_left_comm] using he

private theorem sum_lower_swap (f : ℕ → ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1), f j r =
      ∑ r ∈ range (n + 1), ∑ j ∈ Ico r (n + 1), f j r := by
  calc
    _ = ∑ j ∈ range (n + 1), ∑ r ∈ range (n + 1), if r ≤ j then f j r else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      congr 1
      have hi := Finset.mem_range.mp hj
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    _ = ∑ r ∈ range (n + 1), ∑ j ∈ range (n + 1), if r ≤ j then f j r else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_Ico, and_comm]

def advance (A b c : ℚ) (β : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), lower A b c n j * β j

theorem advance_pair {A b c : ℚ} {cap : ℕ} {α β : ℕ → ℚ}
    (h : IsPair A cap α β) (hA : 0 < A) (hb : b < A) (hc : c < A)
    (hx : ∀ k ≤ cap, affineProduct (A - b - c) 1 k ≠ 0) :
    IsPair A cap (fun r => upper A b c r * α r) (advance A b c β) := by
  intro n hn
  calc
    _ = ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1),
        lower A b c n j * kernel A j r * α r := by
      unfold advance
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j (by have := Finset.mem_range.mp hj; omega), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ r ∈ range (n + 1), ∑ j ∈ Ico r (n + 1),
        lower A b c n j * kernel A j r * α r := sum_lower_swap _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [← Finset.sum_mul, lower_kernel A b c n r hr' hA hb hc (hx _ (by omega))]
      ring

end A176477.Independent.Bailey

namespace A176477.Independent.Bailey

open Finset EvenCertificate Saalschutz


def unitUpper (a : ℚ) (r : ℕ) : ℚ :=
  (-1 : ℚ) ^ r * (a + 2 * r) * affineProduct a 1 r / (a * affineProduct 1 1 r)

def unitLower (r : ℕ) : ℚ := if r = 0 then 1 else 0

def unitTerm (a : ℚ) (n r : ℕ) : ℚ :=
  affineProduct a 1 r * affineProduct (-(n : ℚ)) 1 r / (affineProduct 1 1 r * affineProduct (1 + a + n) 1 r)

private def unitWalk (a : ℚ) (n r : ℕ) : ℚ :=
  -(r : ℚ) * (a + n + r) / n * unitTerm a n r

private theorem unitWalk_step (a : ℚ) (n r : ℕ) (ha : 0 < a) (hn : n ≠ 0) :
    unitWalk a n (r + 1) - unitWalk a n r = (a + 2 * r) * unitTerm a n r := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h₁ : (1 : ℚ) + r ≠ 0 := by positivity
  have h₂ : 1 + a + (n : ℚ) + r ≠ 0 := by positivity
  have h₃ : affineProduct 1 1 r ≠ 0 := rising_ne_of_pos 1 (by norm_num) r
  have h₄ : affineProduct (1 + a + n) 1 r ≠ 0 := rising_ne_of_pos _ (by positivity) r
  simp only [unitWalk, unitTerm, affineProduct_succ, one_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hn', h₁, h₂, h₃, h₄] <;> ring

private theorem unit_sum (a : ℚ) (n : ℕ) (ha : 0 < a) (hn : n ≠ 0) :
    ∑ r ∈ range (n + 1), (a + 2 * r) * unitTerm a n r = 0 := by
  have telescope (m : ℕ) :
      ∑ r ∈ range m, (unitWalk a n (r + 1) - unitWalk a n r) =
        unitWalk a n m - unitWalk a n 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [← unitWalk_step a n _ ha hn]
  rw [telescope]
  simp [unitWalk, unitTerm, rising_terminates]

theorem normalized_unit_term (a : ℚ) (n r : ℕ) (hr : r ≤ n) (ha : 0 < a) :
    (a * affineProduct 1 1 n * affineProduct (1 + a) 1 n) * (kernel (1 + a) n r * unitUpper a r) =
      (a + 2 * r) * unitTerm a n r := by
  have h := rising_reflect 1 n r hr
  rw [sub_self, zero_sub] at h
  unfold kernel unitUpper unitTerm
  rw [rising_add (1 + a) n r]
  have h₁ (i : ℕ) : affineProduct 1 1 i ≠ 0 := rising_ne_of_pos 1 (by norm_num) i
  have h₂ : affineProduct (1 + a) 1 n ≠ 0 := rising_ne_of_pos _ (by positivity) n
  have h₃ : affineProduct (1 + a + (n : ℚ)) 1 r ≠ 0 := rising_ne_of_pos _ (by positivity) r
  field_simp [ha.ne', h₁, h₂, h₃]
  linear_combination (norm := ring) -affineProduct a 1 r * h

theorem unit_pair (a : ℚ) (cap : ℕ) (ha : 0 < a) :
    IsPair (1 + a) cap (unitUpper a) unitLower := by
  intro n hn
  by_cases h : n = 0
  · subst n
    simp [unitLower, kernel, unitUpper, ha.ne']
  · have hd : a * affineProduct 1 1 n * affineProduct (1 + a) 1 n ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha.ne' (rising_ne_of_pos 1 (by norm_num) n))
        (rising_ne_of_pos _ (by positivity) n)
    apply mul_left_cancel₀ hd
    rw [Finset.mul_sum, unitLower, if_neg h, mul_zero]
    rw [← unit_sum a n ha h]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact (normalized_unit_term a n r (Nat.lt_succ_iff.mp (mem_range.mp hr)) ha).symm

end A176477.Independent.Bailey

namespace A176477.Independent

open EvenCertificate Finset


theorem affine_scale (a d : ℚ) (k : ℕ) :
    affineProduct (d * a) d k = d ^ k * affineProduct a 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [affineProduct_succ, one_mul, pow_succ]
    rw [ih]
    ring

theorem rising_nat_factorial (r k : ℕ) :
    affineProduct ((r : ℚ) + 1) 1 k = ((r + k).factorial : ℚ) / (r.factorial : ℚ) := by
  have h := affineProduct_add 1 1 r k
  simp only [one_mul, rising_one] at h
  rw [add_comm (r : ℚ) 1]
  apply (eq_div_iff (by exact_mod_cast r.factorial_ne_zero)).2
  simpa [mul_comm] using h.symm

theorem rising_half_factorial (r k : ℕ) :
    affineProduct ((r : ℚ) + 1 / 2) 1 k =
      ((2 * (r + k)).factorial : ℚ) * r.factorial /
        ((4 : ℚ) ^ k * (r + k).factorial * (2 * r).factorial) := by
  induction k with
  | zero =>
    simp only [affineProduct_zero, Nat.add_zero, pow_zero, one_mul]
    field_simp [show (r.factorial : ℚ) ≠ 0 by exact_mod_cast r.factorial_ne_zero,
      show ((2 * r).factorial : ℚ) ≠ 0 by exact_mod_cast (2 * r).factorial_ne_zero]
  | succ k ih =>
    simp only [affineProduct_succ, one_mul]
    rw [ih, show r + (k + 1) = r + k + 1 by omega,
      show 2 * (r + k + 1) = 2 * (r + k) + 1 + 1 by omega]
    rw [Nat.factorial_succ (r + k), Nat.factorial_succ (2 * (r + k) + 1),
      Nat.factorial_succ (2 * (r + k)), pow_succ]
    push_cast
    have h₁ : ((r + k).factorial : ℚ) ≠ 0 := by exact_mod_cast (r + k).factorial_ne_zero
    have h₂ : ((2 * r).factorial : ℚ) ≠ 0 := by exact_mod_cast (2 * r).factorial_ne_zero
    have h₃ : (r : ℚ) + k + 1 ≠ 0 := by positivity
    field_simp [h₁, h₂, h₃, pow_ne_zero k (by norm_num : (4 : ℚ) ≠ 0)] <;> ring

end A176477.Independent

namespace A176477.Independent

open EvenCertificate Bailey Finset


def primary (t : ℕ) : ℚ := 3 * (t : ℚ) + 2

def firstUpper (t : ℕ) : ℚ := 2 * (t : ℚ) + 1

def repeatedUpper (t : ℕ) : ℚ := 2 * (t : ℚ) + 3 / 2

private theorem neg_rising_ne (t m : ℕ) (hm : m ≤ t) : affineProduct (-(t : ℚ)) 1 m ≠ 0 := by
  unfold affineProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have gt : j < t := (Finset.mem_range.mp hj).trans_le hm
  have hq : (j : ℚ) < t := by exact_mod_cast gt
  exact ne_of_lt (by linarith)

private theorem combine_upper (t r : ℕ) :
    unitTerm (primary t) t r * upper (1 + primary t) 1 (firstUpper t) r *
      (upper (1 + primary t) (repeatedUpper t) (repeatedUpper t) r) ^ 2 =
      EvenCertificate.kernel t r := by
  have he₁ : 1 + primary t - 1 = primary t := by ring
  have he₂ : 1 + primary t - firstUpper t = (t : ℚ) + 2 := by unfold primary firstUpper; ring
  have he₃ : 1 + primary t - repeatedUpper t = (t : ℚ) + 3 / 2 := by unfold primary repeatedUpper; ring
  have he₄ : 1 + primary t + t = 4 * (t : ℚ) + 3 := by unfold primary; ring
  have hhigh : affineProduct (4 * (t : ℚ) + 3) 2 r =
      (2 : ℚ) ^ r * affineProduct (repeatedUpper t) 1 r := by
    rw [show 4 * (t : ℚ) + 3 = 2 * repeatedUpper t by unfold repeatedUpper; ring, affine_scale]
  have hlow : affineProduct (2 * (t : ℚ) + 3) 2 r =
      (2 : ℚ) ^ r * affineProduct ((t : ℚ) + 3 / 2) 1 r := by
    rw [show 2 * (t : ℚ) + 3 = 2 * ((t : ℚ) + 3 / 2) by ring, affine_scale]
  unfold unitTerm upper EvenCertificate.kernel
  rw [he₁, he₂, he₃, he₄, hhigh, hlow]
  have h₁ : affineProduct 1 1 r ≠ 0 := rising_ne_of_pos _ (by norm_num) _
  have h₂ : affineProduct (primary t) 1 r ≠ 0 := rising_ne_of_pos _ (by unfold primary; positivity) _
  have h₃ : affineProduct ((t : ℚ) + 2) 1 r ≠ 0 := rising_ne_of_pos _ (by positivity) _
  have h₄ : affineProduct (4 * (t : ℚ) + 3) 1 r ≠ 0 := rising_ne_of_pos _ (by positivity) _
  have h₅ : affineProduct ((t : ℚ) + 3 / 2) 1 r ≠ 0 := rising_ne_of_pos _ (by positivity) _
  have h₆ : (2 : ℚ) ^ r ≠ 0 := by positivity
  unfold firstUpper
  field_simp [h₁, h₂, h₃, h₄, h₅, h₆] <;> ring

def transformedTerm (t s x : ℕ) : ℚ :=
  (amplitude t * (primary t * affineProduct 1 1 t * affineProduct (1 + primary t) 1 t)) *
    lower (1 + primary t) (repeatedUpper t) (repeatedUpper t) t s *
    lower (1 + primary t) (repeatedUpper t) (repeatedUpper t) s x *
    lower (1 + primary t) 1 (firstUpper t) x 0

theorem andrews_even (t : ℕ) :
    evenValue t = ∑ s ∈ range (t + 1), ∑ x ∈ range (s + 1), transformedTerm t s x := by
  let a := primary t
  let A := 1 + a
  let p := firstUpper t
  let b := repeatedUpper t
  let β₁ := advance A 1 p unitLower
  let β₂ := advance A b b β₁
  let β₃ := advance A b b β₂
  have ha : 0 < a := by dsimp [a, primary]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have h1 : 1 < A := by dsimp [A]; linarith
  have ht : (0 : ℚ) ≤ t := by positivity
  have hp : p < A := by dsimp [p, A, a, primary, firstUpper]; linarith
  have hb : b < A := by dsimp [b, A, a, primary, repeatedUpper]; linarith
  have hs₁ (m : ℕ) (_ : m ≤ t) : affineProduct (A - 1 - p) 1 m ≠ 0 := by
    apply rising_ne_of_pos
    dsimp [A, a, p, primary, firstUpper]
    linarith
  have hs₂ (m : ℕ) (hm : m ≤ t) : affineProduct (A - b - b) 1 m ≠ 0 := by
    have he : A - b - b = -(t : ℚ) := by dsimp [A, a, b, primary, repeatedUpper]; ring
    rw [he]
    exact neg_rising_ne t m hm
  have h := advance_pair (advance_pair (advance_pair (unit_pair a t ha)
    hA h1 hp hs₁) hA hb hb hs₂) hA hb hb hs₂ t le_rfl
  change β₃ t = _ at h
  let prefactor := amplitude t * (a * affineProduct 1 1 t * affineProduct A 1 t)
  have eqweighted : evenValue t = prefactor * β₃ t := by
    rw [h, Finset.mul_sum]
    unfold evenValue weightedSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    let U := upper A b b r
    let V := upper A 1 p r
    change amplitude t * weightedTerm t r =
      prefactor * (Bailey.kernel A t r * (U * (U * (V * unitUpper a r))))
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hs : (a * affineProduct 1 1 t * affineProduct A 1 t) * (Bailey.kernel A t r * unitUpper a r) =
        (a + 2 * r) * unitTerm a t r := normalized_unit_term a t r hr' ha
    have he : unitTerm a t r * V * U ^ 2 = EvenCertificate.kernel t r := combine_upper t r
    unfold prefactor weightedTerm
    change amplitude t * ((a + 2 * r) * EvenCertificate.kernel t r) = _
    linear_combination (norm := ring) -amplitude t * V * U ^ 2 * hs - amplitude t * (a + 2 * r) * he
  rw [eqweighted]
  have hbase (x : ℕ) : β₁ x = lower A 1 p x 0 := by
    unfold β₁ advance
    rw [Finset.sum_eq_single (0 : ℕ)]
    · simp [unitLower]
    · intro r _ hn
      simp [unitLower, hn]
    · simp
  unfold β₃ β₂ advance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hbase]
  unfold prefactor transformedTerm
  ring

end A176477.Independent

/-!
The affine factorial arguments from the even specialization of Andrews' transform.
The certificate was generated from these arguments by floor_certificate.py.
-/

namespace A176477.Independent

open A176477.FloorCertificate

def evenFloorTerms : Array FloorTerm := #[
  ⟨0, 0, 1, 0, -1⟩,
  ⟨0, 1, 0, 0, -1⟩,
  ⟨0, 1, 1, 0, -1⟩,
  ⟨1, -1, -1, 0, -1⟩,
  ⟨1, 0, -1, 0, -1⟩,
  ⟨1, 0, 0, 0, 3⟩,
  ⟨1, 0, 0, 1, -4⟩,
  ⟨1, 1, 0, 0, 1⟩,
  ⟨1, 1, 0, 1, -1⟩,
  ⟨1, 1, 1, 1, 2⟩,
  ⟨2, 0, 0, 1, -2⟩,
  ⟨2, 0, 0, 2, 4⟩,
  ⟨2, 1, 0, 1, -2⟩,
  ⟨2, 1, 1, 1, -2⟩,
  ⟨2, 2, 2, 2, -2⟩,
  ⟨3, 1, 0, 1, -1⟩,
  ⟨4, 0, 0, 2, -1⟩,
  ⟨4, 2, 0, 2, 2⟩,
  ⟨4, 2, 2, 2, 2⟩]

private def explicitBaseRows : Array ℤ := #[
  0xfffffe,
  0x1000000000000,
  -0xffffff000001,
  0x1000000000000000000,
  -0xffffffffffff000001,
  0x1000000000000000000000000,
  -0xffffffffffffffffff000001,
  -0xffffff000000000000000000000000,
  0xffffff000000000000000000ffffff,
  -0xffffffffffffffffff000000000000000000,
  0xffffffffffffffffff000000000000ffffff,
  -0xfffffffffffffffffeffffff000000000000000000,
  0xfffffffffffffffffeffffff000000000000ffffff,
  -0x1000000000000000000000001000000ffffff000000000000,
  0x1000000000000000000000001000000ffffff000000ffffff,
  -0x1000000000000000000000000000000ffffffffffff000000000000,
  0x1000000000000000000000000000000ffffffffffff000000ffffff,
  -0xffffffffffffffffffffffffffffffffffffffffffffffff000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffff000000ffffff,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffff000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff000000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff000000ffffff,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffeffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffff000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffe,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000fffffd,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffe000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffdffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffe000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffdfffffffffffe,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffe000000fffffd,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffcffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffd000000fffffe,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffe,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000fffffd,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffe,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffc000000fffffd,
  -0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffbfffffffffffe,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffc000000fffffd,
  -0x2000001fffffefffffefffffdfffffdfffffe000003fffffe000001ffffff000000fffffc000002fffffefffffefffffefffffeffffff000000000000000000000001000000]

private theorem explicitBaseRows_eq : explicitBaseRows = fastBaseRows evenFloorTerms := by
  decide +kernel

set_option maxRecDepth 10000 in
def evenFloorCases : CaseTree :=
  (.branch 5 (-1)
    (.leaf [129, 146, 174])
    (.branch 6 (0)
      (.branch 7 (-1)
        (.leaf [129, 131, 150, 176])
        (.branch 8 (0)
          (.branch 10 (0)
            (.branch 11 (0)
              (.branch 14 (0)
                (.branch 16 (0)
                  (.branch 9 (-1)
                    (.leaf [129, 131, 133, 154, 182])
                    (.branch 12 (0)
                      (.branch 13 (0)
                        (.branch 15 (0)
                          (.branch 11 (-1)
                            (.leaf [257, 158, 186])
                            (.branch 17 (-1)
                              (.leaf [513, 259, 170, 187])
                              (.branch 18 (-1)
                                (.leaf [513, 259, 261, 172, 188])
                                (.leaf [257, 263, 265, 267, 269, 271, 158, 170, 301, 814, 1071, 304, 305, 562, 564, 309, 566, 567, 568, 313, 954, 443, 572]))))
                          (.leaf [261, 164, 293, 168, 180, 181, 313]))
                        (.leaf [158, 289, 164, 179, 180, 312]))
                      (.leaf [261, 158, 287, 164, 179, 180, 311])))
                  (.branch 12 (0)
                    (.branch 13 (0)
                      (.branch 9 (-1)
                        (.leaf [128, 515, 517, 538, 167, 181, 568])
                        (.branch 15 (0)
                          (.branch 17 (0)
                            (.leaf [259, 167, 170, 181, 186])
                            (.branch 11 (-1)
                              (.leaf [128, 286, 167, 181, 315])
                              (.leaf [1029, 263, 265, 267, 269, 271, 798, 423, 425, 556, 301, 814, 1071, 304, 305, 562, 564, 181, 566, 567, 568, 313, 954, 315])))
                          (.branch 17 (0)
                            (.leaf [158, 293, 170, 179, 313, 186])
                            (.branch 18 (0)
                              (.leaf [261, 158, 293, 172, 179, 313, 187])
                              (.leaf [773, 263, 265, 267, 269, 271, 1182, 420, 549, 295, 301, 814, 1071, 304, 305, 562, 179, 948, 566, 567, 568, 313, 570, 571])))))
                      (.leaf [158, 289, 164, 179, 180, 311]))
                    (.leaf [261, 158, 287, 164, 179, 180, 310])))
                (.branch 12 (0)
                  (.branch 13 (0)
                    (.branch 16 (0)
                      (.branch 15 (0)
                        (.branch 17 (0)
                          (.branch 18 (0)
                            (.leaf [257, 163, 172, 180, 186])
                            (.branch 14 (1)
                              (.branch 0 (0)
                                (.branch 2 (0)
                                  (.branch 3 (-1)
                                    (.branch 11 (-1)
                                      (.leaf [257, 158, 191])
                                      (.branch 4 (-1)
                                        (.leaf [1025, 387, 137, 282, 163, 298, 173, 430, 559, 176, 177, 306, 309, 310, 183, 184, 314, 187, 188, 189, 190, 575, 192])
                                        (.leaf [137, 142, 911, 282, 291, 554, 299, 173, 430, 559, 176, 177, 306, 309, 310, 183, 184, 313, 570, 188, 189, 318, 575, 832])))
                                    (.leaf [269, 163, 168, 180, 183, 318]))
                                  (.leaf [257, 267, 164, 187, 317]))
                                (.leaf [134, 135, 188]))
                              (.leaf [257, 290, 163, 310, 187])))
                          (.branch 18 (0)
                            (.leaf [257, 163, 172, 180, 186])
                            (.branch 1 (0)
                              (.branch 11 (-1)
                                (.leaf [257, 158, 188])
                                (.leaf [257, 135, 139, 141, 143, 282, 158, 290, 291, 173, 430, 559, 176, 177, 306, 309, 566, 183, 184, 313, 314, 187, 444]))
                              (.leaf [129, 137, 152, 177, 187]))))
                        (.branch 14 (1)
                          (.branch 1 (0)
                            (.branch 2 (0)
                              (.branch 11 (-1)
                                (.leaf [257, 158, 188])
                                (.branch 9 (-1)
                                  (.leaf [133, 154, 158, 165, 179, 184, 189])
                                  (.branch 17 (0)
                                    (.leaf [158, 293, 170, 179, 312, 190])
                                    (.leaf [645, 135, 141, 143, 416, 1061, 424, 300, 173, 430, 559, 176, 177, 306, 693, 310, 567, 952, 313, 186, 187, 572, 317, 318]))))
                              (.leaf [267, 152, 164, 165, 177, 184, 185, 315]))
                            (.leaf [265, 408, 165, 433, 184, 314]))
                          (.leaf [152, 290, 163, 165, 177, 310, 184, 185])))
                      (.branch 17 (0)
                        (.leaf [259, 167, 170, 183, 184])
                        (.branch 18 (0)
                          (.leaf [158, 163, 167, 172, 179, 180, 183, 185])
                          (.branch 1 (0)
                            (.branch 2 (0)
                              (.branch 14 (1)
                                (.branch 9 (-1)
                                  (.leaf [282, 158, 171, 179, 185, 317])
                                  (.branch 16 (1)
                                    (.branch 11 (-1)
                                      (.leaf [128, 286, 167, 183, 319])
                                      (.branch 4 (0)
                                        (.leaf [135, 141, 286, 165, 173, 430, 559, 176, 177, 306, 309, 310, 312, 313, 186, 187, 316, 317, 190, 319, 192])
                                        (.leaf [128, 261, 271, 158, 179, 320])))
                                    (.leaf [286, 167, 307, 190])))
                                (.leaf [158, 290, 163, 167, 179, 310, 183, 188]))
                              (.leaf [139, 158, 162, 167, 179, 182, 183, 187]))
                            (.leaf [128, 521, 536, 167, 561, 183, 570])))))
                    (.branch 0 (0)
                      (.branch 2 (0)
                        (.branch 3 (-1)
                          (.branch 4 (-1)
                            (.branch 15 (0)
                              (.branch 16 (0)
                                (.branch 9 (0)
                                  (.branch 17 (0)
                                    (.branch 3 (-2)
                                      (.leaf [257, 142, 154, 189, 191])
                                      (.branch 14 (1)
                                        (.branch 11 (-1)
                                          (.leaf [257, 158, 193])
                                          (.branch 17 (-1)
                                            (.leaf [513, 259, 170, 194])
                                            (.leaf [131, 137, 538, 1057, 170, 300, 173, 430, 559, 176, 177, 306, 309, 822, 183, 184, 185, 186, 187, 188, 317, 320, 577, 194])))
                                        (.leaf [282, 163, 317, 192])))
                                    (.branch 1 (0)
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.leaf [794, 158, 801, 291, 300, 173, 430, 559, 176, 177, 306, 309, 566, 183, 184, 185, 186, 187, 188, 573, 318, 191, 448]))
                                      (.leaf [129, 137, 152, 177, 191])))
                                  (.branch 11 (-1)
                                    (.leaf [257, 158, 190])
                                    (.branch 17 (-1)
                                      (.leaf [262, 289, 170, 310, 191])
                                      (.leaf [513, 134, 137, 140, 289, 291, 170, 300, 173, 430, 559, 176, 177, 306, 309, 183, 312, 185, 186, 187, 188, 317, 574, 191]))))
                                (.branch 14 (1)
                                  (.branch 17 (0)
                                    (.leaf [259, 167, 170, 188, 190])
                                    (.branch 11 (-1)
                                      (.leaf [128, 286, 167, 188, 319])
                                      (.leaf [265, 272, 538, 670, 1313, 423, 556, 301, 814, 1071, 304, 305, 562, 565, 822, 311, 312, 313, 570, 315, 188, 573, 574, 447])))
                                  (.branch 18 (1)
                                    (.leaf [158, 163, 167, 172, 179, 188, 189, 190])
                                    (.branch 9 (0)
                                      (.leaf [282, 163, 189, 319])
                                      (.branch 14 (2)
                                        (.branch 13 (1)
                                          (.leaf [387, 137, 542, 551, 298, 173, 430, 559, 176, 177, 306, 309, 183, 184, 185, 186, 187, 444, 318, 319, 320, 321])
                                          (.leaf [158, 289, 164, 179, 192, 321]))
                                        (.leaf [268, 158, 163, 179, 312, 192]))))))
                              (.branch 18 (1)
                                (.leaf [272, 293, 172, 314, 315, 188])
                                (.branch 9 (0)
                                  (.branch 16 (1)
                                    (.branch 17 (0)
                                      (.leaf [158, 293, 170, 179, 315, 191])
                                      (.branch 1 (0)
                                        (.branch 11 (-1)
                                          (.leaf [257, 158, 193])
                                          (.branch 13 (1)
                                            (.leaf [272, 794, 158, 291, 293, 173, 430, 559, 176, 177, 306, 309, 183, 184, 185, 442, 187, 316, 573, 190, 319, 192, 449, 322])
                                            (.leaf [128, 282, 158, 289, 179, 317, 322])))
                                        (.leaf [265, 280, 282, 171, 305, 188, 317, 320])))
                                    (.leaf [286, 167, 307, 190]))
                                  (.branch 13 (1)
                                    (.branch 14 (2)
                                      (.branch 16 (0)
                                        (.branch 11 (-1)
                                          (.leaf [257, 158, 193])
                                          (.leaf [265, 664, 798, 1445, 554, 301, 814, 1071, 304, 945, 562, 565, 311, 312, 313, 314, 1211, 572, 573, 574, 575, 320, 321]))
                                        (.branch 11 (-1)
                                          (.leaf [128, 286, 167, 192, 321])
                                          (.leaf [265, 926, 805, 423, 554, 301, 814, 1071, 304, 305, 562, 565, 311, 312, 313, 314, 571, 572, 573, 574, 575, 192, 193])))
                                      (.leaf [268, 158, 163, 179, 312, 191]))
                                    (.leaf [140, 158, 161, 179, 184, 190])))))
                            (.branch 14 (1)
                              (.branch 1 (0)
                                (.branch 16 (1)
                                  (.branch 17 (0)
                                    (.leaf [271, 158, 289, 170, 179, 310, 314, 190])
                                    (.branch 18 (1)
                                      (.leaf [289, 172, 310, 191])
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.leaf [271, 538, 542, 545, 293, 298, 171, 301, 814, 1071, 304, 305, 562, 565, 311, 312, 313, 571, 316, 317, 318, 703, 576]))))
                                  (.leaf [286, 167, 307, 189]))
                                (.leaf [129, 137, 152, 177, 188]))
                              (.leaf [271, 288, 163, 309, 314, 187])))
                          (.branch 14 (1)
                            (.branch 16 (1)
                              (.branch 16 (0)
                                (.leaf [269, 158, 289, 168, 179, 310, 313, 188])
                                (.branch 17 (0)
                                  (.leaf [259, 269, 158, 289, 170, 179, 310, 313, 189])
                                  (.branch 9 (-1)
                                    (.leaf [128, 282, 158, 289, 179, 310, 318])
                                    (.branch 1 (0)
                                      (.branch 4 (0)
                                        (.branch 15 (1)
                                          (.branch 15 (0)
                                            (.leaf [131, 141, 161, 166, 182, 185, 194])
                                            (.branch 18 (1)
                                              (.leaf [289, 172, 310, 195])
                                              (.branch 11 (-1)
                                                (.leaf [128, 286, 167, 188, 324])
                                                (.leaf [269, 414, 289, 173, 430, 559, 176, 177, 306, 309, 183, 184, 185, 314, 187, 317, 318, 191, 192, 193, 323, 196]))))
                                          (.leaf [152, 158, 165, 177, 179, 193]))
                                        (.leaf [128, 261, 271, 158, 179, 320]))
                                      (.leaf [128, 521, 536, 167, 561, 188, 575])))))
                              (.leaf [286, 167, 307, 187]))
                            (.leaf [269, 286, 163, 307, 313, 186])))
                        (.branch 14 (2)
                          (.branch 4 (-1)
                            (.branch 17 (0)
                              (.branch 9 (0)
                                (.leaf [129, 139, 154, 184, 188])
                                (.branch 11 (-1)
                                  (.leaf [257, 158, 189])
                                  (.branch 15 (0)
                                    (.branch 18 (1)
                                      (.leaf [513, 267, 172, 312, 191])
                                      (.branch 13 (1)
                                        (.leaf [385, 390, 137, 523, 141, 167, 298, 173, 430, 559, 176, 177, 306, 309, 183, 440, 313, 186, 316, 573, 190, 319, 320])
                                        (.leaf [128, 262, 289, 170, 187, 320])))
                                    (.leaf [158, 293, 170, 179, 187, 318]))))
                              (.branch 9 (0)
                                (.leaf [129, 139, 154, 184, 188])
                                (.branch 1 (0)
                                  (.branch 11 (-1)
                                    (.leaf [257, 158, 190])
                                    (.leaf [395, 141, 158, 160, 289, 165, 167, 300, 173, 430, 559, 176, 177, 306, 437, 183, 312, 313, 186, 315, 316, 189, 446]))
                                  (.leaf [129, 137, 152, 177, 189]))))
                            (.leaf [139, 143, 152, 177, 184, 186]))
                          (.branch 1 (0)
                            (.branch 13 (1)
                              (.branch 16 (0)
                                (.branch 2 (1)
                                  (.branch 3 (-2)
                                    (.branch 17 (0)
                                      (.leaf [257, 262, 163, 170, 185, 191])
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.leaf [385, 142, 143, 280, 282, 419, 165, 300, 173, 430, 559, 176, 433, 306, 309, 183, 185, 186, 315, 188, 189, 318, 319, 576])))
                                    (.leaf [269, 163, 168, 185, 188, 318]))
                                  (.leaf [132, 134, 139, 189]))
                                (.branch 18 (2)
                                  (.leaf [158, 163, 167, 172, 179, 185, 188, 189])
                                  (.branch 4 (-1)
                                    (.branch 9 (0)
                                      (.leaf [282, 158, 171, 179, 189, 319])
                                      (.branch 2 (1)
                                        (.branch 17 (0)
                                          (.leaf [262, 170, 171, 189, 193])
                                          (.branch 11 (-1)
                                            (.leaf [128, 286, 167, 188, 322])
                                            (.leaf [390, 141, 286, 544, 291, 165, 167, 173, 430, 559, 176, 177, 306, 821, 183, 186, 315, 317, 190, 319, 192, 321, 322])))
                                        (.leaf [128, 518, 523, 536, 167, 561, 188, 576])))
                                    (.leaf [271, 280, 158, 163, 305, 179, 185, 318]))))
                              (.leaf [134, 160, 161, 181, 187]))
                            (.leaf [129, 137, 152, 177, 186]))))
                      (.leaf [134, 135, 183])))
                  (.branch 1 (0)
                    (.branch 2 (0)
                      (.branch 14 (1)
                        (.branch 3 (-1)
                          (.branch 4 (0)
                            (.branch 15 (1)
                              (.branch 15 (0)
                                (.leaf [152, 287, 166, 177, 309, 188])
                                (.branch 16 (1)
                                  (.branch 16 (0)
                                    (.branch 11 (-1)
                                      (.leaf [257, 158, 191])
                                      (.branch 17 (1)
                                        (.leaf [287, 170, 309, 192])
                                        (.leaf [389, 135, 280, 282, 287, 289, 168, 297, 300, 173, 430, 559, 176, 433, 306, 182, 183, 312, 185, 186, 187, 318, 575, 576])))
                                    (.branch 17 (1)
                                      (.leaf [287, 170, 309, 191])
                                      (.branch 18 (1)
                                        (.leaf [261, 169, 172, 191, 192])
                                        (.branch 11 (-1)
                                          (.leaf [128, 286, 167, 190, 321])
                                          (.leaf [263, 280, 538, 542, 543, 545, 164, 301, 814, 1071, 304, 561, 562, 310, 311, 696, 313, 314, 315, 317, 575, 576, 577])))))
                                  (.leaf [286, 167, 307, 189])))
                              (.leaf [152, 158, 165, 177, 179, 187]))
                            (.leaf [128, 261, 271, 158, 179, 314]))
                          (.branch 16 (1)
                            (.branch 16 (0)
                              (.leaf [261, 269, 158, 287, 168, 179, 309, 313, 187])
                              (.branch 15 (1)
                                (.branch 15 (0)
                                  (.leaf [133, 141, 158, 287, 166, 179, 309, 185, 189])
                                  (.branch 4 (0)
                                    (.branch 9 (-1)
                                      (.leaf [128, 282, 163, 180, 319])
                                      (.branch 17 (1)
                                        (.leaf [287, 170, 309, 192])
                                        (.branch 18 (1)
                                          (.leaf [261, 169, 172, 192, 193])
                                          (.branch 12 (1)
                                            (.branch 0 (0)
                                              (.branch 11 (-1)
                                                (.leaf [128, 286, 167, 187, 324])
                                                (.leaf [269, 414, 289, 173, 430, 559, 176, 177, 306, 182, 183, 312, 185, 186, 188, 190, 319, 320, 321, 322, 195, 196]))
                                              (.leaf [128, 263, 158, 164, 169, 179, 184, 192, 323]))
                                            (.leaf [128, 280, 158, 287, 305, 179, 322])))))
                                    (.leaf [128, 261, 271, 158, 179, 318])))
                                (.leaf [152, 158, 165, 177, 179, 188])))
                            (.leaf [286, 167, 307, 186])))
                        (.branch 3 (-1)
                          (.branch 18 (1)
                            (.leaf [280, 287, 163, 172, 305, 309, 184, 186])
                            (.branch 0 (0)
                              (.branch 9 (0)
                                (.leaf [282, 163, 184, 316])
                                (.branch 13 (1)
                                  (.branch 15 (1)
                                    (.branch 16 (1)
                                      (.branch 14 (2)
                                        (.branch 17 (1)
                                          (.leaf [287, 170, 309, 193])
                                          (.branch 16 (0)
                                            (.branch 11 (-1)
                                              (.leaf [257, 158, 195])
                                              (.leaf [271, 1304, 798, 543, 163, 293, 169, 301, 814, 1071, 304, 1585, 562, 310, 311, 313, 570, 315, 572, 573, 448, 705, 322, 323]))
                                            (.branch 11 (-1)
                                              (.leaf [128, 286, 167, 194, 323])
                                              (.leaf [271, 792, 670, 543, 163, 167, 301, 814, 1071, 304, 1073, 562, 310, 311, 313, 570, 315, 572, 573, 318, 191, 448, 577, 451]))))
                                        (.leaf [268, 158, 163, 179, 311, 192]))
                                      (.leaf [286, 167, 307, 191]))
                                    (.leaf [152, 158, 165, 177, 179, 190]))
                                  (.leaf [140, 158, 161, 179, 183, 189])))
                              (.leaf [135, 140, 158, 159, 179, 181, 183, 187])))
                          (.leaf [269, 286, 163, 307, 184, 313])))
                      (.branch 0 (0)
                        (.branch 4 (-1)
                          (.branch 9 (0)
                            (.leaf [129, 139, 154, 183, 186])
                            (.branch 13 (1)
                              (.branch 18 (2)
                                (.branch 13 (0)
                                  (.leaf [139, 280, 287, 162, 305, 309, 183, 189])
                                  (.branch 14 (2)
                                    (.branch 14 (1)
                                      (.leaf [257, 267, 164, 311, 191])
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.branch 16 (0)
                                          (.branch 18 (1)
                                            (.leaf [267, 536, 543, 172, 561, 565, 311, 194])
                                            (.leaf [139, 141, 280, 671, 165, 168, 298, 173, 430, 559, 176, 433, 306, 437, 182, 184, 185, 314, 315, 318, 576, 321, 322]))
                                          (.leaf [267, 167, 172, 311, 188, 193]))))
                                    (.leaf [280, 287, 163, 172, 305, 309, 188, 190])))
                                (.branch 15 (1)
                                  (.branch 16 (1)
                                    (.branch 17 (1)
                                      (.leaf [287, 170, 309, 191])
                                      (.branch 2 (1)
                                        (.branch 14 (3)
                                          (.branch 11 (-1)
                                            (.leaf [257, 158, 194])
                                            (.leaf [269, 536, 798, 543, 163, 167, 301, 814, 1071, 304, 817, 562, 310, 312, 313, 570, 571, 572, 317, 190, 575, 320, 449, 322]))
                                          (.leaf [262, 280, 163, 305, 193]))
                                        (.leaf [132, 134, 139, 192])))
                                    (.leaf [286, 167, 307, 190]))
                                  (.leaf [152, 158, 165, 177, 179, 189])))
                              (.branch 15 (1)
                                (.branch 15 (0)
                                  (.leaf [262, 152, 289, 166, 177, 315, 189])
                                  (.branch 16 (1)
                                    (.branch 16 (0)
                                      (.branch 2 (1)
                                        (.branch 14 (3)
                                          (.branch 11 (-1)
                                            (.leaf [257, 158, 194])
                                            (.branch 3 (-2)
                                              (.leaf [262, 287, 801, 298, 300, 173, 430, 559, 176, 177, 306, 182, 184, 185, 314, 571, 188, 191, 192, 321, 578, 195])
                                              (.leaf [134, 141, 152, 289, 168, 177, 315, 191, 195])))
                                          (.leaf [262, 280, 163, 305, 193]))
                                        (.leaf [262, 139, 280, 161, 305, 187, 192]))
                                      (.branch 17 (1)
                                        (.leaf [262, 289, 170, 315, 192])
                                        (.branch 14 (3)
                                          (.branch 2 (1)
                                            (.branch 12 (1)
                                              (.branch 18 (3)
                                                (.leaf [289, 172, 315, 196])
                                                (.leaf [134, 141, 152, 542, 289, 167, 173, 430, 559, 176, 305, 306, 182, 184, 185, 314, 188, 320, 321, 194, 323, 324]))
                                              (.leaf [128, 280, 158, 287, 305, 179, 323]))
                                            (.leaf [128, 518, 523, 536, 167, 561, 191, 578]))
                                          (.leaf [262, 280, 163, 305, 193]))))
                                    (.leaf [286, 167, 307, 190])))
                                (.leaf [152, 158, 165, 177, 179, 188]))))
                          (.leaf [139, 143, 152, 177, 183, 185]))
                        (.leaf [134, 135, 184])))
                    (.leaf [129, 137, 152, 177, 182]))))
              (.branch 16 (1)
                (.branch 3 (0)
                  (.branch 14 (1)
                    (.branch 4 (0)
                      (.branch 9 (-1)
                        (.leaf [133, 149, 154, 176, 184])
                        (.leaf [263, 265, 267, 271, 413, 543, 545, 163, 293, 554, 556, 301, 814, 1071, 304, 305, 562, 1459, 308, 309, 438, 568]))
                      (.leaf [128, 261, 271, 156, 178, 311]))
                    (.branch 2 (0)
                      (.branch 0 (0)
                        (.branch 15 (1)
                          (.leaf [137, 141, 143, 282, 157, 287, 289, 419, 298, 300, 173, 430, 559, 176, 177, 306, 691, 180, 182, 183, 184, 185])
                          (.leaf [152, 156, 165, 177, 178, 185]))
                        (.leaf [134, 135, 184]))
                      (.branch 4 (-1)
                        (.branch 3 (-1)
                          (.branch 15 (1)
                            (.leaf [262, 135, 137, 139, 282, 413, 287, 289, 291, 298, 300, 173, 430, 559, 176, 177, 306, 947, 180, 184, 185, 186])
                            (.leaf [152, 156, 165, 177, 178, 186]))
                          (.leaf [128, 267, 269, 156, 178, 311, 313]))
                        (.leaf [139, 143, 152, 177, 183, 184]))))
                  (.leaf [128, 259, 261, 269, 156, 178, 309]))
                (.leaf [284, 167, 306, 180])))
            (.branch 11 (0)
              (.leaf [155, 158, 178, 179])
              (.branch 3 (0)
                (.branch 4 (0)
                  (.branch 14 (1)
                    (.branch 14 (0)
                      (.leaf [259, 261, 155, 164, 178, 183])
                      (.branch 15 (1)
                        (.branch 15 (0)
                          (.leaf [128, 259, 411, 294, 434, 313])
                          (.branch 17 (1)
                            (.leaf [259, 283, 170, 306, 186])
                            (.branch 18 (1)
                              (.leaf [261, 169, 172, 186, 187])
                              (.branch 16 (2)
                                (.branch 13 (1)
                                  (.leaf [135, 137, 139, 282, 283, 287, 294, 173, 430, 559, 176, 177, 563, 180, 181, 310, 440, 314, 315, 188, 317])
                                  (.leaf [276, 289, 164, 303, 182, 317]))
                                (.leaf [131, 148, 166, 167, 175, 184, 188])))))
                        (.branch 10 (1)
                          (.branch 12 (1)
                            (.branch 13 (1)
                              (.branch 16 (2)
                                (.branch 17 (1)
                                  (.leaf [276, 293, 170, 303, 312, 189])
                                  (.branch 18 (1)
                                    (.leaf [261, 276, 293, 172, 303, 312, 190])
                                    (.leaf [135, 137, 139, 152, 282, 165, 173, 430, 559, 176, 305, 563, 180, 181, 310, 313, 314, 315, 188, 317, 318])))
                                (.branch 15 (2)
                                  (.branch 9 (-1)
                                    (.leaf [256, 259, 389, 410, 165, 184, 446])
                                    (.leaf [771, 261, 135, 137, 139, 551, 298, 300, 173, 430, 559, 176, 177, 563, 180, 181, 310, 313, 314, 315, 444, 189, 318]))
                                  (.leaf [276, 152, 165, 303, 177, 189])))
                              (.leaf [276, 289, 164, 303, 182, 315]))
                            (.leaf [148, 152, 159, 175, 177, 186]))
                          (.leaf [276, 155, 303, 185]))))
                    (.branch 0 (0)
                      (.branch 2 (0)
                        (.branch 9 (0)
                          (.leaf [282, 163, 182, 313])
                          (.branch 13 (1)
                            (.branch 15 (1)
                              (.leaf [131, 137, 283, 287, 291, 167, 298, 300, 173, 430, 559, 176, 177, 563, 180, 181, 183, 184, 313, 314, 187])
                              (.branch 10 (1)
                                (.branch 12 (1)
                                  (.leaf [137, 148, 291, 421, 167, 298, 300, 173, 430, 687, 176, 177, 563, 180, 181, 183, 184, 313, 314, 315, 316, 317])
                                  (.leaf [148, 152, 159, 175, 177, 189]))
                                (.leaf [276, 155, 303, 188])))
                            (.branch 16 (2)
                              (.branch 3 (-1)
                                (.branch 4 (-1)
                                  (.branch 18 (3)
                                    (.leaf [289, 172, 314, 190])
                                    (.branch 12 (1)
                                      (.branch 10 (1)
                                        (.leaf [646, 137, 140, 408, 289, 291, 165, 298, 173, 430, 559, 176, 561, 563, 183, 312, 313, 187, 188, 189, 318, 319, 320])
                                        (.leaf [276, 155, 303, 192]))
                                      (.leaf [148, 152, 159, 175, 177, 191])))
                                  (.branch 12 (1)
                                    (.branch 10 (1)
                                      (.branch 1 (0)
                                        (.leaf [399, 417, 291, 165, 298, 300, 173, 430, 559, 176, 177, 563, 183, 184, 313, 186, 187, 188, 317, 318, 319, 192])
                                        (.leaf [128, 265, 143, 408, 161, 433, 186, 189, 320]))
                                      (.leaf [276, 155, 303, 191]))
                                    (.leaf [148, 152, 159, 175, 177, 190])))
                                (.branch 10 (1)
                                  (.branch 12 (1)
                                    (.branch 14 (2)
                                      (.leaf [131, 137, 141, 143, 148, 801, 165, 298, 300, 173, 430, 687, 176, 177, 563, 183, 184, 313, 570, 187, 317, 318, 319])
                                      (.leaf [269, 163, 168, 187, 316, 191]))
                                    (.leaf [148, 152, 159, 175, 177, 190]))
                                  (.leaf [276, 155, 303, 189])))
                              (.branch 10 (1)
                                (.branch 12 (1)
                                  (.branch 14 (2)
                                    (.branch 15 (2)
                                      (.leaf [387, 137, 545, 295, 298, 300, 173, 430, 559, 176, 177, 563, 180, 181, 183, 184, 313, 314, 187, 316, 317, 318, 191])
                                      (.leaf [276, 152, 165, 303, 177, 191]))
                                    (.branch 9 (1)
                                      (.branch 18 (3)
                                        (.leaf [276, 163, 167, 172, 303, 187, 190, 192])
                                        (.branch 13 (2)
                                          (.branch 14 (3)
                                            (.branch 15 (2)
                                              (.leaf [259, 137, 141, 143, 163, 167, 298, 173, 430, 559, 176, 177, 563, 183, 184, 313, 316, 317, 320, 321, 194, 195])
                                              (.leaf [276, 152, 165, 303, 177, 195]))
                                            (.leaf [262, 280, 163, 305, 194]))
                                          (.leaf [134, 148, 152, 161, 175, 177, 193])))
                                      (.leaf [134, 152, 153, 177, 191])))
                                  (.leaf [148, 152, 159, 175, 177, 189]))
                                (.leaf [276, 155, 303, 188])))))
                        (.branch 3 (-1)
                          (.branch 4 (-1)
                            (.branch 15 (1)
                              (.branch 17 (1)
                                (.leaf [262, 267, 283, 170, 306, 312, 188])
                                (.branch 14 (3)
                                  (.branch 18 (3)
                                    (.leaf [267, 283, 172, 306, 312, 190])
                                    (.branch 16 (2)
                                      (.leaf [134, 137, 139, 152, 282, 283, 287, 289, 422, 173, 430, 559, 176, 305, 563, 183, 185, 186, 571, 316, 317, 318, 191])
                                      (.leaf [134, 139, 148, 166, 167, 175, 184, 187, 191])))
                                  (.leaf [262, 280, 163, 305, 189])))
                              (.branch 12 (1)
                                (.branch 12 (0)
                                  (.leaf [128, 134, 139, 416, 293, 184, 315, 445])
                                  (.branch 14 (3)
                                    (.branch 16 (2)
                                      (.branch 10 (1)
                                        (.branch 18 (3)
                                          (.leaf [267, 280, 293, 172, 305, 312, 315, 193])
                                          (.leaf [134, 137, 139, 282, 289, 293, 298, 173, 430, 559, 176, 177, 563, 183, 185, 186, 187, 316, 318, 191, 320, 321]))
                                        (.leaf [276, 155, 303, 192]))
                                      (.branch 10 (1)
                                        (.branch 13 (2)
                                          (.leaf [390, 137, 1163, 152, 282, 165, 551, 298, 300, 173, 430, 559, 176, 305, 563, 183, 1080, 185, 186, 316, 318, 447, 320, 321])
                                          (.leaf [134, 148, 152, 161, 175, 177, 193]))
                                        (.leaf [276, 155, 303, 192])))
                                    (.leaf [262, 280, 163, 305, 190])))
                                (.leaf [148, 152, 159, 175, 177, 188])))
                            (.leaf [139, 143, 152, 177, 184, 186]))
                          (.leaf [134, 267, 141, 152, 177, 312, 185])))
                      (.leaf [134, 135, 183])))
                  (.leaf [133, 143, 148, 175, 181]))
                (.leaf [131, 133, 141, 148, 175, 180]))))
          (.branch 1 (0)
            (.branch 2 (0)
              (.branch 3 (-1)
                (.branch 9 (0)
                  (.leaf [133, 151, 154, 177, 181])
                  (.branch 10 (0)
                    (.branch 17 (1)
                      (.leaf [257, 279, 170, 305, 183])
                      (.branch 11 (0)
                        (.branch 16 (0)
                          (.branch 18 (1)
                            (.leaf [261, 169, 172, 183, 186])
                            (.branch 15 (1)
                              (.branch 14 (2)
                                (.branch 11 (-1)
                                  (.leaf [260, 286, 169, 183, 317])
                                  (.branch 12 (1)
                                    (.leaf [263, 524, 271, 278, 279, 414, 545, 168, 301, 814, 1071, 306, 819, 308, 565, 566, 567, 441, 570, 315, 572, 701, 574])
                                    (.leaf [132, 158, 159, 184, 190])))
                                (.leaf [268, 158, 163, 307, 184, 188]))
                              (.leaf [260, 158, 293, 168, 184, 185, 315])))
                          (.branch 18 (1)
                            (.leaf [281, 158, 167, 172, 309, 184, 185, 186])
                            (.branch 15 (1)
                              (.branch 15 (0)
                                (.leaf [158, 294, 167, 169, 183, 184, 185, 316])
                                (.branch 13 (1)
                                  (.branch 14 (2)
                                    (.branch 12 (1)
                                      (.branch 11 (-1)
                                        (.leaf [128, 286, 167, 185, 320])
                                        (.branch 4 (0)
                                          (.leaf [263, 279, 414, 295, 172, 301, 814, 1071, 304, 306, 307, 308, 565, 566, 567, 442, 315, 573, 574, 575, 704, 321])
                                          (.leaf [128, 261, 271, 158, 184, 321])))
                                      (.leaf [132, 158, 159, 184, 191]))
                                    (.leaf [268, 158, 163, 307, 184, 190]))
                                  (.leaf [140, 158, 161, 179, 184, 189])))
                              (.branch 17 (2)
                                (.leaf [158, 293, 170, 184, 315, 188])
                                (.branch 18 (2)
                                  (.leaf [261, 158, 293, 172, 184, 315, 189])
                                  (.branch 16 (1)
                                    (.branch 14 (2)
                                      (.branch 8 (1)
                                        (.branch 4 (0)
                                          (.leaf [132, 135, 396, 150, 670, 287, 289, 165, 173, 430, 559, 178, 563, 180, 309, 310, 184, 316, 317, 190, 319, 192, 193])
                                          (.leaf [260, 271, 414, 171, 440, 189, 321]))
                                        (.leaf [260, 151, 286, 165, 312, 187, 192]))
                                      (.leaf [268, 158, 163, 307, 184, 191]))
                                    (.leaf [286, 167, 312, 190])))))))
                        (.branch 12 (1)
                          (.leaf [132, 135, 268, 143, 150, 151, 540, 289, 291, 165, 167, 300, 173, 430, 559, 178, 435, 180, 309, 822, 311, 568, 313])
                          (.leaf [132, 156, 159, 182, 185]))))
                    (.branch 14 (2)
                      (.branch 18 (2)
                        (.leaf [270, 411, 172, 308, 438, 184])
                        (.branch 11 (0)
                          (.leaf [155, 158, 182, 185])
                          (.branch 12 (1)
                            (.branch 0 (0)
                              (.branch 16 (2)
                                (.leaf [526, 271, 535, 539, 545, 292, 293, 554, 172, 301, 814, 1071, 304, 305, 306, 307, 820, 565, 823, 440, 1081, 570, 315, 316])
                                (.leaf [270, 164, 167, 308, 183, 188]))
                              (.leaf [134, 135, 187]))
                            (.branch 18 (3)
                              (.leaf [261, 287, 172, 314, 187])
                              (.branch 4 (0)
                                (.branch 10 (1)
                                  (.leaf [135, 654, 150, 151, 543, 289, 676, 165, 167, 298, 171, 173, 430, 559, 178, 179, 820, 309, 951, 569, 314, 443, 188, 317])
                                  (.leaf [276, 155, 303, 189]))
                                (.leaf [133, 143, 148, 175, 188]))))))
                      (.branch 0 (0)
                        (.branch 12 (1)
                          (.branch 16 (2)
                            (.branch 10 (1)
                              (.branch 11 (0)
                                (.leaf [155, 158, 182, 188])
                                (.branch 17 (2)
                                  (.leaf [268, 279, 163, 170, 305, 307, 183, 189])
                                  (.leaf [140, 143, 150, 151, 288, 289, 291, 165, 300, 173, 430, 559, 178, 307, 180, 309, 184, 569, 186, 315, 572, 317])))
                              (.leaf [276, 155, 303, 187]))
                            (.branch 10 (1)
                              (.branch 17 (2)
                                (.leaf [276, 279, 167, 170, 303, 305, 186, 188])
                                (.branch 13 (2)
                                  (.branch 14 (3)
                                    (.branch 15 (2)
                                      (.branch 4 (0)
                                        (.branch 18 (3)
                                          (.leaf [270, 276, 295, 172, 303, 308, 314, 193])
                                          (.leaf [150, 151, 542, 295, 173, 430, 559, 178, 179, 180, 309, 184, 313, 186, 315, 316, 317, 318, 191, 192, 321]))
                                        (.leaf [142, 143, 276, 160, 167, 303, 180, 185, 186, 192]))
                                      (.leaf [148, 160, 165, 175, 185, 191]))
                                    (.leaf [268, 276, 163, 303, 307, 190]))
                                  (.leaf [140, 276, 161, 303, 179, 189])))
                              (.leaf [276, 155, 303, 187])))
                          (.branch 4 (0)
                            (.branch 7 (0)
                              (.leaf [148, 150, 159, 175, 185, 187])
                              (.branch 8 (1)
                                (.branch 15 (2)
                                  (.branch 16 (2)
                                    (.branch 10 (1)
                                      (.branch 11 (0)
                                        (.leaf [132, 158, 159, 185, 192])
                                        (.leaf [268, 543, 289, 291, 298, 300, 173, 430, 559, 178, 435, 180, 309, 184, 313, 186, 187, 188, 189, 190, 319, 576]))
                                      (.leaf [276, 155, 303, 191]))
                                    (.branch 10 (1)
                                      (.branch 17 (3)
                                        (.leaf [287, 170, 313, 192])
                                        (.branch 13 (2)
                                          (.branch 11 (0)
                                            (.leaf [128, 286, 167, 190, 322])
                                            (.leaf [788, 287, 291, 294, 423, 300, 173, 430, 1327, 178, 179, 180, 309, 184, 186, 187, 188, 445, 318, 319, 320, 321, 578]))
                                          (.leaf [140, 276, 161, 303, 179, 193])))
                                      (.leaf [276, 155, 303, 191])))
                                  (.branch 10 (1)
                                    (.branch 12 (2)
                                      (.branch 13 (2)
                                        (.branch 14 (3)
                                          (.branch 17 (3)
                                            (.leaf [276, 293, 170, 303, 317, 194])
                                            (.branch 11 (0)
                                              (.leaf [128, 260, 414, 293, 317, 451])
                                              (.leaf [261, 135, 142, 532, 421, 167, 300, 173, 430, 1071, 178, 179, 308, 309, 186, 187, 188, 317, 318, 319, 320, 321, 322, 579])))
                                          (.leaf [268, 276, 163, 303, 307, 193]))
                                        (.leaf [140, 276, 161, 303, 179, 192]))
                                      (.leaf [132, 276, 159, 303, 191]))
                                    (.leaf [276, 155, 303, 190])))
                                (.leaf [132, 148, 151, 175, 188])))
                            (.leaf [132, 142, 143, 180, 186])))
                        (.leaf [134, 135, 184])))))
                (.branch 11 (0)
                  (.leaf [133, 141, 151, 158, 177, 180, 181])
                  (.branch 4 (0)
                    (.branch 9 (0)
                      (.leaf [133, 151, 154, 177, 183])
                      (.branch 12 (1)
                        (.branch 13 (1)
                          (.branch 18 (2)
                            (.leaf [135, 141, 535, 537, 283, 291, 165, 167, 298, 556, 173, 430, 559, 176, 433, 178, 179, 565, 182, 823, 312, 313, 314])
                            (.branch 14 (2)
                              (.branch 17 (2)
                                (.leaf [135, 141, 532, 1047, 283, 165, 167, 554, 173, 430, 1071, 176, 945, 178, 179, 565, 182, 311, 312, 313, 314, 315, 316])
                                (.branch 15 (2)
                                  (.branch 16 (3)
                                    (.leaf [135, 141, 788, 151, 283, 173, 430, 1327, 176, 178, 179, 565, 182, 311, 312, 313, 314, 315, 316, 189, 190])
                                    (.leaf [532, 167, 559, 190]))
                                  (.leaf [148, 160, 165, 175, 184, 189])))
                              (.leaf [141, 148, 162, 163, 175, 180, 185, 187])))
                          (.branch 0 (0)
                            (.branch 10 (1)
                              (.branch 10 (0)
                                (.leaf [128, 269, 412, 289, 308, 313, 444])
                                (.branch 17 (2)
                                  (.leaf [141, 148, 279, 161, 170, 175, 305, 180, 185, 189])
                                  (.branch 14 (2)
                                    (.branch 15 (2)
                                      (.branch 16 (3)
                                        (.leaf [141, 404, 150, 151, 673, 300, 173, 430, 943, 178, 179, 565, 182, 311, 312, 441, 186, 315, 317, 318, 191, 192])
                                        (.leaf [532, 167, 559, 192]))
                                      (.leaf [148, 160, 165, 175, 184, 191]))
                                    (.branch 18 (3)
                                      (.leaf [269, 276, 291, 172, 303, 308, 318, 191])
                                      (.branch 15 (2)
                                        (.branch 13 (2)
                                          (.branch 14 (3)
                                            (.branch 16 (3)
                                              (.leaf [269, 1044, 278, 279, 163, 167, 301, 814, 2095, 306, 307, 1077, 310, 567, 568, 314, 571, 573, 575, 320, 577, 450, 195])
                                              (.leaf [532, 167, 559, 195]))
                                            (.leaf [269, 532, 163, 559, 308, 194]))
                                          (.leaf [141, 404, 161, 431, 180, 193]))
                                        (.leaf [148, 160, 165, 175, 184, 192]))))))
                              (.leaf [276, 155, 303, 187]))
                            (.leaf [134, 135, 186])))
                        (.branch 7 (0)
                          (.leaf [148, 150, 159, 175, 184, 185])
                          (.branch 8 (1)
                            (.branch 10 (1)
                              (.branch 10 (0)
                                (.leaf [132, 156, 159, 184, 188])
                                (.branch 15 (2)
                                  (.branch 14 (2)
                                    (.branch 3 (0)
                                      (.branch 16 (3)
                                        (.leaf [133, 135, 799, 289, 298, 300, 173, 430, 559, 178, 179, 565, 182, 311, 568, 185, 186, 315, 189, 318, 191, 192])
                                        (.leaf [532, 167, 559, 192]))
                                      (.leaf [133, 141, 404, 159, 431, 184, 191]))
                                    (.branch 17 (3)
                                      (.leaf [287, 170, 312, 191])
                                      (.branch 13 (2)
                                        (.leaf [135, 141, 276, 287, 291, 166, 167, 300, 173, 430, 815, 178, 179, 565, 182, 311, 185, 186, 315, 317, 319, 320])
                                        (.leaf [141, 404, 161, 431, 180, 192]))))
                                  (.branch 12 (2)
                                    (.branch 11 (1)
                                      (.branch 9 (1)
                                        (.branch 5 (0)
                                          (.branch 13 (2)
                                            (.branch 13 (1)
                                              (.leaf [133, 148, 162, 165, 175, 189, 195])
                                              (.branch 17 (3)
                                                (.leaf [158, 293, 170, 317, 191, 196])
                                                (.branch 18 (3)
                                                  (.leaf [261, 276, 293, 172, 303, 317, 197])
                                                  (.branch 14 (3)
                                                    (.branch 16 (3)
                                                      (.leaf [135, 141, 532, 165, 173, 430, 1071, 178, 179, 565, 182, 311, 185, 186, 315, 318, 322, 324, 325, 326, 199])
                                                      (.leaf [286, 167, 319, 199]))
                                                    (.leaf [269, 532, 163, 559, 308, 198])))))
                                            (.leaf [269, 414, 289, 308, 447, 322]))
                                          (.leaf [145, 148, 175, 193]))
                                        (.leaf [141, 276, 153, 303, 180, 192]))
                                      (.leaf [276, 157, 303, 191]))
                                    (.leaf [132, 276, 159, 303, 190]))))
                              (.leaf [276, 155, 303, 187]))
                            (.leaf [132, 148, 151, 175, 186])))))
                    (.leaf [133, 143, 148, 175, 182]))))
              (.branch 0 (0)
                (.branch 4 (-1)
                  (.branch 10 (0)
                    (.branch 11 (0)
                      (.branch 14 (2)
                        (.branch 9 (0)
                          (.leaf [129, 139, 154, 179, 185])
                          (.branch 16 (0)
                            (.branch 13 (1)
                              (.branch 17 (1)
                                (.leaf [257, 279, 170, 305, 188])
                                (.branch 11 (-1)
                                  (.leaf [257, 158, 189])
                                  (.leaf [388, 523, 141, 144, 151, 287, 165, 300, 173, 430, 559, 176, 178, 435, 180, 309, 310, 312, 313, 186, 315, 316, 573])))
                              (.leaf [158, 289, 164, 183, 184, 315]))
                            (.branch 13 (1)
                              (.branch 17 (1)
                                (.leaf [279, 158, 167, 170, 305, 183, 186, 188])
                                (.branch 15 (1)
                                  (.branch 11 (-1)
                                    (.leaf [128, 286, 167, 186, 318])
                                    (.leaf [779, 269, 528, 278, 279, 158, 543, 423, 556, 301, 814, 1071, 306, 563, 308, 821, 566, 568, 569, 186, 571, 572, 317, 958]))
                                  (.leaf [272, 158, 164, 293, 309, 183, 184, 317])))
                              (.leaf [158, 289, 164, 183, 184, 315]))))
                        (.branch 13 (1)
                          (.branch 18 (2)
                            (.leaf [257, 163, 172, 184, 186])
                            (.branch 16 (0)
                              (.branch 14 (3)
                                (.branch 17 (1)
                                  (.leaf [257, 279, 170, 305, 189])
                                  (.branch 9 (0)
                                    (.leaf [282, 158, 171, 183, 186, 318])
                                    (.branch 15 (1)
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.leaf [516, 267, 269, 278, 279, 414, 543, 168, 301, 814, 1071, 306, 308, 309, 566, 569, 570, 443, 572, 573, 574, 319, 704]))
                                      (.leaf [260, 158, 293, 168, 183, 187, 319]))))
                                (.leaf [132, 134, 162, 163, 185, 188]))
                              (.branch 17 (1)
                                (.leaf [279, 158, 167, 170, 305, 183, 187, 188])
                                (.branch 9 (0)
                                  (.leaf [282, 158, 171, 183, 186, 317])
                                  (.branch 15 (1)
                                    (.branch 2 (1)
                                      (.branch 12 (1)
                                        (.branch 14 (3)
                                          (.branch 11 (-1)
                                            (.leaf [128, 286, 167, 187, 322])
                                            (.branch 3 (-1)
                                              (.leaf [150, 151, 286, 167, 173, 430, 559, 178, 180, 181, 310, 313, 314, 316, 317, 190, 191, 320, 321, 322, 195])
                                              (.leaf [269, 414, 171, 439, 186, 323])))
                                          (.leaf [132, 134, 162, 163, 185, 193]))
                                        (.leaf [132, 158, 159, 183, 192]))
                                      (.leaf [132, 134, 139, 191]))
                                    (.leaf [144, 162, 165, 181, 185, 190]))))))
                          (.branch 2 (1)
                            (.branch 3 (-2)
                              (.branch 15 (1)
                                (.branch 15 (0)
                                  (.leaf [132, 390, 417, 294, 441, 317])
                                  (.branch 12 (1)
                                    (.branch 12 (0)
                                      (.leaf [134, 160, 161, 185, 191])
                                      (.branch 14 (3)
                                        (.branch 17 (1)
                                          (.leaf [262, 289, 170, 313, 193])
                                          (.branch 18 (3)
                                            (.leaf [289, 172, 313, 194])
                                            (.branch 11 (-1)
                                              (.leaf [260, 262, 286, 171, 194, 323])
                                              (.leaf [150, 151, 282, 414, 289, 167, 173, 430, 559, 178, 180, 181, 310, 186, 187, 188, 318, 320, 321, 322, 195]))))
                                        (.branch 18 (3)
                                          (.leaf [260, 262, 291, 172, 320, 193])
                                          (.branch 13 (2)
                                            (.branch 7 (0)
                                              (.leaf [262, 278, 163, 192, 323])
                                              (.branch 11 (-1)
                                                (.leaf [260, 262, 286, 171, 193, 324])
                                                (.leaf [774, 279, 538, 675, 295, 554, 301, 814, 1071, 306, 308, 309, 566, 314, 315, 316, 574, 192, 577, 578, 323, 1092])))
                                            (.leaf [132, 134, 158, 161, 183, 194])))))
                                    (.leaf [132, 158, 159, 183, 190])))
                                (.branch 17 (2)
                                  (.leaf [158, 293, 170, 183, 316, 189])
                                  (.branch 18 (3)
                                    (.leaf [260, 270, 293, 172, 315, 316, 190])
                                    (.branch 16 (1)
                                      (.branch 16 (0)
                                        (.leaf [260, 158, 293, 168, 183, 316, 192])
                                        (.branch 7 (0)
                                          (.leaf [150, 158, 165, 183, 188, 193])
                                          (.branch 8 (1)
                                            (.branch 13 (2)
                                              (.branch 12 (1)
                                                (.leaf [516, 282, 670, 291, 549, 172, 173, 430, 559, 178, 180, 181, 310, 183, 186, 187, 444, 317, 190, 191, 193, 194, 323, 324])
                                                (.leaf [132, 158, 159, 183, 196]))
                                              (.leaf [132, 134, 158, 161, 183, 195]))
                                            (.leaf [260, 151, 286, 165, 311, 188, 194]))))
                                      (.leaf [286, 167, 311, 191])))))
                              (.branch 15 (1)
                                (.branch 16 (1)
                                  (.branch 16 (0)
                                    (.leaf [269, 158, 289, 168, 183, 313, 315, 190])
                                    (.branch 14 (3)
                                      (.branch 12 (1)
                                        (.branch 12 (0)
                                          (.leaf [134, 160, 161, 185, 193])
                                          (.branch 17 (1)
                                            (.leaf [262, 289, 170, 313, 194])
                                            (.branch 9 (0)
                                              (.leaf [128, 282, 158, 289, 183, 313, 323])
                                              (.branch 15 (0)
                                                (.leaf [134, 141, 158, 289, 166, 183, 313, 187, 196])
                                                (.branch 18 (3)
                                                  (.leaf [289, 172, 313, 197])
                                                  (.branch 11 (-1)
                                                    (.leaf [128, 286, 167, 190, 326])
                                                    (.leaf [269, 150, 151, 414, 289, 173, 430, 559, 178, 180, 181, 310, 186, 187, 188, 189, 319, 320, 322, 323, 325, 198])))))))
                                        (.leaf [132, 158, 159, 183, 192]))
                                      (.leaf [269, 286, 163, 311, 315, 191])))
                                  (.leaf [286, 167, 311, 189]))
                                (.branch 14 (3)
                                  (.branch 17 (2)
                                    (.leaf [158, 293, 170, 183, 316, 190])
                                    (.branch 16 (1)
                                      (.branch 18 (3)
                                        (.leaf [272, 293, 172, 309, 316, 192])
                                        (.branch 7 (0)
                                          (.leaf [150, 158, 165, 183, 188, 193])
                                          (.branch 8 (1)
                                            (.branch 13 (2)
                                              (.branch 12 (1)
                                                (.leaf [772, 269, 538, 1822, 545, 805, 171, 301, 814, 1071, 306, 308, 309, 566, 823, 314, 572, 573, 574, 319, 704, 321, 322, 580])
                                                (.leaf [132, 158, 159, 183, 196]))
                                              (.leaf [132, 134, 158, 161, 183, 195]))
                                            (.leaf [260, 151, 286, 165, 311, 188, 194]))))
                                      (.leaf [286, 167, 311, 191])))
                                  (.leaf [269, 286, 163, 311, 315, 189]))))
                            (.leaf [132, 134, 139, 186]))))
                      (.branch 15 (1)
                        (.branch 3 (-1)
                          (.branch 2 (1)
                            (.leaf [279, 282, 287, 289, 291, 167, 298, 300, 173, 430, 559, 176, 177, 178, 180, 181, 310, 567, 184, 185, 186])
                            (.leaf [132, 134, 139, 186]))
                          (.leaf [128, 267, 269, 156, 307, 182, 313]))
                        (.branch 17 (2)
                          (.leaf [156, 293, 170, 182, 312, 185])
                          (.branch 2 (1)
                            (.branch 8 (1)
                              (.leaf [132, 141, 144, 150, 282, 540, 287, 289, 291, 165, 167, 300, 173, 430, 559, 178, 180, 309, 822, 567, 313, 186, 187])
                              (.leaf [128, 260, 279, 156, 182, 315]))
                            (.leaf [132, 134, 139, 186])))))
                    (.branch 14 (3)
                      (.branch 14 (2)
                        (.leaf [267, 155, 164, 307, 182, 184])
                        (.branch 18 (3)
                          (.leaf [267, 283, 172, 307, 310, 185])
                          (.branch 12 (1)
                            (.branch 3 (-1)
                              (.branch 11 (0)
                                (.leaf [155, 158, 182, 188])
                                (.branch 16 (2)
                                  (.branch 10 (1)
                                    (.branch 13 (2)
                                      (.leaf [267, 791, 538, 289, 293, 167, 554, 301, 814, 1071, 304, 561, 306, 308, 309, 567, 569, 570, 315, 1084, 189, 574, 319])
                                      (.leaf [276, 289, 164, 303, 183, 319]))
                                    (.leaf [276, 155, 303, 190]))
                                  (.branch 10 (1)
                                    (.branch 13 (2)
                                      (.leaf [779, 407, 282, 165, 423, 298, 300, 173, 430, 559, 176, 305, 178, 691, 180, 181, 311, 314, 187, 572, 317, 318, 319])
                                      (.leaf [276, 289, 164, 303, 183, 319]))
                                    (.leaf [276, 155, 303, 190]))))
                              (.leaf [139, 141, 148, 175, 179, 187]))
                            (.leaf [272, 287, 164, 309, 183, 314]))))
                      (.branch 13 (2)
                        (.branch 17 (2)
                          (.leaf [262, 155, 163, 170, 182, 183, 185])
                          (.branch 17 (3)
                            (.branch 11 (0)
                              (.leaf [155, 158, 182, 187])
                              (.branch 7 (0)
                                (.leaf [262, 278, 163, 183, 316])
                                (.branch 2 (1)
                                  (.branch 18 (4)
                                    (.branch 8 (1)
                                      (.branch 15 (2)
                                        (.leaf [269, 528, 538, 539, 543, 1443, 295, 1324, 301, 814, 1071, 306, 308, 821, 951, 568, 569, 1083, 316, 317, 830, 319, 320])
                                        (.leaf [276, 293, 170, 303, 186, 320]))
                                      (.leaf [132, 148, 151, 175, 191]))
                                    (.branch 15 (2)
                                      (.branch 10 (1)
                                        (.branch 16 (3)
                                          (.leaf [134, 141, 151, 282, 287, 291, 298, 173, 430, 559, 178, 180, 181, 312, 571, 188, 189, 318, 191, 320, 193])
                                          (.leaf [532, 167, 559, 193]))
                                        (.leaf [276, 155, 303, 192]))
                                      (.leaf [276, 293, 170, 303, 186, 319])))
                                  (.leaf [132, 134, 139, 189]))))
                            (.branch 2 (1)
                              (.branch 7 (0)
                                (.leaf [276, 278, 169, 303, 186, 316])
                                (.branch 8 (1)
                                  (.branch 15 (2)
                                    (.branch 18 (4)
                                      (.leaf [260, 528, 425, 300, 565, 442, 319])
                                      (.branch 11 (0)
                                        (.leaf [260, 286, 169, 186, 320])
                                        (.branch 16 (3)
                                          (.leaf [141, 272, 404, 282, 283, 287, 418, 291, 173, 430, 943, 178, 180, 437, 696, 314, 187, 188, 189, 190, 319, 576, 193])
                                          (.leaf [532, 167, 559, 193]))))
                                    (.leaf [144, 162, 165, 181, 184, 190]))
                                  (.leaf [132, 148, 151, 175, 189])))
                              (.leaf [132, 134, 139, 187]))))
                        (.branch 7 (0)
                          (.leaf [134, 148, 150, 161, 175, 184, 185])
                          (.branch 2 (1)
                            (.branch 8 (1)
                              (.branch 9 (1)
                                (.leaf [148, 154, 161, 175, 184, 188])
                                (.branch 10 (1)
                                  (.branch 17 (3)
                                    (.leaf [262, 289, 170, 312, 190])
                                    (.branch 12 (2)
                                      (.branch 16 (2)
                                        (.branch 11 (0)
                                          (.leaf [260, 286, 169, 190, 321])
                                          (.leaf [260, 134, 141, 532, 289, 291, 165, 300, 173, 430, 1071, 178, 180, 181, 185, 186, 187, 316, 317, 318, 319, 192, 577]))
                                        (.branch 18 (5)
                                          (.leaf [289, 172, 312, 193])
                                          (.branch 13 (3)
                                            (.branch 11 (0)
                                              (.leaf [128, 286, 167, 192, 323])
                                              (.leaf [390, 141, 532, 291, 165, 167, 298, 173, 430, 1071, 178, 180, 181, 185, 186, 187, 316, 317, 319, 321, 322, 579]))
                                            (.leaf [132, 134, 276, 161, 303, 194]))))
                                      (.leaf [132, 276, 159, 303, 191])))
                                  (.leaf [276, 155, 303, 189])))
                              (.leaf [132, 148, 151, 175, 187]))
                            (.leaf [132, 134, 139, 186]))))))
                  (.branch 14 (3)
                    (.branch 14 (2)
                      (.branch 9 (0)
                        (.leaf [129, 139, 154, 179, 184])
                        (.branch 10 (0)
                          (.branch 12 (1)
                            (.branch 13 (1)
                              (.branch 15 (1)
                                (.branch 18 (2)
                                  (.branch 14 (1)
                                    (.leaf [257, 267, 164, 307, 190])
                                    (.branch 17 (1)
                                      (.leaf [257, 267, 271, 170, 307, 309, 191])
                                      (.branch 11 (-1)
                                        (.leaf [257, 158, 192])
                                        (.branch 3 (-1)
                                          (.branch 16 (0)
                                            (.branch 18 (1)
                                              (.leaf [513, 267, 172, 307, 195])
                                              (.leaf [516, 523, 527, 150, 151, 168, 173, 430, 559, 178, 435, 180, 437, 311, 312, 313, 314, 315, 188, 319, 576, 193, 322, 323]))
                                            (.leaf [267, 167, 172, 307, 189, 194]))
                                          (.leaf [128, 267, 269, 156, 307, 185, 321])))))
                                  (.branch 17 (1)
                                    (.leaf [128, 267, 527, 298, 171, 307, 565, 189, 318])
                                    (.branch 11 (-1)
                                      (.leaf [257, 158, 191])
                                      (.leaf [132, 267, 141, 143, 150, 151, 414, 167, 173, 430, 559, 178, 179, 180, 311, 312, 313, 314, 315, 188, 317, 318, 191]))))
                                (.branch 16 (1)
                                  (.branch 18 (2)
                                    (.leaf [260, 267, 156, 293, 172, 307, 185, 316, 190])
                                    (.branch 17 (2)
                                      (.leaf [156, 293, 170, 185, 316, 191])
                                      (.leaf [516, 135, 139, 141, 143, 150, 151, 412, 542, 549, 173, 430, 559, 178, 311, 312, 697, 314, 315, 444, 189, 318, 319])))
                                  (.leaf [284, 167, 313, 189])))
                              (.leaf [156, 289, 164, 183, 185, 315]))
                            (.leaf [132, 156, 159, 185, 186]))
                          (.leaf [267, 155, 164, 307, 183, 185])))
                      (.branch 17 (2)
                        (.leaf [271, 163, 170, 309, 183, 184])
                        (.branch 18 (3)
                          (.branch 12 (1)
                            (.branch 11 (0)
                              (.branch 18 (2)
                                (.leaf [260, 158, 163, 169, 172, 183, 184, 187, 188])
                                (.branch 9 (0)
                                  (.leaf [282, 158, 171, 187, 188, 317])
                                  (.branch 10 (0)
                                    (.branch 12 (0)
                                      (.leaf [128, 288, 169, 184, 319])
                                      (.branch 16 (1)
                                        (.branch 16 (0)
                                          (.leaf [260, 168, 169, 184, 193])
                                          (.branch 7 (0)
                                            (.leaf [278, 158, 169, 184, 187, 322])
                                            (.branch 8 (1)
                                              (.branch 2 (1)
                                                (.branch 3 (-1)
                                                  (.branch 13 (1)
                                                    (.leaf [1028, 271, 1182, 163, 293, 297, 301, 814, 1071, 306, 308, 438, 824, 570, 187, 572, 573, 574, 320, 322, 323, 324, 325, 582])
                                                    (.leaf [289, 172, 185, 326]))
                                                  (.leaf [269, 414, 171, 443, 188, 325]))
                                                (.leaf [516, 267, 271, 414, 169, 309, 184, 443, 324]))
                                              (.leaf [516, 279, 414, 169, 184, 443, 323]))))
                                        (.leaf [286, 167, 315, 192])))
                                    (.leaf [155, 158, 187, 190]))))
                              (.branch 3 (-1)
                                (.branch 7 (0)
                                  (.leaf [139, 143, 150, 179, 181, 189])
                                  (.branch 8 (1)
                                    (.branch 9 (0)
                                      (.leaf [128, 282, 163, 183, 319])
                                      (.leaf [260, 907, 143, 283, 289, 165, 167, 556, 173, 430, 559, 178, 819, 180, 310, 312, 313, 314, 571, 188, 189, 190, 319]))
                                    (.leaf [132, 148, 151, 175, 190])))
                                (.leaf [139, 141, 148, 175, 179, 188])))
                            (.leaf [260, 267, 287, 172, 307, 185, 314]))
                          (.branch 3 (-1)
                            (.branch 11 (0)
                              (.branch 16 (1)
                                (.branch 16 (0)
                                  (.leaf [260, 271, 158, 168, 171, 309, 185, 187, 189])
                                  (.branch 7 (0)
                                    (.leaf [271, 278, 286, 171, 309, 185, 315, 318])
                                    (.branch 8 (1)
                                      (.branch 12 (1)
                                        (.branch 2 (1)
                                          (.branch 9 (0)
                                            (.leaf [128, 282, 158, 171, 185, 187, 322])
                                            (.branch 10 (0)
                                              (.leaf [772, 269, 527, 1566, 545, 293, 171, 301, 814, 1071, 306, 308, 309, 566, 568, 697, 571, 316, 318, 319, 576, 321, 578, 579])
                                              (.leaf [155, 158, 187, 195])))
                                          (.leaf [516, 267, 271, 414, 169, 309, 184, 443, 321]))
                                        (.leaf [132, 158, 159, 187, 192]))
                                      (.leaf [516, 279, 414, 169, 184, 443, 319]))))
                                (.leaf [286, 167, 315, 188]))
                              (.branch 7 (0)
                                (.leaf [139, 143, 150, 179, 181, 188])
                                (.branch 8 (1)
                                  (.branch 15 (2)
                                    (.branch 16 (2)
                                      (.branch 13 (2)
                                        (.branch 10 (1)
                                          (.branch 4 (0)
                                            (.leaf [260, 523, 538, 543, 170, 301, 814, 1071, 306, 307, 308, 566, 440, 569, 314, 1083, 316, 317, 318, 319, 576, 577, 322])
                                            (.leaf [132, 139, 143, 148, 175, 179, 194]))
                                          (.leaf [276, 155, 303, 193]))
                                        (.leaf [276, 289, 164, 303, 182, 320]))
                                      (.branch 10 (1)
                                        (.branch 13 (2)
                                          (.branch 4 (0)
                                            (.branch 9 (0)
                                              (.leaf [128, 142, 410, 171, 185, 186, 451])
                                              (.leaf [523, 287, 295, 170, 300, 173, 430, 559, 178, 435, 180, 310, 184, 186, 571, 188, 189, 190, 191, 320, 321, 194, 323]))
                                            (.leaf [132, 139, 143, 148, 175, 179, 194]))
                                          (.leaf [276, 289, 164, 303, 182, 321]))
                                        (.leaf [276, 155, 303, 192])))
                                    (.branch 10 (1)
                                      (.branch 4 (0)
                                        (.branch 13 (2)
                                          (.branch 12 (2)
                                            (.branch 17 (3)
                                              (.leaf [276, 293, 170, 303, 318, 195])
                                              (.leaf [260, 779, 282, 293, 167, 300, 173, 430, 559, 178, 691, 180, 310, 186, 571, 188, 189, 190, 319, 192, 321, 322, 323]))
                                            (.leaf [132, 276, 159, 303, 194]))
                                          (.leaf [276, 289, 164, 303, 182, 321]))
                                        (.leaf [132, 139, 143, 148, 175, 179, 192]))
                                      (.leaf [276, 155, 303, 191])))
                                  (.leaf [132, 148, 151, 175, 189]))))
                            (.leaf [139, 141, 148, 175, 179, 186])))))
                    (.branch 7 (0)
                      (.leaf [271, 276, 278, 163, 303, 309, 182, 311])
                      (.branch 8 (1)
                        (.branch 13 (2)
                          (.branch 15 (2)
                            (.branch 16 (2)
                              (.branch 2 (1)
                                (.branch 3 (-1)
                                  (.branch 9 (1)
                                    (.leaf [282, 163, 182, 318])
                                    (.branch 11 (0)
                                      (.leaf [260, 271, 286, 163, 309, 182, 319])
                                      (.leaf [260, 783, 532, 539, 543, 931, 554, 556, 301, 814, 1583, 306, 308, 565, 438, 311, 312, 569, 314, 315, 316, 317, 574, 1087])))
                                  (.leaf [269, 532, 163, 559, 182, 317]))
                                (.leaf [132, 134, 139, 188]))
                              (.branch 3 (-1)
                                (.branch 10 (1)
                                  (.branch 18 (4)
                                    (.leaf [276, 163, 167, 172, 303, 182, 187, 190])
                                    (.branch 17 (3)
                                      (.leaf [271, 163, 170, 309, 182, 191])
                                      (.branch 2 (1)
                                        (.branch 14 (4)
                                          (.branch 11 (0)
                                            (.leaf [128, 286, 167, 187, 322])
                                            (.leaf [260, 271, 1044, 538, 543, 419, 550, 295, 301, 814, 2095, 306, 308, 311, 312, 569, 826, 316, 573, 574, 575, 320, 193, 1090]))
                                          (.leaf [132, 143, 148, 162, 163, 175, 181, 185, 193]))
                                        (.leaf [132, 134, 139, 192]))))
                                  (.leaf [276, 155, 303, 189]))
                                (.leaf [269, 532, 163, 559, 182, 316])))
                            (.branch 3 (-1)
                              (.branch 10 (1)
                                (.branch 12 (2)
                                  (.branch 12 (1)
                                    (.leaf [148, 160, 165, 175, 186, 190])
                                    (.branch 10 (0)
                                      (.leaf [128, 260, 412, 293, 314, 447])
                                      (.branch 18 (4)
                                        (.leaf [132, 148, 163, 165, 172, 175, 182, 186, 192])
                                        (.branch 4 (0)
                                          (.branch 2 (1)
                                            (.branch 9 (1)
                                              (.leaf [282, 163, 182, 323])
                                              (.branch 14 (4)
                                                (.leaf [542, 549, 167, 298, 173, 430, 559, 178, 180, 183, 184, 313, 442, 187, 316, 317, 320, 193, 194, 323, 324])
                                                (.leaf [132, 148, 290, 163, 165, 175, 313, 186, 196])))
                                            (.leaf [132, 134, 139, 194]))
                                          (.leaf [260, 271, 532, 163, 559, 182, 321])))))
                                  (.leaf [132, 276, 159, 303, 189]))
                                (.leaf [276, 155, 303, 188]))
                              (.leaf [269, 532, 163, 559, 182, 315])))
                          (.branch 2 (1)
                            (.branch 9 (1)
                              (.leaf [148, 154, 161, 175, 185, 187])
                              (.branch 10 (1)
                                (.branch 12 (2)
                                  (.branch 12 (1)
                                    (.leaf [134, 160, 161, 185, 190])
                                    (.branch 10 (0)
                                      (.leaf [132, 134, 156, 161, 185, 191])
                                      (.branch 14 (4)
                                        (.branch 3 (-1)
                                          (.branch 11 (0)
                                            (.leaf [132, 134, 158, 161, 185, 194])
                                            (.branch 17 (3)
                                              (.leaf [262, 289, 170, 313, 195])
                                              (.branch 16 (3)
                                                (.leaf [143, 276, 673, 165, 170, 300, 173, 430, 815, 178, 180, 183, 184, 441, 186, 315, 316, 317, 320, 193, 578, 195, 196])
                                                (.leaf [532, 167, 559, 196]))))
                                          (.leaf [141, 404, 161, 431, 185, 193]))
                                        (.branch 18 (5)
                                          (.leaf [260, 271, 276, 291, 172, 303, 309, 320, 193])
                                          (.branch 13 (3)
                                            (.branch 15 (3)
                                              (.branch 11 (0)
                                                (.leaf [260, 262, 286, 171, 193, 324])
                                                (.branch 3 (-1)
                                                  (.leaf [527, 532, 291, 167, 298, 173, 430, 1071, 178, 180, 437, 183, 184, 186, 315, 316, 317, 321, 322, 195, 580, 197])
                                                  (.leaf [269, 788, 171, 815, 193, 325])))
                                              (.leaf [132, 404, 165, 431, 195]))
                                            (.leaf [132, 134, 276, 161, 303, 194]))))))
                                  (.leaf [132, 276, 159, 303, 189]))
                                (.leaf [276, 155, 303, 188])))
                            (.leaf [132, 134, 139, 186])))
                        (.leaf [132, 148, 151, 175, 184])))))
                (.leaf [134, 135, 180])))
            (.leaf [132, 137, 178]))))
      (.branch 3 (0)
        (.branch 4 (0)
          (.branch 9 (0)
            (.leaf [131, 133, 147, 154, 175, 178])
            (.branch 10 (1)
              (.branch 11 (1)
                (.leaf [275, 158, 303, 180])
                (.branch 12 (1)
                  (.branch 13 (1)
                    (.leaf [256, 771, 263, 265, 267, 1043, 278, 279, 669, 546, 547, 293, 295, 554, 556, 301, 814, 304, 305, 562, 563, 1716, 565, 1078])
                    (.branch 0 (0)
                      (.branch 2 (0)
                        (.branch 17 (2)
                          (.leaf [131, 134, 157, 161, 170, 180, 182, 185])
                          (.branch 18 (3)
                            (.leaf [289, 172, 310, 186])
                            (.branch 13 (2)
                              (.branch 14 (3)
                                (.branch 15 (2)
                                  (.leaf [386, 137, 402, 531, 150, 151, 160, 167, 173, 176, 177, 306, 307, 564, 437, 183, 184, 313, 314, 315, 316, 189])
                                  (.leaf [130, 160, 165, 181, 189]))
                                (.leaf [134, 140, 160, 163, 181, 184, 188]))
                              (.leaf [134, 160, 161, 181, 187]))))
                        (.leaf [134, 139, 157, 160, 180, 181, 184]))
                      (.leaf [134, 135, 183])))
                  (.branch 1 (0)
                    (.branch 2 (0)
                      (.branch 7 (0)
                        (.leaf [130, 150, 159, 181, 184])
                        (.branch 8 (1)
                          (.branch 15 (2)
                            (.branch 17 (3)
                              (.leaf [287, 170, 309, 187])
                              (.branch 13 (2)
                                (.leaf [263, 786, 1043, 282, 156, 543, 547, 294, 295, 556, 301, 304, 305, 306, 691, 1076, 310, 311, 312, 313, 570, 571, 572])
                                (.leaf [140, 156, 161, 179, 183, 188])))
                            (.branch 12 (2)
                              (.branch 13 (2)
                                (.branch 14 (3)
                                  (.branch 16 (3)
                                    (.branch 17 (3)
                                      (.leaf [258, 293, 170, 314, 191])
                                      (.leaf [130, 133, 135, 402, 531, 163, 293, 300, 173, 176, 177, 306, 307, 564, 182, 183, 184, 185, 186, 315, 316, 189, 190, 319]))
                                    (.leaf [514, 167, 190]))
                                  (.leaf [268, 156, 163, 179, 311, 189]))
                                (.leaf [258, 140, 161, 183, 188]))
                              (.leaf [258, 132, 159, 187])))
                          (.leaf [260, 279, 156, 179, 313])))
                      (.branch 0 (0)
                        (.branch 3 (-1)
                          (.branch 7 (0)
                            (.leaf [134, 142, 406, 287, 309, 185, 442])
                            (.branch 8 (1)
                              (.branch 9 (1)
                                (.leaf [267, 282, 157, 180, 311, 316])
                                (.branch 13 (2)
                                  (.leaf [134, 139, 402, 531, 287, 291, 165, 167, 298, 300, 173, 177, 307, 564, 182, 184, 185, 186, 187, 316, 317])
                                  (.branch 12 (2)
                                    (.branch 16 (3)
                                      (.branch 2 (1)
                                        (.branch 14 (4)
                                          (.branch 17 (3)
                                            (.leaf [262, 289, 170, 317, 194])
                                            (.leaf [271, 786, 1043, 412, 1313, 293, 298, 556, 301, 947, 1076, 310, 312, 313, 314, 315, 572, 829, 574, 319, 320, 577, 322]))
                                          (.branch 13 (3)
                                            (.leaf [132, 390, 143, 531, 547, 165, 298, 300, 173, 430, 307, 564, 182, 184, 185, 186, 187, 316, 318, 191, 192, 321, 322])
                                            (.leaf [260, 262, 289, 168, 191, 322])))
                                        (.leaf [132, 134, 139, 192]))
                                      (.leaf [514, 167, 191]))
                                    (.leaf [258, 132, 159, 190]))))
                              (.leaf [260, 279, 156, 179, 315])))
                          (.leaf [130, 139, 141, 183, 185]))
                        (.leaf [134, 135, 184])))
                    (.leaf [132, 137, 182]))))
              (.leaf [258, 155, 179])))
          (.leaf [130, 133, 143, 177]))
        (.leaf [130, 131, 133, 141, 176]))))

set_option maxRecDepth 10000 in
private theorem evenBaseBound : boundBaseTest evenFloorTerms = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem evenExplicitTree :
    checkFast evenFloorTerms.size (PackedRows.ofArray explicitBaseRows) evenFloorCases = true := by
  decide +kernel

theorem independentEvenFloorCertificate :
    check evenFloorTerms.size (baseRows evenFloorTerms) evenFloorCases = true :=
  certifyFast _ _ evenBaseBound (explicitBaseRows_eq ▸ evenExplicitTree)

theorem independentEvenFloorBound (q t x y : ℤ) (hq : 2 ≤ q)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ q - 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ q - 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ q - 1) :
    0 ≤ floorSum evenFloorTerms q t x y :=
  certifiedFloors _ _ independentEvenFloorCertificate q t x y hq ht₀ ht₁ hx₀ hx₁ hy₀ hy₁

end A176477.Independent

namespace A176477.Independent

open A176477.FloorCertificate Finset

private theorem affine_mod_div (f : FloorTerm) (q t x y : ℤ) (hq : q ≠ 0) :
    affine f t x y / q = affine f (t % q) (x % q) (y % q) / q +
      (f.x * (t / q) + f.y * (x / q) + f.z * (y / q)) := by
  have h : affine f t x y = affine f (t % q) (x % q) (y % q) +
      q * (f.x * (t / q) + f.y * (x / q) + f.z * (y / q)) := by
    unfold affine
    linear_combination (norm := ring) -f.x * (Int.emod_add_mul_ediv t q) -
      f.y * (Int.emod_add_mul_ediv x q) - f.z * (Int.emod_add_mul_ediv y q)
  rw [h, Int.add_ediv_of_dvd_right (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hq]

theorem evenFloorBound_global (q t x y : ℤ) (hq : 2 ≤ q) :
    0 ≤ floorSum evenFloorTerms q t x y := by
  have hpos : 0 < q := by omega
  have hnz := ne_of_gt hpos
  have h := independentEvenFloorBound q (t % q) (x % q) (y % q) hq
    (Int.emod_nonneg t hnz) (by have := Int.emod_lt_of_pos t hpos; omega)
    (Int.emod_nonneg x hnz) (by have := Int.emod_lt_of_pos x hpos; omega)
    (Int.emod_nonneg y hnz) (by have := Int.emod_lt_of_pos y hpos; omega)
  have hc (a b c : ℤ) :
      (∑ j ∈ range evenFloorTerms.size,
        let row := evenFloorTerms[j]?.getD default
        row.weight * (row.x * a + row.y * b + row.z * c)) = 0 := by
    simp [evenFloorTerms, Finset.sum_range_succ] <;> ring
  have he : floorSum evenFloorTerms q t x y =
      floorSum evenFloorTerms q (t % q) (x % q) (y % q) := by
    unfold floorSum
    calc
      _ = ∑ j ∈ range evenFloorTerms.size,
          let row := evenFloorTerms[j]?.getD default
          row.weight * (affine row (t % q) (x % q) (y % q) / q) +
            row.weight * (row.x * (t / q) + row.y * (x / q) + row.z * (y / q)) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only
        rw [affine_mod_div _ q t x y hnz, mul_add]
      _ = _ := by rw [Finset.sum_add_distrib, hc, add_zero]
  exact he ▸ h

private theorem evenFloor_affine_nonneg (t x y : ℕ) (hxy : x + y ≤ t) (j : ℕ)
    (hj : j < evenFloorTerms.size) :
    0 ≤ affine (evenFloorTerms[j]?.getD default) t x y := by
  have hj' : j < 19 := by simpa [evenFloorTerms] using hj
  interval_cases j <;> simp [evenFloorTerms, affine] <;> omega

def evenFactorialProduct (weight : FloorTerm → ℕ) (t x y : ℕ) : ℕ :=
  ∏ j ∈ range evenFloorTerms.size,
    let row := evenFloorTerms[j]?.getD default
    (affine row t x y).toNat.factorial ^ weight row

def positiveWeight (row : FloorTerm) : ℕ := row.weight.toNat

def negativeWeight (row : FloorTerm) : ℕ := (-row.weight).toNat

theorem evenFactorialProduct_ne_zero (weight : FloorTerm → ℕ) (t x y : ℕ) :
    evenFactorialProduct weight t x y ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact pow_ne_zero _ (Nat.factorial_ne_zero _)

private theorem factorization_evenFactorialProduct (weight : FloorTerm → ℕ) (t x y p : ℕ) :
    (evenFactorialProduct weight t x y).factorization p =
    ∑ j ∈ range evenFloorTerms.size,
      let row := evenFloorTerms[j]?.getD default
      weight row * ((affine row t x y).toNat.factorial).factorization p := by
  unfold evenFactorialProduct
  rw [Nat.factorization_prod_apply (fun _ _ => pow_ne_zero _ (Nat.factorial_ne_zero _))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.factorization_pow]
  rfl

set_option maxHeartbeats 1000000 in
theorem evenFactorialValuation (t x y p : ℕ) (hxy : x + y ≤ t) (hp : p.Prime) :
    (evenFactorialProduct negativeWeight t x y).factorization p ≤
      (evenFactorialProduct positiveWeight t x y).factorization p := by
  let b := 1 + ∑ j ∈ range evenFloorTerms.size,
    Nat.log p (affine (evenFloorTerms[j]?.getD default) t x y).toNat
  have hb (j : ℕ) (hj : j ∈ range evenFloorTerms.size) :
      Nat.log p (affine (evenFloorTerms[j]?.getD default) t x y).toNat < b := by
    have h := Finset.single_le_sum (f := fun j =>
      Nat.log p (affine (evenFloorTerms[j]?.getD default) t x y).toNat)
      (fun _ _ => Nat.zero_le _) hj
    dsimp [b]
    omega
  have he (weight : FloorTerm → ℕ) : ((evenFactorialProduct weight t x y).factorization p : ℤ) =
      ∑ j ∈ range evenFloorTerms.size,
        let row := evenFloorTerms[j]?.getD default
        (weight row : ℤ) * (∑ i ∈ Ico 1 b, affine row t x y / (p : ℤ) ^ i) := by
    rw [factorization_evenFactorialProduct]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.factorization_factorial hp (hb j hj)]
    push_cast
    rw [Int.toNat_of_nonneg (evenFloor_affine_nonneg t x y hxy j (mem_range.mp hj))]
  suffices h : 0 ≤ ((evenFactorialProduct positiveWeight t x y).factorization p : ℤ) -
      ((evenFactorialProduct negativeWeight t x y).factorization p : ℤ) by exact_mod_cast sub_nonneg.mp h
  rw [he, he, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  have hw (row : FloorTerm) : (positiveWeight row : ℤ) - (negativeWeight row : ℤ) = row.weight := by
    unfold positiveWeight negativeWeight
    omega
  simp_rw [hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i hi
  have hi' := (Finset.mem_Ico.mp hi).1
  have hq : 2 ≤ (p : ℤ) ^ i := by
    exact_mod_cast (hp.two_le.trans (Nat.le_pow hi' : p ≤ p ^ i))
  exact evenFloorBound_global ((p : ℤ) ^ i) t x y hq

theorem evenFactorialDivisibility (t x y : ℕ) (hxy : x + y ≤ t) :
    evenFactorialProduct negativeWeight t x y ∣ evenFactorialProduct positiveWeight t x y := by
  apply (Nat.factorization_le_iff_dvd (evenFactorialProduct_ne_zero negativeWeight t x y)
    (evenFactorialProduct_ne_zero positiveWeight t x y)).mp
  intro p
  by_cases hp : p.Prime
  · exact evenFactorialValuation _ _ _ _ hxy hp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end A176477.Independent

namespace A176477.Independent

open A176477.FloorCertificate Finset

private def naturalArg (t x y i : ℕ) : ℕ :=
  (#[y, x, x + y, t - (x + y), t - y, t, t + 1, t + x, t + x + 1, t + x + y + 1,
    2 * t + 1, 2 * t + 2, 2 * t + x + 1, 2 * t + x + y + 1, 2 * t + 2 * x + 2 * y + 2,
    3 * t + x + 1, 4 * t + 2, 4 * t + 2 * x + 2, 4 * t + 2 * x + 2 * y + 2] : Array ℕ)[i]?.getD 0

private theorem naturalArg_eq (t x y : ℕ) (hxy : x + y ≤ t) (i : ℕ) :
    (affine (evenFloorTerms[i]?.getD default) t x y).toNat = naturalArg t x y i := by
  by_cases h : i < 19
  · interval_cases i <;> simp [naturalArg, evenFloorTerms, affine] <;> omega
  · unfold naturalArg
    have h₁ : evenFloorTerms.size ≤ i := by simpa [evenFloorTerms] using Nat.le_of_not_gt h
    have h₂ : (#[y, x, x + y, t - (x + y), t - y, t, t + 1, t + x, t + x + 1, t + x + y + 1,
      2 * t + 1, 2 * t + 2, 2 * t + x + 1, 2 * t + x + y + 1, 2 * t + 2 * x + 2 * y + 2,
      3 * t + x + 1, 4 * t + 2, 4 * t + 2 * x + 2, 4 * t + 2 * x + 2 * y + 2] : Array ℕ).size ≤ i :=
      Nat.le_of_not_gt h
    rw [Array.getElem?_eq_none h₁, Array.getElem?_eq_none h₂]
    change (0 * (t : ℤ) + 0 * (x : ℤ) + 0 * (y : ℤ) + 0).toNat = 0
    simp

theorem evenFactorialNumerator (t x y : ℕ) (hxy : x + y ≤ t) :
    evenFactorialProduct positiveWeight t x y =
      t.factorial ^ 3 * (t + x).factorial * (t + x + y + 1).factorial ^ 2 *
        (2 * t + 2).factorial ^ 4 * (4 * t + 2 * x + 2).factorial ^ 2 *
        (4 * t + 2 * x + 2 * y + 2).factorial ^ 2 := by
  unfold evenFactorialProduct
  simp_rw [naturalArg_eq t x y hxy]
  simp [evenFloorTerms, positiveWeight, naturalArg, Finset.prod_range_succ] <;> ring

theorem evenFactorialDenominator (t x y : ℕ) (hxy : x + y ≤ t) :
    evenFactorialProduct negativeWeight t x y =
      y.factorial * x.factorial * (x + y).factorial * (t - (x + y)).factorial *
        (t - y).factorial * (t + 1).factorial ^ 4 * (t + x + 1).factorial *
        (2 * t + 1).factorial ^ 2 * (2 * t + x + 1).factorial ^ 2 *
        (2 * t + x + y + 1).factorial ^ 2 * (2 * t + 2 * x + 2 * y + 2).factorial ^ 2 *
        (3 * t + x + 1).factorial * (4 * t + 2).factorial := by
  unfold evenFactorialProduct
  simp_rw [naturalArg_eq t x y hxy]
  simp [evenFloorTerms, negativeWeight, naturalArg, Finset.prod_range_succ] <;> ring

end A176477.Independent

namespace A176477.Independent

open Finset

def IsDyadic (q : ℚ) : Prop := ∃ z : ℤ, ∃ k : ℕ, q = (z : ℚ) / 2 ^ k

theorem dyadic_integer (z : ℤ) : IsDyadic (z : ℚ) := ⟨z, 0, by simp⟩

theorem dyadic_add {u v : ℚ} (hu : IsDyadic u) (hv : IsDyadic v) : IsDyadic (u + v) := by
  obtain ⟨a, i, rfl⟩ := hu
  obtain ⟨b, j, rfl⟩ := hv
  refine ⟨a * 2 ^ j + b * 2 ^ i, i + j, ?_⟩
  push_cast
  rw [pow_add]
  have hi : (2 : ℚ) ^ i ≠ 0 := by positivity
  have hj : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp [hi, hj]

theorem dyadic_mul {u v : ℚ} (hu : IsDyadic u) (hv : IsDyadic v) : IsDyadic (u * v) := by
  obtain ⟨a, i, rfl⟩ := hu
  obtain ⟨b, j, rfl⟩ := hv
  refine ⟨a * b, i + j, ?_⟩
  push_cast
  rw [pow_add]
  ring

theorem dyadic_pow {u : ℚ} (hu : IsDyadic u) (n : ℕ) : IsDyadic (u ^ n) := by
  induction n with
  | zero => simpa using dyadic_integer 1
  | succ n ih => rw [pow_succ]; exact dyadic_mul ih hu

theorem dyadic_sum {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, IsDyadic (f x)) : IsDyadic (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dyadic_integer 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dyadic_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

theorem dyadic_factorial_ratio (t x y : ℕ) (hxy : x + y ≤ t) :
    IsDyadic ((evenFactorialProduct positiveWeight t x y : ℚ) /
      (evenFactorialProduct negativeWeight t x y : ℚ)) := by
  obtain ⟨v, hv⟩ := evenFactorialDivisibility t x y hxy
  refine ⟨v, 0, ?_⟩
  rw [hv]
  push_cast
  have h : (evenFactorialProduct negativeWeight t x y : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (evenFactorialProduct_ne_zero negativeWeight t x y)
  field_simp [h]

end A176477.Independent

namespace A176477.Independent

open EvenCertificate Bailey Saalschutz Finset


private theorem factorial_ne (n : ℕ) : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.factorial_ne_zero

private theorem rising_negative_factorial (t k : ℕ) (h : k ≤ t) :
    affineProduct (-(t : ℚ)) 1 k = (-1 : ℚ) ^ k * ((Nat.factorial t : ℕ) : ℚ) / ((Nat.factorial (t - k) : ℕ) : ℚ) := by
  have he := rising_reflect (1 : ℚ) t k h
  rw [sub_self, zero_sub, rising_one, rising_one] at he
  exact (eq_div_iff (factorial_ne _)).2 he

private theorem central_factorial (m : ℕ) :
    (Nat.centralBinom m : ℚ) = ((Nat.factorial (2 * m) : ℕ) : ℚ) / (((Nat.factorial m : ℕ) : ℚ)) ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (factorial_ne m))).2
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at h
  exact_mod_cast (by simpa [pow_two, Nat.mul_assoc, Nat.centralBinom] using h :
    Nat.centralBinom m * m.factorial ^ 2 = (2 * m).factorial)

private theorem primary_factor (t x : ℕ) :
    primary t * affineProduct (1 + primary t) 1 t / affineProduct (primary t) 1 x = ((Nat.factorial (4 * t + 2) : ℕ) : ℚ) / ((Nat.factorial (3 * t + x + 1) : ℕ) : ℚ) := by
  have ha (k : ℕ) : affineProduct (primary t) 1 k = ((Nat.factorial (3 * t + k + 1) : ℕ) : ℚ) / ((Nat.factorial (3 * t + 1) : ℕ) : ℚ) := by
    simpa only [show primary t = ((3 * t + 1 : ℕ) : ℚ) + 1 by unfold primary; push_cast; ring,
      show 3 * t + 1 + k = 3 * t + k + 1 by omega] using rising_nat_factorial (3 * t + 1) k
  have he := rising_extend (primary t) t
  rw [add_comm (primary t) 1] at he
  rw [← he, ha, ha, show 3 * t + (t + 1) + 1 = 4 * t + 2 by omega]
  field_simp [factorial_ne]

private theorem first_factor (t x : ℕ) :
    affineProduct ((t : ℚ) + 1) 1 x / (((t : ℚ) + 1) * affineProduct ((t : ℚ) + 2) 1 x) =
      ((Nat.factorial (t + x) : ℕ) : ℚ) / ((Nat.factorial (t + x + 1) : ℕ) : ℚ) := by
  have he := rising_extend ((t : ℚ) + 1) x
  rw [show (t : ℚ) + 1 + 1 = (t : ℚ) + 2 by ring] at he
  rw [← he, rising_nat_factorial, rising_nat_factorial, show t + (x + 1) = t + x + 1 by omega]
  field_simp [factorial_ne]

private theorem upper_half (t k : ℕ) :
    affineProduct (repeatedUpper t) 1 k =
      ((Nat.factorial (4 * t + 2 * k + 2) : ℕ) : ℚ) * ((Nat.factorial (2 * t + 1) : ℕ) : ℚ) /
        ((4 : ℚ) ^ k * ((Nat.factorial (2 * t + k + 1) : ℕ) : ℚ) * ((Nat.factorial (4 * t + 2) : ℕ) : ℚ)) := by
  simpa only [show repeatedUpper t = ((2 * t + 1 : ℕ) : ℚ) + 1 / 2 by
      unfold repeatedUpper; push_cast; ring,
    show 2 * (2 * t + k + 1) = 4 * t + 2 * k + 2 by omega,
    show 2 * (2 * t + 1) = 4 * t + 2 by omega,
    show 2 * t + 1 + k = 2 * t + k + 1 by omega] using rising_half_factorial (2 * t + 1) k

private theorem lower_half (t k : ℕ) :
    affineProduct ((t : ℚ) + 3 / 2) 1 k =
      ((Nat.factorial (2 * t + 2 * k + 2) : ℕ) : ℚ) * ((Nat.factorial (t + 1) : ℕ) : ℚ) /
        ((4 : ℚ) ^ k * ((Nat.factorial (t + k + 1) : ℕ) : ℚ) * ((Nat.factorial (2 * t + 2) : ℕ) : ℚ)) := by
  simpa only [show (t : ℚ) + 3 / 2 = ((t + 1 : ℕ) : ℚ) + 1 / 2 by push_cast; ring,
    show 2 * (t + k + 1) = 2 * t + 2 * k + 2 by omega,
    show 2 * (t + 1) = 2 * t + 2 by omega,
    show t + 1 + k = t + k + 1 by omega] using rising_half_factorial (t + 1) k

def powerFactor (t x y : ℕ) : ℚ :=
  (-1 : ℚ) ^ (t - (x + y) + y) * ((4 : ℚ) ^ t) ^ 2 / (512 * ((4 : ℚ) ^ x) ^ 2)

set_option maxHeartbeats 2000000 in
theorem transformed_factorial (t x y : ℕ) (h : x + y ≤ t) :
    transformedTerm t (x + y) x =
      powerFactor t x y * ((evenFactorialProduct positiveWeight t x y : ℚ) /
        (evenFactorialProduct negativeWeight t x y : ℚ)) := by
  have h₁ : primary t - firstUpper t = (t : ℚ) + 1 := by
    unfold primary firstUpper
    ring
  have h₂ : 1 + primary t - firstUpper t = (t : ℚ) + 2 := by unfold primary firstUpper; ring
  have h₃ : 1 + primary t - repeatedUpper t = (t : ℚ) + 3 / 2 := by unfold primary repeatedUpper; ring
  have h₄ : (t : ℚ) + 3 / 2 - repeatedUpper t = -(t : ℚ) := by
    unfold repeatedUpper
    ring
  have h₅ : 1 + primary t - 1 = primary t := by ring
  have h₆ : (t : ℚ) + 1 ≠ 0 := by positivity
  unfold transformedTerm lower amplitude
  simp only [h₁, h₂, h₃, h₄, h₅, Nat.sub_zero, affineProduct_zero, one_mul,
    show x + y - x = y by omega]
  calc
    _ =
      (((Nat.factorial t : ℕ) : ℚ) * (Nat.centralBinom (2 * t + 1) : ℚ) ^ 4 / 512) *
        (primary t * affineProduct (1 + primary t) 1 t / affineProduct (primary t) 1 x) *
        (affineProduct ((t : ℚ) + 1) 1 x / (((t : ℚ) + 1) * affineProduct ((t : ℚ) + 2) 1 x)) *
        ((affineProduct (repeatedUpper t) 1 (x + y)) ^ 2 * (affineProduct (repeatedUpper t) 1 x) ^ 2) /
          (((affineProduct ((t : ℚ) + 3 / 2) 1 t) ^ 2) * ((affineProduct ((t : ℚ) + 3 / 2) 1 (x + y)) ^ 2)) *
        (affineProduct (-(t : ℚ)) 1 (t - (x + y)) * affineProduct (-(t : ℚ)) 1 y) /
          (((Nat.factorial (t - (x + y)) : ℕ) : ℚ) * ((Nat.factorial y : ℕ) : ℚ) * ((Nat.factorial x : ℕ) : ℚ)) := by
      simp only [rising_one, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [ primary_factor, first_factor, central_factorial, upper_half, upper_half,
        lower_half, lower_half, rising_negative_factorial t _ (by omega),
        rising_negative_factorial t _ (by omega), evenFactorialNumerator t x y h,
        evenFactorialDenominator t x y h]
      rw [show t - (t - (x + y)) = x + y by omega, show 2 * (2 * t + 1) = 4 * t + 2 by omega,
        show 2 * t + 2 * t + 2 = 4 * t + 2 by omega, show t + t + 1 = 2 * t + 1 by omega,
        show 4 * t + 2 * (x + y) + 2 = 4 * t + 2 * x + 2 * y + 2 by omega,
        show 2 * t + 2 * (x + y) + 2 = 2 * t + 2 * x + 2 * y + 2 by omega,
        show 2 * t + (x + y) + 1 = 2 * t + x + y + 1 by omega,
        show t + (x + y) + 1 = t + x + y + 1 by omega]
      unfold powerFactor
      rw [pow_add (-1 : ℚ)]
      push_cast
      field_simp (disch := first | exact factorial_ne _ | positivity) <;> ring

private theorem powerFactor_dyadic (t x y : ℕ) : IsDyadic (powerFactor t x y) := by
  refine ⟨(-1 : ℤ) ^ (t - (x + y) + y) * (4 ^ t) ^ 2, 9 + 4 * x, ?_⟩
  unfold powerFactor
  push_cast
  have he : (512 : ℚ) * ((4 : ℚ) ^ x) ^ 2 = (2 : ℚ) ^ (9 + 4 * x) := by
    rw [show (512 : ℚ) = 2 ^ 9 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he]

theorem evenValue_dyadic (t : ℕ) : IsDyadic (evenValue t) := by
  rw [andrews_even]
  apply dyadic_sum
  intro s hs
  apply dyadic_sum
  intro x hx
  have hst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hxs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  let y := s - x
  have hy : x + y = s := Nat.add_sub_of_le hxs
  rw [← hy, transformed_factorial t x y (by omega)]
  exact dyadic_mul (powerFactor_dyadic t x y) (dyadic_factorial_ratio t x y (by omega))

end A176477.Independent

namespace A176477.Independent

theorem recurrence_integer_of_dyadic (n : ℕ) (h : IsDyadic (OMA.S_oeis_a176477.a n)) :
    ∃ z : ℤ, OMA.S_oeis_a176477.a n = z := by
  obtain ⟨z, k, hk⟩ := h
  let q := OMA.S_oeis_a176477.a n
  have hd : q.den ∣ 2 ^ k := by
    apply denominator_dvd_of_scaled q (2 ^ k) (by positivity) z
    change (↑(2 ^ k : ℕ) : ℚ) * OMA.S_oeis_a176477.a n = z
    rw [hk]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  have hc : q.den ∣ oddDenominator n := by
    apply denominator_dvd_of_scaled q (oddDenominator n) (denominator_pos n) (numerator n : ℤ)
    simpa using cleared_recurrence n
  have hodd : Odd q.den := Odd.of_dvd_nat (denominator_odd n) hc
  have hcop := (Nat.coprime_two_right.mpr hodd).pow_right k
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp (hcop.eq_one_of_dvd hd)).symm⟩

theorem all_even_integral (t : ℕ) : ∃ z : ℤ, OMA.S_oeis_a176477.a (2 * t) = z := by
  by_cases ht : t = 0
  · subst t
    exact ⟨0, by norm_num [OMA.S_oeis_a176477.a]⟩
  · apply recurrence_integer_of_dyadic
    rw [← evenValue_eq t (by omega)]
    exact evenValue_dyadic t

end A176477.Independent

namespace A176477.Independent

open EvenCertificate A176477.Dougall Finset

private theorem affine_rising (z : ℚ) (k : ℕ) :
    affineProduct z 1 k = rising z k := by
  simp [affineProduct, rising_prod]

private theorem affine_double (z : ℚ) (k : ℕ) :
    affineProduct z 2 k = rising (z / 2) k * (2 : ℚ) ^ k := by
  exact (rising_scale z 2 (by norm_num) k).symm

def independentOriginalTerm (p t k : ℕ) : ℚ :=
  let a := (3 * (p : ℚ) + 1) / 2
  (a + 2 * k) / a * rising (-(t : ℚ)) k * rising (p : ℚ) k * rising ((p : ℚ) + 1 / 2) k ^ 4 /
    (rising (2 * (p : ℚ) + 1) k * rising ((t : ℚ) + 2) k * rising (1 + (p : ℚ) / 2) k ^ 4)

private theorem kernel_rising (t : ℚ) (k : ℕ) :
    kernel t k =
      rising (-t) k * rising (2 * t + 1) k * rising (2 * t + 3 / 2) k ^ 4 /
        (rising (4 * t + 3) k * rising (t + 2) k * rising (t + 3 / 2) k ^ 4) := by
  unfold kernel
  simp only [affine_rising, affine_double, mul_pow,
    show (4 * t + 3) / 2 = 2 * t + 3 / 2 by ring,
    show (2 * t + 3) / 2 = t + 3 / 2 by ring, ← mul_assoc]
  exact mul_div_mul_right _ _ (by positivity : ((2 : ℚ) ^ k) ^ 4 ≠ 0)

theorem independent_even_index_sum (p t : ℕ) (ht : 1 ≤ t) (hp : p = 2 * t + 1) :
    OMA.S_oeis_a176477.a (p - 1) =
      ((Nat.centralBinom p : ℚ) ^ 4 * (3 * (p : ℚ) + 1) / (512 * ((p : ℚ) + 1))) *
        ∑ k ∈ range (t + 1), independentOriginalTerm p t k := by
  have hpQ : (p : ℚ) = 2 * (t : ℚ) + 1 := by exact_mod_cast hp
  rw [show p - 1 = 2 * t by omega, ← evenValue_eq t ht]
  unfold evenValue weightedSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold weightedTerm amplitude independentOriginalTerm
  rw [kernel_rising, hpQ, ← hp]
  have h₁ : 0 < (t : ℚ) + 1 := by positivity
  have h₂ : 0 < 3 * (t : ℚ) + 2 := by positivity
  rw [show (3 * (2 * (t : ℚ) + 1) + 1) / 2 = 3 * (t : ℚ) + 2 by ring,
    show 2 * (t : ℚ) + 1 + 1 / 2 = 2 * (t : ℚ) + 3 / 2 by ring,
    show 2 * (2 * (t : ℚ) + 1) + 1 = 4 * (t : ℚ) + 3 by ring,
    show 1 + (2 * (t : ℚ) + 1) / 2 = (t : ℚ) + 3 / 2 by ring]
  field_simp (disch := positivity) <;> ring

end A176477.Independent

namespace A176477.Dougall

open Finset

theorem old_analytic (p t k : ℕ) : analyticSummand p t k 0 = A176477.Independent.independentOriginalTerm p t k := by
  have hquartic (z : ℚ) : rationalQuartic p k 0 z = rising z k ^ 4 := by
    rw [rationalQuartic, rising_prod, ← Finset.prod_pow]
    simp
  have hA : ((3 * (p : ℚ) + 1) / 2 + 2 * k) / ((3 * (p : ℚ) + 1) / 2) =
      (3 * (p : ℚ) + 1 + 4 * k) / (3 * (p : ℚ) + 1) := by
    field_simp
    ring
  unfold analyticSummand rationalCommon A176477.Independent.independentOriginalTerm
  dsimp only
  rw [hquartic, hquartic, hA]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem new_analytic (p t k : ℕ) (hp : p = 2 * t + 1) : analyticSummand p t k 1 = deformedTerm t k := by
  have hp' : (p : ℚ) = 2 * (t : ℚ) + 1 := by exact_mod_cast hp
  have hA : (3 * (p : ℚ) + 1) = 2 * (3 * (t : ℚ) + 2) := by rw [hp']; ring
  have hB : ((3 * (p : ℚ) + 1 + 4 * k) / (3 * (p : ℚ) + 1)) =
      (3 * (t : ℚ) + 2 + 2 * k) / (3 * (t : ℚ) + 2) := by rw [hA]; field_simp; ring
  have hz₁ : (p : ℚ) + 1 / 2 = 2 * (t : ℚ) + 3 / 2 := by rw [hp']; ring
  have hz₂ : 1 + (p : ℚ) / 2 = (t : ℚ) + 3 / 2 := by rw [hp']; ring
  have hu : (p : ℚ) / 2 = (t : ℚ) + 1 / 2 := by rw [hp']; ring
  have hden : 2 * (p : ℚ) + 1 = 4 * (t : ℚ) + 3 := by rw [hp']; ring
  unfold analyticSummand rationalCommon rationalQuartic deformedTerm
  rw [hB, hz₁, hz₂, hu, hden, hp']
  simp only [Nat.cast_one, one_mul, div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def localSum (p t m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) : A176477.LocalIntegers p :=
  ∑ k : Fin (t + 1), localSummand p t k m hp hpt (Nat.le_of_lt_succ k.isLt)

theorem rational_localSum (p t m : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) :
    A176477.ratHom p hp.one_lt (localSum p t m hp hpt) = ∑ k ∈ range (t + 1), analyticSummand p t k m := by
  unfold localSum
  simp only [map_sum, rationalSummand_analytic]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => analyticSummand p t k m) (t + 1)

theorem mod_localSum_eq (p t : ℕ) (hp : p.Prime) (hpt : p = 2 * t + 1) :
    A176477.modHom p (localSum p t 0 hp hpt) = A176477.modHom p (localSum p t 1 hp hpt) := by
  unfold localSum
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact projectedSummands_agree p t k hp hpt (Nat.le_of_lt_succ k.isLt)

theorem hom_evenLinear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p t : ℕ) (s : R) :
    f (evenLinear p t s) = evenLinear p t (f s) := by
  simp only [evenLinear, map_prod, map_add, map_mul, map_ofNat, map_natCast, map_one]

theorem hom_conjugateQuadratic {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p t : ℕ) (s : R) :
    f (conjugateQuadratic p t s) = conjugateQuadratic p t (f s) := by
  simp only [conjugateQuadratic, map_prod, map_add, map_mul, map_pow, map_ofNat, map_natCast, map_one]

private theorem combine_modular {R : Type*} [CommRing R] (p C m S U B G : R)
    (h2 : IsUnit (2 : R)) (hp : IsUnit (p + 1)) (hB : IsUnit B)
    (hOld : 512 * (p + 1) * m = C ^ 4 * (1 + 3 * p) * S)
    (hNew : (1 + 3 * p) * B * S = 2 * (p + 1) * U)
    (hProd : C ^ 7 * U = 2 ^ 7 * G * B) : 2 * C ^ 3 * m = G := by
  have hm : 256 * m * B = C ^ 4 * U := by
    apply (h2.mul hp).mul_left_cancel
    linear_combination (norm := ring) B * hOld + C ^ 4 * hNew
  apply ((h2.pow 7).mul hB).mul_right_cancel
  linear_combination (norm := ring) C ^ 3 * hm + hProd

private theorem rationalProduct_denominator_ne (p t : ℕ) (hpt : p = 2 * t + 1) :
    evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t (1 : ℚ) ≠ 0 := by
  have hpt' : (p : ℚ) = 2 * (t : ℚ) + 1 := by exact_mod_cast hpt
  have hp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  unfold evenLinear conjugateQuadratic
  apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  all_goals
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' : (j : ℚ) < (t : ℚ) := by exact_mod_cast Finset.mem_range.mp hj
    have hj₀ : 0 ≤ (j : ℚ) := by positivity
  · intro h
    linarith
  · intro h
    linarith
  · positivity

theorem normalized_prime_congruence (p m : ℕ) (hp : p.Prime) (hbig : 5 < p)
    (hm : OMA.S_oeis_a176477.a (p - 1) = m) :
    (p : ℤ) ^ 5 ∣ 2 * (Nat.centralBinom p : ℤ) ^ 3 * m - 256 ^ (p - 1) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, hpt₀⟩ := hOdd
  have hpt : p = 2 * t + 1 := by omega
  have ht : 1 ≤ t := by omega
  let P : A176477.LocalIntegers p := p
  let C : A176477.LocalIntegers p := Nat.centralBinom p
  let U : A176477.LocalIntegers p := evenLinear p t (-4) * evenLinear p t 0 * conjugateQuadratic p t (-1)
  let B : A176477.LocalIntegers p := evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t 1
  have hOld : 512 * (P + 1) * (m : A176477.LocalIntegers p) = C ^ 4 * (1 + 3 * P) * localSum p t 0 hp hpt := by
    apply A176477.ratHom_injective p hp.one_lt
    simp only [P, C, map_mul, map_add, map_natCast, map_ofNat, map_one, map_pow, rational_localSum, old_analytic]
    rw [← hm, A176477.Independent.independent_even_index_sum p t ht hpt]
    field_simp <;> ring
  have hNew : (1 + 3 * P) * B * localSum p t 1 hp hpt = 2 * (P + 1) * U := by
    apply A176477.ratHom_injective p hp.one_lt
    simp only [P, B, U, map_mul, map_add, map_natCast, map_ofNat, map_one, map_zero, map_neg,
      hom_evenLinear, hom_conjugateQuadratic, rational_localSum, new_analytic p t _ hpt]
    rw [rational_evaluation p t hpt, rationalProduct]
    let Bq : ℚ := evenLinear p t 2 * evenLinear p t (-2) * conjugateQuadratic p t 1
    let Uq : ℚ := evenLinear p t (-4) * evenLinear p t 0 * conjugateQuadratic p t (-1)
    let A : ℚ := 1 + 3 * (p : ℚ)
    have hB : Bq ≠ 0 := rationalProduct_denominator_ne p t hpt
    have hA : A ≠ 0 := by unfold A; positivity
    change A * Bq * (2 * ((p : ℚ) + 1) / A * (Uq / Bq)) = 2 * ((p : ℚ) + 1) * Uq
    rw [show A * Bq * (2 * ((p : ℚ) + 1) / A * (Uq / Bq)) =
      (A * (2 * ((p : ℚ) + 1) / A)) * (Bq * (Uq / Bq)) by ring,
      mul_div_cancel₀ _ hA, mul_div_cancel₀ _ hB]
  have hOldR := congrArg (A176477.modHom p) hOld
  have hNewR := congrArg (A176477.modHom p) hNew
  simp only [P, C, B, U, map_mul, map_add, map_natCast, map_ofNat, map_one, map_zero, map_neg,
    map_pow, hom_evenLinear, hom_conjugateQuadratic] at hOldR hNewR
  rw [← mod_localSum_eq p t hp hpt] at hNewR
  obtain ⟨hden, hprod⟩ := modular_closed_product p t hp hbig hpt
  have h2 : IsUnit (2 : ZMod (p ^ 5)) := by
    rw [← Nat.cast_two]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (5 : ℕ))).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hup : IsUnit ((p : ZMod (p ^ 5)) + 1) := by
    have hh := A176477.isUnit_of_nonzero_reduce p hp ((p : ℤ) + 1) (by simp)
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hh
  have hcongr := combine_modular _ _ _ _ _ _ _ h2 hup hden hOldR hNewR hprod
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr hcongr

end A176477.Dougall

theorem OMA.solution : type_of% @OMA.S_oeis_a176477.main := by
  have hIntegral := A176477.Independent.integrality_from_even A176477.Independent.all_even_integral
  refine ⟨hIntegral, A176477.Independent.recurrence_parity, ?_⟩
  intro p hp hbig
  obtain ⟨m, _, hm⟩ := hIntegral (p - 1) (by omega)
  have h5 := A176477.Dougall.normalized_prime_congruence p m hp hbig hm
  have h8 := (A176477.congruence_iff p m (by omega) hm).mpr h5
  simpa [A176477.scaledSum, A176477.polynomial, Nat.centralBinom,
    show p - 1 + 1 = p by omega] using h8
