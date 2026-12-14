/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit cd3ac66585fef6c8c62c7f078fb9fb35cc497cd4).
Proof from @marcusbuffett (PR #169440, commit 8ba25063ffefc7bb3acdb273fca5a0c1d9395f15).
Source: https://github.com/lefttosolve2/open-math-agents/blob/8ba25063ffefc7bb3acdb273fca5a0c1d9395f15/proofs/arxiv-2607.16945.lean
Changes: added source attribution, normalized line endings, and reduced the finite coverage certificate to two smaller point lists.
-/

import OMAStatements.S_arxiv_2607_16945

/-!
At `q = 7`, write the Jacobian coordinates in the six indicated point classes.
Their orders divide eight, and the 64 sums of their fourfold multiples certify
independence. The Jacobian order given in Remark 4 makes the resulting map
from `(ℤ/8ℤ)^6` surjective.

The checked bit sets cover every coordinate by a sum of seven distinct
points of the evaluation divisor and two rational affine points. The latter
sum has reduced `u`-degree at most two, so each Jacobian class violates the
full-degree requirement of Proposition 6 for some seven-point sub-divisor.
-/

namespace HyperellipticCover

abbrev Coordinates := Fin 6 → ZMod 8

def encode (x : Coordinates) : ℕ :=
  (x 0).val + 8 * (x 1).val + 64 * (x 2).val + 512 * (x 3).val +
    4096 * (x 4).val + 32768 * (x 5).val

def decode (n : ℕ) : Coordinates := fun i => ((n / 8 ^ i.val : ℕ) : ZMod 8)

theorem encode_lt (x : Coordinates) : encode x < 262144 := by
  unfold encode
  have h0 := (x 0).val_lt
  have h1 := (x 1).val_lt
  have h2 := (x 2).val_lt
  have h3 := (x 3).val_lt
  have h4 := (x 4).val_lt
  have h5 := (x 5).val_lt
  omega

theorem encode_digit (x : Coordinates) (i : Fin 6) :
    encode x / 8 ^ i.val % 8 = (x i).val := by
  have h0 := (x 0).val_lt
  have h1 := (x 1).val_lt
  have h2 := (x 2).val_lt
  have h3 := (x 3).val_lt
  have h4 := (x 4).val_lt
  have h5 := (x 5).val_lt
  fin_cases i <;> simp only [encode, Fin.reduceFinMk] <;> omega

theorem encode_injective : Function.Injective encode := by
  intro x y h
  funext i
  exact ZMod.val_injective _ (by rw [← encode_digit x i, ← encode_digit y i, h])

def repeatBlock (w B : ℕ) : ℕ → ℕ
  | 0 => B
  | n+1 => let R := repeatBlock w B n; R ||| (R <<< (w*2^n))

theorem testBit_repeatBlock {w B : ℕ} (hw : 0 < w) (hB : B < 2 ^ w)
    (n j : ℕ) : (repeatBlock w B n).testBit j =
      (decide (j < w * 2 ^ n) && B.testBit (j % w)) := by
  induction n generalizing j with
  | zero =>
    simp only [repeatBlock, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · have h : B.testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj, h]
  | succ n ih =>
    simp only [repeatBlock, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hp : 0 < w * 2 ^ n := Nat.mul_pos hw (Nat.pow_pos (by decide))
    have hpow : w * 2 ^ (n + 1) = (w * 2 ^ n) + (w * 2 ^ n) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hpow]
    by_cases hj : j < w * 2 ^ n
    · have hle : ¬j ≥ w * 2 ^ n := by omega
      have hlt : j < w * 2 ^ n + w * 2 ^ n := by omega
      simp [hj, hle, hlt]
    · have hle : j ≥ w * 2 ^ n := by omega
      have hmod : (j - w * 2 ^ n) % w = j % w := by
        calc
          (j - w * 2 ^ n) % w = ((j - w * 2 ^ n) + w * 2 ^ n) % w := by simp
          _ = j % w := by rw [Nat.sub_add_cancel hle]
      rw [hmod]
      have hlt : (j - w * 2 ^ n < w * 2 ^ n) ↔ (j < w * 2 ^ n + w * 2 ^ n) := by omega
      simp [hj, hle, hlt]

def stripe (i : Fin 6) (first width : ℕ) : ℕ :=
  let d := 8 ^ i.val
  repeatBlock (8*d) ((2 ^ (width*d) - 1) <<< (first*d)) (3*(5-i.val))

theorem testBit_stripe (a : ℕ) (i : Fin 6) (first width : ℕ)
    (hw : first + width ≤ 8) :
    (stripe i first width).testBit a =
        decide (a < 262144 ∧ first ≤ a / 8 ^ i.val % 8 ∧ a / 8 ^ i.val % 8 < first + width) := by
  let d := 8 ^ i.val
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hsize : (8*d)*2^(3*(5-i.val)) = 262144 := by fin_cases i <;> decide
  have hb : ((2 ^ (width*d) - 1) <<< (first*d)) < 2^(8*d) := by
    rw [Nat.shiftLeft_eq]
    have hpow : 2^(width*d) * 2^(first*d) = 2^((first+width)*d) := by
      rw [← pow_add, Nat.add_mul, Nat.add_comm (first*d)]
    calc
      _ < 2^(width*d) * 2^(first*d) := Nat.mul_lt_mul_of_pos_right
        (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (Nat.pow_pos (by decide))
      _ = 2^((first+width)*d) := hpow
      _ ≤ 2^(8*d) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hw)
  unfold stripe
  change (repeatBlock (8*d) _ _).testBit a = _
  rw [testBit_repeatBlock (Nat.mul_pos (by decide) hd) hb, hsize]
  by_cases ha : a < 262144
  · simp only [ha, decide_true, Bool.true_and, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change (_ ∧ _) ↔ first ≤ a / d % 8 ∧ a / d % 8 < first + width
    rw [← Nat.mod_mul_left_div_self a d 8, Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd]
    rw [Nat.add_mul]
    omega
  · simp [ha]

/-- A cyclic translation in one base-eight digit, applied to the membership bitset. -/
def rotateDigit (B : ℕ) (i : Fin 6) (k : ZMod 8) : ℕ :=
  let d := 8 ^ i.val
  (((B &&& stripe i 0 (8-k.val)) <<< (k.val*d)) |||
    ((B &&& stripe i (8-k.val) k.val) >>> ((8-k.val)*d)))

def translate (B : ℕ) (x : Coordinates) : ℕ :=
  rotateDigit (rotateDigit (rotateDigit (rotateDigit (rotateDigit (rotateDigit B
    0 (x 0)) 1 (x 1)) 2 (x 2)) 3 (x 3)) 4 (x 4)) 5 (x 5)

def addChoices (B : ℕ) (choices : List Coordinates) : ℕ :=
  choices.foldr (fun t c => translate B t ||| c) 0

def choiceBits (entries : List Coordinates) : ℕ :=
  entries.foldr (fun a n => ((1 : ℕ) <<< encode a) ||| n) 0

def exactChoices {α : Type} (k : ℕ) (choices : List α) (f : α → Coordinates) : ℕ :=
  choiceBits ((choices.sublistsLen k).map fun s => (s.map f).sum)

theorem encode_decode (n : ℕ) (hn : n < 262144) : encode (decode n) = n := by
  simp [encode, decode, ZMod.val_natCast]
  omega

theorem encode_add_single (x : Coordinates) (i : Fin 6) (k : ZMod 8) :
    encode (x + Pi.single i k) =
    if (x i).val + k.val < 8 then encode x + k.val * 8 ^ i.val
    else encode x - (8-k.val) * 8 ^ i.val := by
  have h0 := (x 0).val_lt
  have h1 := (x 1).val_lt
  have h2 := (x 2).val_lt
  have h3 := (x 3).val_lt
  have h4 := (x 4).val_lt
  have h5 := (x 5).val_lt
  have hk := k.val_lt
  fin_cases i <;> simp [encode, ZMod.val_add, Fin.reduceFinMk] <;>
    split <;> omega

theorem rotateDigit_sound {B : ℕ} (i : Fin 6) (k : ZMod 8) {y : Coordinates}
    (h : (rotateDigit B i k).testBit (encode y) = true) :
    ∃ x : Coordinates, B.testBit (encode x) = true ∧ y = x + Pi.single i k := by
  let d := 8 ^ i.val
  have hk := k.val_lt
  simp only [rotateDigit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hle, hb, hs⟩ | ⟨hb, hs⟩
  · let n := encode y - k.val * d
    change B.testBit n = true at hb
    change (stripe i 0 (8-k.val)).testBit n = true at hs
    rw [testBit_stripe n i 0 (8-k.val) (by omega), decide_eq_true_eq] at hs
    obtain ⟨hn, _, hsmall⟩ := hs
    let x := decode n
    have hx : encode x = n := encode_decode n hn
    refine ⟨x, by simpa only [hx] using hb, encode_injective ?_⟩
    rw [encode_add_single, ← encode_digit x i, hx]
    change n / d % 8 < 0 + (8 - k.val) at hsmall
    have hr : n / d % 8 + k.val < 8 := by omega
    change encode y = if n / d % 8 + k.val < 8 then n + k.val * d else n - (8-k.val)*d
    rw [if_pos hr]
    exact (Nat.sub_add_cancel hle).symm
  · let n := (8-k.val)*d + encode y
    change B.testBit n = true at hb
    change (stripe i (8-k.val) k.val).testBit n = true at hs
    rw [testBit_stripe n i (8-k.val) k.val (by omega), decide_eq_true_eq] at hs
    obtain ⟨hn, hlarge, _⟩ := hs
    let x := decode n
    have hx : encode x = n := encode_decode n hn
    refine ⟨x, by simpa only [hx] using hb, encode_injective ?_⟩
    rw [encode_add_single, ← encode_digit x i, hx]
    change 8 - k.val ≤ n / d % 8 at hlarge
    have hr : ¬n / d % 8 + k.val < 8 := by omega
    change encode y = if n / d % 8 + k.val < 8 then n + k.val * d else n - (8-k.val)*d
    rw [if_neg hr]
    exact (Nat.add_sub_cancel_left _ _).symm

theorem translate_sound {B : ℕ} (t y : Coordinates)
    (h : (translate B t).testBit (encode y) = true) :
    ∃ x : Coordinates, B.testBit (encode x) = true ∧ y = x + t := by
  unfold translate at h
  obtain ⟨a, ha, hy⟩ := rotateDigit_sound 5 (t 5) h
  obtain ⟨b, hb, hab⟩ := rotateDigit_sound 4 (t 4) ha
  obtain ⟨c, hc, hbc⟩ := rotateDigit_sound 3 (t 3) hb
  obtain ⟨d, hd, hcd⟩ := rotateDigit_sound 2 (t 2) hc
  obtain ⟨e, he, hde⟩ := rotateDigit_sound 1 (t 1) hd
  obtain ⟨x, hx, hex⟩ := rotateDigit_sound 0 (t 0) he
  refine ⟨x, hx, ?_⟩
  rw [hy, hab, hbc, hcd, hde, hex]
  funext i
  fin_cases i <;> simp [Fin.reduceFinMk]

theorem addChoices_sound {B : ℕ} {choices : List Coordinates} {y : Coordinates}
    (h : (addChoices B choices).testBit (encode y) = true) :
    ∃ t ∈ choices, ∃ x, B.testBit (encode x) = true ∧ y = x + t := by
  induction choices with
  | nil => simp [addChoices] at h
  | cons t ts ih =>
    simp only [addChoices, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hb, hey⟩ := translate_sound t y h
      exact ⟨t, by simp, x, hb, hey⟩
    · obtain ⟨u, hu, x, hx, hey⟩ := ih h
      exact ⟨u, by simp [hu], x, hx, hey⟩

theorem choiceBits_sound {entries : List Coordinates} {y : Coordinates}
    (h : (choiceBits entries).testBit (encode y) = true) : y ∈ entries := by
  induction entries with
  | nil => simp [choiceBits] at h
  | cons a as ih =>
    simp only [choiceBits, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have hy : encode y = encode a := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact h.symm
      simp [encode_injective hy]
    · exact List.mem_cons_of_mem _ (ih h)

theorem exactChoices_sound {α : Type} {k : ℕ} {choices : List α} {f : α → Coordinates}
    {y : Coordinates} (h : (exactChoices k choices f).testBit (encode y) = true) :
    ∃ s : List α, s.Sublist choices ∧ s.length = k ∧ (s.map f).sum = y := by
  obtain ⟨s, hs, hsum⟩ := List.mem_map.mp (choiceBits_sound h)
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hs
  exact ⟨s, hsub, hlen, hsum⟩

end HyperellipticCover

namespace HyperellipticCover

abbrev PointCode := ℕ × ℕ × ℕ

def rationalData : List PointCode := [
  (0, 0, 131364), (1, 3, 1), (1, 4, 7), (2, 2, 8), (2, 5, 56),
  (3, 10, 17823), (3, 46, 19625), (4, 1, 199087), (4, 6, 67737), (5, 20, 159166),
  (5, 36, 140426), (6, 23, 76195), (6, 33, 223397), (7, 1, 64), (7, 6, 448),
  (8, 20, 512), (8, 36, 3584), (9, 23, 132674), (9, 33, 134086), (10, 0, 16672),
  (11, 3, 221938), (11, 4, 77654), (12, 2, 213794), (12, 5, 85798), (13, 10, 158934),
  (13, 46, 140658), (14, 3, 132419), (14, 4, 134341), (15, 2, 4096), (15, 5, 28672),
  (16, 10, 154083), (16, 46, 145509), (17, 1, 86465), (17, 6, 208967), (18, 20, 138262),
  (18, 36, 160818), (19, 23, 84083), (19, 33, 215509), (20, 0, 149764), (21, 20, 32768),
  (21, 36, 229376), (22, 23, 14977), (22, 33, 22407), (23, 0, 133408), (24, 3, 155155),
  (24, 4, 143925), (25, 2, 59552), (25, 5, 240032), (26, 10, 194065), (26, 46, 105015),
  (27, 1, 193031), (27, 6, 105985), (28, 2, 25853), (28, 5, 11595), (29, 10, 130975),
  (30, 1, 106011), (30, 6, 193069), (31, 20, 216187), (31, 36, 83405), (32, 33, 236134),
  (33, 0, 2080), (34, 4, 39488), (35, 23, 99752), (35, 33, 167064), (36, 0, 18432),
  (37, 4, 180394), (38, 2, 160055), (38, 5, 135441), (39, 10, 169261), (39, 46, 130331),
  (40, 1, 130223), (40, 6, 169369), (41, 20, 201891), (41, 36, 97701), (42, 10, 106923),
  (43, 1, 183327), (43, 6, 115753), (44, 20, 116710), (44, 36, 182882), (45, 23, 132717),
  (46, 0, 147456), (47, 3, 9961), (47, 4, 27487), (48, 2, 164562), (48, 5, 102262)
]

private def coverData₁ : List PointCode := [
  (0, 0, 131364), (1, 3, 1), (1, 4, 7), (2, 5, 56), (3, 10, 17823),
  (3, 46, 19625), (5, 20, 159166), (5, 36, 140426), (6, 23, 76195), (6, 33, 223397),
  (8, 20, 512), (8, 36, 3584), (9, 33, 134086), (10, 0, 16672), (11, 3, 221938),
  (11, 4, 77654), (13, 10, 158934), (15, 2, 4096), (15, 5, 28672), (17, 6, 208967),
  (18, 20, 138262), (18, 36, 160818), (20, 0, 149764), (21, 20, 32768), (21, 36, 229376),
  (22, 23, 14977), (23, 0, 133408), (25, 2, 59552), (25, 5, 240032), (26, 46, 105015),
  (28, 5, 11595), (31, 20, 216187), (31, 36, 83405), (32, 33, 236134), (33, 0, 2080),
  (34, 4, 39488), (36, 0, 18432), (38, 2, 160055), (38, 5, 135441), (39, 10, 169261),
  (41, 20, 201891), (41, 36, 97701), (44, 20, 116710), (44, 36, 182882), (45, 23, 132717),
  (46, 0, 147456), (48, 2, 164562), (48, 5, 102262)
]

private def coverData₂ : List PointCode := [
  (0, 0, 131364), (1, 4, 7), (2, 2, 8), (3, 46, 19625), (5, 36, 140426),
  (7, 1, 64), (9, 23, 132674), (9, 33, 134086), (11, 4, 77654), (12, 2, 213794),
  (12, 5, 85798), (13, 46, 140658), (14, 3, 132419), (14, 4, 134341), (15, 2, 4096),
  (15, 5, 28672), (16, 10, 154083), (16, 46, 145509), (19, 23, 84083), (19, 33, 215509),
  (20, 0, 149764), (22, 33, 22407), (23, 0, 133408), (24, 3, 155155), (24, 4, 143925),
  (25, 2, 59552), (25, 5, 240032), (26, 10, 194065), (28, 2, 25853), (28, 5, 11595),
  (29, 10, 130975), (30, 1, 106011), (35, 23, 99752), (35, 33, 167064), (37, 4, 180394),
  (39, 10, 169261), (39, 46, 130331), (41, 36, 97701), (42, 10, 106923), (46, 0, 147456),
  (47, 3, 9961), (47, 4, 27487)
]

def evaluationData : List PointCode := [
  (4, 1, 199087), (4, 6, 67737), (7, 1, 64), (7, 6, 448), (17, 1, 86465),
  (17, 6, 208967), (27, 1, 193031), (27, 6, 105985), (30, 1, 106011), (30, 6, 193069),
  (40, 1, 130223), (40, 6, 169369), (43, 1, 183327), (43, 6, 115753)
]


def pointCoord (p : PointCode) : Coordinates := decode p.2.2

private theorem coverData₁_mem : ∀ p ∈ coverData₁, p ∈ rationalData := by
  decide +kernel

private theorem coverData₂_mem : ∀ p ∈ coverData₂, p ∈ rationalData := by
  decide +kernel

def witnessBits : ℕ :=
  let sums := exactChoices 7 evaluationData pointCoord
  addChoices (addChoices sums (coverData₁.map pointCoord)) (coverData₂.map pointCoord)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fullCover : witnessBits = 2 ^ 262144 - 1 := by decide +kernel

end HyperellipticCover

open OMA.S_arxiv_2607_16945 HyperellipticCover

namespace HyperellipticObstruction

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (∀ z : ZMod 7, z ^ 2 ≠ (4 : ZMod 7) + (1 : ZMod 7) * z) := ⟨by decide⟩

abbrev F49 := QuadraticAlgebra (ZMod 7) (4 : ZMod 7) 1

def fieldElement (n : ℕ) : F49 := ⟨(n : ZMod 7), ((n / 7 : ℕ) : ZMod 7)⟩

theorem fieldCard : Nat.card F49 = 49 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (4 : ZMod 7) 1), Nat.card_prod]
  simp

def basisPoint (i : Fin 6) : F49 × F49 :=
  (![ (fieldElement 1, fieldElement 3), (fieldElement 2, fieldElement 2),
    (fieldElement 7, fieldElement 1), (fieldElement 8, fieldElement 20),
    (fieldElement 15, fieldElement 2), (fieldElement 21, fieldElement 20) ] :
      Fin 6 → F49 × F49) i

theorem basisPoint_on_curve (i : Fin 6) :
    (basisPoint i).2 ^ 2 = (basisPoint i).1 ^ 7 + (basisPoint i).1 := by
  revert i
  decide +kernel

def zeroPair : Pair F49 := ([1], [])

def basisStep (i : Fin 6) (d : Pair F49) : Pair F49 :=
  addPoint 7 d (basisPoint i).1 (basisPoint i).2

def rawCoordinates (x : Coordinates) : Pair F49 :=
  (basisStep 5)^[ (x 5).val ] ((basisStep 4)^[ (x 4).val ]
    ((basisStep 3)^[ (x 3).val ] ((basisStep 2)^[ (x 2).val ]
      ((basisStep 1)^[ (x 1).val ] ((basisStep 0)^[ (x 0).val ] zeroPair)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
theorem basisStep_eight : ∀ i : Fin 6, (basisStep i)^[8] zeroPair = zeroPair := by
  decide +kernel

def binaryCoords (b : Fin 6 → Bool) : Coordinates := fun i => if b i then 4 else 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem binary_nonzero : ∀ b : Fin 6 → Bool,
    rawCoordinates (binaryCoords b) = zeroPair → ∀ i, b i = false := by
  decide +kernel

section Model

variable {J : Type} [AddCommGroup J] [Fintype J] (M : MumfordModel F49 J 7)

def basisClass (i : Fin 6) : J :=
  M.point (basisPoint i).1 (basisPoint i).2 (basisPoint_on_curve i)

theorem rep_iterate (j : J) (i : Fin 6) (n : ℕ) :
    (M.rep (j + n • basisClass M i)).val = (basisStep i)^[n] (M.rep j).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Function.iterate_succ_apply']
    unfold basisClass at *
    rw [M.add_point, ih]
    rfl

theorem basisClass_eight (i : Fin 6) : 8 • basisClass M i = 0 := by
  apply M.rep.injective
  apply Subtype.ext
  have hh := rep_iterate M 0 i 8
  rw [zero_add, M.rep_zero] at hh
  rw [M.rep_zero]
  exact hh.trans (basisStep_eight i)

theorem smul_val_mod (i : Fin 6) (n : ℕ) : (n % 8) • basisClass M i = n • basisClass M i := by
  conv_rhs => rw [← Nat.mod_add_div n 8]
  rw [add_nsmul, mul_nsmul, basisClass_eight, nsmul_zero, add_zero]

def lift : Coordinates →+ J where
  toFun x := (((((0 + (x 0).val • basisClass M 0) + (x 1).val • basisClass M 1) +
    (x 2).val • basisClass M 2) + (x 3).val • basisClass M 3) +
    (x 4).val • basisClass M 4) + (x 5).val • basisClass M 5
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, ZMod.val_add, smul_val_mod, add_nsmul]
    abel

theorem rep_lift (x : Coordinates) : (M.rep (lift M x)).val = rawCoordinates x := by
  simp only [lift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rep_iterate, M.rep_zero]
  rfl

theorem lift_injective : Function.Injective (lift M) := by
  apply (injective_iff_map_eq_zero (lift M)).mpr
  intro x hx
  have eqZero (y : Coordinates) (h2 : 2 • y = 0) (hy : lift M y = 0) : y = 0 := by
    have ht : ∀ z : ZMod 8, 2 • z = 0 → z = 0 ∨ z = 4 := by decide
    let b : Fin 6 → Bool := fun i => decide (y i = 4)
    have hb : binaryCoords b = y := by
      funext i
      have := congrFun h2 i
      rcases ht (y i) this with hi | hi <;> simp [binaryCoords, b, hi, show (0 : ZMod 8) ≠ 4 by decide]
    have hrep : rawCoordinates (binaryCoords b) = zeroPair := by
      rw [hb, ← rep_lift M, hy, M.rep_zero]
      rfl
    rw [← hb]
    funext i
    simp [binaryCoords, binary_nonzero b hrep i]
  have h8 : 8 • x = 0 := by
    have h : ∀ z : ZMod 8, 8 • z = 0 := by decide
    funext i
    exact h (x i)
  have h4 : 4 • x = 0 := eqZero _ (by simpa only [← mul_nsmul] using h8)
    (by rw [map_nsmul, hx, nsmul_zero])
  have h2 : 2 • x = 0 := eqZero _ (by simpa only [← mul_nsmul] using h4)
    (by rw [map_nsmul, hx, nsmul_zero])
  exact eqZero x h2 hx

theorem lift_surjective : Function.Surjective (lift M) := by
  apply ((Fintype.bijective_iff_injective_and_card (lift M)).mpr ⟨lift_injective M, ?_⟩).2
  rw [M.card_eq, Fintype.card_fun, Fintype.card_fin, ZMod.card]

end Model

open scoped BigOperators

def xCoord (p : PointCode) : F49 := fieldElement p.1
def yCoord (p : PointCode) : F49 := fieldElement p.2.1

abbrev pointPair (p : PointCode) : Pair F49 := ([-xCoord p, 1], Coeffs.trim [yCoord p])

abbrev pointOnCurve (p : PointCode) : Prop := yCoord p ^ 2 = xCoord p ^ 7 + xCoord p

instance (p : PointCode) : Decidable (pointOnCurve p) := inferInstanceAs (Decidable (_ = _))

def pointCheck (p : PointCode) : Prop :=
  pointOnCurve p ∧ rawCoordinates (pointCoord p) = pointPair p

instance (p : PointCode) : Decidable (pointCheck p) := inferInstanceAs (Decidable (_ ∧ _))

-- Each short block verifies the curve equation and computes its reduced point class.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints0 : ∀ p ∈ ((rationalData.drop 0).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints1 : ∀ p ∈ ((rationalData.drop 7).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints2 : ∀ p ∈ ((rationalData.drop 14).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints3 : ∀ p ∈ ((rationalData.drop 21).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints4 : ∀ p ∈ ((rationalData.drop 28).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints5 : ∀ p ∈ ((rationalData.drop 35).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints6 : ∀ p ∈ ((rationalData.drop 42).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints7 : ∀ p ∈ ((rationalData.drop 49).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints8 : ∀ p ∈ ((rationalData.drop 56).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints9 : ∀ p ∈ ((rationalData.drop 63).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints10 : ∀ p ∈ ((rationalData.drop 70).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints11 : ∀ p ∈ ((rationalData.drop 77).take 7), pointCheck p := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem checkPoints12 : ∀ p ∈ ((rationalData.drop 84).take 7), pointCheck p := by
  decide +kernel

theorem rational_correct : ∀ p ∈ rationalData,
    pointOnCurve p ∧ rawCoordinates (pointCoord p) = pointPair p := by
  let checked := ((rationalData.drop 0).take 7) ++
    ((rationalData.drop 7).take 7) ++
    ((rationalData.drop 14).take 7) ++
    ((rationalData.drop 21).take 7) ++
    ((rationalData.drop 28).take 7) ++
    ((rationalData.drop 35).take 7) ++
    ((rationalData.drop 42).take 7) ++
    ((rationalData.drop 49).take 7) ++
    ((rationalData.drop 56).take 7) ++
    ((rationalData.drop 63).take 7) ++
    ((rationalData.drop 70).take 7) ++
    ((rationalData.drop 77).take 7) ++
    ((rationalData.drop 84).take 7)
  have h : ∀ p ∈ checked, pointCheck p := by
    simp only [checked, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨checkPoints0, checkPoints1⟩, checkPoints2⟩, checkPoints3⟩, checkPoints4⟩, checkPoints5⟩, checkPoints6⟩, checkPoints7⟩, checkPoints8⟩, checkPoints9⟩, checkPoints10⟩, checkPoints11⟩, checkPoints12⟩
  exact h

abbrev isEvaluation (p : PointCode) : Prop := xCoord p ^ 7 + xCoord p = 1 ∧ yCoord p ^ 2 = 1

instance (p : PointCode) : Decidable (isEvaluation p) := inferInstanceAs (Decidable (_ ∧ _))

scoped instance : DecidableEq (EvalPoint F49 7) :=
  inferInstanceAs (DecidableEq {a : F49 × F49 // a.1 ^ 7 + a.1 = 1 ∧ a.2 ^ 2 = 1})

def evalPointOf (p : PointCode) : EvalPoint F49 7 :=
  if h : isEvaluation p then ⟨(xCoord p, yCoord p), h⟩
  else ⟨(fieldElement 4, fieldElement 1), by decide⟩

theorem eval_correct : ∀ p ∈ evaluationData, isEvaluation p ∧ p ∈ rationalData := by
  decide +kernel

theorem eval_nodup : (evaluationData.map evalPointOf).Nodup := by
  decide +kernel

theorem addScaled_length {K : Type} [Field K] [DecidableEq K]
    (u v : Coeffs K) (c : K) (i : ℕ) :
    (Coeffs.addScaled u v c i).length ≤ max u.length (v.length + i) := by
  unfold Coeffs.addScaled Coeffs.trim
  simp only [List.length_reverse]
  apply (List.length_dropWhile_le _ _).trans
  simp

theorem mul_linear_degree (u v : F49) : (Coeffs.mul [u, 1] [v, 1]).length ≤ 3 := by
  change (Coeffs.addScaled (Coeffs.addScaled [] [u, 1] v 0) [u, 1] 1 1).length ≤ 3
  apply (addScaled_length _ _ _ _).trans
  apply max_le
  · exact (addScaled_length _ _ _ _).trans (by simp)
  · simp

theorem divide_linear_self (u : F49) : (Coeffs.divide [u, 1] [u, 1]).1 = [1] := by
  simp [Coeffs.divide, Coeffs.addScaled, Coeffs.trim, List.range_succ]

set_option maxHeartbeats 2000000 in
theorem point_pair_degree (a b : PointCode) :
    Coeffs.degree (addPoint 7 (pointPair a) (xCoord b) (yCoord b)).1 ≤ 2 := by
  simp only [addPoint, apply_ite Prod.fst]
  by_cases h : Coeffs.eval [-xCoord a, 1] (xCoord b) = 0 ∧
    (Coeffs.trim [yCoord a]).eval (xCoord b) + yCoord b = 0
  · rw [if_pos h]
    have heq : xCoord a = xCoord b := by
      simpa [Coeffs.eval, neg_add_eq_zero] using h.1
    simp [heq, divide_linear_self, Coeffs.degree]
  · rw [if_neg h]
    have hmul := mul_linear_degree (-xCoord a) (-xCoord b)
    have hh : Coeffs.degree (Coeffs.mul [-xCoord a, 1] [-xCoord b, 1]) ≤ 2 := by
      unfold Coeffs.degree
      omega
    rw [if_pos (hh.trans (show 2 ≤ genus 7 by decide))]
    simpa only [Prod.fst] using hh

section Model

variable {J : Type} [AddCommGroup J] [Fintype J] (M : MumfordModel F49 J 7)

def evaluationClass (z : EvalPoint F49 7) : J :=
  M.point z.val.1 z.val.2 (z.property.2.trans z.property.1.symm)

theorem lift_point (p : PointCode) (hp : p ∈ rationalData) :
    lift M (pointCoord p) = M.point (xCoord p) (yCoord p) (rational_correct p hp).1 := by
  apply M.rep.injective
  apply Subtype.ext
  exact (rep_lift M _).trans ((rational_correct p hp).2.trans
    (M.rep_point _ _ (rational_correct p hp).1).symm)

theorem lift_eval (p : PointCode) (hp : p ∈ evaluationData) :
    lift M (pointCoord p) = evaluationClass M (evalPointOf p) := by
  have hp' := eval_correct p hp
  rw [lift_point M p hp'.2, evalPointOf, dif_pos hp'.1]
  rfl

theorem every_class_has_small_residual (c : J) :
    ∃ S : Finset (EvalPoint F49 7), S.card = 7 ∧
      Coeffs.degree (M.rep (c - ∑ z ∈ S, evaluationClass M z)).val.1 ≤ 2 := by
  obtain ⟨v, hv⟩ := lift_surjective M c
  have hb : witnessBits.testBit (encode v) = true := by
    rw [fullCover, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact encode_lt v
  obtain ⟨t₂, ht₂, v₁, h₁, hv₂⟩ := addChoices_sound hb
  obtain ⟨t₁, ht₁, v₀, h₀, hv₁⟩ := addChoices_sound h₁
  obtain ⟨L, hsub, hlen, hv₀⟩ := exactChoices_sound h₀
  obtain ⟨p₂, hp₂', rfl⟩ := List.mem_map.mp ht₂
  obtain ⟨p₁, hp₁', rfl⟩ := List.mem_map.mp ht₁
  have hp₂ := coverData₂_mem p₂ hp₂'
  have hp₁ := coverData₁_mem p₁ hp₁'
  have hnodup : (L.map evalPointOf).Nodup := (hsub.map evalPointOf).nodup eval_nodup
  let S := (L.map evalPointOf).toFinset
  have hS : S.card = 7 := by simpa [S, List.toFinset_card_of_nodup hnodup] using hlen
  have hsum : lift M v₀ = ∑ z ∈ S, evaluationClass M z := by
    rw [← hv₀]
    change _ = ∑ z ∈ (L.map evalPointOf).toFinset, evaluationClass M z
    rw [List.sum_toFinset _ hnodup]
    simp only [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact lift_eval M p (hsub.subset hp)
  refine ⟨S, hS, ?_⟩
  have hc : c = lift M v₀ + lift M (pointCoord p₁) + lift M (pointCoord p₂) := by
    rw [← hv, hv₂, hv₁, map_add, map_add]
  rw [← hsum, hc]
  rw [show lift M v₀ + lift M (pointCoord p₁) + lift M (pointCoord p₂) - lift M v₀ =
      lift M (pointCoord p₁) + lift M (pointCoord p₂) by abel]
  rw [lift_point M p₁ hp₁, lift_point M p₂ hp₂, M.add_point, M.rep_point]
  exact point_pair_degree p₁ p₂

end Model

end HyperellipticObstruction

open HyperellipticObstruction
open scoped HyperellipticObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_16945.main) := by
  intro h
  obtain ⟨J, jAdd, jFin, h⟩ := h 7 1 (by decide) (by decide) (by decide) (by decide)
    F49 (by simpa using fieldCard)
  let _ := jAdd
  let _ := jFin
  obtain ⟨M, a, b, d, _, _, _, _, _, _, _, _, hMDS⟩ := h
  obtain ⟨S, hS, hsmall⟩ := every_class_has_small_residual M (a + b)
  have hfull := hMDS S hS
  change Coeffs.degree (M.rep (a + b - ∑ z ∈ S, evaluationClass M z)).val.1 = 3 at hfull
  omega
