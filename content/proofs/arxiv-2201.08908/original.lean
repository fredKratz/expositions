import OMAStatements.S_arxiv_2201_08908
import Mathlib

open OMA.S_arxiv_2201_08908

namespace TriangleObstruction

def v0 : Vertex :=
  ⟨!![-1, -2, -1; 0, -1, -1; 1, 2, 2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v1 : Vertex :=
  ⟨!![-1, -2, 0; 0, 1, 1; -1, -1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v2 : Vertex :=
  ⟨!![-1, -2, 0; 1, 0, -1; -1, -1, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v3 : Vertex :=
  ⟨!![-1, -2, 0; 1, 0, 1; 1, 1, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v4 : Vertex :=
  ⟨!![-1, -2, 1; 0, -1, 1; -1, -2, 2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v5 : Vertex :=
  ⟨!![-1, -1, -1; 0, -1, -2; 1, 1, 2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v6 : Vertex :=
  ⟨!![-1, -1, 0; 1, 0, -2; 0, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v7 : Vertex :=
  ⟨!![-1, -1, 0; 1, 0, 0; -2, -2, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v8 : Vertex :=
  ⟨!![-1, -1, 0; 1, 0, 0; -2, 2, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v9 : Vertex :=
  ⟨!![-1, -1, 0; 1, 0, 2; 0, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v10 : Vertex :=
  ⟨!![-1, -1, 0; 1, 1, -1; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v11 : Vertex :=
  ⟨!![-1, -1, 0; 1, 1, 1; -1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v12 : Vertex :=
  ⟨!![-1, -1, 0; 2, 0, 1; 2, 1, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v13 : Vertex :=
  ⟨!![-1, -1, 2; -1, -1, 1; -1, -2, 2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v14 : Vertex :=
  ⟨!![-1, 0, -1; 0, 1, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v15 : Vertex :=
  ⟨!![-1, 0, 1; 0, 1, -1; -1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v16 : Vertex :=
  ⟨!![-1, 1, -1; 0, 1, 0; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v17 : Vertex :=
  ⟨!![-1, 1, 0; -2, 1, -1; 0, -1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v18 : Vertex :=
  ⟨!![-1, 2, -2; 1, 0, 1; 1, -1, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v19 : Vertex :=
  ⟨!![0, -1, -1; 1, -1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v20 : Vertex :=
  ⟨!![0, 0, -1; 1, 0, 1; -1, -1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v21 : Vertex :=
  ⟨!![0, 0, -1; 1, 1, -1; 1, 0, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v22 : Vertex :=
  ⟨!![0, 0, -1; 1, 1, 1; -1, -2, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v23 : Vertex :=
  ⟨!![0, 0, 1; -1, 0, -1; -1, -1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v24 : Vertex :=
  ⟨!![0, 0, 1; 0, -1, 2; 1, -1, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v25 : Vertex :=
  ⟨!![0, 0, 1; 1, 1, -1; 1, 2, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v26 : Vertex :=
  ⟨!![0, 0, 1; 1, 1, 1; -1, 0, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v27 : Vertex :=
  ⟨!![0, 1, -2; -1, -1, 2; 0, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v28 : Vertex :=
  ⟨!![0, 1, 0; -1, -1, 0; -2, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v29 : Vertex :=
  ⟨!![0, 1, 0; -1, -1, 0; 2, 0, 1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v30 : Vertex :=
  ⟨!![0, 1, 1; -1, 0, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v31 : Vertex :=
  ⟨!![0, 2, 1; -1, 0, 1; 1, 1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v32 : Vertex :=
  ⟨!![1, -2, 2; 1, -1, 1; 0, 1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v33 : Vertex :=
  ⟨!![1, 0, -2; -1, 0, 1; 1, 1, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v34 : Vertex :=
  ⟨!![1, 0, -1; 0, 1, -1; 1, 2, -2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v35 : Vertex :=
  ⟨!![1, 0, 0; -1, 0, -1; -1, 1, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v36 : Vertex :=
  ⟨!![1, 0, 0; 0, -1, -1; 1, 1, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v37 : Vertex :=
  ⟨!![1, 0, 1; 0, 0, 1; 0, -1, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v38 : Vertex :=
  ⟨!![1, 0, 1; 0, 1, 1; -1, -2, -2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v39 : Vertex :=
  ⟨!![1, 0, 2; -1, 0, -1; -1, -1, -1], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v40 : Vertex :=
  ⟨!![1, 0, 2; 0, 1, -1; -1, 1, -2], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v41 : Vertex :=
  ⟨!![1, 1, 0; -1, -1, -1; -1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v42 : Vertex :=
  ⟨!![1, 1, 0; -1, -1, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v43 : Vertex :=
  ⟨!![1, 2, -1; 0, -1, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

def v44 : Vertex :=
  ⟨!![1, 2, 1; 0, -1, -1; -1, 0, 0], by rw [Matrix.det_fin_three]; decide, by decide, by decide⟩

abbrev Index := Fin 45
abbrev EdgeIndex := Fin 171
def ends : EdgeIndex → Index × Index :=
  ![(0, 2), (0, 3), (0, 22), (0, 26), (0, 32), (0, 37), (0, 39), (0, 41),
    (1, 2), (1, 10), (1, 21), (1, 27), (1, 28), (1, 31), (1, 33), (1, 41),
    (2, 4), (2, 15), (2, 31), (2, 36), (2, 42), (2, 44), (3, 4), (3, 8),
    (3, 14), (3, 16), (3, 23), (3, 40), (3, 41), (3, 43), (4, 8), (4, 13),
    (4, 21), (4, 23), (4, 25), (4, 33), (4, 35), (4, 42), (5, 37), (5, 38),
    (5, 41), (5, 42), (5, 44), (6, 15), (6, 38), (6, 39), (6, 41), (6, 42),
    (6, 44), (7, 15), (7, 19), (7, 23), (7, 28), (7, 33), (7, 34), (7, 35),
    (7, 44), (8, 11), (8, 13), (9, 14), (9, 18), (9, 27), (9, 33), (9, 34),
    (9, 35), (9, 41), (9, 42), (9, 43), (10, 20), (10, 23), (10, 24), (10, 26),
    (10, 28), (10, 29), (10, 37), (10, 40), (10, 44), (11, 20), (11, 21), (11, 23),
    (11, 28), (11, 29), (11, 30), (11, 35), (11, 43), (12, 16), (12, 18), (12, 23),
    (12, 39), (13, 18), (13, 21), (13, 25), (13, 34), (14, 17), (14, 22), (14, 23),
    (14, 26), (14, 32), (14, 39), (15, 20), (15, 21), (15, 25), (15, 33), (16, 23),
    (16, 24), (16, 32), (16, 39), (17, 20), (17, 23), (17, 32), (17, 37), (18, 23),
    (18, 32), (18, 40), (18, 41), (19, 24), (19, 30), (19, 35), (19, 39), (20, 25),
    (20, 27), (20, 33), (20, 36), (20, 40), (20, 41), (20, 42), (21, 28), (21, 34),
    (21, 41), (21, 43), (22, 23), (22, 28), (22, 36), (22, 38), (22, 44), (23, 33),
    (23, 34), (23, 36), (23, 41), (23, 42), (24, 30), (24, 35), (24, 40), (24, 42),
    (25, 27), (25, 29), (25, 34), (25, 43), (26, 27), (26, 29), (26, 30), (26, 38),
    (26, 42), (26, 44), (27, 40), (29, 36), (29, 40), (31, 34), (31, 36), (32, 37),
    (33, 36), (34, 42), (35, 40), (35, 42), (35, 43), (37, 41), (37, 44), (38, 41),
    (39, 40), (41, 43), (42, 44)]

def vertex : Index → Vertex :=
  ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44]

/-- A leaf identifies a monochromatic edge. Internal nodes split on the color of a vertex. -/
inductive SearchTree
  | clash (e : EdgeIndex)
  | split (v : Index) (a b c d : SearchTree)

def checkTree (t : SearchTree) (s : Index → ℕ) : Bool :=
  match t with
  | .clash e => s (ends e).1 != 0 && s (ends e).1 == s (ends e).2
  | .split v a b c d =>
    checkTree a (Function.update s v 1) && checkTree b (Function.update s v 2) &&
    checkTree c (Function.update s v 3) && checkTree d (Function.update s v 4)

lemma compatibleUpdate (s : Index → ℕ) (f : Index → Fin 4)
    (hs : ∀ i, s i = 0 ∨ s i = (f i).val + 1) (v : Index) :
    ∀ i, Function.update s v ((f v).val + 1) i = 0 ∨
      Function.update s v ((f v).val + 1) i = (f i).val + 1 := by
  intro i
  by_cases h : i = v
  · subst i
    simp
  · simpa [Function.update_of_ne h] using hs i

lemma searchSound (f : Index → Fin 4) (proper : ∀ e, f (ends e).1 ≠ f (ends e).2)
    (t : SearchTree) (s : Index → ℕ) (hs : ∀ i, s i = 0 ∨ s i = (f i).val + 1) :
    checkTree t s = true → False := by
  induction t generalizing s with
  | clash e =>
    intro h
    simp [checkTree] at h
    have h₁ := hs (ends e).1
    have h₂ := hs (ends e).2
    apply proper e
    apply Fin.ext
    omega
  | split v a b c d ia ib ic id =>
    intro h
    simp only [checkTree, Bool.and_eq_true] at h
    have hu := compatibleUpdate s f hs v
    have cases4 : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 ∨ (f v).val = 3 := by omega
    rcases cases4 with h0 | h1 | h2 | h3
    · rw [h0] at hu
      exact ia _ hu h.1.1.1
    · rw [h1] at hu
      exact ib _ hu h.1.1.2
    · rw [h2] at hu
      exact ic _ hu h.1.2
    · rw [h3] at hu
      exact id _ hu h.2

def branch0 : SearchTree :=
  (.split 36 (.clash 137)
    (.split 10 (.clash 69)
    (.split 40
    (.split 35 (.clash 162) (.clash 36) (.clash 163)
    (.split 24 (.clash 142) (.clash 70) (.clash 143) (.clash 141))) (.clash 75) (.clash 27) (.clash 123))
    (.split 11 (.clash 79)
    (.split 9
    (.split 35 (.clash 64) (.clash 36) (.clash 163)
    (.split 43 (.clash 67) (.clash 84) (.clash 29) (.clash 164))) (.clash 65) (.clash 62)
    (.split 35
    (.split 43 (.clash 164) (.clash 84) (.clash 29) (.clash 67)) (.clash 36) (.clash 163) (.clash 64)))
    (.split 9
    (.split 35 (.clash 64) (.clash 36) (.clash 83)
    (.split 43 (.clash 67) (.clash 169) (.clash 29) (.clash 164))) (.clash 65) (.clash 62)
    (.split 35
    (.split 43 (.clash 164) (.clash 169) (.clash 29) (.clash 67)) (.clash 36) (.clash 83) (.clash 64))) (.clash 77)) (.clash 68)) (.clash 160) (.clash 122))

def branch1 : SearchTree :=
  (.split 40 (.clash 123)
    (.split 24
    (.split 27 (.clash 61) (.clash 154) (.clash 144)
    (.split 1
    (.split 2 (.clash 8) (.clash 16)
    (.split 28 (.clash 12) (.clash 80)
    (.split 21 (.clash 10) (.clash 32) (.clash 126) (.clash 129)) (.clash 52)) (.clash 20)) (.clash 15) (.clash 14) (.clash 11))) (.clash 142) (.clash 141) (.clash 143)) (.clash 27)
    (.split 18 (.clash 60) (.clash 114)
    (.split 29
    (.split 27 (.clash 61)
    (.split 26 (.clash 149) (.clash 148)
    (.split 10 (.clash 68)
    (.split 44
    (.split 2 (.clash 21) (.clash 16)
    (.split 24
    (.split 6 (.clash 48) (.clash 43)
    (.split 5 (.clash 42) (.clash 40)
    (.split 37 (.clash 166) (.clash 74) (.clash 38)
    (.split 0
    (.split 39 (.clash 6)
    (.split 19 (.clash 115) (.clash 118) (.clash 117) (.clash 50)) (.clash 45) (.clash 168)) (.clash 7) (.clash 0) (.clash 5))) (.clash 41)) (.clash 47)) (.clash 70) (.clash 141) (.clash 142)) (.clash 20)) (.clash 76) (.clash 153) (.clash 56)) (.clash 71) (.clash 75)) (.clash 152)) (.clash 144) (.clash 154)) (.clash 81) (.clash 145) (.clash 156)) (.clash 113)))

def branch2 : SearchTree :=
  (.split 33 (.clash 121) (.clash 35) (.clash 62)
    (.split 7 (.clash 51) (.clash 54)
    (.split 15 (.clash 99)
    (.split 18 (.clash 111) (.clash 114) (.clash 60)
    (.split 40 (.clash 123)
    (.split 24 (.clash 141) (.clash 142)
    (.split 10 (.clash 68) (.clash 75) (.clash 70)
    (.split 43 (.clash 164) (.clash 169) (.clash 29)
    (.split 25 (.clash 119) (.clash 34)
    (.split 29
    (.split 13
    (.split 21 (.clash 90) (.clash 32)
    (.split 1
    (.split 2 (.clash 8) (.clash 16)
    (.split 11 (.clash 77)
    (.split 28 (.clash 12) (.clash 80) (.clash 52) (.clash 72)) (.clash 78) (.clash 84)) (.clash 20)) (.clash 15) (.clash 10) (.clash 9)) (.clash 129)) (.clash 31) (.clash 91) (.clash 89)) (.clash 156) (.clash 145) (.clash 73)) (.clash 147)))) (.clash 143)) (.clash 27) (.clash 113))) (.clash 49) (.clash 102)) (.clash 53)))

def branch3 : SearchTree :=
  (.split 5 (.clash 42) (.clash 40)
    (.split 37 (.clash 166) (.clash 74) (.clash 38)
    (.split 0
    (.split 17 (.clash 108)
    (.split 14 (.clash 95) (.clash 93) (.clash 24)
    (.split 39 (.clash 6)
    (.split 16 (.clash 103) (.clash 106) (.clash 25)
    (.split 22 (.clash 2) (.clash 132)
    (.split 28 (.clash 12) (.clash 72) (.clash 131)
    (.split 21 (.clash 10) (.clash 32)
    (.split 34 (.clash 136)
    (.split 7 (.clash 51) (.clash 54)
    (.split 35
    (.split 40 (.clash 162) (.clash 75) (.clash 27)
    (.split 18 (.clash 111) (.clash 114)
    (.split 9 (.clash 64) (.clash 63) (.clash 60) (.clash 59)) (.clash 113))) (.clash 36) (.clash 55) (.clash 163)) (.clash 52)) (.clash 127) (.clash 161)) (.clash 126))) (.clash 94))) (.clash 45) (.clash 98))) (.clash 107) (.clash 110)) (.clash 7) (.clash 0) (.clash 5))) (.clash 41))

def branch4 : SearchTree :=
  (.split 9
    (.split 35 (.clash 64) (.clash 36)
    (.split 7 (.clash 51)
    (.split 34 (.clash 63) (.clash 54)
    (.split 15
    (.split 21 (.clash 100) (.clash 32) (.clash 127)
    (.split 43 (.clash 67) (.clash 84) (.clash 29) (.clash 129))) (.clash 49) (.clash 99) (.clash 102)) (.clash 161)) (.clash 55) (.clash 53)) (.clash 163)) (.clash 65)
    (.split 35
    (.split 40 (.clash 162)
    (.split 34 (.clash 136)
    (.split 7 (.clash 51) (.clash 54)
    (.split 18 (.clash 111) (.clash 113) (.clash 60)
    (.split 24 (.clash 141) (.clash 142)
    (.split 28
    (.split 1 (.clash 12) (.clash 15)
    (.split 2
    (.split 44 (.clash 21)
    (.split 0 (.clash 0) (.clash 7) (.clash 1)
    (.split 21 (.clash 126) (.clash 32) (.clash 10)
    (.split 43 (.clash 164) (.clash 84) (.clash 29) (.clash 129)))) (.clash 56) (.clash 76)) (.clash 16) (.clash 8) (.clash 20)) (.clash 9)) (.clash 80) (.clash 52) (.clash 72)) (.clash 70))) (.clash 53)) (.clash 63) (.clash 161)) (.clash 27) (.clash 75)) (.clash 36) (.clash 64) (.clash 163)) (.clash 62))

def branch5 : SearchTree :=
  (.split 10 (.clash 69)
    (.split 11 (.clash 79)
    (.split 26
    (.split 44 (.clash 153) (.clash 76)
    (.split 0 (.clash 3) (.clash 7) (.clash 1)
    (.split 22 (.clash 130) (.clash 132) (.clash 134) (.clash 2))) (.clash 170)) (.clash 71)
    (.split 44
    (.split 2 (.clash 21) (.clash 16)
    (.split 1
    (.split 6 (.clash 48) (.clash 46) branch3 (.clash 47)) (.clash 9) (.clash 8) (.clash 14)) (.clash 20)) (.clash 76) (.clash 153) (.clash 170)) (.clash 152)) (.clash 77)
    (.split 43
    (.split 9 (.clash 67) (.clash 65)
    (.split 35 (.clash 164) (.clash 36) (.clash 64) (.clash 83)) (.clash 62)) (.clash 169) (.clash 29) (.clash 84))) (.clash 68)
    (.split 11 (.clash 79) branch4 (.clash 77)
    (.split 43
    (.split 9 (.clash 67) (.clash 65)
    (.split 35 (.clash 164) (.clash 36) (.clash 64) (.clash 83)) (.clash 62)) (.clash 169) (.clash 29) (.clash 84))))

def branch6 : SearchTree :=
  (.split 42 (.clash 139) (.clash 37)
    (.split 20
    (.split 9
    (.split 35 (.clash 64) (.clash 36) (.clash 163)
    (.split 43 (.clash 67) (.clash 169) (.clash 29) (.clash 164))) (.clash 65) (.clash 66)
    (.split 35
    (.split 43 (.clash 164) (.clash 169) (.clash 29) (.clash 67)) (.clash 36) (.clash 163) (.clash 64))) (.clash 124) (.clash 125)
    (.split 33 (.clash 135) (.clash 35) branch0 (.clash 121)))
    (.split 20
    (.split 9
    (.split 35 (.clash 64) (.clash 36)
    (.split 43 (.clash 67) (.clash 169) (.clash 29)
    (.split 11 (.clash 77)
    (.split 25 (.clash 119) (.clash 34)
    (.split 34 (.clash 63)
    (.split 7 (.clash 51) (.clash 54) (.clash 55)
    (.split 15 (.clash 99)
    (.split 33 (.clash 62) (.clash 35) branch1 (.clash 53)) (.clash 101) (.clash 49))) (.clash 146) (.clash 161)) (.clash 147)) (.clash 83) (.clash 84))) (.clash 163)) (.clash 65)
    (.split 35
    (.split 34 (.clash 136) branch2 (.clash 63) (.clash 161)) (.clash 36) (.clash 64) (.clash 163)) (.clash 66)) (.clash 124)
    (.split 33 (.clash 135) (.clash 35) (.clash 121)
    (.split 36 (.clash 137) branch5 (.clash 122) (.clash 160))) (.clash 125)))

def branch7 : SearchTree :=
  (.split 24 (.clash 142) (.clash 70) (.clash 141)
    (.split 16 (.clash 103)
    (.split 29 (.clash 156) (.clash 73) (.clash 149)
    (.split 36 (.clash 137)
    (.split 33 (.clash 62) (.clash 160)
    (.split 20 (.clash 123) (.clash 68) (.clash 121)
    (.split 15 (.clash 100)
    (.split 7 (.clash 51) (.clash 49) (.clash 52)
    (.split 44
    (.split 34 (.clash 63) (.clash 161)
    (.split 22 (.clash 2) (.clash 132) (.clash 131)
    (.split 14 (.clash 59)
    (.split 13 (.clash 58)
    (.split 17 (.clash 108) (.clash 93)
    (.split 37 (.clash 5) (.clash 74) (.clash 110)
    (.split 32 (.clash 4) (.clash 97) (.clash 109) (.clash 159))) (.clash 107)) (.clash 92) (.clash 31)) (.clash 24) (.clash 94))) (.clash 54)) (.clash 76) (.clash 21) (.clash 56))) (.clash 17) (.clash 99))) (.clash 14)) (.clash 19) (.clash 155))) (.clash 25) (.clash 104)))

def branch8 : SearchTree :=
  (.split 40
    (.split 20 (.clash 123) (.clash 68) (.clash 121)
    (.split 15 (.clash 100)
    (.split 24 (.clash 142) (.clash 70) (.clash 141)
    (.split 16 (.clash 103)
    (.split 7 (.clash 51) (.clash 49) (.clash 52)
    (.split 34 (.clash 63) (.clash 161)
    (.split 25
    (.split 17 (.clash 108) (.clash 93)
    (.split 37 (.clash 5) (.clash 74) (.clash 110)
    (.split 32 (.clash 4) (.clash 97) (.clash 109) (.clash 159))) (.clash 107)) (.clash 101) (.clash 146) (.clash 34)) (.clash 54))) (.clash 25) (.clash 104))) (.clash 17) (.clash 99))) (.clash 75) (.clash 27)
    (.split 20
    (.split 39 (.clash 6) (.clash 98)
    (.split 18 (.clash 60) (.clash 114)
    (.split 24
    (.split 32 (.clash 4) (.clash 97) (.clash 112)
    (.split 37 (.clash 5) (.clash 74)
    (.split 17 (.clash 107) (.clash 93) (.clash 110) (.clash 109)) (.clash 159))) (.clash 70) (.clash 141) (.clash 142)) (.clash 113)) (.clash 168)) (.clash 68) (.clash 121) (.clash 123)))

def branch9 : SearchTree :=
  (.split 26 (.clash 3) (.clash 71)
    (.split 27 (.clash 61)
    (.split 40 branch7 (.clash 75) (.clash 27)
    (.split 18 (.clash 60) (.clash 114)
    (.split 24
    (.split 13 (.clash 58)
    (.split 29
    (.split 25 (.clash 145) (.clash 91)
    (.split 20
    (.split 34 (.clash 63) (.clash 92) (.clash 146)
    (.split 7 (.clash 51)
    (.split 33 (.clash 62) (.clash 53)
    (.split 19 (.clash 115) (.clash 50) (.clash 117)
    (.split 30 (.clash 140) (.clash 82) (.clash 150) (.clash 116))) (.clash 14)) (.clash 52) (.clash 54))) (.clash 68) (.clash 119) (.clash 123)) (.clash 34)) (.clash 73) (.clash 149) (.clash 156)) (.clash 89) (.clash 31)) (.clash 70) (.clash 141) (.clash 142)) (.clash 113))) (.clash 148) (.clash 11))
    (.split 44
    (.split 14 (.clash 59)
    (.split 22 (.clash 2) (.clash 94) (.clash 131)
    (.split 36 (.clash 137)
    (.split 33 (.clash 62) (.clash 160)
    (.split 31 branch8 (.clash 158) (.clash 18) (.clash 13)) (.clash 14)) (.clash 19) (.clash 132))) (.clash 24) (.clash 96)) (.clash 76) (.clash 21) (.clash 153)))

def branch10 : SearchTree :=
  (.split 40
    (.split 24 (.clash 142) (.clash 70) (.clash 141)
    (.split 16 (.clash 103)
    (.split 39 (.clash 168) (.clash 106)
    (.split 32 (.clash 159) (.clash 105)
    (.split 18 (.clash 60) (.clash 114) (.clash 112)
    (.split 12 (.clash 87) (.clash 85) (.clash 88) (.clash 86))) (.clash 4)) (.clash 6)) (.clash 25) (.clash 104))) (.clash 75) (.clash 27)
    (.split 18 (.clash 60) (.clash 114)
    (.split 24
    (.split 13 (.clash 58)
    (.split 29 (.clash 149) (.clash 73)
    (.split 25
    (.split 20 (.clash 119) (.clash 68)
    (.split 33 (.clash 62)
    (.split 7 (.clash 51) (.clash 53) (.clash 55)
    (.split 15 (.clash 17) (.clash 102) (.clash 99) (.clash 49))) (.clash 121) (.clash 35)) (.clash 123)) (.clash 91) (.clash 145) (.clash 34)) (.clash 156)) (.clash 89) (.clash 31)) (.clash 70) (.clash 141) (.clash 142)) (.clash 113)))

def branch11 : SearchTree :=
  (.split 7 (.clash 51)
    (.split 33 (.clash 62) (.clash 53)
    (.split 1 (.clash 10) (.clash 15) (.clash 14)
    (.split 15 (.clash 100) (.clash 49) (.clash 102)
    (.split 20
    (.split 28 (.clash 126) (.clash 52)
    (.split 10 (.clash 68)
    (.split 40 (.clash 123) (.clash 75) (.clash 27)
    (.split 18 (.clash 60) (.clash 114)
    (.split 22 (.clash 130)
    (.split 14 (.clash 59) (.clash 94) (.clash 24)
    (.split 24
    (.split 36 (.clash 122) (.clash 132) (.clash 160)
    (.split 13 (.clash 58)
    (.split 25 (.clash 119) (.clash 91)
    (.split 29 (.clash 149) (.clash 73) (.clash 145) (.clash 155)) (.clash 34)) (.clash 89) (.clash 31))) (.clash 70) (.clash 141) (.clash 142))) (.clash 131) (.clash 2)) (.clash 113))) (.clash 72) (.clash 9)) (.clash 12)) (.clash 77) (.clash 121) (.clash 99)))) (.clash 35)) (.clash 55) (.clash 56))

def branch12 : SearchTree :=
  (.split 29 (.clash 156) (.clash 73) (.clash 149)
    (.split 12 (.clash 87) (.clash 85) (.clash 88)
    (.split 18 (.clash 60) (.clash 114)
    (.split 32
    (.split 37 (.clash 159) (.clash 74)
    (.split 13 (.clash 58)
    (.split 30
    (.split 19 (.clash 116)
    (.split 7 (.clash 51) (.clash 50) (.clash 55)
    (.split 44
    (.split 2 (.clash 21) (.clash 20)
    (.split 1 (.clash 10) (.clash 9) (.clash 8)
    (.split 15 (.clash 100)
    (.split 36 (.clash 137)
    (.split 22 (.clash 130) (.clash 132)
    (.split 28 (.clash 126) (.clash 72) (.clash 131) (.clash 12)) (.clash 2)) (.clash 19) (.clash 155)) (.clash 17) (.clash 49))) (.clash 0)) (.clash 76) (.clash 153) (.clash 56))) (.clash 117) (.clash 115)) (.clash 82) (.clash 150) (.clash 140)) (.clash 89) (.clash 31)) (.clash 5)) (.clash 105) (.clash 112) (.clash 4)) (.clash 86))))

def branch13 : SearchTree :=
  (.split 40
    (.split 24 (.clash 142) (.clash 70) (.clash 141)
    (.split 16 (.clash 103)
    (.split 39 (.clash 168) (.clash 106) branch12 (.clash 6)) (.clash 25) (.clash 104))) (.clash 75) (.clash 27)
    (.split 18 (.clash 60) (.clash 114)
    (.split 24
    (.split 27 (.clash 61)
    (.split 13 (.clash 58)
    (.split 29
    (.split 25 (.clash 145) (.clash 91)
    (.split 20
    (.split 34 (.clash 63) (.clash 92) (.clash 146)
    (.split 7 (.clash 51)
    (.split 33 (.clash 62) (.clash 53)
    (.split 1 (.clash 10) (.clash 9) (.clash 14)
    (.split 15 (.clash 99) (.clash 49) (.clash 101)
    (.split 19 (.clash 115) (.clash 50) (.clash 117)
    (.split 30 (.clash 140) (.clash 82) (.clash 150) (.clash 116))))) (.clash 35)) (.clash 55) (.clash 54))) (.clash 68) (.clash 119) (.clash 123)) (.clash 34)) (.clash 73) (.clash 149) (.clash 156)) (.clash 89) (.clash 31)) (.clash 148) (.clash 154)) (.clash 70) (.clash 141) (.clash 142)) (.clash 113)))

def branch14 : SearchTree :=
  (.split 0
    (.split 2 (.clash 0) (.clash 20)
    (.split 1 (.clash 10) (.clash 15) (.clash 8)
    (.split 28 (.clash 126) (.clash 80)
    (.split 10 (.clash 69) branch9 (.clash 72) (.clash 9)) (.clash 12))) (.clash 16)) (.clash 7) (.clash 1)
    (.split 26
    (.split 44 (.clash 153) (.clash 170)
    (.split 2
    (.split 22 (.clash 130)
    (.split 37
    (.split 14 (.clash 59) (.clash 94) (.clash 24)
    (.split 5 (.clash 38) (.clash 40) (.clash 42)
    (.split 38 (.clash 151) (.clash 133)
    (.split 10 (.clash 69) branch10 (.clash 76)
    (.split 1 (.clash 8) (.clash 15)
    (.split 28 (.clash 126) (.clash 80) (.clash 12) (.clash 72)) (.clash 9))) (.clash 39)))) (.clash 165) (.clash 166) (.clash 5)) (.clash 134) (.clash 2)) (.clash 20) (.clash 21) (.clash 0)) branch11) (.clash 152)
    (.split 10 (.clash 69) branch13 (.clash 71)
    (.split 44
    (.split 1 (.clash 10) (.clash 15)
    (.split 2 (.clash 21) (.clash 20) (.clash 8) (.clash 0)) (.clash 9)) (.clash 170) (.clash 153) (.clash 76))) (.clash 3)))

def branch15 : SearchTree :=
  (.split 9
    (.split 35 (.clash 64) (.clash 163)
    (.split 11 (.clash 78)
    (.split 8 branch14 (.clash 57) (.clash 23) (.clash 30)) (.clash 83) (.clash 84)) (.clash 36)) (.clash 65)
    (.split 35
    (.split 33 (.clash 135)
    (.split 34 (.clash 127) (.clash 161) (.clash 63)
    (.split 7 (.clash 51) (.clash 53)
    (.split 15 (.clash 100) (.clash 102) (.clash 49)
    (.split 18 (.clash 111) (.clash 114) (.clash 60)
    (.split 40 (.clash 162)
    (.split 10 (.clash 69) (.clash 75)
    (.split 20
    (.split 1 (.clash 10) (.clash 14) (.clash 9)
    (.split 27 (.clash 120) (.clash 154) (.clash 61) (.clash 11))) (.clash 121) (.clash 68) (.clash 99))
    (.split 44
    (.split 26 (.clash 153) (.clash 152)
    (.split 1 (.clash 10) (.clash 14)
    (.split 2 (.clash 21) (.clash 20) (.clash 8) (.clash 16)) (.clash 9)) (.clash 71)) (.clash 170) (.clash 56) (.clash 76))) (.clash 27) (.clash 113)))) (.clash 54))) (.clash 62) (.clash 35)) (.clash 163) (.clash 64) (.clash 36)) (.clash 67))

def branch16 : SearchTree :=
  (.split 40 (.clash 123)
    (.split 27 (.clash 61) (.clash 154) (.clash 144)
    (.split 1
    (.split 2 (.clash 8) (.clash 20)
    (.split 28 (.clash 12) (.clash 52) (.clash 126)
    (.split 10 (.clash 9) (.clash 75)
    (.split 26
    (.split 44 (.clash 153) (.clash 56) (.clash 21)
    (.split 0 (.clash 3) (.clash 7) (.clash 0)
    (.split 37
    (.split 29 (.clash 149) (.clash 81) (.clash 73)
    (.split 36 (.clash 122)
    (.split 31 (.clash 13) (.clash 158) (.clash 18) (.clash 157)) (.clash 19) (.clash 155))) (.clash 165) (.clash 74) (.clash 5)))) (.clash 152) (.clash 71) (.clash 148)) (.clash 72))) (.clash 16)) (.clash 15) (.clash 10) (.clash 11))) (.clash 27)
    (.split 24
    (.split 29
    (.split 18 (.clash 60) (.clash 89)
    (.split 27 (.clash 61)
    (.split 19 (.clash 115) (.clash 50) (.clash 117)
    (.split 30 (.clash 140) (.clash 82)
    (.split 26 (.clash 149) (.clash 148) (.clash 150)
    (.split 0
    (.split 2 (.clash 0) (.clash 20)
    (.split 44
    (.split 14 (.clash 59)
    (.split 39 (.clash 6) (.clash 98)
    (.split 6 (.clash 48) (.clash 46) (.clash 45) (.clash 43)) (.clash 118)) (.clash 24) (.clash 96)) (.clash 56) (.clash 21) (.clash 153)) (.clash 16)) (.clash 7) (.clash 1) (.clash 3))) (.clash 116))) (.clash 144) (.clash 154)) (.clash 113)) (.clash 81) (.clash 145) (.clash 156)) (.clash 143) (.clash 141) (.clash 142)))

def branch17 : SearchTree :=
  (.split 15
    (.split 2 (.clash 17) (.clash 19)
    (.split 25 (.clash 101) (.clash 91)
    (.split 27 (.clash 61)
    (.split 40
    (.split 24 (.clash 142) (.clash 143) (.clash 141)
    (.split 16 (.clash 103)
    (.split 29 (.clash 156) (.clash 81) (.clash 145)
    (.split 19
    (.split 30 (.clash 116) (.clash 82)
    (.split 26
    (.split 44 (.clash 153) (.clash 56) (.clash 21)
    (.split 0 (.clash 3) (.clash 7) (.clash 0)
    (.split 22 (.clash 130) (.clash 132)
    (.split 39 (.clash 118) (.clash 106)
    (.split 6 (.clash 43) (.clash 46) (.clash 45) (.clash 48)) (.clash 6)) (.clash 2)))) (.clash 148) (.clash 150) (.clash 149)) (.clash 140)) (.clash 50) (.clash 117) (.clash 115))) (.clash 25) (.clash 104))) (.clash 154) (.clash 27) (.clash 123)) (.clash 144) (.clash 120)) (.clash 34)) (.clash 16)) (.clash 49) (.clash 100) (.clash 99))

def branch18 : SearchTree :=
  (.split 26
    (.split 44 (.clash 153) (.clash 170) (.clash 56)
    (.split 0 (.clash 3) (.clash 7) (.clash 1)
    (.split 37
    (.split 27 (.clash 148) (.clash 154) (.clash 61)
    (.split 20
    (.split 1
    (.split 2 (.clash 8) (.clash 20)
    (.split 36 (.clash 122) (.clash 160) (.clash 19)
    (.split 29 (.clash 149) (.clash 81) (.clash 73) (.clash 155))) (.clash 0)) (.clash 14) (.clash 9) (.clash 11)) (.clash 77) (.clash 68) (.clash 120))) (.clash 165) (.clash 74) (.clash 5)))) (.clash 152) (.clash 71)
    (.split 44
    (.split 0
    (.split 2 (.clash 0) (.clash 20)
    (.split 14 (.clash 95)
    (.split 36 (.clash 137) (.clash 160) (.clash 19)
    (.split 20
    (.split 27 (.clash 120) (.clash 154) (.clash 61) (.clash 148)) (.clash 77) (.clash 68) (.clash 122))) (.clash 24) (.clash 96)) (.clash 16)) (.clash 7) (.clash 1) (.clash 3)) (.clash 170) (.clash 56) (.clash 153)))

def branch19 : SearchTree :=
  (.split 7 (.clash 51) (.clash 53)
    (.split 18 (.clash 111) (.clash 89) (.clash 60)
    (.split 40 (.clash 162)
    (.split 43 (.clash 164) (.clash 84) (.clash 29)
    (.split 10 (.clash 69) (.clash 75)
    (.split 24 (.clash 141) (.clash 142) (.clash 70)
    (.split 16 (.clash 103)
    (.split 19 (.clash 117)
    (.split 12 (.clash 87) (.clash 85) branch18 (.clash 86)) (.clash 50) (.clash 115)) (.clash 25) (.clash 104)))
    (.split 44
    (.split 26 (.clash 153) (.clash 152)
    (.split 2 (.clash 21) (.clash 20)
    (.split 36 (.clash 137) (.clash 160) (.clash 19)
    (.split 37 (.clash 166) (.clash 165)
    (.split 1
    (.split 28 (.clash 12) (.clash 80) (.clash 52) (.clash 72)) (.clash 14) (.clash 8) (.clash 9)) (.clash 74))) (.clash 16)) (.clash 71)) (.clash 170) (.clash 56) (.clash 76)))) (.clash 27) (.clash 113))) (.clash 54))

def branch20 : SearchTree :=
  (.split 11 (.clash 79)
    (.split 8
    (.split 13 (.clash 58)
    (.split 9
    (.split 35 (.clash 64) (.clash 83)
    (.split 7 (.clash 51)
    (.split 33 (.clash 62) (.clash 53)
    (.split 43 (.clash 67) (.clash 84) (.clash 29)
    (.split 20
    (.split 25 (.clash 119) (.clash 91)
    (.split 15 (.clash 99) (.clash 49) (.clash 100) branch16) (.clash 34)) (.clash 77) (.clash 121)
    (.split 36 (.clash 137) branch17 (.clash 160) (.clash 122)))) (.clash 35)) (.clash 55) (.clash 54)) (.clash 36)) (.clash 65)
    (.split 35
    (.split 33 (.clash 135) branch19 (.clash 62) (.clash 35)) (.clash 83) (.clash 64) (.clash 36)) (.clash 63)) (.clash 90) (.clash 31)) (.clash 57) (.clash 23) (.clash 30)) (.clash 78)
    (.split 43
    (.split 9 (.clash 67) (.clash 65)
    (.split 35 (.clash 164) (.clash 163) (.clash 64) (.clash 36)) (.clash 63)) (.clash 169) (.clash 29) (.clash 84)))

def branch21 : SearchTree :=
  (.split 10 (.clash 68)
    (.split 44 (.clash 48) (.clash 76) (.clash 56)
    (.split 26
    (.split 29 (.clash 149) (.clash 73) (.clash 81) (.clash 156)) (.clash 71) (.clash 152) (.clash 153)))
    (.split 1 (.clash 10) (.clash 11) (.clash 9)
    (.split 28 (.clash 126)
    (.split 0
    (.split 26 (.clash 3) (.clash 148) (.clash 71)
    (.split 44 (.clash 48)
    (.split 2 (.clash 0) (.clash 21) (.clash 20) (.clash 8)) (.clash 56) (.clash 153))) (.clash 7) (.clash 1)
    (.split 26
    (.split 22 (.clash 130) (.clash 131)
    (.split 37
    (.split 36 (.clash 122) (.clash 160) (.clash 132)
    (.split 32 (.clash 159)
    (.split 14 (.clash 59) (.clash 97) (.clash 24)
    (.split 16 (.clash 103) (.clash 105) (.clash 25)
    (.split 5 (.clash 38) (.clash 40) (.clash 41)
    (.split 38 (.clash 44) (.clash 167) (.clash 133) (.clash 39))))) (.clash 112) (.clash 4))) (.clash 165) (.clash 74) (.clash 5)) (.clash 2)) (.clash 148) (.clash 71) (.clash 3))) (.clash 52) (.clash 12))) (.clash 75))

def branch22 : SearchTree :=
  (.split 24
    (.split 18 (.clash 60) (.clash 114)
    (.split 43 (.clash 67) (.clash 164) (.clash 29)
    (.split 11 (.clash 77) (.clash 83)
    (.split 21
    (.split 13 (.clash 90)
    (.split 25 (.clash 119) (.clash 91)
    (.split 34 (.clash 63) (.clash 92) (.clash 146)
    (.split 7 (.clash 51) (.clash 55)
    (.split 33 (.clash 62)
    (.split 15 (.clash 99) (.clash 102) (.clash 49)
    (.split 6
    (.split 27 (.clash 61)
    (.split 19 (.clash 115) (.clash 117) (.clash 50)
    (.split 30 (.clash 140)
    (.split 8 branch21 (.clash 58) (.clash 23) (.clash 30)) (.clash 82) (.clash 116))) (.clash 144) (.clash 154)) (.clash 46) (.clash 47) (.clash 43))) (.clash 53) (.clash 35)) (.clash 54))) (.clash 34)) (.clash 89) (.clash 31)) (.clash 128) (.clash 78) (.clash 32)) (.clash 84))) (.clash 113)) (.clash 141) (.clash 143) (.clash 142))

def branch23 : SearchTree :=
  (.split 10 (.clash 68)
    (.split 28
    (.split 1 (.clash 12) (.clash 9) (.clash 10)
    (.split 29
    (.split 26 (.clash 149) (.clash 71) (.clash 152)
    (.split 44
    (.split 0
    (.split 39 (.clash 6) (.clash 98)
    (.split 2 (.clash 0)
    (.split 15 (.clash 99) (.clash 17) (.clash 100)
    (.split 6 (.clash 48) (.clash 46) (.clash 45) (.clash 43))) (.clash 20) (.clash 8)) (.clash 168)) (.clash 7) (.clash 1) (.clash 3)) (.clash 76) (.clash 170) (.clash 153))) (.clash 73) (.clash 145) (.clash 81))) (.clash 72) (.clash 126) (.clash 80))
    (.split 0
    (.split 2 (.clash 0)
    (.split 26 (.clash 3) (.clash 96) (.clash 71)
    (.split 44
    (.split 39 (.clash 6) (.clash 98)
    (.split 15 (.clash 99) (.clash 17) (.clash 100)
    (.split 6 (.clash 48) (.clash 46) (.clash 45) (.clash 43))) (.clash 168)) (.clash 21) (.clash 76) (.clash 153))) (.clash 20) (.clash 16)) (.clash 7) (.clash 1)
    (.split 26
    (.split 22 (.clash 130) (.clash 94)
    (.split 37
    (.split 32 (.clash 159) (.clash 97) (.clash 112) (.clash 4)) (.clash 165) (.clash 74) (.clash 5)) (.clash 2)) (.clash 96) (.clash 71) (.clash 3))) (.clash 75))

def branch24 : SearchTree :=
  (.split 9
    (.split 35 (.clash 64)
    (.split 40 (.clash 123) (.clash 162) (.clash 27) branch22) (.clash 163) (.clash 36)) (.clash 65) (.clash 66)
    (.split 14 (.clash 95)
    (.split 34 (.clash 136)
    (.split 25 (.clash 119) (.clash 146)
    (.split 18 (.clash 111) (.clash 114)
    (.split 43
    (.split 21 (.clash 129) (.clash 127)
    (.split 35 (.clash 164)
    (.split 40 (.clash 123) (.clash 162) (.clash 27)
    (.split 11 (.clash 77) (.clash 83) (.clash 78)
    (.split 24
    (.split 27 (.clash 120)
    (.split 13
    (.split 8 (.clash 58) branch23 (.clash 23) (.clash 30)) (.clash 92) (.clash 89) (.clash 31)) (.clash 144) (.clash 61)) (.clash 141) (.clash 143) (.clash 142)))) (.clash 163) (.clash 36)) (.clash 32)) (.clash 169) (.clash 29) (.clash 67)) (.clash 60)) (.clash 34)) (.clash 161) (.clash 63)) (.clash 24) (.clash 59)))

def branch25 : SearchTree :=
  (.split 0
    (.split 2 (.clash 0)
    (.split 15 (.clash 100) (.clash 17)
    (.split 7 (.clash 51) (.clash 52) (.clash 49)
    (.split 44
    (.split 36 (.clash 137) (.clash 19)
    (.split 34 (.clash 63)
    (.split 25
    (.split 37 (.clash 5) (.clash 165) (.clash 74)
    (.split 5 (.clash 42) (.clash 40) (.clash 41) (.clash 38))) (.clash 146) (.clash 101) (.clash 34)) (.clash 161) (.clash 54)) (.clash 122)) (.clash 21) (.clash 76) (.clash 56))) (.clash 99)) (.clash 20) (.clash 8)) (.clash 7) (.clash 1)
    (.split 22 (.clash 130) (.clash 131)
    (.split 36 (.clash 137)
    (.split 37
    (.split 39 (.clash 168) (.clash 106)
    (.split 2
    (.split 32 (.clash 159) (.clash 105)
    (.split 33 (.clash 62) (.clash 160)
    (.split 7 (.clash 51) (.clash 52) (.clash 53)
    (.split 44 (.clash 21)
    (.split 26
    (.split 34 (.clash 63)
    (.split 13 (.clash 90) (.clash 92)
    (.split 25
    (.split 38 (.clash 151) (.clash 167) (.clash 133)
    (.split 5 (.clash 38) (.clash 40) (.clash 41) (.clash 39))) (.clash 146) (.clash 91) (.clash 34)) (.clash 31)) (.clash 161) (.clash 54)) (.clash 153) (.clash 71) (.clash 3)) (.clash 76) (.clash 56))) (.clash 14)) (.clash 4)) (.clash 19) (.clash 20) (.clash 0)) (.clash 6)) (.clash 165) (.clash 74) (.clash 5)) (.clash 132) (.clash 122)) (.clash 2)))

def branch26 : SearchTree :=
  (.split 9
    (.split 35 (.clash 64)
    (.split 11 (.clash 79) (.clash 83)
    (.split 21
    (.split 40
    (.split 1 (.clash 10) (.clash 15) (.clash 9)
    (.split 24 (.clash 142) (.clash 141) (.clash 70)
    (.split 16 (.clash 103)
    (.split 28 (.clash 126)
    (.split 43 (.clash 67) (.clash 164) (.clash 29) branch25) (.clash 72) (.clash 12)) (.clash 25) (.clash 104)))) (.clash 162) (.clash 27) (.clash 123)) (.clash 128) (.clash 78) (.clash 32)) (.clash 77)) (.clash 163) (.clash 36)) (.clash 65) (.clash 66)
    (.split 14 (.clash 95)
    (.split 34 (.clash 136)
    (.split 18 (.clash 111) (.clash 114)
    (.split 43
    (.split 21 (.clash 129) (.clash 127)
    (.split 11 (.clash 79)
    (.split 35 (.clash 164) (.clash 83) (.clash 163) (.clash 36)) (.clash 78) (.clash 77)) (.clash 32)) (.clash 169) (.clash 29) (.clash 67)) (.clash 60)) (.clash 161) (.clash 63)) (.clash 24) (.clash 59)))

def branch27 : SearchTree :=
  (.split 42 (.clash 139)
    (.split 21
    (.split 43 (.clash 129) (.clash 169) (.clash 29) branch15) (.clash 128)
    (.split 34 (.clash 136) (.clash 161) (.clash 127) branch20) (.clash 32))
    (.split 20 branch24 (.clash 124) (.clash 125)
    (.split 10 (.clash 69)
    (.split 40
    (.split 35 (.clash 162)
    (.split 11 (.clash 79) (.clash 83)
    (.split 21
    (.split 24 (.clash 142) (.clash 70) (.clash 143)
    (.split 16 (.clash 103)
    (.split 28 (.clash 126) (.clash 72) (.clash 80)
    (.split 7 (.clash 51) (.clash 55)
    (.split 1 (.clash 10) (.clash 9)
    (.split 15 (.clash 100)
    (.split 33 (.clash 135) (.clash 102) (.clash 14) (.clash 35)) (.clash 49) (.clash 99)) (.clash 12)) (.clash 52))) (.clash 25) (.clash 104))) (.clash 128) (.clash 78) (.clash 32)) (.clash 77)) (.clash 163) (.clash 36)) (.clash 75) (.clash 27) (.clash 123)) branch26 (.clash 68))) (.clash 37))

def branch28 : SearchTree :=
  (.split 4 (.clash 33) branch6 (.clash 22) branch27)

def initial (i : Index) : ℕ :=
  if i = 23 then 1 else if i = 41 then 2 else if i = 3 then 3 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma certificate : checkTree branch28 initial = true := by decide +kernel

def renumber (a b c x : Fin 4) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

lemma renumberInjective : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    Function.Injective (renumber a b c) := by decide +kernel

end TriangleObstruction

open TriangleObstruction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_08908.main) := by
  intro h
  obtain ⟨C⟩ := triangleGraph.chromaticNumber_le_iff_colorable.mp
    (show triangleGraph.chromaticNumber ≤ (4 : ℕ) from le_of_eq h)
  let g (i : Index) := C (vertex i)
  have adjEdges : ∀ e : EdgeIndex, (vertex (ends e).1).val ≠ (vertex (ends e).2).val ∧
      ((vertex (ends e).1).val * (vertex (ends e).2).val) ^ 4 = 1 := by decide +kernel
  have proper (e : EdgeIndex) : g (ends e).1 ≠ g (ends e).2 :=
    C.valid ⟨fun h => (adjEdges e).1 (congrArg Subtype.val h), Or.inl (adjEdges e).2⟩

  have ab : g 23 ≠ g 41 := proper 138

  have ac : g 23 ≠ g 3 := (proper 26).symm

  have bc : g 41 ≠ g 3 := (proper 28).symm

  let f (i : Index) := renumber (g 23) (g 41) (g 3) (g i)
  apply searchSound f (fun e h => proper e (renumberInjective _ _ _ ab ac bc h))
    branch28 initial _ certificate
  intro i
  by_cases ha : i = 23
  · subst i
    simp [initial, f, renumber]
  by_cases hb : i = 41
  · subst i
    simp [initial, f, renumber, ab.symm]
  by_cases hc : i = 3
  · subst i
    simp [initial, f, renumber, ac.symm, bc.symm]
  · simp [initial, ha, hb, hc]
