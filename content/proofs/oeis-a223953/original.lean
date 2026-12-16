import OMAStatements.S_oeis_a223953
import Mathlib

/-! The six-row array count. The UG generic automaton and certificate lemmas
are reused from this project's five-row proof (PR 37309). The list and
diagonal lemmas are reused from its A223834 proof. The six-row equivalence,
transition certificate (474 states, 62 classes), starting values and power-series argument are
specialized here to the original A223953 statement. -/

namespace UG

open Finset

/-- Cells (i1, j1) and (i2, j2) (row, column) lie on a common line of type t:
0 a row, 1 a diagonal (i - j constant), 2 an antidiagonal (i + j constant). -/
def al (t i1 j1 i2 j2 : ℕ) : Prop :=
  (t = 0 ∧ i1 = i2) ∨ (t = 1 ∧ i1 + j2 = i2 + j1) ∨ (t = 2 ∧ i1 + j1 = i2 + j2)

instance (t i1 j1 i2 j2 : ℕ) : Decidable (al t i1 j1 i2 j2) := by unfold al; infer_instance

/-- The cell (i, j + 1) continues the line of type t through (p, j). -/
def PR (t i p : ℕ) : Prop := (t = 0 ∧ p = i) ∨ (t = 1 ∧ p + 1 = i) ∨ (t = 2 ∧ p = i + 1)

section Sem

variable {R m : ℕ}

/-- No valley along the lines of type t (arrays given by their columns). -/
def UC (t : ℕ) {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ j1 j2 j3 : Fin N, ∀ i1 i2 i3 : Fin R, j1 < j2 → j2 < j3 →
    al t i1 j1 i3 j3 → al t i2 j2 i3 j3 → ¬ (y j2 i2 < y j1 i1 ∧ y j2 i2 < y j3 i3)

/-- Rows nondecreasing. -/
def RN {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ j1 j2 : Fin N, j1 ≤ j2 → ∀ i, y j1 i ≤ y j2 i

/-- The line of type t through the cell (p, N) of the last column has a strict descent. -/
def DS (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Prop :=
  ∃ j1 j2 : Fin (N + 1), ∃ i1 i2 : Fin R, j1 < j2 ∧ al t i1 j1 p N ∧ al t i2 j2 p N ∧
    y j2 i2 < y j1 i1

instance (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Decidable (DS t y p) := by
  unfold DS; infer_instance

lemma al_last {t p N : ℕ} {i2 : ℕ} (ht : t < 3) (h : al t i2 N p N) : i2 = p := by
  unfold al at h; omega

lemma al_pred {t i1 j1 i N : ℕ} (ht : t < 3) (hj : j1 ≤ N) (h : al t i1 j1 i (N + 1)) :
    ∃ p, PR t i p ∧ al t i1 j1 p N := by
  unfold al at h; unfold PR al
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨i, by omega, by omega⟩
  · exact ⟨i - 1, by omega, by omega⟩
  · exact ⟨i + 1, by omega, by omega⟩

lemma al_pred_bound {t i1 j1 i N p R : ℕ} (hi1 : i1 < R) (hi : i < R) (hj : j1 ≤ N)
    (hp : PR t i p) (h : al t i1 j1 p N) : p < R := by
  unfold PR at hp; unfold al at h; omega

lemma al_succ {t i1 j1 i N p : ℕ} (hp : PR t i p) (h : al t i1 j1 p N) : al t i1 j1 i (N + 1) := by
  unfold PR at hp; unfold al at h ⊢; omega

lemma al_self_succ {t i N p : ℕ} (hp : PR t i p) : al t p N i (N + 1) := by
  unfold PR at hp; unfold al; omega

lemma al_refl (t i N : ℕ) (ht : t < 3) : al t i N i N := by unfold al; omega

theorem UC_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔
      UC t y ∧ ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
      have := h j1.castSucc j2.castSucc j3.castSucc i1 i2 i3 (by simpa using h12)
        (by simpa using h23) (by simpa using a1) (by simpa using a2)
      simpa using this
    · rintro i p hp ⟨⟨j1, j2, i1, i2, h12, a1, a2, hv⟩, hc⟩
      by_cases hj2 : (j2 : ℕ) = N
      · have hi2 : (i2 : ℕ) = p := al_last ht (hj2 ▸ a2)
        have e2 : j2 = Fin.last N := Fin.ext hj2
        have e3 : i2 = p := Fin.ext hi2
        subst e2 e3
        apply h j1.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i1 i2 i
          (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
          (by simpa using al_self_succ (N := N) hp)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨hv, hc⟩
      · have hj2' : (j2 : ℕ) < N := by have := j2.isLt; omega
        by_cases hlt : y (Fin.last N) p < y j2 i2
        · apply h j2.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i2 p i
            (by rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last]; omega) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a2)
            (by simpa using al_self_succ (N := N) hp)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hlt, hc⟩
        · push_neg at hlt
          apply h j1.castSucc j2.castSucc (Fin.last (N + 1)) i1 i2 i
            (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
            (by simpa using al_succ hp a2)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hv, lt_of_le_of_lt hlt hc⟩
  · rintro ⟨h, hn⟩ j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    by_cases hj3 : (j3 : ℕ) = N + 1
    · have e3 : j3 = Fin.last (N + 1) := Fin.ext hj3
      subst e3
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < N + 1 := h23
      have hj1 : (j1 : ℕ) ≤ N := by omega
      have hj2 : (j2 : ℕ) ≤ N := by omega
      obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 (by simpa using a1)
      obtain ⟨p', hp', ap2⟩ := al_pred ht hj2 (by simpa using a2)
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      have hpR : p' < R := al_pred_bound i1.isLt i3.isLt hj1 hp ap1
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rintro ⟨v1, v2⟩
      have hds : DS t y p' := ⟨j1', j2', i1, i2, show (j1 : ℕ) < j2 from k12,
        ap1, ap2, v1⟩
      have hnot := hn i3 ⟨p', hpR⟩ hp
      have hle : c i3 ≤ y (Fin.last N) ⟨p', hpR⟩ := by
        by_contra hh; push_neg at hh; exact hnot ⟨hds, hh⟩
      by_cases hj2N : (j2 : ℕ) = N
      · have : j2' = Fin.last N := Fin.ext hj2N
        have hi2 : (i2 : ℕ) = p' := al_last ht (by simpa [j2', hj2N] using ap2)
        have : i2 = ⟨p', hpR⟩ := Fin.ext hi2
        subst this
        rw [show j2' = Fin.last N from Fin.ext hj2N] at v2
        exact absurd (lt_of_lt_of_le v2 hle) (lt_irrefl _)
      · apply h j1' j2' (Fin.last N) i1 i2 ⟨p', hpR⟩ (show (j1 : ℕ) < j2 from k12)
          (show (j2 : ℕ) < N by omega) ap1 ap2
        exact ⟨v1, lt_of_lt_of_le v2 hle⟩
    · have hj3' : (j3 : ℕ) < N + 1 := by have := j3.isLt; omega
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < j3 := h23
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      let j3' : Fin (N + 1) := ⟨j3, hj3'⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      have ej3 : j3 = j3'.castSucc := Fin.ext rfl
      rw [ej1, ej2, ej3]
      simp only [Fin.snoc_castSucc]
      exact h j1' j2' j3' i1 i2 i3 h12 h23 a1 a2

theorem DS_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m)
    (i : Fin R) :
    DS t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) i ↔
      ∃ p : Fin R, PR t i p ∧ (DS t y p ∨ c i < y (Fin.last N) p) := by
  constructor
  · rintro ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩
    have k12 : (j1 : ℕ) < j2 := h12
    have hj1 : (j1 : ℕ) ≤ N := by have := j2.isLt; omega
    obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 a1
    have hpR : p < R := al_pred_bound i1.isLt i.isLt hj1 hp ap1
    refine ⟨⟨p, hpR⟩, hp, ?_⟩
    let j1' : Fin (N + 1) := ⟨j1, by omega⟩
    have ej1 : j1 = j1'.castSucc := Fin.ext rfl
    by_cases hj2 : (j2 : ℕ) = N + 1
    · have e2 : j2 = Fin.last (N + 1) := Fin.ext hj2
      have hi2 : (i2 : ℕ) = i := al_last ht (by simpa [hj2] using a2)
      have e2' : i2 = i := Fin.ext hi2
      subst e2 e2'
      rw [ej1] at hv
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hv
      by_cases hj1N : (j1 : ℕ) = N
      · right
        have hi1 : (i1 : ℕ) = p := al_last ht (by simpa [hj1N] using ap1)
        have : i1 = ⟨p, hpR⟩ := Fin.ext hi1
        subst this
        rwa [show j1' = Fin.last N from Fin.ext hj1N] at hv
      · by_cases hlt : c i2 < y (Fin.last N) ⟨p, hpR⟩
        · exact Or.inr hlt
        · left
          push_neg at hlt
          exact ⟨j1', Fin.last N, i1, ⟨p, hpR⟩, show (j1 : ℕ) < N by omega, ap1,
            al_refl t p N ht, lt_of_le_of_lt hlt hv⟩
    · left
      have hj2' : (j2 : ℕ) < N + 1 := by have := j2.isLt; omega
      let j2' : Fin (N + 1) := ⟨j2, hj2'⟩
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2] at hv
      simp only [Fin.snoc_castSucc] at hv
      obtain ⟨p', hp', ap2⟩ := al_pred ht (by omega : (j2 : ℕ) ≤ N) a2
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      exact ⟨j1', j2', i1, i2, h12, ap1, ap2, hv⟩
  · rintro ⟨p, hp, hd | hc⟩
    · obtain ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩ := hd
      refine ⟨j1.castSucc, j2.castSucc, i1, i2, by simpa using h12, by simpa using al_succ hp a1,
        by simpa using al_succ hp a2, ?_⟩
      simpa using hv
    · refine ⟨(Fin.last N).castSucc, Fin.last (N + 1), p, i, Fin.castSucc_lt_last _,
        by simpa using al_self_succ (N := N) hp, by simpa using al_refl t i (N + 1) ht, ?_⟩
      simpa using hc

theorem RN_snoc {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    RN (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔ RN y ∧ ∀ i, y (Fin.last N) i ≤ c i := by
  constructor
  · intro h
    refine ⟨fun j1 j2 hj i => ?_, fun i => ?_⟩
    · have := h j1.castSucc j2.castSucc (by simpa using hj) i
      simpa using this
    · have := h (Fin.last N).castSucc (Fin.last (N + 1)) (Fin.castSucc_lt_last _).le i
      simpa using this
  · rintro ⟨h, hl⟩ j1 j2 hj i
    by_cases hj2 : (j2 : ℕ) = N + 1
    · have e2 : j2 = Fin.last (N + 1) := Fin.ext hj2
      subst e2
      by_cases hj1 : (j1 : ℕ) = N + 1
      · have e1 : j1 = Fin.last (N + 1) := Fin.ext hj1
        subst e1; exact le_refl _
      · let j1' : Fin (N + 1) := ⟨j1, by have := j1.isLt; omega⟩
        have ej1 : j1 = j1'.castSucc := Fin.ext rfl
        rw [ej1]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact le_trans (h j1' (Fin.last N) (Fin.le_last _) i) (hl i)
    · have k12 : (j1 : ℕ) ≤ j2 := hj
      let j1' : Fin (N + 1) := ⟨j1, by have := j2.isLt; omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by have := j2.isLt; omega⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2]
      simp only [Fin.snoc_castSucc]
      exact h j1' j2' hj i

end Sem

end UG

namespace UG

open Finset

section Gen

variable {R m : ℕ}

/-- The generic array condition: every column satisfies CO, rows are nondecreasing when rn,
and no line of a type in U has a valley. -/
def P (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin N → Fin R → Fin m) : Prop :=
  (∀ j, CO (y j)) ∧ (rn = true → RN y) ∧ ∀ t ∈ U, UC t y

/-- The condition on a new last column c. -/
def OK (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) : Prop :=
  CO c ∧ (rn = true → ∀ i, y (Fin.last N) i ≤ c i) ∧
    ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i)

theorem P_snoc (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    P CO rn U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔ P CO rn U y ∧ OK CO rn U y c := by
  unfold P OK
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr : (rn = true → RN (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (rn = true → RN y) ∧ (rn = true → ∀ i, y (Fin.last N) i ≤ c i) := by
    rw [RN_snoc]
    constructor
    · intro h; exact ⟨fun h1 => (h h1).1, fun h1 => (h h1).2⟩
    · intro h h1; exact ⟨h.1 h1, h.2 h1⟩
  have hu : (∀ t ∈ U, UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (∀ t ∈ U, UC t y) ∧
        ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
    constructor
    · intro h
      exact ⟨fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).1,
        fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).2⟩
    · intro h t ht
      exact (UC_snoc t (hU t ht) y c).2 ⟨h.1 t ht, h.2 t ht⟩
  rw [hr, hu]
  tauto

theorem P_one (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ)
    (y : Fin 1 → Fin R → Fin m) : P CO rn U y ↔ CO (y 0) := by
  unfold P
  constructor
  · rintro ⟨h, -, -⟩; exact h 0
  · intro h
    refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h, fun _ => ?_, fun t _ => ?_⟩
    · intro j1 j2 _ i
      rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2]
    · intro j1 j2 _ _ _ _ h12
      rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
      exact absurd h12 (lt_irrefl _)

lemma DS_one (t : ℕ) (y : Fin 1 → Fin R → Fin m) (p : ℕ) : ¬ DS t y p := by
  rintro ⟨j1, j2, -, -, h12, -⟩
  rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
  exact lt_irrefl _ h12

/-! Codes. -/

def dg (m c i : ℕ) : ℕ := c / m ^ i % m

def ccode (v : Fin R → Fin m) : ℕ := (finFunctionFinEquiv v : ℕ)

lemma ccode_lt (v : Fin R → Fin m) : ccode v < m ^ R := (finFunctionFinEquiv v).isLt

lemma dg_ccode (v : Fin R → Fin m) (i : Fin R) : dg m (ccode v) i = v i := by
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv v) i
  rw [Equiv.symm_apply_apply] at this
  rw [this]; rfl

lemma ccode_inj {v w : Fin R → Fin m} (h : ccode v = ccode w) : v = w := by
  have : finFunctionFinEquiv v = finFunctionFinEquiv w := Fin.ext h
  exact finFunctionFinEquiv.injective this

/-- The flags of y: bit t * R + p says that the line of type t ∈ U through (p, last) descends. -/
def gS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : Fin (3 * R) → Fin 2 :=
  fun q => if (q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R) then 1 else 0

/-- The code of the state after y: last column and flags. -/
def stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : ℕ :=
  ccode (y (Fin.last N)) + m ^ R * (finFunctionFinEquiv (gS U y) : ℕ)

def fb (R m s q : ℕ) : Bool := s / m ^ R / 2 ^ q % 2 == 1

def vb (R t i : ℕ) : Bool := t == 0 || (t == 1 && decide (0 < i)) || (t == 2 && decide (i + 1 < R))

def pv (t i : ℕ) : ℕ := if t = 0 then i else if t = 1 then i - 1 else i + 1

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allB f n && f n

def bsum (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bsum f n + if f n then 2 ^ n else 0

def okc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (s c : ℕ) : Bool :=
  COc c && (!rn || allB (fun i => decide (dg m (s % m ^ R) i ≤ dg m c i)) R) &&
    U.all (fun t => allB (fun i => !(vb R t i) ||
      !(fb R m s (t * R + pv t i) && decide (dg m (s % m ^ R) (pv t i) < dg m c i))) R)

def nfl (R m : ℕ) (U : List ℕ) (s c q : ℕ) : Bool :=
  U.contains (q / R) && vb R (q / R) (q % R) &&
    (fb R m s ((q / R) * R + pv (q / R) (q % R)) ||
      decide (dg m c (q % R) < dg m (s % m ^ R) (pv (q / R) (q % R))))

def dc (R m : ℕ) (U : List ℕ) (s c : ℕ) : ℕ := c + m ^ R * bsum (nfl R m U s c) (3 * R)

lemma allB_iff (f : ℕ → Bool) (n : ℕ) : allB f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · rw [h]; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma bsum_eq (f : ℕ → Bool) (n : ℕ) : bsum f n = ∑ i ∈ range n, if f i then 2 ^ i else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum, ih, Finset.sum_range_succ]

lemma vb_pv (R t i : ℕ) (ht : t < 3) (hi : i < R) (p : ℕ) :
    (PR t i p ∧ p < R) ↔ (vb R t i = true ∧ p = pv t i) := by
  unfold PR vb pv
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with h | h | h <;> subst h <;> simp <;> omega

lemma stS_mod (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) :
    stS U y % m ^ R = ccode (y (Fin.last N)) := by
  unfold stS
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ccode_lt _)]

lemma fb_stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (q : Fin (3 * R)) :
    fb R m (stS U y) q = decide ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R)) := by
  have hm : 0 < m ^ R := by
    have := ccode_lt (y (Fin.last N)); omega
  unfold fb stS
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ccode_lt _), zero_add]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (gS U y)) q
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  unfold gS
  split_ifs with h <;> simp [h]

theorem okc_stS (CO : (Fin R → Fin m) → Prop) (COc : ℕ → Bool)
    (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    okc R m COc rn U (stS U y) (ccode c) = true ↔ OK CO rn U y c := by
  unfold okc OK
  simp only [Bool.and_eq_true, hCO, stS_mod]
  rw [and_assoc]
  apply and_congr (Iff.rfl)
  apply and_congr
  · cases rn
    · simp
    · simp only [Bool.not_true, Bool.false_or, allB_iff, decide_eq_true_eq, forall_const]
      constructor
      · intro h i
        have := h i i.isLt
        rw [dg_ccode, dg_ccode] at this
        exact this
      · intro h i hi
        have := h ⟨i, hi⟩
        rw [show i = ((⟨i, hi⟩ : Fin R) : ℕ) from rfl, dg_ccode, dg_ccode]
        exact this
  · simp only [List.all_eq_true, allB_iff]
    apply forall_congr'; intro t
    apply forall_congr'; intro htU
    have ht := hU t htU
    constructor
    · intro h i p hp ⟨hd, hc⟩
      have hpR : (p : ℕ) < R := p.isLt
      obtain ⟨hvb, hpe⟩ := (vb_pv R t i ht i.isLt p).1 ⟨hp, hpR⟩
      have := h i i.isLt
      rw [hvb, ← hpe] at this
      have hq : t * R + p < 3 * R := by
        have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨t * R + p, hq⟩
      simp only at hfb
      have e1 : (t * R + p) / R = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpR, zero_add]
      have e2 : (t * R + p) % R = p := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rw [hfb] at this
      have hdg1 : dg m (ccode (y (Fin.last N))) p = y (Fin.last N) p := dg_ccode _ p
      have hdg2 : dg m (ccode c) i = c i := dg_ccode _ i
      rw [hdg1, hdg2] at this
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at this
      rcases this with h1 | h1
      · exact h1 ⟨htU, hd⟩
      · exact h1 hc
    · intro h i hi
      cases hv : vb R t i
      · simp
      · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        have hpe : pv t i < R ∧ PR t i (pv t i) := by
          have := (vb_pv R t i ht hi (pv t i)).2 ⟨hv, rfl⟩
          exact ⟨this.2, this.1⟩
        have hq : t * R + pv t i < 3 * R := by
          have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
          omega
        have hfb := fb_stS U y ⟨t * R + pv t i, hq⟩
        simp only at hfb
        have e1 : (t * R + pv t i) / R = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpe.1, zero_add]
        have e2 : (t * R + pv t i) % R = pv t i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpe.1]
        rw [e1, e2] at hfb
        rw [hfb]
        have hdg1 : dg m (ccode (y (Fin.last N))) (pv t i) = y (Fin.last N) ⟨pv t i, hpe.1⟩ :=
          dg_ccode _ ⟨pv t i, hpe.1⟩
        have hdg2 : dg m (ccode c) i = c ⟨i, hi⟩ := dg_ccode _ ⟨i, hi⟩
        rw [hdg1, hdg2]
        have := h ⟨i, hi⟩ ⟨pv t i, hpe.1⟩ hpe.2
        by_cases hd : t ∈ U ∧ DS t y (pv t i)
        · right
          intro hc
          exact this ⟨hd.2, hc⟩
        · left
          simpa using hd

theorem dc_stS (U : List ℕ) (hU : ∀ t ∈ U, t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m)
    (c : Fin R → Fin m) :
    dc R m U (stS U y) (ccode c) = stS U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) := by
  unfold dc
  conv_rhs => unfold stS
  simp only [Fin.snoc_last]
  congr 2
  rw [bsum_eq, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  have hR : 0 < R := by have := q.isLt; omega
  have hqR : (q : ℕ) % R < R := Nat.mod_lt _ hR
  have ht3 : (q : ℕ) / R < 3 := by
    have := q.isLt
    exact Nat.div_lt_of_lt_mul (by linarith)
  have key : nfl R m U (stS U y) (ccode c) q = true ↔
      ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)
        ((q : ℕ) % R)) := by
    have hds := DS_snoc ((q : ℕ) / R) ht3 y c ⟨(q : ℕ) % R, hqR⟩
    simp only at hds
    rw [hds]
    unfold nfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hU', hv⟩, hor⟩
      have hp := (vb_pv R _ _ ht3 hqR (pv ((q : ℕ) / R) ((q : ℕ) % R))).2 ⟨hv, rfl⟩
      refine ⟨hU', ⟨_, hp.2⟩, hp.1, ?_⟩
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hp.2, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · rw [hfb] at h1
        simp only [decide_eq_true_eq] at h1
        exact Or.inl h1.2
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hp.2⟩] at h1
        exact h1
    · rintro ⟨hU', ⟨p, hpR⟩, hp, hor⟩
      have hv := (vb_pv R _ _ ht3 hqR p).1 ⟨hp, hpR⟩
      refine ⟨⟨hU', hv.1⟩, ?_⟩
      have hpe : p = pv ((q : ℕ) / R) ((q : ℕ) % R) := hv.2
      subst hpe
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hpR, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · left
        rw [hfb]
        simp only [decide_eq_true_eq]
        exact ⟨hU', h1⟩
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hpR⟩]
        exact h1
  unfold gS
  by_cases h : nfl R m U (stS U y) (ccode c) q = true
  · rw [if_pos h, if_pos (key.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]; simp

end Gen

end UG

namespace UG

open Finset

section Count

variable {R m : ℕ} (CO : (Fin R → Fin m) → Prop) [DecidablePred CO] (COc : ℕ → Bool)
  (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)

instance instDecP {N : ℕ} (y : Fin N → Fin R → Fin m) : Decidable (P CO rn U y) := by
  unfold P UC RN; infer_instance

/-- Arrays of width N + 1 satisfying P, weighted by g of their final state. -/
def Cnt (N : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then g (stS U y) else 0

lemma sum_range_list (f : ℕ → ℕ) (B : ℕ) : ∑ i ∈ range B, f i = ((List.range B).map f).sum := by
  induction B with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

lemma sum_col (f : ℕ → ℕ) :
    ∑ c : Fin R → Fin m, f (ccode c) = ((List.range (m ^ R)).map f).sum := by
  rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)

include hCO hU in
theorem Cnt_succ (N : ℕ) (g : ℕ → ℕ) :
    Cnt CO rn U (N + 1) g = Cnt CO rn U N (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then g (dc R m U s c) else 0)).sum) := by
  unfold Cnt
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin R → Fin m))
    (fun p => if P CO rn U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m) then
      g (stS U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P CO rn U y
  · rw [if_pos hy]
    beta_reduce
    rw [← sum_col]
    apply Finset.sum_congr rfl
    intro c _
    rw [dc_stS U hU y c]
    by_cases hc : OK CO rn U y c
    · rw [if_pos ((P_snoc CO rn U hU y c).2 ⟨hy, hc⟩),
        if_pos ((okc_stS CO COc hCO rn U hU y c).2 hc)]
    · rw [if_neg (fun h => hc ((P_snoc CO rn U hU y c).1 h).2),
        if_neg (fun h => hc ((okc_stS CO COc hCO rn U hU y c).1 h))]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h => hy ((P_snoc CO rn U hU y c).1 h).1)]

/-- Continuation counts on codes. -/
def Wc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum

include hCO hU in
theorem Cnt_W (N j : ℕ) :
    Cnt CO rn U N (Wc R m COc rn U j) = Cnt CO rn U 0 (Wc R m COc rn U (N + j)) := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Cnt_succ CO COc hCO rn U hU]
    have : (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum) =
        Wc R m COc rn U (j + 1) := rfl
    rw [this, ih, show N + (j + 1) = N + 1 + j by omega]

include hCO in
theorem Cnt_zero (g : ℕ → ℕ) :
    Cnt CO rn U 0 g = ((List.range (m ^ R)).map (fun k => if COc k = true then g k else 0)).sum := by
  unfold Cnt
  rw [← sum_col]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin R → Fin m)) _ _ (fun y => ?_)
  have hy : y = fun _ => y 0 := by funext j; rw [Fin.fin_one_eq_zero j]
  have hst : stS U y = ccode (y 0) := by
    unfold stS
    have : gS U y = fun _ => 0 := by
      funext q; unfold gS; rw [if_neg (fun h => DS_one _ y _ h.2)]
    rw [this, finFunctionFinEquiv_apply]
    simp
  simp only [Equiv.funUnique_apply, Function.eval]
  rw [show (default : Fin 1) = 0 from rfl, hst]
  by_cases h : CO (y 0)
  · rw [if_pos ((P_one CO rn U y).2 h), if_pos ((hCO _).2 h)]
  · rw [if_neg (fun h' => h ((P_one CO rn U y).1 h')), if_neg (fun h' => h ((hCO _).1 h'))]

include hCO hU in
theorem count_eq (N : ℕ) :
    (univ.filter (fun y : Fin (N + 1) → Fin R → Fin m => P CO rn U y)).card =
      ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum := by
  rw [Finset.card_filter]
  have : (∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then 1 else 0) =
      Cnt CO rn U N (Wc R m COc rn U 0) := rfl
  rw [this, Cnt_W CO COc hCO rn U hU, Cnt_zero CO COc hCO, Nat.add_zero]

end Count

/-! The certificate. -/

def gL (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

lemma flt_sum (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    (L.map (fun c => if p c = true then f (g c) else 0)).sum =
      ((L.filterMap (fun c => if p c = true then some (g c) else none)).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : p a = true <;> simp [List.filterMap_cons, h, ih]

def Lin (cs : List (ℕ × ℕ)) (F : ℕ → ℕ) (n : ℕ) : ℕ := (cs.map (fun p => p.1 * F (n + p.2))).sum

lemma Lin_sum (cs : List (ℕ × ℕ)) (L : List ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    Lin cs (fun j => (L.map (fun t => G t j)).sum) n = (L.map (fun t => Lin cs (G t) n)).sum := by
  induction cs with
  | nil => simp [Lin]
  | cons p cs ih =>
    unfold Lin at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, ← List.sum_map_mul_left]
    simp only [List.map_cons, List.sum_cons]
    rw [← List.sum_map_add]

section Cert

variable (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (RL : List ℕ) (SI : List (List ℕ))
  (BL : List ℕ) (BS : List (List ℕ)) (VT : List (List ℕ)) (NS NB : ℕ)

def c1 (idx : ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun c =>
    if okc R m COc rn U (gL RL idx) c = true then some (dc R m U (gL RL idx) c) else none)) ==
      (SI.getD idx []).map (gL RL) && (SI.getD idx []).all (fun t => decide (t < NS))

def chk1 : Bool := (List.range NS).all (c1 R m COc rn U RL SI NS)

lemma all_split (f : ℕ → Bool) (a k n : ℕ) (h1 : (List.range' a k).all f = true)
    (h2 : (List.range' (a + k) n).all f = true) : (List.range' a (k + n)).all f = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro x hx
  rw [List.mem_range'_1] at hx
  by_cases hxa : x < a + k
  · exact h1 x (List.mem_range'_1.2 ⟨hx.1, hxa⟩)
  · exact h2 x (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma chk1_of (h : (List.range' 0 NS).all (c1 R m COc rn U RL SI NS) = true) :
    chk1 R m COc rn U RL SI NS = true := by
  unfold chk1; rw [List.range_eq_range']; exact h

def c2 : ℕ → Bool := fun idx =>
  decide (gL BL idx < NB) && ((SI.getD idx []).map (gL BL)).isPerm (BS.getD (gL BL idx) [])

def chk2 : Bool := (List.range NS).all (c2 SI BL BS NB)

lemma chk2_of (h : (List.range' 0 NS).all (c2 SI BL BS NB) = true) : chk2 SI BL BS NS NB = true := by
  unfold chk2; rw [List.range_eq_range']; exact h

def chkV (J : ℕ) : Bool :=
  (List.range NB).all (fun b => gL (VT.getD 0 []) b == 1) &&
    (List.range J).all (fun j => (List.range NB).all (fun b =>
      gL (VT.getD (j + 1) []) b == ((BS.getD b []).map (gL (VT.getD j []))).sum))

lemma W_succ (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) (j : ℕ) :
    Wc R m COc rn U (j + 1) (gL RL idx) =
      ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [Wc, flt_sum, h.1, List.map_map]
  rfl

lemma W_SI_lt (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) :
    ∀ t ∈ SI.getD idx [], t < NS := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  simpa using h.2 t ht

theorem W_eq_V (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) :
    ∀ j ≤ J, ∀ idx < NS, Wc R m COc rn U j (gL RL idx) = gL (VT.getD j []) (gL BL idx) := by
  unfold chk2 c2 at h2
  unfold chkV at hV
  rw [List.all_eq_true] at h2
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hV
  intro j
  induction j with
  | zero =>
    intro _ idx hi
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := hV.1 _ (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]; rfl
  | succ j ih =>
    intro hj idx hi
    rw [W_succ R m COc rn U RL SI NS h1 idx hi]
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hb
    have e : ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum =
        (((SI.getD idx []).map (gL BL)).map (gL (VT.getD j []))).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      exact ih (by omega) t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)
    rw [e, (hb.2.map _).sum_eq]
    have := List.all_eq_true.1 (hV.2 j (List.mem_range.2 (by omega))) (gL BL idx)
      (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]

def chkI (LC RC : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  (List.range NB).all (fun b =>
    Lin LC (fun j => gL (VT.getD j []) b) e == Lin RC (fun j => gL (VT.getD j []) b) e)

theorem W_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) :
    ∀ n, ∀ idx < NS, Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) =
      Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) := by
  intro n
  induction n with
  | zero =>
    intro idx hi
    have hWV := W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV
    have hb : gL BL idx < NB := by
      unfold chk2 c2 at h2; rw [List.all_eq_true] at h2
      have := h2 idx (List.mem_range.2 hi)
      rw [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    unfold chkI at hI
    rw [List.all_eq_true] at hI
    have := hI _ (List.mem_range.2 hb)
    rw [beq_iff_eq] at this
    have eL : Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin LC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_left _ hp)) idx hi]
    have eR : Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin RC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_right _ hp)) idx hi]
    rw [eL, eR, this]
  | succ n ih =>
    intro idx hi
    have key : ∀ cs : List (ℕ × ℕ), Lin cs (fun j => Wc R m COc rn U j (gL RL idx)) (e + (n + 1)) =
        ((SI.getD idx []).map (fun t => Lin cs (fun j => Wc R m COc rn U j (gL RL t)) (e + n))).sum := by
      intro cs
      rw [← Lin_sum]
      unfold Lin
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp only
      rw [show e + (n + 1) + p.2 = (e + n + p.2) + 1 by omega,
        W_succ R m COc rn U RL SI NS h1 idx hi]
    rw [key, key]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ih t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)

/-- The total counts. -/
def Ac (N : ℕ) : ℕ :=
  ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum

def chk3 (IL : List ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun k => if COc k = true then some k else none)) ==
    IL.map (gL RL) && IL.all (fun t => decide (t < NS))

lemma Ac_IL (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ) :
    Ac R m COc rn U N = (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
  unfold chk3 at h3
  rw [Bool.and_eq_true, beq_iff_eq] at h3
  unfold Ac
  have e := flt_sum (List.range (m ^ R)) COc (fun k => k) (Wc R m COc rn U N)
  rw [e, h3.1, List.map_map]
  rfl

theorem A_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) (IL : List ℕ)
    (h3 : chk3 R m COc RL NS IL = true) (n : ℕ) :
    Lin LC (Ac R m COc rn U) (e + n) = Lin RC (Ac R m COc rn U) (e + n) := by
  have hA : Ac R m COc rn U = fun N => (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
    funext N; exact Ac_IL R m COc rn U RL NS IL h3 N
  rw [hA, Lin_sum, Lin_sum]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_ident R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV LC RC e hI hJ n t this

theorem A_val (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ)
    (hN : N ≤ J) :
    Ac R m COc rn U N = (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum := by
  rw [Ac_IL R m COc rn U RL NS IL h3]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV N hN t this

end Cert

end UG

namespace UniLib

/-- No valley: the middle value is not strictly below both outer values. -/
def NV (u v w : ℕ) : Prop := ¬ (v < u ∧ v < w)

/-- Every line of slope `s` is unimodal (no valley among three of its cells). -/
def Uni (s : ℤ) (m k : ℕ) (X : ℕ → ℕ → ℕ) : Prop :=
  ∀ i1 i2 i3 j1 j2 j3 : ℕ, i1 < i2 → i2 < i3 → i3 < m → j1 < k → j2 < k → j3 < k →
    (j1 : ℤ) - j2 = s * ((i2 : ℤ) - i1) → (j2 : ℤ) - j3 = s * ((i3 : ℤ) - i2) →
    NV (X i1 j1) (X i2 j2) (X i3 j3)

section finlemmas

variable {n k b : ℕ} (x : Fin n → Fin k → Fin b) (X : ℕ → ℕ → ℕ)
  (hX : ∀ (i : Fin n) (j : Fin k), ((x i j : Fin b) : ℕ) = X i j)
include hX

theorem anti_fin :
    (∀ i1 i2 i3 : Fin n, ∀ j1 j2 j3 : Fin k, i1 < i2 → i2 < i3 → (i1 : ℕ) + j1 = i2 + j2 →
      (i2 : ℕ) + j2 = i3 + j3 → ¬ (x i2 j2 < x i1 j1 ∧ x i2 j2 < x i3 j3)) ↔ Uni 1 n k X := by
  constructor
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 h3 hj1 hj2 hj3 e1 e2
    have := h ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, h3⟩ ⟨j1, hj1⟩ ⟨j2, hj2⟩ ⟨j3, hj3⟩
      (Fin.mk_lt_mk.2 h12) (Fin.mk_lt_mk.2 h23) (by show i1 + j1 = i2 + j2; omega)
      (by show i2 + j2 = i3 + j3; omega)
    simp only [Fin.lt_iff_val_lt_val, hX] at this
    exact this
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 e1 e2
    simp only [Fin.lt_iff_val_lt_val, hX]
    exact h i1 i2 i3 j1 j2 j3 h12 h23 i3.isLt j1.isLt j2.isLt j3.isLt (by omega) (by omega)

theorem diag_fin :
    (∀ i1 i2 i3 : Fin n, ∀ j1 j2 j3 : Fin k, i1 < i2 → i2 < i3 → (j1 : ℕ) + i2 = j2 + i1 →
      (j2 : ℕ) + i3 = j3 + i2 → ¬ (x i2 j2 < x i1 j1 ∧ x i2 j2 < x i3 j3)) ↔ Uni (-1) n k X := by
  constructor
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 h3 hj1 hj2 hj3 e1 e2
    have := h ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, h3⟩ ⟨j1, hj1⟩ ⟨j2, hj2⟩ ⟨j3, hj3⟩
      (Fin.mk_lt_mk.2 h12) (Fin.mk_lt_mk.2 h23) (by show j1 + i2 = j2 + i1; omega)
      (by show j2 + i3 = j3 + i2; omega)
    simp only [Fin.lt_iff_val_lt_val, hX] at this
    exact this
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 e1 e2
    simp only [Fin.lt_iff_val_lt_val, hX]
    exact h i1 i2 i3 j1 j2 j3 h12 h23 i3.isLt j1.isLt j2.isLt j3.isLt (by omega) (by omega)

end finlemmas

end UniLib

namespace PB

open UniLib

/-- Unimodal list: weakly increasing up to some position `m`, weakly decreasing from `m` on. -/
def UniL (s : List ℕ) : Prop := ∃ m, (s.take m).Pairwise (· ≤ ·) ∧ (s.drop m).Pairwise (· ≥ ·)

/-- No valley, by positions. -/
def NVL (s : List ℕ) : Prop :=
  ∀ i j l, i < j → j < l → l < s.length → ¬ (s.getD j 0 < s.getD i 0 ∧ s.getD j 0 < s.getD l 0)

theorem gd {s : List ℕ} {i : ℕ} (h : i < s.length) : s.getD i 0 = s[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem uniL_iff (s : List ℕ) : UniL s ↔ NVL s := by
  constructor
  · rintro ⟨m, h1, h2⟩ i j l hij hjl hl ⟨a1, a2⟩
    rw [List.pairwise_iff_getElem] at h1 h2
    rw [gd (s := s) (i := j) (by omega), gd (s := s) (i := i) (by omega)] at a1
    rw [gd (s := s) (i := j) (by omega), gd (s := s) (i := l) (by omega)] at a2
    by_cases hjm : j < m
    · have := h1 i j (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) hij
      rw [List.getElem_take, List.getElem_take] at this
      omega
    · have := h2 (j - m) (l - m) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (by omega)
      rw [List.getElem_drop, List.getElem_drop] at this
      have e1 : m + (j - m) = j := by omega
      have e2 : m + (l - m) = l := by omega
      simp only [e1, e2] at this
      omega
  · intro h
    by_cases h0 : s.length = 0
    · have hs : s = [] := List.eq_nil_of_length_eq_zero h0
      subst hs
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (Finset.range s.length) (fun t => s.getD t 0)
        ⟨0, by simp; omega⟩
      simp only [Finset.mem_range] at hM hmax
      refine ⟨M, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a c ha hc hac
        rw [List.length_take] at ha hc
        rw [List.getElem_take, List.getElem_take]
        have hv := h a c M hac (by omega) hM
        have hm := hmax a (by omega)
        rw [gd (s := s) (i := a) (by omega), gd (s := s) (i := c) (by omega),
          gd (s := s) (i := M) hM] at hv
        rw [gd (s := s) (i := a) (by omega), gd (s := s) (i := M) hM] at hm
        omega
      · rw [List.pairwise_iff_getElem]
        intro a c ha hc hac
        rw [List.length_drop] at ha hc
        rw [List.getElem_drop, List.getElem_drop]
        have hm := hmax (M + c) (by omega)
        rw [gd (s := s) (i := M + c) (by omega), gd (s := s) (i := M) hM] at hm
        by_cases ha0 : a = 0
        · subst ha0
          simpa using hm
        · have hv := h M (M + a) (M + c) (by omega) (by omega) (by omega)
          rw [gd (s := s) (i := M) hM, gd (s := s) (i := M + a) (by omega),
            gd (s := s) (i := M + c) (by omega)] at hv
          omega

section rows

variable {n k b : ℕ}

theorem chain_pb (x : Fin n → Fin k → Fin b) :
    (List.ofFn x).IsChain (fun r s => ∀ j : Fin k, r j ≤ s j) ↔
      ∀ i1 i2 : Fin n, ∀ j : Fin k, i1 ≤ i2 → x i1 j ≤ x i2 j := by
  rw [List.isChain_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h i1 i2 j h12
    obtain ⟨d, hd⟩ : ∃ d, i2.val = i1.val + d := ⟨i2.val - i1.val, by rw [Fin.le_def] at h12; omega⟩
    induction d generalizing i2 with
    | zero =>
      have : i2 = i1 := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      have hlt : i1.val + d < n := by omega
      have h1 := ih ⟨i1.val + d, hlt⟩ (by rw [Fin.le_def]; simp) rfl
      have h2 := h (i1.val + d) (by omega) j
      have e : (⟨i1.val + d + 1, by omega⟩ : Fin n) = i2 := Fin.ext (by simp; omega)
      rw [e] at h2
      exact le_trans h1 h2
  · intro h i hi j
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ j (by rw [Fin.le_def]; simp)

end rows

section lines

variable {k b : ℕ}

/-- Entry `(i, j)` of a list of rows, `0` outside. -/
def XL (l : List (Fin k → Fin b)) (i j : ℕ) : ℕ :=
  match l[i]? with
  | some r => if h : j < k then (r ⟨j, h⟩ : ℕ) else 0
  | none => 0

def adiagG (k b : ℕ) : List (Fin k → Fin b) → ℕ → List ℕ
  | [], _ => []
  | r :: l, j => if h : j < k then (r ⟨j, h⟩ : ℕ) :: (if j = 0 then [] else adiagG k b l (j - 1)) else []

def diagG (k b : ℕ) : List (Fin k → Fin b) → ℕ → List ℕ
  | [], _ => []
  | r :: l, j => if h : j < k then (r ⟨j, h⟩ : ℕ) :: diagG k b l (j + 1) else []

theorem XL_cons_zero (r : Fin k → Fin b) (l : List (Fin k → Fin b)) (j : ℕ) (h : j < k) :
    XL (r :: l) 0 j = (r ⟨j, h⟩ : ℕ) := by
  simp [XL, h]

theorem XL_cons_succ (r : Fin k → Fin b) (l : List (Fin k → Fin b)) (t j : ℕ) :
    XL (r :: l) (t + 1) j = XL l t j := by
  simp [XL]

theorem XL_drop (l : List (Fin k → Fin b)) (i t j : ℕ) : XL (l.drop i) t j = XL l (i + t) j := by
  simp [XL, List.getElem?_drop]

theorem XL_ofFn {n : ℕ} (x : Fin n → Fin k → Fin b) (i j : ℕ) (hi : i < n) (hj : j < k) :
    XL (List.ofFn x) i j = (x ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) := by
  simp [XL, List.getElem?_ofFn, hi, hj]

theorem adiag_len (l : List (Fin k → Fin b)) :
    ∀ j, (adiagG k b l j).length = if j < k then min (j + 1) l.length else 0 := by
  induction l with
  | nil => intro j; simp [adiagG]
  | cons r l ih =>
    intro j
    by_cases hj : j < k
    · by_cases j0 : j = 0
      · subst j0; simp [adiagG, hj]
      · simp only [adiagG, dif_pos hj, if_neg j0, List.length_cons, ih (j - 1),
          if_pos (show j - 1 < k by omega), if_pos hj]
        omega
    · simp [adiagG, hj]

theorem adiag_get (l : List (Fin k → Fin b)) :
    ∀ j t, t < (adiagG k b l j).length → (adiagG k b l j).getD t 0 = XL l t (j - t) := by
  induction l with
  | nil => intro j t h; simp [adiagG] at h
  | cons r l ih =>
    intro j t h
    by_cases hj : j < k
    · rcases t with _ | t
      · simp [adiagG, hj, XL_cons_zero r l j hj]
      · by_cases j0 : j = 0
        · subst j0; simp [adiagG, hj] at h
        · simp only [adiagG, dif_pos hj, if_neg j0, List.length_cons] at h ⊢
          rw [List.getD_cons_succ, ih (j - 1) t (by omega), XL_cons_succ]
          congr 1
          omega
    · simp [adiagG, hj] at h

theorem diag_len (l : List (Fin k → Fin b)) :
    ∀ j, (diagG k b l j).length = if j < k then min (k - j) l.length else 0 := by
  induction l with
  | nil => intro j; simp [diagG]
  | cons r l ih =>
    intro j
    by_cases hj : j < k
    · simp only [diagG, dif_pos hj, List.length_cons, ih (j + 1), if_pos hj]
      by_cases hj1 : j + 1 < k
      · rw [if_pos hj1]; omega
      · rw [if_neg hj1]; omega
    · simp [diagG, hj]

theorem diag_get (l : List (Fin k → Fin b)) :
    ∀ j t, t < (diagG k b l j).length → (diagG k b l j).getD t 0 = XL l t (j + t) := by
  induction l with
  | nil => intro j t h; simp [diagG] at h
  | cons r l ih =>
    intro j t h
    by_cases hj : j < k
    · rcases t with _ | t
      · simp [diagG, hj, XL_cons_zero r l j hj]
      · simp only [diagG, dif_pos hj, List.length_cons] at h ⊢
        rw [List.getD_cons_succ, ih (j + 1) t (by omega), XL_cons_succ]
        congr 1
        omega
    · simp [diagG, hj] at h

variable (l : List (Fin k → Fin b)) (X : ℕ → ℕ → ℕ)
  (hX : ∀ i < l.length, ∀ j < k, XL l i j = X i j)
include hX

theorem anti_pb (e : ℕ) (he : e + 1 = k) :
    ((∀ j < k, UniL (adiagG k b l j)) ∧ (∀ i, UniL (adiagG k b (l.drop i) e))) ↔
      Uni 1 l.length k X := by
  simp only [uniL_iff]
  constructor
  · rintro ⟨hA, hB⟩ i1 i2 i3 j1 j2 j3 h12 h23 h3 hj1 hj2 hj3 e1 e2
    have c1 : i1 + j1 = i2 + j2 := by omega
    have c2 : i2 + j2 = i3 + j3 := by omega
    by_cases hc : i1 + j1 < k
    · have hlen := adiag_len l (i1 + j1)
      rw [if_pos hc] at hlen
      have := hA (i1 + j1) hc i1 i2 i3 h12 h23 (by rw [hlen]; omega)
      rw [adiag_get l _ i1 (by rw [hlen]; omega), adiag_get l _ i2 (by rw [hlen]; omega),
        adiag_get l _ i3 (by rw [hlen]; omega)] at this
      rw [show i1 + j1 - i1 = j1 by omega, show i1 + j1 - i2 = j2 by omega,
        show i1 + j1 - i3 = j3 by omega, hX i1 (by omega) j1 hj1, hX i2 (by omega) j2 hj2,
        hX i3 h3 j3 hj3] at this
      exact this
    · set i := i1 + j1 - e with hi
      have hlen := adiag_len (l.drop i) e
      rw [if_pos (by omega), List.length_drop] at hlen
      have := hB i (i1 - i) (i2 - i) (i3 - i) (by omega) (by omega) (by rw [hlen]; omega)
      rw [adiag_get _ _ (i1 - i) (by rw [hlen]; omega), adiag_get _ _ (i2 - i) (by rw [hlen]; omega),
        adiag_get _ _ (i3 - i) (by rw [hlen]; omega), XL_drop, XL_drop, XL_drop] at this
      rw [show i + (i1 - i) = i1 by omega, show i + (i2 - i) = i2 by omega,
        show i + (i3 - i) = i3 by omega, show e - (i1 - i) = j1 by omega,
        show e - (i2 - i) = j2 by omega, show e - (i3 - i) = j3 by omega,
        hX i1 (by omega) j1 hj1, hX i2 (by omega) j2 hj2, hX i3 h3 j3 hj3] at this
      exact this
  · intro hU
    refine ⟨fun j hj t1 t2 t3 h12 h23 h3 => ?_, fun i t1 t2 t3 h12 h23 h3 => ?_⟩
    · have hlen := adiag_len l j
      rw [if_pos hj] at hlen
      rw [hlen] at h3
      rw [adiag_get l j t1 (by rw [hlen]; omega), adiag_get l j t2 (by rw [hlen]; omega),
        adiag_get l j t3 (by rw [hlen]; omega), hX t1 (by omega) (j - t1) (by omega),
        hX t2 (by omega) (j - t2) (by omega), hX t3 (by omega) (j - t3) (by omega)]
      exact hU t1 t2 t3 (j - t1) (j - t2) (j - t3) h12 h23 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · have hlen := adiag_len (l.drop i) e
      rw [if_pos (by omega), List.length_drop] at hlen
      rw [hlen] at h3
      rw [adiag_get _ e t1 (by rw [hlen]; omega), adiag_get _ e t2 (by rw [hlen]; omega),
        adiag_get _ e t3 (by rw [hlen]; omega), XL_drop, XL_drop, XL_drop,
        hX (i + t1) (by omega) (e - t1) (by omega), hX (i + t2) (by omega) (e - t2) (by omega),
        hX (i + t3) (by omega) (e - t3) (by omega)]
      exact hU (i + t1) (i + t2) (i + t3) (e - t1) (e - t2) (e - t3) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)

theorem diag_pb (hk : 0 < k) :
    ((∀ j < k, UniL (diagG k b l j)) ∧ (∀ i, UniL (diagG k b (l.drop i) 0))) ↔
      Uni (-1) l.length k X := by
  simp only [uniL_iff]
  constructor
  · rintro ⟨hA, hB⟩ i1 i2 i3 j1 j2 j3 h12 h23 h3 hj1 hj2 hj3 e1 e2
    have c1 : j1 + i2 = j2 + i1 := by omega
    have c2 : j2 + i3 = j3 + i2 := by omega
    by_cases hc : i1 ≤ j1
    · set j := j1 - i1 with hjdef
      have hjk : j < k := by omega
      have hlen := diag_len l j
      rw [if_pos hjk] at hlen
      have := hA j hjk i1 i2 i3 h12 h23 (by rw [hlen]; omega)
      rw [diag_get l j i1 (by rw [hlen]; omega), diag_get l j i2 (by rw [hlen]; omega),
        diag_get l j i3 (by rw [hlen]; omega)] at this
      rw [show j + i1 = j1 by omega, show j + i2 = j2 by omega, show j + i3 = j3 by omega,
        hX i1 (by omega) j1 hj1, hX i2 (by omega) j2 hj2, hX i3 h3 j3 hj3] at this
      exact this
    · set i := i1 - j1 with hidef
      have hlen := diag_len (l.drop i) 0
      rw [if_pos (by omega), List.length_drop] at hlen
      have := hB i j1 j2 j3 (by omega) (by omega) (by rw [hlen]; omega)
      rw [diag_get _ 0 j1 (by rw [hlen]; omega), diag_get _ 0 j2 (by rw [hlen]; omega),
        diag_get _ 0 j3 (by rw [hlen]; omega), XL_drop, XL_drop, XL_drop] at this
      rw [show i + j1 = i1 by omega, show i + j2 = i2 by omega, show i + j3 = i3 by omega,
        show 0 + j1 = j1 by omega, show 0 + j2 = j2 by omega, show 0 + j3 = j3 by omega,
        hX i1 (by omega) j1 hj1, hX i2 (by omega) j2 hj2, hX i3 h3 j3 hj3] at this
      exact this
  · intro hU
    refine ⟨fun j hj t1 t2 t3 h12 h23 h3 => ?_, fun i t1 t2 t3 h12 h23 h3 => ?_⟩
    · have hlen := diag_len l j
      rw [if_pos hj] at hlen
      rw [hlen] at h3
      rw [diag_get l j t1 (by rw [hlen]; omega), diag_get l j t2 (by rw [hlen]; omega),
        diag_get l j t3 (by rw [hlen]; omega), hX t1 (by omega) (j + t1) (by omega),
        hX t2 (by omega) (j + t2) (by omega), hX t3 (by omega) (j + t3) (by omega)]
      exact hU t1 t2 t3 (j + t1) (j + t2) (j + t3) h12 h23 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · have hlen := diag_len (l.drop i) 0
      rw [if_pos hk, List.length_drop] at hlen
      rw [hlen] at h3
      rw [diag_get _ 0 t1 (by rw [hlen]; omega), diag_get _ 0 t2 (by rw [hlen]; omega),
        diag_get _ 0 t3 (by rw [hlen]; omega), XL_drop, XL_drop, XL_drop,
        hX (i + t1) (by omega) (0 + t1) (by omega), hX (i + t2) (by omega) (0 + t2) (by omega),
        hX (i + t3) (by omega) (0 + t3) (by omega)]
      exact hU (i + t1) (i + t2) (i + t3) (0 + t1) (0 + t2) (0 + t3) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end lines

theorem natcard_lists {R : Type} [Fintype R] (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    Nat.card {l : List R // l.length = n ∧ Q l} =
      (Finset.univ.filter (fun x : Fin n → R => Q (List.ofFn x))).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨List.ofFn x.1, List.length_ofFn, x.2⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, hl, hq⟩
    subst hl
    refine ⟨⟨fun i => l[i.val], by rw [List.ofFn_getElem]; exact hq⟩, ?_⟩
    apply Subtype.ext
    simp only [List.ofFn_getElem]

end PB

namespace SixRows
open UG PowerSeries OMA.S_oeis_a223953

def CO (_v : Fin 6 → Fin 2) : Prop := True

instance : DecidablePred CO := fun _ => instDecidableTrue

def COc (_c : ℕ) : Bool := true

theorem hCO (v : Fin 6 → Fin 2) : COc (ccode v) = true ↔ CO v := by simp [COc, CO]

theorem hU : ∀ t ∈ ([1, 2] : List ℕ), t < 3 := by decide

theorem uni_eq (s : List ℕ) : Unimodal s ↔ PB.UniL s := Iff.rfl

theorem adiag_eq (l : List (Fin 6 → Fin 2)) : ∀ j, adiagFrom l j = PB.adiagG 6 2 l j := by
  induction l with
  | nil => intro j; simp [adiagFrom, PB.adiagG]
  | cons r l ih => intro j; simp only [adiagFrom, PB.adiagG, ih]

theorem diag_eq (l : List (Fin 6 → Fin 2)) : ∀ j, diagFrom l j = PB.diagG 6 2 l j := by
  induction l with
  | nil => intro j; simp [diagFrom, PB.diagG]
  | cons r l ih => intro j; simp only [diagFrom, PB.diagG, ih]

theorem diag_uc {n : ℕ} (x : Fin n → Fin 6 → Fin 2) :
    UniLib.Uni (-1) n 6 (PB.XL (List.ofFn x)) ↔ UC 1 x := by
  have hX : ∀ (i : Fin n) (j : Fin 6), ((x i j : Fin 2) : ℕ) = PB.XL (List.ofFn x) i j :=
    fun i j => (PB.XL_ofFn x i j i.isLt j.isLt).symm
  rw [← UniLib.diag_fin x _ hX]
  constructor
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al at a1 a2; omega) (by unfold al at a1 a2; omega)
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 e1 e2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al; omega) (by unfold al; omega)

theorem anti_uc {n : ℕ} (x : Fin n → Fin 6 → Fin 2) :
    UniLib.Uni 1 n 6 (PB.XL (List.ofFn x)) ↔ UC 2 x := by
  have hX : ∀ (i : Fin n) (j : Fin 6), ((x i j : Fin 2) : ℕ) = PB.XL (List.ofFn x) i j :=
    fun i j => (PB.XL_ofFn x i j i.isLt j.isLt).symm
  rw [← UniLib.anti_fin x _ hX]
  constructor
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al at a1 a2; omega) (by unfold al at a1 a2; omega)
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 e1 e2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al; omega) (by unfold al; omega)

theorem good {n : ℕ} (x : Fin n → Fin 6 → Fin 2) :
    IsSolution (List.ofFn x) ↔ P CO true [1,2] x := by
  let l := List.ofFn x
  have hXL : ∀ i < l.length, ∀ j < 6, PB.XL l i j = PB.XL l i j := by intros; rfl
  have hA := PB.anti_pb l _ hXL 5 rfl
  have hD := PB.diag_pb l _ hXL (by norm_num)
  simp only [l, List.length_ofFn] at hA hD
  rw [anti_uc] at hA
  rw [diag_uc] at hD
  have hR : (List.ofFn x).IsChain (fun u v => ∀ i : Fin 6, u i ≤ v i) ↔ RN x := by
    rw [PB.chain_pb]
    exact ⟨fun h i j hij k => h i j k hij, fun h i j k hij => h i j hij k⟩
  unfold IsSolution P
  simp only [uni_eq, adiag_eq, diag_eq, hR, CO, forall_const, true_and,
    eq_self_iff_true, true_implies, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  tauto

open Classical in
theorem a_eq (N : ℕ) : a (N + 1) = Ac 6 2 COc true [1,2] N := by
  rw [a, PB.natcard_lists, Ac, ← count_eq CO COc hCO true [1,2] hU N]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  exact good x

def RL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 8193, 8197, 8201, 8205, 8209, 8213, 8217, 8221, 8225, 8229, 8233, 8237, 8241, 8245, 8249, 8253, 278530, 16387, 262150, 278538, 16395, 262158, 278546, 16403, 262166, 278554, 16411, 262174, 278562, 16419, 262182, 278570, 16427, 262190, 278578, 16435, 262198, 278586, 16443, 262206, 557060, 557061, 32774, 32775, 524300, 524301, 557076, 557077, 32790, 32791, 524316, 524317, 557092, 557093, 32806, 32807, 524332, 524333, 557108, 557109, 32822, 32823, 524348, 524349, 565253, 532493, 565269, 532509, 565285, 532525, 565301, 532541, 294918, 294934, 294950, 294966, 1114120, 1114121, 1114122, 1114123, 65548, 65549, 65550, 65551, 1048600, 1048601, 1048602, 1048603, 1114152, 1114153, 1114154, 1114155, 65580, 65581, 65582, 65583, 1048632, 1048633, 1048634, 1048635, 1122313, 73741, 1056793, 1122345, 73773, 1056825, 1392650, 1130507, 327694, 1327130, 1064987, 1392682, 1130539, 327726, 1327162, 1065019, 589836, 589837, 589868, 589869, 598029, 598061, 2228240, 2228241, 2228242, 2228243, 2228244, 2228245, 2228246, 2228247, 131096, 131097, 131098, 131099, 131100, 131101, 131102, 131103, 2097200, 2097201, 2097202, 2097203, 2097204, 2097205, 2097206, 2097207, 2236433, 2236437, 139289, 139293, 2105393, 2105397, 2506770, 2244627, 2490390, 409626, 147483, 393246, 2375730, 2113587, 2359350, 2785300, 2785301, 2261014, 2261015, 655388, 655389, 2654260, 2654261, 2129974, 2129975, 2793493, 663581, 2662453, 2523158, 2392118, 1179672, 1179673, 1179674, 1179675, 1187865, 1458202, 1196059, 4194336, 4194337, 4194338, 4194339, 4194340, 4194341, 4194342, 4194343, 4194344, 4194345, 4194346, 4194347, 4194348, 4194349, 4194350, 4194351, 4202529, 4202533, 4202537, 4202541, 4472866, 4210723, 4456486, 4472874, 4210731, 4456494, 4751396, 4751397, 4227110, 4227111, 4718636, 4718637, 4759589, 4726829, 4489254, 5308456, 5308457, 5308458, 5308459, 4259884, 4259885, 4259886, 4259887, 5316649, 4268077, 5586986, 5324843, 4522030, 4784172, 4784173, 4792365, 24577, 24585, 24593, 24601, 24609, 24617, 24625, 24633, 1138697, 1073177, 1138729, 1073209, 2252817, 155673, 2121777, 1204249, 4218913, 4218921, 5333033, 311298, 49155, 311314, 49171, 311330, 49187, 311346, 49203, 2539538, 2277395, 2408498, 2146355, 4505634, 4243491, 884740, 360454, 851980, 884772, 360486, 852012, 98311, 98343, 786460, 786492, 917532, 5079076, 4554790, 5046316, 4292647, 1769480, 1769481, 720908, 720909, 1703960, 1703961, 1777673, 729101, 1712153, 196622, 196623, 458766, 1572920, 1572921, 1581113, 1794057, 1728537, 1597497, 983052, 3276816, 3276817, 3276818, 3276819, 3145776, 3145777, 3145778, 3145779, 3285009, 3153969, 3555346, 3293203, 3424306, 3162163, 3301393, 3170353, 3588114, 3325971, 3457074, 3194931, 6291488, 6291489, 6291490, 6291491, 6291492, 6291493, 6291494, 6291495, 6299681, 6299685, 6570018, 6307875, 6553638, 6848548, 6848549, 6324262, 6324263, 6856741, 6586406, 6316065, 6602786, 6340643, 7176228, 6651942, 6389799, 57345, 57361, 57377, 57393, 2285585, 2154545, 4251681, 3334161, 3203121, 6348833, 376834, 114691, 376866, 114723, 4571170, 4309027, 6668322, 6406179, 1015812, 491526, 229383, 2031624, 1966104, 1835064, 3801104, 3801105, 3670064, 3670065, 3809297, 3678257, 3825681, 3694641, 3858449, 3727409, 7340064, 7340065, 7340066, 7340067, 7348257, 7618594, 7356451, 7364641, 7651362, 7389219, 7397409, 7716898, 7454755, 122881, 122913, 4317217, 6414369, 7462945, 507906, 245763, 4063248, 3932208, 7864352, 7864353, 7872545, 7888929, 7921697, 7987233, 253953, 8126496]

def SI : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 3, 65, 7, 66, 11, 67, 15, 68, 19, 69, 23, 70, 27, 71, 31, 72, 35, 73, 39, 74, 43, 75, 47, 76, 51, 77, 55, 78, 59, 79, 63], [80, 81, 82, 7, 83, 84, 85, 15, 86, 87, 88, 23, 89, 90, 91, 31, 92, 93, 94, 39, 95, 96, 97, 47, 98, 99, 100, 55, 101, 102, 103, 63], [81, 7, 84, 15, 87, 23, 90, 31, 93, 39, 96, 47, 99, 55, 102, 63], [104, 105, 106, 107, 108, 109, 14, 15, 110, 111, 112, 113, 114, 115, 30, 31, 116, 117, 118, 119, 120, 121, 46, 47, 122, 123, 124, 125, 126, 127, 62, 63], [128, 107, 129, 15, 130, 113, 131, 31, 132, 119, 133, 47, 134, 125, 135, 63], [136, 107, 85, 15, 137, 113, 91, 31, 138, 119, 97, 47, 139, 125, 103, 63], [107, 15, 113, 31, 119, 47, 125, 63], [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 28, 29, 30, 31, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 60, 61, 62, 63], [164, 143, 165, 147, 166, 151, 71, 31, 167, 155, 168, 159, 169, 163, 79, 63], [170, 171, 172, 147, 173, 174, 91, 31, 175, 176, 177, 159, 178, 179, 103, 63], [171, 147, 174, 31, 176, 159, 179, 63], [180, 181, 146, 147, 114, 115, 30, 31, 182, 183, 158, 159, 126, 127, 62, 63], [184, 147, 131, 31, 185, 159, 135, 63], [172, 147, 91, 31, 177, 159, 103, 63], [147, 31, 159, 63], [186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 56, 57, 58, 59, 60, 61, 62, 63], [210, 189, 211, 193, 212, 197, 213, 201, 214, 205, 215, 209, 78, 59, 79, 63], [216, 217, 218, 193, 219, 220, 221, 201, 222, 223, 224, 209, 101, 102, 103, 63], [217, 193, 220, 201, 223, 209, 102, 63], [225, 226, 227, 228, 229, 230, 200, 201, 231, 232, 233, 234, 126, 127, 62, 63], [235, 228, 236, 201, 237, 234, 135, 63], [238, 228, 221, 201, 239, 234, 103, 63], [228, 201, 234, 63], [240, 241, 242, 243, 198, 199, 200, 201, 160, 161, 162, 163, 60, 61, 62, 63], [244, 243, 213, 201, 169, 163, 79, 63], [245, 246, 221, 201, 178, 179, 103, 63], [246, 201, 179, 63], [229, 230, 200, 201, 126, 127, 62, 63], [236, 201, 135, 63], [221, 201, 103, 63], [201, 63], [247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [263, 250, 264, 254, 265, 258, 266, 262, 76, 51, 77, 55, 78, 59, 79, 63], [267, 268, 269, 254, 270, 271, 272, 262, 98, 99, 100, 55, 101, 102, 103, 63], [268, 254, 271, 262, 99, 55, 102, 63], [273, 274, 275, 276, 277, 278, 261, 262, 122, 123, 124, 125, 126, 127, 62, 63], [279, 276, 280, 262, 134, 125, 135, 63], [281, 276, 272, 262, 139, 125, 103, 63], [276, 262, 125, 63], [282, 283, 284, 285, 286, 287, 288, 289, 160, 161, 162, 163, 60, 61, 62, 63], [290, 285, 291, 289, 169, 163, 79, 63], [292, 293, 294, 289, 178, 179, 103, 63], [293, 289, 179, 63], [295, 296, 288, 289, 126, 127, 62, 63], [297, 289, 135, 63], [294, 289, 103, 63], [289, 63], [202, 203, 204, 205, 206, 207, 208, 209, 56, 57, 58, 59, 60, 61, 62, 63], [214, 205, 215, 209, 78, 59, 79, 63], [222, 223, 224, 209, 101, 102, 103, 63], [223, 209, 102, 63], [231, 232, 233, 234, 126, 127, 62, 63], [237, 234, 135, 63], [239, 234, 103, 63], [234, 63], [160, 161, 162, 163, 60, 61, 62, 63], [169, 163, 79, 63], [178, 179, 103, 63], [179, 63], [126, 127, 62, 63], [135, 63], [103, 63], [63], [298, 81, 299, 84, 300, 87, 301, 90, 302, 93, 303, 96, 304, 99, 305, 102], [], [306, 171, 307, 174, 308, 176, 309, 179], [], [310, 217, 311, 220, 312, 223, 305, 102], [], [313, 246, 309, 179], [], [314, 268, 315, 271, 304, 99, 305, 102], [], [316, 293, 309, 179], [], [312, 223, 305, 102], [], [309, 179], [], [317, 318, 136, 107, 319, 320, 137, 113, 321, 322, 138, 119, 323, 324, 139, 125], [318, 107, 320, 113, 322, 119, 324, 125], [136, 107, 85, 15, 137, 113, 91, 31, 138, 119, 97, 47, 139, 125, 103, 63], [], [], [172, 147, 91, 31, 177, 159, 103, 63], [325, 326, 238, 228, 327, 328, 239, 234], [326, 228, 328, 234], [238, 228, 221, 201, 239, 234, 103, 63], [], [], [221, 201, 103, 63], [329, 330, 281, 276, 323, 324, 139, 125], [330, 276, 324, 125], [281, 276, 272, 262, 139, 125, 103, 63], [], [], [294, 289, 103, 63], [327, 328, 239, 234], [328, 234], [239, 234, 103, 63], [], [], [103, 63], [331, 332, 333, 172, 334, 335, 336, 177], [], [332, 337, 172, 147, 335, 338, 177, 159], [337, 147, 338, 159], [333, 172, 339, 91, 336, 177, 340, 103], [], [], [], [], [], [341, 221, 340, 103], [], [342, 343, 344, 294], [], [343, 345, 294, 289], [345, 289], [344, 294, 340, 103], [], [], [], [], [], [340, 103], [], [], [], [], [], [], [], [], [], [332, 337, 172, 147, 335, 338, 177, 159], [], [343, 345, 294, 289], [], [346, 347, 348, 349, 350, 351, 229, 230], [352, 353, 354, 236], [], [], [348, 349, 355, 356, 229, 230, 200, 201], [353, 356, 236, 201], [357, 356, 221, 201], [356, 201], [350, 351, 229, 230, 358, 359, 126, 127], [354, 236, 360, 135], [], [], [], [], [], [], [], [], [], [], [358, 359, 126, 127], [360, 135], [], [], [361, 362], [], [362, 363], [], [], [363], [], [], [357, 356, 221, 201], [], [], [], [], [], [], [], [364, 357, 341, 221], [], [], [], [], [], [365, 366, 367, 368, 240, 241, 242, 243, 369, 370, 371, 372, 160, 161, 162, 163], [373, 368, 244, 243, 374, 372, 169, 163], [375, 376, 245, 246, 377, 378, 178, 179], [376, 246, 378, 179], [], [], [], [], [240, 241, 242, 243, 198, 199, 200, 201, 160, 161, 162, 163, 60, 61, 62, 63], [244, 243, 213, 201, 169, 163, 79, 63], [245, 246, 221, 201, 178, 179, 103, 63], [246, 201, 179, 63], [229, 230, 200, 201, 126, 127, 62, 63], [236, 201, 135, 63], [221, 201, 103, 63], [201, 63], [369, 370, 371, 372, 160, 161, 162, 163], [374, 372, 169, 163], [377, 378, 178, 179], [378, 179], [], [], [], [], [379, 376, 313, 246, 380, 378, 309, 179], [], [313, 246, 309, 179], [], [380, 378, 309, 179], [], [381, 382, 383, 384], [382, 384], [], [], [], [221, 201, 103, 63], [383, 384], [384], [], [], [], [], [], [341, 221, 340, 103], [], [], [], [], [], [], [], [], [], [], [350, 351, 229, 230, 358, 359, 126, 127], [354, 236, 360, 135], [], [], [362, 363], [], [], [385, 386, 387, 388, 389, 390, 391, 392, 202, 203, 204, 205, 206, 207, 208, 209], [393, 388, 394, 392, 214, 205, 215, 209], [395, 396, 397, 392, 222, 223, 224, 209], [396, 392, 223, 209], [398, 399, 400, 401, 231, 232, 233, 234], [402, 401, 237, 234], [403, 401, 239, 234], [401, 234], [], [], [], [], [], [], [], [], [404, 396, 312, 223], [], [], [], [405, 406, 403, 401, 327, 328, 239, 234], [406, 401, 328, 234], [403, 401, 239, 234], [], [], [], [407, 408], [], [408, 409], [409], [], [], [], [], [408, 409], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [410, 318, 411, 320, 412, 322, 413, 324], [], [414, 326, 415, 328], [], [416, 330, 413, 324], [], [415, 328], [], [], [], [], [], [417, 382, 418, 384], [], [418, 384], [], [419, 406, 415, 328], [], [], [420, 421, 332, 337, 422, 423, 335, 338], [421, 337, 423, 338], [], [], [424, 425, 343, 345], [425, 345], [], [], [], [], [], [], [426, 427, 408, 409], [427, 409], [428, 429, 364, 357], [429, 430, 357, 356], [364, 357, 341, 221], [], [], [], [430, 356], [], [341, 221, 340, 103], [340, 103], [341, 221, 340, 103], [], [], [], [], [431, 364, 432, 341], [], [364, 357, 341, 221], [], [432, 341, 433, 340], [], [], [], [], [357, 356, 221, 201], [356, 201], [357, 356, 221, 201], [433, 340], [], [], [], [], [], [364, 357, 341, 221], [434, 435, 350, 351, 436, 437, 358, 359], [438, 354, 439, 360], [], [], [436, 437, 358, 359], [439, 360], [], [], [440, 362, 441, 363], [441, 363], [], [], [], [], [442, 443], [443], [], [], [], [], [444, 445, 446, 447, 369, 370, 371, 372], [448, 447, 374, 372], [449, 450, 377, 378], [450, 378], [], [], [], [], [451, 450, 380, 378], [], [452, 453, 383, 384], [453, 384], [], [], [], [], [], [], [], [454, 453, 418, 384], [455, 456], [456], [], [], [], [457, 421, 458, 423], [], [459, 425], [], [], [], [460, 427], [], [], [461, 456], [462, 463, 429, 430], [463, 430], [], [], [], [], [], [], [428, 429, 364, 357], [429, 430, 357, 356], [430, 356], [431, 364, 432, 341], [432, 341, 433, 340], [433, 340], [464, 432, 465, 433], [], [465, 433], [], [], [], [], [], [], [], [466, 467, 436, 437], [468, 439], [], [], [469, 441], [], [], [470, 443], [], [], [471], [], [], [472, 463], [], [], [], [], [462, 463, 429, 430], [463, 430], [464, 432, 465, 433], [465, 433], [473, 465], [], [], [], [], [], [472, 463], [473, 465]]

def BL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 11, 10, 12, 13, 2, 14, 15, 16, 9, 17, 18, 19, 6, 16, 18, 19, 12, 19, 20, 21, 1, 22, 14, 23, 8, 24, 16, 25, 5, 24, 17, 26, 10, 26, 19, 27, 3, 23, 16, 25, 10, 26, 19, 27, 7, 25, 19, 27, 13, 27, 21, 28, 29, 30, 31, 30, 32, 30, 33, 30, 34, 30, 33, 30, 35, 30, 36, 30, 37, 38, 6, 30, 30, 12, 31, 33, 18, 30, 30, 20, 32, 35, 16, 30, 30, 19, 33, 36, 19, 30, 30, 21, 39, 30, 40, 41, 42, 30, 30, 30, 30, 30, 43, 30, 33, 30, 33, 36, 44, 30, 30, 30, 30, 30, 45, 30, 30, 30, 30, 30, 30, 30, 30, 30, 40, 30, 33, 30, 39, 33, 30, 30, 42, 44, 43, 45, 40, 33, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 41, 36, 30, 30, 36, 30, 36, 30, 30, 46, 30, 30, 43, 30, 30, 30, 30, 30, 30, 30, 47, 30, 30, 30, 30, 30, 37, 32, 31, 33, 30, 30, 30, 30, 6, 16, 18, 19, 12, 19, 20, 21, 38, 35, 33, 36, 30, 30, 30, 30, 48, 30, 33, 30, 49, 30, 33, 36, 30, 30, 30, 20, 36, 46, 30, 30, 30, 30, 30, 43, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 40, 33, 30, 30, 36, 30, 30, 29, 34, 32, 35, 31, 33, 33, 36, 30, 30, 30, 30, 30, 30, 30, 30, 50, 30, 30, 30, 48, 49, 33, 30, 30, 30, 36, 30, 36, 46, 30, 30, 30, 30, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 51, 30, 33, 30, 52, 30, 36, 30, 30, 30, 30, 30, 33, 30, 36, 30, 35, 30, 30, 53, 54, 30, 30, 33, 36, 30, 30, 30, 30, 30, 30, 33, 36, 55, 56, 47, 30, 30, 30, 57, 30, 43, 45, 43, 30, 30, 30, 30, 55, 30, 47, 30, 56, 30, 30, 30, 30, 43, 45, 43, 57, 30, 30, 30, 30, 30, 47, 53, 33, 30, 30, 54, 36, 30, 30, 33, 36, 30, 30, 30, 30, 36, 46, 30, 30, 30, 30, 51, 52, 33, 36, 30, 30, 30, 30, 35, 30, 33, 36, 30, 30, 30, 30, 30, 30, 30, 49, 36, 46, 30, 30, 30, 58, 30, 36, 30, 30, 30, 36, 30, 30, 36, 59, 60, 30, 30, 30, 30, 30, 30, 55, 56, 57, 55, 56, 57, 59, 30, 60, 30, 30, 30, 30, 30, 30, 30, 58, 36, 30, 30, 36, 30, 30, 36, 30, 30, 46, 30, 30, 61, 30, 30, 30, 30, 59, 60, 59, 60, 61, 30, 30, 30, 30, 30, 61, 61]

def BS : List (List ℕ) := [[0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 12, 12, 13, 13, 14, 14, 15, 16, 16, 16, 16, 17, 17, 18, 18, 19, 19, 19, 19, 19, 19, 20, 21, 21, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 28], [3, 7, 10, 13, 16, 19, 19, 21, 23, 25, 25, 26, 27, 27, 27, 28, 29, 30, 30, 30, 30, 30, 30, 30, 30, 31, 32, 33, 33, 34, 35, 36], [6, 7, 12, 13, 16, 18, 19, 19, 19, 20, 21, 21, 25, 27, 27, 28, 30, 30, 30, 30, 30, 30, 30, 30, 31, 32, 33, 33, 35, 36, 37, 38], [7, 13, 19, 21, 25, 27, 27, 28, 30, 30, 30, 30, 33, 35, 36, 38], [12, 13, 19, 20, 21, 21, 27, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 33, 33, 36, 39, 40, 41, 42, 43, 44, 45], [13, 21, 27, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 36, 41], [12, 13, 19, 20, 21, 21, 27, 28, 30, 30, 30, 30, 33, 36, 40, 41], [13, 21, 27, 28, 30, 30, 36, 41], [21, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 36, 36, 45, 46], [20, 21, 21, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 43, 45], [21, 28, 30, 30, 30, 30, 30, 45], [20, 21, 21, 28, 30, 30, 30, 30, 30, 30, 30, 43, 43, 45, 45, 47], [20, 21, 21, 28, 30, 30, 43, 45], [21, 28, 30, 45], [19, 21, 27, 28, 30, 30, 30, 30, 30, 30, 33, 33, 36, 36, 48, 49], [20, 21, 21, 28, 30, 30, 30, 30, 30, 30, 30, 30, 33, 36, 36, 46], [21, 28, 30, 30, 30, 30, 36, 46], [21, 28, 30, 30, 30, 30, 30, 30], [20, 21, 21, 28, 30, 30, 30, 30], [21, 28, 30, 30], [20, 21, 21, 28], [21, 28], [25, 27, 27, 28, 30, 30, 30, 30, 30, 30, 30, 35, 35, 36, 36, 50], [27, 28, 30, 30, 30, 36, 36, 49], [28, 30, 30, 30, 30, 30, 30, 46], [28, 30, 30, 46], [28, 30, 30, 30], [28, 30], [28], [30, 30, 30, 30, 30, 30, 30, 30, 33, 33, 35, 36, 36, 38, 51, 52], [], [30, 30, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 33, 36, 36, 46], [30, 30, 30, 30], [30, 30, 30, 30, 35, 36, 36, 49], [30, 30, 36, 46], [30, 30], [30, 30, 30, 30, 30, 30, 30, 30, 33, 33, 36, 36, 40, 41, 53, 54], [30, 30, 30, 30, 36, 36, 41, 54], [30, 30, 30, 30, 43, 47, 55, 56], [30, 30, 30, 30, 43, 45, 56, 57], [30, 30, 45, 57], [20, 21, 30, 30, 43, 43, 45, 47], [20, 21, 43, 45], [21, 30, 30, 45], [21, 45], [30], [20, 43, 43, 47], [30, 30, 30, 30, 30, 30, 36, 46], [30, 30, 30, 46], [36, 36, 46, 49], [30, 30, 30, 30, 36, 36, 54, 58], [30, 30, 36, 36], [30, 30, 30, 30, 56, 57, 59, 60], [30, 30, 57, 60], [43, 47, 55, 56], [43, 45, 56, 57], [45, 57], [30, 30, 60, 61], [56, 57, 59, 60], [57, 60], [60, 61]]

def VT : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [64, 32, 32, 16, 32, 16, 16, 8, 16, 16, 8, 16, 8, 4, 16, 16, 8, 8, 8, 4, 4, 2, 16, 8, 8, 4, 4, 2, 1, 16, 0, 8, 8, 4, 8, 4, 2, 16, 8, 8, 8, 4, 8, 4, 4, 2, 1, 4, 8, 4, 4, 8, 4, 8, 4, 4, 4, 2, 4, 4, 2, 2], [729, 135, 135, 45, 75, 15, 45, 15, 10, 15, 5, 25, 15, 5, 33, 18, 6, 3, 9, 3, 9, 3, 25, 11, 2, 2, 1, 1, 1, 36, 0, 0, 9, 0, 12, 3, 0, 36, 12, 16, 12, 4, 20, 12, 4, 4, 0, 16, 3, 1, 9, 12, 4, 12, 4, 16, 12, 4, 4, 12, 4, 4], [2024, 165, 184, 46, 112, 14, 56, 14, 8, 32, 8, 64, 32, 8, 12, 16, 4, 4, 16, 4, 16, 4, 20, 3, 1, 1, 1, 1, 1, 31, 0, 0, 0, 0, 4, 0, 0, 32, 8, 56, 32, 8, 56, 28, 7, 7, 0, 49, 0, 0, 1, 8, 0, 32, 8, 56, 32, 8, 8, 32, 8, 8], [3645, 137, 210, 42, 264, 22, 110, 22, 12, 60, 12, 144, 60, 12, 10, 25, 5, 5, 25, 5, 25, 5, 5, 2, 1, 1, 1, 1, 1, 16, 0, 0, 0, 0, 0, 0, 0, 80, 16, 165, 75, 15, 132, 55, 11, 11, 0, 121, 0, 0, 0, 16, 0, 80, 16, 165, 75, 15, 16, 80, 16, 16], [5951, 133, 384, 64, 578, 34, 204, 34, 17, 102, 17, 289, 102, 17, 12, 36, 6, 6, 36, 6, 36, 6, 4, 2, 1, 1, 1, 1, 1, 32, 0, 0, 0, 0, 0, 0, 0, 186, 31, 416, 156, 26, 272, 96, 16, 16, 0, 256, 0, 0, 0, 32, 0, 186, 31, 416, 156, 26, 32, 186, 31, 32], [9919, 197, 686, 98, 1173, 51, 357, 51, 23, 161, 23, 529, 161, 23, 14, 49, 7, 7, 49, 7, 49, 7, 4, 2, 1, 1, 1, 1, 1, 63, 0, 0, 0, 0, 0, 0, 0, 399, 57, 924, 294, 42, 506, 154, 22, 22, 0, 484, 0, 0, 0, 63, 0, 399, 57, 924, 294, 42, 63, 399, 57, 63], [16845, 295, 1192, 149, 2220, 74, 592, 74, 30, 240, 30, 900, 240, 30, 16, 64, 8, 8, 64, 8, 64, 8, 4, 2, 1, 1, 1, 1, 1, 120, 0, 0, 0, 0, 0, 0, 0, 792, 99, 1856, 512, 64, 870, 232, 29, 29, 0, 841, 0, 0, 0, 120, 0, 792, 99, 1856, 512, 64, 120, 792, 99, 120], [28558, 444, 2007, 223, 3952, 104, 936, 104, 38, 342, 38, 1444, 342, 38, 18, 81, 9, 9, 81, 9, 81, 9, 4, 2, 1, 1, 1, 1, 1, 219, 0, 0, 0, 0, 0, 0, 0, 1467, 163, 3441, 837, 93, 1406, 333, 37, 37, 0, 1369, 0, 0, 0, 219, 0, 1467, 163, 3441, 837, 93, 219, 1467, 163, 219], [47721, 667, 3270, 327, 6674, 142, 1420, 142, 47, 470, 47, 2209, 470, 47, 20, 100, 10, 10, 100, 10, 100, 10, 4, 2, 1, 1, 1, 1, 1, 382, 0, 0, 0, 0, 0, 0, 0, 2560, 256, 5980, 1300, 130, 2162, 460, 46, 46, 0, 2116, 0, 0, 0, 382, 0, 2560, 256, 5980, 1300, 130, 382, 2560, 256, 382], [78071, 994, 5159, 469, 10773, 189, 2079, 189, 57, 627, 57, 3249, 627, 57, 22, 121, 11, 11, 121, 11, 121, 11, 4, 2, 1, 1, 1, 1, 1, 638, 0, 0, 0, 0, 0, 0, 0, 4246, 386, 9856, 1936, 176, 3192, 616, 56, 56, 0, 3136, 0, 0, 0, 638, 0, 4246, 386, 9856, 1936, 176, 638, 4246, 386, 638], [124691, 1463, 7896, 658, 16728, 246, 2952, 246, 68, 816, 68, 4624, 816, 68, 24, 144, 12, 12, 144, 12, 144, 12, 4, 2, 1, 1, 1, 1, 1, 1024, 0, 0, 0, 0, 0, 0, 0, 6744, 562, 15544, 2784, 232, 4556, 804, 67, 67, 0, 4489, 0, 0, 0, 1024, 0, 6744, 562, 15544, 2784, 232, 1024, 6744, 562, 1024], [194314, 2121, 11752, 904, 25120, 314, 4082, 314, 80, 1040, 80, 6400, 1040, 80, 26, 169, 13, 13, 169, 13, 169, 13, 4, 2, 1, 1, 1, 1, 1, 1586, 0, 0, 0, 0, 0, 0, 0, 10322, 794, 23621, 3887, 299, 6320, 1027, 79, 79, 0, 6241, 0, 0, 0, 1586, 0, 10322, 794, 23621, 3887, 299, 1586, 10322, 794, 1586]]

def IL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

def AV : List ℕ := [0, 64, 729, 2024, 3645, 5951, 9919, 16845, 28558, 47721, 78071, 124691, 194314, 295659]

def LC : List (ℕ × ℕ) := [(1, 7), (21, 5), (35, 3), (7, 1)]

def RC : List (ℕ × ℕ) := [(7, 6), (35, 4), (21, 2), (1, 0)]

set_option maxRecDepth 100000 in
theorem h1_0 : (List.range' 0 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_1 : (List.range' 16 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_2 : (List.range' 32 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_3 : (List.range' 48 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_4 : (List.range' 64 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_5 : (List.range' 80 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_6 : (List.range' 96 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_7 : (List.range' 112 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_8 : (List.range' 128 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_9 : (List.range' 144 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_10 : (List.range' 160 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_11 : (List.range' 176 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_12 : (List.range' 192 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_13 : (List.range' 208 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_14 : (List.range' 224 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_15 : (List.range' 240 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_16 : (List.range' 256 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_17 : (List.range' 272 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_18 : (List.range' 288 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_19 : (List.range' 304 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_20 : (List.range' 320 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_21 : (List.range' 336 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_22 : (List.range' 352 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_23 : (List.range' 368 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_24 : (List.range' 384 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_25 : (List.range' 400 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_26 : (List.range' 416 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_27 : (List.range' 432 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_28 : (List.range' 448 16).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_29 : (List.range' 464 10).all (c1 6 2 COc true [1,2] RL SI 474) = true := by decide +kernel

theorem h1 : chk1 6 2 COc true [1,2] RL SI 474 = true :=
  chk1_of 6 2 COc true [1,2] RL SI 474 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 464 10 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 448 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 432 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 416 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 400 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 384 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 368 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 352 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 336 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 320 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 304 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 288 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 272 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 256 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 240 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 224 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 208 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 192 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 176 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 160 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 144 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 128 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 112 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 96 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 80 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 64 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 48 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 32 16 (all_split (c1 6 2 COc true [1,2] RL SI 474) 0 16 16 h1_0 h1_1) h1_2) h1_3) h1_4) h1_5) h1_6) h1_7) h1_8) h1_9) h1_10) h1_11) h1_12) h1_13) h1_14) h1_15) h1_16) h1_17) h1_18) h1_19) h1_20) h1_21) h1_22) h1_23) h1_24) h1_25) h1_26) h1_27) h1_28) h1_29)

set_option maxRecDepth 100000 in
theorem h2_0 : (List.range' 0 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_1 : (List.range' 32 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_2 : (List.range' 64 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_3 : (List.range' 96 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_4 : (List.range' 128 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_5 : (List.range' 160 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_6 : (List.range' 192 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_7 : (List.range' 224 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_8 : (List.range' 256 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_9 : (List.range' 288 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_10 : (List.range' 320 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_11 : (List.range' 352 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_12 : (List.range' 384 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_13 : (List.range' 416 32).all (c2 SI BL BS 62) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_14 : (List.range' 448 26).all (c2 SI BL BS 62) = true := by decide +kernel

theorem h2 : chk2 SI BL BS 474 62 = true :=
  chk2_of SI BL BS 474 62 (all_split (c2 SI BL BS 62) 0 448 26 (all_split (c2 SI BL BS 62) 0 416 32 (all_split (c2 SI BL BS 62) 0 384 32 (all_split (c2 SI BL BS 62) 0 352 32 (all_split (c2 SI BL BS 62) 0 320 32 (all_split (c2 SI BL BS 62) 0 288 32 (all_split (c2 SI BL BS 62) 0 256 32 (all_split (c2 SI BL BS 62) 0 224 32 (all_split (c2 SI BL BS 62) 0 192 32 (all_split (c2 SI BL BS 62) 0 160 32 (all_split (c2 SI BL BS 62) 0 128 32 (all_split (c2 SI BL BS 62) 0 96 32 (all_split (c2 SI BL BS 62) 0 64 32 (all_split (c2 SI BL BS 62) 0 32 32 h2_0 h2_1) h2_2) h2_3) h2_4) h2_5) h2_6) h2_7) h2_8) h2_9) h2_10) h2_11) h2_12) h2_13) h2_14)

set_option maxRecDepth 100000 in
theorem hV : chkV BS VT 62 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : chkI VT 62 LC RC 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : chk3 6 2 COc RL 474 IL = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hJ : ∀ p ∈ LC ++ RC, 5 + p.2 ≤ 12 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAV : ∀ N ≤ 12, (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum = gL AV (N + 1) := by decide +kernel

theorem hid (M : ℕ) : Lin LC (Ac 6 2 COc true [1,2]) (5 + M) = Lin RC (Ac 6 2 COc true [1,2]) (5 + M) :=
  A_ident 6 2 COc true [1,2] RL SI BL BS VT 474 62 12 h1 h2 hV LC RC 5 hI hJ IL h3 M

theorem hval (N : ℕ) (hN : N ≤ 12) : a (N + 1) = gL AV (N + 1) := by
  rw [a_eq, A_val 6 2 COc true [1,2] RL SI BL BS VT 474 62 12 h1 h2 hV IL h3 N hN, hAV N hN]

theorem v1 : a 1 = 64 := hval 0 (by decide)

theorem v2 : a 2 = 729 := hval 1 (by decide)

theorem v3 : a 3 = 2024 := hval 2 (by decide)

theorem v4 : a 4 = 3645 := hval 3 (by decide)

theorem v5 : a 5 = 5951 := hval 4 (by decide)

theorem v6 : a 6 = 9919 := hval 5 (by decide)

theorem v7 : a 7 = 16845 := hval 6 (by decide)

theorem v8 : a 8 = 28558 := hval 7 (by decide)

theorem v9 : a 9 = 47721 := hval 8 (by decide)

theorem v10 : a 10 = 78071 := hval 9 (by decide)

theorem v11 : a 11 = 124691 := hval 10 (by decide)

theorem v12 : a 12 = 194314 := hval 11 (by decide)

theorem v13 : a 13 = 295659 := hval 12 (by decide)

set_option maxHeartbeats 4000000 in
theorem recAbstract (f G : ℕ → ℕ) (ha : ∀ n, f (n+1) = G n)
    (hhid : ∀ M, Lin LC G (5 + M) = Lin RC G (5 + M)) (M : ℕ) :
  1 * f (M + 13) + 21 * f (M + 11) + 35 * f (M + 9) + 7 * f (M + 7) =
  7 * f (M + 12) + 35 * f (M + 10) + 21 * f (M + 8) + 1 * f (M + 6) := by
  have hh := hhid M
  simp only [LC, RC, Lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hh
  rw [show M + 6 = (5 + M + 0) + 1 by omega, ha (5 + M + 0), show M + 7 = (5 + M + 1) + 1 by omega, ha (5 + M + 1), show M + 8 = (5 + M + 2) + 1 by omega, ha (5 + M + 2), show M + 9 = (5 + M + 3) + 1 by omega, ha (5 + M + 3), show M + 10 = (5 + M + 4) + 1 by omega, ha (5 + M + 4), show M + 11 = (5 + M + 5) + 1 by omega, ha (5 + M + 5), show M + 12 = (5 + M + 6) + 1 by omega, ha (5 + M + 6), show M + 13 = (5 + M + 7) + 1 by omega, ha (5 + M + 7)]
  simp only [Nat.add_zero] at hh ⊢
  omega

theorem recA (M : ℕ) :
  1 * a (M + 13) + 21 * a (M + 11) + 35 * a (M + 9) + 7 * a (M + 7) =
  7 * a (M + 12) + 35 * a (M + 10) + 21 * a (M + 8) + 1 * a (M + 6) :=
  recAbstract a (Ac 6 2 COc true [1,2]) a_eq hid M

theorem recurrence (n : ℕ) (hn : 11 < n) : (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 21 * (a (n - 2) : ℤ) + 35 * (a (n - 3) : ℤ) - 35 * (a (n - 4) : ℤ) + 21 * (a (n - 5) : ℤ) - 7 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  by_cases hb : 13 ≤ n
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 13 := ⟨n - 13, by omega⟩
    have hh := recA M
    simp only [show M + 13 - 1 = M + 12 by omega, show M + 13 - 2 = M + 11 by omega, show M + 13 - 3 = M + 10 by omega, show M + 13 - 4 = M + 9 by omega, show M + 13 - 5 = M + 8 by omega, show M + 13 - 6 = M + 7 by omega, show M + 13 - 7 = M + 6 by omega]
    omega
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]

theorem recQ (n : ℕ) (hn : 11 < n) : (a n : ℚ) = 7 * (a (n - 1) : ℚ) - 21 * (a (n - 2) : ℚ) + 35 * (a (n - 3) : ℚ) - 35 * (a (n - 4) : ℚ) + 21 * (a (n - 5) : ℚ) - 7 * (a (n - 6) : ℚ) + (a (n - 7) : ℚ) := by
  exact_mod_cast recurrence n hn

theorem gf : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 7 = 64 + 281 * X - 1735 * X ^ 2 + 2546 * X ^ 3 - 335 * X ^ 4 - 1862 * X ^ 5 + 787 * X ^ 6 + 767 * X ^ 7 - 426 * X ^ 8 - 148 * X ^ 9 + 93 * X ^ 10 := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a (n + 1) : ℚ)) with hF
  have hm : F * (1 - X) ^ 7 = F - C (7 : ℚ) * (X ^ 1 * F) + C (21 : ℚ) * (X ^ 2 * F) - C (35 : ℚ) * (X ^ 3 * F) + C (35 : ℚ) * (X ^ 4 * F) - C (21 : ℚ) * (X ^ 5 * F) + C (7 : ℚ) * (X ^ 6 * F) - (X ^ 7 * F) := by
    (try simp only [map_ofNat]); ring
  have hp : (64 + 281 * X - 1735 * X ^ 2 + 2546 * X ^ 3 - 335 * X ^ 4 - 1862 * X ^ 5 + 787 * X ^ 6 + 767 * X ^ 7 - 426 * X ^ 8 - 148 * X ^ 9 + 93 * X ^ 10 : PowerSeries ℚ) = C (64 : ℚ) + C (281 : ℚ) * X ^ 1 - C (1735 : ℚ) * X ^ 2 + C (2546 : ℚ) * X ^ 3 - C (335 : ℚ) * X ^ 4 - C (1862 : ℚ) * X ^ 5 + C (787 : ℚ) * X ^ 6 + C (767 : ℚ) * X ^ 7 - C (426 : ℚ) * X ^ 8 - C (148 : ℚ) * X ^ 9 + C (93 : ℚ) * X ^ 10 := by
    (try simp only [map_ofNat]); ring
  rw [hm, hp]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow, hF, coeff_mk]
  by_cases hn : n < 11
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero, mul_one]
    have hr := recQ (n+1) (by omega)
    simp only [show n + 1 - 1 = (n - 1) + 1 by omega, show n + 1 - 2 = (n - 2) + 1 by omega, show n + 1 - 3 = (n - 3) + 1 by omega, show n + 1 - 4 = (n - 4) + 1 by omega, show n + 1 - 5 = (n - 5) + 1 by omega, show n + 1 - 6 = (n - 6) + 1 by omega, show n + 1 - 7 = (n - 7) + 1 by omega] at hr
    linarith

end SixRows

theorem OMA.solution : type_of% @OMA.S_oeis_a223953.main :=
  ⟨SixRows.gf, SixRows.recurrence⟩
