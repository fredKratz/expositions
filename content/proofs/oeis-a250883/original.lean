import OMAStatements.S_oeis_a250883

/-!
Proof of Barker's conjectures for A250883 (7 X (n+1) arrays with entries 0..3, nondecreasing
x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction).

Walks. For a relation `Q` on a finite type, `wk883 Q m s` counts the walks with `m` steps that
start at `s`, by the recursion `wk883 Q (m + 1) s = Sum_{t, Q s t} wk883 Q m t`; the number of
all walks with `m` steps is `Sum_s wk883 Q m s` (`walk_sum883`, `walk_total883`).

Columns. Reading an array column by column, it is valid iff each pair of neighbouring columns
`s`, `t` satisfies `RC883 s t` (`isValid_iff_col883`), so `a n = Sum_s wk883 RC883 n s`
(`a_col883`). With `d = t - s`, condition (a) says that `d` is nondecreasing down the rows and
condition (b) gives `d 0 + d 1 ≥ 0`; if the bottom entry does not increase, `d 6 ≤ 0` forces
`d = 0`. Hence a column `t ≠ s` that can follow `s` has a strictly larger bottom entry
(`RC_lt883`), and the bottom entry (0..3) can rise at most three times. With `b883 s`, `c883 s`,
`e883 s` the numbers of chains of one, two and three such steps from `s`, induction and Pascal's
rule give `wk883 RC883 m s = 1 + m b883 s + C(m,2) c883 s + C(m,3) e883 s` (`wk883_closed`), and
summing over the 4^7 columns `a n = 16384 + n B + C(n,2) C + C(n,3) E` (`a_formula883`).

Rows. Reading the array row by row, it is a walk of 6 steps between rows (`isValid_iff_row883`),
so `a 1`, `a 2`, `a 3` are walk counts over rows of 2, 3 and 4 entries. Rows are coded in base 4
(`dec883`); the row relation becomes the Boolean test `okN883` on codes (`RR_iff_okN883`). The
kernel checks the lists of successors of every code (`adj1_883`, ...), and stage tables of walk
counts (`tab1_step883`, ...), which give `a 1 = 155080`, `a 2 = 553736` and `a 3 = 1350002`
(`a_eq_table883`). The three linear equations give `B = 138696`, `C = 259960`, `E = 137650`
(`solve883`), hence Hardin's cubic `a n = (68825/3) n^3 + 61155 n^2 + (163798/3) n + 16384` for
all `n` (`a_closed883`). The recurrence follows by substitution and the generating function by
comparing coefficients.
-/


namespace OMA.Helpers

open OMA.S_oeis_a250883 Finset

section Walk

variable {α : Type*}

/-- `f` is a walk for `Q`: consecutive entries are related. -/
def IsWalk883 (Q : α → α → Prop) {m : ℕ} (f : Fin (m + 1) → α) : Prop :=
  ∀ j : Fin m, Q (f j.castSucc) (f j.succ)

instance (Q : α → α → Prop) [DecidableRel Q] {m : ℕ} (f : Fin (m + 1) → α) :
    Decidable (IsWalk883 Q f) := by
  unfold IsWalk883
  infer_instance

theorem isWalk883_cons (Q : α → α → Prop) {m : ℕ} (x : α) (g : Fin (m + 1) → α) :
    IsWalk883 Q (Fin.cons x g : Fin (m + 2) → α) ↔ Q x (g 0) ∧ IsWalk883 Q g := by
  unfold IsWalk883
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]

variable [Fintype α] [DecidableEq α]

/-- The number of walks with `m` steps for the relation `Q` that start at `s`. -/
def wk883 (Q : α → α → Prop) [DecidableRel Q] : ℕ → α → ℕ
  | 0, _ => 1
  | m + 1, s => ∑ t, if Q s t then wk883 Q m t else 0

/-- Fibre decomposition of a count along a map `φ`. -/
theorem sum_fiber883 {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ] (φ : β → γ)
    (P : γ → Prop) [DecidablePred P] (W : β → Prop) [DecidablePred W] :
    (∑ b, if P (φ b) ∧ W b then 1 else 0 : ℕ) =
      ∑ c, if P c then ∑ b, (if W b ∧ φ b = c then 1 else 0) else 0 := by
  have h : ∀ b, (if P (φ b) ∧ W b then 1 else 0 : ℕ) =
      ∑ c, if P c then (if W b ∧ φ b = c then 1 else 0) else 0 := by
    intro b
    rw [Finset.sum_eq_single (φ b)]
    · by_cases hP : P (φ b) <;> by_cases hW : W b <;> simp [hP, hW]
    · intro c _ hc
      have : φ b ≠ c := fun h => hc h.symm
      simp [this]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hP : P c
  · simp only [hP, if_true]
  · simp only [hP, if_false, Finset.sum_const_zero]

theorem walk_sum883 (Q : α → α → Prop) [DecidableRel Q] (m : ℕ) (s : α) :
    (∑ f : Fin (m + 1) → α, if IsWalk883 Q f ∧ f 0 = s then 1 else 0) = wk883 Q m s := by
  induction m generalizing s with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ (fun x => if x = s then 1 else 0)]
    · simp [wk883]
    · intro f
      exact if_congr ⟨fun h => h.2, fun h => ⟨fun j => j.elim0, h⟩⟩ rfl rfl
  | succ m ih =>
    rw [Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _
      (fun p => if (Q p.1 (p.2 0) ∧ IsWalk883 Q p.2) ∧ p.1 = s then 1 else 0)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · simp only [and_true]
        rw [sum_fiber883 (fun g : Fin (m + 1) → α => g 0) (Q s) (IsWalk883 Q), wk883]
        exact Finset.sum_congr rfl fun t _ => by rw [ih]
      · intro x _ hx
        exact Finset.sum_eq_zero fun g _ => if_neg (fun h => hx h.2)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro f
      have hf : IsWalk883 Q f ↔ Q (f 0) (Fin.tail f 0) ∧ IsWalk883 Q (Fin.tail f) := by
        have := isWalk883_cons Q (f 0) (Fin.tail f)
        rwa [Fin.cons_self_tail] at this
      exact if_congr (and_congr hf Iff.rfl) rfl rfl

theorem walk_total883 (Q : α → α → Prop) [DecidableRel Q] (m : ℕ) :
    (∑ f : Fin (m + 1) → α, if IsWalk883 Q f then 1 else 0) = ∑ s, wk883 Q m s := by
  have h := sum_fiber883 (fun f : Fin (m + 1) → α => f 0) (fun _ => True) (IsWalk883 Q)
  rw [← Finset.sum_congr rfl fun s _ => walk_sum883 Q m s]
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun f _ => if_congr (by simp) rfl rfl
  · exact Finset.sum_congr rfl fun s _ => if_pos trivial

end Walk

/-! ### Columns -/

/-- A column of an array (its 7 entries, top to bottom). -/
abbrev Col883 := Fin 7 → Fin 4

/-- Neighbouring columns `s` (column j) and `t` (column j+1) satisfy both conditions. -/
def RC883 (s t : Col883) : Prop :=
  (∀ i : Fin 6, ((t i.castSucc : ℕ) : ℤ) - (s i.castSucc : ℕ) ≤
      ((t i.succ : ℕ) : ℤ) - (s i.succ : ℕ)) ∧
    (∀ i : Fin 6, ((s i.castSucc : ℕ) : ℤ) + (s i.succ : ℕ) ≤
      ((t i.castSucc : ℕ) : ℤ) + (t i.succ : ℕ))

instance : DecidableRel RC883 := fun s t => by
  unfold RC883
  infer_instance

instance (n : ℕ) : DecidablePred (IsValid n) := fun x => by
  unfold IsValid
  infer_instance

theorem isValid_iff_col883 (n : ℕ) (x : Fin 7 → Fin (n + 1) → Fin 4) :
    IsValid n x ↔ IsWalk883 RC883 (Equiv.piComm (fun _ _ => Fin 4) x) := by
  unfold IsValid IsWalk883 RC883
  exact ⟨fun ⟨h1, h2⟩ j => ⟨fun i => h1 i j, fun i => h2 i j⟩,
    fun h => ⟨fun i j => (h j).1 i, fun i j => (h j).2 i⟩⟩

theorem a_eq_sum883 (n : ℕ) :
    a n = ∑ x : Fin 7 → Fin (n + 1) → Fin 4, if IsValid n x then 1 else 0 := by
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem a_col883 (n : ℕ) : a n = ∑ s, wk883 RC883 n s := by
  rw [a_eq_sum883, ← walk_total883 RC883 n]
  exact Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin 7) (_ : Fin (n + 1)) => Fin 4)) _ _
    (fun x => if_congr (isValid_iff_col883 n x) rfl rfl)

theorem RC_refl883 (s : Col883) : RC883 s s :=
  ⟨fun i => by omega, fun i => le_refl _⟩

theorem RC_lt883 {s t : Col883} (h : RC883 s t) (hne : t ≠ s) : (s 6 : ℕ) < t 6 := by
  by_contra hlt
  have hle := not_lt.mp hlt
  apply hne
  obtain ⟨h1, h2⟩ := h
  have a0 : ((t 0 : ℕ) : ℤ) - (s 0 : ℕ) ≤ ((t 1 : ℕ) : ℤ) - (s 1 : ℕ) := h1 0
  have a1 : ((t 1 : ℕ) : ℤ) - (s 1 : ℕ) ≤ ((t 2 : ℕ) : ℤ) - (s 2 : ℕ) := h1 1
  have a2 : ((t 2 : ℕ) : ℤ) - (s 2 : ℕ) ≤ ((t 3 : ℕ) : ℤ) - (s 3 : ℕ) := h1 2
  have a3 : ((t 3 : ℕ) : ℤ) - (s 3 : ℕ) ≤ ((t 4 : ℕ) : ℤ) - (s 4 : ℕ) := h1 3
  have a4 : ((t 4 : ℕ) : ℤ) - (s 4 : ℕ) ≤ ((t 5 : ℕ) : ℤ) - (s 5 : ℕ) := h1 4
  have a5 : ((t 5 : ℕ) : ℤ) - (s 5 : ℕ) ≤ ((t 6 : ℕ) : ℤ) - (s 6 : ℕ) := h1 5
  have b0 : ((s 0 : ℕ) : ℤ) + (s 1 : ℕ) ≤ ((t 0 : ℕ) : ℤ) + (t 1 : ℕ) := h2 0
  have e0 : (t 0 : ℕ) = s 0 := by omega
  have e1 : (t 1 : ℕ) = s 1 := by omega
  have e2 : (t 2 : ℕ) = s 2 := by omega
  have e3 : (t 3 : ℕ) = s 3 := by omega
  have e4 : (t 4 : ℕ) = s 4 := by omega
  have e5 : (t 5 : ℕ) = s 5 := by omega
  have e6 : (t 6 : ℕ) = s 6 := by omega
  funext i
  fin_cases i
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3
  · exact Fin.ext e4
  · exact Fin.ext e5
  · exact Fin.ext e6

/-- The number of columns that can follow `s` and differ from it. -/
def b883 (s : Col883) : ℕ := ∑ t, if RC883 s t ∧ t ≠ s then 1 else 0

/-- The number of two-step chains of distinct neighbours starting at `s`. -/
def c883 (s : Col883) : ℕ := ∑ t, if RC883 s t ∧ t ≠ s then b883 t else 0

/-- The number of three-step chains of distinct neighbours starting at `s`. -/
def e883 (s : Col883) : ℕ := ∑ t, if RC883 s t ∧ t ≠ s then c883 t else 0

theorem b883_eq_zero {s : Col883} (hs : (s 6 : ℕ) = 3) : b883 s = 0 := by
  unfold b883
  refine Finset.sum_eq_zero fun t _ => if_neg ?_
  rintro ⟨h, hne⟩
  have h1 := RC_lt883 h hne
  have h2 := (t 6).isLt
  omega

theorem c883_eq_zero {s : Col883} (hs : 2 ≤ (s 6 : ℕ)) : c883 s = 0 := by
  unfold c883
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with h
  · apply b883_eq_zero
    have h1 := RC_lt883 h.1 h.2
    have h2 := (t 6).isLt
    omega
  · rfl

theorem e883_eq_zero {s : Col883} (hs : 1 ≤ (s 6 : ℕ)) : e883 s = 0 := by
  unfold e883
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with h
  · apply c883_eq_zero
    have := RC_lt883 h.1 h.2
    omega
  · rfl

theorem wk883_closed (m : ℕ) (s : Col883) :
    wk883 RC883 m s = 1 + m * b883 s + m.choose 2 * c883 s + m.choose 3 * e883 s := by
  induction m generalizing s with
  | zero => simp [wk883]
  | succ m ih =>
    have split : ∀ t, (if RC883 s t then wk883 RC883 m t else 0) =
        (if t = s then wk883 RC883 m s else 0) +
          ((if RC883 s t ∧ t ≠ s then 1 else 0) + m * (if RC883 s t ∧ t ≠ s then b883 t else 0) +
            m.choose 2 * (if RC883 s t ∧ t ≠ s then c883 t else 0) +
            m.choose 3 * (if RC883 s t ∧ t ≠ s then e883 t else 0)) := by
      intro t
      by_cases hts : t = s
      · subst hts
        simp [RC_refl883]
      · by_cases h : RC883 s t
        · simp [h, hts, ih]
        · simp [h, hts]
    have he : ∀ t, (if RC883 s t ∧ t ≠ s then e883 t else 0) = 0 := by
      intro t
      split_ifs with h
      · apply e883_eq_zero
        have := RC_lt883 h.1 h.2
        omega
      · rfl
    have hsum : (∑ t, if RC883 s t then wk883 RC883 m t else 0) =
        wk883 RC883 m s + (b883 s + m * c883 s + m.choose 2 * e883 s) := by
      rw [Finset.sum_congr rfl (fun t _ => split t), Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_congr rfl (fun t _ => he t), Finset.sum_const_zero, mul_zero, add_zero]
      rfl
    have p2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    have p3 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
    rw [wk883, hsum, ih, p2, p3, Nat.choose_one_right]
    ring

/-- Sum over all columns of `b883`. -/
def Bsum883 : ℕ := ∑ s : Col883, b883 s

/-- Sum over all columns of `c883`. -/
def Csum883 : ℕ := ∑ s : Col883, c883 s

/-- Sum over all columns of `e883`. -/
def Esum883 : ℕ := ∑ s : Col883, e883 s

theorem a_formula883 (n : ℕ) :
    a n = 16384 + n * Bsum883 + n.choose 2 * Csum883 + n.choose 3 * Esum883 := by
  rw [a_col883]
  simp only [wk883_closed, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Bsum883, Csum883, Esum883]

/-! ### Rows -/

/-- Neighbouring rows `r` (row i) and `r'` (row i+1) of an array with `k + 1` columns satisfy
both conditions. -/
def RR883 (k : ℕ) (r r' : Fin (k + 1) → Fin 4) : Prop :=
  (∀ j : Fin k, ((r j.succ : ℕ) : ℤ) - (r j.castSucc : ℕ) ≤
      ((r' j.succ : ℕ) : ℤ) - (r' j.castSucc : ℕ)) ∧
    (∀ j : Fin k, ((r j.castSucc : ℕ) : ℤ) + (r' j.castSucc : ℕ) ≤
      ((r j.succ : ℕ) : ℤ) + (r' j.succ : ℕ))

instance (k : ℕ) : DecidableRel (RR883 k) := fun r r' => by
  unfold RR883
  infer_instance

theorem isValid_iff_row883 (k : ℕ) (x : Fin 7 → Fin (k + 1) → Fin 4) :
    IsValid k x ↔ IsWalk883 (RR883 k) x := by
  unfold IsValid IsWalk883 RR883
  exact ⟨fun ⟨h1, h2⟩ i => ⟨fun j => h1 i j, fun j => h2 i j⟩,
    fun h => ⟨fun i j => (h i).1 j, fun i j => (h i).2 j⟩⟩

theorem a_row883 (k : ℕ) : a k = ∑ r, wk883 (RR883 k) 6 r := by
  rw [a_eq_sum883, ← walk_total883 (RR883 k) 6]
  exact Finset.sum_congr rfl fun x _ => if_congr (isValid_iff_row883 k x) rfl rfl

/-- Decoding of base-4 codes: entry `j` of the row with code `u` is digit `j` of `u`. -/
def dec883 (k : ℕ) (u : Fin (4 ^ (k + 1))) : Fin (k + 1) → Fin 4 :=
  fun j => ⟨u.val / 4 ^ j.val % 4, Nat.mod_lt _ (by norm_num)⟩

theorem dec883_eq (k : ℕ) : dec883 k = finFunctionFinEquiv.symm := by
  funext u j
  apply Fin.ext
  simp [dec883, finFunctionFinEquiv]

theorem dec883_bij (k : ℕ) : Function.Bijective (dec883 k) := by
  rw [dec883_eq]
  exact finFunctionFinEquiv.symm.bijective

theorem sum_dec883 (k : ℕ) (F : (Fin (k + 1) → Fin 4) → ℕ) :
    ∑ r, F r = ∑ u, F (dec883 k u) :=
  (Fintype.sum_bijective (dec883 k) (dec883_bij k) _ _ (fun _ => rfl)).symm

theorem wk_dec_table883 (k : ℕ) (T : ℕ → Fin (4 ^ (k + 1)) → ℕ) (M : ℕ)
    (h0 : ∀ u, T 0 u = 1)
    (hs : ∀ m < M, ∀ u,
      (∑ v, if RR883 k (dec883 k u) (dec883 k v) then T m v else 0) = T (m + 1) u) :
    ∀ m ≤ M, ∀ u, wk883 (RR883 k) m (dec883 k u) = T m u := by
  intro m
  induction m with
  | zero =>
    intro _ u
    rw [h0]
    rfl
  | succ m ih =>
    intro hm u
    rw [wk883, sum_dec883, ← hs m (by omega) u]
    exact Finset.sum_congr rfl fun v _ => by rw [ih (by omega) v]

/-! ### The row relation on codes, checked by the kernel -/

/-- Both tests on two neighbouring entries of two neighbouring rows:
`p = r j`, `q = r (j+1)` (row i) and `x = r' j`, `y = r' (j+1)` (row i+1). -/
def blkN883 (p q x y : ℕ) : Bool := Nat.ble (q + x) (y + p) && Nat.ble (p + x) (q + y)

theorem blkN_iff883 (p q x y : ℕ) :
    (((q : ℤ) - p ≤ (y : ℤ) - x) ∧ ((p : ℤ) + x ≤ (q : ℤ) + y)) ↔ blkN883 p q x y = true := by
  simp only [blkN883, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- All tests for two neighbouring rows with base-4 codes `u` and `v` (digit `j` is entry `j`),
over `k` pairs of neighbouring entries. -/
def okN883 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, u, v => blkN883 (u % 4) (u / 4 % 4) (v % 4) (v / 4 % 4) && okN883 k (u / 4) (v / 4)

theorem div4_883 (u j : ℕ) : u / 4 / 4 ^ j = u / 4 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

theorem okN_iff883 : ∀ (k u v : ℕ), okN883 k u v = true ↔
    ∀ j < k, blkN883 (u / 4 ^ j % 4) (u / 4 ^ (j + 1) % 4) (v / 4 ^ j % 4)
      (v / 4 ^ (j + 1) % 4) = true
  | 0, u, v => by simp [okN883]
  | k + 1, u, v => by
    rw [okN883, Bool.and_eq_true, okN_iff883 k (u / 4) (v / 4)]
    simp only [div4_883]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · exact h j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

theorem RR_iff_okN883 (k : ℕ) (u v : Fin (4 ^ (k + 1))) :
    RR883 k (dec883 k u) (dec883 k v) ↔ okN883 k u v = true := by
  rw [okN_iff883]
  unfold RR883 dec883
  simp only [Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    exact (blkN_iff883 _ _ _ _).1 ⟨h1 ⟨j, hj⟩, h2 ⟨j, hj⟩⟩
  · intro h
    exact ⟨fun j => ((blkN_iff883 _ _ _ _).2 (h j j.isLt)).1,
      fun j => ((blkN_iff883 _ _ _ _).2 (h j j.isLt)).2⟩

theorem sum_filter_list883 (c : ℕ → Bool) (f : ℕ → ℕ) : ∀ N : ℕ,
    (∑ v ∈ Finset.range N, if c v = true then f v else 0) =
      (((List.range N).filter c).map f).sum
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_filter_list883 c f N, List.range_succ, List.filter_append,
      List.map_append, List.sum_append]
    congr 1
    by_cases h : c N = true
    · simp [h]
    · simp [h]


/-- `a k` from a table `T` of walk counts (stage `m`, row code `u`) and successor lists `A`,
given the finite checks `hadj`, `h0`, `hs`. -/
theorem a_eq_table883 (k : ℕ) (T : ℕ → ℕ → ℕ) (A : ℕ → List ℕ)
    (hadj : ∀ u < 4 ^ (k + 1), (List.range (4 ^ (k + 1))).filter (okN883 k u) = A u)
    (h0 : ∀ u < 4 ^ (k + 1), T 0 u = 1)
    (hs : ∀ m < 6, ∀ u < 4 ^ (k + 1), ((A u).map (T m)).sum = T (m + 1) u) :
    a k = ((List.range (4 ^ (k + 1))).map (T 6)).sum := by
  have hstep : ∀ m < 6, ∀ u : Fin (4 ^ (k + 1)),
      (∑ v, if RR883 k (dec883 k u) (dec883 k v) then T m v.val else 0) = T (m + 1) u.val := by
    intro m hm u
    rw [← hs m hm u u.isLt, ← hadj u u.isLt, ← sum_filter_list883,
      ← Fin.sum_univ_eq_sum_range (fun v => if okN883 k u v = true then T m v else 0)]
    exact Finset.sum_congr rfl fun v _ => if_congr (RR_iff_okN883 k u v) rfl rfl
  have key := wk_dec_table883 k (fun m u => T m u.val) 6 (fun u => h0 u u.isLt) hstep 6 le_rfl
  rw [a_row883, sum_dec883, Finset.sum_congr rfl (fun u _ => key u),
    Fin.sum_univ_eq_sum_range (T 6)]
  have := sum_filter_list883 (fun _ => true) (T 6) (4 ^ (k + 1))
  simpa using this

/-! ### Tables -/

/-- Adjacency lists for rows of 2 entries: entry `u` lists the codes `v < 16` with
`okN883 1 u v`, in increasing order. -/
def ADJ1_883 : List (List ℕ) :=
  [[0, 4, 5, 8, 9, 10, 12, 13, 14, 15], [4, 8, 9, 12, 13, 14], [8, 12, 13], [12],
   [4, 8, 9, 12, 13, 14], [0, 4, 5, 8, 9, 10, 12, 13, 14, 15], [4, 8, 9, 12, 13, 14],
   [8, 12, 13], [8, 12, 13], [4, 8, 9, 12, 13, 14], [0, 4, 5, 8, 9, 10, 12, 13, 14, 15],
   [4, 8, 9, 12, 13, 14], [12], [8, 12, 13], [4, 8, 9, 12, 13, 14],
   [0, 4, 5, 8, 9, 10, 12, 13, 14, 15]]

/-- Walk counts for rows of 2 entries (codes `0..15`), stages `0..6`. -/
def TAB1_883 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [10, 6, 3, 1, 6, 10, 6, 3, 3, 6, 10, 6, 1, 3, 6, 10],
   [65, 25, 7, 1, 25, 65, 25, 7, 7, 25, 65, 25, 1, 7, 25, 65],
   [350, 90, 15, 1, 90, 350, 90, 15, 15, 90, 350, 90, 1, 15, 90, 350],
   [1701, 301, 31, 1, 301, 1701, 301, 31, 31, 301, 1701, 301, 1, 31, 301, 1701],
   [7770, 966, 63, 1, 966, 7770, 966, 63, 63, 966, 7770, 966, 1, 63, 966, 7770],
   [34105, 3025, 127, 1, 3025, 34105, 3025, 127, 127, 3025, 34105, 3025, 1, 127, 3025, 34105]]

/-- Adjacency lists for rows of 3 entries: entry `u` lists the codes `v < 64` with
`okN883 2 u v`, in increasing order. -/
def ADJ2_883 : List (List ℕ) :=
  [[0, 16, 20, 21, 32, 36, 37, 40, 41, 42, 48, 52, 53, 56, 57, 58, 60, 61, 62, 63],
   [20, 36, 40, 41, 52, 56, 57, 60, 61, 62], [40, 56, 60, 61], [60], [36, 52, 56, 57],
   [16, 32, 36, 37, 48, 52, 53, 56, 57, 58], [36, 52, 56, 57], [56], [], [52], [32, 48, 52, 53],
   [52], [], [], [], [48], [16, 32, 36, 37, 48, 52, 53, 56, 57, 58], [36, 52, 56, 57], [56], [],
   [20, 36, 40, 41, 52, 56, 57, 60, 61, 62],
   [0, 16, 20, 21, 32, 36, 37, 40, 41, 42, 48, 52, 53, 56, 57, 58, 60, 61, 62, 63],
   [20, 36, 40, 41, 52, 56, 57, 60, 61, 62], [40, 56, 60, 61], [56], [36, 52, 56, 57],
   [16, 32, 36, 37, 48, 52, 53, 56, 57, 58], [36, 52, 56, 57], [], [], [52], [32, 48, 52, 53],
   [32, 48, 52, 53], [52], [], [], [36, 52, 56, 57], [16, 32, 36, 37, 48, 52, 53, 56, 57, 58],
   [36, 52, 56, 57], [56], [40, 56, 60, 61], [20, 36, 40, 41, 52, 56, 57, 60, 61, 62],
   [0, 16, 20, 21, 32, 36, 37, 40, 41, 42, 48, 52, 53, 56, 57, 58, 60, 61, 62, 63],
   [20, 36, 40, 41, 52, 56, 57, 60, 61, 62], [], [56], [36, 52, 56, 57],
   [16, 32, 36, 37, 48, 52, 53, 56, 57, 58], [48], [], [], [], [52], [32, 48, 52, 53], [52], [],
   [56], [36, 52, 56, 57], [16, 32, 36, 37, 48, 52, 53, 56, 57, 58], [36, 52, 56, 57], [60],
   [40, 56, 60, 61], [20, 36, 40, 41, 52, 56, 57, 60, 61, 62],
   [0, 16, 20, 21, 32, 36, 37, 40, 41, 42, 48, 52, 53, 56, 57, 58, 60, 61, 62, 63]]

/-- Walk counts for rows of 3 entries (codes `0..63`), stages `0..6`. -/
def TAB2_883 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1],
   [20, 10, 4, 1, 4, 10, 4, 1, 0, 1, 4, 1, 0, 0, 0, 1, 10, 4, 1, 0, 10, 20, 10, 4, 1, 4, 10, 4,
    0, 0, 1, 4, 4, 1, 0, 0, 4, 10, 4, 1, 4, 10, 20, 10, 0, 1, 4, 10, 1, 0, 0, 0, 1, 4, 1, 0, 1,
    4, 10, 4, 1, 4, 10, 20],
   [168, 49, 10, 1, 10, 49, 10, 1, 0, 1, 10, 1, 0, 0, 0, 1, 49, 10, 1, 0, 49, 168, 49, 10, 1, 10,
    49, 10, 0, 0, 1, 10, 10, 1, 0, 0, 10, 49, 10, 1, 10, 49, 168, 49, 0, 1, 10, 49, 1, 0, 0, 0,
    1, 10, 1, 0, 1, 10, 49, 10, 1, 10, 49, 168],
   [1030, 190, 22, 1, 22, 190, 22, 1, 0, 1, 22, 1, 0, 0, 0, 1, 190, 22, 1, 0, 190, 1030, 190, 22,
    1, 22, 190, 22, 0, 0, 1, 22, 22, 1, 0, 0, 22, 190, 22, 1, 22, 190, 1030, 190, 0, 1, 22, 190,
    1, 0, 0, 0, 1, 22, 1, 0, 1, 22, 190, 22, 1, 22, 190, 1030],
   [5396, 661, 46, 1, 46, 661, 46, 1, 0, 1, 46, 1, 0, 0, 0, 1, 661, 46, 1, 0, 661, 5396, 661, 46,
    1, 46, 661, 46, 0, 0, 1, 46, 46, 1, 0, 0, 46, 661, 46, 1, 46, 661, 5396, 661, 0, 1, 46, 661,
    1, 0, 0, 0, 1, 46, 1, 0, 1, 46, 661, 46, 1, 46, 661, 5396],
   [25830, 2170, 94, 1, 94, 2170, 94, 1, 0, 1, 94, 1, 0, 0, 0, 1, 2170, 94, 1, 0, 2170, 25830,
    2170, 94, 1, 94, 2170, 94, 0, 0, 1, 94, 94, 1, 0, 0, 94, 2170, 94, 1, 94, 2170, 25830, 2170,
    0, 1, 94, 2170, 1, 0, 0, 0, 1, 94, 1, 0, 1, 94, 2170, 94, 1, 94, 2170, 25830],
   [116908, 6889, 190, 1, 190, 6889, 190, 1, 0, 1, 190, 1, 0, 0, 0, 1, 6889, 190, 1, 0, 6889,
    116908, 6889, 190, 1, 190, 6889, 190, 0, 0, 1, 190, 190, 1, 0, 0, 190, 6889, 190, 1, 190,
    6889, 116908, 6889, 0, 1, 190, 6889, 1, 0, 0, 0, 1, 190, 1, 0, 1, 190, 6889, 190, 1, 190,
    6889, 116908]]

/-- Adjacency lists for rows of 4 entries in chunks of 16: entry `u % 16` of chunk `u / 16`
lists the codes `v < 256` with `okN883 3 u v`, in increasing order. -/
def ADJC3_883 : List (List (List ℕ)) :=
  [[
    [0, 64, 80, 84, 85, 128, 144, 148, 149, 160, 164, 165, 168, 169, 170, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234, 240, 244, 245, 248, 249, 250, 252, 253, 254, 255],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254],
    [168, 232, 248, 252, 253], [252], [164, 228, 244, 248, 249],
    [80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250],
    [164, 228, 244, 248, 249], [248], [], [244], [160, 224, 240, 244, 245], [244], [], [], [],
    [240]],
   [[144, 208, 224, 228, 229], [228], [], [], [148, 212, 228, 232, 233],
    [64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234],
    [148, 212, 228, 232, 233], [232], [], [228], [144, 208, 224, 228, 229], [228], [], [], [],
    [224]],
   [[], [], [], [], [], [208], [], [], [], [212], [128, 192, 208, 212, 213], [212], [], [], [],
    [208]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [192]],
   [[64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234],
    [148, 212, 228, 232, 233], [232], [], [228], [144, 208, 224, 228, 229], [228], [], [], [],
    [224], [], [], [], [], []],
   [[80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250],
    [164, 228, 244, 248, 249], [248], [],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254],
    [0, 64, 80, 84, 85, 128, 144, 148, 149, 160, 164, 165, 168, 169, 170, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234, 240, 244, 245, 248, 249, 250, 252, 253, 254, 255],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254],
    [168, 232, 248, 252, 253], [248], [164, 228, 244, 248, 249],
    [80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250],
    [164, 228, 244, 248, 249], [], [], [244], [160, 224, 240, 244, 245]],
   [[224], [], [], [], [228], [144, 208, 224, 228, 229], [228], [], [232],
    [148, 212, 228, 232, 233],
    [64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234],
    [148, 212, 228, 232, 233], [], [], [228], [144, 208, 224, 228, 229]],
   [[], [], [], [], [], [], [], [], [], [], [208], [], [], [], [212], [128, 192, 208, 212, 213]],
   [[128, 192, 208, 212, 213], [212], [], [], [], [208], [], [], [], [], [], [], [], [], [], []],
   [[144, 208, 224, 228, 229], [228], [], [], [148, 212, 228, 232, 233],
    [64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234],
    [148, 212, 228, 232, 233], [232], [], [228], [144, 208, 224, 228, 229], [228], [], [], [],
    [224]],
   [[160, 224, 240, 244, 245], [244], [], [], [164, 228, 244, 248, 249],
    [80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250],
    [164, 228, 244, 248, 249], [248], [168, 232, 248, 252, 253],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254],
    [0, 64, 80, 84, 85, 128, 144, 148, 149, 160, 164, 165, 168, 169, 170, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234, 240, 244, 245, 248, 249, 250, 252, 253, 254, 255],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254], [], [248],
    [164, 228, 244, 248, 249],
    [80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250]],
   [[], [], [], [], [], [224], [], [], [], [228], [144, 208, 224, 228, 229], [228], [], [232],
    [148, 212, 228, 232, 233],
    [64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234]],
   [[192], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
   [[208], [], [], [], [212], [128, 192, 208, 212, 213], [212], [], [], [], [208], [], [], [],
    [], []],
   [[224], [], [], [], [228], [144, 208, 224, 228, 229], [228], [], [232],
    [148, 212, 228, 232, 233],
    [64, 128, 144, 148, 149, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234],
    [148, 212, 228, 232, 233], [], [], [228], [144, 208, 224, 228, 229]],
   [[240], [], [], [], [244], [160, 224, 240, 244, 245], [244], [], [248],
    [164, 228, 244, 248, 249],
    [80, 144, 160, 164, 165, 208, 224, 228, 229, 240, 244, 245, 248, 249, 250],
    [164, 228, 244, 248, 249], [252], [168, 232, 248, 252, 253],
    [84, 148, 164, 168, 169, 212, 228, 232, 233, 244, 248, 249, 252, 253, 254],
    [0, 64, 80, 84, 85, 128, 144, 148, 149, 160, 164, 165, 168, 169, 170, 192, 208, 212, 213, 224, 228, 229, 232, 233, 234, 240, 244, 245, 248, 249, 250, 252, 253, 254, 255]]]

/-- Walk counts for rows of 4 entries in chunks of 16 (stage `m`, chunk `u / 16`, entry `u % 16`), stages `0..6`. -/
def TABC3_883 : List (List (List ℕ)) :=
  [[[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
   [[35, 15, 5, 1, 5, 15, 5, 1, 0, 1, 5, 1, 0, 0, 0, 1],
    [5, 1, 0, 0, 5, 15, 5, 1, 0, 1, 5, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 5, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [15, 5, 1, 0, 1, 5, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [15, 5, 1, 0, 15, 35, 15, 5, 1, 5, 15, 5, 0, 0, 1, 5],
    [1, 0, 0, 0, 1, 5, 1, 0, 1, 5, 15, 5, 0, 0, 1, 5],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 5],
    [5, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 1, 0, 0, 5, 15, 5, 1, 0, 1, 5, 1, 0, 0, 0, 1],
    [5, 1, 0, 0, 5, 15, 5, 1, 5, 15, 35, 15, 0, 1, 5, 15],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 5, 1, 0, 1, 5, 15],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 5, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 5, 1, 0, 1, 5, 15, 5, 0, 0, 1, 5],
    [1, 0, 0, 0, 1, 5, 1, 0, 1, 5, 15, 5, 1, 5, 15, 35]],
   [[345, 81, 13, 1, 13, 81, 13, 1, 0, 1, 13, 1, 0, 0, 0, 1],
    [13, 1, 0, 0, 13, 81, 13, 1, 0, 1, 13, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 13, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [81, 13, 1, 0, 1, 13, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [81, 13, 1, 0, 81, 345, 81, 13, 1, 13, 81, 13, 0, 0, 1, 13],
    [1, 0, 0, 0, 1, 13, 1, 0, 1, 13, 81, 13, 0, 0, 1, 13],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 13],
    [13, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [13, 1, 0, 0, 13, 81, 13, 1, 0, 1, 13, 1, 0, 0, 0, 1],
    [13, 1, 0, 0, 13, 81, 13, 1, 13, 81, 345, 81, 0, 1, 13, 81],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 13, 1, 0, 1, 13, 81],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 13, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 13, 1, 0, 1, 13, 81, 13, 0, 0, 1, 13],
    [1, 0, 0, 0, 1, 13, 1, 0, 1, 13, 81, 13, 1, 13, 81, 345]],
   [[2275, 327, 29, 1, 29, 327, 29, 1, 0, 1, 29, 1, 0, 0, 0, 1],
    [29, 1, 0, 0, 29, 327, 29, 1, 0, 1, 29, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 29, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [327, 29, 1, 0, 1, 29, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [327, 29, 1, 0, 327, 2275, 327, 29, 1, 29, 327, 29, 0, 0, 1, 29],
    [1, 0, 0, 0, 1, 29, 1, 0, 1, 29, 327, 29, 0, 0, 1, 29],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 29],
    [29, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [29, 1, 0, 0, 29, 327, 29, 1, 0, 1, 29, 1, 0, 0, 0, 1],
    [29, 1, 0, 0, 29, 327, 29, 1, 29, 327, 2275, 327, 0, 1, 29, 327],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 29, 1, 0, 1, 29, 327],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 29, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 29, 1, 0, 1, 29, 327, 29, 0, 0, 1, 29],
    [1, 0, 0, 0, 1, 29, 1, 0, 1, 29, 327, 29, 1, 29, 327, 2275]],
   [[12401, 1161, 61, 1, 61, 1161, 61, 1, 0, 1, 61, 1, 0, 0, 0, 1],
    [61, 1, 0, 0, 61, 1161, 61, 1, 0, 1, 61, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 61, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1161, 61, 1, 0, 1, 61, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1161, 61, 1, 0, 1161, 12401, 1161, 61, 1, 61, 1161, 61, 0, 0, 1, 61],
    [1, 0, 0, 0, 1, 61, 1, 0, 1, 61, 1161, 61, 0, 0, 1, 61],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 61],
    [61, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [61, 1, 0, 0, 61, 1161, 61, 1, 0, 1, 61, 1, 0, 0, 0, 1],
    [61, 1, 0, 0, 61, 1161, 61, 1, 61, 1161, 12401, 1161, 0, 1, 61, 1161],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 61, 1, 0, 1, 61, 1161],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 61, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 61, 1, 0, 1, 61, 1161, 61, 0, 0, 1, 61],
    [1, 0, 0, 0, 1, 61, 1, 0, 1, 61, 1161, 61, 1, 61, 1161, 12401]],
   [[60795, 3855, 125, 1, 125, 3855, 125, 1, 0, 1, 125, 1, 0, 0, 0, 1],
    [125, 1, 0, 0, 125, 3855, 125, 1, 0, 1, 125, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 125, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [3855, 125, 1, 0, 1, 125, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [3855, 125, 1, 0, 3855, 60795, 3855, 125, 1, 125, 3855, 125, 0, 0, 1, 125],
    [1, 0, 0, 0, 1, 125, 1, 0, 1, 125, 3855, 125, 0, 0, 1, 125],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 125],
    [125, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [125, 1, 0, 0, 125, 3855, 125, 1, 0, 1, 125, 1, 0, 0, 0, 1],
    [125, 1, 0, 0, 125, 3855, 125, 1, 125, 3855, 60795, 3855, 0, 1, 125, 3855],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 125, 1, 0, 1, 125, 3855],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 125, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 125, 1, 0, 1, 125, 3855, 125, 0, 0, 1, 125],
    [1, 0, 0, 0, 1, 125, 1, 0, 1, 125, 3855, 125, 1, 125, 3855, 60795]],
   [[279385, 12321, 253, 1, 253, 12321, 253, 1, 0, 1, 253, 1, 0, 0, 0, 1],
    [253, 1, 0, 0, 253, 12321, 253, 1, 0, 1, 253, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 253, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [12321, 253, 1, 0, 1, 253, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [12321, 253, 1, 0, 12321, 279385, 12321, 253, 1, 253, 12321, 253, 0, 0, 1, 253],
    [1, 0, 0, 0, 1, 253, 1, 0, 1, 253, 12321, 253, 0, 0, 1, 253],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 253],
    [253, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [253, 1, 0, 0, 253, 12321, 253, 1, 0, 1, 253, 1, 0, 0, 0, 1],
    [253, 1, 0, 0, 253, 12321, 253, 1, 253, 12321, 279385, 12321, 0, 1, 253, 12321],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 253, 1, 0, 1, 253, 12321],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 253, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 253, 1, 0, 1, 253, 12321, 253, 0, 0, 1, 253],
    [1, 0, 0, 0, 1, 253, 1, 0, 1, 253, 12321, 253, 1, 253, 12321, 279385]]]

/-- Lookup in the stage tables for rows of 2 entries. -/
def T1_883 (m v : ℕ) : ℕ := (TAB1_883.getD m []).getD v 0

/-- Successor lists for rows of 2 entries. -/
def A1_883 (u : ℕ) : List ℕ := ADJ1_883.getD u []

/-- Lookup in the stage tables for rows of 3 entries. -/
def T2_883 (m v : ℕ) : ℕ := (TAB2_883.getD m []).getD v 0

/-- Successor lists for rows of 3 entries. -/
def A2_883 (u : ℕ) : List ℕ := ADJ2_883.getD u []

/-- Lookup in the stage tables for rows of 4 entries. -/
def T3_883 (m v : ℕ) : ℕ := ((TABC3_883.getD m []).getD (v / 16) []).getD (v % 16) 0

/-- Successor lists for rows of 4 entries. -/
def A3_883 (u : ℕ) : List ℕ := (ADJC3_883.getD (u / 16) []).getD (u % 16) []

theorem adj1_883 : ∀ u < 4 ^ (1 + 1),
    (List.range (4 ^ (1 + 1))).filter (okN883 1 u) = A1_883 u := by
  decide +kernel

theorem tab1_zero883 : ∀ u < 4 ^ (1 + 1), T1_883 0 u = 1 := by
  decide +kernel

theorem tab1_step883 : ∀ m < 6, ∀ u < 4 ^ (1 + 1),
    ((A1_883 u).map (T1_883 m)).sum = T1_883 (m + 1) u := by
  decide +kernel

theorem tab1_sum883 : ((List.range (4 ^ (1 + 1))).map (T1_883 6)).sum = 155080 := by
  decide +kernel

theorem a_one883 : a 1 = 155080 := by
  rw [a_eq_table883 1 T1_883 A1_883 adj1_883 tab1_zero883 tab1_step883, tab1_sum883]

theorem adj2_883 : ∀ u < 4 ^ (2 + 1),
    (List.range (4 ^ (2 + 1))).filter (okN883 2 u) = A2_883 u := by
  decide +kernel

theorem tab2_zero883 : ∀ u < 4 ^ (2 + 1), T2_883 0 u = 1 := by
  decide +kernel

theorem tab2_step883 : ∀ m < 6, ∀ u < 4 ^ (2 + 1),
    ((A2_883 u).map (T2_883 m)).sum = T2_883 (m + 1) u := by
  decide +kernel

theorem tab2_sum883 : ((List.range (4 ^ (2 + 1))).map (T2_883 6)).sum = 553736 := by
  decide +kernel

theorem a_two883 : a 2 = 553736 := by
  rw [a_eq_table883 2 T2_883 A2_883 adj2_883 tab2_zero883 tab2_step883, tab2_sum883]

theorem adj3a_883 : ∀ u < 64,
    (List.range (4 ^ (3 + 1))).filter (okN883 3 u) = A3_883 u := by
  decide +kernel

theorem adj3b_883 : ∀ u < 64,
    (List.range (4 ^ (3 + 1))).filter (okN883 3 (u + 64)) = A3_883 (u + 64) := by
  decide +kernel

theorem adj3c_883 : ∀ u < 64,
    (List.range (4 ^ (3 + 1))).filter (okN883 3 (u + 128)) = A3_883 (u + 128) := by
  decide +kernel

theorem adj3d_883 : ∀ u < 64,
    (List.range (4 ^ (3 + 1))).filter (okN883 3 (u + 192)) = A3_883 (u + 192) := by
  decide +kernel

theorem adj3_883 : ∀ u < 4 ^ (3 + 1),
    (List.range (4 ^ (3 + 1))).filter (okN883 3 u) = A3_883 u := by
  intro u hu
  have hu' : u < 256 := by simpa using hu
  rcases (show u < 64 ∨ (64 ≤ u ∧ u < 128) ∨ (128 ≤ u ∧ u < 192) ∨ (192 ≤ u ∧ u < 256) by
    omega) with h | h | h | h
  · exact adj3a_883 u h
  · have := adj3b_883 (u - 64) (by omega)
    rwa [Nat.sub_add_cancel h.1] at this
  · have := adj3c_883 (u - 128) (by omega)
    rwa [Nat.sub_add_cancel h.1] at this
  · have := adj3d_883 (u - 192) (by omega)
    rwa [Nat.sub_add_cancel h.1] at this

theorem tab3_zero883 : ∀ u < 4 ^ (3 + 1), T3_883 0 u = 1 := by
  decide +kernel

theorem tab3_step883 : ∀ m < 6, ∀ u < 4 ^ (3 + 1),
    ((A3_883 u).map (T3_883 m)).sum = T3_883 (m + 1) u := by
  decide +kernel

theorem tab3_sum883 : ((List.range (4 ^ (3 + 1))).map (T3_883 6)).sum = 1350002 := by
  decide +kernel

theorem a_three883 : a 3 = 1350002 := by
  rw [a_eq_table883 3 T3_883 A3_883 adj3_883 tab3_zero883 tab3_step883, tab3_sum883]

/-! ### Closed form, recurrence and generating function -/

/-- The three linear equations for `B`, `C` and `E` given by `a 1`, `a 2` and `a 3`. -/
theorem solve883 (B C E : ℕ)
    (h1 : 155080 = 16384 + 1 * B + Nat.choose 1 2 * C + Nat.choose 1 3 * E)
    (h2 : 553736 = 16384 + 2 * B + Nat.choose 2 2 * C + Nat.choose 2 3 * E)
    (h3 : 1350002 = 16384 + 3 * B + Nat.choose 3 2 * C + Nat.choose 3 3 * E) :
    B = 138696 ∧ C = 259960 ∧ E = 137650 := by
  have c12 : Nat.choose 1 2 = 0 := by decide
  have c13 : Nat.choose 1 3 = 0 := by decide
  have c22 : Nat.choose 2 2 = 1 := by decide
  have c23 : Nat.choose 2 3 = 0 := by decide
  have c32 : Nat.choose 3 2 = 3 := by decide
  have c33 : Nat.choose 3 3 = 1 := by decide
  rw [c12, c13] at h1
  rw [c22, c23] at h2
  rw [c32, c33] at h3
  omega

theorem choose2_883 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

theorem choose3_883 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose2_883]
    push_cast
    ring

/-- Hardin's empirical cubic. -/
def Q883 (x : ℚ) : ℚ := 68825 / 3 * x ^ 3 + 61155 * x ^ 2 + 163798 / 3 * x + 16384

/-- The closed form, for every `n` (including `n = 0`). -/
theorem a_closed883 (n : ℕ) : (a n : ℚ) = Q883 n := by
  obtain ⟨hB, hC, hE⟩ := solve883 Bsum883 Csum883 Esum883
    (a_one883.symm.trans (a_formula883 1)) (a_two883.symm.trans (a_formula883 2))
    (a_three883.symm.trans (a_formula883 3))
  rw [a_formula883, hB, hC, hE]
  push_cast
  rw [choose2_883, choose3_883]
  unfold Q883
  ring

theorem recurrence883 (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega]
  have h : ((a (k + 5) : ℤ) : ℚ) =
      ((4 * a (k + 4) - 6 * a (k + 3) + 4 * a (k + 2) - a (k + 1) : ℤ) : ℚ) := by
    push_cast
    rw [a_closed883, a_closed883, a_closed883, a_closed883, a_closed883]
    unfold Q883
    push_cast
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun883 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
      2 * X * (77540 - 33292 * X + 32769 * X ^ 2 - 8192 * X ^ 3) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hf
  have key : PowerSeries.mk f * (1 - X) ^ 4 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 4 * (PowerSeries.mk f * X ^ 1) +
        C 6 * (PowerSeries.mk f * X ^ 2) - C 4 * (PowerSeries.mk f * X ^ 3) +
        C 1 * (PowerSeries.mk f * X ^ 4) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (2 * X * (77540 - 33292 * X + 32769 * X ^ 2 - 8192 * X ^ 3) : PowerSeries ℚ) =
      C 155080 * X ^ 1 - C 66584 * X ^ 2 + C 65538 * X ^ 3 - C 16384 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  have hf0 : f 0 = 0 := by simp [hf]
  have hv : ∀ j, f (j + 1) = Q883 ((j : ℚ) + 1) := by
    intro j
    rw [hf]
    simp only [Nat.add_one_ne_zero, if_false]
    rw [a_closed883]
    push_cast
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases hk : k < 5
  · interval_cases k
    · simp [hf0]
    · simp [hf0, hv 0, Q883]
      norm_num
    · simp [hf0, hv 0, hv 1, Q883]
      norm_num
    · simp [hf0, hv 0, hv 1, hv 2, Q883]
      norm_num
    · simp [hf0, hv 0, hv 1, hv 2, hv 3, Q883]
      norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have e0 : j + 5 - 0 = j + 4 + 1 := by omega
    have e1 : j + 5 - 1 = j + 3 + 1 := by omega
    have e2 : j + 5 - 2 = j + 2 + 1 := by omega
    have e3 : j + 5 - 3 = j + 1 + 1 := by omega
    have e4 : j + 5 - 4 = j + 1 := by omega
    have n1 : ¬ (j + 5 - 1 = 0) := by omega
    have n2 : ¬ (j + 5 - 2 = 0) := by omega
    have n3 : ¬ (j + 5 - 3 = 0) := by omega
    have n4 : ¬ (j + 5 - 4 = 0) := by omega
    simp only [show 0 ≤ j + 5 by omega, show 1 ≤ j + 5 by omega, show 2 ≤ j + 5 by omega,
      show 3 ≤ j + 5 by omega, show 4 ≤ j + 5 by omega, if_true, n1, n2, n3, n4, if_false]
    rw [e0, e1, e2, e3, e4, hv, hv, hv, hv, hv]
    unfold Q883
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250883.main :=
  ⟨OMA.Helpers.gen_fun883, OMA.Helpers.recurrence883⟩
-- Re-run after the statement or reduction merged upstream.
