import OMAStatements.S_oeis_a265989
import Mathlib

/-!
Proof of Barker's conjectures for OEIS A265989.

Outline.
1. Every entry of a counted array equals a number of at most four neighbours, so it lies in
   0..4, and the arrays are counted as arrays with entries in `Fin 5`.
2. Scanning the rows from the top, the number of ways to continue below a row c with the row u
   above it depends on u only through five flags (whether the upper antidiagonal neighbour of
   entry j of c differs from it). Rows are coded in base 5; only 334 codes can occur in an array.
3. The counts for 0..7 further rows over all 32 x 334 states are packed into tables that the
   kernel checks against the transfer step, together with the identity
   W(7) + 4 W(4) = W(6) + 4 W(5) at every state. Since the step is linear, the identity holds at
   every level, giving a(n) = a(n-1) + 4 a(n-2) - 4 a(n-3) for n >= 8, with a(1..7) read from the
   tables. The closed form follows by induction and the g.f. by comparing coefficients.
-/

namespace A265989P

open OMA.S_oeis_a265989 Finset PowerSeries

/-! ## Entries of counted arrays lie in 0..4 -/

lemma entry_length (r : Fin 6 → ℤ) (k : ℕ) : (entry r k).length ≤ 1 := by
  unfold entry; split <;> simp

lemma nbrs_length (u : Option (Fin 6 → ℤ)) (r : Fin 6 → ℤ) (w : Option (Fin 6 → ℤ)) (j : ℕ) :
    (nbrs u r w j).length ≤ 4 := by
  have h1 := entry_length r (j - 1)
  have h2 := entry_length r (j + 1)
  rcases u with _ | u <;> rcases w with _ | w
  · simp only [nbrs]; split_ifs <;> simp only [List.length_append, List.length_nil] <;> omega
  · have h4 := entry_length w (j - 1)
    simp only [nbrs]; split_ifs <;> simp only [List.length_append, List.length_nil] <;> omega
  · have h3 := entry_length u (j + 1)
    simp only [nbrs]; split_ifs <;> simp only [List.length_append, List.length_nil] <;> omega
  · have h3 := entry_length u (j + 1)
    have h4 := entry_length w (j - 1)
    simp only [nbrs]; split_ifs <;> simp only [List.length_append, List.length_nil] <;> omega

lemma cell_bound {u : Option (Fin 6 → ℤ)} {r : Fin 6 → ℤ} {w : Option (Fin 6 → ℤ)} {j : Fin 6}
    (h : cellOk u r w j = true) : 0 ≤ r j ∧ r j ≤ 4 := by
  simp only [cellOk, decide_eq_true_eq] at h
  have h1 := List.length_filter_le (fun y => decide (y ≠ r j)) (nbrs u r w j)
  have h2 := nbrs_length u r w j
  rw [h]; constructor <;> omega

lemma row_bound {u : Option (Fin 6 → ℤ)} {r : Fin 6 → ℤ} {w : Option (Fin 6 → ℤ)}
    (h : rowOk u r w = true) (j : Fin 6) : 0 ≤ r j ∧ r j ≤ 4 :=
  cell_bound (List.all_eq_true.1 h j (List.mem_finRange j))

lemma ok_bound : ∀ (l : List (Fin 6 → ℤ)) (u : Option (Fin 6 → ℤ)), ok u l = true →
    ∀ r ∈ l, ∀ j, 0 ≤ r j ∧ r j ≤ 4
  | [], _, _ => by simp
  | [r], u, h => by
    intro r' hr j
    rw [List.mem_singleton] at hr
    subst hr
    exact row_bound h j
  | r :: w :: l, u, h => by
    simp only [ok, Bool.and_eq_true] at h
    intro r' hr j
    rcases List.mem_cons.1 hr with rfl | hr
    · exact row_bound h.1 j
    · exact ok_bound (w :: l) (some r) h.2 r' hr j

/-- A row with entries 0..4, as an integer row. -/
def E (r : Fin 6 → Fin 5) : Fin 6 → ℤ := fun j => ((r j : ℕ) : ℤ)

/-- The scan on rows with entries 0..4. -/
def okE (u : Option (Fin 6 → Fin 5)) (l : List (Fin 6 → Fin 5)) : Bool :=
  ok (u.map E) (l.map E)

def rowE (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) (w : Option (Fin 6 → Fin 5)) : Bool :=
  rowOk (u.map E) (E c) (w.map E)

lemma a_eq (n : ℕ) : a n =
    (univ.filter fun y : Fin n → Fin 6 → Fin 5 => okE none (List.ofFn y) = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, a]
  have hb : ∀ x : {x : Fin n → Fin 6 → ℤ // ok none (List.ofFn x) = true}, ∀ i j,
      0 ≤ x.1 i j ∧ x.1 i j ≤ 4 := fun x i j =>
    ok_bound _ none x.2 (x.1 i) (by simp) j
  refine Nat.card_congr
    { toFun := fun x => ⟨fun i j => ⟨(x.1 i j).toNat, by have := hb x i j; omega⟩, ?_⟩
      invFun := fun y => ⟨fun i => E (y.1 i), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have e : (fun i => E (fun j => (⟨(x.1 i j).toNat, by have := hb x i j; omega⟩ : Fin 5))) =
        x.1 := by
      funext i j
      have := hb x i j
      simp only [E]
      omega
    simp only [okE, List.map_ofFn, Option.map_none]
    show ok none (List.ofFn (fun i => E (fun j => ⟨(x.1 i j).toNat, _⟩))) = true
    rw [e]; exact x.2
  · have := y.2
    simp only [okE, List.map_ofFn, Option.map_none] at this
    exact this
  · intro x
    apply Subtype.ext
    funext i j
    have := hb x i j
    simp only [E]
    omega
  · intro y
    apply Subtype.ext
    funext i j
    apply Fin.ext
    simp [E]

/-! ## Counting continuations of the scan -/

def M (k : ℕ) (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) : ℕ :=
  (univ.filter fun y : Fin k → Fin 6 → Fin 5 => okE u (c :: List.ofFn y) = true).card

lemma M_zero (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) :
    M 0 u c = if rowE u c none = true then 1 else 0 := by
  simp only [M, List.ofFn_zero]
  have e : okE u [c] = rowE u c none := rfl
  rw [e]
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  · simp [h]

lemma M_succ (k : ℕ) (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) :
    M (k + 1) u c = ∑ d : Fin 6 → Fin 5, if rowE u c (some d) = true then M k (some c) d else 0 := by
  simp only [M, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 6 → Fin 5)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun d _ => ?_)
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  have e : ∀ y : Fin k → Fin 6 → Fin 5, okE u (c :: d :: List.ofFn y) =
      (rowE u c (some d) && okE (some c) (d :: List.ofFn y)) := fun y => rfl
  simp only [e]
  cases rowE u c (some d) <;> simp

lemma a_succ (k : ℕ) : a (k + 1) = ∑ c : Fin 6 → Fin 5, M k none c := by
  rw [a_eq]
  simp only [M, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 6 → Fin 5)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun c _ => ?_)
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-! ## Rows as base-5 codes -/

def code (r : Fin 6 → Fin 5) : ℕ := (finFunctionFinEquiv r : ℕ)

def dg (c j : ℕ) : ℕ := c / 5 ^ j % 5

lemma dg_code (r : Fin 6 → Fin 5) (j : Fin 6) : dg (code r) j = (r j).val := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv r) j
  rw [Equiv.symm_apply_apply] at h
  rw [h]; rfl

lemma dg0 (r : Fin 6 → Fin 5) : dg (code r) 0 = (r 0).val := dg_code r 0
lemma dg1 (r : Fin 6 → Fin 5) : dg (code r) 1 = (r 1).val := dg_code r 1
lemma dg2 (r : Fin 6 → Fin 5) : dg (code r) 2 = (r 2).val := dg_code r 2
lemma dg3 (r : Fin 6 → Fin 5) : dg (code r) 3 = (r 3).val := dg_code r 3
lemma dg4 (r : Fin 6 → Fin 5) : dg (code r) 4 = (r 4).val := dg_code r 4
lemma dg5 (r : Fin 6 → Fin 5) : dg (code r) 5 = (r 5).val := dg_code r 5

lemma sum_code (g : ℕ → ℕ) :
    ∑ r : Fin 6 → Fin 5, g (code r) = ∑ e ∈ range 15625, g e := by
  rw [show (∑ r : Fin 6 → Fin 5, g (code r)) = ∑ i : Fin (5 ^ 6), g i from
    Fintype.sum_equiv finFunctionFinEquiv _ _ (fun r => rfl)]
  rw [Fin.sum_univ_eq_sum_range (fun i => g i)]
  norm_num

def ne1 (x y : ℕ) : ℕ := if x = y then 0 else 1

lemma ne1_le (x y : ℕ) : ne1 x y ≤ 1 := by unfold ne1; split <;> omega

/-- The row condition on codes, with flags `f` (bit j: the upper antidiagonal neighbour of entry
j differs from it) and the row `d` below. -/
def R1 (f c d : ℕ) : Bool :=
  decide (dg c 0 = ne1 (dg c 1) (dg c 0) + f % 2) &&
    decide (dg c 1 = ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + f / 2 % 2 + ne1 (dg d 0) (dg c 1)) &&
    decide (dg c 2 = ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + f / 4 % 2 + ne1 (dg d 1) (dg c 2)) &&
    decide (dg c 3 = ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + f / 8 % 2 + ne1 (dg d 2) (dg c 3)) &&
    decide (dg c 4 = ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) + f / 16 % 2 + ne1 (dg d 3) (dg c 4)) &&
    decide (dg c 5 = ne1 (dg c 4) (dg c 5) + ne1 (dg d 4) (dg c 5))

/-- The row condition on codes, with no row below. -/
def R0 (f c : ℕ) : Bool :=
  decide (dg c 0 = ne1 (dg c 1) (dg c 0) + f % 2) &&
    decide (dg c 1 = ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + f / 2 % 2) &&
    decide (dg c 2 = ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + f / 4 % 2) &&
    decide (dg c 3 = ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + f / 8 % 2) &&
    decide (dg c 4 = ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) + f / 16 % 2) &&
    decide (dg c 5 = ne1 (dg c 4) (dg c 5))

/-- A necessary condition for a row to occur. -/
def pre (c : ℕ) : Bool :=
  decide (ne1 (dg c 1) (dg c 0) ≤ dg c 0 ∧ dg c 0 ≤ ne1 (dg c 1) (dg c 0) + 1) &&
    decide (ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) ≤ dg c 1 ∧ dg c 1 ≤ ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + 2) &&
    decide (ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) ≤ dg c 2 ∧ dg c 2 ≤ ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + 2) &&
    decide (ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) ≤ dg c 3 ∧ dg c 3 ≤ ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + 2) &&
    decide (ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) ≤ dg c 4 ∧ dg c 4 ≤ ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) + 2) &&
    decide (ne1 (dg c 4) (dg c 5) ≤ dg c 5 ∧ dg c 5 ≤ ne1 (dg c 4) (dg c 5) + 1)

/-- A necessary condition on the flags and the row. -/
def feas (f c : ℕ) : Bool :=
  decide (ne1 (dg c 1) (dg c 0) + f % 2 ≤ dg c 0 ∧ dg c 0 ≤ ne1 (dg c 1) (dg c 0) + f % 2 + 0) &&
    decide (ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + f / 2 % 2 ≤ dg c 1 ∧ dg c 1 ≤ ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + f / 2 % 2 + 1) &&
    decide (ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + f / 4 % 2 ≤ dg c 2 ∧ dg c 2 ≤ ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + f / 4 % 2 + 1) &&
    decide (ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + f / 8 % 2 ≤ dg c 3 ∧ dg c 3 ≤ ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + f / 8 % 2 + 1) &&
    decide (ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) + f / 16 % 2 ≤ dg c 4 ∧ dg c 4 ≤ ne1 (dg c 3) (dg c 4) + ne1 (dg c 5) (dg c 4) + f / 16 % 2 + 1) &&
    decide (ne1 (dg c 4) (dg c 5) ≤ dg c 5 ∧ dg c 5 ≤ ne1 (dg c 4) (dg c 5) + 1)

def flc (u c : ℕ) : ℕ :=
  ne1 (dg u 1) (dg c 0) + 2 * ne1 (dg u 2) (dg c 1) + 4 * ne1 (dg u 3) (dg c 2) +
    8 * ne1 (dg u 4) (dg c 3) + 16 * ne1 (dg u 5) (dg c 4)

lemma flc_lt (u c : ℕ) : flc u c < 32 := by
  have := ne1_le (dg u 1) (dg c 0); have := ne1_le (dg u 2) (dg c 1)
  have := ne1_le (dg u 3) (dg c 2); have := ne1_le (dg u 4) (dg c 3)
  have := ne1_le (dg u 5) (dg c 4)
  unfold flc; omega

lemma flc_bits (u c : ℕ) :
    flc u c % 2 = ne1 (dg u 1) (dg c 0) ∧ flc u c / 2 % 2 = ne1 (dg u 2) (dg c 1) ∧
    flc u c / 4 % 2 = ne1 (dg u 3) (dg c 2) ∧ flc u c / 8 % 2 = ne1 (dg u 4) (dg c 3) ∧
    flc u c / 16 % 2 = ne1 (dg u 5) (dg c 4) := by
  have := ne1_le (dg u 1) (dg c 0); have := ne1_le (dg u 2) (dg c 1)
  have := ne1_le (dg u 3) (dg c 2); have := ne1_le (dg u 4) (dg c 3)
  have := ne1_le (dg u 5) (dg c 4)
  unfold flc; omega

lemma R1_pre {f c d : ℕ} (h : R1 f c d = true) : pre c = true := by
  simp only [R1, pre, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have := ne1_le (dg d 0) (dg c 1); have := ne1_le (dg d 1) (dg c 2)
  have := ne1_le (dg d 2) (dg c 3); have := ne1_le (dg d 3) (dg c 4)
  have := ne1_le (dg d 4) (dg c 5)
  omega

lemma R0_pre {f c : ℕ} (h : R0 f c = true) : pre c = true := by
  simp only [R0, pre, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

lemma R1_feas {f c d : ℕ} (h : R1 f c d = true) : feas f c = true := by
  simp only [R1, feas, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have := ne1_le (dg d 0) (dg c 1); have := ne1_le (dg d 1) (dg c 2)
  have := ne1_le (dg d 2) (dg c 3); have := ne1_le (dg d 3) (dg c 4)
  have := ne1_le (dg d 4) (dg c 5)
  omega

/-! ## The row condition on codes -/

lemma cellOk_E (U W : Option (Fin 6 → ℤ)) (c : Fin 6 → Fin 5) (j : Fin 6) :
    cellOk U (E c) W j = true ↔
      (c j).val = ((nbrs U (E c) W (j : ℕ)).filter (fun y => decide (y ≠ E c j))).length := by
  simp only [cellOk, decide_eq_true_eq]
  show ((c j : ℕ) : ℤ) = _ ↔ _
  exact Nat.cast_inj

lemma rowOk_iff (U W : Option (Fin 6 → ℤ)) (r : Fin 6 → ℤ) :
    rowOk U r W = true ↔ cellOk U r W 0 = true ∧ cellOk U r W 1 = true ∧ cellOk U r W 2 = true ∧
      cellOk U r W 3 = true ∧ cellOk U r W 4 = true ∧ cellOk U r W 5 = true := by
  simp only [rowOk, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ j
    fin_cases j <;> assumption

lemma cl_nn_0 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((0 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 0))).length =
      ne1 (c 1).val (c 0).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_nn_1 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((1 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 1))).length =
      ne1 (c 0).val (c 1).val + ne1 (c 2).val (c 1).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_nn_2 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((2 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 2))).length =
      ne1 (c 1).val (c 2).val + ne1 (c 3).val (c 2).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_nn_3 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((3 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 3))).length =
      ne1 (c 2).val (c 3).val + ne1 (c 4).val (c 3).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_nn_4 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((4 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 4))).length =
      ne1 (c 3).val (c 4).val + ne1 (c 5).val (c 4).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_nn_5 (c : Fin 6 → Fin 5) :
    ((nbrs none (E c) none (((5 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 5))).length =
      ne1 (c 4).val (c 5).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_0 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((0 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 0))).length =
      ne1 (c 1).val (c 0).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_1 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((1 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 1))).length =
      ne1 (c 0).val (c 1).val + ne1 (c 2).val (c 1).val + ne1 (d 0).val (c 1).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_2 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((2 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 2))).length =
      ne1 (c 1).val (c 2).val + ne1 (c 3).val (c 2).val + ne1 (d 1).val (c 2).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_3 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((3 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 3))).length =
      ne1 (c 2).val (c 3).val + ne1 (c 4).val (c 3).val + ne1 (d 2).val (c 3).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_4 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((4 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 4))).length =
      ne1 (c 3).val (c 4).val + ne1 (c 5).val (c 4).val + ne1 (d 3).val (c 4).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ns_5 (c d : Fin 6 → Fin 5) :
    ((nbrs none (E c) (some (E d)) (((5 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 5))).length =
      ne1 (c 4).val (c 5).val + ne1 (d 4).val (c 5).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_0 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((0 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 0))).length =
      ne1 (c 1).val (c 0).val + ne1 (u 1).val (c 0).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_1 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((1 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 1))).length =
      ne1 (c 0).val (c 1).val + ne1 (c 2).val (c 1).val + ne1 (u 2).val (c 1).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_2 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((2 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 2))).length =
      ne1 (c 1).val (c 2).val + ne1 (c 3).val (c 2).val + ne1 (u 3).val (c 2).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_3 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((3 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 3))).length =
      ne1 (c 2).val (c 3).val + ne1 (c 4).val (c 3).val + ne1 (u 4).val (c 3).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_4 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((4 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 4))).length =
      ne1 (c 3).val (c 4).val + ne1 (c 5).val (c 4).val + ne1 (u 5).val (c 4).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_sn_5 (u c : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) none (((5 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 5))).length =
      ne1 (c 4).val (c 5).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_0 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((0 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 0))).length =
      ne1 (c 1).val (c 0).val + ne1 (u 1).val (c 0).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_1 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((1 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 1))).length =
      ne1 (c 0).val (c 1).val + ne1 (c 2).val (c 1).val + ne1 (u 2).val (c 1).val + ne1 (d 0).val (c 1).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_2 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((2 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 2))).length =
      ne1 (c 1).val (c 2).val + ne1 (c 3).val (c 2).val + ne1 (u 3).val (c 2).val + ne1 (d 1).val (c 2).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_3 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((3 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 3))).length =
      ne1 (c 2).val (c 3).val + ne1 (c 4).val (c 3).val + ne1 (u 4).val (c 3).val + ne1 (d 2).val (c 3).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_4 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((4 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 4))).length =
      ne1 (c 3).val (c 4).val + ne1 (c 5).val (c 4).val + ne1 (u 5).val (c 4).val + ne1 (d 3).val (c 4).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all

lemma cl_ss_5 (u c d : Fin 6 → Fin 5) :
    ((nbrs (some (E u)) (E c) (some (E d)) (((5 : Fin 6)) : ℕ)).filter (fun y => decide (y ≠ E c 5))).length =
      ne1 (c 4).val (c 5).val + ne1 (d 4).val (c 5).val := by
  simp only [nbrs, entry, E, ne1]
  simp [List.filter_cons]
  split_ifs <;> simp_all


lemma rowE_ss (u c d : Fin 6 → Fin 5) :
    rowE (some u) c (some d) = R1 (flc (code u) (code c)) (code c) (code d) := by
  rw [Bool.eq_iff_iff, rowE]
  simp only [Option.map_some, Option.map_none]
  rw [rowOk_iff]
  simp only [cellOk_E, cl_ss_0, cl_ss_1, cl_ss_2, cl_ss_3, cl_ss_4, cl_ss_5]
  obtain ⟨b0, b1, b2, b3, b4⟩ := flc_bits (code u) (code c)
  simp only [R1, Bool.and_eq_true, decide_eq_true_eq, b0, b1, b2, b3, b4, dg0, dg1, dg2, dg3,
    dg4, dg5, and_assoc]

lemma rowE_sn (u c : Fin 6 → Fin 5) :
    rowE (some u) c none = R0 (flc (code u) (code c)) (code c) := by
  rw [Bool.eq_iff_iff, rowE]
  simp only [Option.map_some, Option.map_none]
  rw [rowOk_iff]
  simp only [cellOk_E, cl_sn_0, cl_sn_1, cl_sn_2, cl_sn_3, cl_sn_4, cl_sn_5]
  obtain ⟨b0, b1, b2, b3, b4⟩ := flc_bits (code u) (code c)
  simp only [R0, Bool.and_eq_true, decide_eq_true_eq, b0, b1, b2, b3, b4, dg0, dg1, dg2, dg3,
    dg4, dg5, and_assoc]

lemma rowE_ns (c d : Fin 6 → Fin 5) :
    rowE none c (some d) = R1 0 (code c) (code d) := by
  rw [Bool.eq_iff_iff, rowE]
  simp only [Option.map_some, Option.map_none]
  rw [rowOk_iff]
  simp only [cellOk_E, cl_ns_0, cl_ns_1, cl_ns_2, cl_ns_3, cl_ns_4, cl_ns_5]
  simp only [R1, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_div, Nat.zero_mod, add_zero,
    dg0, dg1, dg2, dg3, dg4, dg5, and_assoc]

lemma rowE_nn (c : Fin 6 → Fin 5) :
    rowE none c none = R0 0 (code c) := by
  rw [Bool.eq_iff_iff, rowE]
  simp only [Option.map_some, Option.map_none]
  rw [rowOk_iff]
  simp only [cellOk_E, cl_nn_0, cl_nn_1, cl_nn_2, cl_nn_3, cl_nn_4, cl_nn_5]
  simp only [R0, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_div, Nat.zero_mod, add_zero,
    dg0, dg1, dg2, dg3, dg4, dg5, and_assoc]

/-! ## The coded transfer count -/

def Wc : ℕ → ℕ → ℕ → ℕ
  | 0, f, c => if R0 f c = true then 1 else 0
  | k + 1, f, c => ∑ e ∈ range 15625, if R1 f c e = true then Wc k (flc c e) e else 0

def flagOf (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) : ℕ :=
  match u with
  | none => 0
  | some u => flc (code u) (code c)

lemma rowE_some (u : Option (Fin 6 → Fin 5)) (c d : Fin 6 → Fin 5) :
    rowE u c (some d) = R1 (flagOf u c) (code c) (code d) := by
  cases u with
  | none => exact rowE_ns c d
  | some u => exact rowE_ss u c d

lemma rowE_none (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5) :
    rowE u c none = R0 (flagOf u c) (code c) := by
  cases u with
  | none => exact rowE_nn c
  | some u => exact rowE_sn u c

lemma M_Wc : ∀ (k : ℕ) (u : Option (Fin 6 → Fin 5)) (c : Fin 6 → Fin 5),
    M k u c = Wc k (flagOf u c) (code c)
  | 0, u, c => by rw [M_zero, rowE_none]; rfl
  | k + 1, u, c => by
    rw [M_succ]
    simp only [rowE_some, M_Wc k]
    exact sum_code (fun e => if R1 (flagOf u c) (code c) e = true then
      Wc k (flc (code c) e) e else 0)

lemma Wc_pre {c : ℕ} (h : pre c = false) : ∀ k f, Wc k f c = 0
  | 0, f => by
    simp only [Wc]
    split_ifs with h'
    · rw [R0_pre h'] at h; exact absurd h (by decide)
    · rfl
  | k + 1, f => by
    simp only [Wc]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    split_ifs with h'
    · rw [R1_pre h'] at h; exact absurd h (by decide)
    · rfl

/-! ## Reindexing by the list of possible rows -/

def RCP : ℕ := 2331483009068154632752251153883091311951371255253451596136071699279417809481420387620921698960543788274774007151650706467911348239642041521383520075765648521791774379841736056218250446702401718506140185710748794769563802576718549261436827361183218154214033868205574250111287034183261326141530056313729503544140470703216382667035295031416830632962519964277746700411367496991897504196923818378433317060229187849165769774203894512772309964371200718234538591265934892171356842706761758517920799838753339771051181195765889620868193006828760911789117448681470835531179566713795907447142216008570745942363622936338474211930870868342810399909457259221024560484936293868896343182678967551132421136504941431580043767658021042529920187753624671654114741997278604277616396161223321812649466308632554811678369506353555236852784802374000597097606142363281289799207460208067557084025580669817284387230943152337193040630026698686165775472925458752120431449814570256954387064473740351848906826852549297746247372397238409316606151173599234592351386996955911545567703596276994267535135105764976691354289947465110476399642778834829754691361887192722423493098986679422138593494461739631246903267247774441246286363372093375256440582298523809741815608052654004721339964507919104952879827826579584094977300041600761303474582015801600134120986576682169148504167909952921266524188423478112669361047001519864053773210112195234161000448

/-- The t-th possible row code, in increasing order. -/
def rc (t : ℕ) : ℕ := RCP / 2 ^ (14 * t) % 16384

lemma rl_eq : (List.range 15625).filter (fun e => pre e) = (List.range 334).map rc := by
  decide +kernel

lemma sum_range_list (h : ℕ → ℕ) (n : ℕ) : ∑ e ∈ range n, h e = ((List.range n).map h).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

lemma sum_filter_list (p : ℕ → Bool) (h : ℕ → ℕ) : ∀ l : List ℕ,
    (∀ x ∈ l, p x = false → h x = 0) → ((l.filter p).map h).sum = (l.map h).sum
  | [], _ => rfl
  | x :: l, hl => by
    have ih := sum_filter_list p h l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    by_cases hx : p x = true
    · simp [hx, ih]
    · have h0 : h x = 0 := hl x (List.mem_cons_self) (by simpa using hx)
      simp [hx, ih, h0]

lemma reindex (h : ℕ → ℕ) (hh : ∀ e, pre e = false → h e = 0) :
    ∑ e ∈ range 15625, h e = ∑ t ∈ range 334, h (rc t) := by
  rw [sum_range_list, sum_range_list, ← sum_filter_list (fun e => pre e) h _
    (fun x _ hx => hh x hx), rl_eq, List.map_map]
  rfl

lemma Wc_succ (k f c : ℕ) : Wc (k + 1) f c =
    ∑ t ∈ range 334, if R1 f c (rc t) = true then Wc k (flc c (rc t)) (rc t) else 0 := by
  rw [Wc]
  refine reindex (fun e => if R1 f c e = true then Wc k (flc c e) e else 0) (fun e he => ?_)
  simp only [Wc_pre he, ite_self]

/-! ## Kernel-checked tables of the counts -/

lemma R0_feas {f c : ℕ} (h : R0 f c = true) : feas f c = true := by
  simp only [R0, feas, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

lemma Wc_infeas {f c : ℕ} (h : feas f c = false) : ∀ k, Wc k f c = 0
  | 0 => by
    simp only [Wc]
    split_ifs with h'
    · rw [R0_feas h'] at h; exact absurd h (by decide)
    · rfl
  | k + 1 => by
    simp only [Wc]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    split_ifs with h'
    · rw [R1_feas h'] at h; exact absurd h (by decide)
    · rfl

set_option maxRecDepth 100000 in
/-- The possible rows grouped by their first three digits. -/
def BK : List (ℕ × ℕ × ℕ × List ℕ) := [(0, 0, 0, [0]),
  (1, 1, 1, [1, 24, 42, 58, 72, 79, 97, 113, 127, 134, 152, 164, 178, 185, 203, 219, 242, 249, 267, 279, 293, 300, 318]),
  (1, 1, 2, [8, 26, 44, 60, 81, 99, 115, 136, 154, 166, 187, 205, 226, 251, 269, 281, 302, 320]),
  (1, 1, 3, [14, 32, 50, 66, 87, 105, 121, 142, 172, 193, 211, 232, 257, 287, 308, 326]),
  (1, 1, 4, [20, 38, 54, 93, 109, 148, 160, 199, 215, 238, 263, 275, 314, 330]),
  (1, 2, 1, [3, 74, 129, 180, 221, 244, 295]),
  (1, 2, 2, [9, 27, 45, 61, 82, 100, 116, 137, 155, 167, 188, 206, 227, 252, 270, 282, 303, 321]),
  (1, 2, 3, [15, 33, 51, 67, 88, 106, 122, 143, 173, 194, 212, 233, 258, 288, 309, 327]),
  (1, 2, 4, [21, 39, 55, 94, 110, 149, 161, 200, 216, 239, 264, 276, 315, 331]),
  (1, 3, 1, [4, 75, 130, 181, 222, 245, 296]),
  (1, 3, 2, [10, 28, 46, 62, 83, 101, 117, 138, 156, 168, 189, 207, 228, 253, 271, 283, 304, 322]),
  (1, 3, 3, [16, 34, 68, 89, 123, 144, 174, 195, 234, 259, 289, 310]),
  (1, 3, 4, [22, 40, 56, 95, 111, 150, 162, 201, 217, 240, 265, 277, 316, 332]),
  (1, 4, 1, [6, 77, 132, 183, 224, 247, 298]),
  (1, 4, 2, [12, 30, 48, 64, 85, 103, 119, 140, 158, 170, 191, 209, 230, 255, 273, 285, 306, 324]),
  (1, 4, 3, [18, 36, 52, 70, 91, 107, 125, 146, 176, 197, 213, 236, 261, 291, 312, 328]),
  (2, 1, 1, [2, 25, 43, 59, 73, 80, 98, 114, 128, 135, 153, 165, 179, 186, 204, 220, 243, 250, 268, 280, 294, 301, 319]),
  (2, 3, 1, [5, 76, 131, 182, 223, 246, 297]),
  (2, 3, 2, [11, 29, 47, 63, 84, 102, 118, 139, 157, 169, 190, 208, 229, 254, 272, 284, 305, 323]),
  (2, 3, 3, [17, 35, 69, 90, 124, 145, 175, 196, 235, 260, 290, 311]),
  (2, 3, 4, [23, 41, 57, 96, 112, 151, 163, 202, 218, 241, 266, 278, 317, 333]),
  (2, 4, 1, [7, 78, 133, 184, 225, 248, 299]),
  (2, 4, 2, [13, 31, 49, 65, 86, 104, 120, 141, 159, 171, 192, 210, 231, 256, 274, 286, 307, 325]),
  (2, 4, 3, [19, 37, 53, 71, 92, 108, 126, 147, 177, 198, 214, 237, 262, 292, 313, 329])]

/-- The conditions on entries 1, 2, 3 of the row `c` when the first three digits of the row below
are k0, k1, k2. -/
def compat (f c k0 k1 k2 : ℕ) : Bool :=
  decide (dg c 1 = ne1 (dg c 0) (dg c 1) + ne1 (dg c 2) (dg c 1) + f / 2 % 2 + ne1 (k0) (dg c 1)) &&
    decide (dg c 2 = ne1 (dg c 1) (dg c 2) + ne1 (dg c 3) (dg c 2) + f / 4 % 2 + ne1 (k1) (dg c 2)) &&
    decide (dg c 3 = ne1 (dg c 2) (dg c 3) + ne1 (dg c 4) (dg c 3) + f / 8 % 2 + ne1 (k2) (dg c 3))

lemma R1_compat {f c d : ℕ} (h : R1 f c d = true) : compat f c (dg d 0) (dg d 1) (dg d 2) = true := by
  simp only [R1, compat, Bool.and_eq_true] at h ⊢
  tauto

lemma bk_perm : (List.range 334).Perm (BK.flatMap (fun b => b.2.2.2)) := by
  decide +kernel

lemma bk_dig : ∀ b ∈ BK, ∀ t' ∈ b.2.2.2,
    dg (rc t') 0 = b.1 ∧ dg (rc t') 1 = b.2.1 ∧ dg (rc t') 2 = b.2.2.1 := by
  decide +kernel

def bsucc (f c : ℕ) : List ℕ :=
  BK.flatMap (fun b => if compat f c b.1 b.2.1 b.2.2.1 = true then
    b.2.2.2.filter (fun t' => R1 f c (rc t')) else [])

lemma flatMap_filter (p : ℕ → Bool) (q : ℕ × ℕ × ℕ × List ℕ → Bool) :
    ∀ L : List (ℕ × ℕ × ℕ × List ℕ), (∀ b ∈ L, q b = false → ∀ t' ∈ b.2.2.2, p t' = false) →
      (L.flatMap (fun b => b.2.2.2)).filter p =
        L.flatMap (fun b => if q b = true then b.2.2.2.filter p else [])
  | [], _ => rfl
  | b :: L, h => by
    have ih := flatMap_filter p q L (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, ih]
    congr 1
    split_ifs with hq
    · rfl
    · rw [List.filter_eq_nil_iff]
      intro t' ht'
      simpa using h b List.mem_cons_self (by simpa using hq) t' ht'

lemma filter_perm_bsucc (f c : ℕ) :
    ((List.range 334).filter (fun t' => R1 f c (rc t'))).Perm (bsucc f c) := by
  refine (bk_perm.filter _).trans ?_
  rw [flatMap_filter (fun t' => R1 f c (rc t')) (fun b => compat f c b.1 b.2.1 b.2.2.1) BK]
  · rfl
  · intro b hb hq t' ht'
    by_contra hr
    simp only [Bool.not_eq_false] at hr
    have h1 := R1_compat hr
    obtain ⟨e0, e1, e2⟩ := bk_dig b hb t' ht'
    rw [e0, e1, e2] at h1
    rw [h1] at hq
    exact absurd hq (by decide)

def Lsucc (f t : ℕ) : List ℕ := if feas f (rc t) = true then bsucc f (rc t) else []

lemma succ_perm (f t : ℕ) :
    ((List.range 334).filter (fun t' => R1 f (rc t) (rc t'))).Perm (Lsucc f t) := by
  unfold Lsucc
  split_ifs with hfe
  · exact filter_perm_bsucc f (rc t)
  · rw [List.filter_eq_nil_iff.2]
    intro t' _ h1
    rw [R1_feas h1] at hfe
    exact absurd rfl hfe

lemma sum_ite_list (p : ℕ → Bool) (g : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map (fun x => if p x = true then g x else 0)).sum = ((l.filter p).map g).sum
  | [] => rfl
  | x :: l => by
    have ih := sum_ite_list p g l
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp [hx, ih]

/-- Entry i of a table stored as packed chunks of 64 bytes. -/
def lk (T : List ℕ) (i : ℕ) : ℕ := T.getD (i / 64) 0 / 2 ^ (8 * (i % 64)) % 256

set_option maxRecDepth 100000 in
def FE_0 : List (ℕ × ℕ) := [(0, 0), (0, 3), (0, 4), (0, 9), (0, 10), (0, 15), (0, 28), (0, 33), (0, 45), (0, 46), (0, 74), (0, 75), (0, 88), (0, 100), (0, 101), (0, 129), (0, 130), (0, 138), (0, 143), (0, 221), (0, 222), (0, 227), (0, 228), (0, 233), (0, 244), (0, 245), (0, 253), (0, 258), (1, 1), (1, 2), (1, 5), (1, 8), (1, 11), (1, 14), (1, 24), (1, 25), (1, 26), (1, 29), (1, 32), (1, 42), (1, 43), (1, 44), (1, 47), (1, 72), (1, 73), (1, 76), (1, 79), (1, 80), (1, 87), (1, 97), (1, 98), (1, 99), (1, 102), (1, 127), (1, 128), (1, 131), (1, 134), (1, 135), (1, 136), (1, 139), (1, 142), (1, 219), (1, 220), (1, 223), (1, 226), (1, 229), (1, 232), (1, 242)]

set_option maxRecDepth 100000 in
def SU_0 : List (List ℕ) := [[0], [], [993, 998, 1003, 1008, 1013, 995, 1002, 1005, 1012, 1015, 996, 1000, 1006, 1010, 1016], [928, 934, 937, 943, 948, 951, 957], [], [], [802, 808, 815, 821], [], [802, 808, 815, 821], [], [], [34, 35], [], [], [], [], [309, 318, 344, 310, 319, 345], [512, 532, 517, 518], [], [], [722, 723], [645, 653, 660, 670, 677], [], [], [], [850, 864, 881, 851, 865, 882], [1052, 1061, 1070, 1062, 1071], [], [1053, 1058, 1063, 1067, 1072, 1055, 1061, 1070, 1057, 1060, 1066, 1069, 1075, 1054, 1059, 1064, 1068, 1073, 1056, 1062, 1065, 1071, 1074], [1018, 1024, 1027, 1029, 1032, 1035, 1038, 1041, 1043, 1046, 1049, 1019, 1025, 1033, 1039, 1047, 1021, 1030, 1044, 1023, 1028, 1037, 1042, 1051, 1020, 1026, 1034, 1040, 1048, 1022, 1031, 1036, 1045, 1050], [993, 998, 1003, 1008, 1013, 995, 1002, 1005, 1012, 1015, 996, 1000, 1006, 1010, 1016], [], [], [], [], [], [], [802, 808, 815, 821], [], [729, 736, 745, 752], [], [], [], [], [], [34, 35], [455, 475], [], [483, 487], [], [], [154, 157], [], [390, 419, 391, 420], [354, 381, 355, 382], [309, 318, 344, 310, 319, 345], [], [], [486, 487], [512, 532, 517, 518], [361, 357, 363], [796, 798, 797], [760, 761, 763, 762], [722, 723], [537, 543, 547, 553, 557], [], [613, 620, 625, 633, 638], [926, 927]]

set_option maxRecDepth 100000 in
def FE_1 : List (ℕ × ℕ) := [(1, 243), (1, 246), (1, 249), (1, 250), (1, 251), (1, 254), (1, 257), (2, 4), (2, 6), (2, 9), (2, 10), (2, 12), (2, 18), (2, 28), (2, 30), (2, 36), (2, 45), (2, 46), (2, 48), (2, 75), (2, 77), (2, 91), (2, 100), (2, 101), (2, 103), (2, 130), (2, 132), (2, 138), (2, 140), (2, 146), (2, 222), (2, 224), (2, 227), (2, 228), (2, 230), (2, 236), (2, 245), (2, 247), (2, 253), (2, 255), (2, 261), (3, 1), (3, 5), (3, 7), (3, 11), (3, 13), (3, 19), (3, 24), (3, 29), (3, 31), (3, 37), (3, 42), (3, 47), (3, 49), (3, 72), (3, 76), (3, 78), (3, 79), (3, 92), (3, 97), (3, 102), (3, 104), (3, 127), (3, 131), (3, 133), (3, 134), (3, 139), (3, 141)]

set_option maxRecDepth 100000 in
def SU_1 : List (List ℕ) := [[892, 893], [850, 864, 881, 851, 865, 882], [], [], [1030, 1044, 1031, 1045], [1052, 1061, 1070, 1062, 1071], [902, 916, 898, 904, 907, 912, 918, 921], [], [993, 998, 1003, 1008, 1013, 995, 1002, 1005, 1012, 1015, 996, 1000, 1006, 1010, 1016], [], [], [], [928, 934, 937, 943, 948, 951, 957], [], [802, 808, 815, 821], [], [], [], [], [], [34, 35], [512, 532, 515, 518], [], [], [], [], [309, 318, 344, 310, 319, 345], [], [512, 532, 517, 518], [393, 399], [], [722, 723], [], [], [], [645, 653, 660, 670, 677, 647, 655, 662, 672, 679], [], [850, 864, 881, 851, 865, 882], [], [1052, 1061, 1070, 1062, 1071], [933, 939, 942, 947, 953, 956], [1018, 1024, 1027, 1029, 1032, 1035, 1038, 1041, 1043, 1046, 1049, 1019, 1025, 1033, 1039, 1047, 1021, 1030, 1044, 1023, 1028, 1037, 1042, 1051, 1020, 1026, 1034, 1040, 1048, 1022, 1031, 1036, 1045, 1050], [], [993, 998, 1003, 1008, 1013, 995, 1002, 1005, 1012, 1015, 996, 1000, 1006, 1010, 1016], [], [], [928, 934, 937, 943, 948, 951, 957], [], [], [802, 808, 815, 821], [], [], [], [], [], [], [34, 35], [], [512, 532, 515, 518], [], [], [], [354, 381, 355, 382], [], [309, 318, 344, 310, 319, 345], [], [], [512, 532, 517, 518]]

set_option maxRecDepth 100000 in
def FE_2 : List (ℕ × ℕ) := [(3, 147), (3, 219), (3, 223), (3, 225), (3, 229), (3, 231), (3, 237), (3, 242), (3, 246), (3, 248), (3, 249), (3, 254), (3, 256), (3, 262), (4, 9), (4, 15), (4, 21), (4, 22), (4, 27), (4, 28), (4, 33), (4, 39), (4, 40), (4, 45), (4, 55), (4, 56), (4, 88), (4, 94), (4, 95), (4, 100), (4, 110), (4, 111), (4, 137), (4, 138), (4, 143), (4, 149), (4, 150), (4, 227), (4, 233), (4, 239), (4, 240), (4, 252), (4, 253), (4, 258), (4, 264), (4, 265), (5, 1), (5, 2), (5, 14), (5, 20), (5, 23), (5, 26), (5, 29), (5, 32), (5, 38), (5, 41), (5, 54), (5, 57), (5, 72), (5, 73), (5, 87), (5, 93), (5, 96), (5, 109), (5, 112), (5, 127), (5, 128), (5, 136)]

set_option maxRecDepth 100000 in
def SU_2 : List (List ℕ) := [[393, 399], [760, 761, 763, 762], [], [722, 723], [], [], [645, 653, 660, 670, 677, 647, 655, 662, 672, 679], [892, 893], [], [850, 864, 881, 851, 865, 882], [], [], [1052, 1061, 1070, 1062, 1071], [933, 939, 942, 947, 953, 956], [], [], [], [928, 934, 937, 943, 948, 951, 957], [802, 808, 815, 821], [], [], [], [], [], [], [802, 808, 815, 821], [], [], [512, 532, 517, 516], [], [], [257, 261], [512, 532], [], [], [], [392, 398], [], [], [], [645, 653, 660, 670, 677, 646, 654, 661, 671, 678], [1052], [], [], [], [932, 938, 941, 946, 952, 955], [], [], [], [], [928, 934, 937, 943, 948, 951, 957], [], [], [], [], [], [], [802, 808, 815, 821], [35], [], [432], [486, 484], [512, 532, 517, 516], [224, 225, 229], [257, 261], [310, 319, 345], [], [434]]

set_option maxRecDepth 100000 in
def FE_3 : List (ℕ × ℕ) := [(5, 139), (5, 142), (5, 148), (5, 151), (5, 219), (5, 220), (5, 232), (5, 238), (5, 241), (5, 242), (5, 243), (5, 251), (5, 254), (5, 257), (5, 263), (5, 266), (6, 9), (6, 16), (6, 18), (6, 22), (6, 27), (6, 28), (6, 30), (6, 34), (6, 36), (6, 40), (6, 45), (6, 56), (6, 89), (6, 91), (6, 95), (6, 100), (6, 111), (6, 137), (6, 138), (6, 140), (6, 144), (6, 146), (6, 150), (6, 227), (6, 234), (6, 236), (6, 240), (6, 252), (6, 253), (6, 255), (6, 259), (6, 261), (6, 265), (7, 1), (7, 17), (7, 19), (7, 23), (7, 29), (7, 31), (7, 35), (7, 37), (7, 41), (7, 57), (7, 72), (7, 90), (7, 92), (7, 96), (7, 112), (7, 127), (7, 139), (7, 141), (7, 145)]

set_option maxRecDepth 100000 in
def SU_3 : List (List ℕ) := [[], [286, 290], [361, 356, 362], [392, 398], [], [], [538, 544, 548, 554, 558], [612, 619, 624, 632, 637], [645, 653, 660, 670, 677, 646, 654, 661, 671, 678], [851, 865, 882], [], [971, 984], [], [832, 836, 838, 841, 845, 847], [902, 916, 897, 903, 906, 911, 917, 920], [932, 938, 941, 946, 952, 955], [], [928, 934, 937, 943, 948, 951, 957], [], [], [], [], [], [], [], [], [], [], [512, 532, 515, 518], [460], [], [], [], [], [], [], [393, 399], [313, 321], [], [], [645, 653, 660, 670, 677, 647, 655, 662, 672, 679], [565, 574, 582, 594, 602], [], [], [], [], [933, 939, 942, 947, 953, 956], [859, 867, 870, 876, 884, 887], [], [], [928, 934, 937, 943, 948, 951, 957], [], [], [], [], [], [], [], [], [], [512, 532, 515, 518], [460], [], [], [], [], [], [393, 399]]

set_option maxRecDepth 100000 in
def FE_4 : List (ℕ × ℕ) := [(7, 147), (7, 151), (7, 219), (7, 235), (7, 237), (7, 241), (7, 242), (7, 254), (7, 256), (7, 260), (7, 262), (7, 266), (8, 3), (8, 4), (8, 28), (8, 45), (8, 46), (8, 61), (8, 62), (8, 67), (8, 83), (8, 88), (8, 100), (8, 101), (8, 116), (8, 117), (8, 122), (8, 138), (8, 167), (8, 168), (8, 173), (8, 221), (8, 222), (8, 253), (8, 282), (8, 283), (8, 288), (9, 1), (9, 2), (9, 5), (9, 26), (9, 29), (9, 42), (9, 43), (9, 44), (9, 47), (9, 58), (9, 59), (9, 60), (9, 63), (9, 66), (9, 79), (9, 80), (9, 81), (9, 84), (9, 87), (9, 97), (9, 98), (9, 99), (9, 102), (9, 113), (9, 114), (9, 115), (9, 118), (9, 121), (9, 136), (9, 139), (9, 164)]

set_option maxRecDepth 100000 in
def SU_4 : List (List ℕ) := [[313, 321], [], [], [645, 653, 660, 670, 677, 647, 655, 662, 672, 679], [565, 574, 582, 594, 602], [], [], [], [], [933, 939, 942, 947, 953, 956], [859, 867, 870, 876, 884, 887], [], [], [853, 860, 864, 871, 877, 881, 888, 854, 861, 865, 872, 878, 882, 889], [], [], [], [802, 808, 815, 821], [], [], [512, 532, 517, 516, 515, 518], [], [], [], [], [], [], [392, 398, 393, 399], [512, 532], [], [], [], [563, 572, 580, 592, 600, 564, 573, 581, 593, 601], [932, 938, 941, 946, 952, 955, 933, 939, 942, 947, 953, 956], [1052], [], [], [], [], [853, 860, 864, 871, 877, 881, 888, 854, 861, 865, 872, 878, 882, 889], [], [], [], [], [], [], [729, 736, 745, 752], [], [], [], [], [], [], [486, 484, 483, 487], [512, 532, 517, 516, 515, 518], [358, 361, 360, 363], [], [], [7], [], [], [], [154, 156], [], [224, 226, 228], [356, 362, 357, 363], [392, 398, 393, 399], [455, 475]]

set_option maxRecDepth 100000 in
def FE_5 : List (ℕ × ℕ) := [(9, 165), (9, 166), (9, 169), (9, 172), (9, 219), (9, 220), (9, 223), (9, 251), (9, 254), (9, 279), (9, 280), (9, 281), (9, 284), (9, 287), (10, 4), (10, 6), (10, 28), (10, 30), (10, 45), (10, 46), (10, 48), (10, 61), (10, 62), (10, 64), (10, 70), (10, 83), (10, 85), (10, 91), (10, 100), (10, 101), (10, 103), (10, 116), (10, 117), (10, 119), (10, 125), (10, 138), (10, 140), (10, 167), (10, 168), (10, 170), (10, 176), (10, 222), (10, 224), (10, 253), (10, 255), (10, 282), (10, 283), (10, 285), (10, 291), (11, 1), (11, 5), (11, 7), (11, 29), (11, 31), (11, 42), (11, 47), (11, 49), (11, 58), (11, 63), (11, 65), (11, 71), (11, 79), (11, 84), (11, 86), (11, 92), (11, 97), (11, 102), (11, 104)]

set_option maxRecDepth 100000 in
def SU_5 : List (List ℕ) := [[], [427, 433, 434], [], [479, 485, 481, 487], [646, 654, 661, 671, 678, 647, 655, 662, 672, 679], [612, 619, 624, 632, 637, 613, 620, 625, 633, 638], [563, 572, 580, 592, 600, 564, 573, 581, 593, 601], [897, 903, 906, 911, 917, 920, 898, 904, 907, 912, 918, 921], [932, 938, 941, 946, 952, 955, 933, 939, 942, 947, 953, 956], [992], [], [965, 970, 972, 978, 983, 985, 971, 984], [], [1024, 1029, 1032, 1038, 1043, 1046, 1026, 1034, 1040, 1048, 1031, 1045], [], [853, 860, 864, 871, 877, 881, 888, 854, 861, 865, 872, 878, 882, 889], [], [], [], [], [], [], [], [], [802, 808, 815, 821], [], [512, 532, 517, 516, 515, 518], [396, 399], [], [], [], [], [], [], [258, 260], [], [392, 398, 393, 399], [], [], [], [512, 532, 514, 518], [], [563, 572, 580, 592, 600, 564, 573, 581, 593, 601], [], [932, 938, 941, 946, 952, 955, 933, 939, 942, 947, 953, 956], [], [], [], [1052, 1059, 1064, 1068, 1073, 1062, 1071], [], [], [853, 860, 864, 871, 877, 881, 888, 854, 861, 865, 872, 878, 882, 889], [], [], [], [], [], [], [], [], [802, 808, 815, 821], [], [], [512, 532, 517, 516, 515, 518], [396, 399], [], [], []]

set_option maxRecDepth 100000 in
def FE_6 : List (ℕ × ℕ) := [(11, 113), (11, 118), (11, 120), (11, 126), (11, 139), (11, 141), (11, 164), (11, 169), (11, 171), (11, 177), (11, 219), (11, 223), (11, 225), (11, 254), (11, 256), (11, 279), (11, 284), (11, 286), (11, 292), (12, 27), (12, 28), (12, 45), (12, 51), (12, 55), (12, 56), (12, 61), (12, 67), (12, 82), (12, 83), (12, 88), (12, 94), (12, 95), (12, 100), (12, 106), (12, 110), (12, 111), (12, 116), (12, 122), (12, 137), (12, 138), (12, 167), (12, 173), (12, 252), (12, 253), (12, 282), (12, 288), (13, 1), (13, 2), (13, 26), (13, 29), (13, 50), (13, 54), (13, 57), (13, 66), (13, 81), (13, 84), (13, 87), (13, 93), (13, 96), (13, 105), (13, 109), (13, 112), (13, 121), (13, 136), (13, 139), (13, 172), (13, 219), (13, 220)]

set_option maxRecDepth 100000 in
def SU_6 : List (List ℕ) := [[], [], [], [258, 260], [], [392, 398, 393, 399], [], [], [], [512, 532, 514, 518], [612, 619, 624, 632, 637, 613, 620, 625, 633, 638], [], [563, 572, 580, 592, 600, 564, 573, 581, 593, 601], [], [932, 938, 941, 946, 952, 955, 933, 939, 942, 947, 953, 956], [], [], [], [1052, 1059, 1064, 1068, 1073, 1062, 1071], [], [], [], [], [], [], [], [], [512, 532], [], [], [], [395, 398], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [854, 861, 865, 872, 878, 882, 889], [], [], [], [], [], [], [], [430, 434, 431], [], [288, 290], [358, 361, 359, 362], [395, 398], [224, 226], [], [], [155], [289], [], [428], [564, 573, 581, 593, 601], []]

set_option maxRecDepth 100000 in
def FE_7 : List (ℕ × ℕ) := [(13, 251), (13, 254), (13, 287), (14, 27), (14, 28), (14, 30), (14, 45), (14, 52), (14, 56), (14, 61), (14, 68), (14, 70), (14, 82), (14, 83), (14, 85), (14, 89), (14, 91), (14, 95), (14, 100), (14, 107), (14, 111), (14, 116), (14, 123), (14, 125), (14, 137), (14, 138), (14, 140), (14, 167), (14, 174), (14, 176), (14, 252), (14, 253), (14, 255), (14, 282), (14, 289), (14, 291), (15, 1), (15, 29), (15, 31), (15, 53), (15, 57), (15, 69), (15, 71), (15, 84), (15, 86), (15, 90), (15, 92), (15, 96), (15, 108), (15, 112), (15, 124), (15, 126), (15, 139), (15, 141), (15, 175), (15, 177), (15, 219), (15, 254), (15, 256), (15, 290), (15, 292), (16, 3), (16, 4), (16, 9), (16, 10), (16, 15), (16, 88), (16, 129)]

set_option maxRecDepth 100000 in
def SU_7 : List (List ℕ) := [[835, 844], [], [966, 973, 979, 986], [], [], [], [], [802, 808, 815, 821], [], [], [802, 808, 815, 821], [], [], [], [], [396, 399], [317, 321], [], [], [258], [], [], [258, 260], [188], [], [], [], [], [512, 532, 514, 518], [457], [], [], [], [], [1052, 1059, 1064, 1068, 1073, 1062, 1071], [999, 1004, 1009, 1014], [], [], [], [802, 808, 815, 821], [], [802, 808, 815, 821], [], [], [], [396, 399], [317, 321], [], [258], [], [258, 260], [188], [], [], [512, 532, 514, 518], [457], [], [], [], [1052, 1059, 1064, 1068, 1073, 1062, 1071], [999, 1004, 1009, 1014], [], [], [653, 660, 670, 677], [], [], [], []]

set_option maxRecDepth 100000 in
def FE_8 : List (ℕ × ℕ) := [(16, 130), (16, 138), (16, 143), (16, 180), (16, 181), (16, 189), (16, 194), (16, 206), (16, 207), (16, 244), (16, 245), (16, 253), (16, 258), (16, 295), (16, 296), (16, 304), (16, 309), (16, 321), (16, 322), (17, 1), (17, 2), (17, 5), (17, 8), (17, 11), (17, 14), (17, 79), (17, 80), (17, 87), (17, 127), (17, 128), (17, 131), (17, 134), (17, 135), (17, 136), (17, 139), (17, 142), (17, 178), (17, 179), (17, 182), (17, 185), (17, 186), (17, 187), (17, 190), (17, 193), (17, 203), (17, 204), (17, 205), (17, 208), (17, 242), (17, 243), (17, 246), (17, 249), (17, 250), (17, 251), (17, 254), (17, 257), (17, 293), (17, 294), (17, 297), (17, 300), (17, 301), (17, 302), (17, 305), (17, 308), (17, 318), (17, 319), (17, 320), (17, 323)]

set_option maxRecDepth 100000 in
def SU_8 : List (List ℕ) := [[39, 40], [262], [], [], [309, 314, 344, 310, 315, 345], [512, 532, 516, 515], [], [512, 532], [], [], [588, 608, 589, 609], [814, 827], [], [], [850, 860, 871, 877, 888, 851, 861, 872, 878, 889], [1052, 1060, 1066, 1069, 1075, 1065, 1074], [], [1052], [], [], [], [], [543, 547, 553, 557], [], [620, 625, 633, 638], [], [], [228], [], [], [39, 40], [], [], [231], [262], [84, 86], [390, 419, 391, 420], [354, 381, 355, 382], [309, 314, 344, 310, 315, 345], [], [], [484, 483], [512, 532, 516, 515], [358, 357, 360], [455, 475], [], [427, 429, 431], [], [], [], [588, 608, 589, 609], [], [], [780, 794], [814, 827], [629, 642, 631, 644], [926, 927], [892, 893], [850, 860, 871, 877, 888, 851, 861, 872, 878, 889], [], [], [1028, 1037, 1042, 1051, 1036, 1050], [1052, 1060, 1066, 1069, 1075, 1065, 1074], [899, 908, 913, 922, 898, 901, 907, 910, 912, 915, 921, 924], [992], [], [965, 967, 972, 974, 978, 980, 985, 987, 968, 976, 981, 989], []]

set_option maxRecDepth 100000 in
def FE_9 : List (ℕ × ℕ) := [(18, 4), (18, 6), (18, 9), (18, 10), (18, 12), (18, 18), (18, 91), (18, 130), (18, 132), (18, 138), (18, 140), (18, 146), (18, 181), (18, 183), (18, 189), (18, 191), (18, 197), (18, 206), (18, 207), (18, 209), (18, 245), (18, 247), (18, 253), (18, 255), (18, 261), (18, 296), (18, 298), (18, 304), (18, 306), (18, 312), (18, 321), (18, 322), (18, 324), (19, 1), (19, 5), (19, 7), (19, 11), (19, 13), (19, 19), (19, 79), (19, 92), (19, 127), (19, 131), (19, 133), (19, 134), (19, 139), (19, 141), (19, 147), (19, 178), (19, 182), (19, 184), (19, 185), (19, 190), (19, 192), (19, 198), (19, 203), (19, 208), (19, 210), (19, 242), (19, 246), (19, 248), (19, 249), (19, 254), (19, 256), (19, 262), (19, 293), (19, 297), (19, 299)]

set_option maxRecDepth 100000 in
def SU_9 : List (List ℕ) := [[], [], [], [], [], [653, 660, 670, 677, 655, 662, 672, 679], [260], [], [39, 40], [], [262], [121], [], [309, 314, 344, 310, 315, 345], [], [512, 532, 516, 515], [393, 396], [], [], [], [], [588, 608, 589, 609], [], [814, 827], [669, 686], [], [850, 860, 871, 877, 888, 851, 861, 872, 878, 889], [], [1052, 1060, 1066, 1069, 1075, 1065, 1074], [933, 936, 942, 945, 947, 950, 956, 959], [], [], [], [], [], [], [], [], [653, 660, 670, 677, 655, 662, 672, 679], [], [260], [], [], [39, 40], [], [], [262], [121], [354, 381, 355, 382], [], [309, 314, 344, 310, 315, 345], [], [], [512, 532, 516, 515], [393, 396], [], [], [], [], [], [588, 608, 589, 609], [], [], [814, 827], [669, 686], [892, 893], [], [850, 860, 871, 877, 888, 851, 861, 872, 878, 889]]

set_option maxRecDepth 100000 in
def FE_10 : List (ℕ × ℕ) := [(19, 300), (19, 305), (19, 307), (19, 313), (19, 318), (19, 323), (19, 325), (20, 9), (20, 15), (20, 21), (20, 22), (20, 88), (20, 94), (20, 95), (20, 137), (20, 138), (20, 143), (20, 149), (20, 150), (20, 188), (20, 189), (20, 194), (20, 200), (20, 201), (20, 206), (20, 216), (20, 217), (20, 252), (20, 253), (20, 258), (20, 264), (20, 265), (20, 303), (20, 304), (20, 309), (20, 315), (20, 316), (20, 321), (20, 331), (20, 332), (21, 1), (21, 2), (21, 14), (21, 20), (21, 23), (21, 87), (21, 93), (21, 96), (21, 127), (21, 128), (21, 136), (21, 139), (21, 142), (21, 148), (21, 151), (21, 178), (21, 179), (21, 187), (21, 190), (21, 193), (21, 199), (21, 202), (21, 215), (21, 218), (21, 242), (21, 243), (21, 251), (21, 254)]

set_option maxRecDepth 100000 in
def SU_10 : List (List ℕ) := [[], [], [1052, 1060, 1066, 1069, 1075, 1065, 1074], [933, 936, 942, 945, 947, 950, 956, 959], [], [], [], [], [], [], [653, 660, 670, 677, 654, 661, 671, 678], [], [], [259, 261], [], [], [], [], [120], [512, 532], [], [], [], [392, 395], [], [], [512, 532, 513, 516], [], [], [], [], [668, 685], [1052], [], [], [], [932, 935, 941, 944, 946, 949, 955, 958], [], [], [1052, 1058, 1063, 1067, 1072, 1060, 1066, 1069, 1075], [], [], [544, 548, 554, 558], [619, 624, 632, 637], [653, 660, 670, 677, 654, 661, 671, 678], [158], [227, 229], [259, 261], [40], [], [160], [], [9], [84, 85], [120], [310, 315, 345], [], [430, 431], [], [286, 288], [358, 356, 359], [392, 395], [479, 482, 480, 484], [512, 532, 513, 516], [589, 609], [], [705, 718], []]

set_option maxRecDepth 100000 in
def FE_11 : List (ℕ × ℕ) := [(21, 257), (21, 263), (21, 266), (21, 293), (21, 294), (21, 302), (21, 305), (21, 308), (21, 314), (21, 317), (21, 330), (21, 333), (22, 9), (22, 16), (22, 18), (22, 22), (22, 89), (22, 91), (22, 95), (22, 137), (22, 138), (22, 140), (22, 144), (22, 146), (22, 150), (22, 188), (22, 189), (22, 191), (22, 195), (22, 197), (22, 201), (22, 206), (22, 217), (22, 252), (22, 253), (22, 255), (22, 259), (22, 261), (22, 265), (22, 303), (22, 304), (22, 306), (22, 310), (22, 312), (22, 316), (22, 321), (22, 332), (23, 1), (23, 17), (23, 19), (23, 23), (23, 90), (23, 92), (23, 96), (23, 127), (23, 139), (23, 141), (23, 145), (23, 147), (23, 151), (23, 178), (23, 190), (23, 192), (23, 196), (23, 198), (23, 202), (23, 218), (23, 242)]

set_option maxRecDepth 100000 in
def SU_11 : List (List ℕ) := [[552, 562], [629, 642, 630, 643], [668, 685], [851, 861, 872, 878, 889], [], [975, 988, 968, 976, 981, 989], [], [832, 834, 838, 840, 841, 843, 847, 849], [899, 908, 913, 922, 897, 900, 906, 909, 911, 914, 920, 923], [932, 935, 941, 944, 946, 949, 955, 958], [1024, 1027, 1032, 1035, 1038, 1041, 1046, 1049, 1025, 1033, 1039, 1047, 1028, 1037, 1042, 1051], [1052, 1058, 1063, 1067, 1072, 1060, 1066, 1069, 1075], [], [653, 660, 670, 677, 655, 662, 672, 679], [574, 582, 594, 602], [], [260], [191], [], [], [], [], [121], [42], [], [], [], [], [393, 396], [313, 317], [], [], [], [], [], [], [669, 686], [591, 611], [], [], [], [], [933, 936, 942, 945, 947, 950, 956, 959], [859, 863, 870, 874, 876, 880, 887, 891], [], [], [], [], [653, 660, 670, 677, 655, 662, 672, 679], [574, 582, 594, 602], [], [260], [191], [], [], [], [], [121], [42], [], [], [], [], [393, 396], [313, 317], [], [], []]

set_option maxRecDepth 100000 in
def FE_12 : List (ℕ × ℕ) := [(23, 254), (23, 256), (23, 260), (23, 262), (23, 266), (23, 293), (23, 305), (23, 307), (23, 311), (23, 313), (23, 317), (23, 333), (24, 3), (24, 4), (24, 83), (24, 88), (24, 138), (24, 155), (24, 156), (24, 167), (24, 168), (24, 173), (24, 189), (24, 206), (24, 207), (24, 253), (24, 270), (24, 271), (24, 282), (24, 283), (24, 288), (24, 304), (24, 321), (24, 322), (25, 1), (25, 2), (25, 5), (25, 79), (25, 80), (25, 81), (25, 84), (25, 87), (25, 136), (25, 139), (25, 152), (25, 153), (25, 154), (25, 157), (25, 164), (25, 165), (25, 166), (25, 169), (25, 172), (25, 187), (25, 190), (25, 203), (25, 204), (25, 205), (25, 208), (25, 251), (25, 254), (25, 267), (25, 268), (25, 269), (25, 272), (25, 279), (25, 280), (25, 281)]

set_option maxRecDepth 100000 in
def SU_12 : List (List ℕ) := [[], [], [669, 686], [591, 611], [], [], [], [], [933, 936, 942, 945, 947, 950, 956, 959], [859, 863, 870, 874, 876, 880, 887, 891], [], [], [], [572, 580, 592, 600, 573, 581, 593, 601], [259, 261, 260], [], [120, 121], [512, 532], [], [], [], [], [392, 395, 393, 396], [], [], [668, 685, 669, 686], [1052], [], [], [], [], [932, 935, 941, 944, 946, 949, 955, 958, 933, 936, 942, 945, 947, 950, 956, 959], [], [], [654, 661, 671, 678, 655, 662, 672, 679], [619, 624, 632, 637, 620, 625, 633, 638], [572, 580, 592, 600, 573, 581, 593, 601], [], [], [227, 229, 228], [259, 261, 260], [82], [85, 86], [120, 121], [455, 475], [], [427, 433], [], [], [], [159], [], [230], [356, 359, 357, 360], [392, 395, 393, 396], [], [], [], [], [630, 643, 631, 644], [668, 685, 669, 686], [992], [], [965, 970, 972, 978, 983, 985], [], [], [], [704, 717]]

set_option maxRecDepth 100000 in
def FE_13 : List (ℕ × ℕ) := [(25, 284), (25, 287), (25, 302), (25, 305), (25, 318), (25, 319), (25, 320), (25, 323), (26, 4), (26, 6), (26, 83), (26, 85), (26, 91), (26, 138), (26, 140), (26, 155), (26, 156), (26, 158), (26, 167), (26, 168), (26, 170), (26, 176), (26, 189), (26, 191), (26, 206), (26, 207), (26, 209), (26, 253), (26, 255), (26, 270), (26, 271), (26, 273), (26, 282), (26, 283), (26, 285), (26, 291), (26, 304), (26, 306), (26, 321), (26, 322), (26, 324), (27, 1), (27, 5), (27, 7), (27, 79), (27, 84), (27, 86), (27, 92), (27, 139), (27, 141), (27, 152), (27, 157), (27, 159), (27, 164), (27, 169), (27, 171), (27, 177), (27, 190), (27, 192), (27, 203), (27, 208), (27, 210), (27, 254), (27, 256), (27, 267), (27, 272), (27, 274), (27, 279)]

set_option maxRecDepth 100000 in
def SU_13 : List (List ℕ) := [[], [779, 793], [897, 900, 906, 909, 911, 914, 920, 923, 898, 901, 907, 910, 912, 915, 921, 924], [932, 935, 941, 944, 946, 949, 955, 958, 933, 936, 942, 945, 947, 950, 956, 959], [], [], [], [], [], [572, 580, 592, 600, 573, 581, 593, 601], [], [259, 261, 260], [117], [], [120, 121], [], [], [], [], [], [], [], [], [392, 395, 393, 396], [], [], [], [], [668, 685, 669, 686], [], [], [], [], [], [], [], [], [932, 935, 941, 944, 946, 949, 955, 958, 933, 936, 942, 945, 947, 950, 956, 959], [], [], [], [619, 624, 632, 637, 620, 625, 633, 638], [], [572, 580, 592, 600, 573, 581, 593, 601], [], [], [259, 261, 260], [117], [], [120, 121], [], [], [], [], [], [], [], [], [392, 395, 393, 396], [], [], [], [], [668, 685, 669, 686], [], [], [], []]

set_option maxRecDepth 100000 in
def FE_14 : List (ℕ × ℕ) := [(27, 284), (27, 286), (27, 292), (27, 305), (27, 307), (27, 318), (27, 323), (27, 325), (28, 82), (28, 83), (28, 88), (28, 94), (28, 95), (28, 137), (28, 138), (28, 155), (28, 161), (28, 162), (28, 167), (28, 173), (28, 188), (28, 189), (28, 206), (28, 212), (28, 216), (28, 217), (28, 252), (28, 253), (28, 270), (28, 276), (28, 277), (28, 282), (28, 288), (28, 303), (28, 304), (28, 321), (28, 327), (28, 331), (28, 332), (29, 1), (29, 2), (29, 81), (29, 84), (29, 87), (29, 93), (29, 96), (29, 136), (29, 139), (29, 160), (29, 163), (29, 172), (29, 187), (29, 190), (29, 211), (29, 215), (29, 218), (29, 251), (29, 254), (29, 275), (29, 278), (29, 287), (29, 302), (29, 305), (29, 326), (29, 330), (29, 333), (30, 82), (30, 83)]

set_option maxRecDepth 100000 in
def SU_14 : List (List ℕ) := [[], [], [], [], [932, 935, 941, 944, 946, 949, 955, 958, 933, 936, 942, 945, 947, 950, 956, 959], [], [], [], [], [], [], [], [116], [], [], [], [], [512, 532, 513], [], [], [], [], [], [], [], [], [], [], [], [], [1052, 1058, 1063, 1067, 1072], [], [], [], [], [], [], [], [], [573, 581, 593, 601], [], [156, 157], [], [6], [81], [116], [8], [], [479, 485, 480], [512, 532, 513], [], [287], [], [479, 482, 481], [], [], [551, 561], [], [1024, 1029, 1032, 1038, 1043, 1046, 1025, 1033, 1039, 1047], [1052, 1058, 1063, 1067, 1072], [], [833, 839, 842, 848], [], [1024, 1027, 1032, 1035, 1038, 1041, 1046, 1049, 1026, 1034, 1040, 1048], [], [], [], []]

set_option maxRecDepth 100000 in
def FE_15 : List (ℕ × ℕ) := [(30, 85), (30, 89), (30, 91), (30, 95), (30, 137), (30, 138), (30, 140), (30, 155), (30, 162), (30, 167), (30, 174), (30, 176), (30, 188), (30, 189), (30, 191), (30, 206), (30, 213), (30, 217), (30, 252), (30, 253), (30, 255), (30, 270), (30, 277), (30, 282), (30, 289), (30, 291), (30, 303), (30, 304), (30, 306), (30, 321), (30, 328), (30, 332), (31, 1), (31, 84), (31, 86), (31, 90), (31, 92), (31, 96), (31, 139), (31, 141), (31, 163), (31, 175), (31, 177), (31, 190), (31, 192), (31, 214), (31, 218), (31, 254), (31, 256), (31, 278), (31, 290), (31, 292), (31, 305), (31, 307), (31, 329), (31, 333)]

set_option maxRecDepth 100000 in
def SU_15 : List (List ℕ) := [[], [117], [37], [], [], [], [], [], [], [], [], [], [], [], [], [], [512, 532, 514], [], [], [], [], [], [], [], [], [], [], [], [], [], [1052, 1059, 1064, 1068, 1073], [], [], [], [], [117], [37], [], [], [], [], [], [], [], [], [512, 532, 514], [], [], [], [], [], [], [], [], [1052, 1059, 1064, 1068, 1073], []]

/-- The feasible states (flags, row index), flags first. -/
def FE : List (ℕ × ℕ) := FE_0 ++ (FE_1 ++ (FE_2 ++ (FE_3 ++ (FE_4 ++ (FE_5 ++ (FE_6 ++ (FE_7 ++ (FE_8 ++ (FE_9 ++ (FE_10 ++ (FE_11 ++ (FE_12 ++ (FE_13 ++ (FE_14 ++ (FE_15)))))))))))))))

/-- For each feasible state, the indices of its feasible successors. -/
def SU : List (List ℕ) := SU_0 ++ (SU_1 ++ (SU_2 ++ (SU_3 ++ (SU_4 ++ (SU_5 ++ (SU_6 ++ (SU_7 ++ (SU_8 ++ (SU_9 ++ (SU_10 ++ (SU_11 ++ (SU_12 ++ (SU_13 ++ (SU_14 ++ (SU_15)))))))))))))))

def fe (i : ℕ) : ℕ × ℕ := FE.getD i (0, 0)

/-- The successor certificate, checked state by state. -/
def certOK : List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | q :: E, L :: S =>
    feas q.1 (rc q.2) && L.all (fun j => decide (j < 1076)) &&
      decide (((Lsucc q.1 q.2).filter (fun t' => feas (flc (rc q.2) (rc t')) (rc t'))).map
        (fun t' => (flc (rc q.2) (rc t'), t')) = L.map fe) && certOK E S
  | _, _ => false

lemma certOK_append : ∀ (A : List (ℕ × ℕ)) (C : List (List ℕ)) (B : List (ℕ × ℕ))
    (D : List (List ℕ)), certOK A C = true → certOK B D = true → certOK (A ++ B) (C ++ D) = true
  | [], [], _, _, _, h => h
  | q :: A, L :: C, B, D, h1, h2 => by
    simp only [List.cons_append, certOK, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, certOK_append A C B D h1.2 h2⟩
  | [], _ :: _, _, _, h, _ => by simp [certOK] at h
  | _ :: _, [], _, _, h, _ => by simp [certOK] at h

lemma certOK_spec : ∀ (E : List (ℕ × ℕ)) (S : List (List ℕ)), certOK E S = true →
    E.length = S.length ∧ ∀ j < E.length, feas (E.getD j (0, 0)).1 (rc (E.getD j (0, 0)).2) = true ∧
      (S.getD j []).all (fun j => decide (j < 1076)) = true ∧
      ((Lsucc (E.getD j (0, 0)).1 (E.getD j (0, 0)).2).filter
        (fun t' => feas (flc (rc (E.getD j (0, 0)).2) (rc t')) (rc t'))).map
        (fun t' => (flc (rc (E.getD j (0, 0)).2) (rc t'), t')) = (S.getD j []).map fe
  | [], [], _ => by simp
  | q :: E, L :: S, h => by
    simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨hl, hs⟩ := certOK_spec E S h4
    refine ⟨by simp [hl], fun j hj => ?_⟩
    rcases j with _ | j
    · exact ⟨h1, h2, h3⟩
    · simp only [List.length_cons] at hj
      simpa using hs j (by omega)
  | [], _ :: _, h => by simp [certOK] at h
  | _ :: _, [], h => by simp [certOK] at h

lemma cert_0 : certOK FE_0 SU_0 = true := by
  decide +kernel

lemma cert_1 : certOK FE_1 SU_1 = true := by
  decide +kernel

lemma cert_2 : certOK FE_2 SU_2 = true := by
  decide +kernel

lemma cert_3 : certOK FE_3 SU_3 = true := by
  decide +kernel

lemma cert_4 : certOK FE_4 SU_4 = true := by
  decide +kernel

lemma cert_5 : certOK FE_5 SU_5 = true := by
  decide +kernel

lemma cert_6 : certOK FE_6 SU_6 = true := by
  decide +kernel

lemma cert_7 : certOK FE_7 SU_7 = true := by
  decide +kernel

lemma cert_8 : certOK FE_8 SU_8 = true := by
  decide +kernel

lemma cert_9 : certOK FE_9 SU_9 = true := by
  decide +kernel

lemma cert_10 : certOK FE_10 SU_10 = true := by
  decide +kernel

lemma cert_11 : certOK FE_11 SU_11 = true := by
  decide +kernel

lemma cert_12 : certOK FE_12 SU_12 = true := by
  decide +kernel

lemma cert_13 : certOK FE_13 SU_13 = true := by
  decide +kernel

lemma cert_14 : certOK FE_14 SU_14 = true := by
  decide +kernel

lemma cert_15 : certOK FE_15 SU_15 = true := by
  decide +kernel

lemma cert : certOK FE SU = true := by
  unfold FE SU
  exact certOK_append _ _ _ _ cert_0 (certOK_append _ _ _ _ cert_1 (certOK_append _ _ _ _ cert_2 (certOK_append _ _ _ _ cert_3 (certOK_append _ _ _ _ cert_4 (certOK_append _ _ _ _ cert_5 (certOK_append _ _ _ _ cert_6 (certOK_append _ _ _ _ cert_7 (certOK_append _ _ _ _ cert_8 (certOK_append _ _ _ _ cert_9 (certOK_append _ _ _ _ cert_10 (certOK_append _ _ _ _ cert_11 (certOK_append _ _ _ _ cert_12 (certOK_append _ _ _ _ cert_13 (certOK_append _ _ _ _ cert_14 (cert_15)))))))))))))))

lemma FE_len : FE.length = 1076 := by decide +kernel

/-- Level 0 of the table, checked state by state. -/
def lvl0OK (T : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, q :: E => decide (lk T i = if R0 q.1 (rc q.2) = true then 1 else 0) && lvl0OK T (i + 1) E

/-- Level k + 1 of the table from level k, checked state by state. -/
def lvlOK (T T' : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, L :: S => decide (lk T' i = (L.map (lk T)).sum) && lvlOK T T' (i + 1) S

lemma lvl0OK_spec (T : List ℕ) : ∀ (E : List (ℕ × ℕ)) (i : ℕ), lvl0OK T i E = true →
    ∀ j < E.length, lk T (i + j) = if R0 (E.getD j (0, 0)).1 (rc (E.getD j (0, 0)).2) = true then 1 else 0
  | [], _, _ => by simp
  | q :: E, i, h => by
    simp only [lvl0OK, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases j with _ | j
    · simpa using h.1
    · simp only [List.length_cons] at hj
      have := lvl0OK_spec T E (i + 1) h.2 j (by omega)
      rw [show i + (j + 1) = i + 1 + j by omega, this]
      simp

lemma lvlOK_spec (T T' : List ℕ) : ∀ (S : List (List ℕ)) (i : ℕ), lvlOK T T' i S = true →
    ∀ j < S.length, lk T' (i + j) = ((S.getD j []).map (lk T)).sum
  | [], _, _ => by simp
  | L :: S, i, h => by
    simp only [lvlOK, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases j with _ | j
    · simpa using h.1
    · simp only [List.length_cons] at hj
      have := lvlOK_spec T T' S (i + 1) h.2 j (by omega)
      rw [show i + (j + 1) = i + 1 + j by omega, this]
      simp

lemma SU_len : SU.length = 1076 := by
  rw [← (certOK_spec FE SU cert).1, FE_len]

lemma level_step (k : ℕ) (T T' : List ℕ)
    (hk : ∀ j < 1076, Wc k (fe j).1 (rc (fe j).2) = lk T j)
    (hc : lvlOK T T' 0 SU = true) :
    ∀ j < 1076, Wc (k + 1) (fe j).1 (rc (fe j).2) = lk T' j := by
  intro j hj
  obtain ⟨_, hs⟩ := certOK_spec FE SU cert
  obtain ⟨_, hb, hm⟩ := hs j (by rw [FE_len]; exact hj)
  have hfe : fe j = FE.getD j (0, 0) := rfl
  rw [← hfe] at hm
  have hp := succ_perm (fe j).1 (fe j).2
  rw [Wc_succ, sum_range_list, sum_ite_list (fun t' => R1 (fe j).1 (rc (fe j).2) (rc t'))
      (fun t' => Wc k (flc (rc (fe j).2) (rc t')) (rc t')), (hp.map _).sum_eq,
      ← sum_filter_list (fun t' => feas (flc (rc (fe j).2) (rc t')) (rc t'))
        (fun t' => Wc k (flc (rc (fe j).2) (rc t')) (rc t')) _
        (fun x _ hx => Wc_infeas hx k)]
  have e1 : (((Lsucc (fe j).1 (fe j).2).filter
      (fun t' => feas (flc (rc (fe j).2) (rc t')) (rc t'))).map
        (fun t' => Wc k (flc (rc (fe j).2) (rc t')) (rc t'))) =
      ((((Lsucc (fe j).1 (fe j).2).filter
      (fun t' => feas (flc (rc (fe j).2) (rc t')) (rc t'))).map
        (fun t' => (flc (rc (fe j).2) (rc t'), t'))).map (fun q => Wc k q.1 (rc q.2))) := by
    rw [List.map_map]; rfl
  have hl := lvlOK_spec T T' SU 0 hc j (by rw [SU_len]; exact hj)
  rw [zero_add] at hl
  rw [e1, hm, List.map_map, hl]
  congr 1
  apply List.map_congr_left
  intro j' hj'
  have := List.all_eq_true.1 hb j' hj'
  simp only [decide_eq_true_eq] at this
  exact hk j' this

def T0 : List ℕ := [1208925819614629174706177, 12194330274671844653834364178879555881830461494785043558043581873536608354764709453594970235020419366564807683245429025632281554823174802112512, 0, 16777216, 72057594037927936, 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161251752052232594264338464768, 96155115723274764794456832514069692429203113867476992, 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353856, 452312848583266388373324160190187140051835877600158453279131187530910662656, 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852417, 726838724295606890549323807888004534353641360687318060281490199180639288113397923326191050713763905848321739403264468936672529726046208, 26959948274088684053657290628981723014799746944743566263896445550592, 7588550360256754183279148073529370729071901715047420004889892225542594864082845696, 95780971304118053647396689196894323976171195136475136, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 32592577564020669606024201934011957400342400941061819062317768441482510535117672504142921728, 7588550360256754183279148073529370729071901715047420004889892225542594864082845952]
def T1 : List ℕ := [8343826673814575914739485940416188760175474081654642204698034131873498283523680238650454573057, 43322966552887918098343263197797534027096466601225116029100989337973227691860034018096644657575942007864708604139246267750416385, 47634102635436893179040524475754461557879452493044176542221576416016491604192755668648197729904205251174550113027757429278672662480740679680, 204586912993508866875824356051724947013540127877691549342705710506008362275292166581950727560932797258153490663099683646912968681098473228558720303360, 204586912993508869715038122831439363221836252440209261661617275690844564892638101884268975188065597473724482322752959264898044830123155806987982209024, 9173994463960286046445226250100573492257179420193163159851374720692541525639561313628118465952964824530944, 7588550360256754183279148073529370729071902055329786925828355688989259889888985088, 32592577564020669606024201934011957400342400941061819062317768441482510535117953979119566848, 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614288415425036288, 0, 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376, 2850304445556197675646609781299090047132657313486339439275253008871830704424183140486560900103158542269841867760789856647447178117120, 0, 5731291516022370147374679596070628907036966912, 6901746346790563787434755862277025452451108972170386555162524223799296, 663638218668335507541571227204774051702734388757110442797479454630946534639299491137872503189684619573351091368191242272768, 0]
def T2 : List ℕ := [52374249738580234306047091998995644253407214622175045594496867302137663378107308094594013068201461232875826853243357807835872489577111994727465744400385, 204586912993508866875824356051724947167454214582358577391033102405099208960521568865572702492078775605306300303018387345237489771011761778630053593088, 497323236409786642155382248146820840100456150971572289303984779671417189420274347474944, 2135987035920910082395021706169552114602704522730797189103752754882363042960731369820324951490560, 994646472819573284310764496293641680200912301594695434880927953786337440769140460617728, 1202453802380202612679414065556140558016349465041059773802132977424491020858684715350272422000630671597656604672, 11417981541647679048466287755595961091061972992, 24519928653854221733733552434404946937899825954937634816, 204586912993508866875824356051724947014742581680071751955385252880959496674054274471181657847518873725729722347812268266476094895898651883309400850432, 409173825987017733751648712764526036644501417854649557546999780813973189549719780140012325766769940243095622945250046449381667854290195042207461801984, 16687398718132110018711107079449627502271864903305735180612881841851557667101387248953712443392, 153914086704665934422965000391185991426545044373838917435046345270525037809962814828437136011423332909431801249792, 0, 1606938044258990275541962092341162602522202993782792835301376, 1942668892225729070919461906823518906642406839052139521251812409738904285205208498177, 205386080622389760887058044942551997587811769002213781957358247265236478110036043880889191090153606167488395271401902301978795726426852539375586115584, 116244402085899461811944309168878094993321820543240722492736715195444040302592]
def T3 : List ℕ := [3547551542143684088021427991659721832968277429301599138951531576984469505, 307832870494497416562447975897961891582373535653957996419088344045346815053505974802052613662297464547558107185152, 39402006196394479212279040100143613805079739270465446667948293404245721771497210642568047406093881411989605965627392, 217630201821250482752553750049316750648148076106768805888014937785058776967653477488798632161016878535777099765676351390956388352, 78804012392788958424558080200287227610159478540930893335896586808498785305125700680456696332796679484594808829247488, 409173825987017733751648712103449894027080255755383098685411421012016724550584319360409592359092410218766694529525696373255993127695237057882089324544, 994684415571374568081680892034009327054557661103270671980952403247446706999387165294592, 411376139330301510538742295639337626245683966408394965837152256, 3634193621478034452746619039440022671768206803436590301407450995903196545879281285188141951486845511474244926926426290216784262454050816, 3280876087174517886558753340676432048029754146339818654638655909614929498799063884835269765534580736, 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280145084990820859747795730432, 239286937457702518079086186737657300781768394200036102533631077413453343875540410725755312953243999140708889884447918545874173671229465034752, 1598335257761788022467377781654101148543282249044465229239888363328190330275754667993010680491283831015233295979206488290196750724006301319601061888, 1598335257761788022467377781654101148543282249044465229239888363328190330275719997501596724768507892185491120976077878066712426960714785923870490624, 904660205898266729565585494159685665230934010745177758491038187682940321792, 452312848583266388373324160190187140051835877600158453279131187530910662656, 0]
def T4 : List ℕ := [264130495518537636999227219911854056107221243527011111024376231186365074500833743426755647741909919226814543374745632522982025476473691974767340605669377, 5468126811957539524275716714107878658476300990660539310527806934997327725816678083796281985266089984, 871125517773595583774979940676399853076480, 1870722095783555735300716585900454097573941881077760, 0, 0, 0, 0, 6012269011901013063397075301013066887948168879027780337219065891683963077770572019906838367459978005095508869120, 2045869129935088668758243560517350339271264048643698927769713472711424626885453988345517872322628562270898510473442421807376285441493620847115006640128, 83437248220157591904316318952959180648939234650742001523285922126410965944641069653623459282944, 769570433523329672114825001955929957132725221869194587175231726352625189049814074142185680057116664547159006248960, 0, 0, 0, 0, 0]
def T5 : List ℕ := [1496577676626844588240573268701473812127674924007425, 200248784617585320224533284953395510744003548970936197182535150733333099291935051564652696961024, 157608024785577916849116160400574455220318957081861786671793173616982887085988842570272189624375525647958423862509568, 870520807285001931010215000197267002592592304427075223552059751140235107870613909955194528644067514143108399062705405563825553408, 315216049571155833698232320801148910440637914163723573343586347233995141220502802721826785331186717938379235316989952, 1636695303948070935006594848413799576108321023021532394741645684048066898202337277441638369436369640875066778118102785493023972510780948231528357298176, 3978737662285498272326723568136037308218230644413082687923809612989786827997548661178368, 1645504557321206042154969182557350504982735865633579863348609024, 14536774485912137810986476157760090687072827213746361205629803983612786183517125140752567805947382045896979707705705160867137049816203264, 13123504348698071546235013362705728192119016585359274618554623638459717995196255539341079062138322944, 10328999512347634358623676688012047497318823171316894051322637426162590488067364778518581413120580339963283438991182921728, 957147749830810072316344746950629203127073576800144410134524309653813375502161642903021251812975996562835559537791674183496694684917860139008, 6393341031047152089869511126616404594173128996177860916959553453312761321103018671972042721965135324060933183916825953160787002896025205278404247552, 6393341031047152089869511126616404594173128996177860916959553453312761321102879990006386899074031568741964483904311512266849707842859143695481962496, 3618640823593066918262341976638742660923736042980711033964152750731761287168, 1809251394333065553493296640760748560207343510400633813116524750123642650624, 0]
def T6 : List ℕ := [1056521982074150547996908879647416224428884974108044444097504924745460298003334973707022590967639676907258173498982530091928101905894767899069362422677505, 21872507247830158097102866856431514633905203962642157242111227739989310903266712335185127941064359936, 3484502071094382335099919762705599412305920, 7482888383134222941202866343601816390295767524311040, 0, 0, 0, 0, 24049076047604052253588301204052267551792675516111121348876263566735852311082288079627353469839912020382035476480, 8183476519740354675032974242069401357085056194574795711078853890845698507541815953382071489290514249083594041893769687229505141765974483388460026560512, 333748992880630367617265275811836722595756938602968006093143688505643863778564278614493837131776, 3078281734093318688459300007823719828530900887476778348700926905410500756199256296568742720228466658188636024995840, 0, 0, 0, 0, 0]
def T7 : List ℕ := [5986310706507378352962293074805895248510699696029697, 800995138470341280898133139813582042976014195883744788730140602933332397167740206258610787844096, 630432099142311667396464641602297820881275828327447146687172694467931548343955370281088758497502102591833695450038272, 3482083229140007724040860000789068010370369217708300894208239004560940431482455639820778114576270056572433596250821622255302213632, 1260864198284623334792929283204595641762551656654894293374345388935980564882011210887307141324746871753516941267959808, 6546781215792283740026379393655198304433284092086129578966582736192267592809349109766553477745478563500267112472411141972095890043123792926113429192704, 15914950649141993089306894272544149232872922577652330751695238451959147311990194644713472, 6582018229284824168619876730229402019930943462534319453394436096, 58147097943648551243945904631040362748291308854985444822519215934451144734068500563010271223789528183587918830822820643468548199264813056, 52494017394792286184940053450822912768476066341437098474218494553838871980785022157364316248553291776, 41315998049390537434494706752048189989275292685267576205290549704650361952269459114074325652482321359853133755964731686912, 3828590999323240289265378987802516812508294307200577640538097238615253502008646571612085007251903986251342238151166696733986778739671440556032, 25573364124188608359478044506465618376692515984711443667838213813251045284412074687888170887860541296243732735667303812643148011584100821113616990208, 25573364124188608359478044506465618376692515984711443667838213813251045284411519960025547596296126274967857935617246049067398831371436574781927849984, 14474563294372267673049367906554970643694944171922844135856611002927045148672, 7237005577332262213973186563042994240829374041602535252466099000494570602496, 0]

set_option maxRecDepth 100000 in
lemma lvl0 : lvl0OK T0 0 FE = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl1 : lvlOK T0 T1 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl2 : lvlOK T1 T2 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl3 : lvlOK T2 T3 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl4 : lvlOK T3 T4 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl5 : lvlOK T4 T5 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl6 : lvlOK T5 T6 0 SU = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma lvl7 : lvlOK T6 T7 0 SU = true := by
  decide +kernel

lemma W0 : ∀ j < 1076, Wc 0 (fe j).1 (rc (fe j).2) = lk T0 j := by
  intro j hj
  have h := lvl0OK_spec T0 FE 0 lvl0 j (by rw [FE_len]; exact hj)
  rw [zero_add] at h
  rw [h]; rfl
lemma W1 : ∀ j < 1076, Wc 1 (fe j).1 (rc (fe j).2) = lk T1 j :=
  level_step 0 T0 T1 W0 lvl1
lemma W2 : ∀ j < 1076, Wc 2 (fe j).1 (rc (fe j).2) = lk T2 j :=
  level_step 1 T1 T2 W1 lvl2
lemma W3 : ∀ j < 1076, Wc 3 (fe j).1 (rc (fe j).2) = lk T3 j :=
  level_step 2 T2 T3 W2 lvl3
lemma W4 : ∀ j < 1076, Wc 4 (fe j).1 (rc (fe j).2) = lk T4 j :=
  level_step 3 T3 T4 W3 lvl4
lemma W5 : ∀ j < 1076, Wc 5 (fe j).1 (rc (fe j).2) = lk T5 j :=
  level_step 4 T4 T5 W4 lvl5
lemma W6 : ∀ j < 1076, Wc 6 (fe j).1 (rc (fe j).2) = lk T6 j :=
  level_step 5 T5 T6 W5 lvl6
lemma W7 : ∀ j < 1076, Wc 7 (fe j).1 (rc (fe j).2) = lk T7 j :=
  level_step 6 T6 T7 W6 lvl7

/-- The identity at every feasible state. -/
def identOK : ℕ → Bool
  | 0 => true
  | n + 1 => decide (lk T7 n + 4 * lk T4 n = lk T6 n + 4 * lk T5 n) && identOK n

lemma identOK_spec : ∀ n, identOK n = true → ∀ j < n,
    lk T7 j + 4 * lk T4 j = lk T6 j + 4 * lk T5 j
  | 0, _ => by simp
  | n + 1, h => by
    simp only [identOK, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact identOK_spec n h.2 j hj
    · exact h.1

set_option maxRecDepth 100000 in
lemma ident : identOK 1076 = true := by decide +kernel

lemma compl_0 : ∀ t < 334, feas 0 (rc t) = true → (0, t) ∈ FE := by
  decide +kernel

lemma compl_1 : ∀ t < 334, feas 1 (rc t) = true → (1, t) ∈ FE := by
  decide +kernel

lemma compl_2 : ∀ t < 334, feas 2 (rc t) = true → (2, t) ∈ FE := by
  decide +kernel

lemma compl_3 : ∀ t < 334, feas 3 (rc t) = true → (3, t) ∈ FE := by
  decide +kernel

lemma compl_4 : ∀ t < 334, feas 4 (rc t) = true → (4, t) ∈ FE := by
  decide +kernel

lemma compl_5 : ∀ t < 334, feas 5 (rc t) = true → (5, t) ∈ FE := by
  decide +kernel

lemma compl_6 : ∀ t < 334, feas 6 (rc t) = true → (6, t) ∈ FE := by
  decide +kernel

lemma compl_7 : ∀ t < 334, feas 7 (rc t) = true → (7, t) ∈ FE := by
  decide +kernel

lemma compl_8 : ∀ t < 334, feas 8 (rc t) = true → (8, t) ∈ FE := by
  decide +kernel

lemma compl_9 : ∀ t < 334, feas 9 (rc t) = true → (9, t) ∈ FE := by
  decide +kernel

lemma compl_10 : ∀ t < 334, feas 10 (rc t) = true → (10, t) ∈ FE := by
  decide +kernel

lemma compl_11 : ∀ t < 334, feas 11 (rc t) = true → (11, t) ∈ FE := by
  decide +kernel

lemma compl_12 : ∀ t < 334, feas 12 (rc t) = true → (12, t) ∈ FE := by
  decide +kernel

lemma compl_13 : ∀ t < 334, feas 13 (rc t) = true → (13, t) ∈ FE := by
  decide +kernel

lemma compl_14 : ∀ t < 334, feas 14 (rc t) = true → (14, t) ∈ FE := by
  decide +kernel

lemma compl_15 : ∀ t < 334, feas 15 (rc t) = true → (15, t) ∈ FE := by
  decide +kernel

lemma compl_16 : ∀ t < 334, feas 16 (rc t) = true → (16, t) ∈ FE := by
  decide +kernel

lemma compl_17 : ∀ t < 334, feas 17 (rc t) = true → (17, t) ∈ FE := by
  decide +kernel

lemma compl_18 : ∀ t < 334, feas 18 (rc t) = true → (18, t) ∈ FE := by
  decide +kernel

lemma compl_19 : ∀ t < 334, feas 19 (rc t) = true → (19, t) ∈ FE := by
  decide +kernel

lemma compl_20 : ∀ t < 334, feas 20 (rc t) = true → (20, t) ∈ FE := by
  decide +kernel

lemma compl_21 : ∀ t < 334, feas 21 (rc t) = true → (21, t) ∈ FE := by
  decide +kernel

lemma compl_22 : ∀ t < 334, feas 22 (rc t) = true → (22, t) ∈ FE := by
  decide +kernel

lemma compl_23 : ∀ t < 334, feas 23 (rc t) = true → (23, t) ∈ FE := by
  decide +kernel

lemma compl_24 : ∀ t < 334, feas 24 (rc t) = true → (24, t) ∈ FE := by
  decide +kernel

lemma compl_25 : ∀ t < 334, feas 25 (rc t) = true → (25, t) ∈ FE := by
  decide +kernel

lemma compl_26 : ∀ t < 334, feas 26 (rc t) = true → (26, t) ∈ FE := by
  decide +kernel

lemma compl_27 : ∀ t < 334, feas 27 (rc t) = true → (27, t) ∈ FE := by
  decide +kernel

lemma compl_28 : ∀ t < 334, feas 28 (rc t) = true → (28, t) ∈ FE := by
  decide +kernel

lemma compl_29 : ∀ t < 334, feas 29 (rc t) = true → (29, t) ∈ FE := by
  decide +kernel

lemma compl_30 : ∀ t < 334, feas 30 (rc t) = true → (30, t) ∈ FE := by
  decide +kernel

lemma compl_31 : ∀ t < 334, feas 31 (rc t) = true → (31, t) ∈ FE := by
  decide +kernel

lemma compl : ∀ f < 32, ∀ t < 334, feas f (rc t) = true → (f, t) ∈ FE := by
  intro f hf
  interval_cases f
  exacts [compl_0, compl_1, compl_2, compl_3, compl_4, compl_5, compl_6, compl_7, compl_8, compl_9, compl_10, compl_11, compl_12, compl_13, compl_14, compl_15, compl_16, compl_17, compl_18, compl_19, compl_20, compl_21, compl_22, compl_23, compl_24, compl_25, compl_26, compl_27, compl_28, compl_29, compl_30, compl_31]

lemma fe_of_mem {f t : ℕ} (h : (f, t) ∈ FE) : ∃ j < 1076, fe j = (f, t) := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 h
  refine ⟨j, by rw [← FE_len]; exact hj, ?_⟩
  simp only [fe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, he]

theorem Wrec : ∀ k, ∀ f < 32, ∀ t < 334,
    Wc (k + 7) f (rc t) + 4 * Wc (k + 4) f (rc t) = Wc (k + 6) f (rc t) + 4 * Wc (k + 5) f (rc t) := by
  intro k
  induction k with
  | zero =>
    intro f hf t ht
    by_cases hfe : feas f (rc t) = true
    · obtain ⟨j, hj, he⟩ := fe_of_mem (compl f hf t ht hfe)
      have e : f = (fe j).1 ∧ t = (fe j).2 := by rw [he]; exact ⟨rfl, rfl⟩
      rw [e.1, e.2, W7 j hj, W4 j hj, W6 j hj, W5 j hj]
      exact identOK_spec _ ident j hj
    · simp only [Bool.not_eq_true] at hfe
      simp only [Wc_infeas hfe]
  | succ k ih =>
    intro f _ t _
    rw [show k + 1 + 7 = (k + 7) + 1 by omega, show k + 1 + 4 = (k + 4) + 1 by omega,
      show k + 1 + 6 = (k + 6) + 1 by omega, show k + 1 + 5 = (k + 5) + 1 by omega,
      Wc_succ (k + 7), Wc_succ (k + 4), Wc_succ (k + 6), Wc_succ (k + 5), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl (fun t' ht' => ?_)
    split_ifs
    · exact ih _ (flc_lt _ _) t' (Finset.mem_range.1 ht')
    · rfl

/-! ## The sequence -/

lemma a_W (k : ℕ) : a (k + 1) = ∑ t ∈ range 334, Wc k 0 (rc t) := by
  rw [a_succ]
  simp only [M_Wc]
  rw [show (∑ c : Fin 6 → Fin 5, Wc k (flagOf none c) (code c)) =
    ∑ c : Fin 6 → Fin 5, Wc k 0 (code c) from rfl, sum_code]
  exact reindex _ (fun e he => Wc_pre he k 0)

/-- The index in `FE` of the feasible states with no flags. -/
def IX0 : List ℕ := [0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 0, 0, 0, 0, 21, 22, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 25, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma ix0 : ∀ t < 334, feas 0 (rc t) = true → IX0.getD t 0 < 1076 ∧ fe (IX0.getD t 0) = (0, t) := by
  decide +kernel

def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, g => sumTo n g + g n

lemma sumTo_eq (g : ℕ → ℕ) (n : ℕ) : sumTo n g = ∑ t ∈ range n, g t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

lemma a_T (k : ℕ) (T : List ℕ) (hT : ∀ j < 1076, Wc k (fe j).1 (rc (fe j).2) = lk T j) :
    a (k + 1) = sumTo 334 (fun t => if feas 0 (rc t) = true then lk T (IX0.getD t 0) else 0) := by
  rw [a_W, sumTo_eq]
  refine sum_congr rfl (fun t ht => ?_)
  split_ifs with hfe
  · obtain ⟨h1, h2⟩ := ix0 t (Finset.mem_range.1 ht) hfe
    rw [← hT _ h1, h2]
  · simp only [Bool.not_eq_true] at hfe
    exact Wc_infeas hfe k

lemma a1 : a 1 = 2 := by rw [a_T 0 T0 W0]; decide +kernel
lemma a2 : a 2 = 6 := by rw [a_T 1 T1 W1]; decide +kernel
lemma a3 : a 3 = 9 := by rw [a_T 2 T2 W2]; decide +kernel
lemma a4 : a 4 = 4 := by rw [a_T 3 T3 W3]; decide +kernel
lemma a5 : a 5 = 26 := by rw [a_T 4 T4 W4]; decide +kernel
lemma a6 : a 6 = 5 := by rw [a_T 5 T5 W5]; decide +kernel
lemma a7 : a 7 = 101 := by rw [a_T 6 T6 W6]; decide +kernel

theorem a_rec (k : ℕ) : a (k + 8) + 4 * a (k + 5) = a (k + 7) + 4 * a (k + 6) := by
  rw [show k + 8 = (k + 7) + 1 by omega, show k + 5 = (k + 4) + 1 by omega,
    show k + 7 = (k + 6) + 1 by omega, show k + 6 = (k + 5) + 1 by omega, a_W, a_W, a_W, a_W,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun t ht => Wrec k 0 (by norm_num) t (Finset.mem_range.1 ht))

theorem closed : ∀ n : ℕ, 5 ≤ n → (64 * a n : ℤ) = 64 - 23 * (-2) ^ n + 27 * 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · interval_cases n
      · rw [a5]; norm_num
      · rw [a6]; norm_num
      · rw [a7]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have hr : (a (m + 8) : ℤ) + 4 * a (m + 5) = a (m + 7) + 4 * a (m + 6) := by
        exact_mod_cast a_rec m
      have h7 := ih (m + 7) (by omega) (by omega)
      have h6 := ih (m + 6) (by omega) (by omega)
      have h5 := ih (m + 5) (by omega) (by omega)
      linear_combination 64 * hr + h7 + 4 * h6 - 4 * h5

theorem closedQ : ∀ n : ℕ, 5 ≤ n → (a n : ℚ) = (64 - 23 * (-2) ^ n + 27 * 2 ^ n) / 64 := by
  intro n hn
  have h := closed n hn
  have h' : (64 * a n : ℚ) = 64 - 23 * (-2) ^ n + 27 * 2 ^ n := by exact_mod_cast h
  linarith

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) *
        ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      X * (2 + 4 * X - 5 * X ^ 2 - 21 * X ^ 3 + 10 * X ^ 4 - X ^ 5 + 8 * X ^ 6) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      A - A * X ^ 1 - C 4 * (A * X ^ 2) + C 4 * (A * X ^ 3) := by
    simp only [map_ofNat]; ring
  have e2 : (X * (2 + 4 * X - 5 * X ^ 2 - 21 * X ^ 3 + 10 * X ^ 4 - X ^ 5 + 8 * X ^ 6) : ℤ⟦X⟧) =
      X ^ 1 * C 2 + X ^ 2 * C 4 - X ^ 3 * C 5 - X ^ 4 * C 21 + X ^ 5 * C 10 - X ^ 6 +
        X ^ 7 * C 8 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [a1, a2, a3, a4, a5, a6, a7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr : (a (m + 8) : ℤ) + 4 * a (m + 5) = a (m + 7) + 4 * a (m + 6) := by
      exact_mod_cast a_rec m
    simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show ¬ m + 8 = 0 by omega, show ¬ m + 7 = 0 by omega,
      show ¬ m + 6 = 0 by omega, show ¬ m + 5 = 0 by omega, show 1 ≤ m + 8 by omega,
      show 2 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega, show ¬ m + 8 = 1 by omega,
      show ¬ m + 8 = 2 by omega, show ¬ m + 8 = 3 by omega, show ¬ m + 8 = 4 by omega,
      show ¬ m + 8 = 5 by omega, show ¬ m + 8 = 6 by omega, show ¬ m + 8 = 7 by omega,
      if_true, if_false]
    linarith

end A265989P

theorem OMA.solution : type_of% @OMA.S_oeis_a265989.main :=
  ⟨A265989P.gf, A265989P.closedQ⟩
