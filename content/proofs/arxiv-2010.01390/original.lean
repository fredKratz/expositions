import OMAStatements.S_arxiv_2010_01390

namespace Arxiv2010

open OMA.S_arxiv_2010_01390 Filter Topology BigOperators

/-! ### Section 1: Basic properties of w, p1, p2, trans, law, tv and DPI -/

lemma ite_sum_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P] (f : α → ℝ) :
    (if P then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if P then f x else 0 := by
  split_ifs <;> simp

lemma w_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (z : Bool) : 0 ≤ w δ z := by
  cases z <;> simp [w] <;> linarith

lemma w_sum (δ : ℝ) : ∑ z : Bool, w δ z = 1 := by
  simp [w]

lemma p1_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₁ : Bool → Bool) (a y : Bool) :
    0 ≤ p1 δ f₁ a y := by
  unfold p1
  refine Finset.sum_nonneg fun z _ => mul_nonneg (w_nonneg h0 h1 z) ?_
  split_ifs <;> norm_num

lemma p1_sum (δ : ℝ) (f₁ : Bool → Bool) (a : Bool) : ∑ y : Bool, p1 δ f₁ a y = 1 := by
  unfold p1
  rw [Finset.sum_comm]
  simp [w]

lemma p2_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    0 ≤ p2 δ f₂ a c y := by
  unfold p2
  refine Finset.sum_nonneg fun z₁ _ => Finset.sum_nonneg fun z₂ _ => ?_
  refine mul_nonneg (mul_nonneg (w_nonneg h0 h1 z₁) (w_nonneg h0 h1 z₂)) ?_
  split_ifs <;> norm_num

lemma p2_sum (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c : Bool) : ∑ y : Bool, p2 δ f₂ a c y = 1 := by
  unfold p2
  calc ∑ y : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
        w δ z₁ * w δ z₂ * (if f₂ (a ^^ z₁) (c ^^ z₂) = y then 1 else 0)
      = ∑ z₁ : Bool, ∑ z₂ : Bool, ∑ y : Bool,
        w δ z₁ * w δ z₂ * (if f₂ (a ^^ z₁) (c ^^ z₂) = y then 1 else 0) := by
          rw [Finset.sum_comm]; congr 1; ext z₁; exact Finset.sum_comm
    _ = ∑ z₁ : Bool, ∑ z₂ : Bool, w δ z₁ * w δ z₂ := by
          congr 1; ext z₁; congr 1; ext z₂; simp
    _ = (∑ z₁ : Bool, w δ z₁) * (∑ z₂ : Bool, w δ z₂) := by
          rw [Finset.sum_mul_sum]
    _ = 1 := by rw [w_sum]; ring

lemma trans_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₁ : Bool → Bool)
    (f₂ : Bool → Bool → Bool) (k : ℕ) (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    0 ≤ OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y := by
  unfold OMA.S_arxiv_2010_01390.trans
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact p1_nonneg h0 h1 f₁ _ _
  · exact p1_nonneg h0 h1 f₁ _ _
  · exact p2_nonneg h0 h1 f₂ _ _ _

lemma trans_sum (δ : ℝ) (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) :
    ∑ y : Fin (k + 2) → Bool, OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y = 1 := by
  let F : Fin (k + 2) → Bool → ℝ := fun j b =>
    if h0 : (j : ℕ) = 0 then p1 δ f₁ (x 0) b
    else if hk : (j : ℕ) = k + 1 then p1 δ f₁ (x (Fin.last k)) b
    else p2 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) b
  change ∑ y : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), F j (y j) = 1
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ => ?_
  dsimp [F]
  split_ifs
  · exact p1_sum δ f₁ _
  · exact p1_sum δ f₁ _
  · exact p2_sum δ f₂ _ _

lemma law_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₁ : Bool → Bool)
    (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool), 0 ≤ law δ f₁ f₂ k b x
  | 0, b, x => by unfold law; split_ifs <;> norm_num
  | k + 1, b, y => by
    unfold law
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (law_nonneg h0 h1 f₁ f₂ k b x) (trans_nonneg h0 h1 f₁ f₂ k x y)

lemma tv_nonneg (δ : ℝ) (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    0 ≤ tv δ f₁ f₂ k := by
  unfold tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Data Processing Inequality: TV distance is non-increasing with level k. -/
lemma tv_succ_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₁ : Bool → Bool)
    (f₂ : Bool → Bool → Bool) (k : ℕ) :
    tv δ f₁ f₂ (k + 1) ≤ tv δ f₁ f₂ k := by
  unfold tv
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y : Fin (k + 2) → Bool, |law δ f₁ f₂ (k + 1) true y - law δ f₁ f₂ (k + 1) false y|
      = ∑ y : Fin (k + 2) → Bool,
          |∑ x : Fin (k + 1) → Bool,
            (law δ f₁ f₂ k true x - law δ f₁ f₂ k false x) *
              OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y| := by
        congr 1; ext y; simp only [law, ← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ y : Fin (k + 2) → Bool, ∑ x : Fin (k + 1) → Bool,
          |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| *
            OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        congr 1; ext x
        rw [abs_mul, abs_of_nonneg (trans_nonneg h0 h1 f₁ f₂ k x y)]
    _ = ∑ x : Fin (k + 1) → Bool,
          |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| *
            (∑ y : Fin (k + 2) → Bool, OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y) := by
        rw [Finset.sum_comm]
        congr 1; ext x; rw [Finset.mul_sum]
    _ = ∑ x : Fin (k + 1) → Bool, |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| := by
        simp [trans_sum]

lemma tv_antitone {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₁ : Bool → Bool)
    (f₂ : Bool → Bool → Bool) : Antitone (tv δ f₁ f₂) :=
  antitone_nat_of_succ_le (tv_succ_le h0 h1 f₁ f₂)

/-! ### Section 2: Bit-flip duality and left-right reversal symmetries -/

def dualGate (f₂ : Bool → Bool → Bool) : Bool → Bool → Bool :=
  fun a c => !(f₂ (!a) (!c))

def revGate (f₂ : Bool → Bool → Bool) : Bool → Bool → Bool :=
  fun a c => f₂ c a

lemma p1_id_not (δ : ℝ) (a y : Bool) : p1 δ id (!a) (!y) = p1 δ id a y := by
  unfold p1
  congr 1; ext z
  cases a <;> cases y <;> cases z <;> simp

lemma p2_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    p2 δ (dualGate f₂) (!a) (!c) (!y) = p2 δ f₂ a c y := by
  unfold p2 dualGate
  congr 1; ext z₁; congr 1; ext z₂
  have h1 : (!a ^^ z₁) = !(a ^^ z₁) := by cases a <;> cases z₁ <;> rfl
  have h2 : (!c ^^ z₂) = !(c ^^ z₂) := by cases c <;> cases z₂ <;> rfl
  rw [h1, h2, Bool.not_not, Bool.not_not]
  cases f₂ (a ^^ z₁) (c ^^ z₂) <;> cases y <;> simp

def flipConfig (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun x j := !(x j)
  invFun x j := !(x j)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

lemma trans_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    OMA.S_arxiv_2010_01390.trans δ id (dualGate f₂) k (flipConfig k x) (flipConfig (k + 1) y) =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
  unfold OMA.S_arxiv_2010_01390.trans
  congr 1; ext j
  dsimp [flipConfig]
  split_ifs
  · exact p1_id_not δ _ _
  · exact p1_id_not δ _ _
  · exact p2_dual δ f₂ _ _ _

lemma law_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool),
      law δ id (dualGate f₂) k (!b) (flipConfig k x) = law δ id f₂ k b x
  | 0, b, x => by
    unfold law; dsimp [flipConfig]
    have h : ((!x 0) = !b) ↔ (x 0 = b) := by cases x 0 <;> cases b <;> decide
    simp [h]
  | k + 1, b, y => by
    unfold law
    rw [← (flipConfig k).sum_comp]
    congr 1; ext x
    rw [law_dual δ f₂ k b x, trans_dual]

lemma tv_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    tv δ id (dualGate f₂) k = tv δ id f₂ k := by
  unfold tv
  congr 1
  rw [← (flipConfig k).sum_comp]
  congr 1; ext x
  have h1 := law_dual δ f₂ k false x
  have h2 := law_dual δ f₂ k true x
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  rw [h1, h2, abs_sub_comm]

def revConfig (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun x j := x j.rev
  invFun x j := x j.rev
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

lemma p2_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    p2 δ (revGate f₂) c a y = p2 δ f₂ a c y := by
  unfold p2 revGate
  rw [Finset.sum_comm]
  congr 1; ext z₁; congr 1; ext z₂
  ring_nf

lemma trans_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    OMA.S_arxiv_2010_01390.trans δ id (revGate f₂) k (revConfig k x) (revConfig (k + 1) y) =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
  unfold OMA.S_arxiv_2010_01390.trans
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  set r : Fin (k + 2) := Fin.revPerm j
  have hr_val : (r : ℕ) = k + 1 - (j : ℕ) := by
    change (Fin.rev j : ℕ) = _; rw [Fin.val_rev]; omega
  have hyr : revConfig (k + 1) y r = y j := by
    change y (Fin.rev (Fin.rev j)) = y j; rw [Fin.rev_rev]
  rw [hyr]
  by_cases h0 : (j : ℕ) = 0
  · have h1 : (r : ℕ) = k + 1 := by omega
    have h2 : ¬ (r : ℕ) = 0 := by omega
    rw [dif_neg h2, dif_pos h1, dif_pos h0]
    change p1 δ id (x (Fin.last k).rev) (y j) = p1 δ id (x 0) (y j)
    rw [Fin.rev_last]
  · by_cases hk : (j : ℕ) = k + 1
    · have h1 : (r : ℕ) = 0 := by omega
      rw [dif_pos h1, dif_neg h0, dif_pos hk]
      change p1 δ id (x (0 : Fin (k + 1)).rev) (y j) = p1 δ id (x (Fin.last k)) (y j)
      rw [Fin.rev_zero]
    · have h1 : ¬ (r : ℕ) = 0 := by omega
      have h2 : ¬ (r : ℕ) = k + 1 := by omega
      rw [dif_neg h1, dif_neg h2, dif_neg h0, dif_neg hk]
      change p2 δ (revGate f₂) (x (Fin.rev ⟨(r : ℕ) - 1, by omega⟩))
          (x (Fin.rev ⟨(r : ℕ), by omega⟩)) (y j) = _
      have ha : Fin.rev (⟨(r : ℕ) - 1, by omega⟩ : Fin (k + 1)) = ⟨(j : ℕ), by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      have hc : Fin.rev (⟨(r : ℕ), by omega⟩ : Fin (k + 1)) = ⟨(j : ℕ) - 1, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [ha, hc]
      exact p2_rev δ f₂ _ _ _

lemma law_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool),
      law δ id (revGate f₂) k b (revConfig k x) = law δ id f₂ k b x
  | 0, b, x => by
    simp [law, revConfig]
  | k + 1, b, y => by
    unfold law
    rw [← (revConfig k).sum_comp]
    congr 1; ext x
    rw [law_rev δ f₂ k b x, trans_rev]

lemma tv_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    tv δ id (revGate f₂) k = tv δ id f₂ k := by
  unfold tv
  congr 1
  rw [← (revConfig k).sum_comp]
  congr 1; ext x
  rw [law_rev, law_rev]

def constFalse : Bool → Bool → Bool := fun _ _ => false
def projL : Bool → Bool → Bool := fun a _ => a
def negL : Bool → Bool → Bool := fun a _ => !a
def xorGate : Bool → Bool → Bool := fun a c => a ^^ c
def asymGate : Bool → Bool → Bool := fun a c => a && !c
def nandGate : Bool → Bool → Bool := fun a c => !(a && c)
def andGate : Bool → Bool → Bool := fun a c => a && c

/-- Every one of the 16 Boolean gates reduces to one of 7 canonical gates via dualGate and revGate. -/
lemma reduce_to_seven (δ : ℝ) (f₂ : Bool → Bool → Bool)
    (hConst : Tendsto (tv δ id constFalse) atTop (𝓝 0))
    (hProjL : Tendsto (tv δ id projL) atTop (𝓝 0))
    (hNegL : Tendsto (tv δ id negL) atTop (𝓝 0))
    (hXor : Tendsto (tv δ id xorGate) atTop (𝓝 0))
    (hAsym : Tendsto (tv δ id asymGate) atTop (𝓝 0))
    (hNand : Tendsto (tv δ id nandGate) atTop (𝓝 0))
    (hAnd : Tendsto (tv δ id andGate) atTop (𝓝 0)) :
    Tendsto (tv δ id f₂) atTop (𝓝 0) := by
  have hdual : ∀ g, Tendsto (tv δ id g) atTop (𝓝 0) → Tendsto (tv δ id (dualGate g)) atTop (𝓝 0) :=
    fun g hg => by simpa only [funext (tv_dual δ g)] using hg
  have hrev : ∀ g, Tendsto (tv δ id g) atTop (𝓝 0) → Tendsto (tv δ id (revGate g)) atTop (𝓝 0) :=
    fun g hg => by simpa only [funext (tv_rev δ g)] using hg
  have eq_of_vals : ∀ g : Bool → Bool → Bool,
      f₂ false false = g false false → f₂ false true = g false true →
      f₂ true false = g true false → f₂ true true = g true true → f₂ = g := by
    intro g h00 h01 h10 h11
    funext a c; cases a <;> cases c <;> assumption
  rcases h00 : f₂ false false with _ | _ <;>
  rcases h01 : f₂ false true with _ | _ <;>
  rcases h10 : f₂ true false with _ | _ <;>
  rcases h11 : f₂ true true with _ | _
  · rw [eq_of_vals constFalse h00 h01 h10 h11]; exact hConst
  · rw [eq_of_vals andGate h00 h01 h10 h11]; exact hAnd
  · rw [eq_of_vals asymGate h00 h01 h10 h11]; exact hAsym
  · rw [eq_of_vals projL h00 h01 h10 h11]; exact hProjL
  · rw [eq_of_vals (revGate asymGate) h00 h01 h10 h11]; exact hrev _ hAsym
  · rw [eq_of_vals (revGate projL) h00 h01 h10 h11]; exact hrev _ hProjL
  · rw [eq_of_vals xorGate h00 h01 h10 h11]; exact hXor
  · rw [eq_of_vals (dualGate andGate) h00 h01 h10 h11]; exact hdual _ hAnd
  · rw [eq_of_vals (dualGate nandGate) h00 h01 h10 h11]; exact hdual _ hNand
  · rw [eq_of_vals (dualGate xorGate) h00 h01 h10 h11]; exact hdual _ hXor
  · rw [eq_of_vals (revGate negL) h00 h01 h10 h11]; exact hrev _ hNegL
  · rw [eq_of_vals (dualGate asymGate) h00 h01 h10 h11]; exact hdual _ hAsym
  · rw [eq_of_vals negL h00 h01 h10 h11]; exact hNegL
  · rw [eq_of_vals (dualGate (revGate asymGate)) h00 h01 h10 h11]; exact hdual _ (hrev _ hAsym)
  · rw [eq_of_vals nandGate h00 h01 h10 h11]; exact hNand
  · rw [eq_of_vals (dualGate constFalse) h00 h01 h10 h11]; exact hdual _ hConst

/-! ### Section 3: 3-Symbol Coupling Engine -/

inductive Sym3 : Type
  | zero | one | unk
  deriving DecidableEq

instance : Fintype Sym3 where
  elems := {Sym3.zero, Sym3.one, Sym3.unk}
  complete x := by cases x <;> simp

def boolToSym3 (b : Bool) : Sym3 := if b then Sym3.one else Sym3.zero

def gate3 (f₂ : Bool → Bool → Bool) : Sym3 → Sym3 → Sym3
  | Sym3.zero, Sym3.zero => boolToSym3 (f₂ false false)
  | Sym3.zero, Sym3.one  => boolToSym3 (f₂ false true)
  | Sym3.one,  Sym3.zero => boolToSym3 (f₂ true false)
  | Sym3.one,  Sym3.one  => boolToSym3 (f₂ true true)
  | Sym3.zero, Sym3.unk  =>
      if f₂ false false = f₂ false true then boolToSym3 (f₂ false false) else Sym3.unk
  | Sym3.one,  Sym3.unk  =>
      if f₂ true false = f₂ true true then boolToSym3 (f₂ true false) else Sym3.unk
  | Sym3.unk,  Sym3.zero =>
      if f₂ false false = f₂ true false then boolToSym3 (f₂ false false) else Sym3.unk
  | Sym3.unk,  Sym3.one  =>
      if f₂ false true = f₂ true true then boolToSym3 (f₂ false true) else Sym3.unk
  | Sym3.unk,  Sym3.unk  =>
      if f₂ false false = f₂ false true ∧ f₂ false false = f₂ true false ∧
         f₂ false false = f₂ true true
      then boolToSym3 (f₂ false false) else Sym3.unk

noncomputable def W3 (δ : ℝ) : Sym3 → Sym3 → ℝ
  | Sym3.zero, Sym3.zero => 1 - δ
  | Sym3.zero, Sym3.one  => δ
  | Sym3.zero, Sym3.unk  => 0
  | Sym3.one,  Sym3.zero => δ
  | Sym3.one,  Sym3.one  => 1 - δ
  | Sym3.one,  Sym3.unk  => 0
  | Sym3.unk,  Sym3.zero => δ
  | Sym3.unk,  Sym3.one  => δ
  | Sym3.unk,  Sym3.unk  => 1 - 2 * δ

noncomputable def Q3 (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Sym3) : ℝ :=
  ∑ x₁ : Sym3, ∑ x₂ : Sym3, W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0)

noncomputable def ytrans (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Sym3) (y : Fin (k + 2) → Sym3) : ℝ :=
  ∏ j : Fin (k + 2),
    if h0 : (j : ℕ) = 0 then W3 δ (x 0) (y j)
    else if hk : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) (y j)
    else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) (y j)

noncomputable def ylaw (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    (k : ℕ) → (Fin (k + 1) → Sym3) → ℝ
  | 0, x => if x 0 = Sym3.unk then 1 else 0
  | k + 1, y => ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x * ytrans δ f₂ k x y

lemma sum_sym3 (g : Sym3 → ℝ) : ∑ x : Sym3, g x = g Sym3.zero + g Sym3.one + g Sym3.unk := by
  change (Finset.cons Sym3.zero (Finset.cons Sym3.one {Sym3.unk} (by decide)) (by decide)).sum g = _
  simp [add_assoc]

lemma W3_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (a y : Sym3) : 0 ≤ W3 δ a y := by
  cases a <;> cases y <;> simp [W3] <;> linarith

lemma W3_sum (δ : ℝ) (a : Sym3) : ∑ y : Sym3, W3 δ a y = 1 := by
  rw [sum_sym3]; cases a <;> simp [W3]; ring

lemma Q3_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool)
    (a c y : Sym3) : 0 ≤ Q3 δ f₂ a c y := by
  unfold Q3
  refine Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun x₂ _ => ?_
  refine mul_nonneg (mul_nonneg (W3_nonneg h0 h1 a x₁) (W3_nonneg h0 h1 c x₂)) ?_
  split_ifs <;> norm_num

lemma Q3_sum (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c : Sym3) :
    ∑ y : Sym3, Q3 δ f₂ a c y = 1 := by
  unfold Q3
  calc ∑ y : Sym3, ∑ x₁ : Sym3, ∑ x₂ : Sym3,
        W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0)
      = ∑ x₁ : Sym3, ∑ x₂ : Sym3, ∑ y : Sym3,
        W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0) := by
          rw [Finset.sum_comm]; congr 1; ext x₁; exact Finset.sum_comm
    _ = ∑ x₁ : Sym3, ∑ x₂ : Sym3, W3 δ a x₁ * W3 δ c x₂ := by
          congr 1; ext x₁; congr 1; ext x₂; simp
    _ = (∑ x₁ : Sym3, W3 δ a x₁) * (∑ x₂ : Sym3, W3 δ c x₂) := by
          rw [Finset.sum_mul_sum]
    _ = 1 := by rw [W3_sum, W3_sum]; ring

lemma ytrans_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Sym3) (y : Fin (k + 2) → Sym3) : 0 ≤ ytrans δ f₂ k x y := by
  unfold ytrans
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact W3_nonneg h0 h1 _ _
  · exact W3_nonneg h0 h1 _ _
  · exact Q3_nonneg h0 h1 f₂ _ _ _

lemma ytrans_sum (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ) (x : Fin (k + 1) → Sym3) :
    ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y = 1 := by
  let F : Fin (k + 2) → Sym3 → ℝ := fun j a =>
    if h0 : (j : ℕ) = 0 then W3 δ (x 0) a
    else if hk : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
    else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a
  change ∑ y : Fin (k + 2) → Sym3, ∏ j : Fin (k + 2), F j (y j) = 1
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ => ?_
  dsimp [F]
  split_ifs
  · exact W3_sum δ _
  · exact W3_sum δ _
  · exact Q3_sum δ f₂ _ _

lemma ylaw_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (x : Fin (k + 1) → Sym3), 0 ≤ ylaw δ f₂ k x
  | 0, x => by unfold ylaw; split_ifs <;> norm_num
  | k + 1, y => by
    unfold ylaw
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (ylaw_nonneg h0 h1 f₂ k x) (ytrans_nonneg h0 h1 f₂ k x y)

lemma ylaw_sum (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ), ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x = 1
  | 0 => by
    unfold ylaw
    let e : (Fin 1 → Sym3) ≃ Sym3 := Equiv.funUnique (Fin 1) Sym3
    rw [← e.symm.sum_comp]
    simp [e]
  | k + 1 => by
    unfold ylaw
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ytrans_sum, mul_one]
    exact ylaw_sum δ f₂ k

/-! #### 3-way joint coupling (Bool × Bool × Sym3) proving tv ≤ P(∃ j, y j = unk) -/

abbrev State3 := Bool × Bool × Sym3

def Compat (s : State3) : Prop :=
  match s.2.2 with
  | Sym3.zero => s.1 = false ∧ s.2.1 = false
  | Sym3.one  => s.1 = true ∧ s.2.1 = true
  | Sym3.unk  => True

lemma compat_boolToSym3 (b : Bool) : Compat (b, b, boolToSym3 b) := by
  cases b <;> exact ⟨rfl, rfl⟩

noncomputable def coinW (δ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 - 2 * δ
  | ⟨1, _⟩ => δ
  | ⟨2, _⟩ => δ

def stepCoin (c : Fin 3) (s : State3) : State3 :=
  match c with
  | ⟨0, _⟩ => s
  | ⟨1, _⟩ => (false, false, Sym3.zero)
  | ⟨2, _⟩ => (true, true, Sym3.one)

def apply3 (f₂ : Bool → Bool → Bool) (a b : State3) : State3 :=
  (f₂ a.1 b.1, f₂ a.2.1 b.2.1, gate3 f₂ a.2.2 b.2.2)

lemma stepCoin_compat (c : Fin 3) {s : State3} (hs : Compat s) : Compat (stepCoin c s) := by
  fin_cases c
  · exact hs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

lemma apply3_compat (f₂ : Bool → Bool → Bool) {a b : State3} (ha : Compat a) (hb : Compat b) :
    Compat (apply3 f₂ a b) := by
  rcases a with ⟨a1, a2, ay⟩
  rcases b with ⟨b1, b2, by_⟩
  cases ay <;> cases by_
  · rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    exact compat_boolToSym3 (f₂ false false)
  · rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    exact compat_boolToSym3 (f₂ false true)
  · rcases ha with ⟨rfl, rfl⟩
    dsimp only [apply3, gate3]
    by_cases h : f₂ false false = f₂ false true
    · rw [if_pos h]
      have h1 : f₂ false b1 = f₂ false false := by cases b1; rfl; exact h.symm
      have h2 : f₂ false b2 = f₂ false false := by cases b2; rfl; exact h.symm
      rw [h1, h2]; exact compat_boolToSym3 (f₂ false false)
    · rw [if_neg h]; trivial
  · rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    exact compat_boolToSym3 (f₂ true false)
  · rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    exact compat_boolToSym3 (f₂ true true)
  · rcases ha with ⟨rfl, rfl⟩
    dsimp only [apply3, gate3]
    by_cases h : f₂ true false = f₂ true true
    · rw [if_pos h]
      have h1 : f₂ true b1 = f₂ true false := by cases b1; rfl; exact h.symm
      have h2 : f₂ true b2 = f₂ true false := by cases b2; rfl; exact h.symm
      rw [h1, h2]; exact compat_boolToSym3 (f₂ true false)
    · rw [if_neg h]; trivial
  · rcases hb with ⟨rfl, rfl⟩
    dsimp only [apply3, gate3]
    by_cases h : f₂ false false = f₂ true false
    · rw [if_pos h]
      have h1 : f₂ a1 false = f₂ false false := by cases a1; rfl; exact h.symm
      have h2 : f₂ a2 false = f₂ false false := by cases a2; rfl; exact h.symm
      rw [h1, h2]; exact compat_boolToSym3 (f₂ false false)
    · rw [if_neg h]; trivial
  · rcases hb with ⟨rfl, rfl⟩
    dsimp only [apply3, gate3]
    by_cases h : f₂ false true = f₂ true true
    · rw [if_pos h]
      have h1 : f₂ a1 true = f₂ false true := by cases a1; rfl; exact h.symm
      have h2 : f₂ a2 true = f₂ false true := by cases a2; rfl; exact h.symm
      rw [h1, h2]; exact compat_boolToSym3 (f₂ false true)
    · rw [if_neg h]; trivial
  · dsimp only [apply3, gate3]
    by_cases h : f₂ false false = f₂ false true ∧ f₂ false false = f₂ true false ∧
        f₂ false false = f₂ true true
    · rw [if_pos h]
      rcases h with ⟨h01, h10, h11⟩
      have h1 : f₂ a1 b1 = f₂ false false := by
        cases a1 <;> cases b1
        · rfl
        · exact h01.symm
        · exact h10.symm
        · exact h11.symm
      have h2 : f₂ a2 b2 = f₂ false false := by
        cases a2 <;> cases b2
        · rfl
        · exact h01.symm
        · exact h10.symm
        · exact h11.symm
      rw [h1, h2]; exact compat_boolToSym3 (f₂ false false)
    · rw [if_neg h]; trivial

lemma coinW_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (c : Fin 3) : 0 ≤ coinW δ c := by
  fin_cases c <;> simp [coinW] <;> linarith

noncomputable def jp1 (δ : ℝ) (s t : State3) : ℝ :=
  ∑ c : Fin 3, coinW δ c * (if stepCoin c s = t then 1 else 0)

noncomputable def jp2 (δ : ℝ) (f₂ : Bool → Bool → Bool) (s₁ s₂ t : State3) : ℝ :=
  ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
    coinW δ c₁ * coinW δ c₂ * (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0)

lemma jp1_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (s t : State3) : 0 ≤ jp1 δ s t := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg (coinW_nonneg h0 h1 c) ?_
  split_ifs <;> norm_num

lemma jp2_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool)
    (s₁ s₂ t : State3) : 0 ≤ jp2 δ f₂ s₁ s₂ t := by
  refine Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ => ?_
  refine mul_nonneg (mul_nonneg (coinW_nonneg h0 h1 c₁) (coinW_nonneg h0 h1 c₂)) ?_
  split_ifs <;> norm_num

lemma jp1_compat {δ : ℝ} {s t : State3} (hs : Compat s) (h : jp1 δ s t ≠ 0) : Compat t := by
  by_contra ht
  apply h
  unfold jp1
  refine Finset.sum_eq_zero fun c _ => ?_
  have hne : stepCoin c s ≠ t := fun heq => ht (heq ▸ stepCoin_compat c hs)
  simp [hne]

lemma jp2_compat {δ : ℝ} {f₂ : Bool → Bool → Bool} {s₁ s₂ t : State3}
    (hs₁ : Compat s₁) (hs₂ : Compat s₂) (h : jp2 δ f₂ s₁ s₂ t ≠ 0) : Compat t := by
  by_contra ht
  apply h
  unfold jp2
  refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
  have hne : apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) ≠ t :=
    fun heq => ht (heq ▸ apply3_compat f₂ (stepCoin_compat c₁ hs₁) (stepCoin_compat c₂ hs₂))
  simp [hne]

lemma sum_coin_fst (δ : ℝ) (s : State3) (a : Bool) :
    ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).1 = a then 1 else 0) = p1 δ id s.1 a := by
  rw [Fin.sum_univ_three]
  rcases s with ⟨s1, s2, sy⟩
  unfold p1 w coinW stepCoin
  cases s1 <;> cases a <;> simp <;> ring

lemma sum_coin_snd1 (δ : ℝ) (s : State3) (b : Bool) :
    ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).2.1 = b then 1 else 0) = p1 δ id s.2.1 b := by
  rw [Fin.sum_univ_three]
  rcases s with ⟨s1, s2, sy⟩
  unfold p1 w coinW stepCoin
  cases s2 <;> cases b <;> simp <;> ring

lemma sum_coin_sym3 (δ : ℝ) (s : State3) (y : Sym3) :
    ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).2.2 = y then 1 else 0) = W3 δ s.2.2 y := by
  rw [Fin.sum_univ_three]
  rcases s with ⟨s1, s2, sy⟩
  unfold W3 coinW stepCoin
  cases sy <;> cases y <;> simp <;> ring

lemma jp1_marg1 (δ : ℝ) (s : State3) (a : Bool) :
    ∑ t : State3, (if t.1 = a then jp1 δ s t else 0) = p1 δ id s.1 a := by
  unfold jp1
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  calc ∑ c : Fin 3, ∑ t : State3,
        (if t.1 = a then coinW δ c * (if stepCoin c s = t then 1 else 0) else 0)
      = ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).1 = a then 1 else 0) := by
          congr 1; ext c
          rw [Finset.sum_eq_single (stepCoin c s)]
          · by_cases h : (stepCoin c s).1 = a <;> simp [h]
          · intro t _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = p1 δ id s.1 a := sum_coin_fst δ s a

lemma jp1_marg2 (δ : ℝ) (s : State3) (b : Bool) :
    ∑ t : State3, (if t.2.1 = b then jp1 δ s t else 0) = p1 δ id s.2.1 b := by
  unfold jp1
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  calc ∑ c : Fin 3, ∑ t : State3,
        (if t.2.1 = b then coinW δ c * (if stepCoin c s = t then 1 else 0) else 0)
      = ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).2.1 = b then 1 else 0) := by
          congr 1; ext c
          rw [Finset.sum_eq_single (stepCoin c s)]
          · by_cases h : (stepCoin c s).2.1 = b <;> simp [h]
          · intro t _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = p1 δ id s.2.1 b := sum_coin_snd1 δ s b

lemma jp1_marg3 (δ : ℝ) (s : State3) (y : Sym3) :
    ∑ t : State3, (if t.2.2 = y then jp1 δ s t else 0) = W3 δ s.2.2 y := by
  unfold jp1
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  calc ∑ c : Fin 3, ∑ t : State3,
        (if t.2.2 = y then coinW δ c * (if stepCoin c s = t then 1 else 0) else 0)
      = ∑ c : Fin 3, coinW δ c * (if (stepCoin c s).2.2 = y then 1 else 0) := by
          congr 1; ext c
          rw [Finset.sum_eq_single (stepCoin c s)]
          · by_cases h : (stepCoin c s).2.2 = y <;> simp [h]
          · intro t _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = W3 δ s.2.2 y := sum_coin_sym3 δ s y

lemma p2_eq_sum_p1 (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    p2 δ f₂ a c y = ∑ x₁ : Bool, ∑ x₂ : Bool,
      p1 δ id a x₁ * p1 δ id c x₂ * (if f₂ x₁ x₂ = y then 1 else 0) := by
  unfold p2 p1 w
  cases a <;> cases c <;> cases y <;>
    simp only [Fintype.sum_bool, id_eq] <;>
    cases h00 : f₂ false false <;> cases h01 : f₂ false true <;>
    cases h10 : f₂ true false <;> cases h11 : f₂ true true <;>
    simp [h00, h01, h10, h11] <;> ring

/-- Helper for factoring a double coin sum into a double output sum. -/
lemma sum_coin_pair_factor {α : Type*} [Fintype α] [DecidableEq α]
    (w1 w2 : Fin 3 → ℝ) (g1 g2 : Fin 3 → α) (h : α → α → ℝ) :
    ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, w1 c₁ * w2 c₂ * h (g1 c₁) (g2 c₂) =
      ∑ x₁ : α, ∑ x₂ : α,
        (∑ c₁ : Fin 3, w1 c₁ * (if g1 c₁ = x₁ then 1 else 0)) *
        (∑ c₂ : Fin 3, w2 c₂ * (if g2 c₂ = x₂ then 1 else 0)) * h x₁ x₂ := by
  have h1 : ∀ x₁ x₂ : α,
      (∑ c₁ : Fin 3, w1 c₁ * (if g1 c₁ = x₁ then 1 else 0)) *
      (∑ c₂ : Fin 3, w2 c₂ * (if g2 c₂ = x₂ then 1 else 0)) * h x₁ x₂ =
      ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        w1 c₁ * w2 c₂ * ((if g1 c₁ = x₁ then 1 else 0) * (if g2 c₂ = x₂ then 1 else 0) * h x₁ x₂) := by
    intro x₁ x₂
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    congr 1; ext c₁; rw [Finset.sum_mul]
    congr 1; ext c₂; ring
  simp_rw [h1]
  symm
  calc ∑ x₁ : α, ∑ x₂ : α, ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        w1 c₁ * w2 c₂ * ((if g1 c₁ = x₁ then 1 else 0) * (if g2 c₂ = x₂ then 1 else 0) * h x₁ x₂)
      = ∑ x₁ : α, ∑ c₁ : Fin 3, ∑ x₂ : α, ∑ c₂ : Fin 3,
        w1 c₁ * w2 c₂ * ((if g1 c₁ = x₁ then 1 else 0) * (if g2 c₂ = x₂ then 1 else 0) * h x₁ x₂) := by
          congr 1; ext x₁; exact Finset.sum_comm
    _ = ∑ c₁ : Fin 3, ∑ x₁ : α, ∑ c₂ : Fin 3, ∑ x₂ : α,
        w1 c₁ * w2 c₂ * ((if g1 c₁ = x₁ then 1 else 0) * (if g2 c₂ = x₂ then 1 else 0) * h x₁ x₂) := by
          rw [Finset.sum_comm]
          congr 1; ext c₁; congr 1; ext x₁; exact Finset.sum_comm
    _ = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, ∑ x₁ : α, ∑ x₂ : α,
        w1 c₁ * w2 c₂ * ((if g1 c₁ = x₁ then 1 else 0) * (if g2 c₂ = x₂ then 1 else 0) * h x₁ x₂) := by
          congr 1; ext c₁; exact Finset.sum_comm
    _ = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, w1 c₁ * w2 c₂ * h (g1 c₁) (g2 c₂) := by
          congr 1; ext c₁; congr 1; ext c₂
          rw [Finset.sum_eq_single (g1 c₁)]
          · rw [Finset.sum_eq_single (g2 c₂)]
            · simp
            · intro x₂ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₁ _ hne; refine Finset.sum_eq_zero fun x₂ _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h

lemma jp2_marg1 (δ : ℝ) (f₂ : Bool → Bool → Bool) (s₁ s₂ : State3) (a : Bool) :
    ∑ t : State3, (if t.1 = a then jp2 δ f₂ s₁ s₂ t else 0) = p2 δ f₂ s₁.1 s₂.1 a := by
  unfold jp2
  have hcollapse :
      ∑ t : State3, (if t.1 = a then
        ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0)
      = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if f₂ (stepCoin c₁ s₁).1 (stepCoin c₂ s₂).1 = a then 1 else 0) := by
    calc _ = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, ∑ t : State3,
              (if t.1 = a then coinW δ c₁ * coinW δ c₂ *
                (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0) := by
            simp_rw [ite_sum_zero]
            rw [Finset.sum_comm]
            congr 1; ext c₁; exact Finset.sum_comm
      _ = _ := by
            congr 1; ext c₁; congr 1; ext c₂
            rw [Finset.sum_eq_single (apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂))]
            · dsimp only [apply3]
              by_cases h : f₂ (stepCoin c₁ s₁).1 (stepCoin c₂ s₂).1 = a <;> simp [h]
            · intro t _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse, p2_eq_sum_p1]
  rw [sum_coin_pair_factor (coinW δ) (coinW δ)
      (fun c => (stepCoin c s₁).1) (fun c => (stepCoin c s₂).1)
      (fun x₁ x₂ => if f₂ x₁ x₂ = a then 1 else 0)]
  simp_rw [sum_coin_fst]

lemma jp2_marg2 (δ : ℝ) (f₂ : Bool → Bool → Bool) (s₁ s₂ : State3) (b : Bool) :
    ∑ t : State3, (if t.2.1 = b then jp2 δ f₂ s₁ s₂ t else 0) = p2 δ f₂ s₁.2.1 s₂.2.1 b := by
  unfold jp2
  have hcollapse :
      ∑ t : State3, (if t.2.1 = b then
        ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0)
      = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if f₂ (stepCoin c₁ s₁).2.1 (stepCoin c₂ s₂).2.1 = b then 1 else 0) := by
    calc _ = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, ∑ t : State3,
              (if t.2.1 = b then coinW δ c₁ * coinW δ c₂ *
                (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0) := by
            simp_rw [ite_sum_zero]
            rw [Finset.sum_comm]
            congr 1; ext c₁; exact Finset.sum_comm
      _ = _ := by
            congr 1; ext c₁; congr 1; ext c₂
            rw [Finset.sum_eq_single (apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂))]
            · dsimp only [apply3]
              by_cases h : f₂ (stepCoin c₁ s₁).2.1 (stepCoin c₂ s₂).2.1 = b <;> simp [h]
            · intro t _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse, p2_eq_sum_p1]
  rw [sum_coin_pair_factor (coinW δ) (coinW δ)
      (fun c => (stepCoin c s₁).2.1) (fun c => (stepCoin c s₂).2.1)
      (fun x₁ x₂ => if f₂ x₁ x₂ = b then 1 else 0)]
  simp_rw [sum_coin_snd1]

lemma jp2_marg3 (δ : ℝ) (f₂ : Bool → Bool → Bool) (s₁ s₂ : State3) (y : Sym3) :
    ∑ t : State3, (if t.2.2 = y then jp2 δ f₂ s₁ s₂ t else 0) = Q3 δ f₂ s₁.2.2 s₂.2.2 y := by
  unfold jp2 Q3
  have hcollapse :
      ∑ t : State3, (if t.2.2 = y then
        ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0)
      = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          coinW δ c₁ * coinW δ c₂ *
            (if gate3 f₂ (stepCoin c₁ s₁).2.2 (stepCoin c₂ s₂).2.2 = y then 1 else 0) := by
    calc _ = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, ∑ t : State3,
              (if t.2.2 = y then coinW δ c₁ * coinW δ c₂ *
                (if apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂) = t then 1 else 0) else 0) := by
            simp_rw [ite_sum_zero]
            rw [Finset.sum_comm]
            congr 1; ext c₁; exact Finset.sum_comm
      _ = _ := by
            congr 1; ext c₁; congr 1; ext c₂
            rw [Finset.sum_eq_single (apply3 f₂ (stepCoin c₁ s₁) (stepCoin c₂ s₂))]
            · dsimp only [apply3]
              by_cases h : gate3 f₂ (stepCoin c₁ s₁).2.2 (stepCoin c₂ s₂).2.2 = y <;> simp [h]
            · intro t _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse]
  rw [sum_coin_pair_factor (coinW δ) (coinW δ)
      (fun c => (stepCoin c s₁).2.2) (fun c => (stepCoin c s₂).2.2)
      (fun x₁ x₂ => if gate3 f₂ x₁ x₂ = y then 1 else 0)]
  simp_rw [sum_coin_sym3]

noncomputable def jtrans (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (s : Fin (k + 1) → State3) (t : Fin (k + 2) → State3) : ℝ :=
  ∏ j : Fin (k + 2),
    if h0 : (j : ℕ) = 0 then jp1 δ (s 0) (t j)
    else if hk : (j : ℕ) = k + 1 then jp1 δ (s (Fin.last k)) (t j)
    else jp2 δ f₂ (s ⟨(j : ℕ) - 1, by omega⟩) (s ⟨(j : ℕ), by omega⟩) (t j)

noncomputable def jlaw (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    (k : ℕ) → (Fin (k + 1) → State3) → ℝ
  | 0, s => if s 0 = (true, false, Sym3.unk) then 1 else 0
  | k + 1, t => ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s * jtrans δ f₂ k s t

lemma jtrans_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (s : Fin (k + 1) → State3) (t : Fin (k + 2) → State3) : 0 ≤ jtrans δ f₂ k s t := by
  unfold jtrans
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact jp1_nonneg h0 h1 _ _
  · exact jp1_nonneg h0 h1 _ _
  · exact jp2_nonneg h0 h1 f₂ _ _ _

lemma jlaw_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (s : Fin (k + 1) → State3), 0 ≤ jlaw δ f₂ k s
  | 0, s => by unfold jlaw; split_ifs <;> norm_num
  | k + 1, t => by
    unfold jlaw
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (jlaw_nonneg h0 h1 f₂ k s) (jtrans_nonneg h0 h1 f₂ k s t)

lemma fin_zero_eq (j : Fin (0 + 1)) : j = 0 := Fin.ext (by omega)

lemma jlaw_compat (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (s : Fin (k + 1) → State3), jlaw δ f₂ k s ≠ 0 → ∀ j, Compat (s j)
  | 0, s, h, j => by
    unfold jlaw at h
    rw [fin_zero_eq j]
    have hs : s 0 = (true, false, Sym3.unk) := by
      by_contra hne; exact h (by simp [hne])
    simp [hs, Compat]
  | k + 1, t, h, j => by
    unfold jlaw at h
    have hex : ∃ s : Fin (k + 1) → State3, jlaw δ f₂ k s * jtrans δ f₂ k s t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Finset.sum_eq_zero fun s _ => hall s)
    rcases hex with ⟨s, hst⟩
    have hs0 : jlaw δ f₂ k s ≠ 0 := left_ne_zero_of_mul hst
    have ht0 : jtrans δ f₂ k s t ≠ 0 := right_ne_zero_of_mul hst
    have hcs := jlaw_compat δ f₂ k s hs0
    unfold jtrans at ht0
    have hfj : (if h0 : (j : ℕ) = 0 then jp1 δ (s 0) (t j)
        else if hk : (j : ℕ) = k + 1 then jp1 δ (s (Fin.last k)) (t j)
        else jp2 δ f₂ (s ⟨(j : ℕ) - 1, by omega⟩) (s ⟨(j : ℕ), by omega⟩) (t j)) ≠ 0 :=
      fun hz => ht0 (Finset.prod_eq_zero (Finset.mem_univ j) hz)
    split_ifs at hfj
    · exact jp1_compat (hcs 0) hfj
    · exact jp1_compat (hcs (Fin.last k)) hfj
    · exact jp2_compat (hcs _) (hcs _) hfj

lemma prod_ite_proj {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq β]
    (π : α → β) (F : Fin n → α → ℝ) (y : Fin n → β) :
    ∑ t : Fin n → α, (if (fun j => π (t j)) = y then ∏ j : Fin n, F j (t j) else 0) =
      ∏ j : Fin n, ∑ a : α, (if π a = y j then F j a else 0) := by
  rw [Fintype.prod_sum]
  congr 1; ext t
  by_cases h : (fun j => π (t j)) = y
  · rw [if_pos h]
    refine (Finset.prod_congr rfl fun j _ => ?_).symm
    have hj : π (t j) = y j := congr_fun h j
    rw [if_pos hj]
  · rw [if_neg h]
    have hex : ∃ j, π (t j) ≠ y j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

lemma jtrans_marg1 (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (s : Fin (k + 1) → State3) (x : Fin (k + 2) → Bool) :
    ∑ t : Fin (k + 2) → State3, (if (fun j => (t j).1) = x then jtrans δ f₂ k s t else 0) =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun j => (s j).1) x := by
  unfold jtrans OMA.S_arxiv_2010_01390.trans
  let F : Fin (k + 2) → State3 → ℝ := fun j a =>
    if h0 : (j : ℕ) = 0 then jp1 δ (s 0) a
    else if hk : (j : ℕ) = k + 1 then jp1 δ (s (Fin.last k)) a
    else jp2 δ f₂ (s ⟨(j : ℕ) - 1, by omega⟩) (s ⟨(j : ℕ), by omega⟩) a
  change ∑ t : Fin (k + 2) → State3,
    (if (fun j => (t j).1) = x then ∏ j : Fin (k + 2), F j (t j) else 0) = _
  rw [prod_ite_proj (fun a : State3 => a.1) F x]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp [F]
  split_ifs
  · exact jp1_marg1 δ _ _
  · exact jp1_marg1 δ _ _
  · exact jp2_marg1 δ f₂ _ _ _

lemma jtrans_marg2 (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (s : Fin (k + 1) → State3) (x : Fin (k + 2) → Bool) :
    ∑ t : Fin (k + 2) → State3, (if (fun j => (t j).2.1) = x then jtrans δ f₂ k s t else 0) =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun j => (s j).2.1) x := by
  unfold jtrans OMA.S_arxiv_2010_01390.trans
  let F : Fin (k + 2) → State3 → ℝ := fun j a =>
    if h0 : (j : ℕ) = 0 then jp1 δ (s 0) a
    else if hk : (j : ℕ) = k + 1 then jp1 δ (s (Fin.last k)) a
    else jp2 δ f₂ (s ⟨(j : ℕ) - 1, by omega⟩) (s ⟨(j : ℕ), by omega⟩) a
  change ∑ t : Fin (k + 2) → State3,
    (if (fun j => (t j).2.1) = x then ∏ j : Fin (k + 2), F j (t j) else 0) = _
  rw [prod_ite_proj (fun a : State3 => a.2.1) F x]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp [F]
  split_ifs
  · exact jp1_marg2 δ _ _
  · exact jp1_marg2 δ _ _
  · exact jp2_marg2 δ f₂ _ _ _

lemma jtrans_marg3 (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (s : Fin (k + 1) → State3) (y : Fin (k + 2) → Sym3) :
    ∑ t : Fin (k + 2) → State3, (if (fun j => (t j).2.2) = y then jtrans δ f₂ k s t else 0) =
      ytrans δ f₂ k (fun j => (s j).2.2) y := by
  unfold jtrans ytrans
  let F : Fin (k + 2) → State3 → ℝ := fun j a =>
    if h0 : (j : ℕ) = 0 then jp1 δ (s 0) a
    else if hk : (j : ℕ) = k + 1 then jp1 δ (s (Fin.last k)) a
    else jp2 δ f₂ (s ⟨(j : ℕ) - 1, by omega⟩) (s ⟨(j : ℕ), by omega⟩) a
  change ∑ t : Fin (k + 2) → State3,
    (if (fun j => (t j).2.2) = y then ∏ j : Fin (k + 2), F j (t j) else 0) = _
  rw [prod_ite_proj (fun a : State3 => a.2.2) F y]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp [F]
  split_ifs
  · exact jp1_marg3 δ _ _
  · exact jp1_marg3 δ _ _
  · exact jp2_marg3 δ f₂ _ _ _

lemma jlaw_marg1 (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (x : Fin (k + 1) → Bool),
      ∑ s : Fin (k + 1) → State3, (if (fun j => (s j).1) = x then jlaw δ f₂ k s else 0) =
        law δ id f₂ k true x
  | 0, x => by
    unfold jlaw law
    let s0 : Fin 1 → State3 := fun _ => (true, false, Sym3.unk)
    rw [Finset.sum_eq_single s0]
    · have h1 : (s0 0 = (true, false, Sym3.unk)) := rfl
      rw [if_pos h1]
      by_cases hx : x 0 = true
      · rw [if_pos hx, if_pos]
        ext j; rw [fin_zero_eq j]; exact hx.symm
      · rw [if_neg hx, if_neg]
        intro heq; exact hx (congr_fun heq 0).symm
    · intro s _ hne
      have hs0 : s 0 ≠ (true, false, Sym3.unk) := fun heq =>
        hne (funext fun j => by rw [fin_zero_eq j]; exact heq)
      simp [hs0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, y => by
    unfold jlaw law
    calc ∑ t : Fin (k + 2) → State3,
          (if (fun j => (t j).1) = y then
            ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s * jtrans δ f₂ k s t else 0)
        = ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s *
            ∑ t : Fin (k + 2) → State3,
              (if (fun j => (t j).1) = y then jtrans δ f₂ k s t else 0) := by
          simp_rw [ite_sum_zero]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.mul_sum]
          congr 1; ext t; split_ifs <;> ring
      _ = ∑ s : Fin (k + 1) → State3,
            jlaw δ f₂ k s * OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun j => (s j).1) y := by
          simp_rw [jtrans_marg1]
      _ = ∑ x : Fin (k + 1) → Bool,
            (∑ s : Fin (k + 1) → State3,
              if (fun j => (s j).1) = x then jlaw δ f₂ k s else 0) *
              OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.sum_eq_single (fun j => (s j).1)]
          · simp
          · intro x _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ x : Fin (k + 1) → Bool,
            law δ id f₂ k true x * OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
          simp_rw [jlaw_marg1 δ f₂ k]

lemma jlaw_marg2 (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (x : Fin (k + 1) → Bool),
      ∑ s : Fin (k + 1) → State3, (if (fun j => (s j).2.1) = x then jlaw δ f₂ k s else 0) =
        law δ id f₂ k false x
  | 0, x => by
    unfold jlaw law
    let s0 : Fin 1 → State3 := fun _ => (true, false, Sym3.unk)
    rw [Finset.sum_eq_single s0]
    · have h1 : (s0 0 = (true, false, Sym3.unk)) := rfl
      rw [if_pos h1]
      by_cases hx : x 0 = false
      · rw [if_pos hx, if_pos]
        ext j; rw [fin_zero_eq j]; exact hx.symm
      · rw [if_neg hx, if_neg]
        intro heq; exact hx (congr_fun heq 0).symm
    · intro s _ hne
      have hs0 : s 0 ≠ (true, false, Sym3.unk) := fun heq =>
        hne (funext fun j => by rw [fin_zero_eq j]; exact heq)
      simp [hs0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, y => by
    unfold jlaw law
    calc ∑ t : Fin (k + 2) → State3,
          (if (fun j => (t j).2.1) = y then
            ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s * jtrans δ f₂ k s t else 0)
        = ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s *
            ∑ t : Fin (k + 2) → State3,
              (if (fun j => (t j).2.1) = y then jtrans δ f₂ k s t else 0) := by
          simp_rw [ite_sum_zero]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.mul_sum]
          congr 1; ext t; split_ifs <;> ring
      _ = ∑ s : Fin (k + 1) → State3,
            jlaw δ f₂ k s * OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun j => (s j).2.1) y := by
          simp_rw [jtrans_marg2]
      _ = ∑ x : Fin (k + 1) → Bool,
            (∑ s : Fin (k + 1) → State3,
              if (fun j => (s j).2.1) = x then jlaw δ f₂ k s else 0) *
              OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.sum_eq_single (fun j => (s j).2.1)]
          · simp
          · intro x _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ x : Fin (k + 1) → Bool,
            law δ id f₂ k false x * OMA.S_arxiv_2010_01390.trans δ id f₂ k x y := by
          simp_rw [jlaw_marg2 δ f₂ k]

lemma jlaw_marg3 (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (y : Fin (k + 1) → Sym3),
      ∑ s : Fin (k + 1) → State3, (if (fun j => (s j).2.2) = y then jlaw δ f₂ k s else 0) =
        ylaw δ f₂ k y
  | 0, y => by
    unfold jlaw ylaw
    let s0 : Fin 1 → State3 := fun _ => (true, false, Sym3.unk)
    rw [Finset.sum_eq_single s0]
    · have h1 : (s0 0 = (true, false, Sym3.unk)) := rfl
      rw [if_pos h1]
      by_cases hy : y 0 = Sym3.unk
      · rw [if_pos hy, if_pos]
        ext j; rw [fin_zero_eq j]; exact hy.symm
      · rw [if_neg hy, if_neg]
        intro heq; exact hy (congr_fun heq 0).symm
    · intro s _ hne
      have hs0 : s 0 ≠ (true, false, Sym3.unk) := fun heq =>
        hne (funext fun j => by rw [fin_zero_eq j]; exact heq)
      simp [hs0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, y => by
    unfold jlaw ylaw
    calc ∑ t : Fin (k + 2) → State3,
          (if (fun j => (t j).2.2) = y then
            ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s * jtrans δ f₂ k s t else 0)
        = ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s *
            ∑ t : Fin (k + 2) → State3,
              (if (fun j => (t j).2.2) = y then jtrans δ f₂ k s t else 0) := by
          simp_rw [ite_sum_zero]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.mul_sum]
          congr 1; ext t; split_ifs <;> ring
      _ = ∑ s : Fin (k + 1) → State3, jlaw δ f₂ k s * ytrans δ f₂ k (fun j => (s j).2.2) y := by
          simp_rw [jtrans_marg3]
      _ = ∑ z : Fin (k + 1) → Sym3,
            (∑ s : Fin (k + 1) → State3,
              if (fun j => (s j).2.2) = z then jlaw δ f₂ k s else 0) * ytrans δ f₂ k z y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.sum_eq_single (fun j => (s j).2.2)]
          · simp
          · intro z _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ z : Fin (k + 1) → Sym3, ylaw δ f₂ k z * ytrans δ f₂ k z y := by
          simp_rw [jlaw_marg3 δ f₂ k]

/-- Master coupling bound: tv ≤ P(∃ j, Y_{k, j} = unk). -/
lemma tv_le_prob_unk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    tv δ id f₂ k ≤
      ∑ y : Fin (k + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0 := by
  unfold tv
  have hdiff : ∀ x : Fin (k + 1) → Bool,
      |law δ id f₂ k true x - law δ id f₂ k false x| ≤
        ∑ s : Fin (k + 1) → State3,
          (if (fun j => (s j).1) = x ∧ (fun j => (s j).2.1) ≠ x then jlaw δ f₂ k s else 0) +
        ∑ s : Fin (k + 1) → State3,
          (if (fun j => (s j).2.1) = x ∧ (fun j => (s j).1) ≠ x then jlaw δ f₂ k s else 0) := by
    intro x
    rw [← jlaw_marg1 δ f₂ k x, ← jlaw_marg2 δ f₂ k x, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hnn := jlaw_nonneg h0 h1 f₂ k s
    by_cases h1x : (fun j => (s j).1) = x <;> by_cases h2x : (fun j => (s j).2.1) = x <;>
      simp [h1x, h2x, abs_of_nonneg hnn]
  have hsum :
      ∑ x : Fin (k + 1) → Bool, |law δ id f₂ k true x - law δ id f₂ k false x| ≤
        2 * ∑ s : Fin (k + 1) → State3,
          if (fun j => (s j).1) ≠ (fun j => (s j).2.1) then jlaw δ f₂ k s else 0 := by
    calc ∑ x : Fin (k + 1) → Bool, |law δ id f₂ k true x - law δ id f₂ k false x|
        ≤ ∑ x : Fin (k + 1) → Bool,
            ((∑ s : Fin (k + 1) → State3,
                if (fun j => (s j).1) = x ∧ (fun j => (s j).2.1) ≠ x then jlaw δ f₂ k s else 0) +
             (∑ s : Fin (k + 1) → State3,
                if (fun j => (s j).2.1) = x ∧ (fun j => (s j).1) ≠ x then jlaw δ f₂ k s else 0)) :=
          Finset.sum_le_sum fun x _ => hdiff x
      _ = (∑ s : Fin (k + 1) → State3, ∑ x : Fin (k + 1) → Bool,
              if (fun j => (s j).1) = x ∧ (fun j => (s j).2.1) ≠ x then jlaw δ f₂ k s else 0) +
          (∑ s : Fin (k + 1) → State3, ∑ x : Fin (k + 1) → Bool,
              if (fun j => (s j).2.1) = x ∧ (fun j => (s j).1) ≠ x then jlaw δ f₂ k s else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_comm
          · exact Finset.sum_comm
      _ = (∑ s : Fin (k + 1) → State3,
              if (fun j => (s j).1) ≠ (fun j => (s j).2.1) then jlaw δ f₂ k s else 0) +
          (∑ s : Fin (k + 1) → State3,
              if (fun j => (s j).1) ≠ (fun j => (s j).2.1) then jlaw δ f₂ k s else 0) := by
          congr 1
          · congr 1; ext s
            rw [Finset.sum_eq_single (fun j => (s j).1)]
            · by_cases hne : (fun j => (s j).1) ≠ (fun j => (s j).2.1)
              · simp [hne, Ne.symm hne]
              · push Not at hne; simp [hne]
            · intro x _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · congr 1; ext s
            rw [Finset.sum_eq_single (fun j => (s j).2.1)]
            · by_cases hne : (fun j => (s j).1) ≠ (fun j => (s j).2.1)
              · simp [hne]
              · push Not at hne; simp [hne]
            · intro x _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = 2 * _ := by ring
  have hunk :
      ∑ s : Fin (k + 1) → State3,
        (if (fun j => (s j).1) ≠ (fun j => (s j).2.1) then jlaw δ f₂ k s else 0) ≤
      ∑ y : Fin (k + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0 := by
    simp_rw [← jlaw_marg3 δ f₂ k]
    calc ∑ s : Fin (k + 1) → State3,
            (if (fun j => (s j).1) ≠ (fun j => (s j).2.1) then jlaw δ f₂ k s else 0)
        ≤ ∑ s : Fin (k + 1) → State3,
            (if (∃ j, (s j).2.2 = Sym3.unk) then jlaw δ f₂ k s else 0) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hne : (fun j => (s j).1) ≠ (fun j => (s j).2.1)
          · rw [if_pos hne]
            by_cases hj0 : jlaw δ f₂ k s = 0
            · rw [hj0]; split_ifs <;> linarith
            · have hcs := jlaw_compat δ f₂ k s hj0
              have hex : ∃ j, (s j).2.2 = Sym3.unk := by
                by_contra hall; push Not at hall
                apply hne; funext j
                have hcj := hcs j
                cases hy : (s j).2.2
                · simp [Compat, hy] at hcj; rw [hcj.1, hcj.2]
                · simp [Compat, hy] at hcj; rw [hcj.1, hcj.2]
                · exact absurd hy (hall j)
              rw [if_pos hex]
          · rw [if_neg hne]; split_ifs
            · exact jlaw_nonneg h0 h1 f₂ k s
            · rfl
      _ = ∑ y : Fin (k + 1) → Sym3,
            if (∃ j, y j = Sym3.unk) then
              ∑ s : Fin (k + 1) → State3, if (fun j => (s j).2.2) = y then jlaw δ f₂ k s else 0
            else 0 := by
          simp_rw [ite_sum_zero]
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.sum_eq_single (fun j => (s j).2.2)]
          · by_cases hex : ∃ j, (s j).2.2 = Sym3.unk <;> simp [hex]
          · intro y _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
  linarith

noncomputable def countUnk {k : ℕ} (y : Fin (k + 1) → Sym3) : ℝ :=
  ∑ j : Fin (k + 1), if y j = Sym3.unk then 1 else 0

lemma prob_unk_le_expect_count {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (k : ℕ) :
    (∑ y : Fin (k + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) ≤
      ∑ y : Fin (k + 1) → Sym3, ylaw δ f₂ k y * countUnk y := by
  refine Finset.sum_le_sum fun y _ => ?_
  have hnn := ylaw_nonneg h0 h1 f₂ k y
  by_cases hex : ∃ j, y j = Sym3.unk
  · rw [if_pos hex]
    rcases hex with ⟨j0, hj0⟩
    have hge1 : 1 ≤ countUnk y := by
      unfold countUnk
      calc (1 : ℝ) = if y j0 = Sym3.unk then 1 else 0 := by simp [hj0]
        _ ≤ ∑ j : Fin (k + 1), if y j = Sym3.unk then 1 else 0 :=
          Finset.single_le_sum (f := fun j => if y j = Sym3.unk then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
    nlinarith
  · rw [if_neg hex]
    refine mul_nonneg hnn (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)

/-! ### Section 4: Linear coordinate marginal expectation under ytrans -/

lemma sum_ytrans_coord (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Sym3) (j : Fin (k + 2)) (g : Sym3 → ℝ) :
    ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * g (y j) =
      ∑ a : Sym3,
        (if h0 : (j : ℕ) = 0 then W3 δ (x 0) a
         else if hk : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
         else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a) * g a := by
  unfold ytrans
  let F : Fin (k + 2) → Sym3 → ℝ := fun i a =>
    if h0 : (i : ℕ) = 0 then W3 δ (x 0) a
    else if hk : (i : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
    else Q3 δ f₂ (x ⟨(i : ℕ) - 1, by omega⟩) (x ⟨(i : ℕ), by omega⟩) a
  have hsumF : ∀ i, ∑ a : Sym3, F i a = 1 := by
    intro i; dsimp [F]; split_ifs
    · exact W3_sum δ _
    · exact W3_sum δ _
    · exact Q3_sum δ f₂ _ _
  have hprod : ∀ y : Fin (k + 2) → Sym3,
      (∏ i : Fin (k + 2), F i (y i)) * g (y j) =
        ∏ i : Fin (k + 2), if i = j then F i (y i) * g (y i) else F i (y i) := by
    intro y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    rw [mul_assoc, mul_comm (∏ x ∈ Finset.univ.erase j, F x (y x)) (g (y j)), ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  change ∑ y : Fin (k + 2) → Sym3, (∏ i : Fin (k + 2), F i (y i)) * g (y j) =
    ∑ a : Sym3, F j a * g a
  simp_rw [hprod]
  let G : Fin (k + 2) → Sym3 → ℝ := fun i a => if i = j then F i a * g a else F i a
  change ∑ y : Fin (k + 2) → Sym3, ∏ i : Fin (k + 2), G i (y i) = ∑ a : Sym3, F j a * g a
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hjG : ∑ a : Sym3, G j a = ∑ a : Sym3, F j a * g a := by simp [G]
  have hrest : ∏ i ∈ Finset.univ.erase j, ∑ a : Sym3, G i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [G, Finset.ne_of_mem_erase hi, hsumF i]
  rw [hjG, hrest, mul_one]

lemma W3_unk_eq (δ : ℝ) (a : Sym3) :
    W3 δ a Sym3.unk = (1 - 2 * δ) * (if a = Sym3.unk then 1 else 0) := by
  cases a <;> simp [W3]

/-! ### Section 5: Canonical cases Constant (false), Dictator (projL), Negated Dictator (negL) -/

lemma Q3_constFalse_unk (δ : ℝ) (a c : Sym3) : Q3 δ constFalse a c Sym3.unk = 0 := by
  unfold Q3
  refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
  have hne : gate3 constFalse x₁ x₂ ≠ Sym3.unk := by
    cases x₁ <;> cases x₂ <;> decide
  simp [hne]

lemma tendsto_constFalse {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id constFalse) atTop (𝓝 0) := by
  have h0eq : ∑ x : Fin 1 → Sym3, ylaw δ constFalse 0 x * countUnk x = 1 := by
    let y0 : Fin 1 → Sym3 := fun _ => Sym3.unk
    rw [Finset.sum_eq_single y0]
    · simp [y0, ylaw, countUnk]
    · intro y _ hne
      have hy0 : y 0 ≠ Sym3.unk := fun heq =>
        hne (funext fun j => by rw [fin_zero_eq j]; exact heq)
      simp [ylaw, hy0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbound : ∀ k : ℕ, ∑ y : Fin (k + 1) → Sym3, ylaw δ constFalse k y * countUnk y ≤
      2 * (1 - 2 * δ) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [h0eq]; norm_num
    | succ k ih =>
      have hstep : ∀ x : Fin (k + 1) → Sym3,
          ∑ y : Fin (k + 2) → Sym3, ytrans δ constFalse k x y * countUnk y ≤
            (if k = 0 then 2 * (1 - 2 * δ) * countUnk x else (1 - 2 * δ) * countUnk x) := by
        intro x
        unfold countUnk
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [sum_ytrans_coord δ constFalse k x _ (fun a => if a = Sym3.unk then (1 : ℝ) else 0)]
        have hterm : ∀ j : Fin (k + 2),
            (∑ a : Sym3,
              (if h0 : (j : ℕ) = 0 then W3 δ (x 0) a
               else if hk : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
               else Q3 δ constFalse (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a) *
              (if a = Sym3.unk then (1 : ℝ) else 0)) =
            if (j : ℕ) = 0 then (1 - 2 * δ) * (if x 0 = Sym3.unk then 1 else 0)
            else if (j : ℕ) = k + 1 then (1 - 2 * δ) * (if x (Fin.last k) = Sym3.unk then 1 else 0)
            else 0 := by
          intro j
          rw [Finset.sum_eq_single Sym3.unk]
          · simp only [↓reduceIte, mul_one]
            by_cases h0j : (j : ℕ) = 0
            · rw [dif_pos h0j, if_pos h0j]; exact W3_unk_eq δ (x 0)
            · by_cases hkj : (j : ℕ) = k + 1
              · rw [dif_neg h0j, dif_pos hkj, if_neg h0j, if_pos hkj]
                exact W3_unk_eq δ (x (Fin.last k))
              · rw [dif_neg h0j, dif_neg hkj, if_neg h0j, if_neg hkj]
                exact Q3_constFalse_unk δ _ _
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm]
        have hsum_end :
            ∑ j : Fin (k + 2),
              (if (j : ℕ) = 0 then (1 - 2 * δ) * (if x 0 = Sym3.unk then 1 else 0)
               else if (j : ℕ) = k + 1 then (1 - 2 * δ) * (if x (Fin.last k) = Sym3.unk then 1 else 0)
               else (0 : ℝ)) =
            (1 - 2 * δ) * ((if x 0 = Sym3.unk then 1 else 0) +
                           (if x (Fin.last k) = Sym3.unk then 1 else 0)) := by
          have h0last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
            intro h; have := congr_arg Fin.val h; simp at this
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 2)))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin (k + 2))).erase (Fin.last (k + 1)),
              (if (j : ℕ) = 0 then (1 - 2 * δ) * (if x 0 = Sym3.unk then 1 else 0)
               else if (j : ℕ) = k + 1 then (1 - 2 * δ) * (if x (Fin.last k) = Sym3.unk then 1 else 0)
               else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have h1j : j ≠ Fin.last (k + 1) := (Finset.mem_erase.mp hj).1
            have h2j : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hv1 : (j : ℕ) ≠ 0 := fun hv => h2j (Fin.ext hv)
            have hv2 : (j : ℕ) ≠ k + 1 := fun hv => h1j (Fin.ext hv)
            simp [hv1, hv2]
          rw [hrest, add_zero]
          have hv0 : ((0 : Fin (k + 2)) : ℕ) = 0 := rfl
          have hvl : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := rfl
          have hvl0 : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≠ 0 := by simp
          rw [if_pos hv0, if_neg hvl0, if_pos hvl]
          ring
        rw [hsum_end]
        by_cases hk0 : k = 0
        · rw [if_pos hk0]
          subst hk0
          have hfin : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [hfin, Fin.sum_univ_one]
          linarith
        · rw [if_neg hk0]
          have hne0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
            intro h; have := congr_arg Fin.val h; simp at this; exact hk0 this.symm
          have hle2 :
              (if x 0 = Sym3.unk then (1 : ℝ) else 0) +
              (if x (Fin.last k) = Sym3.unk then 1 else 0) ≤
              ∑ j : Fin (k + 1), if x j = Sym3.unk then 1 else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ _⟩)]
            have hnn : 0 ≤ ∑ j ∈ (Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k),
                if x j = Sym3.unk then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
          have hmul : (1 - 2 * δ) * ((if x 0 = Sym3.unk then (1 : ℝ) else 0) +
              (if x (Fin.last k) = Sym3.unk then 1 else 0)) ≤
              (1 - 2 * δ) * ∑ j : Fin (k + 1), if x j = Sym3.unk then 1 else 0 :=
            mul_le_mul_of_nonneg_left hle2 (by linarith)
          simpa only [Finset.mul_sum] using hmul
      calc ∑ y : Fin (k + 2) → Sym3, ylaw δ constFalse (k + 1) y * countUnk y
          = ∑ x : Fin (k + 1) → Sym3, ylaw δ constFalse k x *
              ∑ y : Fin (k + 2) → Sym3, ytrans δ constFalse k x y * countUnk y := by
            simp_rw [ylaw, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; ext x; congr 1; ext y; ring
        _ ≤ ∑ x : Fin (k + 1) → Sym3, ylaw δ constFalse k x *
              (if k = 0 then 2 * (1 - 2 * δ) * countUnk x else (1 - 2 * δ) * countUnk x) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hstep x) (ylaw_nonneg h0 h1 constFalse k x)
        _ ≤ 2 * (1 - 2 * δ) ^ (k + 1) := by
            by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte]
              subst hk0
              have hfac : ∑ x : Fin 1 → Sym3, ylaw δ constFalse 0 x * (2 * (1 - 2 * δ) * countUnk x) =
                  2 * (1 - 2 * δ) * ∑ x : Fin 1 → Sym3, ylaw δ constFalse 0 x * countUnk x := by
                rw [Finset.mul_sum]; congr 1; ext x; ring
              rw [hfac, h0eq]; ring_nf; rfl
            · simp only [hk0, ↓reduceIte]
              have hfac : ∑ x : Fin (k + 1) → Sym3, ylaw δ constFalse k x * ((1 - 2 * δ) * countUnk x) =
                  (1 - 2 * δ) * ∑ x : Fin (k + 1) → Sym3, ylaw δ constFalse k x * countUnk x := by
                rw [Finset.mul_sum]; congr 1; ext x; ring
              rw [hfac, pow_succ]
              have hnn : 0 ≤ 1 - 2 * δ := by linarith
              nlinarith
  refine squeeze_zero (tv_nonneg δ id constFalse)
    (fun k => (tv_le_prob_unk h0 h1 constFalse k).trans
      ((prob_unk_le_expect_count h0 h1 constFalse k).trans (hbound k))) ?_
  have hlim : Tendsto (fun k : ℕ => (1 - 2 * δ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using hlim.const_mul 2

/-- Combined proof for Dictator (projL) and Negated Dictator (negL). -/
lemma tendsto_dictator_like {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (hgate : ∀ a c, gate3 f₂ a c = Sym3.unk ↔ a = Sym3.unk) :
    Tendsto (tv δ id f₂) atTop (𝓝 0) := by
  let phi : {k : ℕ} → (Fin (k + 1) → Sym3) → ℝ := fun {k} y =>
    ∑ j : Fin (k + 1), (if (j : ℕ) = 0 then (1 / δ) else 1) * (if y j = Sym3.unk then 1 else 0)
  have hQ3_unk : ∀ a c : Sym3, Q3 δ f₂ a c Sym3.unk =
      (1 - 2 * δ) * (if a = Sym3.unk then 1 else 0) := by
    intro a c
    unfold Q3
    simp_rw [hgate]
    calc ∑ x₁ : Sym3, ∑ x₂ : Sym3,
          W3 δ a x₁ * W3 δ c x₂ * (if x₁ = Sym3.unk then 1 else 0)
        = ∑ x₁ : Sym3, (W3 δ a x₁ * (if x₁ = Sym3.unk then 1 else 0)) * (∑ x₂ : Sym3, W3 δ c x₂) := by
          congr 1; ext x₁; rw [Finset.mul_sum]; congr 1; ext x₂; ring
      _ = ∑ x₁ : Sym3, W3 δ a x₁ * (if x₁ = Sym3.unk then 1 else 0) := by
          simp_rw [W3_sum, mul_one]
      _ = W3 δ a Sym3.unk := by
          rw [Finset.sum_eq_single Sym3.unk]
          · simp
          · intro x _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (1 - 2 * δ) * (if a = Sym3.unk then 1 else 0) := W3_unk_eq δ a
  have hstep : ∀ (k : ℕ) (x : Fin (k + 1) → Sym3),
      ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * phi y ≤ (1 - δ) * phi x := by
    intro k x
    dsimp only [phi]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ j : Fin (k + 2),
        ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y *
          ((if (j : ℕ) = 0 then 1 / δ else 1) * (if y j = Sym3.unk then 1 else 0)) =
        ∑ a : Sym3,
          (if h0j : (j : ℕ) = 0 then W3 δ (x 0) a
           else if hkj : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
           else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a) *
          ((if (j : ℕ) = 0 then 1 / δ else 1) * (if a = Sym3.unk then (1 : ℝ) else 0)) :=
      fun j => sum_ytrans_coord δ f₂ k x j
        (fun a => (if (j : ℕ) = 0 then 1 / δ else 1) * (if a = Sym3.unk then (1 : ℝ) else 0))
    simp_rw [hcoord]
    have hterm : ∀ j : Fin (k + 2),
        (∑ a : Sym3,
          (if h0j : (j : ℕ) = 0 then W3 δ (x 0) a
           else if hkj : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
           else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a) *
          ((if (j : ℕ) = 0 then 1 / δ else 1) * (if a = Sym3.unk then (1 : ℝ) else 0))) =
        if h0j : (j : ℕ) = 0 then
          (1 - 2 * δ) * (1 / δ) * (if x 0 = Sym3.unk then 1 else 0)
        else
          (1 - 2 * δ) * (if x ⟨(j : ℕ) - 1, by omega⟩ = Sym3.unk then 1 else 0) := by
      intro j
      rw [Finset.sum_eq_single Sym3.unk]
      · simp only [↓reduceIte, mul_one]
        by_cases h0j : (j : ℕ) = 0
        · rw [dif_pos h0j, dif_pos h0j, if_pos h0j, W3_unk_eq]; ring
        · by_cases hkj : (j : ℕ) = k + 1
          · have hlast : (⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]; omega
            rw [dif_neg h0j, dif_pos hkj, dif_neg h0j, if_neg h0j, mul_one, hlast, W3_unk_eq]
          · rw [dif_neg h0j, dif_neg hkj, dif_neg h0j, if_neg h0j, mul_one, hQ3_unk]
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    rw [Fin.sum_univ_succ]
    have h0term : (0 : Fin (k + 2)).val = 0 := rfl
    simp only [h0term, ↓reduceDIte]
    have hsucc : ∀ i : Fin (k + 1),
        (if h : (i.succ : ℕ) = 0 then
          (1 - 2 * δ) * (1 / δ) * (if x 0 = Sym3.unk then 1 else 0)
         else
          (1 - 2 * δ) * (if x ⟨(i.succ : ℕ) - 1, by omega⟩ = Sym3.unk then 1 else 0)) =
        (1 - 2 * δ) * (if x i = Sym3.unk then 1 else 0) := by
      intro i
      have hne : (i.succ : ℕ) ≠ 0 := by simp
      rw [dif_neg hne]
      have hi : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (k + 1)) = i := by ext; simp
      rw [hi]
    simp_rw [hsucc]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0eq : (0 : Fin (k + 1)).val = 0 := rfl
    have hne_succ : ∀ i : Fin k, ((i.succ : Fin (k + 1)) : ℕ) ≠ 0 := fun i => by simp
    simp only [h0eq, hne_succ, ↓reduceIte, one_mul]
    have hhead : (1 - 2 * δ) * (1 / δ) * (if x 0 = Sym3.unk then (1 : ℝ) else 0) +
        (1 - 2 * δ) * (if x 0 = Sym3.unk then 1 else 0) ≤
        (1 - δ) * (1 / δ * (if x 0 = Sym3.unk then 1 else 0)) := by
      have hcoeff : (1 - 2 * δ) * (1 / δ) + (1 - 2 * δ) ≤ (1 - δ) * (1 / δ) := by
        have hdiff : (1 - δ) * (1 / δ) - ((1 - 2 * δ) * (1 / δ) + (1 - 2 * δ)) = 2 * δ := by
          field_simp; ring
        linarith
      by_cases hx0 : x 0 = Sym3.unk
      · simp only [hx0, ↓reduceIte, mul_one]; exact hcoeff
      · simp only [hx0, ↓reduceIte, mul_zero, add_zero, le_refl]
    have htail : ∑ i : Fin k, (1 - 2 * δ) * (if x i.succ = Sym3.unk then (1 : ℝ) else 0) ≤
        ∑ i : Fin k, (1 - δ) * (if x i.succ = Sym3.unk then 1 else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hxi : x i.succ = Sym3.unk
      · simp only [hxi, ↓reduceIte, mul_one]; linarith
      · simp only [hxi, ↓reduceIte, mul_zero, le_refl]
    linarith
  have hbound : ∀ k : ℕ, ∑ y : Fin (k + 1) → Sym3, ylaw δ f₂ k y * phi y ≤ (1 - δ) ^ k * (1 / δ) := by
    intro k
    induction k with
    | zero =>
      let y0 : Fin 1 → Sym3 := fun _ => Sym3.unk
      rw [Finset.sum_eq_single y0]
      · simp [y0, ylaw, phi]
      · intro y _ hne
        have hy0 : y 0 ≠ Sym3.unk := fun heq =>
          hne (funext fun j => by rw [fin_zero_eq j]; exact heq)
        simp [ylaw, hy0]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      calc ∑ y : Fin (k + 2) → Sym3, ylaw δ f₂ (k + 1) y * phi y
          = ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x *
              ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * phi y := by
            simp_rw [ylaw, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; ext x; congr 1; ext y; ring
        _ ≤ ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x * ((1 - δ) * phi x) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hstep k x) (ylaw_nonneg h0 h1 f₂ k x)
        _ = (1 - δ) * ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x * phi x := by
            rw [Finset.mul_sum]; congr 1; ext x; ring
        _ ≤ (1 - δ) * ((1 - δ) ^ k * (1 / δ)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - δ) ^ (k + 1) * (1 / δ) := by rw [pow_succ]; ring
  have hcount_le_phi : ∀ (k : ℕ) (y : Fin (k + 1) → Sym3), countUnk y ≤ phi y := by
    intro k y
    unfold countUnk
    dsimp only [phi]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1d : 1 ≤ 1 / δ := by rw [le_div_iff₀ h0]; linarith
    split_ifs <;> linarith
  refine squeeze_zero (tv_nonneg δ id f₂)
    (fun k => (tv_le_prob_unk h0 h1 f₂ k).trans
      ((prob_unk_le_expect_count h0 h1 f₂ k).trans
        ((Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hcount_le_phi k y) (ylaw_nonneg h0 h1 f₂ k y)).trans
          (hbound k)))) ?_
  have hlim : Tendsto (fun k : ℕ => (1 - δ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using hlim.mul_const (1 / δ)

lemma tendsto_projL {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id projL) atTop (𝓝 0) :=
  tendsto_dictator_like h0 h1 projL (fun a c => by cases a <;> cases c <;> decide)

lemma tendsto_negL {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id negL) atTop (𝓝 0) :=
  tendsto_dictator_like h0 h1 negL (fun a c => by cases a <;> cases c <;> decide)


lemma tendsto_of_prob_unk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool)
    (h : Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) atTop (𝓝 0)) :
    Tendsto (tv δ id f₂) atTop (𝓝 0) :=
  squeeze_zero (tv_nonneg δ id f₂) (tv_le_prob_unk h0 h1 f₂) h

namespace DeBruijn

-- Part A: Generic De Bruijn Cyclic Supermartingale Contraction

noncomputable def ytransN (δ : ℝ) (f₂ : Bool → Bool → Bool) (m : ℕ) :
    (t : ℕ) → (Fin (m + 1) → Sym3) → (Fin (m + t + 1) → Sym3) → ℝ
  | 0, x, z => if x = z then 1 else 0
  | t + 1, x, z =>
      ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y * ytrans δ f₂ (m + t) y z

lemma ytransN_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (f₂ : Bool → Bool → Bool) (m : ℕ) :
    ∀ (t : ℕ) (x : Fin (m + 1) → Sym3) (z : Fin (m + t + 1) → Sym3),
      0 ≤ ytransN δ f₂ m t x z
  | 0, x, z => by unfold ytransN; split_ifs <;> norm_num
  | t + 1, x, z => by
      unfold ytransN
      exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (ytransN_nonneg h0 h1 f₂ m t x y) (ytrans_nonneg h0 h1 f₂ (m + t) y z)

lemma ytransN_sum (δ : ℝ) (f₂ : Bool → Bool → Bool) (m : ℕ) :
    ∀ (t : ℕ) (x : Fin (m + 1) → Sym3),
      ∑ z : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x z = 1
  | 0, x => by
      change ∑ z : Fin (m + 1) → Sym3, (if x = z then (1 : ℝ) else 0) = 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  | t + 1, x => by
      change ∑ z : Fin (m + t + 2) → Sym3,
        ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y * ytrans δ f₂ (m + t) y z = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ytrans_sum, mul_one]
      exact ytransN_sum δ f₂ m t x

lemma ylaw_add (δ : ℝ) (f₂ : Bool → Bool → Bool) (m : ℕ) :
    ∀ (t : ℕ) (z : Fin (m + t + 1) → Sym3),
      ylaw δ f₂ (m + t) z = ∑ x : Fin (m + 1) → Sym3, ylaw δ f₂ m x * ytransN δ f₂ m t x z
  | 0, z => by
      simp only [ytransN]
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  | t + 1, z => by
      change ∑ y : Fin (m + t + 1) → Sym3, ylaw δ f₂ (m + t) y * ytrans δ f₂ (m + t) y z =
        ∑ x : Fin (m + 1) → Sym3, ylaw δ f₂ m x *
          ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y * ytrans δ f₂ (m + t) y z
      simp_rw [ylaw_add δ f₂ m t, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring

lemma boolToSym3_ne_unk (b : Bool) : boolToSym3 b ≠ Sym3.unk := by
  cases b <;> decide

lemma gate3_ne_unk (f₂ : Bool → Bool → Bool) {x₁ x₂ : Sym3}
    (h1 : x₁ ≠ Sym3.unk) (h2 : x₂ ≠ Sym3.unk) : gate3 f₂ x₁ x₂ ≠ Sym3.unk := by
  cases x₁ with
  | unk => exact absurd rfl h1
  | zero =>
    cases x₂ with
    | unk => exact absurd rfl h2
    | zero => exact boolToSym3_ne_unk _
    | one => exact boolToSym3_ne_unk _
  | one =>
    cases x₂ with
    | unk => exact absurd rfl h2
    | zero => exact boolToSym3_ne_unk _
    | one => exact boolToSym3_ne_unk _

lemma W3_unk_zero_of_ne_unk (δ : ℝ) {a : Sym3} (ha : a ≠ Sym3.unk) : W3 δ a Sym3.unk = 0 := by
  cases a with
  | zero => rfl
  | one => rfl
  | unk => exact absurd rfl ha

lemma Q3_unk_zero_of_ne_unk (δ : ℝ) (f₂ : Bool → Bool → Bool) {a c : Sym3}
    (ha : a ≠ Sym3.unk) (hc : c ≠ Sym3.unk) : Q3 δ f₂ a c Sym3.unk = 0 := by
  unfold Q3
  refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
  by_cases hx1 : x₁ = Sym3.unk
  · subst hx1; rw [W3_unk_zero_of_ne_unk δ ha]; ring
  · by_cases hx2 : x₂ = Sym3.unk
    · subst hx2; rw [W3_unk_zero_of_ne_unk δ hc]; ring
    · have hg : gate3 f₂ x₁ x₂ ≠ Sym3.unk := gate3_ne_unk f₂ hx1 hx2
      simp [hg]

lemma W3_ne_unk_of_ne_zero {δ : ℝ} {a y : Sym3} (ha : a ≠ Sym3.unk) (h : W3 δ a y ≠ 0) :
    y ≠ Sym3.unk := by
  intro hy; subst hy; exact h (W3_unk_zero_of_ne_unk δ ha)

lemma Q3_ne_unk_of_ne_zero {δ : ℝ} {f₂ : Bool → Bool → Bool} {a c y : Sym3}
    (ha : a ≠ Sym3.unk) (hc : c ≠ Sym3.unk) (h : Q3 δ f₂ a c y ≠ 0) :
    y ≠ Sym3.unk := by
  intro hy; subst hy; exact h (Q3_unk_zero_of_ne_unk δ f₂ ha hc)

lemma sum_W3_nonunk_ge {δ : ℝ} (h1 : δ < 1 / 2) (a : Sym3) :
    2 * δ ≤ ∑ y : Sym3, if y ≠ Sym3.unk then W3 δ a y else 0 := by
  rw [sum_sym3]
  cases a <;> simp [W3] <;> linarith

lemma sum_W3_nonunk_ge_sq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (a : Sym3) :
    (2 * δ) ^ 2 ≤ ∑ y : Sym3, if y ≠ Sym3.unk then W3 δ a y else 0 := by
  have hle := sum_W3_nonunk_ge h1 a
  nlinarith

lemma sum_Q3_nonunk_ge_sq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (a c : Sym3) :
    (2 * δ) ^ 2 ≤ ∑ y : Sym3, if y ≠ Sym3.unk then Q3 δ f₂ a c y else 0 := by
  unfold Q3
  calc (2 * δ) ^ 2
      = (2 * δ) * (2 * δ) := by ring
    _ ≤ (∑ x₁ : Sym3, if x₁ ≠ Sym3.unk then W3 δ a x₁ else 0) *
        (∑ x₂ : Sym3, if x₂ ≠ Sym3.unk then W3 δ c x₂ else 0) :=
        mul_le_mul (sum_W3_nonunk_ge h1 a) (sum_W3_nonunk_ge h1 c)
          (by linarith)
          (Finset.sum_nonneg fun x₁ _ => by split_ifs; exact W3_nonneg h0 h1 a x₁; rfl)
    _ = ∑ x₁ : Sym3, ∑ x₂ : Sym3,
          (if x₁ ≠ Sym3.unk then W3 δ a x₁ else 0) * (if x₂ ≠ Sym3.unk then W3 δ c x₂ else 0) := by
        rw [Finset.sum_mul_sum]
    _ ≤ ∑ x₁ : Sym3, ∑ x₂ : Sym3,
          W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ ≠ Sym3.unk then 1 else 0) := by
        refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => ?_
        by_cases hx1 : x₁ ≠ Sym3.unk
        · by_cases hx2 : x₂ ≠ Sym3.unk
          · simp [hx1, hx2, gate3_ne_unk f₂ hx1 hx2]
          · simp only [hx2, ↓reduceIte, mul_zero]
            refine mul_nonneg (mul_nonneg (W3_nonneg h0 h1 a x₁) (W3_nonneg h0 h1 c x₂)) ?_
            split_ifs <;> norm_num
        · simp only [hx1, ↓reduceIte, zero_mul]
          refine mul_nonneg (mul_nonneg (W3_nonneg h0 h1 a x₁) (W3_nonneg h0 h1 c x₂)) ?_
          split_ifs <;> norm_num
    _ = ∑ x₁ : Sym3, ∑ x₂ : Sym3, ∑ y : Sym3,
          if y ≠ Sym3.unk then W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single (gate3 f₂ x₁ x₂)]
        · by_cases hg : gate3 f₂ x₁ x₂ ≠ Sym3.unk <;> simp [hg]
        · intro y _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ y : Sym3, if y ≠ Sym3.unk then
          ∑ x₁ : Sym3, ∑ x₂ : Sym3, W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0)
        else 0 := by
        simp_rw [ite_sum_zero]
        trans (∑ x₁ : Sym3, ∑ y : Sym3, ∑ x₂ : Sym3,
          if y ≠ Sym3.unk then W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0) else 0)
        · exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        · exact Finset.sum_comm

def LeftCoupled (L : ℕ) {k : ℕ} (y : Fin (k + 1) → Sym3) : Prop :=
  ∀ j : Fin (k + 1), (j : ℕ) < L → y j ≠ Sym3.unk

def RightCoupled (L : ℕ) {k : ℕ} (y : Fin (k + 1) → Sym3) : Prop :=
  ∀ j : Fin (k + 1), k + 1 - L ≤ (j : ℕ) → y j ≠ Sym3.unk

def BndCoupled (L : ℕ) {k : ℕ} (y : Fin (k + 1) → Sym3) : Prop :=
  LeftCoupled L y ∧ RightCoupled L y

instance (L k : ℕ) (y : Fin (k + 1) → Sym3) : Decidable (LeftCoupled L y) :=
  Fintype.decidableForallFintype

instance (L k : ℕ) (y : Fin (k + 1) → Sym3) : Decidable (RightCoupled L y) :=
  Fintype.decidableForallFintype

instance (L k : ℕ) (y : Fin (k + 1) → Sym3) : Decidable (BndCoupled L y) :=
  instDecidableAnd

lemma ytrans_leftCoupled {δ : ℝ} {f₂ : Bool → Bool → Bool} {L k : ℕ}
    (hL : 1 ≤ L) (hk : L ≤ k + 1)
    {x : Fin (k + 1) → Sym3} {y : Fin (k + 2) → Sym3}
    (hx : LeftCoupled L x) (ht : ytrans δ f₂ k x y ≠ 0) : LeftCoupled L y := by
  intro j hj
  unfold ytrans at ht
  have hfj : (if h0 : (j : ℕ) = 0 then W3 δ (x 0) (y j)
      else if hk' : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) (y j)
      else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) (y j)) ≠ 0 :=
    fun hz => ht (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  split_ifs at hfj with h0 hk'
  · exact W3_ne_unk_of_ne_zero (hx 0 (by simp; omega)) hfj
  · omega
  · exact Q3_ne_unk_of_ne_zero (hx ⟨(j : ℕ) - 1, by omega⟩ (by simp; omega))
      (hx ⟨(j : ℕ), by omega⟩ (by simp; omega)) hfj

lemma ytrans_rightCoupled {δ : ℝ} {f₂ : Bool → Bool → Bool} {L k : ℕ}
    (hL : 1 ≤ L) (hk : L ≤ k + 1)
    {x : Fin (k + 1) → Sym3} {y : Fin (k + 2) → Sym3}
    (hx : RightCoupled L x) (ht : ytrans δ f₂ k x y ≠ 0) : RightCoupled L y := by
  intro j hj
  unfold ytrans at ht
  have hfj : (if h0 : (j : ℕ) = 0 then W3 δ (x 0) (y j)
      else if hk' : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) (y j)
      else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) (y j)) ≠ 0 :=
    fun hz => ht (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  split_ifs at hfj with h0 hk'
  · omega
  · exact W3_ne_unk_of_ne_zero (hx (Fin.last k) (by simp; omega)) hfj
  · exact Q3_ne_unk_of_ne_zero (hx ⟨(j : ℕ) - 1, by omega⟩ (by simp; omega))
      (hx ⟨(j : ℕ), by omega⟩ (by simp; omega)) hfj

lemma ytrans_bndCoupled {δ : ℝ} {f₂ : Bool → Bool → Bool} {L k : ℕ}
    (hL : 1 ≤ L) (hk : L ≤ k + 1)
    {x : Fin (k + 1) → Sym3} {y : Fin (k + 2) → Sym3}
    (hx : BndCoupled L x) (ht : ytrans δ f₂ k x y ≠ 0) : BndCoupled L y :=
  ⟨ytrans_leftCoupled hL hk hx.1 ht, ytrans_rightCoupled hL hk hx.2 ht⟩

lemma ytransN_bndCoupled {δ : ℝ} {f₂ : Bool → Bool → Bool} {L m : ℕ}
    (hL : 1 ≤ L) (hm : L ≤ m + 1) :
    ∀ (t : ℕ) {x : Fin (m + 1) → Sym3} {z : Fin (m + t + 1) → Sym3},
      BndCoupled L x → ytransN δ f₂ m t x z ≠ 0 → BndCoupled L z
  | 0, x, z, hx, ht => by
      unfold ytransN at ht
      by_cases h : x = z
      · subst h; exact hx
      · simp [h] at ht
  | t + 1, x, z, hx, ht => by
      unfold ytransN at ht
      have hex : ∃ y : Fin (m + t + 1) → Sym3,
          ytransN δ f₂ m t x y * ytrans δ f₂ (m + t) y z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact ht (Finset.sum_eq_zero fun y _ => hall y)
      rcases hex with ⟨y, hy⟩
      have hby : BndCoupled L y :=
        ytransN_bndCoupled hL hm t hx (left_ne_zero_of_mul hy)
      have hmt : L ≤ m + t + 1 := Nat.le_trans hm (Nat.add_le_add_right (Nat.le_add_right m t) 1)
      exact ytrans_bndCoupled hL hmt hby (right_ne_zero_of_mul hy)

lemma sum_ytrans_subset_nonunk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (k : ℕ) (S : Finset (Fin (k + 2)))
    (x : Fin (k + 1) → Sym3) :
    ((2 * δ) ^ 2) ^ S.card ≤
      ∑ y : Fin (k + 2) → Sym3, if (∀ j ∈ S, y j ≠ Sym3.unk) then ytrans δ f₂ k x y else 0 := by
  let F : Fin (k + 2) → Sym3 → ℝ := fun j a =>
    if h0' : (j : ℕ) = 0 then W3 δ (x 0) a
    else if hk' : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
    else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a
  let G : Fin (k + 2) → Sym3 → ℝ := fun j a =>
    if j ∈ S then (if a ≠ Sym3.unk then F j a else 0) else F j a
  have heq : ∀ y : Fin (k + 2) → Sym3,
      (if (∀ j ∈ S, y j ≠ Sym3.unk) then ytrans δ f₂ k x y else 0) =
        ∏ j : Fin (k + 2), G j (y j) := by
    intro y
    by_cases hS : ∀ j ∈ S, y j ≠ Sym3.unk
    · rw [if_pos hS]
      unfold ytrans
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [G, F]
      by_cases hj : j ∈ S
      · rw [if_pos hj, if_pos (hS j hj)]
      · rw [if_neg hj]
    · rw [if_neg hS]
      push Not at hS
      rcases hS with ⟨j0, hj0S, hj0u⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      dsimp [G]
      rw [if_pos hj0S, if_neg (not_not.mpr hj0u)]
  simp_rw [heq]
  rw [← Fintype.prod_sum]
  have hterm : ∀ j : Fin (k + 2),
      (if j ∈ S then (2 * δ) ^ 2 else 1) ≤ ∑ a : Sym3, G j a := by
    intro j
    dsimp [G]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      simp only [hj, ↓reduceIte]
      dsimp [F]
      split_ifs
      · exact sum_W3_nonunk_ge_sq h0 h1 _
      · exact sum_W3_nonunk_ge_sq h0 h1 _
      · exact sum_Q3_nonunk_ge_sq h0 h1 f₂ _ _
    · rw [if_neg hj]
      simp only [hj, ↓reduceIte]
      dsimp [F]
      split_ifs
      · rw [W3_sum]
      · rw [W3_sum]
      · rw [Q3_sum]
  have hprod : ∏ j : Fin (k + 2), (if j ∈ S then (2 * δ) ^ 2 else 1) ≤
      ∏ j : Fin (k + 2), ∑ a : Sym3, G j a := by
    refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => hterm j)
    split_ifs <;> positivity
  refine le_trans ?_ hprod
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun j : Fin (k + 2) => j ∈ S) = S := by
    ext j; simp
  rw [hfilt]

lemma sum_ytrans_leftCoupled_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (L k : ℕ) (x : Fin (k + 1) → Sym3) :
    ((2 * δ) ^ 2) ^ L ≤
      ∑ y : Fin (k + 2) → Sym3, if LeftCoupled L y then ytrans δ f₂ k x y else 0 := by
  let S : Finset (Fin (k + 2)) := Finset.univ.filter (fun j => (j : ℕ) < L)
  have hcard : S.card ≤ L := by
    have hinj : S.card ≤ (Finset.range L).card :=
      Finset.card_le_card_of_injOn (fun j : Fin (k + 2) => (j : ℕ))
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun a _ b _ h => Fin.ext h)
    simpa using hinj
  have hpow : ((2 * δ) ^ 2) ^ L ≤ ((2 * δ) ^ 2) ^ S.card :=
    pow_le_pow_of_le_one (by positivity) (by nlinarith) hcard
  refine hpow.trans ?_
  have hiff : ∀ y : Fin (k + 2) → Sym3, (∀ j ∈ S, y j ≠ Sym3.unk) ↔ LeftCoupled L y := by
    intro y; simp [S, LeftCoupled]
  simpa only [hiff] using sum_ytrans_subset_nonunk h0 h1 f₂ k S x

lemma sum_ytrans_rightCoupled_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (L k : ℕ) (x : Fin (k + 1) → Sym3) :
    ((2 * δ) ^ 2) ^ L ≤
      ∑ y : Fin (k + 2) → Sym3, if RightCoupled L y then ytrans δ f₂ k x y else 0 := by
  let S : Finset (Fin (k + 2)) := Finset.univ.filter (fun j => k + 2 - L ≤ (j : ℕ))
  have hcard : S.card ≤ L := by
    have hinj : S.card ≤ (Finset.range L).card :=
      Finset.card_le_card_of_injOn (fun j : Fin (k + 2) => k + 1 - (j : ℕ))
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp; omega)))
        (fun a _ b _ h => by
          have ha' := a.isLt
          have hb' := b.isLt
          dsimp at h
          exact Fin.ext (by omega))
    simpa using hinj
  have hpow : ((2 * δ) ^ 2) ^ L ≤ ((2 * δ) ^ 2) ^ S.card :=
    pow_le_pow_of_le_one (by positivity) (by nlinarith) hcard
  refine hpow.trans ?_
  have hiff : ∀ y : Fin (k + 2) → Sym3, (∀ j ∈ S, y j ≠ Sym3.unk) ↔ RightCoupled L y := by
    intro y
    constructor
    · intro h j hj; exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
    · intro h j hj; exact h j (by have := (Finset.mem_filter.mp hj).2; omega)
  simpa only [hiff] using sum_ytrans_subset_nonunk h0 h1 f₂ k S x

lemma prob_not_absorbing_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (m0 : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (P : ∀ {k : ℕ}, (Fin (k + 1) → Sym3) → Prop)
    [∀ k y, Decidable (P (k := k) y)]
    (habs : ∀ k, m0 ≤ k → ∀ (x : Fin (k + 1) → Sym3) (y : Fin (k + 2) → Sym3),
      P x → ytrans δ f₂ k x y ≠ 0 → P y)
    (hstep : ∀ k, m0 ≤ k → ∀ (x : Fin (k + 1) → Sym3),
      1 - q ≤ ∑ y : Fin (k + 2) → Sym3, if P y then ytrans δ f₂ k x y else 0) :
    ∀ s : ℕ,
      (∑ y : Fin (m0 + s + 1) → Sym3, if ¬ P y then ylaw δ f₂ (m0 + s) y else 0) ≤ q ^ s := by
  intro s
  induction s with
  | zero =>
    simp only [pow_zero]
    calc ∑ y : Fin (m0 + 1) → Sym3, (if ¬ P y then ylaw δ f₂ m0 y else 0)
        ≤ ∑ y : Fin (m0 + 1) → Sym3, ylaw δ f₂ m0 y :=
          Finset.sum_le_sum fun y _ => by
            by_cases hy : P y
            · simp [hy, ylaw_nonneg h0 h1 f₂ m0 y]
            · simp [hy]
      _ = 1 := ylaw_sum δ f₂ m0
  | succ s ih =>
    let k := m0 + s
    change (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ylaw δ f₂ (k + 1) y else 0) ≤ q ^ (s + 1)
    have h1step :
        (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ylaw δ f₂ (k + 1) y else 0) =
          ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x *
            (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ytrans δ f₂ k x y else 0) := by
      change (∑ y : Fin (k + 2) → Sym3,
        if ¬ P y then ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x * ytrans δ f₂ k x y else 0) = _
      simp_rw [ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h1step]
    have hinner : ∀ x : Fin (k + 1) → Sym3,
        ylaw δ f₂ k x * (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ytrans δ f₂ k x y else 0) ≤
          (if ¬ P x then ylaw δ f₂ k x else 0) * q := by
      intro x
      by_cases hx : P x
      · rw [if_neg (not_not.mpr hx), zero_mul]
        have hz : ∑ y : Fin (k + 2) → Sym3, (if ¬ P y then ytrans δ f₂ k x y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : P y
          · simp [hy]
          · rw [if_pos hy]
            by_contra hne
            exact hy (habs k (by omega) x y hx hne)
        rw [hz, mul_zero]
      · rw [if_pos hx]
        refine mul_le_mul_of_nonneg_left ?_ (ylaw_nonneg h0 h1 f₂ k x)
        have hcomp :
            (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ytrans δ f₂ k x y else 0) +
            (∑ y : Fin (k + 2) → Sym3, if P y then ytrans δ f₂ k x y else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ y : Fin (k + 2) → Sym3,
                ((if ¬ P y then ytrans δ f₂ k x y else 0) + (if P y then ytrans δ f₂ k x y else 0))
              = ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  by_cases hy : P y <;> simp [hy]
            _ = 1 := ytrans_sum δ f₂ k x
        have hst := hstep k (by omega) x
        linarith
    calc ∑ x : Fin (k + 1) → Sym3, ylaw δ f₂ k x *
            (∑ y : Fin (k + 2) → Sym3, if ¬ P y then ytrans δ f₂ k x y else 0)
        ≤ ∑ x : Fin (k + 1) → Sym3, (if ¬ P x then ylaw δ f₂ k x else 0) * q :=
          Finset.sum_le_sum fun x _ => hinner x
      _ = (∑ x : Fin (k + 1) → Sym3, if ¬ P x then ylaw δ f₂ k x else 0) * q := by
          rw [← Finset.sum_mul]
      _ ≤ q ^ s * q := mul_le_mul_of_nonneg_right ih hq0
      _ = q ^ (s + 1) := by rw [pow_succ]

lemma prob_not_bndCoupled_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (hm : L ≤ m + 1) :
    (∑ y : Fin (m + 1) → Sym3, if ¬ BndCoupled L y then ylaw δ f₂ m y else 0) ≤
      2 * (1 - ((2 * δ) ^ 2) ^ L) ^ (m - (L - 1)) := by
  let q : ℝ := 1 - ((2 * δ) ^ 2) ^ L
  have h2d : 0 < 2 * δ ∧ 2 * δ < 1 := ⟨by linarith, by linarith⟩
  have hsq : (2 * δ) ^ 2 < 1 := by nlinarith
  have hpow_le : ((2 * δ) ^ 2) ^ L ≤ 1 := pow_le_one₀ (by positivity) (le_of_lt hsq)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hleft := prob_not_absorbing_le h0 h1 f₂ (L - 1) q hq0 (fun {k} => LeftCoupled L (k := k))
    (fun k hk x y hx ht => ytrans_leftCoupled hL (by omega) hx ht)
    (fun k _ x => by
      have := sum_ytrans_leftCoupled_ge h0 h1 f₂ L k x
      dsimp [q]; linarith)
    (m - (L - 1))
  have hright := prob_not_absorbing_le h0 h1 f₂ (L - 1) q hq0 (fun {k} => RightCoupled L (k := k))
    (fun k hk x y hx ht => ytrans_rightCoupled hL (by omega) hx ht)
    (fun k _ x => by
      have := sum_ytrans_rightCoupled_ge h0 h1 f₂ L k x
      dsimp [q]; linarith)
    (m - (L - 1))
  have hm_eq : L - 1 + (m - (L - 1)) = m := by omega
  have hleft' : (∑ y : Fin (m + 1) → Sym3, if ¬ LeftCoupled L y then ylaw δ f₂ m y else 0) ≤
      q ^ (m - (L - 1)) := by
    have : ∀ n : ℕ, n = m →
        (∑ y : Fin (n + 1) → Sym3, if ¬ LeftCoupled L y then ylaw δ f₂ n y else 0) ≤
          q ^ (m - (L - 1)) →
        (∑ y : Fin (m + 1) → Sym3, if ¬ LeftCoupled L y then ylaw δ f₂ m y else 0) ≤
          q ^ (m - (L - 1)) := by
      rintro n rfl h; exact h
    exact this (L - 1 + (m - (L - 1))) hm_eq hleft
  have hright' : (∑ y : Fin (m + 1) → Sym3, if ¬ RightCoupled L y then ylaw δ f₂ m y else 0) ≤
      q ^ (m - (L - 1)) := by
    have : ∀ n : ℕ, n = m →
        (∑ y : Fin (n + 1) → Sym3, if ¬ RightCoupled L y then ylaw δ f₂ n y else 0) ≤
          q ^ (m - (L - 1)) →
        (∑ y : Fin (m + 1) → Sym3, if ¬ RightCoupled L y then ylaw δ f₂ m y else 0) ≤
          q ^ (m - (L - 1)) := by
      rintro n rfl h; exact h
    exact this (L - 1 + (m - (L - 1))) hm_eq hright
  have hunion :
      (∑ y : Fin (m + 1) → Sym3, if ¬ BndCoupled L y then ylaw δ f₂ m y else 0) ≤
      (∑ y : Fin (m + 1) → Sym3, if ¬ LeftCoupled L y then ylaw δ f₂ m y else 0) +
      (∑ y : Fin (m + 1) → Sym3, if ¬ RightCoupled L y then ylaw δ f₂ m y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hnn := ylaw_nonneg h0 h1 f₂ m y
    unfold BndCoupled
    by_cases hL' : LeftCoupled L y <;> by_cases hR' : RightCoupled L y <;> simp [hL', hR', hnn]
  linarith

-- Window Marginal Lemma and Potential Contraction

def winOf {k : ℕ} (L : ℕ) (x : Fin (k + 1) → Sym3) (j : ℕ) : Fin L → Sym3 :=
  fun i => if h : j + i.val < k + 1 then x ⟨j + i.val, h⟩ else Sym3.zero

lemma winOf_apply {k : ℕ} {L j : ℕ} (hj : j + L ≤ k + 1) (x : Fin (k + 1) → Sym3) (i : Fin L) :
    winOf L x j i = x ⟨j + i.val, by omega⟩ := by
  unfold winOf
  rw [dif_pos (by omega)]

lemma sum_ytrans_winOf_eq (δ : ℝ) (f₂ : Bool → Bool → Bool) (k L j0 : ℕ)
    (hj0 : 1 ≤ j0) (hj1 : j0 + L ≤ k + 1)
    (x : Fin (k + 1) → Sym3) (u : Fin L → Sym3) :
    (∑ y : Fin (k + 2) → Sym3, if winOf L y j0 = u then ytrans δ f₂ k x y else 0) =
      ∏ i : Fin L,
        Q3 δ f₂ (x ⟨j0 + i.val - 1, by omega⟩) (x ⟨j0 + i.val, by omega⟩) (u i) := by
  let F : Fin (k + 2) → Sym3 → ℝ := fun j a =>
    if h0' : (j : ℕ) = 0 then W3 δ (x 0) a
    else if hk' : (j : ℕ) = k + 1 then W3 δ (x (Fin.last k)) a
    else Q3 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) a
  have hsumF : ∀ j : Fin (k + 2), ∑ a : Sym3, F j a = 1 := by
    intro j; dsimp [F]; split_ifs
    · exact W3_sum δ _
    · exact W3_sum δ _
    · exact Q3_sum δ f₂ _ _
  let H : Fin (k + 2) → Sym3 → ℝ := fun j a =>
    if h : j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L then
      if a = u ⟨(j : ℕ) - j0, by omega⟩ then F j a else 0
    else F j a
  have hprod : ∀ y : Fin (k + 2) → Sym3,
      (if winOf L y j0 = u then ytrans δ f₂ k x y else 0) = ∏ j : Fin (k + 2), H j (y j) := by
    intro y
    by_cases hw : winOf L y j0 = u
    · rw [if_pos hw]
      change ∏ j : Fin (k + 2), F j (y j) = ∏ j : Fin (k + 2), H j (y j)
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [H]
      split_ifs with hwin heq
      · rfl
      · exfalso; apply heq
        have hi := congr_fun hw ⟨(j : ℕ) - j0, by omega⟩
        rw [winOf_apply (by omega)] at hi
        have hjeq : (⟨j0 + ((j : ℕ) - j0), by omega⟩ : Fin (k + 2)) = j := Fin.ext (by dsimp; omega)
        rw [hjeq] at hi
        exact hi
      · rfl
    · rw [if_neg hw]
      have hex : ∃ i : Fin L, winOf L y j0 i ≠ u i := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      rcases hex with ⟨i, hi⟩
      rw [winOf_apply (by omega)] at hi
      let j : Fin (k + 2) := ⟨j0 + i.val, by omega⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      dsimp [H]
      have hwin : j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L := by dsimp [j]; omega
      rw [dif_pos hwin]
      have hieq : (⟨(j : ℕ) - j0, by omega⟩ : Fin L) = i := Fin.ext (by dsimp [j]; omega)
      rw [hieq]
      exact if_neg hi
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hcoord : ∀ j : Fin (k + 2),
      (∑ a : Sym3, H j a) =
        if h : j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L then F j (u ⟨(j : ℕ) - j0, by omega⟩) else 1 := by
    intro j
    dsimp [H]
    split_ifs with hwin
    · rw [Finset.sum_eq_single (u ⟨(j : ℕ) - j0, by omega⟩)]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact hsumF j
  simp_rw [hcoord]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin (k + 2) => j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L)]
  have hout : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => ¬(j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L)),
      if h : j0 ≤ (j : ℕ) ∧ (j : ℕ) < j0 + L then F j (u ⟨(j : ℕ) - j0, by omega⟩) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [dif_neg (Finset.mem_filter.mp hj).2]
  rw [hout, mul_one]
  refine Finset.prod_bij
    (fun j hj => (⟨(j : ℕ) - j0, by have h := (Finset.mem_filter.mp hj).2; omega⟩ : Fin L))
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hv : (j₁ : ℕ) - j0 = (j₂ : ℕ) - j0 := congr_arg Fin.val heq
      exact Fin.ext (by omega))
    (fun i _ => ⟨⟨j0 + i.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun j hj => by
      have h := (Finset.mem_filter.mp hj).2
      rw [dif_pos h]
      dsimp [F]
      have hne0 : (j : ℕ) ≠ 0 := by omega
      have hnek : (j : ℕ) ≠ k + 1 := by omega
      rw [if_neg hne0, dif_neg hnek]
      congr 1
      · congr 1; exact Fin.ext (by dsimp; omega)
      · congr 1; exact Fin.ext (by dsimp; omega))

lemma sum_ytrans_winOf (δ : ℝ) (f₂ : Bool → Bool → Bool) (k L j0 : ℕ)
    (hj0 : 1 ≤ j0) (hj1 : j0 + L ≤ k + 1)
    (x : Fin (k + 1) → Sym3) (g : (Fin L → Sym3) → ℝ) :
    (∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * g (winOf L y j0)) =
      ∑ u : Fin L → Sym3,
        (∏ i : Fin L,
          Q3 δ f₂ (x ⟨j0 + i.val - 1, by omega⟩) (x ⟨j0 + i.val, by omega⟩) (u i)) * g u := by
  calc ∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * g (winOf L y j0)
      = ∑ y : Fin (k + 2) → Sym3, ∑ u : Fin L → Sym3,
          (if winOf L y j0 = u then ytrans δ f₂ k x y else 0) * g u := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (winOf L y j0)]
        · simp
        · intro u _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ u : Fin L → Sym3,
          (∑ y : Fin (k + 2) → Sym3, if winOf L y j0 = u then ytrans δ f₂ k x y else 0) * g u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_mul]
    _ = ∑ u : Fin L → Sym3,
          (∏ i : Fin L,
            Q3 δ f₂ (x ⟨j0 + i.val - 1, by omega⟩) (x ⟨j0 + i.val, by omega⟩) (u i)) * g u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_ytrans_winOf_eq δ f₂ k L j0 hj0 hj1 x u]

noncomputable def pot {L : ℕ} (α : (Fin L → Sym3) → ℝ) {k : ℕ} (x : Fin (k + 1) → Sym3) : ℝ :=
  ∑ j ∈ Finset.range (k + 2 - L), α (winOf L x j)

lemma sum_range_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma pot_nonneg {L : ℕ} {α : (Fin L → Sym3) → ℝ} (hα0 : ∀ w, 0 ≤ α w)
    {k : ℕ} (x : Fin (k + 1) → Sym3) : 0 ≤ pot α x :=
  Finset.sum_nonneg fun _ _ => hα0 _

lemma pot_le_mul_M {L : ℕ} (hL : 1 ≤ L) {α : (Fin L → Sym3) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hαM : ∀ w, α w ≤ M) {k : ℕ} (x : Fin (k + 1) → Sym3) :
    pot α x ≤ (k + 1 : ℝ) * M := by
  unfold pot
  calc ∑ j ∈ Finset.range (k + 2 - L), α (winOf L x j)
      ≤ ∑ _j ∈ Finset.range (k + 2 - L), M := Finset.sum_le_sum fun _ _ => hαM _
    _ = ((k + 2 - L : ℕ) : ℝ) * M := by simp
    _ ≤ (k + 1 : ℝ) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        have hnat : k + 2 - L ≤ k + 1 := by omega
        exact_mod_cast hnat

lemma pot_le_LM_countUnk {L : ℕ} {α : (Fin L → Sym3) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hαu : ∀ w, (∀ i, w i ≠ Sym3.unk) → α w = 0)
    (hαM : ∀ w, α w ≤ M)
    {k : ℕ} (hk : L ≤ k + 1) (x : Fin (k + 1) → Sym3) :
    pot α x ≤ ((L : ℝ) * M) * countUnk x := by
  have hwin : ∀ j ∈ Finset.range (k + 2 - L),
      α (winOf L x j) ≤ M * ∑ i : Fin L, if winOf L x j i = Sym3.unk then 1 else 0 := by
    intro j _
    by_cases hall : ∀ i : Fin L, winOf L x j i ≠ Sym3.unk
    · rw [hαu _ hall]
      exact mul_nonneg hM (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hge1 : (1 : ℝ) ≤ ∑ i : Fin L, if winOf L x j i = Sym3.unk then 1 else 0 := by
        calc (1 : ℝ) = if winOf L x j i0 = Sym3.unk then 1 else 0 := by simp [hi0]
          _ ≤ _ := Finset.single_le_sum
              (f := fun i : Fin L => if winOf L x j i = Sym3.unk then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i0)
      calc α (winOf L x j) ≤ M := hαM _
        _ = M * 1 := (mul_one M).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hM
  unfold pot
  calc ∑ j ∈ Finset.range (k + 2 - L), α (winOf L x j)
      ≤ ∑ j ∈ Finset.range (k + 2 - L),
          M * ∑ i : Fin L, if winOf L x j i = Sym3.unk then 1 else 0 :=
        Finset.sum_le_sum hwin
    _ = M * ∑ i : Fin L, ∑ j ∈ Finset.range (k + 2 - L),
          if winOf L x j i = Sym3.unk then 1 else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M * ∑ _i : Fin L, countUnk x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hM
        unfold countUnk
        let S : Finset (Fin (k + 1)) :=
          Finset.univ.filter (fun l => i.val ≤ (l : ℕ) ∧ (l : ℕ) < k + 2 - L + i.val)
        have hbij : (∑ j ∈ Finset.range (k + 2 - L),
            if winOf L x j i = Sym3.unk then (1 : ℝ) else 0) =
            ∑ l ∈ S, if x l = Sym3.unk then (1 : ℝ) else 0 := by
          refine Finset.sum_bij
            (fun j hj => (⟨j + i.val, by have := Finset.mem_range.mp hj; omega⟩ : Fin (k + 1)))
            (fun j hj => by
              have := Finset.mem_range.mp hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j₁ hj₁ j₂ hj₂ heq => by
              have hv := congr_arg Fin.val heq; dsimp at hv; omega)
            (fun l hl => by
              have hl' := (Finset.mem_filter.mp hl).2
              exact ⟨(l : ℕ) - i.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
            (fun j hj => by
              have := Finset.mem_range.mp hj
              rw [winOf_apply (by omega)])
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => by split_ifs <;> norm_num)
    _ = ((L : ℝ) * M) * countUnk x := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

lemma countUnk_le_pot_of_rightCoupled {L : ℕ} (hL : 1 ≤ L)
    {α : (Fin L → Sym3) → ℝ} {c_low : ℝ}
    (hα0 : ∀ w, 0 ≤ α w)
    (hα_low : ∀ w, w ⟨0, by omega⟩ = Sym3.unk → c_low ≤ α w)
    {k : ℕ} (hk : L ≤ k + 1) {x : Fin (k + 1) → Sym3} (hR : RightCoupled L x) :
    c_low * countUnk x ≤ pot α x := by
  have hcount : countUnk x =
      ∑ j ∈ Finset.range (k + 2 - L), if winOf L x j ⟨0, by omega⟩ = Sym3.unk then 1 else 0 := by
    unfold countUnk
    have h1 : (∑ j : Fin (k + 1), if x j = Sym3.unk then (1 : ℝ) else 0) =
        ∑ j : Fin (k + 1), if h : (j : ℕ) < k + 1 then
          (if x ⟨(j : ℕ), h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ => by rw [dif_pos j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => if h : j < k + 1 then
      (if x ⟨j, h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0)]
    have hsplit : k + 1 = (k + 2 - L) + (L - 1) := by omega
    rw [show Finset.range (k + 1) = Finset.range ((k + 2 - L) + (L - 1)) from congr_arg Finset.range hsplit,
        Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range (L - 1),
        (if h : k + 2 - L + j < k + 1 then
          (if x ⟨k + 2 - L + j, h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      split_ifs with hlt heq
      · exfalso
        exact hR ⟨k + 2 - L + j, hlt⟩ (by dsimp; omega) heq
      · rfl
      · rfl
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [dif_pos (by omega), winOf_apply (by omega)]
    simp
  rw [hcount, Finset.mul_sum]
  unfold pot
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hu : winOf L x j ⟨0, by omega⟩ = Sym3.unk
  · rw [if_pos hu, mul_one]
    exact hα_low _ hu
  · rw [if_neg hu, mul_zero]
    exact hα0 _

lemma ytrans_pot_contract {δ : ℝ}
    (f₂ : Bool → Bool → Bool) {L : ℕ} (hL : 1 ≤ L)
    (α z₁ : (Fin L → Sym3) → ℝ) (η : ℝ)
    (hαu : ∀ w, (∀ i, w i ≠ Sym3.unk) → α w = 0)
    (hzu : ∀ w, (∀ i, w i ≠ Sym3.unk) → z₁ w = 0)
    (hdrift : ∀ v : Fin (L + 1) → Sym3,
      α (fun i : Fin L => v ⟨i.val, by omega⟩) -
        ∑ u : Fin L → Sym3,
          (∏ i : Fin L, Q3 δ f₂ (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) (u i)) * α u +
        z₁ (fun i : Fin L => v ⟨i.val, by omega⟩) -
        z₁ (fun i : Fin L => v ⟨i.val + 1, by omega⟩) ≥
        η * (if v ⟨0, by omega⟩ = Sym3.unk then 1 else 0))
    {k : ℕ} (hk : L ≤ k) {x : Fin (k + 1) → Sym3} (hx : BndCoupled L x) :
    (∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * pot α y) ≤
      pot α x - η * countUnk x := by
  have hy_pot : ∀ y : Fin (k + 2) → Sym3,
      ytrans δ f₂ k x y * pot α y =
        ytrans δ f₂ k x y * ∑ j ∈ Finset.range (k + 1 - L), α (winOf L y (j + 1)) := by
    intro y
    by_cases ht : ytrans δ f₂ k x y = 0
    · simp [ht]
    · congr 1
      have hby : BndCoupled L y := ytrans_bndCoupled hL (by omega) hx ht
      unfold pot
      have hlen1 : k + 1 + 2 - L = (k + 2 - L) + 1 := by omega
      have hlen2 : k + 2 - L = (k + 1 - L) + 1 := by omega
      rw [hlen1, Finset.sum_range_succ]
      have hlast : α (winOf L y (k + 2 - L)) = 0 := by
        apply hαu; intro i
        rw [winOf_apply (by omega)]
        exact hby.2 ⟨k + 2 - L + i.val, by omega⟩ (by dsimp; omega)
      rw [hlast, add_zero, hlen2, Finset.sum_range_succ']
      have hfirst : α (winOf L y 0) = 0 := by
        apply hαu; intro i
        rw [winOf_apply (by omega)]
        exact hby.1 ⟨0 + i.val, by omega⟩ (by dsimp; omega)
      rw [hfirst, add_zero]
  simp_rw [hy_pot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmarg : ∀ j ∈ Finset.range (k + 1 - L),
      (∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * α (winOf L y (j + 1))) =
        ∑ u : Fin L → Sym3,
          (∏ i : Fin L,
            Q3 δ f₂ (winOf (L + 1) x j ⟨i.val, by omega⟩)
              (winOf (L + 1) x j ⟨i.val + 1, by omega⟩) (u i)) * α u := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [sum_ytrans_winOf δ f₂ k L (j + 1) (by omega) (by omega) x α]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [winOf_apply (by omega), winOf_apply (by omega)]
    have ha : (⟨j + 1 + i.val - 1, by omega⟩ : Fin (k + 1)) = ⟨j + i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hc : (⟨j + 1 + i.val, by omega⟩ : Fin (k + 1)) = ⟨j + (i.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hc]
  have hpotx : pot α x = ∑ j ∈ Finset.range (k + 1 - L), α (winOf L x j) := by
    unfold pot
    have hlen : k + 2 - L = (k + 1 - L) + 1 := by omega
    rw [hlen, Finset.sum_range_succ]
    have hlast : α (winOf L x (k + 1 - L)) = 0 := by
      apply hαu; intro i
      rw [winOf_apply (by omega)]
      exact hx.2 ⟨k + 1 - L + i.val, by omega⟩ (by dsimp; omega)
    rw [hlast, add_zero]
  have htele : ∑ j ∈ Finset.range (k + 1 - L),
      (z₁ (winOf L x j) - z₁ (winOf L x (j + 1))) = 0 := by
    rw [sum_range_sub_succ]
    have h0z : z₁ (winOf L x 0) = 0 := by
      apply hzu; intro i
      rw [winOf_apply (by omega)]
      exact hx.1 ⟨0 + i.val, by omega⟩ (by dsimp; omega)
    have hnz : z₁ (winOf L x (k + 1 - L)) = 0 := by
      apply hzu; intro i
      rw [winOf_apply (by omega)]
      exact hx.2 ⟨k + 1 - L + i.val, by omega⟩ (by dsimp; omega)
    rw [h0z, hnz, sub_self]
  have hcount : countUnk x =
      ∑ j ∈ Finset.range (k + 1 - L),
        if winOf (L + 1) x j ⟨0, by omega⟩ = Sym3.unk then 1 else 0 := by
    unfold countUnk
    have h1 : (∑ j : Fin (k + 1), if x j = Sym3.unk then (1 : ℝ) else 0) =
        ∑ j : Fin (k + 1), if h : (j : ℕ) < k + 1 then
          (if x ⟨(j : ℕ), h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ => by rw [dif_pos j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => if h : j < k + 1 then
      (if x ⟨j, h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0)]
    have hsplit : k + 1 = (k + 1 - L) + L := by omega
    rw [show Finset.range (k + 1) = Finset.range ((k + 1 - L) + L) from congr_arg Finset.range hsplit,
        Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range L,
        (if h : k + 1 - L + j < k + 1 then
          (if x ⟨k + 1 - L + j, h⟩ = Sym3.unk then (1 : ℝ) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      split_ifs with hlt heq
      · exfalso; exact hx.2 ⟨k + 1 - L + j, hlt⟩ (by dsimp; omega) heq
      · rfl
      · rfl
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [dif_pos (by omega), winOf_apply (by omega)]
    simp
  have hsum_drift :
      ∑ j ∈ Finset.range (k + 1 - L),
        (η * (if winOf (L + 1) x j ⟨0, by omega⟩ = Sym3.unk then 1 else 0)) ≤
      ∑ j ∈ Finset.range (k + 1 - L),
        (α (winOf L x j) -
          (∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * α (winOf L y (j + 1))) +
          (z₁ (winOf L x j) - z₁ (winOf L x (j + 1)))) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hd := hdrift (winOf (L + 1) x j)
    have hwl : (fun i : Fin L => winOf (L + 1) x j ⟨i.val, by omega⟩) = winOf L x j := by
      ext i; rw [winOf_apply (by omega), winOf_apply (by omega)]
    have hwr : (fun i : Fin L => winOf (L + 1) x j ⟨i.val + 1, by omega⟩) = winOf L x (j + 1) := by
      ext i; rw [winOf_apply (by omega), winOf_apply (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hwl, hwr] at hd
    rw [hmarg j hj]
    linarith
  rw [← Finset.mul_sum, ← hcount] at hsum_drift
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hpotx, htele, add_zero] at hsum_drift
  linarith

theorem debruijn_prob_unk_tendsto {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) {L : ℕ} (hL : 1 ≤ L)
    (α z₁ : (Fin L → Sym3) → ℝ) (η M c_low : ℝ)
    (hη : 0 < η) (hM : 0 < M) (hcl : 0 < c_low)
    (hαu : ∀ w, (∀ i, w i ≠ Sym3.unk) → α w = 0)
    (hzu : ∀ w, (∀ i, w i ≠ Sym3.unk) → z₁ w = 0)
    (hα0 : ∀ w, 0 ≤ α w)
    (hαM : ∀ w, α w ≤ M)
    (hα_low : ∀ w, w ⟨0, by omega⟩ = Sym3.unk → c_low ≤ α w)
    (hdrift : ∀ v : Fin (L + 1) → Sym3,
      α (fun i : Fin L => v ⟨i.val, by omega⟩) -
        ∑ u : Fin L → Sym3,
          (∏ i : Fin L, Q3 δ f₂ (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) (u i)) * α u +
        z₁ (fun i : Fin L => v ⟨i.val, by omega⟩) -
        z₁ (fun i : Fin L => v ⟨i.val + 1, by omega⟩) ≥
        η * (if v ⟨0, by omega⟩ = Sym3.unk then 1 else 0)) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) Filter.atTop (nhds 0) := by
  let c : ℝ := min (1 / 2) (η / ((L : ℝ) * M))
  have hLM_pos : 0 < (L : ℝ) * M := mul_pos (by exact_mod_cast (by omega : 0 < L)) hM
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hη hLM_pos)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_ratio : c ≤ η / ((L : ℝ) * M) := min_le_right _ _
  have hc_mul_le : c * ((L : ℝ) * M) ≤ η := (le_div_iff₀ hLM_pos).mp hc_le_ratio
  have h1c_pos : 0 < 1 - c := by linarith
  have h1c_lt1 : 1 - c < 1 := by linarith
  have hstep_pot : ∀ (k : ℕ), L ≤ k → ∀ (x : Fin (k + 1) → Sym3), BndCoupled L x →
      (∑ y : Fin (k + 2) → Sym3, ytrans δ f₂ k x y * pot α y) ≤ (1 - c) * pot α x := by
    intro k hk x hx
    have h1' := ytrans_pot_contract f₂ hL α z₁ η hαu hzu hdrift hk hx
    have h2' := pot_le_LM_countUnk (le_of_lt hM) hαu hαM (by omega) x
    have h3' : c * pot α x ≤ η * countUnk x := by
      calc c * pot α x ≤ c * (((L : ℝ) * M) * countUnk x) :=
            mul_le_mul_of_nonneg_left h2' (le_of_lt hc_pos)
        _ = (c * ((L : ℝ) * M)) * countUnk x := by ring
        _ ≤ η * countUnk x := mul_le_mul_of_nonneg_right hc_mul_le
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith
  have hN_pot : ∀ (m : ℕ), L ≤ m → ∀ (t : ℕ) (x : Fin (m + 1) → Sym3), BndCoupled L x →
      (∑ z : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x z * pot α z) ≤
        (1 - c) ^ t * pot α x := by
    intro m hm t
    induction t with
    | zero =>
      intro x _
      unfold ytransN
      rw [pow_zero, one_mul, Finset.sum_eq_single x]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ t ih =>
      intro x hx
      unfold ytransN
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ y : Fin (m + t + 1) → Sym3, ∑ z : Fin (m + t + 2) → Sym3,
            ytransN δ f₂ m t x y * ytrans δ f₂ (m + t) y z * pot α z
          = ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y *
              (∑ z : Fin (m + t + 2) → Sym3, ytrans δ f₂ (m + t) y z * pot α z) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y * ((1 - c) * pot α y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hny : ytransN δ f₂ m t x y = 0
            · simp [hny]
            · have hby : BndCoupled L y := ytransN_bndCoupled hL (by omega) t hx hny
              exact mul_le_mul_of_nonneg_left (hstep_pot (m + t) (by omega) y hby)
                (ytransN_nonneg h0 h1 f₂ m t x y)
        _ = (1 - c) * ∑ y : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x y * pot α y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (1 - c) * ((1 - c) ^ t * pot α x) :=
            mul_le_mul_of_nonneg_left (ih x hx) (le_of_lt h1c_pos)
        _ = (1 - c) ^ (t + 1) * pot α x := by rw [pow_succ]; ring
  let q : ℝ := 1 - ((2 * δ) ^ 2) ^ L
  have h2d : 0 < 2 * δ ∧ 2 * δ < 1 := ⟨by linarith, by linarith⟩
  have hsq_pos : 0 < (2 * δ) ^ 2 := by positivity
  have hsq_lt1 : (2 * δ) ^ 2 < 1 := by nlinarith
  have hpow_pos : 0 < ((2 * δ) ^ 2) ^ L := pow_pos hsq_pos L
  have hpow_lt1 : ((2 * δ) ^ 2) ^ L < 1 := pow_lt_one₀ (le_of_lt hsq_pos) hsq_lt1 (by omega)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hmaster : ∀ (m : ℕ), L ≤ m → ∀ (t : ℕ),
      (∑ z : Fin (m + t + 1) → Sym3, if (∃ j, z j = Sym3.unk) then ylaw δ f₂ (m + t) z else 0) ≤
        2 * q ^ (m - (L - 1)) + (1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low) := by
    intro m hm t
    have hsplit :
        (∑ z : Fin (m + t + 1) → Sym3,
          if (∃ j, z j = Sym3.unk) then ylaw δ f₂ (m + t) z else 0) =
        ∑ x : Fin (m + 1) → Sym3, ylaw δ f₂ m x *
          (∑ z : Fin (m + t + 1) → Sym3,
            if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0) := by
      simp_rw [ylaw_add δ f₂ m t, ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hterm : ∀ x : Fin (m + 1) → Sym3,
        ylaw δ f₂ m x * (∑ z : Fin (m + t + 1) → Sym3,
          if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0) ≤
        (if ¬ BndCoupled L x then ylaw δ f₂ m x else 0) +
          ylaw δ f₂ m x * ((1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low)) := by
      intro x
      have hnn := ylaw_nonneg h0 h1 f₂ m x
      by_cases hx : BndCoupled L x
      · rw [if_neg (not_not.mpr hx), zero_add]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        have hzle : ∀ z : Fin (m + t + 1) → Sym3,
            (if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0) ≤
              ytransN δ f₂ m t x z * pot α z / c_low := by
          intro z
          by_cases hnz : ytransN δ f₂ m t x z = 0
          · simp [hnz]
          · have hbz : BndCoupled L z := ytransN_bndCoupled hL (by omega) t hx hnz
            have hz_nn := ytransN_nonneg h0 h1 f₂ m t x z
            by_cases hex : ∃ j, z j = Sym3.unk
            · rw [if_pos hex]
              rcases hex with ⟨j0, hj0⟩
              have hge1 : (1 : ℝ) ≤ countUnk z := by
                unfold countUnk
                calc (1 : ℝ) = if z j0 = Sym3.unk then 1 else 0 := by simp [hj0]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun j => if z j = Sym3.unk then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
              have hcl_le : c_low ≤ pot α z := by
                calc c_low = c_low * 1 := (mul_one _).symm
                  _ ≤ c_low * countUnk z := mul_le_mul_of_nonneg_left hge1 (le_of_lt hcl)
                  _ ≤ pot α z := countUnk_le_pot_of_rightCoupled hL hα0 hα_low (by omega) hbz.2
              rw [le_div_iff₀ hcl]
              nlinarith
            · rw [if_neg hex]
              exact div_nonneg (mul_nonneg hz_nn (pot_nonneg hα0 z)) (le_of_lt hcl)
        calc ∑ z : Fin (m + t + 1) → Sym3,
              (if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0)
            ≤ ∑ z : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x z * pot α z / c_low :=
              Finset.sum_le_sum fun z _ => hzle z
          _ = (∑ z : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x z * pot α z) / c_low := by
              rw [Finset.sum_div]
          _ ≤ ((1 - c) ^ t * pot α x) / c_low :=
              div_le_div_of_nonneg_right (hN_pot m hm t x hx) (le_of_lt hcl)
          _ ≤ ((1 - c) ^ t * ((m + 1 : ℝ) * M)) / c_low :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pot_le_mul_M hL (le_of_lt hM) hαM x) (by positivity))
                (le_of_lt hcl)
          _ = (1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low) := by ring
      · rw [if_pos hx]
        have hle1 : (∑ z : Fin (m + t + 1) → Sym3,
            if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0) ≤ 1 := by
          calc _ ≤ ∑ z : Fin (m + t + 1) → Sym3, ytransN δ f₂ m t x z :=
                Finset.sum_le_sum fun z _ => by
                  split_ifs
                  · exact le_rfl
                  · exact ytransN_nonneg h0 h1 f₂ m t x z
            _ = 1 := ytransN_sum δ f₂ m t x
        have hpos2 : 0 ≤ ylaw δ f₂ m x * ((1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low)) :=
          mul_nonneg hnn (mul_nonneg (by positivity) (div_nonneg (by positivity) (le_of_lt hcl)))
        nlinarith
    calc ∑ x : Fin (m + 1) → Sym3, ylaw δ f₂ m x *
            (∑ z : Fin (m + t + 1) → Sym3,
              if (∃ j, z j = Sym3.unk) then ytransN δ f₂ m t x z else 0)
        ≤ ∑ x : Fin (m + 1) → Sym3,
            ((if ¬ BndCoupled L x then ylaw δ f₂ m x else 0) +
              ylaw δ f₂ m x * ((1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low))) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = (∑ x : Fin (m + 1) → Sym3, if ¬ BndCoupled L x then ylaw δ f₂ m x else 0) +
            (∑ x : Fin (m + 1) → Sym3, ylaw δ f₂ m x) *
              ((1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ x : Fin (m + 1) → Sym3, if ¬ BndCoupled L x then ylaw δ f₂ m x else 0) +
            (1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low) := by
          rw [ylaw_sum, one_mul]
      _ ≤ 2 * q ^ (m - (L - 1)) + (1 - c) ^ t * (((m + 1 : ℝ) * M) / c_low) :=
          add_le_add_left (prob_not_bndCoupled_le h0 h1 f₂ hL m (by omega)) _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htq : Filter.Tendsto (fun s : ℕ => 2 * q ^ s) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul 2
    simpa using this
  rcases (Metric.tendsto_atTop.mp htq (ε / 2) (by linarith)) with ⟨s0, hs0⟩
  let m : ℕ := L + s0
  have hm_ge : L ≤ m := by omega
  have hmq : 2 * q ^ (m - (L - 1)) < ε / 2 := by
    have hge : s0 ≤ m - (L - 1) := by dsimp [m]; omega
    have hdist := hs0 (m - (L - 1)) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  let C : ℝ := ((m + 1 : ℝ) * M) / c_low
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (le_of_lt hcl)
  have htc : Filter.Tendsto (fun t : ℕ => (1 - c) ^ t * C) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h1c_pos) h1c_lt1).mul_const C
    simpa using this
  rcases (Metric.tendsto_atTop.mp htc (ε / 2) (by linarith)) with ⟨t0, ht0⟩
  refine ⟨m + t0, fun k hk => ?_⟩
  have hnn : 0 ≤ ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0 :=
    Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact ylaw_nonneg h0 h1 f₂ k y
      · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hmt : m + (k - m) = k := by omega
  have hbound : (∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) ≤
      2 * q ^ (m - (L - 1)) + (1 - c) ^ (k - m) * C := by
    have h := hmaster m hm_ge (k - m)
    have hrew : ∀ n : ℕ, n = k →
        (∑ y : Fin (n + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ f₂ n y else 0) ≤
          2 * q ^ (m - (L - 1)) + (1 - c) ^ (k - m) * C →
        (∑ y : Fin (k + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) ≤
          2 * q ^ (m - (L - 1)) + (1 - c) ^ (k - m) * C := by
      rintro n rfl hh; exact hh
    exact hrew (m + (k - m)) hmt h
  have hdt := ht0 (k - m) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hC0)] at hdt
  linarith

-- Part B: Pure-Integer Kernel-Verified Bernstein Positivity Engine

abbrev ZPoly := List ℤ

def zpolyAdd : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zpolyAdd p q

def zpolyNeg (p : ZPoly) : ZPoly := p.map (fun a => -a)

def zpolySub (p q : ZPoly) : ZPoly := zpolyAdd p (zpolyNeg q)

def zpolyScale (c : ℤ) (p : ZPoly) : ZPoly :=
  if c = 0 then [] else p.map (fun a => c * a)

def zpolyMul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | _, [] => []
  | a :: p, q => zpolyAdd (zpolyScale a q) (0 :: zpolyMul p q)

def zpolyPow (base : ZPoly) : ℕ → ZPoly
  | 0 => [1]
  | n + 1 => zpolyMul base (zpolyPow base n)

def zpolyTrim : ZPoly → ZPoly
  | [] => []
  | a :: p =>
    match zpolyTrim p with
    | [] => if a = 0 then [] else [a]
    | q => a :: q

def evalZPoly : ZPoly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * evalZPoly p x

lemma evalZPoly_add (p q : ZPoly) (x : ℝ) :
    evalZPoly (zpolyAdd p q) x = evalZPoly p x + evalZPoly q x := by
  induction p generalizing q with
  | nil => simp [zpolyAdd, evalZPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [zpolyAdd, evalZPoly]
    | cons b q =>
      simp only [zpolyAdd, evalZPoly, Int.cast_add, ih q]
      ring

lemma evalZPoly_neg (p : ZPoly) (x : ℝ) :
    evalZPoly (zpolyNeg p) x = -evalZPoly p x := by
  induction p with
  | nil => simp [zpolyNeg, evalZPoly]
  | cons a p ih =>
    simp only [zpolyNeg, List.map_cons, evalZPoly, Int.cast_neg] at ih ⊢
    rw [ih]; ring

lemma evalZPoly_sub (p q : ZPoly) (x : ℝ) :
    evalZPoly (zpolySub p q) x = evalZPoly p x - evalZPoly q x := by
  rw [zpolySub, evalZPoly_add, evalZPoly_neg, sub_eq_add_neg]

lemma evalZPoly_scale (c : ℤ) (p : ZPoly) (x : ℝ) :
    evalZPoly (zpolyScale c p) x = (c : ℝ) * evalZPoly p x := by
  unfold zpolyScale
  split_ifs with hc
  · subst hc; simp [evalZPoly]
  · induction p with
    | nil => simp [evalZPoly]
    | cons a p ih =>
      simp only [List.map_cons, evalZPoly, Int.cast_mul, ih]
      ring

lemma evalZPoly_mul (p q : ZPoly) (x : ℝ) :
    evalZPoly (zpolyMul p q) x = evalZPoly p x * evalZPoly q x := by
  induction p with
  | nil => simp [zpolyMul, evalZPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [zpolyMul, evalZPoly]
    | cons b q =>
      simp only [zpolyMul, evalZPoly_add, evalZPoly_scale, evalZPoly, ih]
      simp only [Int.cast_zero, zero_add]
      ring

lemma evalZPoly_pow (base : ZPoly) (n : ℕ) (x : ℝ) :
    evalZPoly (zpolyPow base n) x = (evalZPoly base x) ^ n := by
  induction n with
  | zero => simp [zpolyPow, evalZPoly]
  | succ n ih =>
    rw [zpolyPow, evalZPoly_mul, ih, pow_succ']

lemma evalZPoly_trim (p : ZPoly) (x : ℝ) :
    evalZPoly (zpolyTrim p) x = evalZPoly p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [zpolyTrim]
    cases h : zpolyTrim p with
    | nil =>
      rw [h] at ih
      simp only [evalZPoly] at ih
      split_ifs with ha
      · subst ha; simp [evalZPoly, ← ih]
      · simp [evalZPoly, ← ih]
    | cons b q =>
      rw [h] at ih
      change (a : ℝ) + x * evalZPoly (b :: q) x = (a : ℝ) + x * evalZPoly p x
      rw [ih]

lemma evalZPoly_nonneg_of_all_nonneg (p : ZPoly) {x : ℝ} (hx : 0 ≤ x)
    (hall : p.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ evalZPoly p x := by
  induction p with
  | nil => simp [evalZPoly]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalZPoly]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hall.1
    have hp : 0 ≤ evalZPoly p x := ih hall.2
    nlinarith

lemma evalZPoly_eq_sum (p : ZPoly) (x : ℝ) :
    ∀ (M : ℕ), p.length ≤ M + 1 →
      evalZPoly p x = ∑ k ∈ Finset.range (M + 1), (p.getD k 0 : ℝ) * x ^ k := by
  induction p with
  | nil =>
    intro M _
    simp [evalZPoly]
  | cons a p ih =>
    intro M hM
    cases M with
    | zero =>
      have hp : p = [] := by simpa using hM
      subst hp
      simp [evalZPoly]
    | succ M =>
      have hM' : p.length ≤ M + 1 := by simp at hM; omega
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      have hshift :
          (∑ k ∈ Finset.range (M + 1), (p.getD k 0 : ℝ) * x ^ (k + 1)) =
            x * ∑ k ∈ Finset.range (M + 1), (p.getD k 0 : ℝ) * x ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
      rw [hshift, ← ih M hM']
      simp only [evalZPoly]
      ring

def bernTransformAux (a b D : ℤ) (M : ℕ) (p : ZPoly) : ℕ → ZPoly
  | 0 => []
  | n + 1 =>
      zpolyAdd (bernTransformAux a b D M p n)
        (zpolyScale (p.getD n 0 * D ^ (M - n))
          (zpolyMul (zpolyPow [a, b] n) (zpolyPow [1, 1] (M - n))))

def bernTransform (a b D : ℤ) (M : ℕ) (p : ZPoly) : ZPoly :=
  bernTransformAux a b D M p (M + 1)

lemma evalZPoly_bernTransformAux (a b D : ℤ) (M : ℕ) (p : ZPoly) (n : ℕ) (x : ℝ) :
    evalZPoly (bernTransformAux a b D M p n) x =
      ∑ k ∈ Finset.range n,
        (p.getD k 0 : ℝ) * (D : ℝ) ^ (M - k) * ((a : ℝ) + (b : ℝ) * x) ^ k * (1 + x) ^ (M - k) := by
  induction n with
  | zero => simp [bernTransformAux, evalZPoly]
  | succ n ih =>
    rw [bernTransformAux, evalZPoly_add, ih, Finset.sum_range_succ]
    rw [evalZPoly_scale, evalZPoly_mul, evalZPoly_pow, evalZPoly_pow]
    simp only [evalZPoly, Int.cast_mul, Int.cast_pow, Int.cast_one, mul_zero, add_zero, mul_one]
    ring

def checkBern (a b D : ℤ) (M : ℕ) (p : ZPoly) : Bool :=
  let q := zpolyTrim p
  decide (q.length ≤ M + 1) &&
    (bernTransform a b D M q).all (fun c => decide (0 ≤ c))

lemma evalZPoly_nonneg_of_checkBern {a b D : ℤ} {M : ℕ} {p : ZPoly} {δ : ℝ}
    (hD : (0 : ℝ) < (D : ℝ))
    (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) / (D : ℝ) ≤ δ)
    (hhi : δ < (b : ℝ) / (D : ℝ))
    (hchk : checkBern a b D M p = true) :
    0 ≤ evalZPoly p δ := by
  dsimp only [checkBern] at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
  set q := zpolyTrim p
  have hlen : q.length ≤ M + 1 := hchk.1
  have hall : (bernTransform a b D M q).all (fun c => decide (0 ≤ c)) = true := hchk.2
  have hlo' : (a : ℝ) ≤ (D : ℝ) * δ := by
    have := (div_le_iff₀ hD).mp hlo; linarith
  have hhi' : (D : ℝ) * δ < (b : ℝ) := by
    have := (lt_div_iff₀ hD).mp hhi; linarith
  let x : ℝ := ((D : ℝ) * δ - (a : ℝ)) / ((b : ℝ) - (D : ℝ) * δ)
  let u : ℝ := ((b : ℝ) - (D : ℝ) * δ) / ((b : ℝ) - (a : ℝ))
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hdenom1 : (b : ℝ) - (D : ℝ) * δ ≠ 0 := by linarith
  have hdenom2 : (b : ℝ) - (a : ℝ) ≠ 0 := by linarith
  have hu1 : u * (1 + x) = 1 := by
    dsimp [u, x]; field_simp; ring
  have huab : u * ((a : ℝ) + (b : ℝ) * x) = (D : ℝ) * δ := by
    dsimp [u, x]; field_simp; ring
  have hbern_nn : 0 ≤ evalZPoly (bernTransform a b D M q) x :=
    evalZPoly_nonneg_of_all_nonneg _ hx0 hall
  have hid : u ^ M * evalZPoly (bernTransform a b D M q) x = (D : ℝ) ^ M * evalZPoly p δ := by
    rw [bernTransform, evalZPoly_bernTransformAux, Finset.mul_sum,
        ← evalZPoly_trim p δ, evalZPoly_eq_sum q δ M hlen, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have huM : u ^ M = u ^ k * u ^ (M - k) := by rw [← pow_add, Nat.add_sub_of_le hkM]
    have hDM : (D : ℝ) ^ M = (D : ℝ) ^ (M - k) * (D : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkM]
    calc u ^ M * ((q.getD k 0 : ℝ) * (D : ℝ) ^ (M - k) *
            ((a : ℝ) + (b : ℝ) * x) ^ k * (1 + x) ^ (M - k))
        = (q.getD k 0 : ℝ) * (D : ℝ) ^ (M - k) *
            (u * ((a : ℝ) + (b : ℝ) * x)) ^ k * (u * (1 + x)) ^ (M - k) := by
          rw [huM, mul_pow, mul_pow]; ring
      _ = (q.getD k 0 : ℝ) * (D : ℝ) ^ (M - k) * ((D : ℝ) * δ) ^ k * 1 ^ (M - k) := by
          rw [huab, hu1]
      _ = (D : ℝ) ^ M * ((q.getD k 0 : ℝ) * δ ^ k) := by
          rw [one_pow, mul_pow, hDM]; ring
  have hDM_pos : (0 : ℝ) < (D : ℝ) ^ M := pow_pos hD M
  have hnn : 0 ≤ (D : ℝ) ^ M * evalZPoly p δ :=
    hid ▸ mul_nonneg (pow_nonneg (le_of_lt hu0) M) hbern_nn
  exact nonneg_of_mul_nonneg_right hnn hDM_pos

-- Symbolic W3 and Q3 polynomials and L=2 / L=3 certificate bridges

def allSym3 : List Sym3 := [Sym3.zero, Sym3.one, Sym3.unk]

lemma mem_allSym3 (x : Sym3) : x ∈ allSym3 := by
  cases x <;> simp [allSym3]

def zpolySumSym3 (f : Sym3 → ZPoly) : ZPoly :=
  zpolyAdd (f Sym3.zero) (zpolyAdd (f Sym3.one) (f Sym3.unk))

lemma evalZPoly_sumSym3 (f : Sym3 → ZPoly) (δ : ℝ) :
    evalZPoly (zpolySumSym3 f) δ = ∑ x : Sym3, evalZPoly (f x) δ := by
  rw [sum_sym3, zpolySumSym3, evalZPoly_add, evalZPoly_add]
  ring

def W3Poly : Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.zero => [1, -1]
  | Sym3.zero, Sym3.one  => [0, 1]
  | Sym3.zero, Sym3.unk  => []
  | Sym3.one,  Sym3.zero => [0, 1]
  | Sym3.one,  Sym3.one  => [1, -1]
  | Sym3.one,  Sym3.unk  => []
  | Sym3.unk,  Sym3.zero => [0, 1]
  | Sym3.unk,  Sym3.one  => [0, 1]
  | Sym3.unk,  Sym3.unk  => [1, -2]

lemma evalZPoly_W3Poly (a y : Sym3) (δ : ℝ) :
    evalZPoly (W3Poly a y) δ = W3 δ a y := by
  cases a <;> cases y <;> (simp [W3Poly, W3, evalZPoly]; try ring)

def Q3Poly (f₂ : Bool → Bool → Bool) (a c y : Sym3) : ZPoly :=
  zpolyTrim (zpolySumSym3 fun x₁ => zpolySumSym3 fun x₂ =>
    if gate3 f₂ x₁ x₂ = y then zpolyMul (W3Poly a x₁) (W3Poly c x₂) else [])

lemma evalZPoly_Q3Poly (f₂ : Bool → Bool → Bool) (a c y : Sym3) (δ : ℝ) :
    evalZPoly (Q3Poly f₂ a c y) δ = Q3 δ f₂ a c y := by
  unfold Q3Poly Q3
  rw [evalZPoly_trim, evalZPoly_sumSym3]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [evalZPoly_sumSym3]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  split_ifs
  · rw [evalZPoly_mul, evalZPoly_W3Poly, evalZPoly_W3Poly, mul_one]
  · simp [evalZPoly]

def pairSym3 (u0 u1 : Sym3) : Fin 2 → Sym3
  | ⟨0, _⟩ => u0
  | ⟨1, _⟩ => u1

def equivFin2Sym3 : (Fin 2 → Sym3) ≃ Sym3 × Sym3 where
  toFun u := (u 0, u 1)
  invFun p := pairSym3 p.1 p.2
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma sum_fin2_sym3 (g : (Fin 2 → Sym3) → ℝ) :
    ∑ u : Fin 2 → Sym3, g u = ∑ u0 : Sym3, ∑ u1 : Sym3, g (pairSym3 u0 u1) := by
  rw [← equivFin2Sym3.symm.sum_comp, Fintype.sum_prod_type]
  rfl

def tripleSym3 (u0 u1 u2 : Sym3) : Fin 3 → Sym3
  | ⟨0, _⟩ => u0
  | ⟨1, _⟩ => u1
  | ⟨2, _⟩ => u2

def equivFin3Sym3 : (Fin 3 → Sym3) ≃ Sym3 × Sym3 × Sym3 where
  toFun u := (u 0, u 1, u 2)
  invFun p := tripleSym3 p.1 p.2.1 p.2.2
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma sum_fin3_sym3 (g : (Fin 3 → Sym3) → ℝ) :
    ∑ u : Fin 3 → Sym3, g u =
      ∑ u0 : Sym3, ∑ u1 : Sym3, ∑ u2 : Sym3, g (tripleSym3 u0 u1 u2) := by
  rw [← equivFin3Sym3.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

def driftPoly2 (qP : Sym3 → Sym3 → Sym3 → ZPoly) (αP zP : Sym3 → Sym3 → ZPoly)
    (marginP : ZPoly) (v0 v1 v2 : Sym3) : ZPoly :=
  let expP := zpolySumSym3 fun u0 =>
    zpolyMul (qP v0 v1 u0)
      (zpolySumSym3 fun u1 => zpolyMul (qP v1 v2 u1) (αP u0 u1))
  zpolySub
    (zpolyAdd (zpolySub (αP v0 v1) expP) (zpolySub (zP v0 v1) (zP v1 v2)))
    (if v0 = Sym3.unk then marginP else [])

def checkCert2Bounds (a b D : ℤ) (αP : Sym3 → Sym3 → ZPoly) (cLow Mhi : ℤ) : Bool :=
  allSym3.all fun u0 => allSym3.all fun u1 =>
    checkBern a b D 1 (αP u0 u1) &&
    checkBern a b D 1 (zpolySub [Mhi] (αP u0 u1)) &&
    (if u0 = Sym3.unk then checkBern a b D 1 (zpolySub (αP u0 u1) [cLow]) else true)

def checkCert2Drift (a b D : ℤ) (Mdeg : ℕ) (qP : Sym3 → Sym3 → Sym3 → ZPoly)
    (αP zP : Sym3 → Sym3 → ZPoly) (marginP : ZPoly) : Bool :=
  allSym3.all fun v0 => allSym3.all fun v1 => allSym3.all fun v2 =>
    checkBern a b D Mdeg (driftPoly2 qP αP zP marginP v0 v1 v2)

lemma prob_unk_tendsto_of_cert2 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (a b D : ℤ) (Mdeg : ℕ)
    (qP : Sym3 → Sym3 → Sym3 → ZPoly)
    (αP zP : Sym3 → Sym3 → ZPoly) (marginP : ZPoly) (cLow Mhi : ℤ)
    (hD : (0 : ℝ) < (D : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) / (D : ℝ) ≤ δ) (hhi : δ < (b : ℝ) / (D : ℝ))
    (hη : 0 < evalZPoly marginP δ) (hMhi : (0 : ℝ) < (Mhi : ℝ)) (hcLow : (0 : ℝ) < (cLow : ℝ))
    (hqP : ∀ x y z, evalZPoly (qP x y z) δ = Q3 δ f₂ x y z)
    (hαu : ∀ x y, x ≠ Sym3.unk → y ≠ Sym3.unk → αP x y = [])
    (hzu : ∀ x y, x ≠ Sym3.unk → y ≠ Sym3.unk → zP x y = [])
    (hbnd : checkCert2Bounds a b D αP cLow Mhi = true)
    (hdr : checkCert2Drift a b D Mdeg qP αP zP marginP = true) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) Filter.atTop (nhds 0) := by
  let α : (Fin 2 → Sym3) → ℝ := fun w => evalZPoly (αP (w 0) (w 1)) δ
  let z₁ : (Fin 2 → Sym3) → ℝ := fun w => evalZPoly (zP (w 0) (w 1)) δ
  have hbnd_all : ∀ u0 u1 : Sym3,
      checkBern a b D 1 (αP u0 u1) = true ∧
      checkBern a b D 1 (zpolySub [Mhi] (αP u0 u1)) = true ∧
      (u0 = Sym3.unk → checkBern a b D 1 (zpolySub (αP u0 u1) [cLow]) = true) := by
    intro u0 u1
    unfold checkCert2Bounds at hbnd
    have h1' := List.all_eq_true.mp hbnd u0 (mem_allSym3 u0)
    have h2' := List.all_eq_true.mp h1' u1 (mem_allSym3 u1)
    simp only [Bool.and_eq_true] at h2'
    refine ⟨h2'.1.1, h2'.1.2, fun hu => ?_⟩
    have h3' := h2'.2
    simpa [hu] using h3'
  refine debruijn_prob_unk_tendsto h0 h1 f₂ (L := 2) (by omega) α z₁
    (evalZPoly marginP δ) (Mhi : ℝ) (cLow : ℝ) hη hMhi hcLow ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    dsimp [α]
    rw [hαu (w 0) (w 1) (hw 0) (hw 1)]
    rfl
  · intro w hw
    dsimp [z₁]
    rw [hzu (w 0) (w 1) (hw 0) (hw 1)]
    rfl
  · intro w
    exact evalZPoly_nonneg_of_checkBern hD hab hlo hhi (hbnd_all (w 0) (w 1)).1
  · intro w
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi (hbnd_all (w 0) (w 1)).2.1
    rw [evalZPoly_sub] at hnn
    simp only [evalZPoly, mul_zero, add_zero] at hnn
    dsimp [α]; linarith
  · intro w hw
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi ((hbnd_all (w 0) (w 1)).2.2 hw)
    rw [evalZPoly_sub] at hnn
    simp only [evalZPoly, mul_zero, add_zero] at hnn
    dsimp [α]; linarith
  · intro v
    unfold checkCert2Drift at hdr
    have h1' := List.all_eq_true.mp hdr (v 0) (mem_allSym3 (v 0))
    have h2' := List.all_eq_true.mp h1' (v 1) (mem_allSym3 (v 1))
    have h3' := List.all_eq_true.mp h2' (v 2) (mem_allSym3 (v 2))
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi h3'
    have hexp :
        evalZPoly (zpolySumSym3 fun u0 =>
          zpolyMul (qP (v 0) (v 1) u0)
            (zpolySumSym3 fun u1 => zpolyMul (qP (v 1) (v 2) u1) (αP u0 u1))) δ =
        ∑ u : Fin 2 → Sym3,
          (∏ i : Fin 2, Q3 δ f₂ (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) (u i)) * α u := by
      rw [sum_fin2_sym3, evalZPoly_sumSym3]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [evalZPoly_mul, hqP, evalZPoly_sumSym3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [evalZPoly_mul, hqP, Fin.prod_univ_two]
      dsimp [pairSym3, α]
      ring
    unfold driftPoly2 at hnn
    rw [evalZPoly_sub, evalZPoly_add, evalZPoly_sub, evalZPoly_sub, hexp] at hnn
    have hmargin :
        evalZPoly (if v 0 = Sym3.unk then marginP else []) δ =
          evalZPoly marginP δ * (if v ⟨0, by omega⟩ = Sym3.unk then 1 else 0) := by
      by_cases hv : v 0 = Sym3.unk
      · simp [hv]
      · simp [hv, evalZPoly]
    rw [hmargin] at hnn
    dsimp [α, z₁] at hnn ⊢
    linarith

def driftPoly3 (qP : Sym3 → Sym3 → Sym3 → ZPoly) (αP zP : Sym3 → Sym3 → Sym3 → ZPoly)
    (marginP : ZPoly) (v0 v1 v2 v3 : Sym3) : ZPoly :=
  let expP := zpolySumSym3 fun u0 =>
    zpolyMul (qP v0 v1 u0)
      (zpolySumSym3 fun u1 =>
        zpolyMul (qP v1 v2 u1)
          (zpolySumSym3 fun u2 => zpolyMul (qP v2 v3 u2) (αP u0 u1 u2)))
  zpolySub
    (zpolyAdd (zpolySub (αP v0 v1 v2) expP) (zpolySub (zP v0 v1 v2) (zP v1 v2 v3)))
    (if v0 = Sym3.unk then marginP else [])

def checkCert3Bounds (a b D : ℤ) (αP : Sym3 → Sym3 → Sym3 → ZPoly) (cLow Mhi : ℤ) : Bool :=
  allSym3.all fun u0 => allSym3.all fun u1 => allSym3.all fun u2 =>
    checkBern a b D 1 (αP u0 u1 u2) &&
    checkBern a b D 1 (zpolySub [Mhi] (αP u0 u1 u2)) &&
    (if u0 = Sym3.unk then checkBern a b D 1 (zpolySub (αP u0 u1 u2) [cLow]) else true)

def checkCert3DriftSlice (a b D : ℤ) (Mdeg : ℕ) (qP : Sym3 → Sym3 → Sym3 → ZPoly)
    (αP zP : Sym3 → Sym3 → Sym3 → ZPoly) (marginP : ZPoly) (v0 : Sym3) : Bool :=
  allSym3.all fun v1 => allSym3.all fun v2 => allSym3.all fun v3 =>
    checkBern a b D Mdeg (driftPoly3 qP αP zP marginP v0 v1 v2 v3)

lemma prob_unk_tendsto_of_cert3 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (f₂ : Bool → Bool → Bool) (a b D : ℤ) (Mdeg : ℕ)
    (qP : Sym3 → Sym3 → Sym3 → ZPoly)
    (αP zP : Sym3 → Sym3 → Sym3 → ZPoly) (marginP : ZPoly) (cLow Mhi : ℤ)
    (hD : (0 : ℝ) < (D : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) / (D : ℝ) ≤ δ) (hhi : δ < (b : ℝ) / (D : ℝ))
    (hη : 0 < evalZPoly marginP δ) (hMhi : (0 : ℝ) < (Mhi : ℝ)) (hcLow : (0 : ℝ) < (cLow : ℝ))
    (hqP : ∀ x y z, evalZPoly (qP x y z) δ = Q3 δ f₂ x y z)
    (hαu : ∀ x y z, x ≠ Sym3.unk → y ≠ Sym3.unk → z ≠ Sym3.unk → αP x y z = [])
    (hzu : ∀ x y z, x ≠ Sym3.unk → y ≠ Sym3.unk → z ≠ Sym3.unk → zP x y z = [])
    (hbnd : checkCert3Bounds a b D αP cLow Mhi = true)
    (hdr0 : checkCert3DriftSlice a b D Mdeg qP αP zP marginP Sym3.zero = true)
    (hdr1 : checkCert3DriftSlice a b D Mdeg qP αP zP marginP Sym3.one = true)
    (hdr2 : checkCert3DriftSlice a b D Mdeg qP αP zP marginP Sym3.unk = true) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ f₂ k y else 0) Filter.atTop (nhds 0) := by
  let α : (Fin 3 → Sym3) → ℝ := fun w => evalZPoly (αP (w 0) (w 1) (w 2)) δ
  let z₁ : (Fin 3 → Sym3) → ℝ := fun w => evalZPoly (zP (w 0) (w 1) (w 2)) δ
  have hbnd_all : ∀ u0 u1 u2 : Sym3,
      checkBern a b D 1 (αP u0 u1 u2) = true ∧
      checkBern a b D 1 (zpolySub [Mhi] (αP u0 u1 u2)) = true ∧
      (u0 = Sym3.unk → checkBern a b D 1 (zpolySub (αP u0 u1 u2) [cLow]) = true) := by
    intro u0 u1 u2
    unfold checkCert3Bounds at hbnd
    have h1' := List.all_eq_true.mp hbnd u0 (mem_allSym3 u0)
    have h2' := List.all_eq_true.mp h1' u1 (mem_allSym3 u1)
    have h3' := List.all_eq_true.mp h2' u2 (mem_allSym3 u2)
    simp only [Bool.and_eq_true] at h3'
    refine ⟨h3'.1.1, h3'.1.2, fun hu => ?_⟩
    have h4' := h3'.2
    simpa [hu] using h4'
  have hdr_all : ∀ v0 : Sym3, checkCert3DriftSlice a b D Mdeg qP αP zP marginP v0 = true := by
    intro v0; cases v0 <;> assumption
  refine debruijn_prob_unk_tendsto h0 h1 f₂ (L := 3) (by omega) α z₁
    (evalZPoly marginP δ) (Mhi : ℝ) (cLow : ℝ) hη hMhi hcLow ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    dsimp [α]
    rw [hαu (w 0) (w 1) (w 2) (hw 0) (hw 1) (hw 2)]
    rfl
  · intro w hw
    dsimp [z₁]
    rw [hzu (w 0) (w 1) (w 2) (hw 0) (hw 1) (hw 2)]
    rfl
  · intro w
    exact evalZPoly_nonneg_of_checkBern hD hab hlo hhi (hbnd_all (w 0) (w 1) (w 2)).1
  · intro w
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi (hbnd_all (w 0) (w 1) (w 2)).2.1
    rw [evalZPoly_sub] at hnn
    simp only [evalZPoly, mul_zero, add_zero] at hnn
    dsimp [α]; linarith
  · intro w hw
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi ((hbnd_all (w 0) (w 1) (w 2)).2.2 hw)
    rw [evalZPoly_sub] at hnn
    simp only [evalZPoly, mul_zero, add_zero] at hnn
    dsimp [α]; linarith
  · intro v
    have hslice := hdr_all (v 0)
    unfold checkCert3DriftSlice at hslice
    have h1' := List.all_eq_true.mp hslice (v 1) (mem_allSym3 (v 1))
    have h2' := List.all_eq_true.mp h1' (v 2) (mem_allSym3 (v 2))
    have h3' := List.all_eq_true.mp h2' (v 3) (mem_allSym3 (v 3))
    have hnn := evalZPoly_nonneg_of_checkBern hD hab hlo hhi h3'
    have hexp :
        evalZPoly (zpolySumSym3 fun u0 =>
          zpolyMul (qP (v 0) (v 1) u0)
            (zpolySumSym3 fun u1 =>
              zpolyMul (qP (v 1) (v 2) u1)
                (zpolySumSym3 fun u2 => zpolyMul (qP (v 2) (v 3) u2) (αP u0 u1 u2)))) δ =
        ∑ u : Fin 3 → Sym3,
          (∏ i : Fin 3, Q3 δ f₂ (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) (u i)) * α u := by
      rw [sum_fin3_sym3, evalZPoly_sumSym3]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [evalZPoly_mul, hqP, evalZPoly_sumSym3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [evalZPoly_mul, hqP, evalZPoly_sumSym3, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u2 _ => ?_
      rw [evalZPoly_mul, hqP, Fin.prod_univ_three]
      dsimp [tripleSym3, α]
      ring
    unfold driftPoly3 at hnn
    rw [evalZPoly_sub, evalZPoly_add, evalZPoly_sub, evalZPoly_sub, hexp] at hnn
    have hmargin :
        evalZPoly (if v 0 = Sym3.unk then marginP else []) δ =
          evalZPoly marginP δ * (if v ⟨0, by omega⟩ = Sym3.unk then 1 else 0) := by
      by_cases hv : v 0 = Sym3.unk
      · simp [hv]
      · simp [hv, evalZPoly]
    rw [hmargin] at hnn
    dsimp [α, z₁] at hnn ⊢
    linarith

-- Certificate 1: ASYM (r = 3, delta in (0, 1/2))

def asymAlphaP : Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.unk  => [10, -2]
  | Sym3.one,  Sym3.unk  => [28, -8]
  | Sym3.unk,  Sym3.zero => [14, 4]
  | Sym3.unk,  Sym3.one  => [6, 24]
  | Sym3.unk,  Sym3.unk  => [16, -6]
  | _,         _         => []

def asymZP : Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.unk  => [0, -40]
  | Sym3.one,  Sym3.unk  => [-10, -40]
  | Sym3.unk,  Sym3.zero => [0, -30]
  | Sym3.unk,  Sym3.one  => [-4, -20]
  | Sym3.unk,  Sym3.unk  => [0, -40]
  | _,         _         => []

lemma asym_cert_bounds :
    checkCert2Bounds 0 1 2 asymAlphaP 2 100 = true := by decide

lemma asym_cert_drift :
    checkCert2Drift 0 1 2 5 (Q3Poly asymGate) asymAlphaP asymZP [0, 1] = true := by decide

theorem prob_unk_tendsto_asym {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ asymGate k y else 0) Filter.atTop (nhds 0) := by
  refine prob_unk_tendsto_of_cert2 h0 h1 asymGate 0 1 2 5 (Q3Poly asymGate)
    asymAlphaP asymZP [0, 1] 2 100
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by simp [evalZPoly]; linarith) (by norm_num) (by norm_num)
    (fun x y z => evalZPoly_Q3Poly asymGate x y z δ)
    (fun x y hx hy => by cases x <;> cases y <;> simp_all [asymAlphaP])
    (fun x y hx hy => by cases x <;> cases y <;> simp_all [asymZP])
    asym_cert_bounds asym_cert_drift

-- Certificate 2: NAND (r = 4, delta in (0, 1/2))

def nandAlphaP : Sym3 → Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.zero, Sym3.unk  => [180, -290]
  | Sym3.zero, Sym3.one,  Sym3.unk  => [1195, -290]
  | Sym3.zero, Sym3.unk,  Sym3.zero => [680, 1200]
  | Sym3.zero, Sym3.unk,  Sym3.one  => [810, -940]
  | Sym3.zero, Sym3.unk,  Sym3.unk  => [920, -560]
  | Sym3.one,  Sym3.zero, Sym3.unk  => [180, 530]
  | Sym3.one,  Sym3.one,  Sym3.unk  => [785, 380]
  | Sym3.one,  Sym3.unk,  Sym3.zero => [865, -1140]
  | Sym3.one,  Sym3.unk,  Sym3.one  => [615, -1200]
  | Sym3.one,  Sym3.unk,  Sym3.unk  => [725, -940]
  | Sym3.unk,  Sym3.zero, Sym3.zero => [130, -170]
  | Sym3.unk,  Sym3.zero, Sym3.one  => [130, 650]
  | Sym3.unk,  Sym3.zero, Sym3.unk  => [310, -510]
  | Sym3.unk,  Sym3.one,  Sym3.zero => [1200, -1200]
  | Sym3.unk,  Sym3.one,  Sym3.one  => [790, 370]
  | Sym3.unk,  Sym3.one,  Sym3.unk  => [1025, -1200]
  | Sym3.unk,  Sym3.unk,  Sym3.zero => [960, -720]
  | Sym3.unk,  Sym3.unk,  Sym3.one  => [710, -970]
  | Sym3.unk,  Sym3.unk,  Sym3.unk  => [820, -1060]
  | _,         _,         _         => []

def nandZP : Sym3 → Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.zero, Sym3.unk  => [0, -785]
  | Sym3.zero, Sym3.one,  Sym3.unk  => [-785, -300]
  | Sym3.zero, Sym3.unk,  Sym3.zero => [-680, -60]
  | Sym3.zero, Sym3.unk,  Sym3.one  => [-605, 440]
  | Sym3.zero, Sym3.unk,  Sym3.unk  => [-605, 175]
  | Sym3.one,  Sym3.zero, Sym3.unk  => [0, -1195]
  | Sym3.one,  Sym3.one,  Sym3.unk  => [-180, -1200]
  | Sym3.one,  Sym3.unk,  Sym3.zero => [-205, 540]
  | Sym3.one,  Sym3.unk,  Sym3.one  => [-315, 510]
  | Sym3.one,  Sym3.unk,  Sym3.unk  => [-315, 540]
  | Sym3.unk,  Sym3.zero, Sym3.zero => [-130, 960]
  | Sym3.unk,  Sym3.zero, Sym3.one  => [-130, 550]
  | Sym3.unk,  Sym3.zero, Sym3.unk  => [-130, -230]
  | Sym3.unk,  Sym3.one,  Sym3.zero => [-410, -360]
  | Sym3.unk,  Sym3.one,  Sym3.one  => [-660, 1210]
  | Sym3.unk,  Sym3.one,  Sym3.unk  => [-520, 510]
  | Sym3.unk,  Sym3.unk,  Sym3.zero => [-300, 390]
  | Sym3.unk,  Sym3.unk,  Sym3.one  => [-410, 420]
  | Sym3.unk,  Sym3.unk,  Sym3.unk  => [-410, 560]
  | _,         _,         _         => []

lemma nand_cert_bounds :
    checkCert3Bounds 0 1 2 nandAlphaP 40 5000 = true := by decide

lemma nand_cert_drift0 :
    checkCert3DriftSlice 0 1 2 7 (Q3Poly nandGate) nandAlphaP nandZP [0, 0, 4] Sym3.zero = true := by
  decide

lemma nand_cert_drift1 :
    checkCert3DriftSlice 0 1 2 7 (Q3Poly nandGate) nandAlphaP nandZP [0, 0, 4] Sym3.one = true := by
  decide

lemma nand_cert_drift2 :
    checkCert3DriftSlice 0 1 2 7 (Q3Poly nandGate) nandAlphaP nandZP [0, 0, 4] Sym3.unk = true := by
  decide

theorem prob_unk_tendsto_nand {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ nandGate k y else 0) Filter.atTop (nhds 0) := by
  refine prob_unk_tendsto_of_cert3 h0 h1 nandGate 0 1 2 7 (Q3Poly nandGate)
    nandAlphaP nandZP [0, 0, 4] 40 5000
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by simp [evalZPoly]; positivity) (by norm_num) (by norm_num)
    (fun x y z => evalZPoly_Q3Poly nandGate x y z δ)
    (fun x y z hx hy hz => by cases x <;> cases y <;> cases z <;> simp_all [nandAlphaP])
    (fun x y z hx hy hz => by cases x <;> cases y <;> cases z <;> simp_all [nandZP])
    nand_cert_bounds nand_cert_drift0 nand_cert_drift1 nand_cert_drift2

-- Certificate 3: AND_hi (r = 3, delta in [1/50, 1/2))

def andHiAlphaP : Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.unk  => [-25, 2975]
  | Sym3.one,  Sym3.unk  => [3000, 3000]
  | Sym3.unk,  Sym3.zero => [75, 3000]
  | Sym3.unk,  Sym3.one  => [3000, 3000]
  | Sym3.unk,  Sym3.unk  => [400, 2175]
  | _,         _         => []

def andHiZP : Sym3 → Sym3 → ZPoly
  | Sym3.zero, Sym3.unk  => [25, -3000]
  | Sym3.one,  Sym3.unk  => [-2775, -725]
  | Sym3.unk,  Sym3.zero => [25, -2325]
  | Sym3.unk,  Sym3.one  => [-200, -3000]
  | Sym3.unk,  Sym3.unk  => [-175, -1900]
  | _,         _         => []

lemma andHi_cert_bounds :
    checkCert2Bounds 1 25 50 andHiAlphaP 100 5000 = true := by decide

lemma andHi_cert_drift :
    checkCert2Drift 1 25 50 5 (Q3Poly andGate) andHiAlphaP andHiZP [1] = true := by decide

theorem prob_unk_tendsto_and_hi {δ : ℝ} (h0 : 1 / 50 ≤ δ) (h1 : δ < 1 / 2) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0) Filter.atTop (nhds 0) := by
  have h0' : 0 < δ := by linarith
  refine prob_unk_tendsto_of_cert2 h0' h1 andGate 1 25 50 5 (Q3Poly andGate)
    andHiAlphaP andHiZP [1] 100 5000
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by simp [evalZPoly]) (by norm_num) (by norm_num)
    (fun x y z => evalZPoly_Q3Poly andGate x y z δ)
    (fun x y hx hy => by cases x <;> cases y <;> simp_all [andHiAlphaP])
    (fun x y hx hy => by cases x <;> cases y <;> simp_all [andHiZP])
    andHi_cert_bounds andHi_cert_drift

end DeBruijn

namespace AndSmall

/-! ### Step 1: Symmetry of ylaw for andGate -/

lemma gate3_andGate_comm (a c : Sym3) : gate3 andGate a c = gate3 andGate c a := by
  cases a <;> cases c <;> decide

lemma Q3_andGate_comm (δ : ℝ) (a c y : Sym3) : Q3 δ andGate a c y = Q3 δ andGate c a y := by
  unfold Q3
  rw [Finset.sum_comm]
  congr 1; ext x₂; congr 1; ext x₁
  rw [mul_comm (W3 δ a x₁) (W3 δ c x₂), gate3_andGate_comm]

lemma ytrans_andGate_rev (δ : ℝ) (k : ℕ) (x : Fin (k + 1) → Sym3) (y : Fin (k + 2) → Sym3) :
    ytrans δ andGate k (fun j => x j.rev) (fun j => y j.rev) = ytrans δ andGate k x y := by
  unfold ytrans
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hrev_val : (j.rev : ℕ) = k + 1 - (j : ℕ) := by simp [Fin.val_rev]
  have hj_lt : (j : ℕ) < k + 2 := j.isLt
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  by_cases h0 : (j : ℕ) = 0
  · have hr1 : (j.rev : ℕ) ≠ 0 := by omega
    have hr2 : (j.rev : ℕ) = k + 1 := by omega
    rw [dif_neg hr1, dif_pos hr2, dif_pos h0, Fin.rev_last]
  · by_cases hk : (j : ℕ) = k + 1
    · have hr0 : (j.rev : ℕ) = 0 := by omega
      rw [dif_pos hr0, dif_neg h0, dif_pos hk, Fin.rev_zero]
    · have hr0 : (j.rev : ℕ) ≠ 0 := by omega
      have hrk : (j.rev : ℕ) ≠ k + 1 := by omega
      rw [dif_neg hr0, dif_neg hrk, dif_neg h0, dif_neg hk]
      rw [Q3_andGate_comm]
      have h1 : (⟨(j.rev : ℕ) - 1, by omega⟩ : Fin (k + 1)).rev = ⟨(j : ℕ), by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have h2 : (⟨(j.rev : ℕ), by omega⟩ : Fin (k + 1)).rev = ⟨(j : ℕ) - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      rw [h1, h2]

lemma ylaw_andGate_rev (δ : ℝ) :
    ∀ (k : ℕ) (y : Fin (k + 1) → Sym3),
      ylaw δ andGate k (fun j => y j.rev) = ylaw δ andGate k y
  | 0, y => by
    unfold ylaw
    have h0 : (0 : Fin 1).rev = 0 := by decide
    simp [h0]
  | k + 1, y => by
    unfold ylaw
    let e : (Fin (k + 1) → Sym3) ≃ (Fin (k + 1) → Sym3) :=
      Equiv.arrowCongr Fin.revPerm (Equiv.refl Sym3)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : e x = fun j => x j.rev := by
      ext j; simp [e]
    rw [he, ylaw_andGate_rev δ k x, ytrans_andGate_rev]

lemma prob_unk_le_two_half {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (k : ℕ) :
    (∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0) ≤
    2 * ∑ y : Fin (k + 1) → Sym3,
      if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then ylaw δ andGate k y else 0 := by
  have hhalf :
      (∑ y : Fin (k + 1) → Sym3,
        if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j.rev = Sym3.unk) then ylaw δ andGate k y else 0) =
      ∑ y : Fin (k + 1) → Sym3,
        if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then ylaw δ andGate k y else 0 := by
    let e : (Fin (k + 1) → Sym3) ≃ (Fin (k + 1) → Sym3) :=
      Equiv.arrowCongr Fin.revPerm (Equiv.refl Sym3)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : e y = fun j => y j.rev := by ext j; simp [e]
    rw [he, ylaw_andGate_rev]
    simp only [Fin.rev_rev]
  calc (∑ y : Fin (k + 1) → Sym3,
          if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0)
      ≤ (∑ y : Fin (k + 1) → Sym3,
          if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then ylaw δ andGate k y else 0) +
        (∑ y : Fin (k + 1) → Sym3,
          if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j.rev = Sym3.unk) then ylaw δ andGate k y else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          have hy_nn : 0 ≤ ylaw δ andGate k y := ylaw_nonneg h0 h1 andGate k y
          by_cases h : ∃ j, y j = Sym3.unk
          · rw [if_pos h]
            rcases h with ⟨j, hj⟩
            by_cases hle : (j : ℕ) ≤ k / 2
            · have hL : ∃ i : Fin (k + 1), (i : ℕ) ≤ k / 2 ∧ y i = Sym3.unk := ⟨j, hle, hj⟩
              rw [if_pos hL]
              split_ifs <;> linarith
            · have hR : ∃ i : Fin (k + 1), (i : ℕ) ≤ k / 2 ∧ y i.rev = Sym3.unk := by
                refine ⟨j.rev, ?_, by simpa using hj⟩
                have := j.isLt
                simp only [Fin.val_rev]
                omega
              rw [if_pos hR]
              split_ifs <;> linarith
          · rw [if_neg h]
            apply add_nonneg <;> split_ifs <;> linarith
    _ = 2 * ∑ y : Fin (k + 1) → Sym3,
          if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then ylaw δ andGate k y else 0 := by
          rw [hhalf, two_mul]

/-! ### Step 2a: Generic i.i.d. 3-valued Product Measure Helpers -/

noncomputable def coinW (δ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 - 2 * δ
  | ⟨1, _⟩ => δ
  | ⟨2, _⟩ => δ

lemma coinW_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (c : Fin 3) : 0 ≤ coinW δ c := by
  fin_cases c <;> simp [coinW] <;> linarith

lemma coinW_sum (δ : ℝ) : ∑ c : Fin 3, coinW δ c = 1 := by
  rw [Fin.sum_univ_three]
  simp [coinW]
  ring

noncomputable def prodWeight {ι : Type*} [Fintype ι] (δ : ℝ) (ω : ι → Fin 3) : ℝ :=
  ∏ i : ι, coinW δ (ω i)

lemma prodWeight_nonneg {ι : Type*} [Fintype ι] {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (ω : ι → Fin 3) : 0 ≤ prodWeight δ ω :=
  Finset.prod_nonneg fun i _ => coinW_nonneg h0 h1 (ω i)

lemma prodWeight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) :
    ∑ ω : ι → Fin 3, prodWeight δ ω = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => coinW_sum δ

lemma prodWeight_equiv {α β : Type*} [Fintype α] [Fintype β] (δ : ℝ) (e : α ≃ β)
    (ω : β → Fin 3) : prodWeight δ (ω ∘ e) = prodWeight δ ω := by
  unfold prodWeight
  exact Equiv.prod_comp e (fun b => coinW δ (ω b))

lemma prodWeight_sum_split {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (δ : ℝ) (f : (α → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ) :
    (∑ ω : α ⊕ β → Fin 3, prodWeight δ ω * (f (ω ∘ Sum.inl) * g (ω ∘ Sum.inr))) =
    (∑ ω₁ : α → Fin 3, prodWeight δ ω₁ * f ω₁) *
    (∑ ω₂ : β → Fin 3, prodWeight δ ω₂ * g ω₂) := by
  let e : (α ⊕ β → Fin 3) ≃ (α → Fin 3) × (β → Fin 3) := Equiv.sumArrowEquivProdArrow α β (Fin 3)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  have h1 : e.symm (ω₁, ω₂) ∘ Sum.inl = ω₁ := by ext a; rfl
  have h2 : e.symm (ω₁, ω₂) ∘ Sum.inr = ω₂ := by ext b; rfl
  have hw : prodWeight δ (e.symm (ω₁, ω₂)) = prodWeight δ ω₁ * prodWeight δ ω₂ := by
    unfold prodWeight
    rw [Fintype.prod_sum_type]
    rfl
  rw [h1, h2, hw]
  ring

lemma prodWeight_indep_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (S : Finset ι) (f g : (ι → Fin 3) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ i ∉ S, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    (∑ ω : ι → Fin 3, prodWeight δ ω * (f ω * g ω)) =
    (∑ ω : ι → Fin 3, prodWeight δ ω * f ω) *
    (∑ ω : ι → Fin 3, prodWeight δ ω * g ω) := by
  let e : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} ≃ ι := Equiv.sumCompl (fun i => i ∈ S)
  let f' : ({i : ι // i ∈ S} → Fin 3) → ℝ := fun u =>
    f (fun i => if h : i ∈ S then u ⟨i, h⟩ else 0)
  let g' : ({i : ι // i ∉ S} → Fin 3) → ℝ := fun v =>
    g (fun i => if h : i ∈ S then 0 else v ⟨i, h⟩)
  have hconv : ∀ (hfun : (ι → Fin 3) → ℝ),
      (∑ ω : ι → Fin 3, prodWeight δ ω * hfun ω) =
      ∑ ω : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3, prodWeight δ ω * hfun (ω ∘ e.symm) := by
    intro hfun
    let E : ({i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3) ≃ (ι → Fin 3) :=
      Equiv.arrowCongr e (Equiv.refl (Fin 3))
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hE : E ω = ω ∘ e.symm := rfl
    rw [hE]
    congr 1
    have hcomp : (ω ∘ e.symm) ∘ e = ω := by ext x; simp
    rw [← prodWeight_equiv δ e (ω ∘ e.symm), hcomp]
  have hf_eq : ∀ ω : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3,
      f (ω ∘ e.symm) = f' (ω ∘ Sum.inl) := by
    intro ω
    apply hf
    intro i hi
    simp only [Function.comp_apply, e, Equiv.sumCompl_symm_apply_of_pos hi, dif_pos hi]
  have hg_eq : ∀ ω : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3,
      g (ω ∘ e.symm) = g' (ω ∘ Sum.inr) := by
    intro ω
    apply hg
    intro i hi
    simp only [Function.comp_apply, e, Equiv.sumCompl_symm_apply_of_neg hi, dif_neg hi]
  rw [hconv (fun ω => f ω * g ω), hconv f, hconv g]
  simp_rw [hf_eq, hg_eq]
  rw [prodWeight_sum_split]
  have hL : (∑ ω : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3,
      prodWeight δ ω * f' (ω ∘ Sum.inl)) =
      ∑ u : {i : ι // i ∈ S} → Fin 3, prodWeight δ u * f' u := by
    have := prodWeight_sum_split δ f' (fun _ : {i : ι // i ∉ S} → Fin 3 => (1 : ℝ))
    simp only [mul_one, prodWeight_sum] at this
    exact this
  have hR : (∑ ω : {i : ι // i ∈ S} ⊕ {i : ι // i ∉ S} → Fin 3,
      prodWeight δ ω * g' (ω ∘ Sum.inr)) =
      ∑ v : {i : ι // i ∉ S} → Fin 3, prodWeight δ v * g' v := by
    have := prodWeight_sum_split δ (fun _ : {i : ι // i ∈ S} → Fin 3 => (1 : ℝ)) g'
    simp only [one_mul, mul_one, prodWeight_sum] at this
    exact this
  rw [hL, hR]

lemma prodWeight_pushforward_emb {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (δ : ℝ) (emb : α ↪ β) (f : (α → Fin 3) → ℝ) :
    (∑ ω : β → Fin 3, prodWeight δ ω * f (ω ∘ emb)) =
    ∑ σ : α → Fin 3, prodWeight δ σ * f σ := by
  let S : Finset β := Finset.univ.map emb
  let e1 : α ≃ {b : β // b ∈ S} :=
    { toFun := fun a => ⟨emb a, Finset.mem_map_of_mem emb (Finset.mem_univ a)⟩
      invFun := fun b => Classical.choose (Finset.mem_map.mp b.2)
      left_inv := fun a => by
        have h := Classical.choose_spec (Finset.mem_map.mp
          (Finset.mem_map_of_mem emb (Finset.mem_univ a)))
        exact emb.injective h.2
      right_inv := fun b => by
        ext
        exact (Classical.choose_spec (Finset.mem_map.mp b.2)).2 }
  let e : α ⊕ {b : β // b ∉ S} ≃ β :=
    (Equiv.sumCongr e1 (Equiv.refl _)).trans (Equiv.sumCompl (fun b => b ∈ S))
  let E : (α ⊕ {b : β // b ∉ S} → Fin 3) ≃ (β → Fin 3) :=
    Equiv.arrowCongr e (Equiv.refl (Fin 3))
  rw [← Equiv.sum_comp E]
  have hstep : ∀ ω : α ⊕ {b : β // b ∉ S} → Fin 3,
      prodWeight δ (E ω) * f (E ω ∘ emb) =
      prodWeight δ ω * (f (ω ∘ Sum.inl) * 1) := by
    intro ω
    have hE : E ω = ω ∘ e.symm := rfl
    have hcomp : (ω ∘ e.symm) ∘ e = ω := by ext x; simp
    have hw : prodWeight δ (E ω) = prodWeight δ ω := by
      rw [hE, ← prodWeight_equiv δ e (ω ∘ e.symm), hcomp]
    have hemb : E ω ∘ emb = ω ∘ Sum.inl := by
      funext a
      have h1 : e (Sum.inl a) = emb a := rfl
      change ω (e.symm (emb a)) = ω (Sum.inl a)
      rw [← h1, Equiv.symm_apply_apply]
    rw [hw, hemb, mul_one]
  simp_rw [hstep]
  have hsp := prodWeight_sum_split δ f (fun _ : {b : β // b ∉ S} → Fin 3 => (1 : ℝ))
  simp only [mul_one, prodWeight_sum] at hsp
  simpa only [mul_one] using hsp

lemma prodWeight_prob_const {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (E : Finset ι) (v : Fin 3) :
    (∑ ω : ι → Fin 3, if (∀ i ∈ E, ω i = v) then prodWeight δ ω else 0) =
    (coinW δ v) ^ E.card := by
  let e : {i : ι // i ∈ E} ⊕ {i : ι // i ∉ E} ≃ ι := Equiv.sumCompl (fun i => i ∈ E)
  let F : ({i : ι // i ∈ E} → Fin 3) → ℝ := fun u => if (∀ i, u i = v) then 1 else 0
  let G : ({i : ι // i ∉ E} → Fin 3) → ℝ := fun _ => 1
  have hconv :
      (∑ ω : ι → Fin 3, if (∀ i ∈ E, ω i = v) then prodWeight δ ω else 0) =
      ∑ ω : {i : ι // i ∈ E} ⊕ {i : ι // i ∉ E} → Fin 3,
        prodWeight δ ω * (F (ω ∘ Sum.inl) * G (ω ∘ Sum.inr)) := by
    let E' : ({i : ι // i ∈ E} ⊕ {i : ι // i ∉ E} → Fin 3) ≃ (ι → Fin 3) :=
      Equiv.arrowCongr e (Equiv.refl (Fin 3))
    rw [← Equiv.sum_comp E']
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hE' : E' ω = ω ∘ e.symm := rfl
    have hcomp : (ω ∘ e.symm) ∘ e = ω := by ext x; simp
    have hw : prodWeight δ (E' ω) = prodWeight δ ω := by
      rw [hE', ← prodWeight_equiv δ e (ω ∘ e.symm), hcomp]
    have hiff : (∀ i ∈ E, E' ω i = v) ↔ (∀ i : {i : ι // i ∈ E}, (ω ∘ Sum.inl) i = v) := by
      constructor
      · intro h i
        have := h i.1 i.2
        simpa [hE', e, Equiv.sumCompl_symm_apply_of_pos i.2] using this
      · intro h i hi
        have := h ⟨i, hi⟩
        simpa [hE', e, Equiv.sumCompl_symm_apply_of_pos hi] using this
    simp only [F, G, mul_one, hw]
    by_cases hp : ∀ i ∈ E, E' ω i = v
    · rw [if_pos hp, if_pos (hiff.mp hp), mul_one]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h)), mul_zero]
  rw [hconv, prodWeight_sum_split]
  simp only [G, mul_one, prodWeight_sum]
  have huniq :
      (∑ u : {i : ι // i ∈ E} → Fin 3, prodWeight δ u * F u) =
      prodWeight δ (fun _ : {i : ι // i ∈ E} => v) := by
    rw [Finset.sum_eq_single (fun _ : {i : ι // i ∈ E} => v)]
    · simp [F]
    · intro u _ hu
      have hne : ¬ ∀ i, u i = v := fun h => hu (funext h)
      simp only [F]
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [huniq]
  unfold prodWeight
  simp

lemma prodWeight_prob_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (i₀ : ι) (v : Fin 3) :
    (∑ ω : ι → Fin 3, if ω i₀ = v then prodWeight δ ω else 0) = coinW δ v := by
  have h := prodWeight_prob_const δ {i₀} v
  simpa using h

lemma prodWeight_prob_single_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (i₀ : ι) (v : Fin 3) :
    (∑ ω : ι → Fin 3, if ω i₀ ≠ v then prodWeight δ ω else 0) = 1 - coinW δ v := by
  have hsum :
      (∑ ω : ι → Fin 3, if ω i₀ = v then prodWeight δ ω else 0) +
      (∑ ω : ι → Fin 3, if ω i₀ ≠ v then prodWeight δ ω else 0) =
      ∑ ω : ι → Fin 3, prodWeight δ ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω i₀ = v <;> simp [h]
  rw [prodWeight_prob_single_eq, prodWeight_sum] at hsum
  linarith

/-! ### Step 2: Finite Coin-Grid Representation GridCoins and Pushforward to SqCoins -/

def stepCoinY : Fin 3 → Sym3 → Sym3
  | ⟨0, _⟩, a => a
  | ⟨1, _⟩, _ => Sym3.zero
  | ⟨2, _⟩, _ => Sym3.one

lemma sum_stepCoinY_W3 (δ : ℝ) (a y : Sym3) :
    ∑ c : Fin 3, coinW δ c * (if stepCoinY c a = y then 1 else 0) = W3 δ a y := by
  rw [Fin.sum_univ_three]
  cases a <;> cases y <;> simp [coinW, stepCoinY, W3] <;> ring

lemma sum_stepCoinY_Q3 (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Sym3) :
    ∑ p : Fin 3 × Fin 3,
      coinW δ p.1 * coinW δ p.2 * (if gate3 f₂ (stepCoinY p.1 a) (stepCoinY p.2 c) = y then 1 else 0) =
    Q3 δ f₂ a c y := by
  rw [Fintype.sum_prod_type]
  unfold Q3
  have hL : ∀ c₁ c₂ : Fin 3,
      coinW δ c₁ * coinW δ c₂ *
        (if gate3 f₂ (stepCoinY c₁ a) (stepCoinY c₂ c) = y then 1 else 0) =
      ∑ x₁ : Sym3, ∑ x₂ : Sym3,
        (coinW δ c₁ * (if stepCoinY c₁ a = x₁ then 1 else 0)) *
        (coinW δ c₂ * (if stepCoinY c₂ c = x₂ then 1 else 0)) *
        (if gate3 f₂ x₁ x₂ = y then 1 else 0) := by
    intro c₁ c₂
    rw [Finset.sum_eq_single (stepCoinY c₁ a)]
    · rw [Finset.sum_eq_single (stepCoinY c₂ c)]
      · simp
      · intro x₂ _ hx₂; simp [Ne.symm hx₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁ _ hx₁
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      simp [Ne.symm hx₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hL]
  calc ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, ∑ x₁ : Sym3, ∑ x₂ : Sym3,
        (coinW δ c₁ * (if stepCoinY c₁ a = x₁ then 1 else 0)) *
        (coinW δ c₂ * (if stepCoinY c₂ c = x₂ then 1 else 0)) *
        (if gate3 f₂ x₁ x₂ = y then 1 else 0)
      = ∑ x₁ : Sym3, ∑ x₂ : Sym3, ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        (coinW δ c₁ * (if stepCoinY c₁ a = x₁ then 1 else 0)) *
        (coinW δ c₂ * (if stepCoinY c₂ c = x₂ then 1 else 0)) *
        (if gate3 f₂ x₁ x₂ = y then 1 else 0) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext c₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext c₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ x₁ : Sym3, ∑ x₂ : Sym3, W3 δ a x₁ * W3 δ c x₂ * (if gate3 f₂ x₁ x₂ = y then 1 else 0) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          simp_rw [← Finset.sum_mul, ← Finset.sum_mul_sum, sum_stepCoinY_W3]

inductive StepIdx (s : ℕ) : Type
  | leftBnd
  | rightBnd
  | intL (i : Fin s)
  | intR (i : Fin s)
  deriving DecidableEq

def stepIdxEquiv (s : ℕ) : StepIdx s ≃ (Unit ⊕ Unit) ⊕ (Fin s × Bool) where
  toFun
    | StepIdx.leftBnd => Sum.inl (Sum.inl ())
    | StepIdx.rightBnd => Sum.inl (Sum.inr ())
    | StepIdx.intL i => Sum.inr (i, false)
    | StepIdx.intR i => Sum.inr (i, true)
  invFun
    | Sum.inl (Sum.inl ()) => StepIdx.leftBnd
    | Sum.inl (Sum.inr ()) => StepIdx.rightBnd
    | Sum.inr (i, false) => StepIdx.intL i
    | Sum.inr (i, true) => StepIdx.intR i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ((⟨⟩ | ⟨⟩) | ⟨i, b⟩); rfl; rfl; cases b <;> rfl

instance (s : ℕ) : Fintype (StepIdx s) := Fintype.ofEquiv _ (stepIdxEquiv s).symm

abbrev StepCoins (s : ℕ) := StepIdx s → Fin 3

def stepEval (s : ℕ) (c : StepCoins s) (x : Fin (s + 1) → Sym3) : Fin (s + 2) → Sym3 :=
  fun j =>
    if h0 : (j : ℕ) = 0 then stepCoinY (c StepIdx.leftBnd) (x 0)
    else if hs : (j : ℕ) = s + 1 then stepCoinY (c StepIdx.rightBnd) (x (Fin.last s))
    else
      let i : Fin s := ⟨(j : ℕ) - 1, by omega⟩
      gate3 andGate
        (stepCoinY (c (StepIdx.intL i)) (x ⟨(j : ℕ) - 1, by omega⟩))
        (stepCoinY (c (StepIdx.intR i)) (x ⟨(j : ℕ), by omega⟩))

lemma prod_fin_succ_two (s : ℕ) (F : Fin (s + 2) → ℝ) :
    (∏ j : Fin (s + 2), F j) =
    F 0 * F (Fin.last (s + 1)) * ∏ i : Fin s, F ⟨(i : ℕ) + 1, by omega⟩ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have h1 : (Fin.last s).succ = Fin.last (s + 1) := by ext; simp
  have h2 : ∀ i : Fin s, i.castSucc.succ = ⟨(i : ℕ) + 1, by omega⟩ := fun i => by ext; simp
  simp_rw [h1, h2]
  ring

lemma stepEval_pushforward (δ : ℝ) (s : ℕ) (x : Fin (s + 1) → Sym3) (y : Fin (s + 2) → Sym3) :
    (∑ c : StepCoins s, if stepEval s c x = y then prodWeight δ c else 0) =
    ytrans δ andGate s x y := by
  let e : (Fin 3 × Fin 3 × (Fin s → Fin 3 × Fin 3)) ≃ StepCoins s :=
    { toFun := fun ⟨cL, cR, f⟩ idx =>
        match idx with
        | StepIdx.leftBnd => cL
        | StepIdx.rightBnd => cR
        | StepIdx.intL i => (f i).1
        | StepIdx.intR i => (f i).2
      invFun := fun c =>
        (c StepIdx.leftBnd, c StepIdx.rightBnd, fun i => (c (StepIdx.intL i), c (StepIdx.intR i)))
      left_inv := fun ⟨cL, cR, f⟩ => rfl
      right_inv := fun c => by funext idx; cases idx <;> rfl }
  rw [← Equiv.sum_comp e]
  have hprod : ∀ p : Fin 3 × Fin 3 × (Fin s → Fin 3 × Fin 3),
      prodWeight δ (e p) =
      coinW δ p.1 * coinW δ p.2.1 * ∏ i : Fin s, (coinW δ (p.2.2 i).1 * coinW δ (p.2.2 i).2) := by
    rintro ⟨cL, cR, f⟩
    rw [← prodWeight_equiv δ (stepIdxEquiv s).symm]
    unfold prodWeight
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [stepIdxEquiv, e, mul_comm]
  have hite : ∀ p : Fin 3 × Fin 3 × (Fin s → Fin 3 × Fin 3),
      (if stepEval s (e p) x = y then prodWeight δ (e p) else 0) =
      (coinW δ p.1 * (if stepCoinY p.1 (x 0) = y 0 then 1 else 0)) *
      (coinW δ p.2.1 * (if stepCoinY p.2.1 (x (Fin.last s)) = y (Fin.last (s + 1)) then 1 else 0)) *
      ∏ i : Fin s,
        (coinW δ (p.2.2 i).1 * coinW δ (p.2.2 i).2 *
          (if gate3 andGate (stepCoinY (p.2.2 i).1 (x ⟨(i : ℕ), by omega⟩))
              (stepCoinY (p.2.2 i).2 (x ⟨(i : ℕ) + 1, by omega⟩)) = y ⟨(i : ℕ) + 1, by omega⟩
           then 1 else 0)) := by
    intro p
    have hind : (if stepEval s (e p) x = y then (1 : ℝ) else 0) =
        ∏ j : Fin (s + 2), if stepEval s (e p) x j = y j then (1 : ℝ) else 0 := by
      by_cases h : stepEval s (e p) x = y
      · rw [if_pos h]
        symm
        exact Finset.prod_eq_one fun j _ => by rw [if_pos (congrFun h j)]
      · rw [if_neg h]
        have hex : ∃ j : Fin (s + 2), stepEval s (e p) x j ≠ y j := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        rcases hex with ⟨j, hj⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have hsplit := prod_fin_succ_two s (fun j => if stepEval s (e p) x j = y j then (1 : ℝ) else 0)
    have h0 : stepEval s (e p) x 0 = stepCoinY p.1 (x 0) := by simp [stepEval, e]
    have hlast : stepEval s (e p) x (Fin.last (s + 1)) = stepCoinY p.2.1 (x (Fin.last s)) := by
      simp [stepEval, e]
    have hint : ∀ i : Fin s,
        stepEval s (e p) x ⟨(i : ℕ) + 1, by omega⟩ =
        gate3 andGate (stepCoinY (p.2.2 i).1 (x ⟨(i : ℕ), by omega⟩))
          (stepCoinY (p.2.2 i).2 (x ⟨(i : ℕ) + 1, by omega⟩)) := by
      intro i
      have hi : (i : ℕ) ≠ s := Nat.ne_of_lt i.isLt
      simp [stepEval, e, hi]
    have hpm : ∀ a b c d e' f' : ℝ,
        (a * b * c) * (d * e' * f') = (a * d) * (b * e') * (c * f') := fun _ _ _ _ _ _ => by ring
    calc (if stepEval s (e p) x = y then prodWeight δ (e p) else 0)
        = prodWeight δ (e p) * (if stepEval s (e p) x = y then 1 else 0) := by
            split_ifs <;> ring
      _ = (coinW δ p.1 * coinW δ p.2.1 *
            ∏ i : Fin s, (coinW δ (p.2.2 i).1 * coinW δ (p.2.2 i).2)) *
          ((if stepCoinY p.1 (x 0) = y 0 then 1 else 0) *
           (if stepCoinY p.2.1 (x (Fin.last s)) = y (Fin.last (s + 1)) then 1 else 0) *
           ∏ i : Fin s,
            (if gate3 andGate (stepCoinY (p.2.2 i).1 (x ⟨(i : ℕ), by omega⟩))
                (stepCoinY (p.2.2 i).2 (x ⟨(i : ℕ) + 1, by omega⟩)) = y ⟨(i : ℕ) + 1, by omega⟩
             then 1 else 0)) := by
            rw [hprod, hind, hsplit, h0, hlast]
            congr 2
            exact Finset.prod_congr rfl fun i _ => by rw [hint i]
      _ = _ := by
            rw [hpm, ← Finset.prod_mul_distrib]
  simp_rw [hite]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc ∑ cL : Fin 3, ∑ cR : Fin 3, ∑ f : Fin s → Fin 3 × Fin 3,
        (coinW δ cL * (if stepCoinY cL (x 0) = y 0 then 1 else 0)) *
        (coinW δ cR * (if stepCoinY cR (x (Fin.last s)) = y (Fin.last (s + 1)) then 1 else 0)) *
        ∏ i : Fin s,
          (coinW δ (f i).1 * coinW δ (f i).2 *
            (if gate3 andGate (stepCoinY (f i).1 (x ⟨(i : ℕ), by omega⟩))
                (stepCoinY (f i).2 (x ⟨(i : ℕ) + 1, by omega⟩)) = y ⟨(i : ℕ) + 1, by omega⟩
             then 1 else 0))
      = (∑ cL : Fin 3, coinW δ cL * (if stepCoinY cL (x 0) = y 0 then 1 else 0)) *
        (∑ cR : Fin 3, coinW δ cR * (if stepCoinY cR (x (Fin.last s)) = y (Fin.last (s + 1)) then 1 else 0)) *
        (∑ f : Fin s → Fin 3 × Fin 3, ∏ i : Fin s,
          (coinW δ (f i).1 * coinW δ (f i).2 *
            (if gate3 andGate (stepCoinY (f i).1 (x ⟨(i : ℕ), by omega⟩))
                (stepCoinY (f i).2 (x ⟨(i : ℕ) + 1, by omega⟩)) = y ⟨(i : ℕ) + 1, by omega⟩
             then 1 else 0))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_mul_sum]
    _ = W3 δ (x 0) (y 0) * W3 δ (x (Fin.last s)) (y (Fin.last (s + 1))) *
        ∏ i : Fin s, Q3 δ andGate (x ⟨(i : ℕ), by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
          (y ⟨(i : ℕ) + 1, by omega⟩) := by
          let G : Fin s → (Fin 3 × Fin 3) → ℝ := fun i p =>
            coinW δ p.1 * coinW δ p.2 *
              (if gate3 andGate (stepCoinY p.1 (x ⟨(i : ℕ), by omega⟩))
                  (stepCoinY p.2 (x ⟨(i : ℕ) + 1, by omega⟩)) = y ⟨(i : ℕ) + 1, by omega⟩
               then 1 else 0)
          have hG : (∑ f : Fin s → Fin 3 × Fin 3, ∏ i : Fin s, G i (f i)) =
              ∏ i : Fin s, ∑ p : Fin 3 × Fin 3, G i p := (Fintype.prod_sum G).symm
          change (∑ cL : Fin 3, coinW δ cL * (if stepCoinY cL (x 0) = y 0 then 1 else 0)) *
            (∑ cR : Fin 3, coinW δ cR * (if stepCoinY cR (x (Fin.last s)) = y (Fin.last (s + 1)) then 1 else 0)) *
            (∑ f : Fin s → Fin 3 × Fin 3, ∏ i : Fin s, G i (f i)) = _
          rw [hG]
          simp_rw [sum_stepCoinY_W3, G, sum_stepCoinY_Q3]
  unfold ytrans
  rw [prod_fin_succ_two]
  have hy0 : (if h0 : ((0 : Fin (s + 2)) : ℕ) = 0 then W3 δ (x 0) (y 0)
      else if hk : ((0 : Fin (s + 2)) : ℕ) = s + 1 then W3 δ (x (Fin.last s)) (y 0)
      else Q3 δ andGate (x ⟨((0 : Fin (s + 2)) : ℕ) - 1, by omega⟩)
        (x ⟨((0 : Fin (s + 2)) : ℕ), by omega⟩) (y 0)) = W3 δ (x 0) (y 0) := by simp
  have hylast : (if h0 : ((Fin.last (s + 1) : Fin (s + 2)) : ℕ) = 0 then W3 δ (x 0) (y (Fin.last (s + 1)))
      else if hk : ((Fin.last (s + 1) : Fin (s + 2)) : ℕ) = s + 1 then
        W3 δ (x (Fin.last s)) (y (Fin.last (s + 1)))
      else Q3 δ andGate (x ⟨((Fin.last (s + 1) : Fin (s + 2)) : ℕ) - 1, by omega⟩)
        (x ⟨((Fin.last (s + 1) : Fin (s + 2)) : ℕ), by omega⟩) (y (Fin.last (s + 1)))) =
      W3 δ (x (Fin.last s)) (y (Fin.last (s + 1))) := by simp
  rw [hy0, hylast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≠ s := Nat.ne_of_lt i.isLt
  simp [hi]

abbrev GridIdx (k : ℕ) := Σ s : Fin k, StepIdx s.val
abbrev GridCoins (k : ℕ) := GridIdx k → Fin 3

def gridIdxSuccEquiv (k : ℕ) : GridIdx (k + 1) ≃ GridIdx k ⊕ StepIdx k where
  toFun p :=
    Fin.lastCases (motive := fun s => StepIdx s.val → GridIdx k ⊕ StepIdx k)
      (fun idx => Sum.inr idx)
      (fun s' idx => Sum.inl ⟨s', idx⟩)
      p.1 p.2
  invFun
    | Sum.inl ⟨s', idx⟩ => ⟨s'.castSucc, idx⟩
    | Sum.inr idx => ⟨Fin.last k, idx⟩
  left_inv := fun ⟨s, idx⟩ => by
    revert idx
    refine Fin.lastCases (motive := fun s => ∀ idx : StepIdx s.val,
      (match Fin.lastCases (motive := fun s => StepIdx s.val → GridIdx k ⊕ StepIdx k)
        (fun idx => Sum.inr idx) (fun s' idx => Sum.inl ⟨s', idx⟩) s idx with
      | Sum.inl ⟨s', idx⟩ => ⟨s'.castSucc, idx⟩
      | Sum.inr idx => ⟨Fin.last k, idx⟩) = (⟨s, idx⟩ : GridIdx (k + 1))) ?_ ?_ s
    · intro idx; simp
    · intro s' idx; simp
  right_inv := fun x => by
    rcases x with (⟨s', idx⟩ | idx) <;> simp

def evalGridAt (k : ℕ) (ω : GridCoins k) : ∀ (t : ℕ), t ≤ k → Fin (t + 1) → Sym3
  | 0, _ => fun _ => Sym3.unk
  | t + 1, ht =>
      stepEval t (fun idx => ω ⟨⟨t, by omega⟩, idx⟩) (evalGridAt k ω t (by omega))

def evalGrid (k : ℕ) (ω : GridCoins k) : Fin (k + 1) → Sym3 :=
  evalGridAt k ω k le_rfl

lemma evalGridAt_castSucc (k : ℕ) (ω : GridCoins (k + 1)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      evalGridAt (k + 1) ω t (by omega) =
      evalGridAt k (fun p => ω ⟨p.1.castSucc, p.2⟩) t ht
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [evalGridAt]
      rw [evalGridAt_castSucc k ω t (by omega)]
      rfl

lemma evalGrid_pushforward (δ : ℝ) :
    ∀ (k : ℕ) (y : Fin (k + 1) → Sym3),
      (∑ ω : GridCoins k, if evalGrid k ω = y then prodWeight δ ω else 0) =
      ylaw δ andGate k y
  | 0, y => by
      unfold ylaw
      let ω₀ : GridCoins 0 := fun p => Fin.elim0 p.1
      rw [Finset.sum_eq_single ω₀]
      · have hw : prodWeight δ ω₀ = 1 := by
          unfold prodWeight
          exact Finset.prod_eq_one fun p _ => Fin.elim0 p.1
        rw [hw]
        have hiff : evalGrid 0 ω₀ = y ↔ y 0 = Sym3.unk := by
          constructor
          · intro h; rw [← h]; rfl
          · intro h; funext j; fin_cases j; exact h.symm
        by_cases hy : y 0 = Sym3.unk
        · rw [if_pos (hiff.mpr hy), if_pos hy]
        · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy]
      · intro ω _ hω
        exact absurd (funext fun p => Fin.elim0 p.1) hω
      · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, y => by
      unfold ylaw
      let E : (GridCoins k × StepCoins k) ≃ GridCoins (k + 1) :=
        (Equiv.sumArrowEquivProdArrow (GridIdx k) (StepIdx k) (Fin 3)).symm.trans
          (Equiv.arrowCongr (gridIdxSuccEquiv k).symm (Equiv.refl (Fin 3)))
      rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
      have hstep : ∀ (ω' : GridCoins k) (c : StepCoins k),
          prodWeight δ (E (ω', c)) = prodWeight δ ω' * prodWeight δ c := by
        intro ω' c
        rw [← prodWeight_equiv δ (gridIdxSuccEquiv k).symm]
        unfold prodWeight
        rw [Fintype.prod_sum_type]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun _ _ => by simp [E, gridIdxSuccEquiv])
          (Finset.prod_congr rfl fun _ _ => by simp [E, gridIdxSuccEquiv])
      have heval : ∀ (ω' : GridCoins k) (c : StepCoins k),
          evalGrid (k + 1) (E (ω', c)) = stepEval k c (evalGrid k ω') := by
        intro ω' c
        unfold evalGrid
        rw [evalGridAt]
        have h1 : (fun idx : StepIdx k => E (ω', c) ⟨⟨k, by omega⟩, idx⟩) = c := by
          funext idx
          change (Equiv.sumArrowEquivProdArrow _ _ _).symm (ω', c)
            (gridIdxSuccEquiv k ⟨Fin.last k, idx⟩) = c idx
          simp [gridIdxSuccEquiv]
        have h2 : evalGridAt (k + 1) (E (ω', c)) k (by omega) = evalGrid k ω' := by
          rw [evalGridAt_castSucc]
          have h3 : (fun p : GridIdx k => E (ω', c) ⟨p.1.castSucc, p.2⟩) = ω' := by
            funext ⟨s, idx⟩
            change (Equiv.sumArrowEquivProdArrow _ _ _).symm (ω', c)
              (gridIdxSuccEquiv k ⟨s.castSucc, idx⟩) = ω' ⟨s, idx⟩
            simp [gridIdxSuccEquiv]
          rw [h3]; rfl
        rw [h1, h2]
        rfl
      calc (∑ ω' : GridCoins k, ∑ c : StepCoins k,
              (if evalGrid (k + 1) (E (ω', c)) = y then prodWeight δ (E (ω', c)) else 0))
          = ∑ ω' : GridCoins k, prodWeight δ ω' *
              ∑ c : StepCoins k, (if stepEval k c (evalGrid k ω') = y then prodWeight δ c else 0) := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [heval, hstep]
              split_ifs <;> ring
        _ = ∑ ω' : GridCoins k, prodWeight δ ω' * ytrans δ andGate k (evalGrid k ω') y := by
              simp_rw [stepEval_pushforward]
        _ = ∑ ω' : GridCoins k, ∑ x : Fin (k + 1) → Sym3,
              (if evalGrid k ω' = x then prodWeight δ ω' else 0) * ytrans δ andGate k x y := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              rw [Finset.sum_eq_single (evalGrid k ω')]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ x : Fin (k + 1) → Sym3,
              (∑ ω' : GridCoins k, if evalGrid k ω' = x then prodWeight δ ω' else 0) *
                ytrans δ andGate k x y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
        _ = ∑ x : Fin (k + 1) → Sym3, ylaw δ andGate k x * ytrans δ andGate k x y := by
              simp_rw [evalGrid_pushforward δ k]

lemma prob_half_eq_grid (δ : ℝ) (k : ℕ) :
    (∑ y : Fin (k + 1) → Sym3,
      if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then ylaw δ andGate k y else 0) =
    ∑ ω : GridCoins k,
      if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ evalGrid k ω j = Sym3.unk) then prodWeight δ ω else 0 := by
  simp_rw [← evalGrid_pushforward δ k]
  calc (∑ y : Fin (k + 1) → Sym3,
          (if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then
            ∑ ω : GridCoins k, (if evalGrid k ω = y then prodWeight δ ω else 0)
          else 0))
      = ∑ y : Fin (k + 1) → Sym3, ∑ ω : GridCoins k,
          (if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then
            (if evalGrid k ω = y then prodWeight δ ω else 0)
          else 0) := by
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = ∑ ω : GridCoins k, ∑ y : Fin (k + 1) → Sym3,
          (if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ y j = Sym3.unk) then
            (if evalGrid k ω = y then prodWeight δ ω else 0)
          else 0) := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (evalGrid k ω)]
          · simp
          · intro y _ hy; rw [if_neg (Ne.symm hy), ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Step 3: Square Percolation Product Space SqCoins W H and Embedding -/

inductive SqIdx (W H : ℕ) : Type
  | bnd (y : Fin H)
  | east (x : Fin W) (y : Fin H)
  | north (x : Fin (W - 1)) (y : Fin (H - 1))
  deriving DecidableEq

def sqIdxEquiv (W H : ℕ) :
    SqIdx W H ≃ Fin H ⊕ (Fin W × Fin H) ⊕ (Fin (W - 1) × Fin (H - 1)) where
  toFun
    | SqIdx.bnd y => Sum.inl y
    | SqIdx.east x y => Sum.inr (Sum.inl (x, y))
    | SqIdx.north x y => Sum.inr (Sum.inr (x, y))
  invFun
    | Sum.inl y => SqIdx.bnd y
    | Sum.inr (Sum.inl (x, y)) => SqIdx.east x y
    | Sum.inr (Sum.inr (x, y)) => SqIdx.north x y
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (y | ⟨x, y⟩ | ⟨x, y⟩) <;> rfl

instance (W H : ℕ) : Fintype (SqIdx W H) := Fintype.ofEquiv _ (sqIdxEquiv W H).symm

abbrev SqCoins (W H : ℕ) := SqIdx W H → Fin 3

def sqEmb (k W H : ℕ) (hWH : W + H ≤ k) : SqIdx W H ↪ GridIdx k where
  toFun
    | SqIdx.bnd y => ⟨⟨y.val, by omega⟩, StepIdx.leftBnd⟩
    | SqIdx.east x y => ⟨⟨x.val + y.val + 1, by omega⟩, StepIdx.intL ⟨x.val, by dsimp; omega⟩⟩
    | SqIdx.north x y => ⟨⟨x.val + y.val + 2, by omega⟩, StepIdx.intR ⟨x.val, by dsimp; omega⟩⟩
  inj' := by
    intro a b h
    have hs := congrArg (fun p : GridIdx k => p.1.val) h
    have htag := congrArg (fun p : GridIdx k =>
      match p.2 with
      | StepIdx.leftBnd => (0 : ℕ)
      | StepIdx.rightBnd => 1
      | StepIdx.intL _ => 2
      | StepIdx.intR _ => 3) h
    have hidx := congrArg (fun p : GridIdx k =>
      match p.2 with
      | StepIdx.leftBnd => (0 : ℕ)
      | StepIdx.rightBnd => 0
      | StepIdx.intL i => i.val
      | StepIdx.intR i => i.val) h
    cases a with
    | bnd y₁ =>
      cases b with
      | bnd y₂ => congr 1; exact Fin.ext (by simpa using hs)
      | east _ _ => simp at htag
      | north _ _ => simp at htag
    | east x₁ y₁ =>
      cases b with
      | bnd _ => simp at htag
      | east x₂ y₂ =>
        simp at hs hidx
        have hx : x₁ = x₂ := Fin.ext hidx
        have hy : y₁ = y₂ := Fin.ext (by omega)
        rw [hx, hy]
      | north _ _ => simp at htag
    | north x₁ y₁ =>
      cases b with
      | bnd _ => simp at htag
      | east _ _ => simp at htag
      | north x₂ y₂ =>
        simp at hs hidx
        have hx : x₁ = x₂ := Fin.ext hidx
        have hy : y₁ = y₂ := Fin.ext (by omega)
        rw [hx, hy]

/-! ### Step 4: Open Paths, Triggered Crossings, and Discrete IVT Blocking Lemma -/

def eastOpen {W H : ℕ} (sq : SqCoins W H) (x y : ℕ) (hx : x < W) (hy : y < H) : Prop :=
  sq (SqIdx.east ⟨x, hx⟩ ⟨y, hy⟩) ≠ 2

def northOpen {W H : ℕ} (sq : SqCoins W H) (x y : ℕ) (hx : x < W) (hy : y + 1 < H) : Prop :=
  if hx0 : x = 0 then sq (SqIdx.bnd ⟨y + 1, hy⟩) ≠ 2
  else sq (SqIdx.north ⟨x - 1, by omega⟩ ⟨y, by omega⟩) ≠ 2

def isTrigger {W H : ℕ} (sq : SqCoins W H) (y : ℕ) (hy : y < H) : Prop :=
  sq (SqIdx.bnd ⟨y, hy⟩) = 1

inductive ReachFrom {W H : ℕ} (sq : SqCoins W H) (t : ℕ) : ℕ → ℕ → Prop
  | base : ReachFrom sq t 0 t
  | east {x y : ℕ} (h : ReachFrom sq t x y) (hx : x < W) (hy : y < H)
      (he : eastOpen sq x y hx hy) : ReachFrom sq t (x + 1) y
  | north {x y : ℕ} (h : ReachFrom sq t x y) (hx : x < W) (hy : y + 1 < H)
      (hn : northOpen sq x y hx hy) : ReachFrom sq t x (y + 1)

lemma ReachFrom_bounds {W H : ℕ} {sq : SqCoins W H} {t x y : ℕ} (ht : t < H)
    (h : ReachFrom sq t x y) : x ≤ W ∧ t ≤ y ∧ y < H := by
  induction h with
  | base => exact ⟨Nat.zero_le W, le_rfl, ht⟩
  | east _ hx hy _ ih => exact ⟨by omega, ih.2.1, hy⟩
  | north _ hx hy _ ih => exact ⟨by omega, by omega, hy⟩

lemma ReachFrom_x_monotone {W H : ℕ} {sq : SqCoins W H} {t x' y' : ℕ}
    (h : ReachFrom sq t x' y') : ∀ x ≤ x', ∃ y ≤ y', ReachFrom sq t x y := by
  induction h with
  | base =>
      intro x hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact ⟨t, le_rfl, ReachFrom.base⟩
  | @east a b hab hx hy he ih =>
      intro x hle
      by_cases hxa : x = a + 1
      · subst hxa
        exact ⟨b, le_rfl, ReachFrom.east hab hx hy he⟩
      · exact ih x (by omega)
  | @north a b hab hx hy hn ih =>
      intro x hle
      rcases ih x hle with ⟨y, hyb, hreach⟩
      exact ⟨y, by omega, hreach⟩

lemma stepCoinY_zero_of_ne_two (c : Fin 3) (hc : c ≠ 2) :
    stepCoinY c Sym3.zero = Sym3.zero := by
  fin_cases c
  · rfl
  · rfl
  · exact absurd rfl hc

lemma gate3_andGate_zero_left (b : Sym3) : gate3 andGate Sym3.zero b = Sym3.zero := by
  cases b <;> rfl

lemma gate3_andGate_zero_right (a : Sym3) : gate3 andGate a Sym3.zero = Sym3.zero := by
  cases a <;> rfl

lemma stepCoinY_eq_unk {c : Fin 3} {a : Sym3} (h : stepCoinY c a = Sym3.unk) :
    a = Sym3.unk := by
  fin_cases c
  · simpa [stepCoinY] using h
  · simp [stepCoinY] at h
  · simp [stepCoinY] at h

lemma gate3_andGate_eq_unk {a b : Sym3} (h : gate3 andGate a b = Sym3.unk) :
    a = Sym3.unk ∨ b = Sym3.unk := by
  cases a <;> cases b <;> simp [gate3, andGate, boolToSym3] at h ⊢

lemma evalGridAt_zero_of_reach {k W H : ℕ} (hWH : W + H ≤ k) (ω : GridCoins k)
    {t : ℕ} (ht : t < H) (htrig : isTrigger (ω ∘ sqEmb k W H hWH) t ht)
    {x y : ℕ} (h : ReachFrom (ω ∘ sqEmb k W H hWH) t x y) :
    evalGridAt k ω (x + y + 1) (by
      have hb := ReachFrom_bounds ht h; omega) ⟨x, by omega⟩ = Sym3.zero := by
  have hcast : ∀ (n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) (hnm : n = m) (j : ℕ) (hj : j < n + 1),
      evalGridAt k ω n hn ⟨j, hj⟩ = evalGridAt k ω m hm ⟨j, by omega⟩ := by
    intro n m hn hm hnm j hj; subst hnm; rfl
  induction h with
  | base =>
      rw [hcast (0 + t + 1) (t + 1) (by omega) (by omega) (by omega) 0 (by omega)]
      rw [evalGridAt]
      simp only [stepEval, ↓reduceDIte]
      have hc : ω ⟨⟨t, by omega⟩, StepIdx.leftBnd⟩ = 1 := htrig
      rw [hc]
      rfl
  | @east a b hab hx hy he ih =>
      have hb := ReachFrom_bounds ht hab
      rw [hcast (a + 1 + b + 1) ((a + b + 1) + 1) (by omega) (by omega) (by omega) (a + 1) (by omega)]
      rw [evalGridAt]
      simp only [stepEval]
      have hne0 : a + 1 ≠ 0 := by omega
      have hnel : a + 1 ≠ (a + b + 1) + 1 := by omega
      rw [dif_neg hne0, dif_neg hnel]
      have hprev : evalGridAt k ω (a + b + 1) (by omega) ⟨a + 1 - 1, by omega⟩ = Sym3.zero := by
        convert ih using 2
        exact Fin.ext (by simp)
      have hcL : ω ⟨⟨a + b + 1, by omega⟩, StepIdx.intL ⟨a + 1 - 1, by dsimp; omega⟩⟩ ≠ 2 := by
        have h1 : (⟨⟨a + b + 1, by omega⟩, StepIdx.intL ⟨a + 1 - 1, by dsimp; omega⟩⟩ : GridIdx k) =
            sqEmb k W H hWH (SqIdx.east ⟨a, hx⟩ ⟨b, hy⟩) := by
          change (⟨⟨a + b + 1, by omega⟩, StepIdx.intL ⟨a + 1 - 1, by dsimp; omega⟩⟩ : GridIdx k) =
            ⟨⟨a + b + 1, by omega⟩, StepIdx.intL ⟨a, by dsimp; omega⟩⟩
          congr 2
        rw [h1]
        exact he
      rw [hprev, stepCoinY_zero_of_ne_two _ hcL, gate3_andGate_zero_left]
  | @north a b hab hx hy hn ih =>
      have hb := ReachFrom_bounds ht hab
      rw [hcast (a + (b + 1) + 1) ((a + b + 1) + 1) (by omega) (by omega) (by omega) a (by omega)]
      rw [evalGridAt]
      simp only [stepEval]
      by_cases ha0 : a = 0
      · subst ha0
        rw [dif_pos rfl]
        have hprev : evalGridAt k ω (0 + b + 1) (by omega) 0 = Sym3.zero := ih
        have hc : ω ⟨⟨0 + b + 1, by omega⟩, StepIdx.leftBnd⟩ ≠ 2 := by
          have h1 : (⟨⟨0 + b + 1, by omega⟩, StepIdx.leftBnd⟩ : GridIdx k) =
              sqEmb k W H hWH (SqIdx.bnd ⟨b + 1, hy⟩) := by
            change (⟨⟨0 + b + 1, by omega⟩, StepIdx.leftBnd⟩ : GridIdx k) =
              ⟨⟨b + 1, by omega⟩, StepIdx.leftBnd⟩
            have h0 : 0 + b + 1 = b + 1 := by omega
            have haux : ∀ (u v : ℕ) (hu : u < k) (hv : v < k) (huv : u = v),
                (⟨⟨u, hu⟩, StepIdx.leftBnd⟩ : GridIdx k) = ⟨⟨v, hv⟩, StepIdx.leftBnd⟩ := by
              intro u v hu hv huv; subst huv; rfl
            exact haux _ _ _ _ h0
          rw [h1]
          simpa [northOpen] using hn
        rw [hprev, stepCoinY_zero_of_ne_two _ hc]
      · have hnel : a ≠ (a + b + 1) + 1 := by omega
        rw [dif_neg ha0, dif_neg hnel]
        have hprev : evalGridAt k ω (a + b + 1) (by omega) ⟨a, by omega⟩ = Sym3.zero := ih
        have hcR : ω ⟨⟨a + b + 1, by omega⟩, StepIdx.intR ⟨a - 1, by dsimp; omega⟩⟩ ≠ 2 := by
          have h1 : (⟨⟨a + b + 1, by omega⟩, StepIdx.intR ⟨a - 1, by dsimp; omega⟩⟩ : GridIdx k) =
              sqEmb k W H hWH (SqIdx.north ⟨a - 1, by omega⟩ ⟨b, by omega⟩) := by
            change (⟨⟨a + b + 1, by omega⟩, StepIdx.intR ⟨a - 1, by dsimp; omega⟩⟩ : GridIdx k) =
              ⟨⟨a - 1 + b + 2, by omega⟩, StepIdx.intR ⟨a - 1, by dsimp; omega⟩⟩
            have hsum : a + b + 1 = a - 1 + b + 2 := by omega
            have haux : ∀ (u v : ℕ) (hu : u < k) (hv : v < k) (huv : u = v) (i : ℕ) (hiu : i < u) (hiv : i < v),
                (⟨⟨u, hu⟩, StepIdx.intR ⟨i, hiu⟩⟩ : GridIdx k) = ⟨⟨v, hv⟩, StepIdx.intR ⟨i, hiv⟩⟩ := by
              intro u v hu hv huv i hiu hiv; subst huv; rfl
            exact haux _ _ _ _ hsum (a - 1) _ _
          rw [h1]
          simpa [northOpen, ha0] using hn
        rw [hprev, stepCoinY_zero_of_ne_two _ hcR, gate3_andGate_zero_right]

def Fail {W H : ℕ} (m : ℕ) (sq : SqCoins W H) (t : ℕ) : Prop :=
  ¬ ∃ (y₀ : ℕ), t ≤ y₀ ∧ y₀ < m ∧ ∃ (hy₀ : y₀ < H),
      isTrigger sq y₀ hy₀ ∧ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq y₀ W y₁

lemma unk_half_implies_fail {k : ℕ} (_hk : 16 ≤ k) (ω : GridCoins k)
    (hunk : ∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ evalGrid k ω j = Sym3.unk) :
    Fail ((k / 2) / 4) (ω ∘ sqEmb k (k / 2) (k / 2) (by omega)) 0 := by
  classical
  set W := k / 2
  set H := k / 2
  set m := H / 4
  have hWH : W + H ≤ k := by omega
  set sq : SqCoins W H := ω ∘ sqEmb k W H hWH
  intro hcross
  rcases hcross with ⟨y₀, _, hy₀m, hy₀H, htrig, y₁, _, hreachW⟩
  have hex : ∀ x : ℕ, x ≤ W → ∃ y : ℕ, ReachFrom sq y₀ x y := by
    intro x hx
    rcases ReachFrom_x_monotone hreachW x hx with ⟨y, _, hr⟩
    exact ⟨y, hr⟩
  let g : ℕ → ℕ := fun x =>
    if hx : x ≤ W then Nat.find (hex x hx) + 1 else H
  have hg_reach : ∀ x (hx : x ≤ W), ReachFrom sq y₀ x (g x - 1) := by
    intro x hx
    simp only [g, dif_pos hx, Nat.add_sub_cancel]
    exact Nat.find_spec (hex x hx)
  have hg_pos : ∀ x (hx : x ≤ W), 1 ≤ g x := by
    intro x hx
    simp only [g, dif_pos hx]
    omega
  have hg_le_H : ∀ x (hx : x ≤ W), g x ≤ H := by
    intro x hx
    have hb := ReachFrom_bounds hy₀H (hg_reach x hx)
    simp only [g, dif_pos hx] at hb ⊢
    omega
  have hg_mono : ∀ x, x + 1 ≤ W → g x ≤ g (x + 1) := by
    intro x hx
    have hx0 : x ≤ W := by omega
    have hr1 : ReachFrom sq y₀ (x + 1) (Nat.find (hex (x + 1) hx)) :=
      Nat.find_spec (hex (x + 1) hx)
    rcases ReachFrom_x_monotone hr1 x (by omega) with ⟨y, hy_le, hry⟩
    have hmin : Nat.find (hex x hx0) ≤ y := Nat.find_min' (hex x hx0) hry
    simp only [g, dif_pos hx0, dif_pos hx]
    omega
  have hg_zero : ∀ x (hx : x ≤ W),
      evalGridAt k ω (x + g x) (by have := hg_le_H x hx; omega) ⟨x, by have := hg_pos x hx; omega⟩ =
      Sym3.zero := by
    intro x hx
    have hr := hg_reach x hx
    have hpos := hg_pos x hx
    have hz := evalGridAt_zero_of_reach hWH ω hy₀H htrig hr
    have heq : x + (g x - 1) + 1 = x + g x := by omega
    have hcast : ∀ (n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) (hnm : n = m) (j : ℕ) (hj : j < n + 1),
        evalGridAt k ω n hn ⟨j, hj⟩ = evalGridAt k ω m hm ⟨j, by omega⟩ := by
      intro n m hn hm hnm j hj; subst hnm; rfl
    rw [← hcast (x + (g x - 1) + 1) (x + g x) (by have := hg_le_H x hx; omega)
      (by have := hg_le_H x hx; omega) heq x (by omega)]
    exact hz
  have hbelow : ∀ (t : ℕ) (ht : t ≤ k) (j : Fin (t + 1)),
      (j : ℕ) ≤ W → evalGridAt k ω t ht j = Sym3.unk → t - (j : ℕ) < g (j : ℕ) := by
    intro t
    induction t with
    | zero =>
        intro ht j hj _
        have h0 := hg_pos (j : ℕ) hj
        omega
    | succ t ih =>
        intro ht j hj hu
        have hne : t + 1 - (j : ℕ) ≠ g (j : ℕ) := by
          intro heq
          have hj_le : (j : ℕ) ≤ t + 1 := by omega
          have hsum : (j : ℕ) + g (j : ℕ) = t + 1 := by omega
          have hcast : ∀ (n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) (hnm : n = m) (i : ℕ) (hi : i < n + 1),
              evalGridAt k ω n hn ⟨i, hi⟩ = evalGridAt k ω m hm ⟨i, by omega⟩ := by
            intro n m hn hm hnm i hi; subst hnm; rfl
          have hz := hg_zero (j : ℕ) hj
          rw [hcast ((j : ℕ) + g (j : ℕ)) (t + 1) (by omega) ht hsum (j : ℕ) (by omega)] at hz
          have hj_eq : (⟨(j : ℕ), by omega⟩ : Fin (t + 2)) = j := Fin.ext rfl
          rw [hj_eq, hu] at hz
          exact Sym3.noConfusion hz
        rw [evalGridAt] at hu
        simp only [stepEval] at hu
        by_cases hj0 : (j : ℕ) = 0
        · rw [dif_pos hj0] at hu
          have hprev := stepCoinY_eq_unk hu
          have hlt := ih (by omega) 0 (by simp) hprev
          rw [hj0] at hne ⊢
          simp only [Fin.val_zero, Nat.sub_zero] at hlt
          omega
        · by_cases hjt : (j : ℕ) = t + 1
          · have hpos := hg_pos (j : ℕ) hj
            omega
          · rw [dif_neg hj0, dif_neg hjt] at hu
            rcases gate3_andGate_eq_unk hu with hL | hR
            · have hprev := stepCoinY_eq_unk hL
              have hlt := ih (by omega) ⟨(j : ℕ) - 1, by omega⟩ (by dsimp; omega) hprev
              have hgm := hg_mono ((j : ℕ) - 1) (by omega)
              have hsub : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
              rw [hsub] at hgm
              simp only at hlt
              omega
            · have hprev := stepCoinY_eq_unk hR
              have hlt := ih (by omega) ⟨(j : ℕ), by omega⟩ hj hprev
              simp only at hlt
              omega
  rcases hunk with ⟨j, hjW, hju⟩
  have hlt := hbelow k le_rfl j hjW hju
  have hleH := hg_le_H (j : ℕ) hjW
  omega

noncomputable def probFail {W H : ℕ} (δ : ℝ) (m : ℕ) (t : ℕ) : ℝ :=
  open Classical in
  ∑ sq : SqCoins W H, if Fail m sq t then prodWeight δ sq else 0

lemma prob_unk_le_two_fail {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {k : ℕ} (hk : 16 ≤ k) :
    (∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0) ≤
    2 * probFail (W := k / 2) (H := k / 2) δ ((k / 2) / 4) 0 := by
  classical
  unfold probFail
  have hstep1 := prob_unk_le_two_half h0 h1 k
  rw [prob_half_eq_grid] at hstep1
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hWH : k / 2 + k / 2 ≤ k := by omega
  calc (∑ ω : GridCoins k,
          if (∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ evalGrid k ω j = Sym3.unk) then prodWeight δ ω else 0)
      ≤ ∑ ω : GridCoins k,
          prodWeight δ ω * (if Fail ((k / 2) / 4) (ω ∘ sqEmb k (k / 2) (k / 2) hWH) 0 then 1 else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have hnn := prodWeight_nonneg h0 h1 ω
          by_cases h : ∃ j : Fin (k + 1), (j : ℕ) ≤ k / 2 ∧ evalGrid k ω j = Sym3.unk
          · rw [if_pos h, if_pos (unk_half_implies_fail hk ω h), mul_one]
          · rw [if_neg h]
            exact mul_nonneg hnn (by split_ifs <;> norm_num)
    _ = ∑ sq : SqCoins (k / 2) (k / 2),
          prodWeight δ sq * (if Fail ((k / 2) / 4) sq 0 then 1 else 0) :=
          prodWeight_pushforward_emb δ (sqEmb k (k / 2) (k / 2) hWH)
            (fun sq => if Fail ((k / 2) / 4) sq 0 then 1 else 0)
    _ = ∑ sq : SqCoins (k / 2) (k / 2),
          if Fail ((k / 2) / 4) sq 0 then prodWeight δ sq else 0 := by
          refine Finset.sum_congr rfl fun sq _ => by split_ifs <;> ring

/-! ### Step 5: Sharp-Right-Turn Cycle and Discrete Green Winding-Number Lemma -/

abbrev DEdge := ℤ × ℤ × Fin 4

def dirDx : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 0

def dirDy : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -1

def startPt (e : DEdge) : ℤ × ℤ := (e.1, e.2.1)

def stepPt (e : DEdge) : ℤ × ℤ := (e.1 + dirDx e.2.2, e.2.1 + dirDy e.2.2)

def localOut (NE NW SW SE : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => NE && !SE
  | ⟨1, _⟩ => NW && !NE
  | ⟨2, _⟩ => SW && !NW
  | ⟨3, _⟩ => SE && !SW

def localIn (NE NW SW SE : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => NW && !SW
  | ⟨1, _⟩ => SW && !SE
  | ⟨2, _⟩ => SE && !NE
  | ⟨3, _⟩ => NE && !NW

def turnR (dr : Fin 4) : Fin 4 := dr + 3
def turnL (dr : Fin 4) : Fin 4 := dr + 1

def localNext (NE NW SW SE : Bool) (dr : Fin 4) : Fin 4 :=
  if localOut NE NW SW SE (turnR dr) then turnR dr
  else if localOut NE NW SW SE dr then dr
  else turnL dr

def localPrev (NE NW SW SE : Bool) (dr : Fin 4) : Fin 4 :=
  if localIn NE NW SW SE (turnL dr) then turnL dr
  else if localIn NE NW SW SE dr then dr
  else turnR dr

lemma localNext_out : ∀ NE NW SW SE (dr : Fin 4),
    localIn NE NW SW SE dr = true → localOut NE NW SW SE (localNext NE NW SW SE dr) = true := by
  decide

lemma localPrev_in : ∀ NE NW SW SE (dr : Fin 4),
    localOut NE NW SW SE dr = true → localIn NE NW SW SE (localPrev NE NW SW SE dr) = true := by
  decide

lemma localPrev_next : ∀ NE NW SW SE (dr : Fin 4),
    localIn NE NW SW SE dr = true → localPrev NE NW SW SE (localNext NE NW SW SE dr) = dr := by
  decide

lemma localNext_prev : ∀ NE NW SW SE (dr : Fin 4),
    localOut NE NW SW SE dr = true → localNext NE NW SW SE (localPrev NE NW SW SE dr) = dr := by
  decide

def isActive (C : Finset (ℤ × ℤ)) (e : DEdge) : Bool :=
  localOut
    (decide ((e.1, e.2.1) ∈ C))
    (decide ((e.1 - 1, e.2.1) ∈ C))
    (decide ((e.1 - 1, e.2.1 - 1) ∈ C))
    (decide ((e.1, e.2.1 - 1) ∈ C))
    e.2.2

lemma isActive_back (C : Finset (ℤ × ℤ)) (u v : ℤ) (dr : Fin 4) :
    isActive C (u - dirDx dr, v - dirDy dr, dr) =
    localIn
      (decide ((u, v) ∈ C))
      (decide ((u - 1, v) ∈ C))
      (decide ((u - 1, v - 1) ∈ C))
      (decide ((u, v - 1) ∈ C))
      dr := by
  fin_cases dr <;>
    simp [isActive, localOut, localIn, dirDx, dirDy]

lemma isActive_eq_localIn (C : Finset (ℤ × ℤ)) (e : DEdge) :
    isActive C e =
    localIn
      (decide (((stepPt e).1, (stepPt e).2) ∈ C))
      (decide (((stepPt e).1 - 1, (stepPt e).2) ∈ C))
      (decide (((stepPt e).1 - 1, (stepPt e).2 - 1) ∈ C))
      (decide (((stepPt e).1, (stepPt e).2 - 1) ∈ C))
      e.2.2 := by
  rcases e with ⟨a, b, dr⟩
  have h1 : (a, b, dr) = ((stepPt (a, b, dr)).1 - dirDx dr, (stepPt (a, b, dr)).2 - dirDy dr, dr) := by
    simp [stepPt]
  conv_lhs => rw [h1]
  exact isActive_back C (stepPt (a, b, dr)).1 (stepPt (a, b, dr)).2 dr

def nextEdge (C : Finset (ℤ × ℤ)) (e : DEdge) : DEdge :=
  let p := stepPt e
  (p.1, p.2, localNext
    (decide ((p.1, p.2) ∈ C))
    (decide ((p.1 - 1, p.2) ∈ C))
    (decide ((p.1 - 1, p.2 - 1) ∈ C))
    (decide ((p.1, p.2 - 1) ∈ C))
    e.2.2)

def prevEdge (C : Finset (ℤ × ℤ)) (e : DEdge) : DEdge :=
  let u := e.1
  let v := e.2.1
  let dr' := localPrev
    (decide ((u, v) ∈ C))
    (decide ((u - 1, v) ∈ C))
    (decide ((u - 1, v - 1) ∈ C))
    (decide ((u, v - 1) ∈ C))
    e.2.2
  (u - dirDx dr', v - dirDy dr', dr')

lemma startPt_nextEdge (C : Finset (ℤ × ℤ)) (e : DEdge) :
    startPt (nextEdge C e) = stepPt e := rfl

lemma isActive_nextEdge (C : Finset (ℤ × ℤ)) {e : DEdge} (he : isActive C e = true) :
    isActive C (nextEdge C e) = true := by
  rw [isActive_eq_localIn] at he
  exact localNext_out _ _ _ _ _ he

lemma prevEdge_nextEdge (C : Finset (ℤ × ℤ)) {e : DEdge} (he : isActive C e = true) :
    prevEdge C (nextEdge C e) = e := by
  rw [isActive_eq_localIn] at he
  have hdir := localPrev_next _ _ _ _ _ he
  rcases e with ⟨a, b, dr⟩
  unfold prevEdge nextEdge
  dsimp only
  rw [hdir]
  simp [stepPt]

lemma nextEdge_inj_on_active (C : Finset (ℤ × ℤ)) {e₁ e₂ : DEdge}
    (h₁ : isActive C e₁ = true) (h₂ : isActive C e₂ = true)
    (heq : nextEdge C e₁ = nextEdge C e₂) : e₁ = e₂ := by
  rw [← prevEdge_nextEdge C h₁, ← prevEdge_nextEdge C h₂, heq]

def actFinset (C : Finset (ℤ × ℤ)) : Finset DEdge :=
  (C.biUnion fun p =>
    {(p.1, p.2, (0 : Fin 4)), (p.1 + 1, p.2, (1 : Fin 4)),
     (p.1 + 1, p.2 + 1, (2 : Fin 4)), (p.1, p.2 + 1, (3 : Fin 4))}).filter
    (fun e => isActive C e = true)

lemma mem_actFinset_iff (C : Finset (ℤ × ℤ)) (e : DEdge) :
    e ∈ actFinset C ↔ isActive C e = true := by
  simp only [actFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, and_iff_right_iff_imp]
  intro ha
  rcases e with ⟨a, b, dr⟩
  fin_cases dr
  · simp [isActive, localOut] at ha
    exact ⟨(a, b), ha.1, Or.inl rfl⟩
  · simp [isActive, localOut] at ha
    exact ⟨(a - 1, b), ha.1, Or.inr (Or.inl (by simp))⟩
  · simp [isActive, localOut] at ha
    exact ⟨(a - 1, b - 1), ha.1, Or.inr (Or.inr (Or.inl (by simp)))⟩
  · simp [isActive, localOut] at ha
    exact ⟨(a, b - 1), ha.1, Or.inr (Or.inr (Or.inr (by simp)))⟩

lemma card_actFinset_le (C : Finset (ℤ × ℤ)) : (actFinset C).card ≤ 4 * C.card := by
  unfold actFinset
  calc ((C.biUnion fun p =>
          {(p.1, p.2, (0 : Fin 4)), (p.1 + 1, p.2, (1 : Fin 4)),
           (p.1 + 1, p.2 + 1, (2 : Fin 4)), (p.1, p.2 + 1, (3 : Fin 4))}).filter
          (fun e => isActive C e = true)).card
      ≤ (C.biUnion fun p =>
          {(p.1, p.2, (0 : Fin 4)), (p.1 + 1, p.2, (1 : Fin 4)),
           (p.1 + 1, p.2 + 1, (2 : Fin 4)), (p.1, p.2 + 1, (3 : Fin 4))}).card :=
          Finset.card_filter_le _ _
    _ ≤ ∑ p ∈ C, ({(p.1, p.2, (0 : Fin 4)), (p.1 + 1, p.2, (1 : Fin 4)),
          (p.1 + 1, p.2 + 1, (2 : Fin 4)), (p.1, p.2 + 1, (3 : Fin 4))} : Finset DEdge).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, 4 := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    _ = 4 * C.card := by simp [mul_comm]

lemma iterate_isActive (C : Finset (ℤ × ℤ)) {e₀ : DEdge} (h₀ : isActive C e₀ = true) :
    ∀ n : ℕ, isActive C ((nextEdge C)^[n] e₀) = true
  | 0 => h₀
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact isActive_nextEdge C (iterate_isActive C h₀ n)

lemma iterate_cancel (C : Finset (ℤ × ℤ)) {e₁ e₂ : DEdge}
    (h₁ : isActive C e₁ = true) (h₂ : isActive C e₂ = true) :
    ∀ n : ℕ, (nextEdge C)^[n] e₁ = (nextEdge C)^[n] e₂ → e₁ = e₂
  | 0, h => h
  | n + 1, h => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact iterate_cancel C h₁ h₂ n
        (nextEdge_inj_on_active C (iterate_isActive C h₁ n) (iterate_isActive C h₂ n) h)

lemma exists_cycle_period (C : Finset (ℤ × ℤ)) {e₀ : DEdge} (h₀ : isActive C e₀ = true) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ (actFinset C).card ∧
      (nextEdge C)^[L] e₀ = e₀ ∧
      ∀ i j : ℕ, i < L → j < L → (nextEdge C)^[i] e₀ = (nextEdge C)^[j] e₀ → i = j := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ n ≤ (actFinset C).card ∧ (nextEdge C)^[n] e₀ = e₀ := by
    let f : Fin ((actFinset C).card + 1) → {e : DEdge // e ∈ actFinset C} :=
      fun i => ⟨(nextEdge C)^[i.val] e₀, (mem_actFinset_iff C _).mpr (iterate_isActive C h₀ i.val)⟩
    have hlt : Fintype.card {e : DEdge // e ∈ actFinset C} <
        Fintype.card (Fin ((actFinset C).card + 1)) := by
      simp [Fintype.card_coe]
    rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij, hfeq⟩
    have hval : (nextEdge C)^[i.val] e₀ = (nextEdge C)^[j.val] e₀ := congrArg Subtype.val hfeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hltij | hltji
    · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      rw [← hadd, Function.iterate_add_apply] at hval
      exact (iterate_cancel C h₀ (iterate_isActive C h₀ (j.val - i.val)) i.val hval).symm
    · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
      have hadd : j.val + (i.val - j.val) = i.val := by omega
      rw [← hadd, Function.iterate_add_apply] at hval
      exact iterate_cancel C (iterate_isActive C h₀ (i.val - j.val)) h₀ j.val hval
  classical
  let L := Nat.find hex
  have hL := Nat.find_spec hex
  refine ⟨L, hL.1, hL.2.1, hL.2.2, ?_⟩
  intro i j hi hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd : i + (j - i) = j := by omega
    rw [← hadd, Function.iterate_add_apply] at heq
    have hper := (iterate_cancel C h₀ (iterate_isActive C h₀ (j - i)) i heq).symm
    have hmin := Nat.find_min hex (show j - i < L by omega)
    exact hmin ⟨by omega, by omega, hper⟩
  · have hadd : j + (i - j) = i := by omega
    rw [← hadd, Function.iterate_add_apply] at heq
    have hper := iterate_cancel C (iterate_isActive C h₀ (i - j)) h₀ j heq
    have hmin := Nat.find_min hex (show i - j < L by omega)
    exact hmin ⟨by omega, by omega, hper⟩

def orbitList (C : Finset (ℤ × ℤ)) (e₀ : DEdge) (L : ℕ) : List DEdge :=
  List.ofFn (fun i : Fin L => (nextEdge C)^[i.val] e₀)

def orbitFinset (C : Finset (ℤ × ℤ)) (e₀ : DEdge) (L : ℕ) : Finset DEdge :=
  (Finset.univ : Finset (Fin L)).image (fun i => (nextEdge C)^[i.val] e₀)

lemma orbit_mem_iff (C : Finset (ℤ × ℤ)) (e₀ : DEdge) (L : ℕ) (e : DEdge) :
    e ∈ orbitFinset C e₀ L ↔ ∃ i : Fin L, (nextEdge C)^[i.val] e₀ = e := by
  simp [orbitFinset]

lemma orbitList_nodup (C : Finset (ℤ × ℤ)) (e₀ : DEdge) (L : ℕ)
    (hinj : ∀ i j : ℕ, i < L → j < L → (nextEdge C)^[i] e₀ = (nextEdge C)^[j] e₀ → i = j) :
    (orbitList C e₀ L).Nodup := by
  unfold orbitList
  rw [List.nodup_ofFn]
  intro i j h
  exact Fin.ext (hinj i.val j.val i.isLt j.isLt h)

lemma orbitFinset_card (C : Finset (ℤ × ℤ)) (e₀ : DEdge) (L : ℕ)
    (hinj : ∀ i j : ℕ, i < L → j < L → (nextEdge C)^[i] e₀ = (nextEdge C)^[j] e₀ → i = j) :
    (orbitFinset C e₀ L).card = L := by
  unfold orbitFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h; exact Fin.ext (hinj i.val j.val i.isLt j.isLt h)

lemma orbit_sum_telescope (C : Finset (ℤ × ℤ)) {e₀ : DEdge} (h₀ : isActive C e₀ = true)
    {L : ℕ} (hL1 : 1 ≤ L) (hper : (nextEdge C)^[L] e₀ = e₀)
    (φ : ℤ × ℤ → ℤ) :
    ∑ e ∈ orbitFinset C e₀ L, (φ (stepPt e) - φ (startPt e)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun e _ => nextEdge C e) ?_ ?_ ?_ ?_
  · intro e he
    rw [orbit_mem_iff] at he ⊢
    rcases he with ⟨i, rfl⟩
    by_cases hlt : i.val + 1 < L
    · refine ⟨⟨i.val + 1, hlt⟩, ?_⟩
      exact Function.iterate_succ_apply' (nextEdge C) i.val e₀
    · have heq : i.val + 1 = L := by omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      change e₀ = nextEdge C ((nextEdge C)^[i.val] e₀)
      rw [← Function.iterate_succ_apply' (nextEdge C) i.val e₀]
      have hsucc : i.val.succ = L := by omega
      rw [hsucc, hper]
  · intro e₁ he₁ e₂ he₂ heq
    rw [orbit_mem_iff] at he₁ he₂
    rcases he₁ with ⟨i₁, rfl⟩
    rcases he₂ with ⟨i₂, rfl⟩
    exact nextEdge_inj_on_active C (iterate_isActive C h₀ i₁.val) (iterate_isActive C h₀ i₂.val) heq
  · intro e he
    rw [orbit_mem_iff] at he
    rcases he with ⟨i, rfl⟩
    by_cases hi0 : i.val = 0
    · refine ⟨(nextEdge C)^[L - 1] e₀, ?_, ?_⟩
      · rw [orbit_mem_iff]; exact ⟨⟨L - 1, by omega⟩, rfl⟩
      · rw [← Function.iterate_succ_apply' (nextEdge C) (L - 1) e₀]
        have hsucc : (L - 1).succ = L := by omega
        rw [hsucc, hper, hi0]
        rfl
    · refine ⟨(nextEdge C)^[i.val - 1] e₀, ?_, ?_⟩
      · rw [orbit_mem_iff]; exact ⟨⟨i.val - 1, by omega⟩, rfl⟩
      · rw [← Function.iterate_succ_apply' (nextEdge C) (i.val - 1) e₀]
        have hsucc : (i.val - 1).succ = i.val := by omega
        rw [hsucc]
  · intro e _
    rw [startPt_nextEdge]

def windTerm (x y : ℤ) (e : DEdge) : ℤ :=
  (if e.2.2 = 1 ∧ e.2.1 = y ∧ x < e.1 then (1 : ℤ) else 0) -
  (if e.2.2 = 3 ∧ e.2.1 = y + 1 ∧ x < e.1 then (1 : ℤ) else 0)

def wind (S : Finset DEdge) (x y : ℤ) : ℤ :=
  ∑ e ∈ S, windTerm x y e

lemma wind_horiz (S : Finset DEdge) (x y : ℤ) :
    wind S x y - wind S (x + 1) y =
    (if (x + 1, y, (1 : Fin 4)) ∈ S then (1 : ℤ) else 0) -
    (if (x + 1, y + 1, (3 : Fin 4)) ∈ S then (1 : ℤ) else 0) := by
  unfold wind
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ e : DEdge, windTerm x y e - windTerm (x + 1) y e =
      (if e = (x + 1, y, (1 : Fin 4)) then (1 : ℤ) else 0) -
      (if e = (x + 1, y + 1, (3 : Fin 4)) then (1 : ℤ) else 0) := by
    rintro ⟨a, b, dr⟩
    unfold windTerm
    fin_cases dr <;> simp <;> split_ifs <;> omega
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

lemma wind_vert (C : Finset (ℤ × ℤ)) {e₀ : DEdge} (h₀ : isActive C e₀ = true)
    {L : ℕ} (hL1 : 1 ≤ L) (hper : (nextEdge C)^[L] e₀ = e₀) (x y : ℤ) :
    wind (orbitFinset C e₀ L) x y - wind (orbitFinset C e₀ L) x (y + 1) =
    (if (x + 1, y + 1, (2 : Fin 4)) ∈ orbitFinset C e₀ L then (1 : ℤ) else 0) -
    (if (x, y + 1, (0 : Fin 4)) ∈ orbitFinset C e₀ L then (1 : ℤ) else 0) := by
  let S := orbitFinset C e₀ L
  let φ : ℤ × ℤ → ℤ := fun p => if x < p.1 ∧ p.2 = y + 1 then 1 else 0
  have htel : ∑ e ∈ S, (φ (stepPt e) - φ (startPt e)) = 0 :=
    orbit_sum_telescope C h₀ hL1 hper φ
  have hpt : ∀ e : DEdge, φ (stepPt e) - φ (startPt e) =
      (windTerm x y e - windTerm x (y + 1) e) +
      ((if e = (x, y + 1, (0 : Fin 4)) then (1 : ℤ) else 0) -
       (if e = (x + 1, y + 1, (2 : Fin 4)) then (1 : ℤ) else 0)) := by
    rintro ⟨a, b, dr⟩
    fin_cases dr <;> simp [φ, stepPt, startPt, windTerm, dirDx, dirDy] <;> split_ifs <;> omega
  simp_rw [hpt] at htel
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at htel
  change (wind S x y - wind S x (y + 1)) +
    ((if (x, y + 1, (0 : Fin 4)) ∈ S then (1 : ℤ) else 0) -
     (if (x + 1, y + 1, (2 : Fin 4)) ∈ S then (1 : ℤ) else 0)) = 0 at htel
  linarith

lemma orbit_dir_counts (C : Finset (ℤ × ℤ)) {e₀ : DEdge} (h₀ : isActive C e₀ = true)
    {L : ℕ} (hL1 : 1 ≤ L) (hper : (nextEdge C)^[L] e₀ = e₀)
    (hinj : ∀ i j : ℕ, i < L → j < L → (nextEdge C)^[i] e₀ = (nextEdge C)^[j] e₀ → i = j) :
    let S := orbitFinset C e₀ L
    (S.filter (fun e => e.2.2 = 0)).card = (S.filter (fun e => e.2.2 = 2)).card ∧
    (S.filter (fun e => e.2.2 = 1)).card = (S.filter (fun e => e.2.2 = 3)).card ∧
    L = 2 * ((S.filter (fun e => e.2.2 = 1)).card + (S.filter (fun e => e.2.2 = 2)).card) := by
  intro S
  have hX := orbit_sum_telescope C h₀ hL1 hper (fun p => p.1)
  have hY := orbit_sum_telescope C h₀ hL1 hper (fun p => p.2)
  have hXpt : ∀ e : DEdge, (stepPt e).1 - (startPt e).1 =
      (if e.2.2 = 0 then (1 : ℤ) else 0) - (if e.2.2 = 2 then (1 : ℤ) else 0) := by
    rintro ⟨a, b, dr⟩
    unfold stepPt startPt
    fin_cases dr <;> simp [dirDx]
  have hYpt : ∀ e : DEdge, (stepPt e).2 - (startPt e).2 =
      (if e.2.2 = 1 then (1 : ℤ) else 0) - (if e.2.2 = 3 then (1 : ℤ) else 0) := by
    rintro ⟨a, b, dr⟩
    unfold stepPt startPt
    fin_cases dr <;> simp [dirDy]
  simp_rw [hXpt] at hX
  simp_rw [hYpt] at hY
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_zero] at hX hY
  have h02 : (S.filter (fun e => e.2.2 = 0)).card = (S.filter (fun e => e.2.2 = 2)).card := by
    exact_mod_cast hX
  have h13 : (S.filter (fun e => e.2.2 = 1)).card = (S.filter (fun e => e.2.2 = 3)).card := by
    exact_mod_cast hY
  have htot : S.card = (S.filter (fun e => e.2.2 = 0)).card +
      (S.filter (fun e => e.2.2 = 1)).card +
      (S.filter (fun e => e.2.2 = 2)).card +
      (S.filter (fun e => e.2.2 = 3)).card := by
    have hsum : (∑ e ∈ S, (1 : ℕ)) =
        ∑ e ∈ S, ((if e.2.2 = 0 then 1 else 0) + (if e.2.2 = 1 then 1 else 0) +
          (if e.2.2 = 2 then 1 else 0) + (if e.2.2 = 3 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun ⟨a, b, dr⟩ _ => ?_
      fin_cases dr <;> simp
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole] at hsum
    simpa only [Nat.cast_id] using hsum
  have hScard : S.card = L := orbitFinset_card C e₀ L hinj
  refine ⟨h02, h13, by omega⟩

/-! ### Step 5b & Step 6: Walks, Closed Dual Edges, and Case A / Case B Union Bounds -/

def walkEdges : ℤ → ℤ → List (Fin 4) → List DEdge
  | _, _, [] => []
  | a, b, d :: ds => (a, b, d) :: walkEdges (a + dirDx d) (b + dirDy d) ds

def walkEnd : ℤ → ℤ → List (Fin 4) → ℤ × ℤ
  | a, b, [] => (a, b)
  | a, b, d :: ds => walkEnd (a + dirDx d) (b + dirDy d) ds

lemma orbit_eq_walkEdges (C : Finset (ℤ × ℤ)) :
    ∀ (n : ℕ) (e₀ : DEdge),
      List.ofFn (fun i : Fin n => (nextEdge C)^[i.val] e₀) =
      walkEdges e₀.1 e₀.2.1 (List.ofFn (fun i : Fin n => ((nextEdge C)^[i.val] e₀).2.2))
  | 0, _ => rfl
  | n + 1, e₀ => by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ,
        Function.iterate_succ_apply, walkEdges]
      congr 1
      have hstart : (nextEdge C e₀).1 = e₀.1 + dirDx e₀.2.2 ∧
          (nextEdge C e₀).2.1 = e₀.2.1 + dirDy e₀.2.2 := ⟨rfl, rfl⟩
      rw [← hstart.1, ← hstart.2]
      exact orbit_eq_walkEdges C n (nextEdge C e₀)

lemma walkEnd_orbit (C : Finset (ℤ × ℤ)) :
    ∀ (n : ℕ) (e₀ : DEdge),
      walkEnd e₀.1 e₀.2.1 (List.ofFn (fun i : Fin n => ((nextEdge C)^[i.val] e₀).2.2)) =
      startPt ((nextEdge C)^[n] e₀)
  | 0, e₀ => rfl
  | n + 1, e₀ => by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ,
        Function.iterate_succ_apply, walkEnd]
      have hstart : (nextEdge C e₀).1 = e₀.1 + dirDx e₀.2.2 ∧
          (nextEdge C e₀).2.1 = e₀.2.1 + dirDy e₀.2.2 := ⟨rfl, rfl⟩
      rw [← hstart.1, ← hstart.2]
      exact walkEnd_orbit C n (nextEdge C e₀)

lemma walkEnd_counts : ∀ (dirs : List (Fin 4)) (a₀ b₀ : ℤ),
    (walkEnd a₀ b₀ dirs).1 - a₀ = (dirs.count (0 : Fin 4) : ℤ) - (dirs.count (2 : Fin 4) : ℤ) ∧
    (walkEnd a₀ b₀ dirs).2 - b₀ = (dirs.count (1 : Fin 4) : ℤ) - (dirs.count (3 : Fin 4) : ℤ)
  | [], a₀, b₀ => by simp [walkEnd]
  | d :: ds, a₀, b₀ => by
      have ih := walkEnd_counts ds (a₀ + dirDx d) (b₀ + dirDy d)
      simp only [walkEnd]
      fin_cases d <;> simp [dirDx, dirDy] at ih ⊢ <;> omega

lemma walkEdges_map_dir : ∀ (dirs : List (Fin 4)) (a₀ b₀ : ℤ),
    (walkEdges a₀ b₀ dirs).map (fun e => e.2.2) = dirs
  | [], _, _ => rfl
  | d :: ds, a₀, b₀ => by simp [walkEdges, walkEdges_map_dir ds]

lemma walkEdges_length (a₀ b₀ : ℤ) (dirs : List (Fin 4)) :
    (walkEdges a₀ b₀ dirs).length = dirs.length := by
  have := congrArg List.length (walkEdges_map_dir dirs a₀ b₀)
  simpa using this

def sqIdxOfEdge (W H : ℕ) (e : DEdge) : Option (SqIdx W H) :=
  if e.2.2 = 1 then
    if h : 1 ≤ e.1 ∧ e.1 ≤ (W : ℤ) ∧ 0 ≤ e.2.1 ∧ e.2.1 < (H : ℤ) then
      some (SqIdx.east ⟨(e.1 - 1).toNat, by omega⟩ ⟨e.2.1.toNat, by omega⟩)
    else none
  else if e.2.2 = 2 then
    if h : 1 ≤ e.1 ∧ e.1 ≤ (W : ℤ) ∧ 1 ≤ e.2.1 ∧ e.2.1 < (H : ℤ) then
      if ha1 : e.1 = 1 then some (SqIdx.bnd ⟨e.2.1.toNat, by omega⟩)
      else some (SqIdx.north ⟨(e.1 - 2).toNat, by omega⟩ ⟨(e.2.1 - 1).toNat, by omega⟩)
    else none
  else none

def edgeOfSqIdx {W H : ℕ} : SqIdx W H → DEdge
  | SqIdx.east x y => ((x.val : ℤ) + 1, (y.val : ℤ), (1 : Fin 4))
  | SqIdx.bnd y => (1, (y.val : ℤ), (2 : Fin 4))
  | SqIdx.north x y => ((x.val : ℤ) + 2, (y.val : ℤ) + 1, (2 : Fin 4))

lemma sqIdxOfEdge_eq_some_inv {W H : ℕ} {e : DEdge} {idx : SqIdx W H}
    (h : sqIdxOfEdge W H e = some idx) : e = edgeOfSqIdx idx := by
  rcases e with ⟨a, b, dr⟩
  unfold sqIdxOfEdge at h
  dsimp only at h
  split_ifs at h with h1 hb1 h2 hb2 ha1
  · injection h with h'
    rw [← h']
    exact Prod.ext (by dsimp [edgeOfSqIdx]; omega) (Prod.ext (by dsimp [edgeOfSqIdx]; omega) h1)
  · injection h with h'
    rw [← h']
    exact Prod.ext (by dsimp [edgeOfSqIdx]; omega) (Prod.ext (by dsimp [edgeOfSqIdx]; omega) h2)
  · injection h with h'
    rw [← h']
    exact Prod.ext (by dsimp [edgeOfSqIdx]; omega) (Prod.ext (by dsimp [edgeOfSqIdx]; omega) h2)

lemma sqIdxOfEdge_inj {W H : ℕ} {e₁ e₂ : DEdge} {idx : SqIdx W H}
    (h₁ : sqIdxOfEdge W H e₁ = some idx) (h₂ : sqIdxOfEdge W H e₂ = some idx) :
    e₁ = e₂ := by
  rw [sqIdxOfEdge_eq_some_inv h₁, sqIdxOfEdge_eq_some_inv h₂]

def closedSetOfWalk (W H : ℕ) (edges : List DEdge) : Finset (SqIdx W H) :=
  (edges.filterMap (sqIdxOfEdge W H)).toFinset

lemma filterMap_nodup_of_inj {α β : Type*} (f : α → Option β)
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ l : List α, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
      cases hf : f a with
      | none =>
          simp only [List.filterMap_cons, hf]
          exact filterMap_nodup_of_inj f hinj l hnd'
      | some b =>
          simp only [List.filterMap_cons, hf, List.nodup_cons]
          refine ⟨?_, filterMap_nodup_of_inj f hinj l hnd'⟩
          intro hmem
          rcases List.mem_filterMap.mp hmem with ⟨a', ha', hf'⟩
          have heq := hinj a a' b hf hf'
          exact ha (heq ▸ ha')

lemma filterMap_length_eq_count {α β : Type*} (f : α → Option β) (p : α → Bool)
    (hmatch : ∀ a, p a = true ↔ (f a).isSome = true) :
    ∀ l : List α, (l.filterMap f).length = (l.filter p).length
  | [] => rfl
  | a :: l => by
      have ih := filterMap_length_eq_count f p hmatch l
      cases hf : f a with
      | none =>
          have hp : p a = false := by
            cases hpa : p a
            · rfl
            · have := (hmatch a).mp hpa; simp [hf] at this
          simp [hf, hp, ih]
      | some b =>
          have hp : p a = true := (hmatch a).mpr (by simp [hf])
          simp [hf, hp, ih]

lemma count_nw_eq_filter_length :
    ∀ (dirs : List (Fin 4)) (a₀ b₀ : ℤ),
      ((walkEdges a₀ b₀ dirs).filter (fun e => decide (e.2.2 = 1 ∨ e.2.2 = 2))).length =
      dirs.count (1 : Fin 4) + dirs.count (2 : Fin 4)
  | [], _, _ => rfl
  | d :: ds, a₀, b₀ => by
      have ih := count_nw_eq_filter_length ds (a₀ + dirDx d) (b₀ + dirDy d)
      unfold walkEdges
      rw [List.filter_cons, List.count_cons, List.count_cons]
      by_cases h1 : d = 1
      · subst h1
        have hne : ((1 : Fin 4) == (2 : Fin 4)) = false := by decide
        have hdt : decide ((1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2) = true := by decide
        rw [if_pos hdt, List.length_cons, ih]
        simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, Nat.add_zero]
        omega
      · by_cases h2 : d = 2
        · subst h2
          have hne : ((2 : Fin 4) == (1 : Fin 4)) = false := by decide
          have hdt : decide ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2) = true := by decide
          rw [if_pos hdt, List.length_cons, ih]
          simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, Nat.add_zero]
          omega
        · have h1b : (d == (1 : Fin 4)) = false := beq_false_of_ne h1
          have h2b : (d == (2 : Fin 4)) = false := beq_false_of_ne h2
          have hdf : decide (d = 1 ∨ d = 2) = false := by
            simp [h1, h2]
          rw [if_neg (by rw [hdf]; decide), ih, h1b, h2b]
          simp

lemma card_closedSetOfWalk {W H : ℕ} (a₀ b₀ : ℤ) (dirs : List (Fin 4))
    (hnd : (walkEdges a₀ b₀ dirs).Nodup)
    (hsome : ∀ e ∈ walkEdges a₀ b₀ dirs, (e.2.2 = 1 ∨ e.2.2 = 2) → (sqIdxOfEdge W H e).isSome = true) :
    (closedSetOfWalk W H (walkEdges a₀ b₀ dirs)).card =
    dirs.count (1 : Fin 4) + dirs.count (2 : Fin 4) := by
  unfold closedSetOfWalk
  have hnd' := filterMap_nodup_of_inj (sqIdxOfEdge W H) (fun _ _ _ => sqIdxOfEdge_inj)
    (walkEdges a₀ b₀ dirs) hnd
  rw [List.toFinset_card_of_nodup hnd']
  have hlen : ((walkEdges a₀ b₀ dirs).filterMap (sqIdxOfEdge W H)).length =
      ((walkEdges a₀ b₀ dirs).filter (fun e => decide (e.2.2 = 1 ∨ e.2.2 = 2))).length := by
    have haux : ∀ l : List DEdge,
        (∀ e ∈ l, (e.2.2 = 1 ∨ e.2.2 = 2) → (sqIdxOfEdge W H e).isSome = true) →
        (l.filterMap (sqIdxOfEdge W H)).length =
        (l.filter (fun e => decide (e.2.2 = 1 ∨ e.2.2 = 2))).length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e ls ih =>
          intro h
          have ih' := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
          by_cases h12 : e.2.2 = 1 ∨ e.2.2 = 2
          · have hs := h e List.mem_cons_self h12
            cases hopt : sqIdxOfEdge W H e with
            | none => simp [hopt] at hs
            | some idx =>
                simp [hopt, h12, ih']
          · have hnone : sqIdxOfEdge W H e = none := by
              rcases e with ⟨a, b, dr⟩
              fin_cases dr
              · rfl
              · exact absurd (Or.inl rfl) h12
              · exact absurd (Or.inr rfl) h12
              · rfl
            simp [hnone, h12, ih']
    exact haux _ hsome
  rw [hlen, count_nw_eq_filter_length]

lemma ReachFrom_y_range {W H : ℕ} {sq : SqCoins W H} {t x y : ℕ}
    (h : ReachFrom sq t x y) : ∀ y', t ≤ y' → y' ≤ y → ∃ x', ReachFrom sq t x' y' := by
  induction h with
  | base =>
      intro y' h1 h2
      have heq : y' = t := by omega
      subst heq
      exact ⟨0, ReachFrom.base⟩
  | east _ _ _ _ ih => exact ih
  | @north a b hab hx hy hn ih =>
      intro y' h1 h2
      by_cases hy' : y' = b + 1
      · subst hy'
        exact ⟨a, ReachFrom.north hab hx hy hn⟩
      · exact ih y' h1 (by omega)

noncomputable def clusterFinset {W H : ℕ} (sq : SqCoins W H) (t : ℕ) : Finset (ℤ × ℤ) :=
  open Classical in
  ((Finset.range W ×ˢ Finset.range H).filter
    (fun p => ReachFrom sq t p.1 p.2)).image (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

lemma mem_clusterFinset_iff {W H : ℕ} (sq : SqCoins W H) (t : ℕ) (p : ℤ × ℤ) :
    p ∈ clusterFinset sq t ↔
    ∃ x y : ℕ, x < W ∧ y < H ∧ p = ((x : ℤ), (y : ℤ)) ∧ ReachFrom sq t x y := by
  classical
  unfold clusterFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hr⟩, rfl⟩
    exact ⟨x, y, hx, hy, rfl, hr⟩
  · rintro ⟨x, y, hx, hy, rfl, hr⟩
    exact ⟨(x, y), ⟨⟨hx, hy⟩, hr⟩, rfl⟩

lemma card_clusterFinset_le {W H : ℕ} (sq : SqCoins W H) (t : ℕ) :
    (clusterFinset sq t).card ≤ W * H := by
  classical
  unfold clusterFinset
  calc (((Finset.range W ×ˢ Finset.range H).filter
          (fun p => ReachFrom sq t p.1 p.2)).image (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).card
      ≤ ((Finset.range W ×ˢ Finset.range H).filter
          (fun p => ReachFrom sq t p.1 p.2)).card := Finset.card_image_le
    _ ≤ (Finset.range W ×ˢ Finset.range H).card := Finset.card_filter_le _ _
    _ = W * H := by simp

lemma sqIdxOfEdge_closed_of_active {W H : ℕ} (sq : SqCoins W H) {t : ℕ} (ht : t < H)
    (hmiss : ¬ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq t W y₁)
    {e : DEdge} (hact : isActive (clusterFinset sq t) e = true)
    (hbH : e.2.1 < (H : ℤ)) (h12 : e.2.2 = 1 ∨ e.2.2 = 2) :
    ∃ idx : SqIdx W H, sqIdxOfEdge W H e = some idx ∧ sq idx = 2 := by
  rcases e with ⟨a, b, dr⟩
  dsimp only at hbH h12
  rcases h12 with rfl | rfl
  · simp [isActive, localOut] at hact
    rcases (mem_clusterFinset_iff sq t (a - 1, b)).mp hact.1 with ⟨x, y, hxW, hyH, hxy, hreach⟩
    have ha : a = (x : ℤ) + 1 := by
      have := congrArg Prod.fst hxy; dsimp at this; omega
    have hb : b = (y : ℤ) := by
      have := congrArg Prod.snd hxy; dsimp at this; omega
    have hbounds : 1 ≤ a ∧ a ≤ (W : ℤ) ∧ 0 ≤ b ∧ b < (H : ℤ) := by omega
    refine ⟨SqIdx.east ⟨(a - 1).toNat, by omega⟩ ⟨b.toNat, by omega⟩, ?_, ?_⟩
    · simp [sqIdxOfEdge, hbounds]
    · by_contra hne2
      have hsq_eq : sq (SqIdx.east ⟨x, hxW⟩ ⟨y, hyH⟩) =
          sq (SqIdx.east ⟨(a - 1).toNat, by omega⟩ ⟨b.toNat, by omega⟩) := by
        congr 2 <;> exact Fin.ext (by dsimp; omega)
      have he : eastOpen sq x y hxW hyH := by
        unfold eastOpen; rw [hsq_eq]; exact hne2
      have hreach' : ReachFrom sq t (x + 1) y := ReachFrom.east hreach hxW hyH he
      by_cases hx1 : x + 1 < W
      · have hmem : (a, b) ∈ clusterFinset sq t :=
          (mem_clusterFinset_iff sq t (a, b)).mpr ⟨x + 1, y, hx1, hyH, by
            ext <;> dsimp <;> omega, hreach'⟩
        exact hact.2 hmem
      · have hxW' : x + 1 = W := by omega
        exact hmiss ⟨y, hyH, hxW' ▸ hreach'⟩
  · simp [isActive, localOut] at hact
    rcases (mem_clusterFinset_iff sq t (a - 1, b - 1)).mp hact.1 with ⟨x, y, hxW, hyH, hxy, hreach⟩
    have ha : a = (x : ℤ) + 1 := by
      have := congrArg Prod.fst hxy; dsimp at this; omega
    have hb : b = (y : ℤ) + 1 := by
      have := congrArg Prod.snd hxy; dsimp at this; omega
    have hy1H : y + 1 < H := by omega
    have hbounds : 1 ≤ a ∧ a ≤ (W : ℤ) ∧ 1 ≤ b ∧ b < (H : ℤ) := by omega
    by_cases ha1 : a = 1
    · refine ⟨SqIdx.bnd ⟨b.toNat, by omega⟩, ?_, ?_⟩
      · simp [sqIdxOfEdge, hbounds, ha1]; omega
      · by_contra hne2
        have hx0 : x = 0 := by omega
        have hsq_eq : sq (SqIdx.bnd ⟨y + 1, hy1H⟩) = sq (SqIdx.bnd ⟨b.toNat, by omega⟩) := by
          congr 2; exact Fin.ext (by dsimp; omega)
        have hn : northOpen sq x y hxW hy1H := by
          unfold northOpen; rw [dif_pos hx0, hsq_eq]; exact hne2
        have hreach' : ReachFrom sq t x (y + 1) := ReachFrom.north hreach hxW hy1H hn
        have hmem : (a - 1, b) ∈ clusterFinset sq t :=
          (mem_clusterFinset_iff sq t (a - 1, b)).mpr ⟨x, y + 1, hxW, hy1H, by
            ext <;> dsimp <;> omega, hreach'⟩
        exact hact.2 hmem
    · refine ⟨SqIdx.north ⟨(a - 2).toNat, by omega⟩ ⟨(b - 1).toNat, by omega⟩, ?_, ?_⟩
      · simp [sqIdxOfEdge, hbounds, ha1]
      · by_contra hne2
        have hx0 : x ≠ 0 := by omega
        have hsq_eq : sq (SqIdx.north ⟨x - 1, by omega⟩ ⟨y, by omega⟩) =
            sq (SqIdx.north ⟨(a - 2).toNat, by omega⟩ ⟨(b - 1).toNat, by omega⟩) := by
          congr 2 <;> exact Fin.ext (by dsimp; omega)
        have hn : northOpen sq x y hxW hy1H := by
          unfold northOpen; rw [dif_neg hx0, hsq_eq]; exact hne2
        have hreach' : ReachFrom sq t x (y + 1) := ReachFrom.north hreach hxW hy1H hn
        have hmem : (a - 1, b) ∈ clusterFinset sq t :=
          (mem_clusterFinset_iff sq t (a - 1, b)).mpr ⟨x, y + 1, hxW, hy1H, by
            ext <;> dsimp <;> omega, hreach'⟩
        exact hact.2 hmem

lemma cluster_wind_one {W H : ℕ} (sq : SqCoins W H) {t : ℕ} (hW : 0 < W) (ht : t < H)
    (hmiss : ¬ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq t W y₁) :
    let C := clusterFinset sq t
    let e₀ : DEdge := (0, (t : ℤ), (0 : Fin 4))
    isActive C e₀ = true ∧
    ∀ {L : ℕ}, 1 ≤ L → (nextEdge C)^[L] e₀ = e₀ → ∀ (x y : ℕ),
      ReachFrom sq t x y → wind (orbitFinset C e₀ L) (x : ℤ) (y : ℤ) = 1 := by
  intro C e₀
  have hact0 : isActive C e₀ = true := by
    simp only [e₀, isActive, localOut, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨(mem_clusterFinset_iff sq t (0, (t : ℤ))).mpr ⟨0, t, hW, ht, rfl, ReachFrom.base⟩, ?_⟩
    intro hmem
    rcases (mem_clusterFinset_iff sq t (0, (t : ℤ) - 1)).mp hmem with ⟨x, y, _, _, hxy, hr⟩
    have hb := ReachFrom_bounds ht hr
    have hy : (y : ℤ) = (t : ℤ) - 1 := by
      have := congrArg Prod.snd hxy; dsimp at this; omega
    omega
  refine ⟨hact0, ?_⟩
  intro L hL1 hper
  let S := orbitFinset C e₀ L
  have hsub : ∀ e ∈ S, isActive C e = true := by
    intro e he
    rcases (orbit_mem_iff C e₀ L e).mp he with ⟨i, rfl⟩
    exact iterate_isActive C hact0 i.val
  have hwind_below : wind S 0 ((t : ℤ) - 1) = 0 := by
    unfold wind
    refine Finset.sum_eq_zero fun e he => ?_
    have ha := hsub e he
    rcases e with ⟨a, b, dr⟩
    unfold windTerm
    dsimp only
    by_cases h1 : dr = 1
    · subst h1
      have hne3 : (1 : Fin 4) ≠ 3 := by decide
      have hterm2 : (if (1 : Fin 4) = 3 ∧ b = (t : ℤ) - 1 + 1 ∧ 0 < a then (1 : ℤ) else 0) = 0 :=
        if_neg (fun h => hne3 h.1)
      rw [hterm2, sub_zero, if_neg]
      rintro ⟨_, hb, _⟩
      simp [isActive, localOut] at ha
      rcases (mem_clusterFinset_iff sq t (a - 1, b)).mp ha.1 with ⟨x, y, _, _, hxy, hr⟩
      have hrb := ReachFrom_bounds ht hr
      have hy := congrArg Prod.snd hxy
      dsimp at hy
      omega
    · by_cases h3 : dr = 3
      · subst h3
        have hterm1 : (if (3 : Fin 4) = 1 ∧ b = (t : ℤ) - 1 ∧ 0 < a then (1 : ℤ) else 0) = 0 :=
          if_neg (fun h => h1 h.1)
        rw [hterm1, zero_sub, neg_eq_zero, if_neg]
        rintro ⟨_, hb, _⟩
        simp [isActive, localOut] at ha
        rcases (mem_clusterFinset_iff sq t (a, b - 1)).mp ha.1 with ⟨x, y, _, _, hxy, hr⟩
        have hrb := ReachFrom_bounds ht hr
        have hy := congrArg Prod.snd hxy
        dsimp at hy
        omega
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h3 h.1), sub_self]
  have hwind_base : wind S 0 (t : ℤ) = 1 := by
    have hv := wind_vert C hact0 hL1 hper 0 ((t : ℤ) - 1)
    have hsub1 : (t : ℤ) - 1 + 1 = (t : ℤ) := by omega
    rw [hsub1, hwind_below] at hv
    have he0_mem : (0, (t : ℤ), (0 : Fin 4)) ∈ S := by
      rw [orbit_mem_iff]; exact ⟨⟨0, by omega⟩, rfl⟩
    have h2_nmem : ((0 : ℤ) + 1, (t : ℤ), (2 : Fin 4)) ∉ S := by
      intro hmem
      have ha := hsub _ hmem
      simp [isActive, localOut] at ha
      rcases (mem_clusterFinset_iff sq t (0, (t : ℤ) - 1)).mp ha.1 with ⟨x, y, _, _, hxy, hr⟩
      have hrb := ReachFrom_bounds ht hr
      have hy := congrArg Prod.snd hxy
      dsimp at hy
      omega
    rw [if_pos he0_mem, if_neg h2_nmem] at hv
    linarith
  intro x y hr
  induction hr with
  | base => exact hwind_base
  | @east a b hab hxW hyH he ih =>
      have hreach1 : ReachFrom sq t (a + 1) b := ReachFrom.east hab hxW hyH he
      have ha1W : a + 1 < W := by
        by_contra hge
        have heq : a + 1 = W := by omega
        exact hmiss ⟨b, hyH, heq ▸ hreach1⟩
      have hmem0 : ((a : ℤ), (b : ℤ)) ∈ C :=
        (mem_clusterFinset_iff sq t _).mpr ⟨a, b, hxW, hyH, rfl, hab⟩
      have hmem1 : ((a : ℤ) + 1, (b : ℤ)) ∈ C :=
        (mem_clusterFinset_iff sq t _).mpr ⟨a + 1, b, ha1W, hyH, by ext <;> simp, hreach1⟩
      have hh := wind_horiz S (a : ℤ) (b : ℤ)
      have hn1 : ((a : ℤ) + 1, (b : ℤ), (1 : Fin 4)) ∉ S := by
        intro hmem; have ha := hsub _ hmem; simp [isActive, localOut, hmem1] at ha
      have hn3 : ((a : ℤ) + 1, (b : ℤ) + 1, (3 : Fin 4)) ∉ S := by
        intro hmem; have ha := hsub _ hmem; simp [isActive, localOut, hmem0] at ha
      rw [if_neg hn1, if_neg hn3] at hh
      push_cast
      linarith
  | @north a b hab hxW hy1H hn ih =>
      have hreach1 : ReachFrom sq t a (b + 1) := ReachFrom.north hab hxW hy1H hn
      have hmem0 : ((a : ℤ), (b : ℤ)) ∈ C :=
        (mem_clusterFinset_iff sq t _).mpr ⟨a, b, hxW, by omega, rfl, hab⟩
      have hmem1 : ((a : ℤ), (b : ℤ) + 1) ∈ C :=
        (mem_clusterFinset_iff sq t _).mpr ⟨a, b + 1, hxW, hy1H, by ext <;> simp, hreach1⟩
      have hv := wind_vert C hact0 hL1 hper (a : ℤ) (b : ℤ)
      have hn2 : ((a : ℤ) + 1, (b : ℤ) + 1, (2 : Fin 4)) ∉ S := by
        intro hmem; have ha := hsub _ hmem; simp [isActive, localOut, hmem1] at ha
      have hn0 : ((a : ℤ), (b : ℤ) + 1, (0 : Fin 4)) ∉ S := by
        intro hmem; have ha := hsub _ hmem; simp [isActive, localOut, hmem0] at ha
      rw [if_neg hn2, if_neg hn0] at hv
      push_cast
      linarith

lemma exists_N_edge_of_wind_pos {S : Finset DEdge} {x y : ℤ} (hw : 0 < wind S x y) :
    ∃ e ∈ S, e.2.2 = 1 ∧ e.2.1 = y ∧ x < e.1 := by
  by_contra hnone
  push Not at hnone
  have hle : wind S x y ≤ 0 := by
    unfold wind
    refine Finset.sum_nonpos fun e he => ?_
    unfold windTerm
    have hnot : ¬ (e.2.2 = 1 ∧ e.2.1 = y ∧ x < e.1) := by
      rintro ⟨h1, h2, h3⟩
      have hle' := hnone e he h1 h2
      omega
    rw [if_neg hnot]
    split_ifs <;> omega
  omega

/-- Event: cluster from (0, t) misses W and has maximum height exactly t + d - 1 (< H - 1). -/
def EventFinite {W H : ℕ} (sq : SqCoins W H) (t d : ℕ) : Prop :=
  (¬ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq t W y₁) ∧
  (∃ x : ℕ, ReachFrom sq t x (t + d - 1)) ∧
  (∀ x y : ℕ, ReachFrom sq t x y → y ≤ t + d - 1)

/-- Event: cluster from (0, t) misses W and reaches height H - 1. -/
def EventTop {W H : ℕ} (sq : SqCoins W H) (t : ℕ) : Prop :=
  (¬ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq t W y₁) ∧
  (∃ x : ℕ, ReachFrom sq t x (H - 1))

/-- Case A walk predicate for a direction suffix rest : Fin (2 * s - 1) → Fin 4. -/
def validWalkA (W H t s : ℕ) (rest : Fin (2 * s - 1) → Fin 4) : Prop :=
  let dirs : List (Fin 4) := (0 : Fin 4) :: List.ofFn rest
  let edges := walkEdges 0 (t : ℤ) dirs
  edges.Nodup ∧
  dirs.count (1 : Fin 4) + dirs.count (2 : Fin 4) = s ∧
  ∀ e ∈ edges, (e.2.2 = 1 ∨ e.2.2 = 2) → (sqIdxOfEdge W H e).isSome = true

lemma eventFinite_implies_walkA {W H : ℕ} (sq : SqCoins W H) {t d : ℕ}
    (hW : 0 < W) (hd : 1 ≤ d) (htdH : t + d < H)
    (hev : EventFinite sq t d) :
    ∃ s ∈ Finset.Icc (d + 1) (2 * W * H),
      ∃ rest : Fin (2 * s - 1) → Fin 4,
        validWalkA W H t s rest ∧
        ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest)),
          sq idx = 2 := by
  rcases hev with ⟨hmiss, ⟨xstar, hreach_max⟩, hmax⟩
  have ht : t < H := by omega
  set C := clusterFinset sq t
  set e₀ : DEdge := (0, (t : ℤ), (0 : Fin 4))
  rcases cluster_wind_one sq hW ht hmiss with ⟨hact0, hwind⟩
  rcases exists_cycle_period C hact0 with ⟨L, hL1, hLcard, hper, hinj⟩
  set S := orbitFinset C e₀ L
  have hcounts := orbit_dir_counts C hact0 hL1 hper hinj
  dsimp only at hcounts
  set nN := (S.filter (fun e => e.2.2 = 1)).card
  set nW := (S.filter (fun e => e.2.2 = 2)).card
  set s := nN + nW
  have hL2s : L = 2 * s := hcounts.2.2
  have hW_pos : 1 ≤ nW := by
    have he0_mem : e₀ ∈ S.filter (fun e => e.2.2 = 0) := by
      rw [Finset.mem_filter, orbit_mem_iff]
      exact ⟨⟨⟨0, by omega⟩, rfl⟩, rfl⟩
    have h0_pos : 1 ≤ (S.filter (fun e => e.2.2 = 0)).card :=
      Finset.one_le_card.mpr ⟨e₀, he0_mem⟩
    have h02 : (S.filter (fun e => e.2.2 = 0)).card = nW := hcounts.1
    omega
  have hN_ge : d ≤ nN := by
    have hrow : ∀ y' ∈ Finset.Icc t (t + d - 1),
        ∃ e ∈ S.filter (fun e => e.2.2 = 1), e.2.1 = (y' : ℤ) := by
      intro y' hy'
      rw [Finset.mem_Icc] at hy'
      rcases ReachFrom_y_range hreach_max y' hy'.1 hy'.2 with ⟨x', hr'⟩
      have hw1 : wind S (x' : ℤ) (y' : ℤ) = 1 := hwind hL1 hper x' y' hr'
      rcases exists_N_edge_of_wind_pos (by omega : 0 < wind S (x' : ℤ) (y' : ℤ)) with
        ⟨e, heS, he1, hey, _⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heS, he1⟩, hey⟩
    classical
    let f : ℕ → DEdge := fun y' =>
      if h : y' ∈ Finset.Icc t (t + d - 1) then Classical.choose (hrow y' h) else e₀
    have hf_maps : Set.MapsTo f (Finset.Icc t (t + d - 1)) (S.filter (fun e => e.2.2 = 1)) := by
      intro y' hy'
      have hy'' : y' ∈ Finset.Icc t (t + d - 1) := Finset.mem_coe.mp hy'
      simp only [f, dif_pos hy'', Finset.mem_coe]
      exact (Classical.choose_spec (hrow y' hy'')).1
    have hf_inj : Set.InjOn f (Finset.Icc t (t + d - 1)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy₁' : y₁ ∈ Finset.Icc t (t + d - 1) := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ Finset.Icc t (t + d - 1) := Finset.mem_coe.mp hy₂
      simp only [f, dif_pos hy₁', dif_pos hy₂'] at heq
      have h1 := (Classical.choose_spec (hrow y₁ hy₁')).2
      have h2 := (Classical.choose_spec (hrow y₂ hy₂')).2
      rw [heq] at h1
      omega
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Nat.card_Icc] at hle
    omega
  have hs_le : s ≤ 2 * W * H := by
    have hc1 : (actFinset C).card ≤ 4 * C.card := card_actFinset_le C
    have hc2 : C.card ≤ W * H := card_clusterFinset_le sq t
    have hc3 : 2 * s ≤ 4 * (W * H) := by omega
    have hmul : 2 * W * H = 2 * (W * H) := by ring
    omega
  have hs_mem : s ∈ Finset.Icc (d + 1) (2 * W * H) := Finset.mem_Icc.mpr ⟨by omega, hs_le⟩
  let dirs_all : List (Fin 4) := List.ofFn (fun i : Fin L => ((nextEdge C)^[i.val] e₀).2.2)
  let rest : Fin (2 * s - 1) → Fin 4 :=
    fun i => ((nextEdge C)^[i.val + 1] e₀).2.2
  have hdirs_eq : (0 : Fin 4) :: List.ofFn rest = dirs_all := by
    have hLpos : L = (2 * s - 1) + 1 := by omega
    unfold dirs_all
    have hcast : ∀ (n m : ℕ) (hnm : n = m) (g : ℕ → Fin 4),
        List.ofFn (fun i : Fin n => g i.val) = List.ofFn (fun i : Fin m => g i.val) := by
      intro n m hnm g; subst hnm; rfl
    rw [hcast L ((2 * s - 1) + 1) hLpos (fun k => ((nextEdge C)^[k] e₀).2.2), List.ofFn_succ]
    rfl
  have hedges_eq : walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest) = orbitList C e₀ L := by
    rw [hdirs_eq]
    exact (orbit_eq_walkEdges C L e₀).symm
  have hnd : (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest)).Nodup := by
    rw [hedges_eq]
    exact orbitList_nodup C e₀ L hinj
  have hcount_s : ((0 : Fin 4) :: List.ofFn rest).count (1 : Fin 4) +
      ((0 : Fin 4) :: List.ofFn rest).count (2 : Fin 4) = s := by
    rw [← count_nw_eq_filter_length ((0 : Fin 4) :: List.ofFn rest) 0 (t : ℤ), hedges_eq]
    have htoFinset : (orbitList C e₀ L).toFinset = S := by
      ext e
      simp [orbitList, S, orbitFinset]
    have hnd_filt : ((orbitList C e₀ L).filter (fun e => decide (e.2.2 = 1 ∨ e.2.2 = 2))).Nodup :=
      (orbitList_nodup C e₀ L hinj).filter _
    rw [← List.toFinset_card_of_nodup hnd_filt]
    have hfeq : ((orbitList C e₀ L).filter (fun e => decide (e.2.2 = 1 ∨ e.2.2 = 2))).toFinset =
        S.filter (fun e => e.2.2 = 1) ∪ S.filter (fun e => e.2.2 = 2) := by
      ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_union,
        Finset.mem_filter, ← htoFinset]
      tauto
    rw [hfeq, Finset.card_union_of_disjoint]
    refine Finset.disjoint_filter.mpr fun e _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have hclosed_edge : ∀ e ∈ walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest),
      (e.2.2 = 1 ∨ e.2.2 = 2) → ∃ idx, sqIdxOfEdge W H e = some idx ∧ sq idx = 2 := by
    intro e he h12
    rw [hedges_eq] at he
    have heS : e ∈ S := by
      simp only [orbitList, List.mem_ofFn] at he
      rcases he with ⟨i, rfl⟩
      exact (orbit_mem_iff C e₀ L _).mpr ⟨i, rfl⟩
    have hact : isActive C e = true := by
      rcases (orbit_mem_iff C e₀ L e).mp heS with ⟨i, rfl⟩
      exact iterate_isActive C hact0 i.val
    have hbH : e.2.1 < (H : ℤ) := by
      rcases e with ⟨a, b, dr⟩
      dsimp only at h12 ⊢
      rcases h12 with rfl | rfl
      · simp [isActive, localOut] at hact
        rcases (mem_clusterFinset_iff sq t _).mp hact.1 with ⟨x, y, _, hyH, hxy, _⟩
        have := congrArg Prod.snd hxy; dsimp at this; omega
      · simp [isActive, localOut] at hact
        rcases (mem_clusterFinset_iff sq t _).mp hact.1 with ⟨x, y, _, _, hxy, hr⟩
        have hyle := hmax x y hr
        have := congrArg Prod.snd hxy; dsimp at this; omega
    exact sqIdxOfEdge_closed_of_active sq ht hmiss hact hbH h12
  refine ⟨s, hs_mem, rest, ⟨hnd, hcount_s, ?_⟩, ?_⟩
  · intro e he h12
    rcases hclosed_edge e he h12 with ⟨idx, hidx, _⟩
    simp [hidx]
  · intro idx hidx
    unfold closedSetOfWalk at hidx
    rw [List.mem_toFinset, List.mem_filterMap] at hidx
    rcases hidx with ⟨e, he, hopt⟩
    have h12 : e.2.2 = 1 ∨ e.2.2 = 2 := by
      rcases e with ⟨a, b, dr⟩
      fin_cases dr
      · simp [sqIdxOfEdge] at hopt
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [sqIdxOfEdge] at hopt
    rcases hclosed_edge e he h12 with ⟨idx', hopt', hsq'⟩
    rw [hopt] at hopt'
    injection hopt' with heq
    rw [heq]
    exact hsq'

lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  by_cases hab : a ≤ b
  · have heq : Finset.Icc a b = (Finset.range (b - a + 1)).image (fun j => a + j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [heq, Finset.sum_image (fun x _ y _ h => by omega)]
    simp_rw [pow_add, ← Finset.mul_sum]
    rw [geom_sum_eq (ne_of_lt hr1)]
    have hpow : 0 ≤ r ^ (b - a + 1) := pow_nonneg hr0 _
    have hfrac : (r ^ (b - a + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
      have h1mr : 1 - r ≠ 0 := ne_of_gt h1r
      have hrewrite : (r ^ (b - a + 1) - 1) / (r - 1) = (1 - r ^ (b - a + 1)) / (1 - r) := by
        rw [div_eq_div_iff hrm1 h1mr]; ring
      rw [hrewrite]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
    calc r ^ a * ((r ^ (b - a + 1) - 1) / (r - 1))
        ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hfrac (pow_nonneg hr0 _)
      _ = r ^ a / (1 - r) := by ring
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) (le_of_lt h1r)

lemma prob_eventFinite_le {W H : ℕ} {δ : ℝ} (h0 : 0 < δ) (hsmall : δ ≤ 1 / 50)
    {t d : ℕ} (hW : 0 < W) (hd : 1 ≤ d) (htdH : t + d < H) :
    (open Classical in
     ∑ sq : SqCoins W H, if EventFinite sq t d then prodWeight δ sq else 0) ≤
    (1 / 2) * (16 * δ) ^ (d + 1) := by
  classical
  have h1 : δ < 1 / 2 := by linarith
  calc (∑ sq : SqCoins W H, if EventFinite sq t d then prodWeight δ sq else 0)
      ≤ ∑ sq : SqCoins W H,
          ∑ s ∈ Finset.Icc (d + 1) (2 * W * H),
          ∑ rest : Fin (2 * s - 1) → Fin 4,
            if validWalkA W H t s rest ∧
               ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest)),
                 sq idx = 2
            then prodWeight δ sq else 0 := by
          refine Finset.sum_le_sum fun sq _ => ?_
          have hnn := prodWeight_nonneg h0 h1 sq
          by_cases hev : EventFinite sq t d
          · rw [if_pos hev]
            rcases eventFinite_implies_walkA sq hW hd htdH hev with ⟨s, hs, rest, hval, hcl⟩
            have h1step : prodWeight δ sq ≤
                ∑ rest' : Fin (2 * s - 1) → Fin 4,
                  if validWalkA W H t s rest' ∧
                     ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest')),
                       sq idx = 2
                  then prodWeight δ sq else 0 := by
              refine Finset.single_le_sum (f := fun rest' =>
                if validWalkA W H t s rest' ∧
                   ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest')),
                     sq idx = 2
                then prodWeight δ sq else 0) ?_ (Finset.mem_univ rest) |>.trans_eq' ?_
              · intro _ _; split_ifs <;> linarith
              · rw [if_pos ⟨hval, hcl⟩]
            exact h1step.trans (Finset.single_le_sum (f := fun s' =>
              ∑ rest' : Fin (2 * s' - 1) → Fin 4,
                if validWalkA W H t s' rest' ∧
                   ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest')),
                     sq idx = 2
                then prodWeight δ sq else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) hs)
          · rw [if_neg hev]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    _ = ∑ s ∈ Finset.Icc (d + 1) (2 * W * H),
          ∑ rest : Fin (2 * s - 1) → Fin 4,
            if validWalkA W H t s rest then
              ∑ sq : SqCoins W H,
                if ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest)),
                     sq idx = 2
                then prodWeight δ sq else 0
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun rest _ => ?_
          by_cases hval : validWalkA W H t s rest
          · simp [hval]
          · simp [hval]
    _ ≤ ∑ s ∈ Finset.Icc (d + 1) (2 * W * H),
          ∑ _rest : Fin (2 * s - 1) → Fin 4, δ ^ s := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun rest _ => ?_
          by_cases hval : validWalkA W H t s rest
          · rw [if_pos hval, prodWeight_prob_const]
            have hcard := card_closedSetOfWalk 0 (t : ℤ) ((0 : Fin 4) :: List.ofFn rest) hval.1 hval.2.2
            rw [hcard, hval.2.1]
            rfl
          · rw [if_neg hval]
            exact pow_nonneg (le_of_lt h0) s
    _ = ∑ s ∈ Finset.Icc (d + 1) (2 * W * H), (1 / 4 : ℝ) * (16 * δ) ^ s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_Icc] at hs
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hs1 : 2 * s - 1 + 1 = 2 * s := by omega
          have hpow : (4 : ℝ) * (4 : ℝ) ^ (2 * s - 1) = (16 : ℝ) ^ s := by
            rw [← pow_succ', hs1, pow_mul]; norm_num
          have hmul : (4 : ℝ) ^ (2 * s - 1) * δ ^ s = (1 / 4 : ℝ) * (16 * δ) ^ s := by
            rw [mul_pow, ← hpow]; ring
          exact hmul
    _ ≤ (1 / 4 : ℝ) * ((16 * δ) ^ (d + 1) / (1 - 16 * δ)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (geom_sum_Icc_le (by linarith) (by linarith) (d + 1) (2 * W * H)) (by norm_num)
    _ ≤ (1 / 2) * (16 * δ) ^ (d + 1) := by
          have hden : (1 / 2 : ℝ) ≤ 1 - 16 * δ := by linarith
          have hpow : 0 ≤ (16 * δ) ^ (d + 1) := pow_nonneg (by linarith) _
          have h1 : (16 * δ) ^ (d + 1) / (1 - 16 * δ) ≤ (16 * δ) ^ (d + 1) / (1 / 2) :=
            div_le_div_of_nonneg_left hpow (by norm_num) hden
          linarith

/-- Case B walk predicate for a prefix walk dirs : Fin L → Fin 4 reaching y = H. -/
def validWalkB (W H t L : ℕ) (dirs : Fin L → Fin 4) : Prop :=
  let ds := List.ofFn dirs
  let edges := walkEdges 0 (t : ℤ) ds
  edges.Nodup ∧
  (walkEnd 0 (t : ℤ) ds).2 = (H : ℤ) ∧
  1 ≤ (walkEnd 0 (t : ℤ) ds).1 ∧
  (walkEnd 0 (t : ℤ) ds).1 ≤ (W : ℤ) ∧
  ∀ e ∈ edges, (e.2.2 = 1 ∨ e.2.2 = 2) → (sqIdxOfEdge W H e).isSome = true

lemma eventTop_implies_walkB {W H : ℕ} (sq : SqCoins W H) {t : ℕ}
    (hW : 0 < W) (ht : t < H) (hev : EventTop sq t) :
    ∃ L ∈ Finset.Icc 1 (4 * W * H),
      ∃ dirs : Fin L → Fin 4,
        validWalkB W H t L dirs ∧
        ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs)),
          sq idx = 2 := by
  rcases hev with ⟨hmiss, ⟨xstar, hreach_top⟩⟩
  set C := clusterFinset sq t
  set e₀ : DEdge := (0, (t : ℤ), (0 : Fin 4))
  rcases cluster_wind_one sq hW ht hmiss with ⟨hact0, hwind⟩
  rcases exists_cycle_period C hact0 with ⟨Ltot, hL1, hLcard, hper, hinj⟩
  set S := orbitFinset C e₀ Ltot
  have hw1 : wind S (xstar : ℤ) ((H - 1 : ℕ) : ℤ) = 1 := hwind hL1 hper xstar (H - 1) hreach_top
  rcases exists_N_edge_of_wind_pos (by omega : 0 < wind S (xstar : ℤ) ((H - 1 : ℕ) : ℤ)) with
    ⟨etop, hetopS, hetop1, hetopy, _⟩
  rcases (orbit_mem_iff C e₀ Ltot etop).mp hetopS with ⟨itop, hitop⟩
  have hex_hit : ∃ i : ℕ, i < Ltot ∧ (stepPt ((nextEdge C)^[i] e₀)).2 = (H : ℤ) := by
    refine ⟨itop.val, itop.isLt, ?_⟩
    rw [hitop]
    rcases etop with ⟨a, b, dr⟩
    dsimp only at hetop1 hetopy
    subst hetop1
    simp only [stepPt, dirDy]
    omega
  classical
  let i₀ := Nat.find hex_hit
  have hi₀ := Nat.find_spec hex_hit
  have hbelow : ∀ j ≤ i₀, (startPt ((nextEdge C)^[j] e₀)).2 < (H : ℤ) := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Function.iterate_zero, id_eq, e₀, startPt]
        omega
    | succ j ih =>
        intro hj
        have hlt := ih (by omega)
        have hstep_ne : (stepPt ((nextEdge C)^[j] e₀)).2 ≠ (H : ℤ) := by
          intro heq
          exact Nat.find_min hex_hit (show j < i₀ by omega) ⟨by omega, heq⟩
        have hstart_eq : startPt ((nextEdge C)^[j + 1] e₀) = stepPt ((nextEdge C)^[j] e₀) := by
          rw [Function.iterate_succ_apply', startPt_nextEdge]
        rw [hstart_eq]
        rcases hprev : (nextEdge C)^[j] e₀ with ⟨a, b, dr⟩
        rw [hprev] at hlt hstep_ne
        simp only [startPt, stepPt] at hlt hstep_ne ⊢
        fin_cases dr <;> simp [dirDy] at hstep_ne ⊢ <;> omega
  let L := i₀ + 1
  have hL_mem : L ∈ Finset.Icc 1 (4 * W * H) := by
    have hc1 : (actFinset C).card ≤ 4 * C.card := card_actFinset_le C
    have hc2 : C.card ≤ W * H := card_clusterFinset_le sq t
    have hmul : 4 * W * H = 4 * (W * H) := by ring
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let dirs : Fin L → Fin 4 := fun j => ((nextEdge C)^[j.val] e₀).2.2
  have hedges_eq : walkEdges 0 (t : ℤ) (List.ofFn dirs) =
      List.ofFn (fun j : Fin L => (nextEdge C)^[j.val] e₀) :=
    (orbit_eq_walkEdges C L e₀).symm
  have hnd : (walkEdges 0 (t : ℤ) (List.ofFn dirs)).Nodup := by
    rw [hedges_eq, List.nodup_ofFn]
    intro j₁ j₂ h
    exact Fin.ext (hinj j₁.val j₂.val (by omega) (by omega) h)
  have hend : walkEnd 0 (t : ℤ) (List.ofFn dirs) = stepPt ((nextEdge C)^[i₀] e₀) := by
    have h1 := walkEnd_orbit C L e₀
    change walkEnd 0 (t : ℤ) (List.ofFn dirs) = startPt ((nextEdge C)^[i₀ + 1] e₀) at h1
    rw [h1, Function.iterate_succ_apply', startPt_nextEdge]
  have hend_y : (walkEnd 0 (t : ℤ) (List.ofFn dirs)).2 = (H : ℤ) := by
    rw [hend]; exact hi₀.2
  have hend_x : 1 ≤ (walkEnd 0 (t : ℤ) (List.ofFn dirs)).1 ∧
      (walkEnd 0 (t : ℤ) (List.ofFn dirs)).1 ≤ (W : ℤ) := by
    rw [hend]
    have hact_last := iterate_isActive C hact0 i₀
    have hblt := hbelow i₀ le_rfl
    have hby := hi₀.2
    rcases hlast : (nextEdge C)^[i₀] e₀ with ⟨a, b, dr⟩
    rw [hlast] at hact_last hblt hby
    simp only [startPt, stepPt] at hblt hby ⊢
    fin_cases dr
    · simp [dirDy] at hby; omega
    · simp only [dirDx, add_zero]
      simp [isActive, localOut] at hact_last
      rcases (mem_clusterFinset_iff sq t _).mp hact_last.1 with ⟨x, y, hxW, _, hxy, _⟩
      have hx := congrArg Prod.fst hxy; dsimp at hx; omega
    · simp [dirDy] at hby; omega
    · simp [dirDy] at hby; omega
  have hclosed_edge : ∀ e ∈ walkEdges 0 (t : ℤ) (List.ofFn dirs),
      (e.2.2 = 1 ∨ e.2.2 = 2) → ∃ idx, sqIdxOfEdge W H e = some idx ∧ sq idx = 2 := by
    intro e he h12
    rw [hedges_eq, List.mem_ofFn] at he
    rcases he with ⟨j, rfl⟩
    have hact := iterate_isActive C hact0 j.val
    have hbH : ((nextEdge C)^[j.val] e₀).2.1 < (H : ℤ) := hbelow j.val (by omega)
    exact sqIdxOfEdge_closed_of_active sq ht hmiss hact hbH h12
  refine ⟨L, hL_mem, dirs, ⟨hnd, hend_y, hend_x.1, hend_x.2, ?_⟩, ?_⟩
  · intro e he h12
    rcases hclosed_edge e he h12 with ⟨idx, hidx, _⟩
    simp [hidx]
  · intro idx hidx
    unfold closedSetOfWalk at hidx
    rw [List.mem_toFinset, List.mem_filterMap] at hidx
    rcases hidx with ⟨e, he, hopt⟩
    have h12 : e.2.2 = 1 ∨ e.2.2 = 2 := by
      rcases e with ⟨a, b, dr⟩
      fin_cases dr
      · simp [sqIdxOfEdge] at hopt
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [sqIdxOfEdge] at hopt
    rcases hclosed_edge e he h12 with ⟨idx', hopt', hsq'⟩
    rw [hopt] at hopt'
    injection hopt' with heq
    rw [heq]
    exact hsq'

noncomputable def wDir (δ : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 8 * δ
  | ⟨2, _⟩ => 2 * δ
  | ⟨3, _⟩ => 1 / 8

lemma wDir_nonneg {δ : ℝ} (h0 : 0 < δ) (d : Fin 4) : 0 ≤ wDir δ d := by
  fin_cases d <;> simp [wDir] <;> linarith

lemma wDir_sum (δ : ℝ) : ∑ d : Fin 4, wDir δ d = 5 / 8 + 10 * δ := by
  rw [Fin.sum_univ_four]
  simp [wDir]
  ring

lemma list_prod_wDir (δ : ℝ) : ∀ ds : List (Fin 4),
    (ds.map (wDir δ)).prod =
    δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) *
    (8 : ℝ) ^ (ds.count (1 : Fin 4)) * (1 / 8 : ℝ) ^ (ds.count (3 : Fin 4)) *
    (2 : ℝ) ^ (ds.count (2 : Fin 4)) * (1 / 2 : ℝ) ^ (ds.count (0 : Fin 4))
  | [] => by simp
  | d :: ds => by
      have ih := list_prod_wDir δ ds
      simp only [List.map_cons, List.prod_cons, ih]
      fin_cases d <;> simp [wDir, pow_succ] <;> ring

lemma prod_wDir_ofFn (δ : ℝ) {L : ℕ} (dirs : Fin L → Fin 4) :
    (∏ i : Fin L, wDir δ (dirs i)) = ((List.ofFn dirs).map (wDir δ)).prod := by
  rw [← List.prod_ofFn]
  congr 1
  rw [List.map_ofFn]
  rfl

lemma delta_pow_le_wDir_prod {W H t L : ℕ} {δ : ℝ} (h0 : 0 < δ)
    (hWH : W = H) (htm : t < H / 4) {dirs : Fin L → Fin 4}
    (hval : validWalkB W H t L dirs) :
    δ ^ ((List.ofFn dirs).count (1 : Fin 4) + (List.ofFn dirs).count (2 : Fin 4)) ≤
    8 * (1 / 2 : ℝ) ^ (5 * (H / 4)) * ∏ i : Fin L, wDir δ (dirs i) := by
  set ds := List.ofFn dirs
  set m := H / 4
  have hc := walkEnd_counts ds 0 (t : ℤ)
  rcases hval with ⟨_, hend_y, hend_x1, hend_xW, _⟩
  change (walkEnd 0 (t : ℤ) ds).2 = (H : ℤ) at hend_y
  change 1 ≤ (walkEnd 0 (t : ℤ) ds).1 at hend_x1
  change (walkEnd 0 (t : ℤ) ds).1 ≤ (W : ℤ) at hend_xW
  rw [hend_y] at hc
  have hx_nonneg : 0 ≤ (walkEnd 0 (t : ℤ) ds).1 := by omega
  set x₁ : ℕ := (walkEnd 0 (t : ℤ) ds).1.toNat
  have hx1_eq : (x₁ : ℤ) = (walkEnd 0 (t : ℤ) ds).1 := Int.toNat_of_nonneg hx_nonneg
  have hE : ds.count (0 : Fin 4) = ds.count (2 : Fin 4) + x₁ := by omega
  have hN : ds.count (1 : Fin 4) = ds.count (3 : Fin 4) + (H - t) := by omega
  have hprod : (∏ i : Fin L, wDir δ (dirs i)) =
      δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) *
      (8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁ := by
    rw [prod_wDir_ofFn, list_prod_wDir]
    change δ ^ (ds.count 1 + ds.count 2) * (8 : ℝ) ^ ds.count 1 * (1 / 8 : ℝ) ^ ds.count 3 *
        (2 : ℝ) ^ ds.count 2 * (1 / 2 : ℝ) ^ ds.count 0 = _
    have h8a : (8 : ℝ) ^ ds.count (1 : Fin 4) =
        (8 : ℝ) ^ ds.count (3 : Fin 4) * (8 : ℝ) ^ (H - t) := by rw [hN, pow_add]
    have h2a : (1 / 2 : ℝ) ^ ds.count (0 : Fin 4) =
        (1 / 2 : ℝ) ^ ds.count (2 : Fin 4) * (1 / 2 : ℝ) ^ x₁ := by rw [hE, pow_add]
    have h8 : (8 : ℝ) ^ ds.count (3 : Fin 4) * (1 / 8 : ℝ) ^ ds.count (3 : Fin 4) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ ds.count (2 : Fin 4) * (1 / 2 : ℝ) ^ ds.count (2 : Fin 4) = 1 := by
      rw [← mul_pow]; norm_num
    rw [h8a, h2a]
    calc δ ^ (ds.count 1 + ds.count 2) * ((8 : ℝ) ^ ds.count 3 * (8 : ℝ) ^ (H - t)) *
          (1 / 8 : ℝ) ^ ds.count 3 * (2 : ℝ) ^ ds.count 2 *
          ((1 / 2 : ℝ) ^ ds.count 2 * (1 / 2 : ℝ) ^ x₁)
        = δ ^ (ds.count 1 + ds.count 2) *
          ((8 : ℝ) ^ ds.count 3 * (1 / 8 : ℝ) ^ ds.count 3) *
          ((2 : ℝ) ^ ds.count 2 * (1 / 2 : ℝ) ^ ds.count 2) *
          (8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁ := by ring
      _ = _ := by rw [h8, h2]; ring
  rw [hprod]
  have hHt : 3 * m ≤ H - t := by omega
  have hx1_le : x₁ ≤ 4 * m + 3 := by omega
  have h8_ge : (8 : ℝ) ^ (3 * m) ≤ (8 : ℝ) ^ (H - t) :=
    pow_le_pow_right₀ (by norm_num) hHt
  have h2_ge : (1 / 2 : ℝ) ^ (4 * m + 3) ≤ (1 / 2 : ℝ) ^ x₁ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hx1_le
  have hfactor : (1 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ (5 * m) * ((8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁) := by
    have hlow : (1 : ℝ) = 8 * (1 / 2 : ℝ) ^ (5 * m) * ((8 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (4 * m + 3)) := by
      have h8pow : (8 : ℝ) ^ (3 * m) = (2 : ℝ) ^ (9 * m) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * (3 * m) = 9 * m by omega]
      have h2pow : (1 / 2 : ℝ) ^ (5 * m) * (1 / 2 : ℝ) ^ (4 * m + 3) =
          (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (9 * m) := by
        rw [← pow_add, show 5 * m + (4 * m + 3) = 9 * m + 3 by omega, pow_add]
        norm_num; ring
      have hcancel : (2 : ℝ) ^ (9 * m) * (1 / 2 : ℝ) ^ (9 * m) = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 : ℝ) = 8 * ((1 / 8 : ℝ) * ((2 : ℝ) ^ (9 * m) * (1 / 2 : ℝ) ^ (9 * m))) := by
            rw [hcancel]; norm_num
        _ = 8 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (9 * m)) * (2 : ℝ) ^ (9 * m) := by ring
        _ = 8 * ((1 / 2 : ℝ) ^ (5 * m) * (1 / 2 : ℝ) ^ (4 * m + 3)) * (8 : ℝ) ^ (3 * m) := by
            rw [← h2pow, ← h8pow]
        _ = _ := by ring
    have hmul_le : (8 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (4 * m + 3) ≤
        (8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁ :=
      mul_le_mul h8_ge h2_ge (by positivity) (by positivity)
    calc (1 : ℝ) = 8 * (1 / 2 : ℝ) ^ (5 * m) * ((8 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (4 * m + 3)) := hlow
      _ ≤ 8 * (1 / 2 : ℝ) ^ (5 * m) * ((8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
  have hdnn : 0 ≤ δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) := pow_nonneg (le_of_lt h0) _
  calc δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4))
      = δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) * 1 := (mul_one _).symm
    _ ≤ δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) *
        (8 * (1 / 2 : ℝ) ^ (5 * m) * ((8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁)) :=
        mul_le_mul_of_nonneg_left hfactor hdnn
    _ = 8 * (1 / 2 : ℝ) ^ (5 * m) *
        (δ ^ (ds.count (1 : Fin 4) + ds.count (2 : Fin 4)) * (8 : ℝ) ^ (H - t) * (1 / 2 : ℝ) ^ x₁) := by
        ring

lemma prob_eventTop_le {W H : ℕ} {δ : ℝ} (h0 : 0 < δ) (hsmall : δ ≤ 1 / 50)
    (hWH : W = H) (hW : 0 < W) {t : ℕ} (htm : t < H / 4) :
    (open Classical in
     ∑ sq : SqCoins W H, if EventTop sq t then prodWeight δ sq else 0) ≤
    64 * (1 / 2 : ℝ) ^ (5 * (H / 4)) := by
  classical
  have h1 : δ < 1 / 2 := by linarith
  have htH : t < H := by omega
  set m := H / 4
  calc (∑ sq : SqCoins W H, if EventTop sq t then prodWeight δ sq else 0)
      ≤ ∑ sq : SqCoins W H,
          ∑ L ∈ Finset.Icc 1 (4 * W * H),
          ∑ dirs : Fin L → Fin 4,
            if validWalkB W H t L dirs ∧
               ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs)),
                 sq idx = 2
            then prodWeight δ sq else 0 := by
          refine Finset.sum_le_sum fun sq _ => ?_
          have hnn := prodWeight_nonneg h0 h1 sq
          by_cases hev : EventTop sq t
          · rw [if_pos hev]
            rcases eventTop_implies_walkB sq hW htH hev with ⟨L, hL, dirs, hval, hcl⟩
            have h1step : prodWeight δ sq ≤
                ∑ dirs' : Fin L → Fin 4,
                  if validWalkB W H t L dirs' ∧
                     ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs')),
                       sq idx = 2
                  then prodWeight δ sq else 0 := by
              refine Finset.single_le_sum (f := fun dirs' =>
                if validWalkB W H t L dirs' ∧
                   ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs')),
                     sq idx = 2
                then prodWeight δ sq else 0) ?_ (Finset.mem_univ dirs) |>.trans_eq' ?_
              · intro _ _; split_ifs <;> linarith
              · rw [if_pos ⟨hval, hcl⟩]
            exact h1step.trans (Finset.single_le_sum (f := fun L' =>
              ∑ dirs' : Fin L' → Fin 4,
                if validWalkB W H t L' dirs' ∧
                   ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs')),
                     sq idx = 2
                then prodWeight δ sq else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) hL)
          · rw [if_neg hev]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    _ = ∑ L ∈ Finset.Icc 1 (4 * W * H),
          ∑ dirs : Fin L → Fin 4,
            if validWalkB W H t L dirs then
              ∑ sq : SqCoins W H,
                if ∀ idx ∈ closedSetOfWalk W H (walkEdges 0 (t : ℤ) (List.ofFn dirs)),
                     sq idx = 2
                then prodWeight δ sq else 0
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun dirs _ => ?_
          by_cases hval : validWalkB W H t L dirs
          · simp [hval]
          · simp [hval]
    _ ≤ ∑ L ∈ Finset.Icc 1 (4 * W * H),
          ∑ dirs : Fin L → Fin 4,
            8 * (1 / 2 : ℝ) ^ (5 * m) * ∏ i : Fin L, wDir δ (dirs i) := by
          refine Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun dirs _ => ?_
          by_cases hval : validWalkB W H t L dirs
          · rw [if_pos hval, prodWeight_prob_const]
            have hcard := card_closedSetOfWalk 0 (t : ℤ) (List.ofFn dirs) hval.1 hval.2.2.2.2
            rw [hcard]
            exact delta_pow_le_wDir_prod h0 hWH htm hval
          · rw [if_neg hval]
            exact mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ => wDir_nonneg h0 (dirs i))
    _ = 8 * (1 / 2 : ℝ) ^ (5 * m) *
          ∑ L ∈ Finset.Icc 1 (4 * W * H), (5 / 8 + 10 * δ) ^ L := by
          simp_rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun L _ => ?_
          have hps := (Fintype.prod_sum (fun (_ : Fin L) (d : Fin 4) => wDir δ d)).symm
          rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin, wDir_sum]
    _ ≤ 8 * (1 / 2 : ℝ) ^ (5 * m) * ((5 / 8 + 10 * δ) ^ 1 / (1 - (5 / 8 + 10 * δ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact geom_sum_Icc_le (by linarith) (by linarith) 1 (4 * W * H)
    _ ≤ 64 * (1 / 2 : ℝ) ^ (5 * m) := by
          have hnum : (5 / 8 + 10 * δ) ^ 1 ≤ 33 / 40 := by rw [pow_one]; linarith
          have hden : (7 / 40 : ℝ) ≤ 1 - (5 / 8 + 10 * δ) := by linarith
          have hfrac : (5 / 8 + 10 * δ) ^ 1 / (1 - (5 / 8 + 10 * δ)) ≤ (33 / 40) / (7 / 40) := by
            calc (5 / 8 + 10 * δ) ^ 1 / (1 - (5 / 8 + 10 * δ))
                ≤ (33 / 40) / (1 - (5 / 8 + 10 * δ)) :=
                  div_le_div_of_nonneg_right hnum (by linarith)
              _ ≤ (33 / 40) / (7 / 40) :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
          have hle8 : (5 / 8 + 10 * δ) ^ 1 / (1 - (5 / 8 + 10 * δ)) ≤ 8 := by linarith
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ (5 * m) := by positivity
          calc 8 * (1 / 2 : ℝ) ^ (5 * m) * ((5 / 8 + 10 * δ) ^ 1 / (1 - (5 / 8 + 10 * δ)))
              ≤ 8 * (1 / 2 : ℝ) ^ (5 * m) * 8 := mul_le_mul_of_nonneg_left hle8 (by positivity)
            _ = 64 * (1 / 2 : ℝ) ^ (5 * m) := by ring

/-! ### Step 7: Row-Locality Independence, Backward Induction, and Final Tendsto -/

def rowOf {W H : ℕ} : SqIdx W H → ℕ
  | SqIdx.bnd y => y.val
  | SqIdx.east _ y => y.val
  | SqIdx.north _ y => y.val + 1

lemma reachFrom_congr_ge {W H : ℕ} {sq₁ sq₂ : SqCoins W H} {r y₀ : ℕ}
    (hry : r ≤ y₀) (hy₀ : y₀ < H)
    (hagree : ∀ i : SqIdx W H, r ≤ rowOf i → sq₁ i = sq₂ i) :
    ∀ {x y : ℕ}, ReachFrom sq₁ y₀ x y → ReachFrom sq₂ y₀ x y := by
  intro x y hr
  induction hr with
  | base => exact ReachFrom.base
  | @east a b hab hxW hyH he ih =>
      have hb := ReachFrom_bounds hy₀ hab
      have he2 : eastOpen sq₂ a b hxW hyH := by
        unfold eastOpen at he ⊢
        rw [← hagree (SqIdx.east ⟨a, hxW⟩ ⟨b, hyH⟩) (by dsimp [rowOf]; omega)]
        exact he
      exact ReachFrom.east ih hxW hyH he2
  | @north a b hab hxW hy1H hn ih =>
      have hb := ReachFrom_bounds hy₀ hab
      have hn2 : northOpen sq₂ a b hxW hy1H := by
        unfold northOpen at hn ⊢
        by_cases ha0 : a = 0
        · rw [dif_pos ha0] at hn ⊢
          rw [← hagree (SqIdx.bnd ⟨b + 1, hy1H⟩) (by dsimp [rowOf]; omega)]
          exact hn
        · rw [dif_neg ha0] at hn ⊢
          rw [← hagree (SqIdx.north ⟨a - 1, by omega⟩ ⟨b, by omega⟩) (by dsimp [rowOf]; omega)]
          exact hn
      exact ReachFrom.north ih hxW hy1H hn2

lemma fail_local {W H : ℕ} (m r : ℕ) {sq₁ sq₂ : SqCoins W H}
    (hagree : ∀ i : SqIdx W H, r ≤ rowOf i → sq₁ i = sq₂ i) :
    Fail m sq₁ r ↔ Fail m sq₂ r := by
  have himp : ∀ (s₁ s₂ : SqCoins W H),
      (∀ i : SqIdx W H, r ≤ rowOf i → s₁ i = s₂ i) → Fail m s₁ r → Fail m s₂ r := by
    intro s₁ s₂ hag hf hcross
    rcases hcross with ⟨y₀, hry, hy₀m, hy₀H, htrig, y₁, hy₁H, hreach⟩
    apply hf
    refine ⟨y₀, hry, hy₀m, hy₀H, ?_, y₁, hy₁H, ?_⟩
    · unfold isTrigger at htrig ⊢
      rw [hag (SqIdx.bnd ⟨y₀, hy₀H⟩) (by dsimp [rowOf]; omega)]
      exact htrig
    · exact reachFrom_congr_ge hry hy₀H (fun i hi => (hag i hi).symm) hreach
  exact ⟨himp sq₁ sq₂ hagree, himp sq₂ sq₁ (fun i hi => (hagree i hi).symm)⟩

lemma eventFinite_local {W H : ℕ} {t d : ℕ} (ht : t < H) (hd : 1 ≤ d)
    {sq₁ sq₂ : SqCoins W H}
    (hagree : ∀ i : SqIdx W H, i ≠ SqIdx.bnd ⟨t, ht⟩ → rowOf i ≤ t + d → sq₁ i = sq₂ i) :
    EventFinite sq₁ t d ↔ EventFinite sq₂ t d := by
  have himp : ∀ (s₁ s₂ : SqCoins W H),
      (∀ i : SqIdx W H, i ≠ SqIdx.bnd ⟨t, ht⟩ → rowOf i ≤ t + d → s₁ i = s₂ i) →
      EventFinite s₁ t d → EventFinite s₂ t d := by
    intro s₁ s₂ hag ⟨hmiss, ⟨xstar, hreach_max⟩, hmax⟩
    have h12 : ∀ {x y : ℕ}, ReachFrom s₁ t x y → ReachFrom s₂ t x y := by
      intro x y hr
      induction hr with
      | base => exact ReachFrom.base
      | @east a b hab hxW hyH he ih =>
          have hble := hmax a b hab
          have he2 : eastOpen s₂ a b hxW hyH := by
            unfold eastOpen at he ⊢
            rw [← hag (SqIdx.east ⟨a, hxW⟩ ⟨b, hyH⟩) (by intro h; cases h) (by dsimp [rowOf]; omega)]
            exact he
          exact ReachFrom.east ih hxW hyH he2
      | @north a b hab hxW hy1H hn ih =>
          have hb := ReachFrom_bounds ht hab
          have hble := hmax a b hab
          have hn2 : northOpen s₂ a b hxW hy1H := by
            unfold northOpen at hn ⊢
            by_cases ha0 : a = 0
            · rw [dif_pos ha0] at hn ⊢
              have hne : SqIdx.bnd (W := W) ⟨b + 1, hy1H⟩ ≠ SqIdx.bnd ⟨t, ht⟩ := by
                intro h; injection h with hfin
                have := congrArg Fin.val hfin; dsimp at this; omega
              rw [← hag (SqIdx.bnd ⟨b + 1, hy1H⟩) hne (by dsimp [rowOf]; omega)]
              exact hn
            · rw [dif_neg ha0] at hn ⊢
              rw [← hag (SqIdx.north ⟨a - 1, by omega⟩ ⟨b, by omega⟩) (by intro h; cases h)
                (by dsimp [rowOf]; omega)]
              exact hn
          exact ReachFrom.north ih hxW hy1H hn2
    have h21 : ∀ {x y : ℕ}, ReachFrom s₂ t x y → ReachFrom s₁ t x y := by
      intro x y hr
      induction hr with
      | base => exact ReachFrom.base
      | @east a b hab hxW hyH he ih =>
          have hble := hmax a b ih
          have he1 : eastOpen s₁ a b hxW hyH := by
            unfold eastOpen at he ⊢
            rw [hag (SqIdx.east ⟨a, hxW⟩ ⟨b, hyH⟩) (by intro h; cases h) (by dsimp [rowOf]; omega)]
            exact he
          exact ReachFrom.east ih hxW hyH he1
      | @north a b hab hxW hy1H hn ih =>
          have hb := ReachFrom_bounds ht ih
          have hble := hmax a b ih
          have hn1 : northOpen s₁ a b hxW hy1H := by
            unfold northOpen at hn ⊢
            by_cases ha0 : a = 0
            · rw [dif_pos ha0] at hn ⊢
              have hne : SqIdx.bnd (W := W) ⟨b + 1, hy1H⟩ ≠ SqIdx.bnd ⟨t, ht⟩ := by
                intro h; injection h with hfin
                have := congrArg Fin.val hfin; dsimp at this; omega
              rw [hag (SqIdx.bnd ⟨b + 1, hy1H⟩) hne (by dsimp [rowOf]; omega)]
              exact hn
            · rw [dif_neg ha0] at hn ⊢
              rw [hag (SqIdx.north ⟨a - 1, by omega⟩ ⟨b, by omega⟩) (by intro h; cases h)
                (by dsimp [rowOf]; omega)]
              exact hn
          exact ReachFrom.north ih hxW hy1H hn1
    refine ⟨?_, ⟨xstar, h12 hreach_max⟩, fun x y hr => hmax x y (h21 hr)⟩
    rintro ⟨y₁, hy₁, hr⟩
    exact hmiss ⟨y₁, hy₁, h21 hr⟩
  exact ⟨himp sq₁ sq₂ hagree, himp sq₂ sq₁ (fun i h1 h2 => (hagree i h1 h2).symm)⟩

lemma reachFrom_indep_bnd_t {W H : ℕ} {t : ℕ} (ht : t < H) {sq₁ sq₂ : SqCoins W H}
    (hagree : ∀ i : SqIdx W H, i ≠ SqIdx.bnd ⟨t, ht⟩ → sq₁ i = sq₂ i) :
    ∀ {x y : ℕ}, ReachFrom sq₁ t x y → ReachFrom sq₂ t x y := by
  intro x y hr
  induction hr with
  | base => exact ReachFrom.base
  | @east a b hab hxW hyH he ih =>
      have he2 : eastOpen sq₂ a b hxW hyH := by
        unfold eastOpen at he ⊢
        rw [← hagree (SqIdx.east ⟨a, hxW⟩ ⟨b, hyH⟩) (by intro h; cases h)]
        exact he
      exact ReachFrom.east ih hxW hyH he2
  | @north a b hab hxW hy1H hn ih =>
      have hb := ReachFrom_bounds ht hab
      have hn2 : northOpen sq₂ a b hxW hy1H := by
        unfold northOpen at hn ⊢
        by_cases ha0 : a = 0
        · rw [dif_pos ha0] at hn ⊢
          have hne : SqIdx.bnd (W := W) ⟨b + 1, hy1H⟩ ≠ SqIdx.bnd ⟨t, ht⟩ := by
            intro h; injection h with hfin
            have := congrArg Fin.val hfin; dsimp at this; omega
          rw [← hagree (SqIdx.bnd ⟨b + 1, hy1H⟩) hne]
          exact hn
        · rw [dif_neg ha0] at hn ⊢
          rw [← hagree (SqIdx.north ⟨a - 1, by omega⟩ ⟨b, by omega⟩) (by intro h; cases h)]
          exact hn
      exact ReachFrom.north ih hxW hy1H hn2

lemma eventTop_local {W H : ℕ} {t : ℕ} (ht : t < H) {sq₁ sq₂ : SqCoins W H}
    (hagree : ∀ i : SqIdx W H, i ≠ SqIdx.bnd ⟨t, ht⟩ → sq₁ i = sq₂ i) :
    EventTop sq₁ t ↔ EventTop sq₂ t := by
  have himp : ∀ (s₁ s₂ : SqCoins W H),
      (∀ i : SqIdx W H, i ≠ SqIdx.bnd ⟨t, ht⟩ → s₁ i = s₂ i) →
      EventTop s₁ t → EventTop s₂ t := by
    intro s₁ s₂ hag ⟨hmiss, ⟨xstar, hreach⟩⟩
    refine ⟨?_, ⟨xstar, reachFrom_indep_bnd_t ht hag hreach⟩⟩
    rintro ⟨y₁, hy₁, hr⟩
    exact hmiss ⟨y₁, hy₁, reachFrom_indep_bnd_t ht (fun i hi => (hag i hi).symm) hr⟩
  exact ⟨himp sq₁ sq₂ hagree, himp sq₂ sq₁ (fun i hi => (hagree i hi).symm)⟩

lemma prob_not_trig_and_fail {W H : ℕ} (δ : ℝ) (m : ℕ) {t : ℕ} (ht : t < H) :
    (open Classical in
     ∑ sq : SqCoins W H,
       if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0) =
    (1 - δ) * probFail (W := W) (H := H) δ m (t + 1) := by
  classical
  unfold probFail
  let f : SqCoins W H → ℝ := fun sq => if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 then 1 else 0
  let g : SqCoins W H → ℝ := fun sq => if Fail m sq (t + 1) then 1 else 0
  have hL : (∑ sq : SqCoins W H,
      if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0) =
      ∑ sq : SqCoins W H, prodWeight δ sq * (f sq * g sq) := by
    refine Finset.sum_congr rfl fun sq _ => ?_
    dsimp only [f, g]
    by_cases h1 : sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 <;> by_cases h2 : Fail m sq (t + 1) <;>
      simp [h1, h2]
  rw [hL, prodWeight_indep_finset δ {SqIdx.bnd ⟨t, ht⟩} f g]
  · have hf : (∑ sq : SqCoins W H, prodWeight δ sq * f sq) = 1 - δ := by
      have h1 : (∑ sq : SqCoins W H, prodWeight δ sq * f sq) =
          ∑ sq : SqCoins W H, if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 then prodWeight δ sq else 0 := by
        refine Finset.sum_congr rfl fun sq _ => by dsimp [f]; split_ifs <;> ring
      rw [h1, prodWeight_prob_single_ne]
      rfl
    have hg : (∑ sq : SqCoins W H, prodWeight δ sq * g sq) =
        ∑ sq : SqCoins W H, if Fail m sq (t + 1) then prodWeight δ sq else 0 := by
      refine Finset.sum_congr rfl fun sq _ => by dsimp [g]; split_ifs <;> ring
    rw [hf, hg]
  · intro sq₁ sq₂ hag
    have h1 := hag (SqIdx.bnd ⟨t, ht⟩) (Finset.mem_singleton_self _)
    simp [f, h1]
  · intro sq₁ sq₂ hag
    have hiff : Fail m sq₁ (t + 1) ↔ Fail m sq₂ (t + 1) := by
      apply fail_local m (t + 1)
      intro i hi
      apply hag i
      rw [Finset.mem_singleton]
      intro heq
      rw [heq] at hi
      dsimp [rowOf] at hi
      omega
    simp [g, hiff]

lemma prob_trig_eventFinite_fail {W H : ℕ} (δ : ℝ) (m : ℕ) {t d : ℕ}
    (ht : t < H) (hd : 1 ≤ d) :
    (open Classical in
     ∑ sq : SqCoins W H,
       if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)
       then prodWeight δ sq else 0) =
    δ * (open Classical in ∑ sq : SqCoins W H, if EventFinite sq t d then prodWeight δ sq else 0) *
      probFail (W := W) (H := H) δ m (t + d + 1) := by
  classical
  unfold probFail
  let f1 : SqCoins W H → ℝ := fun sq =>
    if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d then 1 else 0
  let g1 : SqCoins W H → ℝ := fun sq => if Fail m sq (t + d + 1) then 1 else 0
  let S₁ : Finset (SqIdx W H) := Finset.univ.filter (fun i => rowOf i ≤ t + d)
  have hstep1 :
      (∑ sq : SqCoins W H,
        if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)
        then prodWeight δ sq else 0) =
      (∑ sq : SqCoins W H, prodWeight δ sq * f1 sq) *
      (∑ sq : SqCoins W H, prodWeight δ sq * g1 sq) := by
    have hL : (∑ sq : SqCoins W H,
        if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)
        then prodWeight δ sq else 0) =
        ∑ sq : SqCoins W H, prodWeight δ sq * (f1 sq * g1 sq) := by
      refine Finset.sum_congr rfl fun sq _ => ?_
      dsimp only [f1, g1]
      by_cases h1 : sq (SqIdx.bnd ⟨t, ht⟩) = 1 <;>
      by_cases h2 : EventFinite sq t d <;>
      by_cases h3 : Fail m sq (t + d + 1) <;> simp [h1, h2, h3]
    rw [hL]
    refine prodWeight_indep_finset δ S₁ f1 g1 ?_ ?_
    · intro sq₁ sq₂ hag
      have hbnd : sq₁ (SqIdx.bnd ⟨t, ht⟩) = sq₂ (SqIdx.bnd ⟨t, ht⟩) :=
        hag (SqIdx.bnd ⟨t, ht⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rowOf]; omega⟩)
      have hev : EventFinite sq₁ t d ↔ EventFinite sq₂ t d :=
        eventFinite_local ht hd (fun i _ hrow =>
          hag i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow⟩))
      simp [f1, hbnd, hev]
    · intro sq₁ sq₂ hag
      have hf : Fail m sq₁ (t + d + 1) ↔ Fail m sq₂ (t + d + 1) :=
        fail_local m (t + d + 1) (fun i hrow =>
          hag i (by simp [S₁]; omega))
      simp [g1, hf]
  let f2 : SqCoins W H → ℝ := fun sq => if sq (SqIdx.bnd ⟨t, ht⟩) = 1 then 1 else 0
  let g2 : SqCoins W H → ℝ := fun sq => if EventFinite sq t d then 1 else 0
  have hstep2 :
      (∑ sq : SqCoins W H, prodWeight δ sq * f1 sq) =
      δ * (∑ sq : SqCoins W H, if EventFinite sq t d then prodWeight δ sq else 0) := by
    have hL2 : (∑ sq : SqCoins W H, prodWeight δ sq * f1 sq) =
        ∑ sq : SqCoins W H, prodWeight δ sq * (f2 sq * g2 sq) := by
      refine Finset.sum_congr rfl fun sq _ => ?_
      dsimp only [f1, f2, g2]
      by_cases h1 : sq (SqIdx.bnd ⟨t, ht⟩) = 1 <;>
      by_cases h2 : EventFinite sq t d <;> simp [h1, h2]
    rw [hL2, prodWeight_indep_finset δ {SqIdx.bnd ⟨t, ht⟩} f2 g2]
    · have hf2 : (∑ sq : SqCoins W H, prodWeight δ sq * f2 sq) = δ := by
        have h1 : (∑ sq : SqCoins W H, prodWeight δ sq * f2 sq) =
            ∑ sq : SqCoins W H, if sq (SqIdx.bnd ⟨t, ht⟩) = 1 then prodWeight δ sq else 0 := by
          refine Finset.sum_congr rfl fun sq _ => by dsimp [f2]; split_ifs <;> ring
        rw [h1, prodWeight_prob_single_eq]
        rfl
      have hg2 : (∑ sq : SqCoins W H, prodWeight δ sq * g2 sq) =
          ∑ sq : SqCoins W H, if EventFinite sq t d then prodWeight δ sq else 0 := by
        refine Finset.sum_congr rfl fun sq _ => by dsimp [g2]; split_ifs <;> ring
      rw [hf2, hg2]
    · intro sq₁ sq₂ hag
      have h1 := hag (SqIdx.bnd ⟨t, ht⟩) (Finset.mem_singleton_self _)
      simp [f2, h1]
    · intro sq₁ sq₂ hag
      have hev : EventFinite sq₁ t d ↔ EventFinite sq₂ t d :=
        eventFinite_local ht hd (fun i hne _ => hag i (by simp [hne]))
      simp [g2, hev]
  have hg1 : (∑ sq : SqCoins W H, prodWeight δ sq * g1 sq) =
      ∑ sq : SqCoins W H, if Fail m sq (t + d + 1) then prodWeight δ sq else 0 := by
    refine Finset.sum_congr rfl fun sq _ => by dsimp [g1]; split_ifs <;> ring
  rw [hstep1, hstep2, hg1]

lemma prob_trig_eventTop {W H : ℕ} (δ : ℝ) {t : ℕ} (ht : t < H) :
    (open Classical in
     ∑ sq : SqCoins W H,
       if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0) =
    δ * (open Classical in ∑ sq : SqCoins W H, if EventTop sq t then prodWeight δ sq else 0) := by
  classical
  let f : SqCoins W H → ℝ := fun sq => if sq (SqIdx.bnd ⟨t, ht⟩) = 1 then 1 else 0
  let g : SqCoins W H → ℝ := fun sq => if EventTop sq t then 1 else 0
  have hL : (∑ sq : SqCoins W H,
      if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0) =
      ∑ sq : SqCoins W H, prodWeight δ sq * (f sq * g sq) := by
    refine Finset.sum_congr rfl fun sq _ => ?_
    dsimp only [f, g]
    by_cases h1 : sq (SqIdx.bnd ⟨t, ht⟩) = 1 <;> by_cases h2 : EventTop sq t <;> simp [h1, h2]
  rw [hL, prodWeight_indep_finset δ {SqIdx.bnd ⟨t, ht⟩} f g]
  · have hf : (∑ sq : SqCoins W H, prodWeight δ sq * f sq) = δ := by
      have h1 : (∑ sq : SqCoins W H, prodWeight δ sq * f sq) =
          ∑ sq : SqCoins W H, if sq (SqIdx.bnd ⟨t, ht⟩) = 1 then prodWeight δ sq else 0 := by
        refine Finset.sum_congr rfl fun sq _ => by dsimp [f]; split_ifs <;> ring
      rw [h1, prodWeight_prob_single_eq]
      rfl
    have hg : (∑ sq : SqCoins W H, prodWeight δ sq * g sq) =
        ∑ sq : SqCoins W H, if EventTop sq t then prodWeight δ sq else 0 := by
      refine Finset.sum_congr rfl fun sq _ => by dsimp [g]; split_ifs <;> ring
    rw [hf, hg]
  · intro sq₁ sq₂ hag
    have h1 := hag (SqIdx.bnd ⟨t, ht⟩) (Finset.mem_singleton_self _)
    simp [f, h1]
  · intro sq₁ sq₂ hag
    have hev : EventTop sq₁ t ↔ EventTop sq₂ t :=
      eventTop_local ht (fun i hne => hag i (by simp [hne]))
    simp [g, hev]

lemma fail_mono {W H : ℕ} {m t₁ t₂ : ℕ} {sq : SqCoins W H}
    (hle : t₁ ≤ t₂) (hf : Fail m sq t₁) : Fail m sq t₂ := by
  rintro ⟨y₀, h1, h2, hy₀H, htrig, y₁, hy₁H, hreach⟩
  exact hf ⟨y₀, by omega, h2, hy₀H, htrig, y₁, hy₁H, hreach⟩

lemma fail_cases {W H : ℕ} {m t : ℕ} (ht : t < H) (htm : t < m)
    (sq : SqCoins W H) (hf : Fail m sq t) :
    (sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1)) ∨
    (sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t) ∨
    (∃ d ∈ Finset.Icc 1 (H - 1 - t),
      sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)) := by
  by_cases htr : sq (SqIdx.bnd ⟨t, ht⟩) = 1
  · have hmiss : ¬ ∃ y₁ : ℕ, y₁ < H ∧ ReachFrom sq t W y₁ := by
      rintro ⟨y₁, hy₁, hr⟩
      exact hf ⟨t, le_rfl, htm, ht, htr, y₁, hy₁, hr⟩
    classical
    let Ys : Finset ℕ := (Finset.range H).filter (fun y => ∃ x, ReachFrom sq t x y)
    have hYs_ne : Ys.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨0, ReachFrom.base⟩⟩⟩
    let ymax := Ys.max' hYs_ne
    have hymax_mem : ymax ∈ Ys := Finset.max'_mem Ys hYs_ne
    have hymax_spec := Finset.mem_filter.mp hymax_mem
    have hymax_lt : ymax < H := Finset.mem_range.mp hymax_spec.1
    have hymax_reach : ∃ x, ReachFrom sq t x ymax := hymax_spec.2
    have hymax_ge : t ≤ ymax := by
      rcases hymax_reach with ⟨x, hr⟩
      exact (ReachFrom_bounds ht hr).2.1
    have hymax_max : ∀ x y : ℕ, ReachFrom sq t x y → y ≤ ymax := by
      intro x y hr
      have hb := ReachFrom_bounds ht hr
      exact Finset.le_max' Ys y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.2.2, ⟨x, hr⟩⟩)
    by_cases htop : ymax = H - 1
    · right; left
      exact ⟨htr, hmiss, htop ▸ hymax_reach⟩
    · right; right
      refine ⟨ymax - t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htr, ?_,
        fail_mono (by omega) hf⟩
      have heq : t + (ymax - t + 1) - 1 = ymax := by omega
      exact ⟨hmiss, by rw [heq]; exact hymax_reach, fun x y hr => by rw [heq]; exact hymax_max x y hr⟩
  · left
    exact ⟨htr, fail_mono (by omega) hf⟩

lemma probFail_nonneg {W H : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (m t : ℕ) :
    0 ≤ probFail (W := W) (H := H) δ m t := by
  classical
  unfold probFail
  exact Finset.sum_nonneg fun sq _ => by
    split_ifs
    · exact prodWeight_nonneg h0 h1 sq
    · exact le_rfl

lemma probFail_eq_one_of_ge {W H : ℕ} (δ : ℝ) (m t : ℕ) (hge : m ≤ t) :
    probFail (W := W) (H := H) δ m t = 1 := by
  classical
  unfold probFail
  have htrue : ∀ sq : SqCoins W H, Fail m sq t := by
    intro sq h
    rcases h with ⟨y₀, h1, h2, _⟩
    omega
  simp_rw [if_pos (htrue _)]
  exact prodWeight_sum δ

lemma probFail_recurrence {W H : ℕ} {δ : ℝ} (h0 : 0 < δ) (hsmall : δ ≤ 1 / 50)
    (hWH : W = H) (hH : 8 ≤ H) {t : ℕ} (htm : t < H / 4) :
    probFail (W := W) (H := H) δ (H / 4) t ≤
    (1 - δ) * probFail (W := W) (H := H) δ (H / 4) (t + 1) +
    (∑ d ∈ Finset.Icc 1 (H - 1 - t),
      δ * ((1 / 2 : ℝ) * (16 * δ) ^ (d + 1)) * probFail (W := W) (H := H) δ (H / 4) (t + d + 1)) +
    δ * (64 * (1 / 2 : ℝ) ^ (5 * (H / 4))) := by
  classical
  have h1 : δ < 1 / 2 := by linarith
  have ht : t < H := by omega
  have hW : 0 < W := by omega
  set m := H / 4
  have hsplit : probFail (W := W) (H := H) δ m t ≤
      (∑ sq : SqCoins W H,
        if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0) +
      (∑ d ∈ Finset.Icc 1 (H - 1 - t),
        ∑ sq : SqCoins W H,
          if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)
          then prodWeight δ sq else 0) +
      (∑ sq : SqCoins W H,
        if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 (H - 1 - t))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold probFail
    refine Finset.sum_le_sum fun sq _ => ?_
    have hnn := prodWeight_nonneg h0 h1 sq
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 (H - 1 - t),
        if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d ∧ Fail m sq (t + d + 1)
        then prodWeight δ sq else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    by_cases hf : Fail m sq t
    · rw [if_pos hf]
      rcases fail_cases ht htm sq hf with hA | hB | ⟨d, hd, hC⟩
      · rw [if_pos hA]
        have h3 : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0 := by
          split_ifs <;> linarith
        linarith
      · rw [if_pos hB]
        have h1' : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0 := by
          split_ifs <;> linarith
        linarith
      · have hle_d : prodWeight δ sq ≤
            ∑ d' ∈ Finset.Icc 1 (H - 1 - t),
              if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d' ∧ Fail m sq (t + d' + 1)
              then prodWeight δ sq else 0 := by
          have := Finset.single_le_sum (f := fun d' =>
            if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventFinite sq t d' ∧ Fail m sq (t + d' + 1)
            then prodWeight δ sq else 0)
            (fun _ _ => by split_ifs <;> linarith) hd
          rwa [if_pos hC] at this
        have h1' : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0 := by
          split_ifs <;> linarith
        have h3 : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0 := by
          split_ifs <;> linarith
        linarith
    · rw [if_neg hf]
      have h1' : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) ≠ 1 ∧ Fail m sq (t + 1) then prodWeight δ sq else 0 := by
        split_ifs <;> linarith
      have h3 : 0 ≤ if sq (SqIdx.bnd ⟨t, ht⟩) = 1 ∧ EventTop sq t then prodWeight δ sq else 0 := by
        split_ifs <;> linarith
      linarith
  refine hsplit.trans ?_
  rw [prob_not_trig_and_fail δ m ht, prob_trig_eventTop δ ht]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [prob_trig_eventFinite_fail δ m ht hd.1]
    have hfin := prob_eventFinite_le (W := W) (H := H) h0 hsmall (t := t) (d := d) hW hd.1 (by omega)
    have hpf_nn := probFail_nonneg (W := W) (H := H) h0 h1 m (t + d + 1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfin (le_of_lt h0)) hpf_nn
  · exact mul_le_mul_of_nonneg_left
      (prob_eventTop_le (W := W) (H := H) h0 hsmall hWH hW htm) (le_of_lt h0)

lemma probFail_backward_bound {W H : ℕ} {δ : ℝ} (h0 : 0 < δ) (hsmall : δ ≤ 1 / 50)
    (hWH : W = H) (hH : 8 ≤ H) :
    ∀ n ≤ H / 4,
      probFail (W := W) (H := H) δ (H / 4) (H / 4 - n) ≤
      (1 - δ / 2) ^ n + 4 * (64 * (1 / 2 : ℝ) ^ (5 * (H / 4))) := by
  set m := H / 4
  set ρ : ℝ := 1 - δ / 2
  set B : ℝ := 64 * (1 / 2 : ℝ) ^ (5 * m)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hB_nn : 0 ≤ B := by positivity
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnm
    cases n with
    | zero =>
        rw [Nat.sub_zero, probFail_eq_one_of_ge δ m m le_rfl, pow_zero]
        linarith
    | succ k =>
        set t := m - (k + 1)
        have htm : t < m := by omega
        have ht1 : t + 1 = m - k := by omega
        have hrec := probFail_recurrence (W := W) (H := H) h0 hsmall hWH hH htm
        have hih_next : probFail (W := W) (H := H) δ m (t + 1) ≤ ρ ^ k + 4 * B := by
          rw [ht1]; exact ih k (by omega) (by omega)
        have hih_jump : ∀ d : ℕ, 1 ≤ d →
            probFail (W := W) (H := H) δ m (t + d + 1) ≤ ρ ^ (k + 1) / ρ ^ (d + 1) + 4 * B := by
          intro d hd
          by_cases hdk : d ≤ k
          · have hsub : t + d + 1 = m - (k - d) := by omega
            have hbound := ih (k - d) (by omega) (by omega)
            rw [← hsub] at hbound
            have heq : ρ ^ (k - d) = ρ ^ (k + 1) / ρ ^ (d + 1) := by
              have hne : ρ ^ (d + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hρ_pos)
              rw [eq_div_iff hne, ← pow_add, show k - d + (d + 1) = k + 1 by omega]
            rw [← heq]
            exact hbound
          · have hge : m ≤ t + d + 1 := by omega
            rw [probFail_eq_one_of_ge δ m (t + d + 1) hge]
            have hpow_le : ρ ^ (d + 1) ≤ ρ ^ (k + 1) :=
              pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by omega)
            have hdiv : 1 ≤ ρ ^ (k + 1) / ρ ^ (d + 1) :=
              (one_le_div (pow_pos hρ_pos _)).mpr hpow_le
            linarith
        have hterm1 : (1 - δ) * probFail (W := W) (H := H) δ m (t + 1) ≤
            (1 - δ / 2) * ρ ^ (k + 1) + 4 * (1 - δ) * B := by
          have h1d : 0 ≤ 1 - δ := by linarith
          have hmul1 : (1 - δ) * probFail (W := W) (H := H) δ m (t + 1) ≤
              (1 - δ) * ρ ^ k + 4 * (1 - δ) * B := by
            calc (1 - δ) * probFail (W := W) (H := H) δ m (t + 1)
                ≤ (1 - δ) * (ρ ^ k + 4 * B) := mul_le_mul_of_nonneg_left hih_next h1d
              _ = (1 - δ) * ρ ^ k + 4 * (1 - δ) * B := by ring
          have hsq : 1 - δ ≤ (1 - δ / 2) * ρ := by
            have : (1 - δ / 2) * ρ - (1 - δ) = δ ^ 2 / 4 := by dsimp [ρ]; ring
            nlinarith
          have hmul2 : (1 - δ) * ρ ^ k ≤ (1 - δ / 2) * ρ ^ (k + 1) := by
            calc (1 - δ) * ρ ^ k ≤ ((1 - δ / 2) * ρ) * ρ ^ k :=
                  mul_le_mul_of_nonneg_right hsq (pow_nonneg (le_of_lt hρ_pos) k)
              _ = (1 - δ / 2) * ρ ^ (k + 1) := by rw [pow_succ']; ring
          linarith
        have hgeom_bound : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 3 → ∀ D : ℕ,
            ∑ d ∈ Finset.Icc 1 D, r ^ (d + 1) ≤ 1 / 6 := by
          intro r hr0 hr3 D
          have hshift : ∑ d ∈ Finset.Icc 1 D, r ^ (d + 1) =
              ∑ j ∈ Finset.Icc 2 (D + 1), r ^ j := by
            refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
            · intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
            · intro a _ b _ h; omega
            · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro d _; rfl
          rw [hshift]
          have h1 := geom_sum_Icc_le hr0 (by linarith) 2 (D + 1)
          have hr2 : r ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith
          have hden : (2 / 3 : ℝ) ≤ 1 - r := by linarith
          calc ∑ j ∈ Finset.Icc 2 (D + 1), r ^ j
              ≤ r ^ 2 / (1 - r) := h1
            _ ≤ (1 / 3 : ℝ) ^ 2 / (1 - r) := div_le_div_of_nonneg_right hr2 (by linarith)
            _ ≤ (1 / 3 : ℝ) ^ 2 / (2 / 3) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
            _ = 1 / 6 := by norm_num
        have hr1_le : 16 * δ / ρ ≤ 1 / 3 := by
          rw [div_le_iff₀ hρ_pos]
          dsimp [ρ]; linarith
        have hr2_le : 16 * δ ≤ 1 / 3 := by linarith
        have hterm2 :
            (∑ d ∈ Finset.Icc 1 (H - 1 - t),
              δ * ((1 / 2 : ℝ) * (16 * δ) ^ (d + 1)) * probFail (W := W) (H := H) δ m (t + d + 1)) ≤
            (δ / 12) * ρ ^ (k + 1) + (δ / 3) * B := by
          calc (∑ d ∈ Finset.Icc 1 (H - 1 - t),
                δ * ((1 / 2 : ℝ) * (16 * δ) ^ (d + 1)) * probFail (W := W) (H := H) δ m (t + d + 1))
              ≤ ∑ d ∈ Finset.Icc 1 (H - 1 - t),
                  δ * ((1 / 2 : ℝ) * (16 * δ) ^ (d + 1)) * (ρ ^ (k + 1) / ρ ^ (d + 1) + 4 * B) := by
                refine Finset.sum_le_sum fun d hd => ?_
                rw [Finset.mem_Icc] at hd
                exact mul_le_mul_of_nonneg_left (hih_jump d hd.1) (by positivity)
            _ = (δ / 2) * ρ ^ (k + 1) *
                  (∑ d ∈ Finset.Icc 1 (H - 1 - t), (16 * δ / ρ) ^ (d + 1)) +
                (2 * δ * B) *
                  (∑ d ∈ Finset.Icc 1 (H - 1 - t), (16 * δ) ^ (d + 1)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [div_pow]; ring
            _ ≤ (δ / 2) * ρ ^ (k + 1) * (1 / 6) + (2 * δ * B) * (1 / 6) := by
                refine add_le_add
                  (mul_le_mul_of_nonneg_left
                    (hgeom_bound (16 * δ / ρ) (by positivity) hr1_le (H - 1 - t)) (by positivity))
                  (mul_le_mul_of_nonneg_left
                    (hgeom_bound (16 * δ) (by linarith) hr2_le (H - 1 - t)) (by positivity))
            _ = (δ / 12) * ρ ^ (k + 1) + (δ / 3) * B := by ring
        have hcomb : probFail (W := W) (H := H) δ m t ≤
            (1 - 5 * δ / 12) * ρ ^ (k + 1) + (4 - 8 * δ / 3) * B := by
          linarith
        have hpow_nn : 0 ≤ ρ ^ (k + 1) := pow_nonneg (le_of_lt hρ_pos) _
        have hfinal1 : (1 - 5 * δ / 12) * ρ ^ (k + 1) ≤ ρ ^ (k + 1) := by nlinarith
        have hfinal2 : (4 - 8 * δ / 3) * B ≤ 4 * B := by nlinarith
        linarith

theorem prob_unk_tendsto_and_small {δ : ℝ} (h0 : 0 < δ) (hsmall : δ ≤ 1 / 50) :
    Filter.Tendsto (fun k => ∑ y : Fin (k + 1) → Sym3,
      if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0) Filter.atTop (nhds 0) := by
  have h1 : δ < 1 / 2 := by linarith
  let f : ℕ → ℝ := fun k =>
    ∑ y : Fin (k + 1) → Sym3, if (∃ j, y j = Sym3.unk) then ylaw δ andGate k y else 0
  let g : ℕ → ℝ := fun k =>
    2 * (1 - δ / 2) ^ (k / 8) + 512 * (1 / 2 : ℝ) ^ (5 * (k / 8))
  have hf_nn : ∀ᶠ k in Filter.atTop, 0 ≤ f k := by
    refine Filter.Eventually.of_forall fun k => ?_
    exact Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact ylaw_nonneg h0 h1 andGate k y
      · exact le_rfl
  have hf_le : ∀ᶠ k in Filter.atTop, f k ≤ g k := by
    filter_upwards [Filter.eventually_ge_atTop 16] with k hk
    have hstep := prob_unk_le_two_fail h0 h1 hk
    have hH : 8 ≤ k / 2 := by omega
    have hbound := probFail_backward_bound (W := k / 2) (H := k / 2) h0 hsmall rfl hH
      ((k / 2) / 4) le_rfl
    rw [Nat.sub_self] at hbound
    have hm : (k / 2) / 4 = k / 8 := by omega
    rw [hm] at hbound
    calc f k ≤ 2 * probFail (W := k / 2) (H := k / 2) δ ((k / 2) / 4) 0 := hstep
      _ ≤ 2 * ((1 - δ / 2) ^ (k / 8) + 4 * (64 * (1 / 2 : ℝ) ^ (5 * (k / 8)))) := by
          rw [hm]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = g k := by dsimp [g]; ring
  have hdiv8 : Filter.Tendsto (fun k : ℕ => k / 8) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨8 * b, fun n hn => by omega⟩
  have hdiv8_5 : Filter.Tendsto (fun k : ℕ => 5 * (k / 8)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨8 * b, fun n hn => by omega⟩
  have hg1 : Filter.Tendsto (fun k : ℕ => (1 - δ / 2) ^ (k / 8)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hdiv8
  have hg2 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (5 * (k / 8))) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv8_5
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h := (hg1.const_mul 2).add (hg2.const_mul 512)
    simpa [g] using h
  exact squeeze_zero' hf_nn hf_le hg

end AndSmall

end Arxiv2010


namespace Arxiv2010Xor

open OMA.S_arxiv_2010_01390 Filter Topology

private def xorGate (a c : Bool) : Bool := a ^^ c

private def xorVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool :=
  fun j => a j ^^ b j

private def u (k : ℕ) : Fin (k + 1) → Bool :=
  fun j => decide (Odd (k.choose j.val))

private def push (k : ℕ) (v : Fin (k + 1) → Bool) : Fin (k + 2) → Bool :=
  fun j =>
    if h0 : (j : ℕ) = 0 then v 0
    else if hk : (j : ℕ) = k + 1 then v (Fin.last k)
    else v ⟨(j : ℕ) - 1, by omega⟩ ^^ v ⟨(j : ℕ), by omega⟩

private def pushN (a : ℕ) : (t : ℕ) → (Fin (a + 1) → Bool) → (Fin (a + t + 1) → Bool)
  | 0, v => v
  | t + 1, v => push (a + t) (pushN a t v)

private noncomputable def transN (δ : ℝ) (a : ℕ) :
    (t : ℕ) → (Fin (a + 1) → Bool) → (Fin (a + t + 1) → Bool) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y =>
      ∑ z : Fin (a + t + 1) → Bool,
        transN δ a t x z * OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y

private def boundaryMask (k : ℕ) : Fin (k + 2) → Bool :=
  fun j => decide ((j : ℕ) = 0 ∨ (j : ℕ) = k + 1)

private noncomputable def K_sym (δ : ℝ) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) : ℝ :=
  ∏ j : Fin (k + 2),
    if h0 : (j : ℕ) = 0 then δ
    else if hk : (j : ℕ) = k + 1 then δ
    else p2 δ xorGate (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) (y j)

private noncomputable def K_symN (δ : ℝ) (a t' : ℕ)
    (x : Fin (a + 1) → Bool) (y : Fin (a + t' + 2) → Bool) : ℝ :=
  ∑ z : Fin (a + t' + 1) → Bool,
    transN δ a t' x z * K_sym δ (a + t') z y

-- Step 1: Basic properties and Data Processing Inequality

private lemma w_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (z : Bool) : 0 ≤ w δ z := by
  cases z <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;> linarith

private lemma sum_w (δ : ℝ) : ∑ z : Bool, w δ z = 1 := by
  simp [w]

private lemma p1_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f₁ : Bool → Bool) (a y : Bool) :
    0 ≤ p1 δ f₁ a y := by
  unfold p1
  apply Finset.sum_nonneg
  intro z _
  apply mul_nonneg (w_nonneg h0 h1 z)
  split_ifs <;> norm_num

private lemma sum_p1 (δ : ℝ) (f₁ : Bool → Bool) (a : Bool) :
    ∑ y : Bool, p1 δ f₁ a y = 1 := by
  unfold p1
  rw [Finset.sum_comm]
  have hinner : ∀ z : Bool, ∑ y : Bool, w δ z * (if f₁ (a ^^ z) = y then 1 else 0) = w δ z := by
    intro z
    rw [← Finset.mul_sum]
    simp
  simp_rw [hinner]
  exact sum_w δ

private lemma p2_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (f₂ : Bool → Bool → Bool) (a c y : Bool) : 0 ≤ p2 δ f₂ a c y := by
  unfold p2
  apply Finset.sum_nonneg
  intro z₁ _
  apply Finset.sum_nonneg
  intro z₂ _
  apply mul_nonneg (mul_nonneg (w_nonneg h0 h1 z₁) (w_nonneg h0 h1 z₂))
  split_ifs <;> norm_num

private lemma sum_p2 (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c : Bool) :
    ∑ y : Bool, p2 δ f₂ a c y = 1 := by
  unfold p2
  rw [Finset.sum_comm]
  have h1 : ∀ z₁ : Bool,
      ∑ y : Bool, ∑ z₂ : Bool,
        w δ z₁ * w δ z₂ * (if f₂ (a ^^ z₁) (c ^^ z₂) = y then 1 else 0) =
      ∑ z₂ : Bool, w δ z₁ * w δ z₂ := by
    intro z₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [← Finset.mul_sum]
    simp
  simp_rw [h1, ← Finset.mul_sum, sum_w, mul_one, sum_w]

private lemma trans_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    0 ≤ OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y := by
  unfold OMA.S_arxiv_2010_01390.trans
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact p1_nonneg h0 h1 f₁ _ _
  · exact p1_nonneg h0 h1 f₁ _ _
  · exact p2_nonneg h0 h1 f₂ _ _ _

private lemma sum_trans (δ : ℝ) (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) :
    ∑ y : Fin (k + 2) → Bool, OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y = 1 := by
  unfold OMA.S_arxiv_2010_01390.trans
  let g : Fin (k + 2) → Bool → ℝ := fun j b =>
    if h0 : (j : ℕ) = 0 then p1 δ f₁ (x 0) b
    else if hk : (j : ℕ) = k + 1 then p1 δ f₁ (x (Fin.last k)) b
    else p2 δ f₂ (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) b
  change ∑ y : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), g j (y j) = 1
  rw [← Fintype.prod_sum g]
  apply Finset.prod_eq_one
  intro j _
  dsimp [g]
  split_ifs
  · exact sum_p1 δ f₁ _
  · exact sum_p1 δ f₁ _
  · exact sum_p2 δ f₂ _ _

private lemma tv_nonneg (δ : ℝ) (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    0 ≤ tv δ f₁ f₂ k := by
  unfold tv
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma tv_step_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    tv δ f₁ f₂ (k + 1) ≤ tv δ f₁ f₂ k := by
  unfold tv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : Fin (k + 2) → Bool, |law δ f₁ f₂ (k + 1) true y - law δ f₁ f₂ (k + 1) false y|
        = ∑ y : Fin (k + 2) → Bool,
            |∑ x : Fin (k + 1) → Bool,
              (law δ f₁ f₂ k true x - law δ f₁ f₂ k false x) *
                OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [law, ← Finset.sum_sub_distrib, sub_mul]
    _ ≤ ∑ y : Fin (k + 2) → Bool,
          ∑ x : Fin (k + 1) → Bool,
            |(law δ f₁ f₂ k true x - law δ f₁ f₂ k false x) *
              OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y| := by
          exact Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin (k + 2) → Bool,
          ∑ x : Fin (k + 1) → Bool,
            |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| *
              OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (trans_nonneg h0 h1 f₁ f₂ k x y)]
    _ = ∑ x : Fin (k + 1) → Bool,
          |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| *
            ∑ y : Fin (k + 2) → Bool, OMA.S_arxiv_2010_01390.trans δ f₁ f₂ k x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ x : Fin (k + 1) → Bool, |law δ f₁ f₂ k true x - law δ f₁ f₂ k false x| := by
          simp_rw [sum_trans, mul_one]

private lemma tv_antitone {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) :
    Antitone (tv δ f₁ f₂) :=
  antitone_nat_of_succ_le (tv_step_le h0 h1 f₁ f₂)

private lemma tv_zero (δ : ℝ) (f₁ : Bool → Bool) (f₂ : Bool → Bool → Bool) :
    tv δ f₁ f₂ 0 = 1 := by
  unfold tv
  have hterm : ∀ x : Fin 1 → Bool,
      |law δ f₁ f₂ 0 true x - law δ f₁ f₂ 0 false x| = 1 := by
    intro x
    simp only [law]
    cases x 0 <;> norm_num
  simp_rw [hterm]
  simp

-- Step 2: Properties of xorVec, u, and push

private lemma xorVec_involutive {n : ℕ} (v : Fin n → Bool) :
    Function.Involutive (fun x : Fin n → Bool => xorVec x v) := by
  intro x
  funext j
  simp only [xorVec]
  cases x j <;> cases v j <;> rfl

private lemma xorVec_xorVec {n : ℕ} (x v : Fin n → Bool) :
    xorVec (xorVec x v) v = x :=
  xorVec_involutive v x

private lemma xorVec_bijective {n : ℕ} (v : Fin n → Bool) :
    Function.Bijective (fun x : Fin n → Bool => xorVec x v) :=
  (xorVec_involutive v).bijective

private lemma sum_xorVec {n : ℕ} (v : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, f (xorVec x v) = ∑ x : Fin n → Bool, f x :=
  Fintype.sum_bijective (fun x => xorVec x v) (xorVec_bijective v) _ _ (fun _ => rfl)

private lemma decide_odd_add (a b : ℕ) :
    decide (Odd (a + b)) = (decide (Odd a) ^^ decide (Odd b)) := by
  simp only [Nat.odd_iff]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

private lemma push_u (k : ℕ) : push k (u k) = u (k + 1) := by
  funext j
  unfold push u
  by_cases h0 : (j : ℕ) = 0
  · simp [h0]
  · by_cases hk : (j : ℕ) = k + 1
    · simp [hk]
    · simp only [h0, hk, ↓reduceDIte]
      have hch : (k + 1).choose (j : ℕ) = k.choose ((j : ℕ) - 1) + k.choose (j : ℕ) := by
        obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
        rw [hm, Nat.choose_succ_succ, Nat.add_sub_cancel]
      rw [hch, decide_odd_add]

-- Step 3: Affine equivariance of p1, p2, and trans

private lemma p1_id (δ : ℝ) (a y : Bool) :
    p1 δ id a y = if a = y then 1 - δ else δ := by
  cases a <;> cases y <;> simp [p1, w]

private lemma p1_xor (δ : ℝ) (a y s : Bool) :
    p1 δ id (a ^^ s) (y ^^ s) = p1 δ id a y := by
  cases a <;> cases y <;> cases s <;> simp [p1_id]

private lemma p2_xor (δ : ℝ) (a c y s₁ s₂ : Bool) :
    p2 δ xorGate (a ^^ s₁) (c ^^ s₂) (y ^^ (s₁ ^^ s₂)) = p2 δ xorGate a c y := by
  unfold p2
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  have hcond :
      (xorGate ((a ^^ s₁) ^^ z₁) ((c ^^ s₂) ^^ z₂) = (y ^^ (s₁ ^^ s₂))) ↔
      (xorGate (a ^^ z₁) (c ^^ z₂) = y) := by
    unfold xorGate
    revert a c y s₁ s₂ z₁ z₂
    decide
  simp only [hcond]

private lemma trans_xor (δ : ℝ) (k : ℕ)
    (x v : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    OMA.S_arxiv_2010_01390.trans δ id xorGate k (xorVec x v) (xorVec y (push k v)) =
      OMA.S_arxiv_2010_01390.trans δ id xorGate k x y := by
  unfold OMA.S_arxiv_2010_01390.trans
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h0 : (j : ℕ) = 0
  · simp only [h0, ↓reduceDIte, xorVec, push]
    exact p1_xor δ (x 0) (y j) (v 0)
  · by_cases hk : (j : ℕ) = k + 1
    · simp only [hk, ↓reduceDIte, xorVec, push]
      exact p1_xor δ (x (Fin.last k)) (y j) (v (Fin.last k))
    · simp only [h0, hk, ↓reduceDIte, xorVec, push]
      exact p2_xor δ _ _ _ _ _

-- Step 4: Exact shift identity for law

private lemma law_true_eq_law_false_xor (δ : ℝ) (k : ℕ) (x : Fin (k + 1) → Bool) :
    law δ id xorGate k true x = law δ id xorGate k false (xorVec x (u k)) := by
  induction k with
  | zero =>
    simp only [law, xorVec, u, Fin.val_zero, Nat.choose_zero_right, odd_one, decide_true]
    cases x 0 <;> rfl
  | succ k ih =>
    simp only [law]
    have hstep : ∀ z : Fin (k + 1) → Bool,
        law δ id xorGate k true z * OMA.S_arxiv_2010_01390.trans δ id xorGate k z x =
        law δ id xorGate k false (xorVec z (u k)) *
          OMA.S_arxiv_2010_01390.trans δ id xorGate k (xorVec z (u k)) (xorVec x (u (k + 1))) := by
      intro z
      rw [ih z, ← push_u k, trans_xor]
    simp_rw [hstep]
    exact sum_xorVec (u k)
      (fun z => law δ id xorGate k false z *
        OMA.S_arxiv_2010_01390.trans δ id xorGate k z (xorVec x (u (k + 1))))

-- Step 5: Parity of binomial coefficients at powers of 2

private lemma poly_X_add_one_pow_two_pow (n : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ n) =
      Polynomial.X ^ (2 ^ n) + 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, add_sq]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      have h : Polynomial.C (2 : ZMod 2) = Polynomial.C 0 :=
        congrArg Polynomial.C (by decide)
      rw [map_ofNat, map_zero] at h
      exact h
    rw [h2]
    ring

private lemma odd_iff_zmod_two (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    rw [← ZMod.natCast_mod, h]
    simp
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    exact hv

private lemma odd_choose_two_pow (n : ℕ) {i : ℕ} (hi : i ≤ 2 ^ n) :
    Odd ((2 ^ n).choose i) ↔ i = 0 ∨ i = 2 ^ n := by
  have hcoeff : (((2 ^ n).choose i : ℕ) : ZMod 2) =
      ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ n)).coeff i := by
    rw [add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi.symm]
    · intro hi'
      exfalso
      exact hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [poly_X_add_one_pow_two_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_one] at hcoeff
  rw [odd_iff_zmod_two, hcoeff]
  by_cases hi0 : i = 0
  · subst hi0
    have hne : (0 : ℕ) ≠ 2 ^ n := Nat.ne_of_lt (Nat.two_pow_pos n)
    simp [hne]
  · by_cases hin : i = 2 ^ n
    · subst hin
      simp
    · simp [hi0, hin]

-- Step 6: Multi-step kernel transN and pushN

private lemma pushN_u (a t : ℕ) : pushN a t (u a) = u (a + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pushN, ih]
    exact push_u (a + t)

private lemma transN_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a t : ℕ)
    (x : Fin (a + 1) → Bool) (y : Fin (a + t + 1) → Bool) :
    0 ≤ transN δ a t x y := by
  induction t with
  | zero =>
    simp only [transN]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [transN]
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (ih z) (trans_nonneg h0 h1 id xorGate (a + t) z y)

private lemma sum_transN (δ : ℝ) (a t : ℕ) (x : Fin (a + 1) → Bool) :
    ∑ y : Fin (a + t + 1) → Bool, transN δ a t x y = 1 := by
  induction t with
  | zero =>
    simp only [transN, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ t ih =>
    simp only [transN]
    rw [Finset.sum_comm]
    have hinner : ∀ z : Fin (a + t + 1) → Bool,
        ∑ y : Fin (a + (t + 1) + 1) → Bool,
          transN δ a t x z * OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y =
        transN δ a t x z := by
      intro z
      rw [← Finset.mul_sum]
      exact (congrArg (transN δ a t x z * ·) (sum_trans δ id xorGate (a + t) z)).trans (mul_one _)
    simp_rw [hinner]
    exact ih

private lemma law_add (δ : ℝ) (a t : ℕ) (b : Bool) (y : Fin (a + t + 1) → Bool) :
    law δ id xorGate (a + t) b y =
      ∑ x : Fin (a + 1) → Bool, law δ id xorGate a b x * transN δ a t x y := by
  induction t with
  | zero =>
    simp only [transN]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [hxy]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  | succ t ih =>
    simp only [law, transN]
    calc
      ∑ z : Fin (a + t + 1) → Bool,
          law δ id xorGate (a + t) b z * OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y
          = ∑ z : Fin (a + t + 1) → Bool,
              (∑ x : Fin (a + 1) → Bool, law δ id xorGate a b x * transN δ a t x z) *
                OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [ih z]
      _ = ∑ z : Fin (a + t + 1) → Bool,
            ∑ x : Fin (a + 1) → Bool,
              law δ id xorGate a b x *
                (transN δ a t x z * OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      _ = ∑ x : Fin (a + 1) → Bool,
            law δ id xorGate a b x *
              ∑ z : Fin (a + t + 1) → Bool,
                transN δ a t x z * OMA.S_arxiv_2010_01390.trans δ id xorGate (a + t) z y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]

private lemma transN_xor (δ : ℝ) (a t : ℕ)
    (x v : Fin (a + 1) → Bool) (y : Fin (a + t + 1) → Bool) :
    transN δ a t (xorVec x v) (xorVec y (pushN a t v)) = transN δ a t x y := by
  induction t with
  | zero =>
    simp only [transN, pushN]
    have hinj : (xorVec x v = xorVec y v) ↔ (x = y) :=
      (xorVec_bijective v).injective.eq_iff
    simp only [hinj]
  | succ t ih =>
    simp only [transN, pushN]
    rw [← sum_xorVec (pushN a t v)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih z, trans_xor]

-- Step 7: Symmetric boundary sub-kernel K_sym and K_symN

private lemma K_sym_le_trans {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    K_sym δ k x y ≤ OMA.S_arxiv_2010_01390.trans δ id xorGate k x y := by
  unfold K_sym OMA.S_arxiv_2010_01390.trans
  have h1' : δ ≤ 1 := by linarith
  apply Finset.prod_le_prod
  · intro j _
    split_ifs
    · exact h0
    · exact h0
    · exact p2_nonneg h0 h1' xorGate _ _ _
  · intro j _
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, ↓reduceDIte, p1_id]
      split_ifs <;> linarith
    · by_cases hjk : (j : ℕ) = k + 1
      · simp only [hjk, ↓reduceDIte, p1_id]
        split_ifs <;> linarith
      · simp only [hj0, hjk, ↓reduceDIte]
        exact le_rfl

private lemma K_sym_xor_boundary (δ : ℝ) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    K_sym δ k x (xorVec y (boundaryMask k)) = K_sym δ k x y := by
  unfold K_sym
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
  · by_cases hjk : (j : ℕ) = k + 1
    · simp [hjk]
    · simp [hj0, hjk, xorVec, boundaryMask]

private lemma sum_K_sym (δ : ℝ) (k : ℕ) (x : Fin (k + 1) → Bool) :
    ∑ y : Fin (k + 2) → Bool, K_sym δ k x y = 4 * δ ^ 2 := by
  unfold K_sym
  let g : Fin (k + 2) → Bool → ℝ := fun j b =>
    if h0 : (j : ℕ) = 0 then δ
    else if hk : (j : ℕ) = k + 1 then δ
    else p2 δ xorGate (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) b
  change ∑ y : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), g j (y j) = 4 * δ ^ 2
  rw [← Fintype.prod_sum g]
  have h0_ne_last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hsub : ({0, Fin.last (k + 1)} : Finset (Fin (k + 2))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair h0_ne_last]
    have h0val : ∑ b : Bool, g 0 b = 2 * δ := by
      simp only [g, Fin.val_zero, ↓reduceDIte, Fintype.sum_bool]
      ring
    have hlastval : ∑ b : Bool, g (Fin.last (k + 1)) b = 2 * δ := by
      simp only [g, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Fintype.sum_bool]
      ring
    rw [h0val, hlastval]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj.1 (Fin.ext h)
    have hjk : (j : ℕ) ≠ k + 1 := fun h => hj.2 (Fin.ext h)
    simp only [g, hj0, hjk, ↓reduceDIte]
    exact sum_p2 δ xorGate _ _

private lemma K_symN_le_transN {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (a t' : ℕ)
    (x : Fin (a + 1) → Bool) (y : Fin (a + t' + 2) → Bool) :
    K_symN δ a t' x y ≤ transN δ a (t' + 1) x y := by
  simp only [K_symN, transN]
  have h1' : δ ≤ 1 := by linarith
  refine Finset.sum_le_sum fun z _ => ?_
  exact mul_le_mul_of_nonneg_left (K_sym_le_trans h0 h1 (a + t') z y)
    (transN_nonneg h0 h1' a t' x z)

private lemma K_symN_xor_boundary (δ : ℝ) (a t' : ℕ)
    (x : Fin (a + 1) → Bool) (y : Fin (a + t' + 2) → Bool) :
    K_symN δ a t' x (xorVec y (boundaryMask (a + t'))) = K_symN δ a t' x y := by
  unfold K_symN
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [K_sym_xor_boundary]

private lemma sum_K_symN (δ : ℝ) (a t' : ℕ) (x : Fin (a + 1) → Bool) :
    ∑ y : Fin (a + t' + 2) → Bool, K_symN δ a t' x y = 4 * δ ^ 2 := by
  unfold K_symN
  rw [Finset.sum_comm]
  have hinner : ∀ z : Fin (a + t' + 1) → Bool,
      ∑ y : Fin (a + t' + 2) → Bool, transN δ a t' x z * K_sym δ (a + t') z y =
      transN δ a t' x z * (4 * δ ^ 2) := by
    intro z
    rw [← Finset.mul_sum, sum_K_sym]
  simp_rw [hinner, ← Finset.sum_mul, sum_transN, one_mul]

private lemma transN_shift_l1_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (a t' : ℕ)
    (hu : u (a + (t' + 1)) = boundaryMask (a + t')) (x : Fin (a + 1) → Bool) :
    ∑ y : Fin (a + (t' + 1) + 1) → Bool,
        |transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y| ≤
      2 * (1 - 4 * δ ^ 2) := by
  let v : Fin (a + (t' + 1) + 1) → Bool := u (a + (t' + 1))
  have hshift : ∀ y : Fin (a + (t' + 1) + 1) → Bool,
      transN δ a (t' + 1) (xorVec x (u a)) y = transN δ a (t' + 1) x (xorVec y v) := by
    intro y
    have h1eq := transN_xor δ a (t' + 1) x (u a) (xorVec y v)
    rw [pushN_u, xorVec_xorVec] at h1eq
    exact h1eq
  have hKinv : ∀ y : Fin (a + (t' + 1) + 1) → Bool,
      K_symN δ a t' x (xorVec y v) = K_symN δ a t' x y := by
    intro y
    change K_symN δ a t' x (xorVec y (u (a + (t' + 1)))) = K_symN δ a t' x y
    rw [hu]
    exact K_symN_xor_boundary δ a t' x y
  have hpt : ∀ y : Fin (a + (t' + 1) + 1) → Bool,
      |transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y| ≤
        (transN δ a (t' + 1) x y - K_symN δ a t' x y) +
        (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v)) := by
    intro y
    rw [hshift y]
    have hrew :
        transN δ a (t' + 1) x y - transN δ a (t' + 1) x (xorVec y v) =
        (transN δ a (t' + 1) x y - K_symN δ a t' x y) -
        (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v)) := by
      rw [hKinv y]
      ring
    rw [hrew]
    have hnn1 : 0 ≤ transN δ a (t' + 1) x y - K_symN δ a t' x y :=
      sub_nonneg.mpr (K_symN_le_transN h0 h1 a t' x y)
    have hnn2 : 0 ≤ transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v) :=
      sub_nonneg.mpr (K_symN_le_transN h0 h1 a t' x (xorVec y v))
    calc
      |(transN δ a (t' + 1) x y - K_symN δ a t' x y) -
          (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v))|
          ≤ |transN δ a (t' + 1) x y - K_symN δ a t' x y| +
            |transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v)| := abs_sub _ _
      _ = (transN δ a (t' + 1) x y - K_symN δ a t' x y) +
          (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v)) := by
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  have hsumK : ∑ y : Fin (a + (t' + 1) + 1) → Bool, K_symN δ a t' x y = 4 * δ ^ 2 :=
    sum_K_symN δ a t' x
  calc
    ∑ y : Fin (a + (t' + 1) + 1) → Bool,
        |transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y|
        ≤ ∑ y : Fin (a + (t' + 1) + 1) → Bool,
            ((transN δ a (t' + 1) x y - K_symN δ a t' x y) +
             (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v))) :=
          Finset.sum_le_sum fun y _ => hpt y
    _ = (∑ y : Fin (a + (t' + 1) + 1) → Bool,
            (transN δ a (t' + 1) x y - K_symN δ a t' x y)) +
        (∑ y : Fin (a + (t' + 1) + 1) → Bool,
            (transN δ a (t' + 1) x (xorVec y v) - K_symN δ a t' x (xorVec y v))) :=
          Finset.sum_add_distrib
    _ = 2 * ∑ y : Fin (a + (t' + 1) + 1) → Bool,
            (transN δ a (t' + 1) x y - K_symN δ a t' x y) := by
          rw [sum_xorVec v (fun y => transN δ a (t' + 1) x y - K_symN δ a t' x y)]
          ring
    _ = 2 * (1 - 4 * δ ^ 2) := by
          rw [Finset.sum_sub_distrib, sum_transN, hsumK]

-- Step 8: Contraction of tv across dyadic levels

private lemma tv_contract {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (a t' : ℕ)
    (hu : u (a + (t' + 1)) = boundaryMask (a + t')) :
    tv δ id xorGate (a + (t' + 1)) ≤ (1 - 4 * δ ^ 2) * tv δ id xorGate a := by
  let μp : (Fin (a + 1) → Bool) → ℝ :=
    fun x => max (law δ id xorGate a true x - law δ id xorGate a false x) 0
  let μm : (Fin (a + 1) → Bool) → ℝ :=
    fun x => max (law δ id xorGate a false x - law δ id xorGate a true x) 0
  have hμp_nn : ∀ x, 0 ≤ μp x := fun x => le_max_right _ _
  have hμm_eq : ∀ x, μm x = μp (xorVec x (u a)) := by
    intro x
    dsimp [μp, μm]
    have h1e : law δ id xorGate a true (xorVec x (u a)) = law δ id xorGate a false x := by
      rw [law_true_eq_law_false_xor, xorVec_xorVec]
    have h2e : law δ id xorGate a false (xorVec x (u a)) = law δ id xorGate a true x :=
      (law_true_eq_law_false_xor δ a x).symm
    rw [h1e, h2e]
  have hdecomp : ∀ x,
      law δ id xorGate a true x - law δ id xorGate a false x = μp x - μm x := by
    intro x
    dsimp [μp, μm]
    rcases le_total (law δ id xorGate a false x) (law δ id xorGate a true x) with hle | hle
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      ring
  have habs_decomp : ∀ x,
      |law δ id xorGate a true x - law δ id xorGate a false x| = μp x + μm x := by
    intro x
    dsimp [μp, μm]
    rcases le_total (law δ id xorGate a false x) (law δ id xorGate a true x) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle),
        max_eq_right (sub_nonpos.mpr hle), add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle),
        max_eq_left (sub_nonneg.mpr hle), zero_add, neg_sub]
  have hsum_μp : ∑ x : Fin (a + 1) → Bool, μp x = tv δ id xorGate a := by
    unfold tv
    simp_rw [habs_decomp]
    rw [Finset.sum_add_distrib]
    simp_rw [hμm_eq]
    rw [sum_xorVec (u a) μp]
    ring
  have hdiff : ∀ y : Fin (a + (t' + 1) + 1) → Bool,
      law δ id xorGate (a + (t' + 1)) true y - law δ id xorGate (a + (t' + 1)) false y =
      ∑ x : Fin (a + 1) → Bool,
        μp x * (transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y) := by
    intro y
    rw [law_add, law_add, ← Finset.sum_sub_distrib]
    have h1s :
        ∑ x : Fin (a + 1) → Bool,
          (law δ id xorGate a true x * transN δ a (t' + 1) x y -
           law δ id xorGate a false x * transN δ a (t' + 1) x y) =
        (∑ x : Fin (a + 1) → Bool, μp x * transN δ a (t' + 1) x y) -
        (∑ x : Fin (a + 1) → Bool, μm x * transN δ a (t' + 1) x y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sub_mul, hdecomp x, sub_mul]
    rw [h1s]
    have h2s :
        ∑ x : Fin (a + 1) → Bool, μm x * transN δ a (t' + 1) x y =
        ∑ x : Fin (a + 1) → Bool, μp x * transN δ a (t' + 1) (xorVec x (u a)) y := by
      rw [← sum_xorVec (u a) (fun x => μm x * transN δ a (t' + 1) x y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hμm_eq, xorVec_xorVec]
    rw [h2s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  have hbound :
      ∑ y : Fin (a + (t' + 1) + 1) → Bool,
        |law δ id xorGate (a + (t' + 1)) true y - law δ id xorGate (a + (t' + 1)) false y| ≤
      2 * (1 - 4 * δ ^ 2) * tv δ id xorGate a := by
    calc
      ∑ y : Fin (a + (t' + 1) + 1) → Bool,
          |law δ id xorGate (a + (t' + 1)) true y - law δ id xorGate (a + (t' + 1)) false y|
          = ∑ y : Fin (a + (t' + 1) + 1) → Bool,
              |∑ x : Fin (a + 1) → Bool,
                μp x * (transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y)| := by
            refine Finset.sum_congr rfl fun y _ => by rw [hdiff y]
      _ ≤ ∑ y : Fin (a + (t' + 1) + 1) → Bool,
            ∑ x : Fin (a + 1) → Bool,
              |μp x * (transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y)| := by
            exact Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin (a + (t' + 1) + 1) → Bool,
            ∑ x : Fin (a + 1) → Bool,
              μp x * |transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y| := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hμp_nn x)]
      _ = ∑ x : Fin (a + 1) → Bool,
            μp x * ∑ y : Fin (a + (t' + 1) + 1) → Bool,
              |transN δ a (t' + 1) x y - transN δ a (t' + 1) (xorVec x (u a)) y| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]
      _ ≤ ∑ x : Fin (a + 1) → Bool, μp x * (2 * (1 - 4 * δ ^ 2)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact mul_le_mul_of_nonneg_left (transN_shift_l1_le h0 h1 a t' hu x) (hμp_nn x)
      _ = 2 * (1 - 4 * δ ^ 2) * tv δ id xorGate a := by
            rw [← Finset.sum_mul, hsum_μp]
            ring
  unfold tv at hbound ⊢
  linarith

private lemma u_eq_boundaryMask_of_two_pow {a t' n : ℕ} (hpow : a + (t' + 1) = 2 ^ n) :
    u (a + (t' + 1)) = boundaryMask (a + t') := by
  funext j
  unfold u boundaryMask
  have hiff : ∀ m : ℕ, m ≤ a + (t' + 1) →
      (Odd ((a + (t' + 1)).choose m) ↔ m = 0 ∨ m = a + t' + 1) := by
    intro m hm
    have hm' : m ≤ 2 ^ n := hpow ▸ hm
    have h := odd_choose_two_pow n hm'
    rw [← hpow] at h
    exact h
  exact decide_eq_decide.mpr (hiff (j : ℕ) (by omega))

private lemma tv_two_pow_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (m : ℕ) :
    tv δ id xorGate (2 ^ m) ≤ (1 - 4 * δ ^ 2) ^ m := by
  have h0' : 0 ≤ δ := h0.le
  have h1' : δ ≤ 1 / 2 := h1.le
  have h1'' : δ ≤ 1 := by linarith
  have hbase_nn : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  induction m with
  | zero =>
    calc
      tv δ id xorGate (2 ^ 0) = tv δ id xorGate 1 := by norm_num
      _ ≤ tv δ id xorGate 0 := tv_antitone h0' h1'' id xorGate (by omega)
      _ = 1 := tv_zero δ id xorGate
      _ = (1 - 4 * δ ^ 2) ^ 0 := by norm_num
  | succ m ih =>
    let a : ℕ := 2 ^ m
    let t' : ℕ := 2 ^ m - 1
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : a + (t' + 1) = 2 ^ (m + 1) := by
      dsimp [a, t']
      rw [Nat.sub_add_cancel hpos, pow_succ, mul_two]
    have hu : u (a + (t' + 1)) = boundaryMask (a + t') :=
      u_eq_boundaryMask_of_two_pow hpow
    have hc := tv_contract h0' h1' a t' hu
    rw [hpow] at hc
    calc
      tv δ id xorGate (2 ^ (m + 1))
          ≤ (1 - 4 * δ ^ 2) * tv δ id xorGate (2 ^ m) := hc
      _ ≤ (1 - 4 * δ ^ 2) * (1 - 4 * δ ^ 2) ^ m :=
            mul_le_mul_of_nonneg_left ih hbase_nn
      _ = (1 - 4 * δ ^ 2) ^ (m + 1) := by ring

-- Step 9: Convergence to 0

theorem tendsto_xor {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Filter.Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a c => a ^^ c)) Filter.atTop (nhds 0) := by
  change Filter.Tendsto (tv δ id xorGate) Filter.atTop (nhds 0)
  have h0' : 0 ≤ δ := h0.le
  have h1'' : δ ≤ 1 := by linarith
  have hr0 : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  have hr1 : 1 - 4 * δ ^ 2 < 1 := by nlinarith
  have hpow_lim : Filter.Tendsto (fun m : ℕ => (1 - 4 * δ ^ 2) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  rw [Metric.tendsto_atTop] at hpow_lim ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := hpow_lim ε hε
  refine ⟨2 ^ m, fun k hk => ?_⟩
  have htv_nn : 0 ≤ tv δ id xorGate k := tv_nonneg δ id xorGate k
  have htv_le : tv δ id xorGate k ≤ (1 - 4 * δ ^ 2) ^ m :=
    (tv_antitone h0' h1'' id xorGate hk).trans (tv_two_pow_le h0 h1 m)
  have hm' : (1 - 4 * δ ^ 2) ^ m < ε := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 m)] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn]
  exact lt_of_le_of_lt htv_le hm'

end Arxiv2010Xor

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01390.main := by
  intro δ h0 h1 f₂
  refine Arxiv2010.reduce_to_seven δ f₂
    (Arxiv2010.tendsto_constFalse h0 h1)
    (Arxiv2010.tendsto_projL h0 h1)
    (Arxiv2010.tendsto_negL h0 h1)
    (Arxiv2010Xor.tendsto_xor h0 h1)
    (Arxiv2010.tendsto_of_prob_unk h0 h1 Arxiv2010.asymGate
      (Arxiv2010.DeBruijn.prob_unk_tendsto_asym h0 h1))
    (Arxiv2010.tendsto_of_prob_unk h0 h1 Arxiv2010.nandGate
      (Arxiv2010.DeBruijn.prob_unk_tendsto_nand h0 h1))
    (by
      by_cases hsmall : δ ≤ 1 / 50
      · exact Arxiv2010.tendsto_of_prob_unk h0 h1 Arxiv2010.andGate
          (Arxiv2010.AndSmall.prob_unk_tendsto_and_small h0 hsmall)
      · exact Arxiv2010.tendsto_of_prob_unk h0 h1 Arxiv2010.andGate
          (Arxiv2010.DeBruijn.prob_unk_tendsto_and_hi (le_of_not_ge hsmall) h1))
