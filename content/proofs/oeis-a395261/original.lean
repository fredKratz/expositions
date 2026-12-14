import OMAStatements.S_oeis_a395261

/-!
# The solid-partition growth rate and its self-convolution

The proof uses a finite regularity argument on monotone three-dimensional heights.
Bounded concave slope energies select a scale on which most small cubes are close
to affine. A common record and a short code for the discarded sites allow the
remaining choices to be amplified at every integer scale. The cost outside a
large box is bounded independently by recording column drops in geometric slabs.

The statement is by @olenzma. The convolution section below adapts @Air-crypto's
merged reduction. The growth limit and its positivity are established here
directly. The separate positive lower bound by @dogaozden in PR #218621 is
acknowledged for context.
-/

/-! ## Finite multiscale regularity by a bounded concavity increment. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

def potential (t : ℝ) := t / (1+t)
def defect (u v : ℝ) := (v-u)^2 / ((1+u)^2*(1+v))

lemma defect_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ defect u v := by
  unfold defect
  positivity

lemma defect_formula {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    defect u v = potential u - potential v + (v-u)/(1+u)^2 := by
  unfold defect potential
  field_simp
  ring

variable {P : Type} [Fintype P] [Nonempty P]

lemma defect_average {u : ℝ} {v : P → ℝ} (hu : 0 ≤ u) (hv : ∀ p, 0 ≤ v p)
    (ha : 𝔼 p, v p = u) :
    𝔼 p, defect u (v p) = potential u - 𝔼 p, potential (v p) := by
  calc
    _ = 𝔼 p, (potential u - potential (v p) + (v p-u)/(1+u)^2) :=
      expect_congr rfl (fun p _ ↦ defect_formula hu (hv p))
    _ = _ := by
      rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← expect_div,
        expect_sub_distrib, Fintype.expect_const, ha, sub_self, zero_div, add_zero]

def penalty (P : Type) [Fintype P] (U γ : ℝ) :=
  γ^2 / ((1+U)^2 * (1+(Fintype.card P : ℝ)*U)) / Fintype.card P

lemma penalty_pos (P : Type) [Fintype P] [Nonempty P] {U γ : ℝ}
    (hu : 0 < U) (hg : 0 < γ) : 0 < penalty P U γ := by
  unfold penalty
  positivity

omit [Nonempty P] in
lemma single_le_mean {f : P → ℝ} (h : ∀ p, 0 ≤ f p) (i : P) :
    f i ≤ (Fintype.card P : ℝ) * 𝔼 p, f p := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun p _ ↦ h p) (mem_univ _)

lemma bad_defect {u U γ : ℝ} {v : P → ℝ} (hu : 0 ≤ u) (hv : ∀ p, 0 ≤ v p)
    (ha : 𝔼 p, v p = u) (huU : u ≤ U) (hγ : 0 < γ) {i : P} (hi : γ ≤ |v i-u|) :
    penalty P U γ ≤ 𝔼 p, defect u (v p) := by
  have hcard : 0 < (Fintype.card P : ℝ) := by positivity
  have hb := single_le_mean hv i
  rw [ha] at hb
  have hg : γ^2 ≤ (v i-u)^2 := by
    simpa using pow_le_pow_left₀ hγ.le hi 2
  have h₁ : (1+u)^2 ≤ (1+U)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h₂ : 1+v i ≤ 1+(Fintype.card P : ℝ)*U :=
    add_le_add_right (hb.trans (mul_le_mul_of_nonneg_left huU hcard.le)) _
  have hm : (1+u)^2*(1+v i) ≤ (1+U)^2*(1+(Fintype.card P : ℝ)*U) :=
    mul_le_mul h₁ h₂ (by have := hv i; positivity) (sq_nonneg _)
  unfold penalty
  rw [div_le_iff₀ hcard, mul_comm _ (Fintype.card P : ℝ)]
  apply le_trans _ (single_le_mean (fun p ↦ defect_nonneg hu (hv p)) i)
  exact div_le_div₀ (sq_nonneg _) hg (by have := hv i; positivity) hm

abbrev Slope := Fin 3 → ℝ

def score (v : Slope) := ∑ i, potential (v i)

def loss (u : Slope) (v : P → Slope) := ∑ i, 𝔼 p, defect (u i) (v p i)

def Stable (U γ : ℝ) (u : Slope) (v : P → Slope) : Prop :=
  ∀ i, u i ≤ U ∧ ∀ p, |v p i-u i| < γ

lemma score_zero {u : Slope} (hu : ∀ i, 0 ≤ u i) : 0 ≤ score u :=
  sum_nonneg (fun i _ ↦ by unfold potential; have := hu i; positivity)

lemma score_three {u : Slope} (hu : ∀ i, 0 ≤ u i) : score u ≤ 3 := by
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      unfold potential
      rw [div_le_iff₀ (by have := hu i; positivity)]
      linarith
    _ = _ := by simp

lemma loss_formula {u : Slope} {v : P → Slope} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ p i, 0 ≤ v p i) (ha : ∀ i, 𝔼 p, v p i = u i) :
    loss u v = score u - 𝔼 p, score (v p) := by
  unfold loss score
  rw [expect_sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ ↦ defect_average (hu _) (fun p ↦ hv p i) (ha i))

lemma unstable_cost {u : Slope} {v : P → Slope} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ p i, 0 ≤ v p i) (ha : ∀ i, 𝔼 p, v p i = u i) {U γ : ℝ}
    (hU : 0 < U) (hγ : 0 < γ) [Decidable (Stable U γ u v)] :
    (if Stable U γ u v then (0:ℝ) else 1) ≤
      (∑ i, u i)/U + loss u v / penalty P U γ := by
  have hn (i : Fin 3) : 0 ≤ 𝔼 p, defect (u i) (v p i) :=
    expect_nonneg (fun p _ ↦ defect_nonneg (hu _) (hv _ _))
  have hp := penalty_pos P hU hγ
  have h₁ := div_nonneg (sum_nonneg (s:=univ) (fun i _ ↦ hu i)) hU.le
  have h₂ : 0 ≤ loss u v / penalty P U γ := div_nonneg (sum_nonneg (fun i _ ↦ hn i)) hp.le
  split_ifs with h
  · exact add_nonneg h₁ h₂
  unfold Stable at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  by_cases hb : U < u i
  · have hU' := hb.le.trans (single_le_sum (s:=univ) (fun i _ ↦ hu i) (mem_univ _))
    exact ((one_le_div hU).mpr hU').trans (le_add_of_nonneg_right h₂)
  obtain ⟨p,hp'⟩ := hi (le_of_not_gt hb)
  have hγ' : penalty P U γ ≤ loss u v :=
    (bad_defect (hu i) (fun p ↦ hv p i) (ha i) (le_of_not_gt hb) hγ hp').trans
      (single_le_sum (fun i _ ↦ hn i) (mem_univ _))
  exact ((one_le_div hp).mpr hγ').trans (le_add_of_nonneg_left h₁)

lemma low_drop {s : ℕ → ℝ} {J : ℕ} (hJ : 0 < J) (h0 : s 0 ≤ 3) (h1 : 0 ≤ s J) :
    ∃ t < J, s t - s (t+1) ≤ 3/(J:ℝ) := by
  by_contra! h
  have ht : (∑ _t ∈ range J, (3:ℝ)/J) < ∑ t ∈ range J, (s t - s (t+1)) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne') fun t ht ↦ h t (mem_range.mp ht)
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)] at ht
  linarith

lemma mean_join {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A × B ≃ C) (f : C → ℝ) :
    𝔼 a, 𝔼 b, f (e (a,b)) = 𝔼 c, f c := by
  rw [← Fintype.expect_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl),
    ← univ_product_univ, expect_product]

lemma regular_layer {J : ℕ} (I : ℕ → Type) [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    (join : ∀ t, I t × P ≃ I (t+1)) (g : ∀ t, I t → Slope)
    (hn : ∀ t ≤ J, ∀ x i, 0 ≤ g t x i)
    (hb : ∀ t ≤ J, ∀ i, 𝔼 x, g t x i ≤ 1)
    (ha : ∀ t < J, ∀ x i, 𝔼 p, g (t+1) (join t (x,p)) i = g t x i)
    {U γ α : ℝ} (hU : 0 < U) (hγ : 0 < γ) (hJ : 0 < J)
    (hs : 3/U + (3/(J:ℝ))/penalty P U γ ≤ α) :
    ∃ t < J, ∃ B : Finset (I t), (B.card:ℝ) ≤ α*Fintype.card (I t) ∧
      ∀ x, x ∉ B → Stable U γ (g t x) (fun p ↦ g (t+1) (join t (x,p))) := by
  classical
  let s (t : ℕ) := 𝔼 x, score (g t x)
  have h0 : s 0 ≤ 3 :=
    expect_le univ_nonempty (fun x _ ↦ score_three (hn 0 (Nat.zero_le _) x))
  have h1 : 0 ≤ s J :=
    expect_nonneg (fun x _ ↦ score_zero (hn J le_rfl x))
  obtain ⟨t, ht, hdrop⟩ := low_drop hJ h0 h1
  let q (x : I t) (p : P) := g (t+1) (join t (x,p))
  let a (x : I t) := Stable U γ (g t x) (q x)
  have hq (x : I t) (p : P) (i : Fin 3) : 0 ≤ q x p i := hn (t+1) ht _ _
  have hsum : 𝔼 x, (∑ i, g t x i) ≤ 3 := by
    rw [expect_sum_comm]
    refine (sum_le_sum (fun i _ ↦ hb t ht.le i)).trans ?_
    simp
  have hloss : 𝔼 x, loss (g t x) (q x) ≤ 3/(J:ℝ) := by
    have eh : 𝔼 x, (𝔼 p, score (q x p)) = s (t+1) :=
      mean_join (join t) (fun y ↦ score (g (t+1) y))
    calc
      _ = 𝔼 x, (score (g t x) - 𝔼 p, score (q x p)) :=
        expect_congr rfl (fun x _ ↦ loss_formula (hn t ht.le x) (hq x) (ha t ht x))
      _ = s t - s (t+1) := by rw [expect_sub_distrib, eh]
      _ ≤ _ := hdrop
  have hbad : 𝔼 x, (if ¬a x then (1:ℝ) else 0) ≤ α := by
    calc
      _ ≤ 𝔼 x, ((∑ i, g t x i)/U + loss (g t x) (q x) / penalty P U γ) := by
        apply expect_le_expect
        intro x _
        rw [ite_not]
        exact unstable_cost (hn t ht.le x) (hq x) (ha t ht x) hU hγ
      _ ≤ α := by
        rw [expect_add_distrib, ← expect_div, ← expect_div]
        exact (add_le_add (div_le_div_of_nonneg_right hsum hU.le)
          (div_le_div_of_nonneg_right hloss (penalty_pos P hU hγ).le)).trans hs
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ (by positivity)] at hbad
  refine ⟨t, ht, univ.filter (fun x ↦ ¬a x), hbad, fun x hx ↦ ?_⟩
  exact Classical.byContradiction (fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, h⟩))

end
end SolidRate

/-! ## Three-dimensional differences and regularity on nested grids. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

abbrev Axis := Fin 3
abbrev Pt := Axis → ℕ
abbrev Cube (m : ℕ) := Axis → Fin m
abbrev val {m : ℕ} (x : Cube m) : Pt := fun i ↦ (x i).val

@[simp] lemma card_cube (m : ℕ) : Fintype.card (Cube m) = m^3 := by
  simp [Cube, Axis]

def grid (m n : ℕ) : Cube m × Cube n ≃ Cube (m*n) :=
  (Equiv.arrowProdEquivProdArrow Axis (fun _ ↦ Fin m) (fun _ ↦ Fin n)).symm.trans
    (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)

@[simp] lemma val_grid {m n : ℕ} (x : Cube m) (y : Cube n) :
    val (grid m n (x,y)) = n • val x + val y := by
  funext i
  change (y i).val + n * (x i).val = n • (x i).val + (y i).val
  simp [add_comm]

def gridTo (m n c : ℕ) (h : c = m*n) : Cube m × Cube n ≃ Cube c :=
  (grid m n).trans (Equiv.piCongrRight fun _ ↦ finCongr h.symm)

@[simp] lemma val_gridTo {m n c : ℕ} (h : c = m*n) (x : Cube m) (y : Cube n) :
    val (gridTo m n c h (x,y)) = n • val x + val y :=
  val_grid x y

def exchange (m : ℕ) (i : Axis) : Cube m × Fin m ≃ Cube m × Fin m where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

lemma axis_mean {m : ℕ} [NeZero m] (i : Axis) (f : Cube m → ℝ) :
    𝔼 x, (𝔼 j, f (Function.update x i j)) = 𝔼 x, f x := by
  have h := mean_join (exchange m i) (fun p ↦ f p.1)
  have h' := mean_join (Equiv.refl (Cube m × Fin m)) (fun p ↦ f p.1)
  rw [← h'] at h
  change 𝔼 x, 𝔼 j, f (Function.update x i j) = 𝔼 x, 𝔼 _j : Fin m, f x at h
  simpa only [Fintype.expect_const] using h

def average (H : Pt → ℝ) (a : Pt) (l : ℕ) : ℝ :=
  𝔼 x : Cube l, H (a + val x)

def face (H : Pt → ℝ) (a : Pt) (l : ℕ) (i : Axis) : ℝ :=
  𝔼 x : Cube l, H (a + Function.update (val x) i 0)

def delta (H : Pt → ℝ) (i : Axis) (z : Pt) : ℝ := H z - H (z + Pi.single i 1)

def grad (H : Pt → ℝ) (a : Pt) (l : ℕ) : Slope :=
  fun i ↦ average (delta H i) a l

lemma grad_nonneg {H : Pt → ℝ} (hh : Antitone H) (a : Pt) (l : ℕ) (i : Axis) :
    0 ≤ grad H a l i := by
  apply expect_nonneg
  exact fun x _ ↦ sub_nonneg.mpr (hh (fun j ↦ Nat.le_add_right _ _))

lemma translate {l : ℕ} (x : Cube l) (i : Axis) (k r : ℕ) :
    Function.update (val x) i k + Pi.single i r = Function.update (val x) i (k+r) := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma val_update {l : ℕ} (x : Cube l) (i : Axis) (k : Fin l) :
    val (Function.update x i k) = Function.update (val x) i k.val := by
  ext j
  by_cases h : j = i <;> simp [val, h]

lemma axis_telescope {l : ℕ} (x : Cube l) (i : Axis) (a : Pt) (H : Pt → ℝ) :
    ∑ k : Fin l, delta H i (a + val (Function.update x i k)) =
      H (a + Function.update (val x) i 0) -
      H (a + Pi.single i l + Function.update (val x) i 0) := by
  let f := fun k : ℕ ↦ H (a + Function.update (val x) i k)
  calc
    _ = ∑ k : Fin l, (f k.val - f (k.val+1)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [delta, val_update, add_assoc, translate]
    _ = f 0 - f l := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k+1)), sum_range_sub']
    _ = _ := by rw [add_right_comm, add_assoc a (Function.update _ _ _), translate, zero_add]

lemma grad_face {l : ℕ} [NeZero l] (i : Axis) (a : Pt) (H : Pt → ℝ) :
    (l : ℝ)*grad H a l i = face H a l i - face H (a + Pi.single i l) l i := by
  unfold grad average face
  rw [← axis_mean i (fun x : Cube l ↦ delta H i (a + val x)), mul_expect, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ ↦ ?_
  conv_lhs => lhs; rw [← Fintype.card_fin l]
  rw [Fintype.card_mul_expect]
  exact axis_telescope x i a H

lemma face_bounds {H : Pt → ℝ} (hh : Antitone H) (i : Axis) (a : Pt) (l : ℕ) :
    face H (a + Pi.single i l) l i ≤ average H a l ∧ average H a l ≤ face H a l i := by
  constructor
  · apply expect_le_expect
    intro x _
    apply hh
    intro j
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self, add_zero]
      exact Nat.add_le_add_left (x i).isLt.le _
    · simp [h]
  · apply expect_le_expect
    intro x _
    apply hh
    intro j
    by_cases h : j = i <;> simp [h]

lemma split_average (H : Pt → ℝ) (a : Pt) (m n : ℕ) :
    𝔼 x : Cube m, average H (a + n • val x) n = average H a (m*n) := by
  unfold average
  rw [← mean_join (grid m n) (fun y ↦ H (a + val y))]
  simp only [val_grid, add_assoc]

lemma split_grad (H : Pt → ℝ) (a : Pt) (m n : ℕ) (i : Axis) :
    𝔼 x : Cube m, grad H (a + n • val x) n i = grad H a (m*n) i :=
  split_average (delta H i) a m n

lemma grad_one {H : Pt → ℝ} {M : ℕ} [NeZero M] (h0 : ∀ z, 0 ≤ H z)
    (h1 : ∀ z, H z ≤ M) (i : Axis) : grad H 0 M i ≤ 1 := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hleft : face H 0 M i ≤ M := expect_le univ_nonempty (fun _ _ ↦ h1 _)
  have hright : 0 ≤ face H (0 + Pi.single i M) M i := expect_nonneg (fun _ _ ↦ h0 _)
  rw [← mul_le_mul_iff_right₀ hp, grad_face, mul_one]
  linarith

def depth (d J N t : ℕ) := d^(J-t)*N

lemma depth_split {d J N t : ℕ} (ht : t < J) :
    depth d J N t = d*depth d J N (t+1) := by
  have he : J-t = J-(t+1)+1 := by omega
  unfold depth
  rw [he, pow_succ']
  ac_rfl

lemma depth_mul {d J N t : ℕ} (ht : t ≤ J) :
    d^t*depth d J N t = d^J*N := by
  unfold depth
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]

def field (H : Pt → ℝ) (d J N t : ℕ) (x : Cube (d^t)) : Slope :=
  grad H (depth d J N t • val x) (depth d J N t)

theorem cube_regular {H : Pt → ℝ} {d J N : ℕ} [NeZero d] [NeZero N] (hh : Antitone H)
    (h0 : ∀ z, 0 ≤ H z) (h1 : ∀ z, H z ≤ (d^J*N:ℕ))
    {U γ α : ℝ} (hU : 0 < U) (hγ : 0 < γ) (hJ : 0 < J)
    (hs : 3/U + (3/(J:ℝ))/penalty (Cube d) U γ ≤ α) :
    ∃ t < J, ∃ B : Finset (Cube (d^t)), (B.card:ℝ) ≤ α*Fintype.card (Cube (d^t)) ∧
      ∀ x, x ∉ B → Stable U γ (field H d J N t x)
        (fun p : Cube d ↦ grad H (depth d J N t • val x + depth d J N (t+1) • val p)
          (depth d J N (t+1))) := by
  let e (t : ℕ) := gridTo (d^t) d (d^(t+1)) (pow_succ _ _)
  have he (t : ℕ) (ht : t < J) (x : Cube (d^t)) (p : Cube d) :
      field H d J N (t+1) (e t (x,p)) =
        grad H (depth d J N t • val x + depth d J N (t+1) • val p) (depth d J N (t+1)) := by
    unfold field e
    rw [val_gridTo, smul_add, smul_smul, mul_comm, ← depth_split ht]
  have hn (t : ℕ) (_ : t ≤ J) (x : Cube (d^t)) (i : Axis) : 0 ≤ field H d J N t x i :=
    grad_nonneg hh _ _ _
  have hb (t : ℕ) (ht : t ≤ J) (i : Axis) : 𝔼 x, field H d J N t x i ≤ 1 := by
    have h := split_grad H 0 (d^t) (depth d J N t) i
    simp only [zero_add, depth_mul ht] at h
    exact h.le.trans (grad_one h0 h1 i)
  have ha (t : ℕ) (ht : t < J) (x : Cube (d^t)) (i : Axis) :
      𝔼 p, field H d J N (t+1) (e t (x,p)) i = field H d J N t x i := by
    simp only [he t ht, split_grad, ← depth_split ht]
    rfl
  obtain ⟨t, ht, B, hB, hgood⟩ :=
    regular_layer (fun t ↦ Cube (d^t)) e (field H d J N) hn hb ha hU hγ hJ hs
  refine ⟨t, ht, B, hB, fun x hx ↦ ?_⟩
  simpa only [he t ht] using hgood x hx

end
end SolidRate

/-! ## From child averages to a uniform affine estimate on interior blocks. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

def Below (z : Pt) (d : ℕ) := ∀ i, z i < d

def dot (b : Slope) (z : Pt) := ∑ i, b i * (z i : ℝ)

@[simp] lemma dot_zero (b : Slope) : dot b 0 = 0 := by simp [dot]
lemma dot_add (b : Slope) (x y : Pt) : dot b (x+y) = dot b x + dot b y := by
  simp [dot, mul_add, sum_add_distrib]
lemma dot_smul (b : Slope) (l : ℕ) (x : Pt) : dot b (l • x) = (l:ℝ)*dot b x := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by simp; ring
@[simp] lemma dot_single (b : Slope) (i : Axis) (k : ℕ) :
    dot b (Pi.single i k) = b i*k := by
  unfold dot
  rw [sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

lemma dot_mono {b : Slope} (hb : ∀ i, 0 ≤ b i) {x y : Pt} (h : x ≤ y) :
    dot b x ≤ dot b y :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (hb i)

lemma dot_near {b : Slope} {U : ℝ} (hb : ∀ i, 0 ≤ b i) (hU : ∀ i, b i ≤ U)
    {z w : Pt} {s : ℕ} (h : ∀ i, z i ≤ w i + s) :
    dot b z ≤ dot b w + 3*(s:ℝ)*U := by
  calc
    _ ≤ ∑ i, (b i*(w i:ℝ) + (s:ℝ)*U) := by
      apply sum_le_sum
      intro i _
      have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (h i)) (hb i)
      rw [Nat.cast_add, mul_add] at hl
      rw [mul_comm (s:ℝ)]
      exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hU i) (by positivity)) _)
    _ = _ := by simp [sum_add_distrib, dot]; ring

def child (a : Pt) (l : ℕ) (j : Pt) : Pt := a + l • j

lemma child_ax (a j : Pt) (l : ℕ) (i : Axis) (k : ℕ) :
    child a l (j + Pi.single i k) = child a l j + Pi.single i (l*k) := by
  ext h
  by_cases e : h = i <;> simp [child, e, add_assoc]

lemma below_part {j : Pt} {d : ℕ} {i : Axis} {k : ℕ}
    (h : Below (j + Pi.single i k) d) {r : ℕ} (hr : r ≤ k) :
    Below (j + Pi.single i r) d := by
  intro a
  specialize h a
  by_cases e : a = i
  · subst a; simp only [Pi.add_apply, Pi.single_eq_same] at h ⊢; omega
  · simpa [e] using h

def Uniform (H : Pt → ℝ) (a : Pt) (l d : ℕ) (b : Slope) (U γ : ℝ) :=
  (∀ i, b i ≤ U) ∧ ∀ j, Below j d → ∀ i, |grad H (child a l j) l i - b i| < γ

lemma Uniform.of_stable {H : Pt → ℝ} {a : Pt} {l d : ℕ} {b : Slope} {U γ : ℝ}
    (h : Stable U γ b (fun p : Cube d ↦ grad H (a + l • val p) l)) :
    Uniform H a l d b U γ :=
  ⟨fun i ↦ (h i).1, fun j hj i ↦ (h i).2 (fun k ↦ ⟨j k, hj k⟩)⟩

section
variable {H : Pt → ℝ} {a : Pt} {l d : ℕ} [NeZero l] {b : Slope} {U γ : ℝ}

lemma Uniform.walk_face (h : Uniform H a l d b U γ) {j : Pt} {i : Axis} {k : ℕ}
    (hk : Below (j + Pi.single i k) d) :
    |face H (child a l (j + Pi.single i k)) l i - face H (child a l j) l i +
      (l:ℝ)*b i*k| ≤ (k:ℝ)*l*γ := by
  let c (r : ℕ) := child a l (j + Pi.single i r)
  let f (r : ℕ) := face H (c r) l i + (l:ℝ)*b i*r
  have hs (r : ℕ) (hr : r ∈ range k) : |f (r+1)-f r| ≤ (l:ℝ)*γ := by
    have hc : c (r+1) = c r + Pi.single i l := by
      unfold c
      rw [child_ax, child_ax]
      ext m
      by_cases e : m = i <;> simp [e, mul_add, add_assoc]
    have he : f (r+1)-f r = -((l:ℝ)*(grad H (c r) l i - b i)) := by
      unfold f
      rw [mul_sub, grad_face, hc, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, abs_neg, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (h.2 _ (below_part hk (mem_range.mp hr).le) i).le (by positivity)
  have ht := (abs_sum_le_sum_abs (fun r ↦ f (r+1) - f r) (range k)).trans
    (sum_le_sum hs)
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at ht
  simpa only [f, c, Nat.cast_zero, mul_zero, Pi.single_zero, add_zero, sub_zero,
    sub_add_eq_add_sub, mul_assoc] using ht

lemma Uniform.face_error (h : Uniform H a l d b U γ) (hh : Antitone H) (hg : γ ≤ 1)
    {j : Pt} (hj : Below j d) (i : Axis) :
    |average H (child a l j) l - face H (child a l j) l i| ≤ (l:ℝ)*(U+1) := by
  obtain ⟨h0,h1⟩ := face_bounds hh i (child a l j) l
  have hc : grad H (child a l j) l i ≤ U+1 := by
    linarith [(abs_lt.mp (h.2 j hj i)).2, h.1 i]
  have hu := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
  rw [grad_face] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

lemma Uniform.walk (h : Uniform H a l d b U γ) (hh : Antitone H) (hp : 0 ≤ γ) (hg : γ ≤ 1)
    {j : Pt} {i : Axis} {k : ℕ} (hk : Below (j + Pi.single i k) d) :
    |average H (child a l (j + Pi.single i k)) l - average H (child a l j) l +
      (l:ℝ)*b i*k| ≤ (d:ℝ)*l*γ + 2*l*(U+1) := by
  have hj : Below j d := by simpa using below_part hk (Nat.zero_le k)
  have hd : k ≤ d := by
    have hki := hk i
    simp at hki
    omega
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hd) (Nat.cast_nonneg l)) hp
  have h₁ := abs_le.mp (h.walk_face hk)
  have h₂ := abs_le.mp (h.face_error hh hg hj i)
  have h₃ := abs_le.mp (h.face_error hh hg hk i)
  rw [abs_le]
  constructor <;> linarith

lemma Uniform.cube_average (h : Uniform H a l d b U γ) (hh : Antitone H)
    (hp : 0 ≤ γ) (hg : γ ≤ 1) {j : Pt} (hj : Below j d) :
    |average H (child a l j) l - average H a l + dot b (l • j)| ≤
      3*(d:ℝ)*l*γ + 6*l*(U+1) := by
  let j₁ : Pt := Pi.single 0 (j 0)
  let j₂ : Pt := j₁ + Pi.single 1 (j 1)
  have hj₁ : Below (0 + Pi.single (0 : Axis) (j 0)) d := by
    intro i
    have := hj i
    by_cases hi : i = 0 <;> simp [hi] at this ⊢ <;> omega
  have hj₂ : Below (j₁ + Pi.single 1 (j 1)) d := by
    intro i
    have := hj i
    fin_cases i <;> simp [j₁] at this ⊢ <;> omega
  have he : j₂ + Pi.single 2 (j 2) = j := by
    ext i
    fin_cases i <;> simp [j₂,j₁]
  have hj₃ : Below (j₂ + Pi.single 2 (j 2)) d := he.symm ▸ hj
  have h₁ := h.walk hh hp hg hj₁
  have h₂ := h.walk hh hp hg hj₂
  have h₃ := h.walk hh hp hg hj₃
  rw [he] at h₃
  have hz : child a l 0 = a := by simp [child]
  rw [hz, zero_add] at h₁
  have hdot : dot b (l • j) = (l:ℝ) * (b 0 * j 0 + b 1 * j 1 + b 2 * j 2) := by
    rw [dot_smul]
    conv_lhs => rhs; arg 2; rw [← he]
    simp [dot_add, j₁, j₂]
  rw [hdot, abs_le]
  rw [abs_le] at h₁ h₂ h₃
  unfold j₂ j₁ at *
  constructor <;> linarith

lemma sandwich {z j k : Pt} (hh : Antitone H)
    (hj : ∀ i, l*j i + l ≤ z i) (hk : ∀ i, z i ≤ l*k i) :
    average H (child a l k) l ≤ H (a+z) ∧ H (a+z) ≤ average H (child a l j) l := by
  constructor
  · refine expect_le univ_nonempty (fun x _ ↦ hh ?_)
    intro i
    simp only [child, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Nat.add_le_add_left (hk i) _).trans (Nat.le_add_right _ _)
  · refine le_expect univ_nonempty (fun x _ ↦ hh ?_)
    intro i
    simp only [child, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : val x i < l := (x i).isLt
    have := hj i
    omega

def Interior (l d : ℕ) (z : Pt) := ∀ i, l ≤ z i ∧ z i + l < l*d

lemma bracket {z : Pt} (hz : Interior l d z) :
    ∃ j k : Pt, Below j d ∧ Below k d ∧ (∀ i, l*j i + l ≤ z i) ∧
      (∀ i, z i ≤ l*k i) ∧ (∀ i, z i ≤ l*j i + 2*l) ∧ (∀ i, l*k i ≤ z i + 2*l) := by
  let f (i : Axis) := z i / l
  have hl := NeZero.pos l
  have h1 (i : Axis) : 1 ≤ f i := (Nat.le_div_iff_mul_le hl).mpr (by simpa using (hz i).1)
  have h2 (i : Axis) : l*f i ≤ z i := Nat.mul_div_le _ _
  have h3 (i : Axis) : z i < l*(f i+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have h4 (i : Axis) : f i + 1 < d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=l)
    rw [mul_add, mul_one]
    exact (Nat.add_le_add_right (h2 i) _).trans_lt (hz i).2
  have h5 (i : Axis) : l*(f i - 1) + l = l*f i := by
    conv_lhs => rhs; rw [← mul_one l]
    rw [← mul_add, Nat.sub_add_cancel (h1 i)]
  refine ⟨fun i ↦ f i - 1, fun i ↦ f i + 1, fun i ↦ ?_, h4, fun i ↦ ?_,
    fun i ↦ (h3 i).le, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := h4 i
    dsimp only
    omega
  · rw [h5 i]; exact h2 i
  · dsimp only
    have h := h3 i
    rw [mul_add, mul_one] at h
    have := h5 i
    omega
  · rw [mul_add, mul_one]
    have := h2 i
    omega

theorem Uniform.affine (h : Uniform H a l d b U γ) (hh : Antitone H)
    (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ γ) (hg : γ ≤ 1) {z : Pt} (hz : Interior l d z) :
    |H (a + z) - (average H a l - dot b z)| ≤ 3*(d:ℝ)*l*γ + 12*l*(U+1) := by
  obtain ⟨j,k,hj,hk,hl,hr,he,hf⟩ := bracket hz
  obtain ⟨hs,ht⟩ := sandwich (a:=a) hh hl hr
  have ha := abs_le.mp (h.cube_average hh hp hg hj)
  have hc := abs_le.mp (h.cube_average hh hp hg hk)
  have h₁ := dot_near (w:=l • j) (s:=2*l) hb h.1 (z:=z) (by simpa using he)
  have h₂ := dot_near (z:=l • k) (s:=2*l) hb h.1 (w:=z) (by simpa using hf)
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) l]

def Inner {R : ℕ} (p : Cube R) := ∀ i, 0 < val p i ∧ val p i + 1 < R

lemma medium_interior {R : ℕ} (p : Cube R) (hp : Inner p) (u : Cube (R*l)) :
    Interior l (R*R) ((R*l) • val p + val u) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hu : val u i < R*l := (u i).isLt
  have hl := NeZero.pos l
  have hr : 0 < R := lt_trans (hp i).1 (p i).isLt
  have hc : l ≤ R*l := Nat.le_mul_of_pos_left _ hr
  have h₁ := hc.trans (Nat.le_mul_of_pos_right (R*l) (hp i).1)
  have h₂ := Nat.mul_le_mul_left (R*l) (show val p i + 2 ≤ R from (hp i).2)
  rw [mul_add, show R*l*R = l*(R*R) by ring] at h₂
  omega

theorem Uniform.medium (h : Uniform H a l d b U γ) (hh : Antitone H)
    (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ γ) (hg : γ ≤ 1)
    {R : ℕ} (hd : d = R*R) (p : Cube R) (hi : Inner p) (u : Cube (R*l)) :
    |H (child a (R*l) (val p) + val u) -
      (average H a l - dot b ((R*l) • val p) - dot b (val u))| ≤
      3*(d:ℝ)*l*γ + 12*l*(U+1) := by
  subst d
  have ha := h.affine hh hb hp hg (medium_interior p hi u)
  rw [dot_add, ← add_assoc, ← sub_sub] at ha
  exact ha

end
end
end SolidRate

/-! ## Injective amplification with separate staircase corrections at two scales. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

abbrev Height := Pt → ℕ

def mass (M : ℕ) (H : Height) : ℕ := ∑ x : Cube M, H (val x)

def Core (M W : ℕ) (H : Height) : Prop :=
  Antitone H ∧ (∀ x, H x ≤ M) ∧ (∀ x, ¬Below x M → H x = 0) ∧ mass M H ≤ W

variable {m T L : ℕ}

def blockEquiv (m T L : ℕ) : Cube m × Cube T × Cube L ≃ Cube (m*(T*L)) :=
  (Equiv.prodCongr (Equiv.refl _) (grid T L)).trans (grid m (T*L))

def block (q : Cube m) (i : Cube T) (u : Cube L) := blockEquiv m T L (q,i,u)

lemma blocks (z : Cube (m*(T*L))) : ∃ q i u, block q i u = z := by
  obtain ⟨⟨q,i,u⟩, hz⟩ := (blockEquiv m T L).surjective z
  exact ⟨q,i,u,hz⟩

lemma val_block (q : Cube m) (i : Cube T) (u : Cube L) :
    val (block q i u) = (T*L) • val q + (L • val i + val u) := by
  change val (grid m (T*L) (q,grid T L (i,u))) = _
  rw [val_grid, val_grid]

def coarsen (n : ℕ) (z : Pt) : Pt := fun i ↦ z i / n

lemma val_inj {n : ℕ} {x y : Cube n} (h : val x = val y) : x = y :=
  funext (fun i ↦ Fin.ext (congrFun h i))

lemma below_val {n : ℕ} (x : Cube n) : Below (val x) n := fun i ↦ (x i).isLt

lemma coarsen_mono {n : ℕ} : Monotone (coarsen n) :=
  fun _ _ h i ↦ Nat.div_le_div_right (h i)

lemma coarsen_grid {r n : ℕ} [NeZero n] (x : Cube r) (y : Cube n) :
    coarsen n (val (grid r n (x,y))) = val x := by
  ext i
  change ((y i).val + n*(x i).val) / n = (x i).val
  rw [Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt (y i).isLt, zero_add]

lemma coarsen_macro [NeZero T] [NeZero L] (q : Cube m) (i : Cube T) (u : Cube L) :
    coarsen (T*L) (val (block q i u)) = val q := coarsen_grid q (grid T L (i,u))

lemma coarsen_micro [NeZero L] (q : Cube m) (i : Cube T) (u : Cube L) :
    coarsen L (val (block q i u)) = T • val q + val i := by
  ext j
  unfold coarsen
  rw [val_block]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show T*L*val q j + (L*val i j + val u j) = val u j + L*(T*val q j + val i j)
    by ring, Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt (u j).isLt, zero_add]

lemma coarsen_old [NeZero T] (q : Cube m) (i : Cube T) (u : Cube L) :
    coarsen T (val (block q i u)) = L • val q + coarsen T (val (grid T L (i,u))) := by
  ext j
  unfold coarsen
  rw [val_block, val_grid]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, add_comm (T * _), Nat.add_mul_div_left _ _ (NeZero.pos _), add_comm]

lemma below_old [NeZero T] (i : Cube T) (u : Cube L) :
    Below (coarsen T (val (grid T L (i,u)))) L := by
  intro j
  apply (Nat.div_lt_iff_lt_mul (NeZero.pos T)).mpr
  conv_rhs => rw [mul_comm]
  exact (grid T L (i,u) j).isLt

lemma block_order [NeZero T] [NeZero L] {q q' : Cube m} {i i' : Cube T} {u u' : Cube L}
    (h : block q i u ≤ block q' i' u') :
    val q ≤ val q' ∧ T • val q + val i ≤ T • val q' + val i' ∧
    (q = q' → i = i' → val u ≤ val u') := by
  have hx : val (block q i u) ≤ val (block q' i' u') := h
  have h₁ := coarsen_mono (n:=T*L) hx
  have h₂ := coarsen_mono (n:=L) hx
  rw [coarsen_macro, coarsen_macro] at h₁
  rw [coarsen_micro, coarsen_micro] at h₂
  refine ⟨h₁,h₂,?_⟩
  rintro rfl rfl
  rw [val_block, val_block] at hx
  intro j
  exact Nat.le_of_add_le_add_left (Nat.le_of_add_le_add_left (hx j))

def stairs (n : ℕ) (x : Pt) : ℤ := 3*n - ∑ j, (x j:ℤ)

lemma stairs_bounds {n : ℕ} {x : Pt} (h : Below x n) :
    0 ≤ stairs n x ∧ stairs n x ≤ 3*n := by
  unfold stairs
  have h₁ : (∑ j, (x j:ℤ)) ≤ ∑ _j : Axis, (n:ℤ) :=
    sum_le_sum fun j _ ↦ Int.ofNat_le.mpr (h j).le
  have h₂ : 0 ≤ ∑ j, (x j:ℤ) := sum_nonneg fun _ _ ↦ by positivity
  simp at h₁
  omega

lemma stairs_drop {x y : Pt} (n : ℕ) (h : x ≤ y) (hne : x ≠ y) :
    stairs n y + 1 ≤ stairs n x := by
  have he : ∃ j, x j < y j := by
    by_contra! hall
    exact hne (le_antisymm h hall)
  obtain ⟨j,hj⟩ := he
  have hs : (∑ j, (x j:ℤ)) < ∑ j, (y j:ℤ) :=
    sum_lt_sum (fun i _ ↦ Int.ofNat_le.mpr (h i)) ⟨j, mem_univ _, Int.ofNat_lt.mpr hj⟩
  unfold stairs
  omega

lemma stairs_mono {x y : Pt} (n : ℕ) (h : x ≤ y) : stairs n y ≤ stairs n x :=
  sub_le_sub_left (sum_le_sum fun j _ ↦ Int.ofNat_le.mpr (h j)) _

structure Packet (m L W : ℕ) (U δ : ℝ) where
  family : Finset Height
  core : ∀ H ∈ family, Core (m*L) W H
  base : Height
  member : base ∈ family
  good : Cube m → Prop
  b : Cube m → Slope
  a : Cube m → ℝ
  slope : ∀ q, good q → ∀ i, 0 ≤ b q i ∧ b q i ≤ U
  affine : ∀ H ∈ family, ∀ q, good q → ∀ u, Below u L →
    |(H (L • val q + u):ℝ) - (a q - dot (b q) u)| ≤ δ
  recover : ∀ H ∈ family, ∀ K ∈ family, (∀ q, good q → ∀ u : Cube L,
    H (L • val q + val u) = K (L • val q + val u)) → H = K

namespace Packet
variable {W E : ℕ} {U δ : ℝ} (p : Packet m L W U δ)

abbrev Choice (T : ℕ) := Cube T → ↥p.family

def shift (q : Cube m) (i : Cube T) : ℤ :=
  ⌊((T:ℝ)-1)*p.a q - dot (p.b q) (L • val i)⌋

def reference (q : Cube m) (i : Cube T) (u : Cube L) : ℤ :=
  T * (p.base (coarsen T (val (block q i u))) : ℤ)

def ideal (q : Cube m) (i : Cube T) (u : Cube L) : ℝ :=
  (T:ℝ)*p.a q - dot (p.b q) (val (grid T L (i,u)))

open scoped Classical in
def raw (c : p.Choice T) (q : Cube m) (i : Cube T) (u : Cube L) : ℤ :=
  if p.good q then ((c i).val (L • val q + val u):ℤ) + p.shift q i else p.reference q i u

lemma raw_ideal (c : p.Choice T) {q : Cube m} (hq : p.good q) (i : Cube T) (u : Cube L) :
    |(p.raw c q i u:ℝ) - p.ideal q i u| ≤ δ+1 := by
  have ha := abs_le.mp (p.affine (c i) (c i).property q hq (val u) (below_val u))
  let r := ((T:ℝ)-1)*p.a q - dot (p.b q) (L • val i)
  have h1 : (p.shift q i:ℝ) ≤ r := Int.floor_le _
  have h2 : r < (p.shift q i:ℝ) + 1 := Int.lt_floor_add_one _
  unfold r at h1 h2
  rw [raw, if_pos hq, ideal, val_grid, dot_add, Int.cast_add, Int.cast_natCast, abs_le]
  constructor <;> linarith

lemma dot_scale {s : Slope} (hb : ∀ i, 0 ≤ s i ∧ s i ≤ U) [NeZero T] (z : Pt) :
    0 ≤ dot s z - (T:ℝ)*dot s (coarsen T z) ∧
      dot s z - (T:ℝ)*dot s (coarsen T z) ≤ 3*T*U := by
  have h1 : T • coarsen T z ≤ z := fun j ↦ Nat.mul_div_le _ _
  have h2 (i : Axis) : z i ≤ (T • coarsen T z) i + T := by
    have ht := (Nat.div_lt_iff_lt_mul (NeZero.pos T)).mp (Nat.lt_succ_self (z i / T))
    rw [mul_comm, Nat.mul_succ] at ht
    exact ht.le
  rw [← dot_smul]
  exact ⟨sub_nonneg.mpr (dot_mono (fun i ↦ (hb i).1) h1),
    sub_le_iff_le_add'.mpr (dot_near (fun i ↦ (hb i).1) (fun i ↦ (hb i).2) h2)⟩

lemma ref_ideal [NeZero T] {q : Cube m} (hq : p.good q) (i : Cube T) (u : Cube L) :
    |(p.reference q i u:ℝ) - p.ideal q i u| ≤ (T:ℝ)*(δ+3*U) := by
  have ha := abs_le.mp (p.affine p.base p.member q hq _ (below_old i u))
  have h₁ := mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg T : (0:ℝ) ≤ T)
  have h₂ := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg T : (0:ℝ) ≤ T)
  obtain ⟨hd, hf⟩ := dot_scale (T:=T) (p.slope q hq) (val (grid T L (i,u)))
  rw [reference, coarsen_old, ideal, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_le]
  constructor <;> linarith

lemma raw_ref [NeZero T] (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    (q : Cube m) (i : Cube T) (u : Cube L) :
    |p.raw c q i u - p.reference q i u| ≤ 2*(T:ℤ)*E := by
  by_cases hq : p.good q
  · have hs := abs_le.mp (p.raw_ideal c hq i u)
    have ht := abs_le.mp (p.ref_ideal hq i u)
    have hT : 1 ≤ T := NeZero.pos T
    have h₁ : (E:ℝ) ≤ T*(E:ℝ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hT)
    have h₂ := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg T)
    have h : |(p.raw c q i u:ℝ) - (p.reference q i u:ℝ)| ≤ 2*(T:ℝ)*E := by
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast h
  · rw [raw, if_neg hq, sub_self, abs_zero]
    positivity

variable [NeZero T]
omit [NeZero T] in
lemma reference_anti {q q' : Cube m} {i i' : Cube T} {u u' : Cube L}
    (h : block q i u ≤ block q' i' u') : p.reference q' i' u' ≤ p.reference q i u :=
  mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((p.core p.base p.member).1 (coarsen_mono h)))
    (by positivity)

lemma raw_far (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    {q q' : Cube m} {i i' : Cube T} {u u' : Cube L} (h : block q i u ≤ block q' i' u') :
    p.raw c q' i' u' ≤ p.raw c q i u + 4*(T:ℤ)*E := by
  have h₁ := abs_le.mp (p.raw_ref he he' c q i u)
  have h₂ := abs_le.mp (p.raw_ref he he' c q' i' u')
  linarith [p.reference_anti h]

omit [NeZero T] in
lemma raw_near (he : δ+1 ≤ (E:ℝ)) (c : p.Choice T) {q : Cube m} {i i' : Cube T}
    {u u' : Cube L} (h : block q i u ≤ block q i' u') :
    p.raw c q i' u' ≤ p.raw c q i u + 2*(E:ℤ) := by
  by_cases hq : p.good q
  · have h₁ := abs_le.mp (p.raw_ideal c hq i u)
    have h₂ := abs_le.mp (p.raw_ideal c hq i' u')
    have hm : val (grid T L (i,u)) ≤ val (grid T L (i',u')) := by
      change val (grid m (T*L) (q,grid T L (i,u))) ≤ val (grid m (T*L) (q,grid T L (i',u'))) at h
      rw [val_grid (x:=q), val_grid (x:=q)] at h
      exact fun j ↦ Nat.le_of_add_le_add_left (h j)
    have hi : p.ideal q i' u' ≤ p.ideal q i u :=
      sub_le_sub_left (dot_mono (fun j ↦ (p.slope q hq j).1) hm) _
    have hr : (p.raw c q i' u':ℝ) ≤ (p.raw c q i u:ℝ) + 2*(E:ℝ) := by linarith
    exact_mod_cast hr
  · rw [raw, raw, if_neg hq, if_neg hq]
    exact (p.reference_anti h).trans (le_add_of_nonneg_right (by positivity))

lemma raw_point [NeZero L] (c : p.Choice T) {q : Cube m} {i : Cube T} {u u' : Cube L}
    (h : block q i u ≤ block q i u') : p.raw c q i u' ≤ p.raw c q i u := by
  by_cases hq : p.good q
  · rw [raw, raw, if_pos hq, if_pos hq]
    have h' := (block_order h).2.2 rfl rfl
    exact add_le_add_left (Int.ofNat_le.mpr ((p.core _ (c i).property).1
      (fun j ↦ Nat.add_le_add_left (h' j) _))) _
  · rw [raw, raw, if_neg hq, if_neg hq]
    exact p.reference_anti h

def padded (E : ℕ) (c : p.Choice T) (q : Cube m) (i : Cube T) (u : Cube L) : ℤ :=
  p.raw c q i u + 2*T*E + 2*E*stairs (m*T) (T • val q + val i) + 4*T*E*stairs m (val q)

lemma padded_bounds [NeZero m] (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    (q : Cube m) (i : Cube T) (u : Cube L) :
    0 ≤ p.padded E c q i u ∧
      p.padded E c q i u ≤ p.reference q i u + 22*m*T*E := by
  have hr := abs_le.mp (p.raw_ref he he' c q i u)
  have hf : 0 ≤ p.reference q i u := by unfold reference; positivity
  have hmi := stairs_bounds (below_val (grid m T (q,i)))
  have hma := stairs_bounds (below_val q)
  rw [val_grid, Int.natCast_mul] at hmi
  have hs₁ := mul_le_mul_of_nonneg_left hmi.1 (by positivity : 0 ≤ 2*(E:ℤ))
  have hs₂ := mul_le_mul_of_nonneg_left hmi.2 (by positivity : 0 ≤ 2*(E:ℤ))
  have hs₃ := mul_le_mul_of_nonneg_left hma.1 (by positivity : 0 ≤ 4*(T:ℤ)*E)
  have hs₄ := mul_le_mul_of_nonneg_left hma.2 (by positivity : 0 ≤ 4*(T:ℤ)*E)
  have hm : 1 ≤ (m:ℤ) := by exact_mod_cast (NeZero.pos m : 1 ≤ m)
  have ht := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (T:ℤ)*E)
  unfold padded
  constructor <;> linarith

lemma padded_anti [NeZero L] (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    {q q' : Cube m} {i i' : Cube T} {u u' : Cube L} (h : block q i u ≤ block q' i' u') :
    p.padded E c q' i' u' ≤ p.padded E c q i u := by
  obtain ⟨hq,hi,_⟩ := block_order h
  unfold padded
  by_cases eq : q = q'
  · subst q'
    by_cases ei : i = i'
    · subst i'
      exact add_le_add_left (add_le_add_left (add_le_add_left (p.raw_point c h) _) _) _
    have hne : T • val q + val i ≠ T • val q + val i' :=
      fun heq ↦ ei (val_inj (add_left_cancel heq))
    have hd := mul_le_mul_of_nonneg_left (stairs_drop (m*T) hi hne)
      (by positivity : 0 ≤ 2*(E:ℤ))
    linarith [p.raw_near he c h]
  · have hne : val q ≠ val q' := fun heq ↦ eq (val_inj heq)
    have h₁ := mul_le_mul_of_nonneg_left (stairs_drop m hq hne)
      (by positivity : 0 ≤ 4*(T:ℤ)*E)
    have h₂ := mul_le_mul_of_nonneg_left (stairs_mono (m*T) hi)
      (by positivity : 0 ≤ 2*(E:ℤ))
    linarith [p.raw_far he he' c h]

variable [NeZero m] [NeZero L]

def out (E : ℕ) (c : p.Choice T) (z : Cube (m*(T*L))) : ℕ :=
  let r := (blockEquiv m T L).symm z
  (p.padded E c r.1 r.2.1 r.2.2).toNat

omit [NeZero L] in
lemma out_block (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    (q : Cube m) (i : Cube T) (u : Cube L) :
    (p.out E c (block q i u):ℤ) = p.padded E c q i u := by
  simp only [out, block, Equiv.symm_apply_apply]
  exact Int.toNat_of_nonneg (p.padded_bounds he he' c q i u).1

lemma out_anti (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T) :
    Antitone (p.out E c) := by
  intro z z' h
  obtain ⟨q,i,u,rfl⟩ := blocks z
  obtain ⟨q',i',u',rfl⟩ := blocks z'
  rw [← Int.ofNat_le, p.out_block he he', p.out_block he he']
  exact p.padded_anti he he' c h

omit [NeZero L] in
lemma out_mem (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T)
    (z : Cube (m*(T*L))) :
    p.out E c z ≤ T*p.base (coarsen T (val z)) + 22*m*T*E := by
  obtain ⟨q,i,u,rfl⟩ := blocks z
  rw [← Int.ofNat_le, p.out_block he he']
  push_cast
  exact (p.padded_bounds he he' c q i u).2

omit [NeZero L] in
lemma out_injective (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) :
    Function.Injective (p.out (T:=T) E) := by
  intro c c' heq
  ext i : 2
  apply p.recover _ (c i).property _ (c' i).property
  intro q hq u
  have hx := congrArg (fun f : Cube (m*(T*L)) → ℕ ↦ (f (block q i u):ℤ)) heq
  change (p.out E c (block q i u):ℤ) = p.out E c' (block q i u) at hx
  rw [p.out_block he he', p.out_block he he'] at hx
  simpa only [padded, raw, if_pos hq, add_left_inj, Int.ofNat_inj] using hx

omit [NeZero L] in
lemma out_mass (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E) (c : p.Choice T) :
    ∑ z, p.out E c z ≤ T^4*W + (m*(T*L))^3*(22*m*T*E) := by
  let f (z : Cube (m*(T*L))) := T*p.base (coarsen T (val z))
  have hm : ∑ z, f z = T^4*mass (m*L) p.base := by
    let e := gridTo (m*L) T (m*(T*L)) (by ring)
    have hg (x : Cube (m*L)) (y : Cube T) : f (e (x,y)) = T*p.base (val x) := by
      change T*p.base (coarsen T (val (grid (m*L) T (x,y)))) = _
      rw [coarsen_grid]
    rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
    simp only [hg, sum_const, card_univ, card_cube, smul_eq_mul, ← mul_sum, mass]
    ring
  refine (sum_le_sum (fun z _ ↦ p.out_mem he he' c z)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, card_cube, smul_eq_mul]
  exact Nat.add_le_add_right (hm.le.trans (Nat.mul_le_mul_left _
    (p.core p.base p.member).2.2.2)) _

omit [NeZero T] [NeZero m] [NeZero L] in
lemma card_choice : Fintype.card (p.Choice T) = p.family.card^(T^3) := by
  unfold Choice
  rw [Fintype.card_fun, card_cube, Fintype.card_coe]

end Packet
end
end SolidRate

/-! ## Information loss from recording first-axis differences on discarded sites. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

variable {A D : Type}

lemma heavy_class {s : Finset A} (hs : s.Nonempty) {f : A → D}
    {Y : Finset D} (hf : ∀ x ∈ s, f x ∈ Y) :
    ∃ X : Finset A, X.Nonempty ∧ X ⊆ s ∧ (∀ a ∈ X, ∀ b ∈ X, f a = f b) ∧
      s.card ≤ Y.card * X.card := by
  classical
  let F := fun y ↦ s.filter (fun x ↦ f x = y)
  have hy : Y.Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨f x,hf x hx⟩
  obtain ⟨y,_,h⟩ := Y.exists_max_image (fun y ↦ (F y).card) hy
  have he : s.card ≤ Y.card * (F y).card := by
    calc
      _ = ∑ i ∈ Y, (F i).card := by
        unfold F
        simpa only [filter_true_of_mem hf] using
          (sum_card_fiberwise_eq_card_filter s Y f).symm
      _ ≤ ∑ _i ∈ Y, (F y).card := sum_le_sum h
      _ = _ := by rw [sum_const, smul_eq_mul]
  have ht : 0 < (F y).card := Nat.pos_of_ne_zero (by
    intro hf
    rw [hf, mul_zero] at he
    exact hs.card_pos.not_ge he)
  refine ⟨F y, card_pos.mp ht, filter_subset _ _, ?_, he⟩
  exact fun a ha b hb ↦ (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

lemma heavy_finite {s : Finset A} (hs : s.Nonempty) [Fintype D] (f : A → D) :
    ∃ X : Finset A, X.Nonempty ∧ X ⊆ s ∧ (∀ a ∈ X, ∀ b ∈ X, f a = f b) ∧
      s.card ≤ Fintype.card D * X.card := by
  simpa only [card_univ] using heavy_class (f:=f) (Y:=univ) hs (fun _ _ ↦ mem_univ _)

lemma log_card_mul {x y z : ℕ} (hx : 0 < x) (h : x ≤ y*z) :
    Real.log (x:ℝ) ≤ Real.log (y:ℝ) + Real.log (z:ℝ) := by
  have h₁ : 0 < y*z := hx.trans_le h
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at h₁)
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro e; simp [e] at h₁)
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma log_vectors [Fintype D] {s : Finset (D → ℕ)} (hs : s.Nonempty) {W : ℕ}
    (hW : ∀ x ∈ s, ∑ i, x i ≤ W) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Real.log (s.card:ℝ) ≤ -(W:ℝ)*Real.log r - (Fintype.card D:ℝ)*Real.log (1-r) := by
  classical
  have hb : s ⊆ Fintype.piFinset (fun _ : D ↦ range (W+1)) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    exact fun i ↦ mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum
      (fun j _ ↦ Nat.zero_le (x j)) (mem_univ i)).trans (hW _ hx)))
  have hgeom : (∑ j ∈ range (W+1), r^j) ≤ 1/(1-r) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have h : (s.card:ℝ)*r^W ≤ (1/(1-r))^(Fintype.card D) := by
    calc
      _ = ∑ _x ∈ s, r^W := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, ∏ i, r^(x i) := by
        apply sum_le_sum
        intro x hx
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one hr.le hr'.le (hW x hx)
      _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : D ↦ range (W+1)), ∏ i, r^(x i) :=
        sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ ↦ by positivity)
      _ = ∏ _i : D, ∑ j ∈ range (W+1), r^j :=
        (prod_univ_sum (fun _ : D ↦ range (W+1)) (fun _ n ↦ r^n)).symm
      _ ≤ ∏ _i : D, 1/(1-r) := prod_le_prod (fun _ _ ↦ by positivity) (fun _ _ ↦ hgeom)
      _ = _ := by rw [prod_const, card_univ]
  have hc := hs.card_pos
  have ht := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    one_div, Real.log_inv] at ht
  linarith

def drops (H : Height) (z : Pt) : ℕ := H z - H (z + Pi.single 0 1)
def realH (H : Height) (z : Pt) := (H z : ℝ)

lemma real_anti {H : Height} (hh : Antitone H) : Antitone (realH H) :=
  fun _ _ h ↦ Nat.cast_le.mpr (hh h)

lemma real_drop {H : Height} (hh : Antitone H) (z : Pt) :
    (drops H z : ℝ) = delta (realH H) 0 z :=
  Nat.cast_sub (hh (fun _i ↦ Nat.le_add_right _ _))

lemma drops_sum {M W : ℕ} [NeZero M] {H : Height} (hc : Core M W H) :
    ∑ x : Cube M, drops H (val x) ≤ M^3 := by
  have hg := grad_one (H:=realH H) (M:=M) (fun _ ↦ Nat.cast_nonneg _)
    (fun z ↦ Nat.cast_le.mpr (hc.2.1 z)) 0
  have hp := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (Fintype.card (Cube M)))
  unfold grad average at hp
  rw [Fintype.card_mul_expect, card_cube, mul_one] at hp
  simp only [zero_add, ← real_drop hc.1] at hp
  exact_mod_cast hp

lemma drops_recover {H K : Height} {M W : ℕ} (hH : Core M W H) (hK : Core M W K)
    (he : ∀ x : Cube M, H (val x) = K (val x) ∨ drops H (val x) = drops K (val x)) : H = K := by
  funext z
  suffices ∀ n : ℕ, ∀ z : Pt, M ≤ z 0 + n → H z = K z by exact this M z (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro w hw
    have hn : ¬Below w M := fun h ↦ (h 0).not_ge hw
    rw [hH.2.2.1 w hn,hK.2.2.1 w hn]
  | succ n ih =>
    intro w hw
    by_cases hb : Below w M
    · have hx : H w = K w ∨ drops H w = drops K w := he (fun i ↦ ⟨w i,hb i⟩)
      rcases hx with hx|hx
      · exact hx
      have hm : w ≤ w + Pi.single 0 1 := fun i ↦ Nat.le_add_right _ _
      have hi := ih (w + Pi.single 0 1) (by simp; omega)
      have hh := hH.1 hm
      have hk := hK.1 hm
      unfold drops at hx
      omega
    · rw [hH.2.2.1 w hb, hK.2.2.1 w hb]

lemma log_core {M W : ℕ} [NeZero M] {X : Finset Height} (hx : X.Nonempty)
    (hc : ∀ H ∈ X, Core M W H) :
    Real.log (X.card:ℝ) ≤ 2*(M:ℝ)^3 := by
  classical
  let f := fun H : Height ↦ fun x : Cube M ↦ drops H (val x)
  have hi : Set.InjOn f (X : Set Height) := by
    intro H hH K hK he
    exact drops_recover (hc _ hH) (hc _ hK) (fun x ↦ Or.inr (congrFun he x))
  have hw : ∀ x ∈ X.image f, ∑ i, x i ≤ M^3 := by
    intro x h
    obtain ⟨H,hH,rfl⟩ := mem_image.mp h
    exact drops_sum (hc _ hH)
  have ht := log_vectors (X.image_nonempty.mpr hx) hw (by norm_num : (0:ℝ)<1/2) (by norm_num)
  rw [card_image_of_injOn hi, card_cube, show (1:ℝ)-1/2 = 1/2 by norm_num, one_div,
    Real.log_inv, Nat.cast_pow] at ht
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (M:ℝ)^3 by positivity)]

lemma remove_bad {m L W : ℕ} [NeZero m] [NeZero L] {X : Finset Height} (hx : X.Nonempty)
    (hc : ∀ H ∈ X, Core (m*L) W H) (D : Finset (Cube m)) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ Y : Finset Height, Y.Nonempty ∧ Y ⊆ X ∧
      (∀ H ∈ Y, ∀ K ∈ Y, (∀ q, q ∉ D → ∀ u : Cube L,
       H (L • val q + val u) = K (L • val q + val u)) → H = K) ∧
      Real.log (X.card:ℝ) ≤ Real.log (Y.card:ℝ) -
        (m*L:ℕ)^3 * Real.log r - (D.card:ℝ)*(L:ℝ)^3*Real.log (1-r) := by
  classical
  let f := fun H : Height ↦ fun p : ↥D × Cube L ↦ drops H (val (grid m L (p.1.val,p.2)))
  have hw : ∀ x ∈ X.image f, ∑ i, x i ≤ (m*L)^3 := by
    intro x h
    obtain ⟨H,hH,rfl⟩ := mem_image.mp h
    rw [Fintype.sum_prod_type]
    apply le_trans _ (drops_sum (hc _ hH))
    rw [← Equiv.sum_comp (grid m L) (fun x ↦ drops H (val x)), Fintype.sum_prod_type]
    let g := fun q : Cube m ↦ ∑ u : Cube L, drops H (val (grid m L (q,u)))
    change (∑ i ∈ D.attach, g i.val) ≤ ∑ q, g q
    rw [Finset.sum_attach D g]
    exact sum_le_sum_of_subset (subset_univ _)
  have hv := log_vectors (X.image_nonempty.mpr hx) hw hr hr'
  rw [Fintype.card_prod, Fintype.card_coe, card_cube, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hv
  obtain ⟨Y,hy,hsub,he,hc'⟩ :=
    heavy_class (f:=f) (Y:=X.image f) hx (fun x h ↦ mem_image_of_mem f h)
  refine ⟨Y,hy,hsub,?_,?_⟩
  · intro H hH K hK hag
    apply drops_recover (hc _ (hsub hH)) (hc _ (hsub hK))
    intro z
    obtain ⟨⟨q,u⟩,rfl⟩ := (grid m L).surjective z
    by_cases hq : q ∈ D
    · exact Or.inr (congrFun (he H hH K hK) (⟨q,hq⟩,u))
    · exact Or.inl (by rw [val_grid]; exact hag q hq u)
  · linarith [log_card_mul hx.card_pos hc']

def wall (R : ℕ) (i : Axis) (a : Fin R) := univ.filter (fun x : Cube R ↦ x i = a)

lemma wall_size {R : ℕ} [NeZero R] (i : Axis) (a : Fin R) : (wall R i a).card = R^2 := by
  let f := fun x : Cube R ↦ if x i = a then (1:ℝ) else 0
  have h₁ (x : Cube R) : 𝔼 j, f (Function.update x i j) = 1/(R:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [f]
  have h₂ := axis_mean i f
  simp only [h₁, Fintype.expect_const] at h₂
  rw [Fintype.expect_eq_sum_div_card, card_cube] at h₂
  unfold f at h₂
  rw [sum_boole, Nat.cast_pow] at h₂
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h : ((wall R i a).card : ℝ) = (R:ℝ)^2 := by
    unfold wall
    rw [← div_left_inj' (by positivity : (R:ℝ)^3 ≠ 0), ← h₂]
    field_simp
  exact_mod_cast h

def boundary (R : ℕ) [NeZero R] := univ.biUnion fun i : Axis ↦
  wall R i 0 ∪ wall R i ⟨R-1, by have := NeZero.pos R; omega⟩

lemma boundary_card {R : ℕ} [NeZero R] : (boundary R).card ≤ 6*R^2 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Axis, (R^2+R^2) := by
      exact sum_le_sum fun i _ ↦ (card_union_le _ _).trans (by rw [wall_size, wall_size])
    _ = _ := by simp; ring

lemma inner_of_away {R : ℕ} [NeZero R] {p : Cube R} (hp : p ∉ boundary R) :
    Inner p := by
  intro i
  have ht : p ∉ wall R i 0 ∪ wall R i ⟨R-1, by have := NeZero.pos R; omega⟩ :=
    fun h ↦ hp (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  simp [wall] at ht
  have h₁ : (p i).val ≠ 0 := fun h ↦ ht.1 (Fin.ext h)
  have h₂ : (p i).val ≠ R-1 := fun h ↦ ht.2 (Fin.ext h)
  unfold val
  have := (p i).isLt
  omega

def excluded {m R : ℕ} [NeZero R] (B : Finset (Cube m)) : Finset (Cube (m*R)) :=
  ((B ×ˢ univ) ∪ (univ ×ˢ boundary R)).image (grid m R)

lemma exclude_away {m R : ℕ} [NeZero R] {B : Finset (Cube m)} {q : Cube m} {p : Cube R}
    (h : grid m R (q,p) ∉ excluded B) : q ∉ B ∧ Inner p := by
  have hs : (q,p) ∉ (B ×ˢ univ) ∪ (univ ×ˢ boundary R) :=
    fun hp ↦ h (mem_image_of_mem _ hp)
  simp at hs
  exact ⟨hs.1, inner_of_away hs.2⟩

lemma excluded_size {m R : ℕ} [NeZero R] {B : Finset (Cube m)} {α : ℝ}
    (hb : (B.card:ℝ) ≤ α * Fintype.card (Cube m)) :
    ((excluded (R:=R) B).card:ℝ) ≤ (α+6/R)*((m*R:ℕ):ℝ)^3 := by
  rw [card_cube, Nat.cast_pow] at hb
  have hc := (card_image_le (s:=(B ×ˢ univ) ∪ (univ ×ˢ boundary R)) (f:=grid m R)).trans
    (card_union_le _ _)
  rw [card_product, card_product, card_univ, card_univ, card_cube, card_cube] at hc
  have ht : ((excluded (R:=R) B).card:ℝ) ≤ B.card*(R:ℝ)^3 + (m:ℝ)^3*(6*R^2) := by
    exact_mod_cast hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ boundary_card) _)
  refine ht.trans ?_
  push_cast
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [add_mul, mul_pow, ← mul_assoc α, show 6/(R:ℝ)*(m^3*R^3) = (m:ℝ)^3*(6*R^2) by field_simp]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hb (by positivity)) _

end
end SolidRate

/-! ## Common slope and intercept data, and selection of a large amplifiable family. -/

namespace SolidRate
open Finset
open scoped BigOperators
noncomputable section

abbrev Slot (d J : ℕ) := Σ t : Fin (J+1), Cube (d^t.val) × Option Axis

def component (H : Height) (o : Option Axis) (z : Pt) : ℕ :=
  match o with
  | none => H z
  | some i => H z - H (z + Pi.single i 1)

def total (H : Height) (o : Option Axis) (a : Pt) (l : ℕ) :=
  ∑ x : Cube l, component H o (a + val x)

def label (d J N : ℕ) (H : Height) (s : Slot d J) : Fin ((d^J*N)^4+1) :=
  let l := depth d J N s.1.val
  ⟨min (total H s.2.2 (l • val s.2.1) l) ((d^J*N)^4), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma total_bound {M W : ℕ} {H : Height} (hH : Core M W H) (o : Option Axis)
    (a : Pt) {l : ℕ} (h : l ≤ M) : total H o a l ≤ M^4 := by
  calc
    _ ≤ ∑ _x : Cube l, M := by
      apply sum_le_sum
      intro x _
      apply le_trans _ (hH.2.1 (a + val x))
      cases o <;> simp [component]
    _ = l^3*M := by rw [sum_const, card_univ, card_cube, smul_eq_mul]
    _ ≤ M^3*M := Nat.mul_le_mul_right M (Nat.pow_le_pow_left h _)
    _ = M^4 := by ring

lemma total_equal {d J N W : ℕ} [NeZero d] {H K : Height} (hH : Core (d^J*N) W H)
    (hK : Core (d^J*N) W K) (he : label d J N H = label d J N K)
    {t : ℕ} (ht : t ≤ J) (q : Cube (d^t)) (o : Option Axis) :
    total H o (depth d J N t • val q) (depth d J N t) =
    total K o (depth d J N t • val q) (depth d J N t) := by
  have hm : depth d J N t ≤ d^J*N :=
    (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos _) _)).trans (depth_mul ht).le
  have hl := congrArg Fin.val (congrFun he ⟨⟨t, Nat.lt_succ_of_le ht⟩,q,o⟩)
  simp only [label, min_eq_left (total_bound hH _ _ hm), min_eq_left (total_bound hK _ _ hm)] at hl
  exact hl

lemma total_grad (H : Height) (h : Antitone H) (i : Axis) (a : Pt) (l : ℕ) :
    grad (realH H) a l i = (total H (some i) a l : ℝ) / Fintype.card (Cube l) := by
  unfold grad average total
  rw [Fintype.expect_eq_sum_div_card, Nat.cast_sum]
  congr 1
  exact sum_congr rfl (fun x _ ↦ (Nat.cast_sub (h (fun _j ↦ Nat.le_add_right _ _))).symm)

lemma total_avg (H : Height) (a : Pt) (l : ℕ) :
    average (realH H) a l = (total H none a l : ℝ) / Fintype.card (Cube l) := by
  unfold average total
  rw [Fintype.expect_eq_sum_div_card, Nat.cast_sum]
  rfl

lemma same_grad {d J N W : ℕ} [NeZero d] {H K : Height} (hH : Core (d^J*N) W H)
    (hK : Core (d^J*N) W K) (he : label d J N H = label d J N K)
    {t : ℕ} (ht : t ≤ J) (q : Cube (d^t)) :
    field (realH H) d J N t q = field (realH K) d J N t q := by
  funext i
  rw [field, field, total_grad H hH.1, total_grad K hK.1, total_equal hH hK he ht]

lemma same_child {d J N W : ℕ} [NeZero d] {H K : Height} (hH : Core (d^J*N) W H)
    (hK : Core (d^J*N) W K) (he : label d J N H = label d J N K)
    {t : ℕ} (ht : t < J) (q : Cube (d^t)) (p : Cube d) :
    grad (realH H) (depth d J N t • val q + depth d J N (t+1) • val p) (depth d J N (t+1)) =
    grad (realH K) (depth d J N t • val q + depth d J N (t+1) • val p) (depth d J N (t+1)) := by
  have h := same_grad hH hK he (t:=t+1) ht (gridTo _ _ _ (pow_succ _ _) (q,p))
  unfold field at h
  rw [val_gridTo, smul_add, smul_smul, mul_comm, ← depth_split ht] at h
  exact h

lemma same_avg {d J N W : ℕ} [NeZero d] {H K : Height} (hH : Core (d^J*N) W H)
    (hK : Core (d^J*N) W K) (he : label d J N H = label d J N K)
    {t : ℕ} (ht : t < J) (q : Cube (d^t)) :
    average (realH H) (depth d J N t • val q) (depth d J N (t+1)) =
    average (realH K) (depth d J N t • val q) (depth d J N (t+1)) := by
  let p : Cube d := 0
  have h := total_equal hH hK he (t:=t+1) ht (gridTo _ _ _ (pow_succ _ _) (q,p)) none
  rw [val_gridTo, smul_add, smul_smul, mul_comm, ← depth_split ht] at h
  have hp : val p = 0 := by ext; simp [val,p]
  rw [hp,smul_zero,add_zero] at h
  rw [total_avg, total_avg, h]


def fineCost (d J M : ℕ) := (Fintype.card (Slot d J):ℝ)*Real.log ((M:ℝ)^4+1)

lemma select_codes {d J N : ℕ} {X : Finset Height} (hx : X.Nonempty) :
    ∃ Y : Finset Height, Y.Nonempty ∧ Y ⊆ X ∧
      (∀ H ∈ Y, ∀ K ∈ Y, label d J N H = label d J N K) ∧
      Real.log (X.card:ℝ) ≤ Real.log (Y.card:ℝ) + fineCost d J (d^J*N) := by
  obtain ⟨Y,hY,hsub,he,hc⟩ := heavy_finite hx (label d J N)
  refine ⟨Y,hY,hsub,he,?_⟩
  have hl := log_card_mul hx.card_pos hc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    Real.log_pow, add_comm] at hl
  exact hl

lemma cut_loss {m L W : ℕ} [NeZero m] [NeZero L] {X : Finset Height} (hx : X.Nonempty)
    (hc : ∀ H ∈ X, Core (m*L) W H) {D : Finset (Cube m)} {r ν σ : ℝ}
    (hd : (D.card:ℝ) ≤ ν * (m:ℝ)^3) (hr : 0 < r) (hr' : r < 1)
    (hν : -Real.log r - ν*Real.log (1-r) ≤ σ) :
    ∃ Y : Finset Height, Y.Nonempty ∧ Y ⊆ X ∧
      (∀ H ∈ Y, ∀ K ∈ Y, (∀ q, q ∉ D → ∀ u : Cube L,
       H (L • val q + val u) = K (L • val q + val u)) → H = K) ∧
      Real.log (X.card:ℝ) ≤ Real.log (Y.card:ℝ) + σ*((m*L:ℕ):ℝ)^3 := by
  obtain ⟨Y,hy,hsub,he,h⟩ := remove_bad hx hc D hr hr'
  refine ⟨Y,hy,hsub,he,h.trans ?_⟩
  have hl : Real.log (1-r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have ha := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (L:ℝ)^3 by positivity)) hl
  have hb := mul_le_mul_of_nonneg_right hν (show 0 ≤ ((m*L:ℕ):ℝ)^3 by positivity)
  push_cast at hb ⊢
  linarith

def mediumSlope (K : Height) (d J N t R : ℕ) (q : Cube (d^t*R)) :=
  field (realH K) d J N t ((grid (d^t) R).symm q).1

def mediumValue (K : Height) (d J N t R : ℕ) (q : Cube (d^t*R)) :=
  let x := (grid (d^t) R).symm q
  let l := depth d J N (t+1)
  average (realH K) (depth d J N t • val x.1) l -
    dot (mediumSlope K d J N t R q) ((R*l) • val x.2)

lemma medium_offset {d J N t R : ℕ} (hd : d = R*R) (ht : t < J)
    (x : Cube (d^t)) (p : Cube R) :
    (R * depth d J N (t+1)) • val (grid (d^t) R (x,p)) =
    child (depth d J N t • val x) (R * depth d J N (t+1)) (val p) := by
  rw [val_grid, smul_add, smul_smul, child, depth_split ht]
  rw [show R*depth d J N (t+1)*R = d*depth d J N (t+1) by rw [hd]; ring]

lemma medium_size {d J N t R : ℕ} (hd : d = R*R) (ht : t < J) :
    d^t * R * (R*depth d J N (t+1)) = d^J*N := by
  calc
    _ = d^t * (d*depth d J N (t+1)) := by rw [hd]; ring
    _ = _ := by rw [← depth_split ht, depth_mul ht.le]

lemma medium_spec {d J N W t R : ℕ} [NeZero d] [NeZero N] {K H : Height} {U γ ε : ℝ}
    (hK : Core (d^J*N) W K) (hH : Core (d^J*N) W H)
    (he : label d J N H = label d J N K) (hd : d = R*R) (ht : t < J)
    (hg : 0 < γ) (hg' : γ ≤ 1) (heps : 3*d*γ + 12*(U+1) ≤ ε*R)
    (x : Cube (d^t)) (p : Cube R) (hi : Inner p)
    (hs : Stable U γ (field (realH K) d J N t x)
      (fun y : Cube d ↦ grad (realH K) (depth d J N t • val x + depth d J N (t+1) • val y)
        (depth d J N (t+1)))) (u : Pt) (hu : Below u (R*depth d J N (t+1))) :
    let q := grid (d^t) R (x,p)
    let L := R*depth d J N (t+1)
    |(H (L • val q + u):ℝ) - (mediumValue K d J N t R q -
      dot (mediumSlope K d J N t R q) u)| ≤ ε*L := by
  let l := depth d J N (t+1)
  have : NeZero (depth d J N (t+1)) := by unfold depth; infer_instance
  have hh := real_anti hH.1
  have hs' : Stable U γ (field (realH K) d J N t x)
      (fun y : Cube d ↦ grad (realH H) (depth d J N t • val x + depth d J N (t+1) • val y)
        (depth d J N (t+1))) := by simpa only [same_child hH hK he ht] using hs
  have hb : ∀ i, 0 ≤ field (realH K) d J N t x i :=
    grad_nonneg (real_anti hK.1) _ _
  let v : Cube (R*l) := fun i ↦ ⟨u i, hu i⟩
  have ha := (Uniform.of_stable hs').medium hh hb hg.le hg' hd p hi v
  rw [same_avg hH hK he ht] at ha
  simp only [mediumValue, mediumSlope, Equiv.symm_apply_apply, medium_offset hd ht]
  apply ha.trans
  have hh' := mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg l)
  unfold l at hh'
  rw [Nat.cast_mul]
  linarith

structure Params (ε σ : ℝ) where
  U : ℝ
  γ : ℝ
  α : ℝ
  r : ℝ
  R : ℕ
  d : ℕ
  J : ℕ
  nzR : NeZero R
  nzd : NeZero d
  hJ : 0 < J
  hd : d = R*R
  hU : 0 < U
  hg : 0 < γ
  hg' : γ ≤ 1
  hr : 0 < r
  hr' : r < 1
  hs : 3/U + (3/(J:ℝ))/penalty (Cube d) U γ ≤ α
  heps : 3*d*γ + 12*(U+1) ≤ ε*R
  hν : -Real.log r - (α+6/R)*Real.log (1-r) ≤ σ

set_option maxHeartbeats 500000 in
theorem Params.make_packet {N W : ℕ} [NeZero N] {X : Finset Height} {ε σ : ℝ} (c : Params ε σ)
    (hx : X.Nonempty) (hc : ∀ H ∈ X, Core (c.d^c.J*N) W H) :
    ∃ m L : ℕ, 0 < m ∧ N ≤ L ∧ m*L = c.d^c.J*N ∧
      ∃ p : Packet m L W c.U (ε*(L:ℝ)), Real.log (X.card:ℝ) ≤ Real.log (p.family.card:ℝ)
        + fineCost c.d c.J (c.d^c.J*N) + σ*((c.d^c.J*N:ℕ):ℝ)^3 := by
  have : NeZero c.R := c.nzR
  have : NeZero c.d := c.nzd
  obtain ⟨Y,hy,hsub,he,hsize⟩ := select_codes (d:=c.d) (J:=c.J) (N:=N) hx
  obtain ⟨K,hK⟩ := hy
  have hK' := hc K (hsub hK)
  obtain ⟨t,ht,B,hB,hs⟩ := cube_regular (J:=c.J) (N:=N)
    (real_anti hK'.1) (fun _ ↦ Nat.cast_nonneg _) (fun z ↦ Nat.cast_le.mpr (hK'.2.1 z))
      c.hU c.hg c.hJ c.hs
  let m := c.d^t*c.R
  let l := depth c.d c.J N (t+1)
  let L := c.R*l
  have hm : m*L = c.d^c.J*N := medium_size c.hd ht
  have hm0 : 0 < m := Nat.mul_pos (pow_pos (NeZero.pos _) _) (NeZero.pos _)
  have hL : N ≤ L := (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos c.d) _)).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos c.R))
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero L := ⟨((NeZero.pos N).trans_le hL).ne'⟩
  let D : Finset (Cube m) := excluded B
  have hD : (D.card:ℝ) ≤ (c.α+6/c.R)*(m:ℝ)^3 := excluded_size hB
  have hcore : ∀ H ∈ Y, Core (m*L) W H := by
    rw [hm]
    exact fun H h ↦ hc H (hsub h)
  obtain ⟨Z,hz,hsub',hrec,hfin⟩ :=
    cut_loss ⟨K,hK⟩ hcore hD c.hr c.hr' c.hν
  obtain ⟨A,hA⟩ := hz
  refine ⟨m,L,hm0,hL,hm,⟨Z,fun H h ↦ hcore H (hsub' h),A,hA,fun q ↦ q ∉ D,
    mediumSlope K c.d c.J N t c.R, mediumValue K c.d c.J N t c.R,?_,?_,hrec⟩,?_⟩
  · intro q hq i
    obtain ⟨⟨x,p⟩,rfl⟩ := (grid (c.d^t) c.R).surjective q
    obtain ⟨hx',_⟩ := exclude_away hq
    simp only [mediumSlope, Equiv.symm_apply_apply]
    exact ⟨grad_nonneg (real_anti hK'.1) _ _ _, (hs x hx' i).1⟩
  · intro H hH q hq u hu
    obtain ⟨⟨x,p⟩,rfl⟩ := (grid (c.d^t) c.R).surjective q
    obtain ⟨hx',hi⟩ := exclude_away hq
    have hHY := hsub' hH
    exact medium_spec hK' (hc H (hsub hHY)) (he H hHY K hK) c.hd ht c.hg c.hg' c.heps
      x p hi (hs x hx') u hu
  · rw [hm] at hfin
    dsimp only
    linarith


theorem Params.exists {ε σ : ℝ} (he : 0 < ε) (hs : 0 < σ) : Nonempty (Params ε σ) := by
  let r := Real.exp (-σ/2)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let k := -Real.log (1-r)
  have hk : 0 ≤ k := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  let α := σ/(4*(1+k))
  have hα : 0 < α := by unfold α; positivity
  let U := 6/α
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (max U (24*(U+1)/ε))
  obtain ⟨hR₁,hR₂⟩ := max_lt_iff.mp hR
  have hR₀ := hU.trans hR₁
  have hR' : 0 < R := Nat.cast_pos.mp hR₀
  let d := R*R
  have hd : 0 < d := Nat.mul_pos hR' hR'
  have : NeZero R := ⟨hR'.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  let γ := min 1 (ε*R/(6*d))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ 1 := min_le_left _ _
  have hγ₁ : γ*(6*d) ≤ ε*R :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp := penalty_pos (Cube d) hU hγ
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/(α*penalty (Cube d) U γ))
  have hJ₀ : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  refine ⟨⟨U,γ,α,r,R,d,J,inferInstance,inferInstance,Nat.cast_pos.mp hJ₀,
    rfl,hU,hγ,hγ',hr,hr',?_,?_,?_⟩⟩
  · have h₁ : 3/U = α/2 := by unfold U; field_simp; ring
    have h₂ : (3/(J:ℝ))/penalty (Cube d) U γ ≤ α/2 := by
      rw [div_le_iff₀ hp, div_le_iff₀ hJ₀]
      linarith [(div_lt_iff₀ (by positivity)).mp hJ]
    linarith
  · linarith [(div_lt_iff₀ he).mp hR₂]
  · have h₁ : 6/(R:ℝ) ≤ α := by
      rw [div_le_iff₀ hR₀]
      unfold U at hR₁
      linarith [(div_lt_iff₀ hα).mp hR₁]
    have h₂ : (α+6/R)*k ≤ (2*α)*(1+k) :=
      mul_le_mul (by linarith) (by linarith) hk (by positivity)
    have h₃ : 2*α*(1+k) = σ/2 := by
      have hh : 0 < 1+k := by positivity
      unfold α
      field_simp
      norm_num
    have h₄ : Real.log r = -σ/2 := Real.log_exp _
    unfold k at h₂ h₃
    linarith

end
end SolidRate

/-! ## Four-dimensional lower sets, exact volume, and positivity from independent height bits. -/

namespace SolidRate
open Finset
open OMA.S_oeis_a395261
noncomputable section

abbrev Four := Fin 4
abbrev Quad := Four → ℕ
abbrev Perm := Equiv.Perm Four
abbrev Shape := Finset Quad
abbrev Valid (I : Shape) : Prop := IsLowerSet (I : Set Quad)

def key (p : Perm) (x : Quad) : Pt := fun i ↦ x (p i.succ)
def stack (p : Perm) (r : ℕ) (z : Pt) : Quad :=
  (Fin.cons r z : Quad) ∘ p.symm

@[simp] lemma stack_apply (p : Perm) (r : ℕ) (z : Pt) (i : Four) :
    stack p r z (p i) = (Fin.cons r z : Quad) i := by simp [stack]
@[simp] lemma kstack (p : Perm) (r : ℕ) (z : Pt) :
    key p (stack p r z) = z := by ext i; simp [key]
@[simp] lemma rstack (p : Perm) (r : ℕ) (z : Pt) : stack p r z (p 0) = r := by simp
@[simp] lemma stack_key (p : Perm) (x : Quad) : stack p (x (p 0)) (key p x) = x := by
  ext i
  obtain ⟨i,rfl⟩ := p.surjective i
  cases i using Fin.cases <;> simp [key]

lemma stack_mono (p : Perm) {r s : ℕ} {z w : Pt} (h : r ≤ s) (hz : z ≤ w) :
    stack p r z ≤ stack p s w := by
  have h' : (Fin.cons r z : Quad) ≤ (Fin.cons s w : Quad) := Fin.cons_le_cons.mpr ⟨h,hz⟩
  exact fun i ↦ h' (p.symm i)

variable {I : Shape}

lemma box_bound (hv : Valid I) {x : Quad} (hx : x ∈ I) :
    ∏ i, (x i+1) ≤ I.card := by
  have hs : Iic x ⊆ I := fun _ hy ↦ hv (mem_Iic.mp hy) hx
  simpa only [Pi.card_Iic, Nat.card_Iic] using card_le_card hs

lemma fits (hv : Valid I) {x : Quad} (hx : x ∈ I) (i : Four) : x i < I.card := by
  have hi : Set.InjOn (fun r : ℕ ↦ Function.update x i r) (range (x i+1) : Set ℕ) := by
    intro r _ s _ e
    simpa using congrFun e i
  have hf : (range (x i+1)).image (fun r ↦ Function.update x i r) ⊆ I := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    apply hv _ hx
    intro j
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact Nat.le_of_lt_succ (mem_range.mp hr)
    · simp [h]
  have hm := card_le_card hf
  rw [card_image_of_injOn hi, card_range] at hm
  exact hm

def col (I : Shape) (p : Perm) (z : Pt) : ℕ :=
  (I.filter fun x ↦ key p x = z).card

lemma col_iff (hv : Valid I) {p : Perm} {r : ℕ} {z : Pt} :
    r < col I p z ↔ stack p r z ∈ I := by
  constructor
  · intro hl
    by_contra hm
    let S := I.filter fun x ↦ key p x = z
    have h : S.card ≤ (range r).card := by
      apply card_le_card_of_injOn (fun x ↦ x (p 0))
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        apply mem_range.mpr
        by_contra! hr
        have ht := stack_mono p hr (show z ≤ key p x from he.ge)
        rw [stack_key] at ht
        exact hm (hv ht hx)
      · intro x hx y hy he
        have hkey := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        exact (stack_key p x).symm.trans ((congrArg₂ (stack p) he hkey).trans (stack_key p y))
    exact hl.not_ge (by rw [card_range] at h; exact h)
  · intro hm
    have h : (range (r+1)).card ≤ col I p z := by
      apply card_le_card_of_injOn (fun t ↦ stack p t z)
      · intro t ht
        exact mem_filter.mpr ⟨hv (stack_mono p (Nat.le_of_lt_succ (mem_range.mp ht)) le_rfl) hm,
          kstack _ _ _⟩
      · intro t _ t' _ h
        simpa using congrFun h (p 0)
    rw [card_range] at h
    exact h

lemma col_anti (hv : Valid I) (p : Perm) : Antitone (col I p) := by
  intro x y h
  by_contra! ht
  exact (lt_irrefl _) ((col_iff hv).mpr (hv (stack_mono p le_rfl h) ((col_iff hv).mp ht)))

lemma col_sum (I : Shape) (p : Perm) (s : Finset Pt) : ∑ z ∈ s, col I p z ≤ I.card := by
  unfold col
  rw [sum_card_fiberwise_eq_card_filter I s (key p)]
  exact card_filter_le _ _

open scoped Classical in
def clip (I : Shape) (M : ℕ) : Height :=
  fun z ↦ if Below z M then min (col I 1 z) M else 0

lemma clip_core (hv : Valid I) (M : ℕ) {W : ℕ} (hW : I.card ≤ W) : Core M W (clip I M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    by_cases hy : Below y M
    · have hx : Below x M := fun i ↦ (h i).trans_lt (hy i)
      simp only [clip, if_pos hx, if_pos hy]
      exact min_le_min_right _ (col_anti hv _ h)
    · simp [clip, hy]
  · intro z; unfold clip; split <;> simp
  · intro z hz; simp [clip,hz]
  · have hs := col_sum I 1 (univ.image (@val M))
    rw [sum_image (fun _ _ _ _ e ↦ val_inj e)] at hs
    apply le_trans _ (hs.trans hW)
    exact sum_le_sum fun x _ ↦ by rw [clip, if_pos (below_val _)]; exact min_le_left _ _

lemma clip_mem (hv : Valid I) {M : ℕ} {x : Quad} (hx : ∀ i, x i < M) :
    x ∈ I ↔ x 0 < clip I M (key 1 x) := by
  have h : Below (key 1 x) M := fun i ↦ hx i.succ
  rw [clip, if_pos h, lt_min_iff, col_iff hv]
  have hm := stack_key 1 x
  simp only [Equiv.Perm.one_apply] at hm
  rw [hm, and_iff_left (hx 0)]

abbrev BQuad (n : ℕ) := Four → Fin n
def raise {n : ℕ} (x : BQuad n) : Quad := fun i ↦ x i

lemma raise_inj {n : ℕ} : Function.Injective (@raise n) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)

open scoped Classical in
def finiteShapes (n : ℕ) : Finset (Finset (BQuad n)) :=
  univ.filter (fun s ↦ s.card = n ∧ IsLowerSet (s : Set (BQuad n)))

def shapes (n : ℕ) : Finset Shape := (finiteShapes n).image (fun s ↦ s.image raise)

lemma shapes_count (n : ℕ) : (shapes n).card = solidPartitions n := by
  classical
  unfold shapes solidPartitions
  rw [card_image_of_injective _ (Finset.image_injective raise_inj)]
  have he : {s : Finset (BQuad n) | s.card = n ∧ IsLowerSet (s : Set (BQuad n))} =
    (finiteShapes n : Set (Finset (BQuad n))) := by ext; simp [finiteShapes]
  rw [he, Set.ncard_coe_finset]

lemma shapes_spec {n : ℕ} : I ∈ shapes n ↔ I.card = n ∧ Valid I := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hc,hl⟩ := (mem_filter.mp hs).2
    refine ⟨(card_image_of_injective _ raise_inj).trans hc, ?_⟩
    intro x y hy hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    let y' : BQuad n := fun i ↦ ⟨y i, (hy i).trans_lt (x i).isLt⟩
    exact mem_image.mpr ⟨y',hl (show y' ≤ x from hy) hx',rfl⟩
  · rintro ⟨hc,hv⟩
    let s := univ.filter (fun x : BQuad n ↦ raise x ∈ I)
    have he : s.image raise = I := by
      ext x
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hx).2
      · intro hx
        let y : BQuad n := fun i ↦ ⟨x i, (fits hv hx i).trans_eq hc⟩
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    refine mem_image.mpr ⟨s,?_,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rw [← card_image_of_injective s raise_inj, he, hc]
    · intro x y hy hx
      exact mem_filter.mpr ⟨mem_univ _,hv (show raise y ≤ raise x from hy) (mem_filter.mp hx).2⟩

def nextCell (I : Shape) := stack 1 (col I 1 0) 0

lemma next_not_mem (hv : Valid I) : nextCell I ∉ I :=
  fun h ↦ (lt_irrefl _) ((col_iff hv).mpr h)

lemma next_valid (hv : Valid I) : Valid (insert (nextCell I) I) := by
  intro x y hy hx
  rcases mem_insert.mp hx with rfl|hx
  · have hk : key 1 y = 0 := by
      apply le_antisymm
      · exact (show key 1 y ≤ key 1 (nextCell I) from fun i ↦ hy _).trans (kstack _ _ _).le
      · exact fun i ↦ Nat.zero_le _
    have h : y ((1:Perm) 0) ≤ col I 1 0 := by
      simpa only [nextCell, rstack] using hy ((1:Perm) 0)
    have he := stack_key 1 y
    rw [hk] at he
    rcases h.eq_or_lt with e|e
    · rw [e] at he
      exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert.mpr (Or.inr (he ▸ (col_iff hv).mp e))
  · exact mem_insert.mpr (Or.inr (hv hy hx))

lemma next_inj {K : Shape} (hv : Valid I) (hw : Valid K)
    (he : insert (nextCell I) I = insert (nextCell K) K) : I = K := by
  have hc : nextCell I = nextCell K := by
    by_contra h
    have hI : nextCell I ∈ K := by
      have hh := mem_insert_self (nextCell I) I
      rw [he] at hh
      exact (mem_insert.mp hh).resolve_left h
    have hK : nextCell K ∈ I := by
      have hh := mem_insert_self (nextCell K) K
      rw [← he] at hh
      exact (mem_insert.mp hh).resolve_left (Ne.symm h)
    exact lt_asymm ((col_iff hw).mpr hI) ((col_iff hv).mpr hK)
  have ht := congrArg (fun s : Shape ↦ s.erase (nextCell I)) he
  rw [erase_insert (next_not_mem hv), hc, erase_insert (next_not_mem hw)] at ht
  exact ht

lemma solid_mono : Monotone solidPartitions := by
  apply monotone_nat_of_le_succ
  intro n
  rw [← shapes_count, ← shapes_count]
  apply card_le_card_of_injOn (fun I ↦ insert (nextCell I) I)
  · intro I hi
    obtain ⟨hc,hv⟩ := shapes_spec.mp hi
    exact shapes_spec.mpr ⟨by rw [card_insert_of_notMem (next_not_mem hv),hc], next_valid hv⟩
  · intro I hi K hk he
    exact next_inj (shapes_spec.mp hi).2 (shapes_spec.mp hk).2 he

lemma solid_pos (n : ℕ) : 0 < solidPartitions n := by
  apply lt_of_lt_of_le _ (solid_mono (Nat.zero_le n))
  rw [← shapes_count]
  exact card_pos.mpr ⟨∅,shapes_spec.mpr ⟨card_empty,by intro _ _ _ h; simp at h⟩⟩

lemma solid_le_total {α : Type} [Fintype α] {f : α → Shape} {n : ℕ}
    (hi : Function.Injective f) (hv : ∀ a, Valid (f a)) (hs : ∀ a, (f a).card ≤ n) :
    Fintype.card α ≤ (n+1)*solidPartitions n := by
  classical
  have h : (univ.image f) ⊆ (range (n+1)).biUnion shapes := by
    intro I hI
    obtain ⟨a,_,rfl⟩ := mem_image.mp hI
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (hs a)),shapes_spec.mpr ⟨rfl,hv a⟩⟩
  have h' := (card_le_card h).trans card_biUnion_le
  rw [card_image_of_injective _ hi, card_univ] at h'
  refine h'.trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), solidPartitions n := sum_le_sum fun i hi ↦ by
      rw [shapes_count]; exact solid_mono (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

variable {M : ℕ}

def arrayShape (H : Cube M → ℕ) : Shape :=
  univ.biUnion fun z : Cube M ↦ (range (H z)).image (fun r ↦ stack 1 r (val z))

lemma array_mass (H : Cube M → ℕ) : (arrayShape H).card ≤ ∑ z, H z := by
  apply card_biUnion_le.trans
  exact sum_le_sum (fun z _ ↦ card_image_le.trans (card_range (H z)).le)

lemma array_mem {H : Cube M → ℕ} {z : Cube M} {r : ℕ} :
    stack 1 r (val z) ∈ arrayShape H ↔ r < H z := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,he⟩ := mem_image.mp hw
    have hz : w = z := val_inj (by simpa only [kstack] using congrArg (key 1) he)
    have hr : s = r := by simpa only [rstack] using congrFun he ((1:Perm) 0)
    subst s; subst w
    exact mem_range.mp hs
  · exact fun h ↦ mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨r,mem_range.mpr h,rfl⟩⟩

lemma array_inj : Function.Injective (@arrayShape M) := by
  intro H K he
  ext z
  have h (r : ℕ) : r < H z ↔ r < K z := by rw [← array_mem,← array_mem,he]
  have := h (H z)
  have := h (K z)
  omega

lemma array_valid {H : Cube M → ℕ} (hh : Antitone H) : Valid (arrayShape H) := by
  intro x y hy hx
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  have hk : key 1 y ≤ val z :=
    (show key 1 y ≤ key 1 (stack 1 r (val z)) from fun _ ↦ hy _).trans (kstack _ _ _).le
  let w : Cube M := fun i ↦ ⟨key 1 y i, (hk i).trans_lt (z i).isLt⟩
  have hw : w ≤ z := hk
  have hi : y ((1:Perm) 0) ≤ r := (hy _).trans (rstack _ _ _).le
  have ht := array_mem.mpr (show y ((1:Perm) 0) < H w from
    (hi.trans_lt (mem_range.mp hr)).trans_le (hh hw))
  change stack 1 (y ((1:Perm) 0)) (key 1 y) ∈ arrayShape H at ht
  rwa [stack_key] at ht

lemma packet_count {m L W E T n : ℕ} [NeZero m] [NeZero L] [NeZero T] {U δ : ℝ}
    (p : Packet m L W U δ) (he : δ+1 ≤ (E:ℝ)) (he' : δ+3*U ≤ E)
    (hn : T^4*W + (m*(T*L))^3*(22*m*T*E) ≤ n) :
    p.family.card^(T^3) ≤ (n+1)*solidPartitions n := by
  rw [← p.card_choice]
  exact solid_le_total (array_inj.comp (p.out_injective he he'))
    (fun c ↦ array_valid (p.out_anti he he' c))
    (fun c ↦ (array_mass _).trans ((p.out_mass he he' c).trans hn))

def ripple (c : Cube M → Fin 2) (z : Cube M) :=
  (stairs M (val z)).toNat + (c z).val

lemma ripple_anti (c : Cube M → Fin 2) : Antitone (ripple c) := by
  intro x y h
  by_cases he : x = y
  · exact he ▸ le_rfl
  have hd := stairs_drop M (x:=val x) (y:=val y) h (fun e ↦ he (val_inj e))
  have ho := (stairs_bounds (below_val y)).1
  have hc := (c y).isLt
  unfold ripple
  omega

lemma ripple_inj : Function.Injective (@ripple M) := by
  intro c c' he
  ext z
  exact Nat.add_left_cancel (congrFun he z)

lemma ripple_mass (c : Cube M → Fin 2) : ∑ z, ripple c z ≤ (2*M)^4 := by
  calc
    _ ≤ ∑ _z : Cube M, 4*M := by
      apply sum_le_sum
      intro z _
      have hs := (stairs_bounds (below_val z)).2
      have := (c z).isLt
      have := (z 0).isLt
      unfold ripple
      omega
    _ = 4*M^4 := by rw [sum_const,card_univ,card_cube,smul_eq_mul]; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)

lemma ripple_count (M : ℕ) :
    2^(M^3) ≤ ((2*M)^4+1)*solidPartitions ((2*M)^4) := by
  have h := solid_le_total (array_inj.comp (ripple_inj (M:=M)))
    (fun c ↦ array_valid (ripple_anti c)) (fun c ↦ (array_mass _).trans (ripple_mass c))
  rwa [Fintype.card_fun,card_cube,Fintype.card_fin] at h

end
end SolidRate

/-! ## Discarding the far tails by encoding column drops in geometric slabs. -/

namespace SolidRate
open Finset
open OMA.S_oeis_a395261
noncomputable section

abbrev Pair := ℕ × ℕ

def span (A u : ℕ) := min (u+1) (A/(u+1)^2)

def rays (A : ℕ) : Finset Pair :=
  (range A).biUnion (fun u ↦ (range (span A u)).image (fun v ↦ (u,v)))

lemma ray_mem {A u v : ℕ} (h : v ≤ u) (hA : (v+1)*(u+1)^2 ≤ A) :
    (u,v) ∈ rays A := by
  have hp : 0 < (u+1)^2 := by positivity
  have hu : u < A := by
    have h1 : (u+1)^2 ≤ (v+1)*(u+1)^2 := Nat.le_mul_of_pos_left _ (by omega)
    exact lt_of_lt_of_le (by nlinarith) (h1.trans hA)
  refine mem_biUnion.mpr ⟨u,mem_range.mpr hu,mem_image.mpr ⟨v,mem_range.mpr ?_,rfl⟩⟩
  exact lt_min (Nat.lt_succ_of_le h) ((Nat.le_div_iff_mul_le hp).mpr hA)

lemma span_est {A : ℕ} {x : ℝ} (hx : 0 < x) (ha : (A:ℝ) ≤ x^3) (u : ℕ) :
    (span A u : ℝ) ≤ 4*x^3*(1/(x+u) - 1/(x+(u+1:ℝ))) := by
  let t : ℝ := u+1
  have ht : 0 < t := by unfold t; positivity
  have hl : (span A u:ℝ) ≤ t := by
    unfold t
    exact_mod_cast (min_le_left (u+1) (A/(u+1)^2))
  have hu : (span A u:ℝ)*t^2 ≤ x^3 := by
    apply le_trans _ ha
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < (u+1)^2)).mp
      (min_le_right (u+1) (A/(u+1)^2))
    unfold t
    exact_mod_cast h
  have he : (span A u:ℝ)*(x+t)^2 ≤ 4*x^3 := by
    rcases le_total x t with h|h
    · calc
        _ ≤ (span A u:ℝ)*(2*t)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (by positivity)
        _ ≤ _ := by linarith
    · calc
        _ ≤ x*(2*x)^2 := mul_le_mul (hl.trans h)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _) hx.le
        _ = _ := by ring
  have hf : (span A u:ℝ)*(x+u)*(x+t) ≤ 4*x^3 := by
    rw [mul_assoc]
    refine le_trans ?_ he
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by unfold t; linarith) (by positivity)) (by positivity)
  unfold t at hf
  field_simp
  linarith

lemma ray_count {A : ℕ} {x : ℝ} (hx : 0 < x) (ha : (A:ℝ) ≤ x^3) :
    ((rays A).card:ℝ) ≤ 4*x^2 := by
  have hc : (rays A).card ≤ ∑ u ∈ range A, span A u := by
    refine card_biUnion_le.trans ?_
    exact sum_le_sum (fun u _ ↦ card_image_le.trans (card_range _).le)
  let f := fun u : ℕ ↦ 1/(x+u)
  calc
    _ ≤ ∑ u ∈ range A, (span A u:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ u ∈ range A, 4*x^3*(f u - f (u+1)) := by
      refine sum_le_sum (fun u _ ↦ ?_)
      simpa [f] using span_est hx ha u
    _ = 4*x^3*(f 0 - f A) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 4*x^3*f 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold f; positivity))
      (by positivity)
    _ = _ := by unfold f; simp only [Nat.cast_zero, add_zero]; field_simp

lemma sorted_quad (x : Quad) :
    ∃ p : Perm, x (p 3) ≤ x (p 2) ∧ x (p 2) ≤ x (p 0) ∧ x (p 0) ≤ x (p 1) ∧
      ∀ i, x i ≤ x (p 1) := by
  let g : Four → ℕᵒᵈ := fun i ↦ OrderDual.toDual (x i)
  let e := Tuple.sort g
  have hm := Tuple.monotone_sort g
  let p := (Equiv.swap (0:Four) 1).trans e
  have h₁ : p 1 = e 0 := by simp [p]
  have h₂ : p 0 = e 1 := by simp [p]
  have h₃ : p 2 = e 2 := by simp [p]; decide
  have h₄ : p 3 = e 3 := by simp [p]; decide
  refine ⟨p,?_,?_,?_,?_⟩
  · rw [h₃,h₄]; exact hm (show (2:Four) ≤ 3 by decide)
  · rw [h₂,h₃]; exact hm (show (1:Four) ≤ 2 by decide)
  · rw [h₁,h₂]; exact hm (show (0:Four) ≤ 1 by decide)
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [h₁]
    exact hm (Fin.zero_le _)

lemma sorted_mem {I : Shape} (hv : Valid I) {x : Quad} (hx : x ∈ I)
    {T : ℕ} (ht : 0 < T) {p : Perm} (h₁ : x (p 3) ≤ x (p 2))
    (h₂ : x (p 2) ≤ x (p 0)) (h₃ : T ≤ x (p 1)) {W : ℕ} (hw : I.card ≤ W) :
    (x (p 2),x (p 3)) ∈ rays (W/T) := by
  apply ray_mem h₁
  apply (Nat.le_div_iff_mul_le ht).mpr
  have h := (box_bound hv hx).trans hw
  rw [← Equiv.prod_comp p (fun i ↦ x i+1)] at h
  apply le_trans _ h
  simp only [Four, Fin.prod_univ_succ, Fin.succ_zero_eq_one, Fintype.prod_empty, mul_one]
  calc
    _ = (x (p 2)+1) * (T * ((x (p 2)+1) * (x (p 3)+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.succ_le_succ h₂) (Nat.mul_le_mul_right _ (by omega))

def addr (t : ℕ) (v : Pair) : Pt := ![t,v.1,v.2]

lemma addr_inj : Function.Injective (fun w : ℕ × Pair ↦ addr w.1 w.2) := by
  rintro ⟨t,u,v⟩ ⟨s,r,w⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [addr] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma addr_mono {t s : ℕ} (h : t ≤ s) (v : Pair) : addr t v ≤ addr s v := by
  intro i; fin_cases i <;> simp [addr,h]

lemma addr_eq (p : Perm) (x : Quad) : addr (x (p 1)) (x (p 2),x (p 3)) = key p x := by
  ext i; fin_cases i <;> rfl

lemma col_plane {I : Shape} (hv : Valid I) (p : Perm) (R : Finset Pair) (T : ℕ) :
    T * (∑ v ∈ R, col I p (addr T v)) ≤ I.card := by
  let E := range T ×ˢ R
  have h := col_sum I p (E.image (fun w ↦ addr w.1 w.2))
  rw [sum_image addr_inj.injOn] at h
  unfold E at h
  rw [sum_product] at h
  calc
    _ = ∑ _t ∈ range T, ∑ v ∈ R, col I p (addr T v) := by
      rw [sum_const,card_range,smul_eq_mul]
    _ ≤ ∑ t ∈ range T, ∑ v ∈ R, col I p (addr t v) :=
      sum_le_sum (fun _ ht ↦ sum_le_sum fun v _ ↦ col_anti hv _ (addr_mono (mem_range.mp ht).le v))
    _ ≤ _ := h

def strip (I : Shape) (p : Perm) (v : Pair) (T k : ℕ) : ℕ :=
  if k < 8*T then col I p (addr (T+k) v) else 0

lemma strip_anti {I : Shape} (hv : Valid I) (p : Perm) (v : Pair) (T : ℕ) :
    Antitone (strip I p v T) := by
  intro i j h
  by_cases hj : j < 8*T
  · rw [strip,strip,if_pos hj,if_pos (lt_of_le_of_lt h hj)]
    exact col_anti hv _ (addr_mono (Nat.add_le_add_left h _) _)
  · rw [strip,if_neg hj]
    exact Nat.zero_le _

def diff (I : Shape) (p : Perm) (v : Pair) (T k : ℕ) :=
  strip I p v T k - strip I p v T (k+1)

lemma sum_diff {I : Shape} (hv : Valid I) (p : Perm) (v : Pair) (T n : ℕ) :
    ∑ k ∈ range n, diff I p v T k = strip I p v T 0 - strip I p v T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, diff]
    have h := strip_anti hv p v T (Nat.zero_le n)
    have h' := strip_anti hv p v T (show n ≤ n+1 from Nat.le_succ n)
    change strip I p v T 0 - strip I p v T n + (strip I p v T n - strip I p v T (n+1)) =
      strip I p v T 0 - strip I p v T (n+1)
    omega

abbrev Index (W T : ℕ) := Perm × ↥(rays (W/T)) × Fin (8*T)

def record (W T : ℕ) (I : Shape) (a : Index W T) := diff I a.1 a.2.1.val T a.2.2.val

lemma rec_sum {I : Shape} (hv : Valid I) {W T : ℕ} (hw : I.card ≤ W) (ht : 0 < T) :
    ∑ a : Index W T, record W T I a ≤ 24*(W/T) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _p : Perm, W/T := by
      apply sum_le_sum
      intro p _
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ v : ↥(rays (W/T)), col I p (addr T v.val) := by
          apply sum_le_sum
          intro v _
          change ∑ k : Fin (8*T), diff I p v.val T k.val ≤ _
          rw [Fin.sum_univ_eq_sum_range, sum_diff hv]
          exact (Nat.sub_le _ _).trans (by rw [strip,if_pos (by omega), add_zero])
        _ ≤ _ := by
          change (∑ v ∈ (rays (W/T)).attach, col I p (addr T v.val)) ≤ _
          rw [sum_attach (rays (W/T)) (fun v ↦ col I p (addr T v))]
          apply (Nat.le_div_iff_mul_le ht).mpr
          rw [mul_comm]
          exact (col_plane hv _ _ _).trans hw
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; congr 1

lemma rec_equal {I K : Shape} (hv : Valid I) (hk : Valid K) {W T : ℕ} (hw : I.card ≤ W)
    (ht : 0 < T) (hr : record W T I = record W T K) {x : Quad} (hx : x ∈ I)
    (hlo : ∃ i, T ≤ x i) (hhi : ∀ i, x i < 8*T) : x ∈ K := by
  obtain ⟨p,h1,h2,_,h4⟩ := sorted_quad x
  obtain ⟨a,ha⟩ := hlo
  have h3 := ha.trans (h4 a)
  let v : Pair := (x (p 2), x (p 3))
  have hv' : v ∈ rays (W/T) := sorted_mem hv hx ht h1 h2 h3 hw
  have hs (j : ℕ) (hj : j ≤ 8*T) :
      strip I p v T 0 - strip I p v T j = strip K p v T 0 - strip K p v T j := by
    rw [← sum_diff hv,← sum_diff hk]
    exact sum_congr rfl fun i hi ↦
      congrFun hr (p,⟨v,hv'⟩,⟨i,(mem_range.mp hi).trans_le hj⟩)
  have hz := hs (8*T) le_rfl
  have hz' : strip I p v T 0 = strip K p v T 0 := by
    simpa only [strip, lt_self_iff_false, if_false, tsub_zero] using hz
  let j := x (p 1) - T
  have hj : j < 8*T := (Nat.sub_le _ _).trans_lt (hhi _)
  have hm := hs j hj.le
  have h₁ := strip_anti hv p v T (Nat.zero_le j)
  have h₂ := strip_anti hk p v T (Nat.zero_le j)
  have he : strip I p v T j = strip K p v T j := by omega
  have htj : T+j=x (p 1) := Nat.add_sub_of_le h3
  unfold v at he
  rw [strip,strip,if_pos hj,if_pos hj,htj,addr_eq] at he
  have hh := (col_iff hv (p:=p) (r:=x (p 0)) (z:=key p x)).mpr (by rwa [stack_key])
  rw [he,col_iff hk,stack_key] at hh
  exact hh

lemma ray_div {N s : ℕ} (hN : 0 < N) (hs : 0 < s) :
    ((N^4 / (s^3*N):ℕ):ℝ) ≤ ((N:ℝ)/s)^3 := by
  have h : ((N^4 / (s^3*N):ℕ):ℝ)*((s:ℝ)^3*N) ≤ (N:ℝ)^4 := by
    exact_mod_cast Nat.div_mul_le_self (N^4) (s^3*N)
  rw [← mul_le_mul_iff_left₀ (show 0 < (s:ℝ)^3*N by positivity)]
  exact h.trans_eq (by field_simp)

lemma index_size {N s : ℕ} (hN : 0 < N) (hs : 0 < s) :
    (Fintype.card (Index (N^4) (s^3*N)):ℝ) ≤ 768*(s:ℝ)*N^3 := by
  have hr := ray_count (by positivity) (ray_div hN hs)
  unfold Index
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    show Fintype.card Perm = 24 from rfl]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity))
    (by positivity)) ?_
  field_simp
  norm_num

lemma log_budgets {s : ℝ} (hs : 1 ≤ s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ -Real.log r ≤ 4*s ∧ -Real.log (1-r) ≤ 1/s^4 := by
  have hp : 0 < s := by linarith
  refine ⟨1/(1+s^4),by positivity,(div_lt_one (by positivity)).mpr (by
    exact lt_add_of_pos_right _ (by positivity)),?_,?_⟩
  · rw [one_div, Real.log_inv,neg_neg]
    have h : 1+s^4 ≤ (1+s)^4 := by
      linarith [show 0 ≤ 4*s+6*s^2+4*s^3 by positivity]
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)]
  · have he : 1-1/(1+s^4) = (1+1/s^4)⁻¹ := by field_simp; ring
    rw [he, Real.log_inv,neg_neg]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+1/s^4 by positivity)]

lemma slab_entropy {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {Z : Finset Shape} (hz : Z.Nonempty) (hv : ∀ I ∈ Z, Valid I)
    (hw : ∀ I ∈ Z, I.card ≤ N^4) :
    Real.log ((Z.image (record (N^4) (s^3*N))).card:ℝ) ≤ 864*(N:ℝ)^3/s := by
  let Y := Z.image (record (N^4) (s^3*N))
  have hsum (x) (hx : x ∈ Y) : ∑ i, x i ≤ 24*(N^4/(s^3*N)) := by
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    exact rec_sum (hv I hi) (hw I hi) (by positivity)
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from hs)
  obtain ⟨r,hr,hr1,hr2,hr3⟩ := log_budgets h1
  have ht := log_vectors (Z.image_nonempty.mpr hz) hsum hr hr1
  refine ht.trans ?_
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left (ray_div hN hs)
    (by norm_num : (0:ℝ) ≤ 24)) hr2 (neg_nonneg.mpr (Real.log_nonpos hr.le hr1.le)) (by positivity)
  have hb := mul_le_mul (index_size hN hs) hr3
    (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 24*((N:ℝ)/s)^3*(4*s) + (768*s*N^3)*(1/(s:ℝ)^4) := by linarith
    _ = 96*(N:ℝ)^3/s^2 + 768*(N:ℝ)^3/s^3 := by field_simp; ring
    _ ≤ 96*(N:ℝ)^3/s + 768*(N:ℝ)^3/s :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_self_pow₀ h1 (by decide)))
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_self_pow₀ h1 (by decide)))
    _ = _ := by ring


def agreeBeyond (M : ℕ) (Y : Finset Shape) : Prop :=
  ∀ I ∈ Y, ∀ K ∈ Y, ∀ x ∈ I, (∃ i, M ≤ x i) → x ∈ K

theorem trim_tail {N s : ℕ} (hN : 0 < N) (hs : 0 < s)
    {Z : Finset Shape} (hz : Z.Nonempty) (hv : ∀ I ∈ Z, Valid I)
    (hw : ∀ I ∈ Z, I.card ≤ N^4) :
    ∃ Y : Finset Shape, Y.Nonempty ∧ Y ⊆ Z ∧ agreeBeyond (s^3*N) Y ∧
      Real.log (Z.card:ℝ) ≤ Real.log (Y.card:ℝ) + 1728*(N:ℝ)^3/s := by
  by_cases h : N^4 ≤ s^3*N
  · refine ⟨Z,hz,Subset.rfl,?_,le_add_of_nonneg_right (by positivity)⟩
    intro I hi K _ x hx hgt
    obtain ⟨i,hx'⟩ := hgt
    exact False.elim ((fits (hv _ hi) hx i).not_ge ((hw _ hi).trans (h.trans hx')))
  obtain ⟨V,hv',hsub,he,hsize⟩ := heavy_class (f:=record (N^4) (s^3*N))
    (Y:=Z.image (record (N^4) (s^3*N))) hz (fun _ hi ↦ mem_image_of_mem _ hi)
  obtain ⟨Y,hy,hys,hagree,hcost⟩ := trim_tail (s:=2*s) hN (by positivity) hv'
    (fun I hi ↦ hv _ (hsub hi)) (fun I hi ↦ hw _ (hsub hi))
  refine ⟨Y,hy,Subset.trans hys hsub,?_,?_⟩
  · intro I hi K hk x hx hgt
    by_cases hfar : ∃ i, (2*s)^3*N ≤ x i
    · exact hagree _ hi _ hk _ hx hfar
    push Not at hfar
    have hhi : ∀ i, x i < 8*(s^3*N) := by
      rw [show 8*(s^3*N) = (2*s)^3*N by ring]
      exact hfar
    exact rec_equal (hv _ (hsub (hys hi))) (hv _ (hsub (hys hk))) (hw _ (hsub (hys hi)))
      (by positivity) (he _ (hys hi) _ (hys hk)) hx hgt hhi
  · have hl := log_card_mul hz.card_pos hsize
    have hb := slab_entropy hs hN hz hv hw
    have hm : 1728*(N:ℝ)^3/((2*s:ℕ):ℝ) = 864*(N:ℝ)^3/s := by
      push_cast
      field_simp
      ring
    rw [hm] at hcost
    rw [show 1728*(N:ℝ)^3/s = 2*(864*(N:ℝ)^3/s) by ring]
    linarith
termination_by N^4 - s^3*N
decreasing_by
  have ht : 0 < s^3*N := by positivity
  rw [show (2*s)^3*N = 8*(s^3*N) by ring]
  omega

lemma clip_inj {M : ℕ} {Y : Finset Shape} (ha : agreeBeyond M Y) (hv : ∀ I ∈ Y, Valid I) :
    Set.InjOn (fun I ↦ clip I M) (Y : Set Shape) := by
  intro I hI K hK he
  ext x
  by_cases h : ∃ i, M ≤ x i
  · exact ⟨fun hx ↦ ha _ hI _ hK _ hx h,fun hx ↦ ha _ hK _ hI _ hx h⟩
  push Not at h
  change clip I M = clip K M at he
  rw [clip_mem (hv _ hI) h,clip_mem (hv _ hK) h,he]

theorem core_family {N s n : ℕ} (hN : 0 < N) (hs : 0 < s) (hn : n ≤ N^4) :
    ∃ X : Finset Height, X.Nonempty ∧ (∀ H ∈ X, Core (s^3*N) n H) ∧
      Real.log (solidPartitions n) ≤ Real.log (X.card:ℝ) + 1728*(N:ℝ)^3/s := by
  classical
  have hz : (shapes n).Nonempty := card_pos.mp (by rw [shapes_count]; exact solid_pos _)
  obtain ⟨Y,hy,hys,hagree,hcost⟩ := trim_tail hN hs hz
    (fun _ h ↦ (shapes_spec.mp h).2) (fun _ h ↦ (shapes_spec.mp h).1.le.trans hn)
  refine ⟨Y.image (fun I ↦ clip I (s^3*N)), Y.image_nonempty.mpr hy,?_,?_⟩
  · intro H hh
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hh
    obtain ⟨hc,hv⟩ := shapes_spec.mp (hys hi)
    exact clip_core hv _ hc.le
  · rw [card_image_of_injOn (clip_inj hagree (fun _ h ↦ (shapes_spec.mp (hys h)).2))]
    rwa [shapes_count] at hcost

lemma log_bound {N n : ℕ} (hN : 0 < N) (hn : n ≤ N^4) :
    Real.log (solidPartitions n) ≤ 1730*(N:ℝ)^3 := by
  obtain ⟨X,hx,hc,hcost⟩ := core_family hN (s:=1) (by decide) hn
  have : NeZero N := ⟨hN.ne'⟩
  simp only [one_pow, one_mul, Nat.cast_one, div_one] at hc hcost
  linarith [log_core hx hc]

end
end SolidRate

/-! ## Comparison of each block rate with the global lower limit. -/

namespace SolidRate
open Filter Finset
open OMA.S_oeis_a395261
open scoped Topology
noncomputable section

def root (n : ℕ) := (n:ℝ)^(1/4:ℝ)

lemma root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := Real.rpow_pos_of_pos (by positivity) _

lemma root_four (n : ℕ) : root n ^ 4 = (n:ℝ) := by
  unfold root
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma root_three (n : ℕ) : root n ^ 3 = (n:ℝ)^(3/4:ℝ) := by
  unfold root
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma root_top : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp tendsto_natCast_atTop_atTop

def rate (n : ℕ) : ℝ := Real.log (solidPartitions n) / root n ^ 3
def C := liminf rate atTop

lemma rate_low : IsBoundedUnder (· ≥ ·) atTop rate := by
  apply isBoundedUnder_of_eventually_ge (a:=0)
  exact Eventually.of_forall fun n ↦ div_nonneg (Real.log_natCast_nonneg _)
    (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

lemma root_le_pow {n N : ℕ} (h : root n ≤ N) : n ≤ N^4 := by
  have hx := pow_le_pow_left₀ (show 0 ≤ root n from Real.rpow_nonneg (Nat.cast_nonneg _) _) h 4
  rw [root_four] at hx
  exact_mod_cast hx

lemma rate_co : IsCoboundedUnder (· ≥ ·) atTop rate := by
  apply isCoboundedUnder_ge_of_eventually_le _ (x:=1730*2^3)
  filter_upwards [root_top.eventually (eventually_ge_atTop 1)] with n h
  have hp : 0 < root n := by linarith
  have hn : 0 < ⌈root n⌉₊ := Nat.cast_pos (α:=ℝ) |>.mp (hp.trans_le (Nat.le_ceil _))
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  apply (log_bound hn (root_le_pow (Nat.le_ceil _))).trans
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [Nat.ceil_lt_add_one hp.le]) _) (by positivity)

lemma log_cost : Tendsto (fun n : ℕ ↦ Real.log ((n:ℝ)+1)/root n^3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)/root n^3) atTop (𝓝 0) := by
    simp only [root_three]
    exact (isLittleO_log_rpow_atTop (by norm_num : 0 < (3/4:ℝ))).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n ↦ root n^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp root_top
  have h3 := (h2.const_div_atTop (Real.log 2)).add h1
  rw [zero_add] at h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_nonneg (Real.log_nonneg (by simp))
      (pow_nonneg (root_pos hn).le _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hl : Real.log ((n:ℝ)+1) ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)] at hl
    rw [← add_div]
    exact div_le_div_of_nonneg_right hl (pow_nonneg (root_pos hn).le _)

theorem amplification {A : ℕ} {d : ℝ} (ha : 0 < A) (hd : 0 < d)
    (h : ∀ T : ℕ, 0 < T → ∀ n : ℕ, (T*d)^4 ≤ (n:ℝ) →
      A^(T^3) ≤ (n+1)*solidPartitions n) :
    Real.log (A:ℝ) ≤ C*d^3 := by
  let t := fun n : ℕ ↦ ⌊(1/d)*root n⌋₊
  have ht : Tendsto t atTop atTop :=
    tendsto_nat_floor_atTop.comp (root_top.const_mul_atTop (by positivity : 0 < 1/d))
  have hs : Tendsto (fun n : ℕ ↦ (t n:ℝ)/root n) atTop (𝓝 (1/d)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 1/d)).comp root_top
  have hl := ((hs.pow 3).mul_const (Real.log A)).sub log_cost
  rw [sub_zero, one_div, inv_pow, inv_mul_eq_div] at hl
  rw [← div_le_iff₀ (by positivity : 0 < d^3)]
  unfold C
  rw [← hl.liminf_eq]
  apply liminf_le_liminf _ hl.isBoundedUnder_ge rate_co
  filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0:ℕ)] with n ht' hn
  have hp := root_pos hn
  have hc : (t n:ℝ)*d ≤ root n := by
    rw [← le_div_iff₀ hd]
    have hu : (t n:ℝ) ≤ 1/d*root n := Nat.floor_le (by positivity)
    simpa [one_div,div_eq_mul_inv,mul_comm] using hu
  have hb := h (t n) ht' n ((pow_le_pow_left₀ (by positivity) hc 4).trans_eq (root_four _))
  have hi := log_card_mul (pow_pos ha _) hb
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hi
  unfold rate
  rw [div_pow, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma C_pos : 0 < C := by
  have h : Real.log 2 ≤ C*2^3 := by
    apply amplification (A:=2) (by decide) (by norm_num)
    intro T _ n hn
    have he : (2*T)^4 ≤ n := by
      rw [mul_comm] at hn
      exact_mod_cast hn
    exact (ripple_count T).trans (Nat.mul_le_mul (Nat.succ_le_succ he) (solid_mono he))
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

lemma packet_volume {n T m L E N B : ℕ} {ε η : ℝ}
    (hη : 0 < η) (hε : 44*ε*(B:ℝ)^4 = η) (hn : n ≤ N^4) (hm : m*L = B*N)
    (he : (E:ℝ) ≤ 2*ε*L) :
    ((T^4*n+(m*(T*L))^3*(22*m*T*E):ℕ):ℝ) ≤ ((T:ℝ)*((1+η)*N))^4 := by
  have hm' : (m:ℝ)*L = (B:ℝ)*N := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ (N:ℝ)^4 := by exact_mod_cast hn
  have he' : (m:ℝ)*E ≤ 2*ε*((B:ℝ)*N) :=
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by rw [← hm']; ring)
  have ha : (1+η) ≤ (1+η)^4 := le_self_pow₀ (by linarith) (by decide)
  push_cast
  calc
    _ = (T:ℝ)^4*n + (T:ℝ)^4*22*((B:ℝ)*N)^3*((m:ℝ)*E) := by rw [← hm']; ring
    _ ≤ (T:ℝ)^4*N^4 + (T:ℝ)^4*22*((B:ℝ)*N)^3*(2*ε*((B:ℝ)*N)) :=
      add_le_add (mul_le_mul_of_nonneg_left hn' (by positivity))
        (mul_le_mul_of_nonneg_left he' (by positivity))
    _ = (T:ℝ)^4*N^4*(1+η) := by rw [← hε]; ring
    _ ≤ (T:ℝ)^4*N^4*(1+η)^4 := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

lemma packet_log {n m L N B : ℕ} [NeZero m] [NeZero L] [NeZero N] {ε η U : ℝ}
    (p : Packet m L n U (ε*L)) (hη : 0 < η) (hU : 0 < U) (hε : 44*ε*(B:ℝ)^4 = η)
    (hn : n ≤ N^4) (hm : m*L = B*N) (hl : 3*U+2 ≤ ε*L) :
    Real.log (p.family.card:ℝ) ≤ C*((1+η)*N)^3 := by
  let E := ⌈ε*L+3*U+1⌉₊
  have he : ε*L+3*U+1 ≤ (E:ℝ) := Nat.le_ceil _
  have hu : (E:ℝ) < ε*L+3*U+1+1 := Nat.ceil_lt_add_one (by linarith)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine amplification (card_pos.mpr ⟨_,p.member⟩) (by positivity) ?_
  intro T hT k hk
  have : NeZero T := ⟨hT.ne'⟩
  apply packet_count (E:=E) (m:=m) (L:=L) (T:=T) p (by linarith) (by linarith)
  have hv := packet_volume (E:=E) (T:=T) hη hε hn hm (by linarith)
  exact Nat.cast_le (α:=ℝ) |>.mp (hv.trans hk)

lemma fine_bound {d J B N : ℕ} (η : ℝ) (h : (Fintype.card (Slot d J):ℝ)*4*B ≤ η*(N:ℝ)^2) :
    fineCost d J (B*N) ≤ η*(N:ℝ)^3 := by
  have hl : (B:ℝ)^4*N^4 + 1 ≤ ((B:ℝ)*N+1)^4 := by
    linarith [show 0 ≤ (4:ℝ)*B*N+6*B^2*N^2+4*B^3*N^3 by positivity]
  have ha := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at ha
  norm_num at ha
  have ht : Real.log ((B:ℝ)^4*N^4+1) ≤ 4*((B:ℝ)*N) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (B:ℝ)*N+1 by positivity)]
  unfold fineCost
  rw [Nat.cast_mul,mul_pow]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Fintype.card (Slot d J))),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]


set_option maxHeartbeats 600000 in
lemma stage {η ε σ : ℝ} (c : Params ε σ) {s B N K n : ℕ}
    (hη : 0 < η) (hs : 0 < s) (hB : B = s^3) (hK : 0 < K) (hN : N = c.d^c.J*K)
    (hn : n ≤ N^4) (hε : 44*ε*(B:ℝ)^4 = η) (hσ : σ*(B:ℝ)^3 = η)
    (hr : 1728 ≤ η*s) (he : 0 < ε)
    (hl : 3*c.U+2 ≤ ε*K)
    (hf : (Fintype.card (Slot c.d c.J):ℝ)*4*B ≤ η*(K:ℝ)) :
    Real.log (solidPartitions n) ≤ (C*(1+η)^3 + 3*η)*(N:ℝ)^3 := by
  have : NeZero c.d := c.nzd
  have hd := pow_pos (NeZero.pos c.d) c.J
  have hB' : 0 < B := hB.symm ▸ pow_pos hs _
  have hN' := Nat.le_mul_of_pos_left K hd
  rw [← hN] at hN'
  have hN₀ := hK.trans_le hN'
  have : NeZero N := ⟨hN₀.ne'⟩
  have : NeZero (B*K) := ⟨(Nat.mul_pos hB' hK).ne'⟩
  have hm : c.d^c.J*(B*K) = B*N := by rw [hN]; ring
  obtain ⟨X,hx,hc,hsize⟩ := core_family hN₀ hs hn
  rw [← hB, ← hm] at hc
  obtain ⟨m,L,hm₀,hL,hML,p,hp⟩ := c.make_packet hx hc
  rw [hm] at hML hp
  have hl' : K ≤ L := (Nat.le_mul_of_pos_left _ hB').trans hL
  have : NeZero m := ⟨hm₀.ne'⟩
  have : NeZero L := ⟨(hK.trans_le hl').ne'⟩
  have h₁ := packet_log p hη c.hU hε hn hML
    (hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl') he.le))
  have h₂ : fineCost c.d c.J (B*N) ≤ η*(N:ℝ)^3 := by
    apply fine_bound
    have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN₀)
    exact hf.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hN').trans (le_self_pow₀ h1 (by decide))) hη.le)
  have h₃ : 1728*(N:ℝ)^3/s ≤ η*(N:ℝ)^3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N:ℝ)^3 by positivity)]
  rw [Nat.cast_mul, mul_pow, ← mul_assoc σ, hσ] at hp
  linarith

lemma stages {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, n ≤ (D*K)^4 →
      Real.log (solidPartitions n) ≤ (C*(1+η)^3 + 3*η)*((D*K:ℕ):ℝ)^3 := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1728/η)
  have hs' : 0 < (s:ℝ) := lt_trans (by positivity) hs
  have hs₀ := Nat.cast_pos.mp hs'
  let B := s^3
  have hB : 0 < (B:ℝ) := Nat.cast_pos.mpr (pow_pos hs₀ _)
  let ε := η/(44*(B:ℝ)^4)
  let σ := η/(B:ℝ)^3
  have he : 0 < ε := by unfold ε; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨c⟩ := Params.exists he hσ
  have h₁ : 44*ε*(B:ℝ)^4 = η := by unfold ε; field_simp
  have h₂ : σ*(B:ℝ)^3 = η := by unfold σ; field_simp
  have h₃ : 1728 ≤ η*s := by linarith [(div_lt_iff₀ hη).mp hs]
  have h₄ := (tendsto_natCast_atTop_atTop.const_mul_atTop he).eventually
    (eventually_ge_atTop (3*c.U+2))
  have h₅ := (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually
    (eventually_ge_atTop ((Fintype.card (Slot c.d c.J):ℝ)*4*B))
  refine ⟨c.d^c.J,pow_pos (Nat.pos_of_ne_zero c.nzd.out) _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),h₄,h₅] with K hK hl hf
  exact fun n hn ↦ stage c hη hs₀ (B:=B) rfl hK rfl hn h₁ h₂ h₃ he hl hf

lemma approx_upper {η b : ℝ} (hη : 0 < η) (hb : C*(1+η)^3 + 3*η < b) :
    ∀ᶠ n : ℕ in atTop, rate n < b := by
  obtain ⟨D,hD,hstage⟩ := stages hη
  have hd : 0 < (D:ℝ) := by positivity
  let a := 1/(D:ℝ)
  let k := fun n : ℕ ↦ ⌈a*root n⌉₊
  have ha : 0 < a := by unfold a; positivity
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp (root_top.const_mul_atTop ha)
  have ht : Tendsto (fun n : ℕ ↦ (k n:ℝ)/root n) atTop (𝓝 a) :=
    (tendsto_nat_ceil_mul_div_atTop ha.le).comp root_top
  let c := C*(1+η)^3 + 3*η
  have hu := ((ht.const_mul (D:ℝ)).pow 3).const_mul c
  rw [show D*a = 1 by unfold a; field_simp,one_pow,mul_one] at hu
  filter_upwards [hk.eventually hstage, hu.eventually (gt_mem_nhds hb),
    eventually_gt_atTop (0:ℕ)] with n hs hl hn
  have hp := root_pos hn
  have hc : root n ≤ ((D*k n:ℕ):ℝ) := by
    rw [Nat.cast_mul, mul_comm, ← div_le_iff₀ hd]
    have h : a*root n ≤ (k n:ℝ) := Nat.le_ceil _
    simpa [a,one_div,div_eq_mul_inv,mul_comm] using h
  unfold rate
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hs n (root_le_pow hc)) (by positivity))
  change c * (D*((k n:ℝ)/root n))^3 < b at hl
  rw [← mul_div_assoc,div_pow,← mul_div_assoc,← Nat.cast_mul] at hl
  exact hl

theorem solid_limit : Tendsto rate atTop (𝓝 C) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ eventually_lt_of_lt_liminf h rate_low,?_⟩
  intro b hb
  have hc : Continuous (fun x : ℝ ↦ C*(1+x)^3 + 3*x) := by fun_prop
  have hl : Tendsto (fun x : ℝ ↦ C*(1+x)^3 + 3*x) (𝓝[>] 0) (𝓝 C) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨x,hx,h⟩ := (eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds hb))).exists
  exact approx_upper hx h

end
end SolidRate

/-!
## Convolution transfer

Adapted from @Air-crypto, open-math-agents PR #175414, licensed under Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/e9f83c8f5da144d744a5d70d316ce538aea01846/reductions/oeis-a395261.R1.lean

Retained the midpoint and convolution lemmas, changed the namespace, omitted the
hypothesis definitions and auxiliary positivity proof, and applied the transfer
directly to the rate proved above.
-/

open Filter Finset
open scoped Topology Asymptotics
namespace SolidRate.Transfer

private theorem midpoint_bound {a x y : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^a + y^a ≤ (2 : ℝ)^(1-a)*(x+y)^a := by
  have h : (1/2 : ℝ) • x^a + (1/2 : ℝ) • y^a ≤ ((1/2 : ℝ) • x + (1/2 : ℝ) • y)^a :=
    (Real.concaveOn_rpow ha.le ha₁).2
    (show x ∈ Set.Ici (0 : ℝ) from hx) (show y ∈ Set.Ici (0 : ℝ) from hy)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x+1/2*y = (x+y)/2 by ring, Real.div_rpow (by positivity) (by norm_num)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one, div_mul_eq_mul_div]
  have hh := (le_div_iff₀ (show 0 < (2 : ℝ)^a by positivity)).mp h
  apply (le_div_iff₀ (show 0 < (2 : ℝ)^a by positivity)).mpr
  nlinarith only [hh]

private theorem floor_half :
    Tendsto (fun n : ℕ => ((n/2 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := (1/2 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro n
  change (⌊(1/2 : ℝ)*(n : ℝ)⌋₊ : ℝ)/(n : ℝ) = ((n/2 : ℕ) : ℝ)/(n : ℝ)
  rw [show (1/2 : ℝ)*(n : ℝ) = (n : ℝ)/2 by ring]
  simpa using congrArg (fun u : ℕ => (u : ℝ) / (n : ℝ)) (Nat.floor_div_natCast (n : ℝ) 2)


private theorem ceil_half :
    Tendsto (fun n : ℕ => ((n-n/2 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub
    floor_half
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Nat.cast_sub (Nat.div_le_self _ _), sub_div, div_self (by positivity)]

private theorem halfScale (a : ℝ) :
    (1/2 : ℝ)^a + (1/2 : ℝ)^a = (2 : ℝ)^(1-a) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one,
    Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2), Real.one_rpow]
  ring

private theorem split_limit {f : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun n : ℕ => Real.log (f n)/(n:ℝ)^a) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (Real.log (f (n/2)) + Real.log (f (n-n/2)))/(n:ℝ)^a)
      atTop (𝓝 ((2 : ℝ)^(1-a)*C)) := by
  have hindex₁ : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 (fun N => (eventually_ge_atTop (2*N)).mono fun n hn => by omega)
  have hindex₂ : Tendsto (fun n : ℕ => n-n/2) atTop atTop :=
    tendsto_atTop.2 (fun N => (eventually_ge_atTop (2*N)).mono fun n hn => by omega)
  have hcont := Real.continuousAt_rpow_const (1/2 : ℝ) a (Or.inr ha.le)
  have hh₁ := (hf.comp hindex₁).mul (hcont.tendsto.comp floor_half)
  have hh₂ := (hf.comp hindex₂).mul (hcont.tendsto.comp ceil_half)
  have h := hh₁.add hh₂
  rw [← mul_add,halfScale,mul_comm C] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity), add_div]
  have h₁ : 0 < ((n/2 : ℕ):ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n/2 by omega)) _
  have h₂ : 0 < ((n-n/2 : ℕ):ℝ)^a :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n-n/2 by omega)) _
  field_simp


/-- The logarithmic asymptotic of the self-convolution of a positive sequence,
at sublinear power scale. The midpoint supplies the lower bound. Concavity
bounds all summands by the same exponential scale. -/
theorem convolution_limit {f : ℕ → ℝ} {a C : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hfpos : ∀ n, 0 < f n) (hC : 0 ≤ C)
    (hf : Tendsto (fun n : ℕ => Real.log (f n)/(n:ℝ)^a) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => Real.log (∑ k ∈ range (n+1), f k * f (n-k))/(n:ℝ)^a)
      atTop (𝓝 ((2 : ℝ)^(1-a)*C)) := by
  let A := (2 : ℝ)^(1-a)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAtop : Tendsto (fun n : ℕ => (n : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hspos n : 0 < ∑ k ∈ range (n+1), f k * f (n-k) :=
    Finset.sum_pos (fun k _ => mul_pos (hfpos k) (hfpos (n-k))) (by simp)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [(tendsto_order.1 (split_limit ha hf)).1 b hb] with n hn
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.log_mul (hfpos _).ne' (hfpos _).ne']
    exact Real.log_le_log (mul_pos (hfpos _) (hfpos _))
      (Finset.single_le_sum (fun k _ => mul_nonneg (hfpos k).le (hfpos (n-k)).le)
        (mem_range.mpr (by omega : n/2 < n+1)))
  · intro b hb
    let e := (b-A*C)/(2*A)
    have he : 0 < e := div_pos (sub_pos.mpr hb) (by positivity)
    have hCe : 0 < C+e := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hf).2 (C+e) (by linarith))
    let D := ∑ n ∈ range (N+1), |Real.log (f n)|
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbound (n : ℕ) : Real.log (f n) ≤ D+(C+e)*(n:ℝ)^a := by
      by_cases h : N+1 ≤ n
      · have hn : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
        have ht := (div_lt_iff₀ hn).mp (hN n (by omega))
        linarith
      · have hh : |Real.log (f n)| ≤ D := Finset.single_le_sum
          (fun i _ => abs_nonneg (Real.log (f i))) (mem_range.mpr (by omega))
        exact (le_abs_self _).trans (hh.trans (le_add_of_nonneg_right
          (mul_nonneg hCe.le (Real.rpow_nonneg (by positivity) _))))
    have term_upper (n k : ℕ) (hk : k ∈ range (n+1)) :
        f k * f (n-k) ≤ Real.exp (2*D+A*(C+e)*(n:ℝ)^a) := by
      have hkn : k ≤ n := by have := mem_range.mp hk; omega
      have hc := midpoint_bound ha ha₁ (show 0 ≤ (k:ℝ) by positivity)
        (show 0 ≤ ((n-k:ℕ):ℝ) by positivity)
      rw [← Nat.cast_add, Nat.add_sub_of_le hkn] at hc
      have hh := mul_le_mul_of_nonneg_left hc hCe.le
      apply Real.le_exp_of_log_le
      rw [Real.log_mul (hfpos _).ne' (hfpos _).ne']
      nlinarith only [hbound k,hbound (n-k),hh]
    have hlog (n : ℕ) : Real.log (∑ k ∈ range (n+1), f k * f (n-k)) ≤
        Real.log ((n:ℝ)+1)+2*D+A*(C+e)*(n:ℝ)^a := by
      have hh : (∑ k ∈ range (n+1), f k * f (n-k)) ≤
          ((n:ℝ)+1)*Real.exp (2*D+A*(C+e)*(n:ℝ)^a) :=
        (Finset.sum_le_sum (s := range (n+1)) (term_upper n)).trans_eq (by simp)
      have ht := Real.log_le_log (hspos n) hh
      rw [Real.log_mul (by positivity : (n:ℝ)+1 ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at ht
      linarith
    have htlog : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(n:ℝ)^a) atTop (𝓝 0) := by
      have hsmall : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)^a) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hbig := (hAtop.const_div_atTop (Real.log 2)).add hsmall
      rw [zero_add] at hbig
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig
      · exact Eventually.of_forall fun n => div_nonneg
          (Real.log_nonneg (by linarith [show 0 ≤ (n : ℝ) by positivity])) (Real.rpow_nonneg (by positivity) _)
      · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hle : Real.log ((n:ℝ)+1) ≤ Real.log (2*(n:ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity : (n:ℝ) ≠ 0)] at hle
        rw [← add_div]
        exact div_le_div_of_nonneg_right hle (by positivity)
    have herror := htlog.add (hAtop.const_div_atTop (2*D))
    rw [zero_add] at herror
    have hmargin : 0 < b-A*(C+e) := by
      have heq : 2*A*e=b-A*C := by
        dsimp [e]
        field_simp
      nlinarith only [heq,hb]
    filter_upwards [(tendsto_order.1 herror).2 _ hmargin, eventually_gt_atTop (0:ℕ)] with n hn hnpos
    have hn' : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos (by positivity) _
    have hh := (div_le_div_iff_of_pos_right hn').mpr (hlog n)
    rw [add_div, add_div, mul_div_cancel_right₀ _ hn'.ne'] at hh
    linarith

end SolidRate.Transfer

open OMA.S_oeis_a395261 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a395261.main := by
  have h : Tendsto (fun n : ℕ ↦ Real.log (solidPartitions n) / (n:ℝ)^(3/4:ℝ))
      atTop (𝓝 SolidRate.C) := by
    have hs := SolidRate.solid_limit
    unfold SolidRate.rate at hs
    simpa only [SolidRate.root_three] using hs
  refine ⟨SolidRate.C,SolidRate.C_pos,h,?_⟩
  have hc := SolidRate.Transfer.convolution_limit (f:=fun n ↦ (solidPartitions n : ℝ))
    (by norm_num : (0:ℝ) < 3/4) (by norm_num : (3/4:ℝ) ≤ 1)
    (fun n ↦ by exact_mod_cast SolidRate.solid_pos n) SolidRate.C_pos.le h
  simpa [selfConvolution, show (1:ℝ) - 3/4 = 1/4 by norm_num] using hc
