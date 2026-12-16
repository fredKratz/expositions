import OMAStatements.S_oeis_a183712
import Mathlib

namespace OMA.Helpers_a183712
open OMA.S_oeis_a183712

/-! Four-class transfer quotient. The array-counting bridge and the analytic argument
are adapted with credit from @ppleskov, upstream proof blob d7d4e2d147bf1799a280bd3567210b5d26f9e157,
https://github.com/lefttosolve2/open-math-agents/pull/41470.
For @follperson, OpenAI Codex (gpt-6.1-sol) constructed the four-class quotient
and the simultaneous-translation proof. OpenAI Codex (gpt-6.2-astra) coordinated
verification and submission. -/
abbrev Row := Fin 3 → Fin 5

abbrev Ok {n : ℕ} (x : Fin (n + 1) → Fin 3 → Fin 5) : Prop := ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)

def cntR (n : ℕ) (i : Row) : ℕ :=
  (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 → Fin 5 => Ok x ∧ x (Fin.last n) = i).card

theorem collapse (r : Row) (g : Row → ℕ) :
    ∑ i : Row, (if r = i then g i else 0) = g r := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem N_cnt (n : ℕ) : N n = ∑ i, cntR n i := by
  unfold N cntR
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := collapse (x (Fin.last n)) (fun _ => if Ok x then 1 else 0)
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : Ok x <;> by_cases h2 : x (Fin.last n) = i <;> simp [h1, h2]

theorem ok_snoc {n : ℕ} (x : Fin (n + 1) → Fin 3 → Fin 5) (r : Fin 3 → Fin 5) :
    Ok (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) ↔ Ok x ∧ BlockOK (x (Fin.last n)) r := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (Fin.castSucc i)
      rwa [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at this
    · have := h (Fin.last n)
      rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] at this
  · rintro ⟨h1, h2⟩ i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact h1 i'
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact h2

def Mn (i j : Row) : ℕ := if BlockOK (i) (j) then 1 else 0

theorem cntR_succ (n : ℕ) (j : Row) : cntR (n + 1) j = ∑ i, Mn i j * cntR n i := by
  unfold cntR
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 3 → Fin 5) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (j)]
  · have e : ∀ x : Fin (n + 1) → Fin 3 → Fin 5,
        (if Ok ((Fin.snocEquiv fun _ => Fin 3 → Fin 5) (j, x)) ∧
            (Fin.snocEquiv fun _ => Fin 3 → Fin 5) (j, x) (Fin.last (n + 1)) = j then 1 else 0) =
          ∑ i : Row, Mn i j * (if Ok x ∧ x (Fin.last n) = i then 1 else 0) := by
      intro x
      show (if Ok (Fin.snoc x (j) : Fin (n + 2) → Fin 3 → Fin 5) ∧
          (Fin.snoc x (j) : Fin (n + 2) → Fin 3 → Fin 5) (Fin.last (n + 1)) = j then 1 else 0) = _
      simp only [ok_snoc, Fin.snoc_last, and_true]
      have := collapse (x (Fin.last n)) (fun i => Mn i j * (if Ok x then 1 else 0))
      rw [show (∑ i : Row, Mn i j * (if Ok x ∧ x (Fin.last n) = i then 1 else 0)) =
          ∑ i : Row, (if x (Fin.last n) = i then Mn i j * (if Ok x then 1 else 0) else 0) from
        Finset.sum_congr rfl fun i _ => by
          by_cases h1 : Ok x <;> by_cases h2 : x (Fin.last n) = i <;> simp [h1, h2]]
      rw [this]
      unfold Mn
      by_cases h1 : Ok x
      · by_cases h3 : BlockOK (x (Fin.last n)) (j)
        · rw [if_pos ⟨h1, h3⟩, if_pos h3, if_pos h1]
        · rw [if_neg (fun h => h3 h.2), if_neg h3, zero_mul]
      · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    show ¬ (Ok (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) ∧
      (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) (Fin.last (n + 1)) = j)
    rw [Fin.snoc_last]
    exact fun h => hr h.2
  · simp

theorem cntR_zero (i : Row) : cntR 0 i = 1 := by
  unfold cntR
  apply Finset.card_eq_one.mpr
  refine ⟨fun _ => i, ?_⟩
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hx⟩
    funext j
    exact (congrArg x (Fin.eq_zero j)).trans hx
  · rintro rfl
    exact ⟨fun j => Fin.elim0 j,rfl⟩


/-! Cyclic relabeling of the five values preserves admissibility. Normalize the
first entry to zero; the two differences determine one of four equitable classes.
The first class is isolated. The active quotient is only three by three. -/
def classTable : Fin 5 → Fin 5 → Fin 4 :=
  ![![0,0,0,0,0],![1,0,0,0,2],![3,2,0,0,0],![3,0,0,0,2],![1,2,0,0,0]]
def color (r : Row) : Fin 4 := classTable (r 1-r 0) (r 2-r 0)
def sizes : Fin 4 → ℕ := ![85,10,20,10]
def Q : Fin 4 → Fin 4 → ℕ := ![![0,0,0,0],![0,2,2,1],![0,1,1,0],![0,1,0,0]]

def shift (t : Fin 5) : Row ≃ Row where
  toFun r := fun i => r i+t
  invFun r := fun i => r i-t
  left_inv r := by funext i; simp
  right_inv r := by funext i; simp

theorem color_shift (t : Fin 5) (r : Row) : color (shift t r) = color r := by
  simp [color,shift]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem admissible_shift : ∀ t a b c d : Fin 5,
    Admissible (a+t) (b+t) (c+t) (d+t) ↔ Admissible a b c d := by decide +kernel

theorem block_shift (t : Fin 5) (r s : Row) :
    BlockOK (shift t r) (shift t s) ↔ BlockOK r s := by
  simp only [BlockOK,shift,Equiv.coe_fn_mk,admissible_shift]

theorem profile_shift (t : Fin 5) (j : Row) (c : Fin 4) :
    (∑ i : Row, if color i = c then Mn i j else 0) =
      ∑ i : Row, if color i = c then Mn i (shift t j) else 0 := by
  apply Fintype.sum_equiv (shift t)
  intro i
  simp only [color_shift,Mn,block_shift]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem representative0 : ∀ b : Fin 5, ∀ c : Fin 4,
    (∑ i : Row, if color i = c then Mn i ![0,0,b] else 0) =
      Q (color ![0,0,b]) c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem representative1 : ∀ b : Fin 5, ∀ c : Fin 4,
    (∑ i : Row, if color i = c then Mn i ![0,1,b] else 0) =
      Q (color ![0,1,b]) c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem representative2 : ∀ b : Fin 5, ∀ c : Fin 4,
    (∑ i : Row, if color i = c then Mn i ![0,2,b] else 0) =
      Q (color ![0,2,b]) c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem representative3 : ∀ b : Fin 5, ∀ c : Fin 4,
    (∑ i : Row, if color i = c then Mn i ![0,3,b] else 0) =
      Q (color ![0,3,b]) c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem representative4 : ∀ b : Fin 5, ∀ c : Fin 4,
    (∑ i : Row, if color i = c then Mn i ![0,4,b] else 0) =
      Q (color ![0,4,b]) c := by decide +kernel

theorem representatives (a b : Fin 5) (c : Fin 4) :
    (∑ i : Row, if color i = c then Mn i ![0,a,b] else 0) = Q (color ![0,a,b]) c := by
  fin_cases a
  · exact representative0 b c
  · exact representative1 b c
  · exact representative2 b c
  · exact representative3 b c
  · exact representative4 b c

theorem normalize (j : Row) : shift (-j 0) j = ![0,j 1-j 0,j 2-j 0] := by
  funext i
  fin_cases i <;> simp [shift,sub_eq_add_neg]

theorem profile (j : Row) (c : Fin 4) :
    (∑ i : Row, if color i = c then Mn i j else 0) = Q (color j) c := by
  have h := profile_shift (-j 0) j c
  rw [normalize] at h
  rw [h]
  simpa [color] using representatives (j 1-j 0) (j 2-j 0) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem size_profile : ∀ c : Fin 4,
    (∑ i : Row, if color i = c then 1 else 0) = sizes c := by decide +kernel

theorem group (j : Row) (g : Fin 4 → ℕ) :
    (∑ i : Row, Mn i j * g (color i)) = ∑ c : Fin 4, Q (color j) c * g c := by
  simp_rw [← profile j, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def v : ℕ → Fin 4 → ℕ
  | 0 => fun _ => 1
  | n+1 => fun i => ∑ c : Fin 4, Q i c * v n c

theorem cntR_quot (n : ℕ) (i : Row) : cntR n i = v n (color i) := by
  induction n generalizing i with
  | zero => exact cntR_zero i
  | succ n ih =>
    rw [cntR_succ]
    simp_rw [ih]
    exact group i (v n)

theorem N_v_nat (n : ℕ) : N n = ∑ c : Fin 4, sizes c * v n c := by
  rw [N_cnt]
  simp_rw [cntR_quot, ← size_profile, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem N_v (n : ℕ) : (N n : ℤ) = 85*v n 0+10*v n 1+20*v n 2+10*v n 3 := by
  rw [N_v_nat]
  simp [Fin.sum_univ_succ,sizes]
  ring

theorem recV (n : ℕ) (i : Fin 4) :
    (v (n+4) i : ℤ) = 3*v (n+3) i+v (n+2) i-v (n+1) i := by
  fin_cases i <;> simp [v,Q,Fin.sum_univ_succ] <;> ring

theorem recN (t : ℕ) : (N (t + 4) : ℤ) = 3 * N (t + 3) + N (t + 2) - N (t + 1) := by
  rw [N_v,N_v,N_v,N_v]
  have h0 := recV t 0
  have h1 := recV t 1
  have h2 := recV t 2
  have h3 := recV t 3
  linarith

theorem N1 : (N 1 : ℤ) = 100 := by rw [N_v]; decide +kernel
theorem N2 : (N 2 : ℤ) = 340 := by rw [N_v]; decide +kernel
theorem N3 : (N 3 : ℤ) = 1080 := by rw [N_v]; decide +kernel

open Filter Topology in
set_option maxHeartbeats 1000000 in
theorem asym (b : ℕ → ℝ) (h0 : b 0 = 5) (h1 : b 1 = 17) (h2 : b 2 = 54)
    (hrec : ∀ t, b (t + 3) = 3 * b (t + 2) + b (t + 1) - b t) :
    ∃ k c : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k ∧
      IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c ∧
      Tendsto (fun n : ℕ => b n / k ^ (n + 1)) atTop (𝓝 c) := by
  -- the dominant root
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ : ∃ r ∈ Set.Icc (3.2 : ℝ) 3.25, r ^ 3 - 3 * r ^ 2 - r + 1 = 0 := by
    have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) (Set.Icc 3.2 3.25) := by fun_prop
    have := intermediate_value_Icc (by norm_num : (3.2 : ℝ) ≤ 3.25) hc
    exact this ⟨by norm_num, by norm_num⟩
  set D := -3 * r ^ 2 + 6 * r + 13 with hD
  have hDpos : 0 < D := by nlinarith
  set s := Real.sqrt D with hs
  have hss : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg D
  have hDl : 0.81 < D := by nlinarith
  have hDu : D < 1.48 := by nlinarith
  have hsl : 0.9 < s := by nlinarith
  have hsu : s < 1.22 := by nlinarith
  set r2 := (3 - r + s) / 2 with hr2d
  set r3 := (3 - r - s) / 2 with hr3d
  -- the other roots
  have Q : ∀ x : ℝ, x ^ 3 - 3 * x ^ 2 - x + 1 = (x - r) * (x - r2) * (x - r3) := by
    intro x; simp only [hr2d, hr3d]; linear_combination (x / 4 - r / 4) * hss + hr
  have hr2l : 0.3 < r2 := by simp only [hr2d]; linarith
  have hr2u : r2 < 0.52 := by simp only [hr2d]; linarith
  have hr3l : -0.75 < r3 := by simp only [hr3d]; linarith
  have hr3u : r3 < -0.5 := by simp only [hr3d]; linarith
  have root : ∀ y : ℝ, y = r ∨ y = r2 ∨ y = r3 → ∀ t : ℕ, y ^ (t + 3) = 3 * y ^ (t + 2) + y ^ (t + 1) - y ^ t := by
    intro y hy t
    have h3 : y ^ 3 - 3 * y ^ 2 - y + 1 = 0 := by
      rw [Q]; rcases hy with rfl | rfl | rfl <;> ring
    have : y ^ (t + 3) - 3 * y ^ (t + 2) - y ^ (t + 1) + y ^ t = y ^ t * (y ^ 3 - 3 * y ^ 2 - y + 1) := by ring
    rw [h3, mul_zero] at this; linarith
  have d12 : r - r2 ≠ 0 := by linarith
  have d13 : r - r3 ≠ 0 := by linarith
  have d23 : r2 - r3 ≠ 0 := by linarith
  set A := (b 2 - (r2 + r3) * b 1 + r2 * r3 * b 0) / ((r - r2) * (r - r3)) with hA
  set B := (b 2 - (r + r3) * b 1 + r * r3 * b 0) / ((r2 - r) * (r2 - r3)) with hB
  set C := (b 2 - (r + r2) * b 1 + r * r2 * b 0) / ((r3 - r) * (r3 - r2)) with hC
  have closed : ∀ t, b t = A * r ^ t + B * r2 ^ t + C * r3 ^ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | ht
      · simp only [hA, hB, hC, pow_zero, mul_one]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · simp only [hA, hB, hC, pow_one]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · simp only [hA, hB, hC]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
        rw [hrec u, ih u (by omega), ih (u + 1) (by omega), ih (u + 2) (by omega),
          root r (Or.inl rfl) u, root r2 (Or.inr (Or.inl rfl)) u, root r3 (Or.inr (Or.inr rfl)) u]
        ring
  have hrpos : 0 < r := by linarith
  have hsum : r2 + r3 = 3 - r := by simp only [hr2d, hr3d]; ring
  have hprod : r2 * r3 = r ^ 2 - 3 * r - 1 := by simp only [hr2d, hr3d]; nlinarith [hss]
  have hden : (r - r2) * (r - r3) = 3 * r ^ 2 - 6 * r - 1 := by nlinarith [hsum, hprod]
  have hden0 : 0 < 3 * r ^ 2 - 6 * r - 1 := by nlinarith
  clear_value r2 r3 s D
  have hAv : A = (5 * r ^ 2 + 2 * r - 2) / (3 * r ^ 2 - 6 * r - 1) := by
    rw [hA, hden, hsum, hprod, h0, h1, h2]; congr 1; ring
  have key : 148 * (5 * r ^ 2 + 2 * r - 2) ^ 3 - 296 * (5 * r ^ 2 + 2 * r - 2) ^ 2 * (r * (3 * r ^ 2 - 6 * r - 1)) +
      90 * (5 * r ^ 2 + 2 * r - 2) * (r * (3 * r ^ 2 - 6 * r - 1)) ^ 2 - (r * (3 * r ^ 2 - 6 * r - 1)) ^ 3 = 0 := by
    linear_combination (-27 * r ^ 6 + 4131 * r ^ 5 - 24711 * r ^ 4 - 19327 * r ^ 3 + 9884 * r ^ 2 + 3552 * r - 1184) * hr
  have hcv : A / r = (5 * r ^ 2 + 2 * r - 2) / (r * (3 * r ^ 2 - 6 * r - 1)) := by
    rw [hAv, div_div]; congr 1; ring
  have hdenr : 0 < r * (3 * r ^ 2 - 6 * r - 1) := mul_pos hrpos hden0
  have gc : 148 * (A / r) ^ 3 - 296 * (A / r) ^ 2 + 90 * (A / r) - 1 = 0 := by
    rw [hcv]
    have hne : r * (3 * r ^ 2 - 6 * r - 1) ≠ 0 := hdenr.ne'
    generalize (5 * r ^ 2 + 2 * r - 2) = n at key ⊢
    generalize r * (3 * r ^ 2 - 6 * r - 1) = d at key hne ⊢
    field_simp
    linear_combination key
  refine ⟨r, A / r, ⟨hr, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hx
    rw [Q] at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · linarith
  · exact gc
  · simp only [Set.mem_ofPred_eq] at hx
    set c := A / r with hcd
    have hc0 : 148 * c ^ 3 - 296 * c ^ 2 + 90 * c - 1 = 0 := gc
    have hcl : 1.5 ≤ c := by
      rw [hcv, le_div_iff₀ hdenr]
      have e1 : 1.5 * (r * (3 * r ^ 2 - 6 * r - 1)) = 4.5 * r ^ 2 + 3 * r - 4.5 := by linear_combination 4.5 * hr
      rw [e1]
      linarith [sq_nonneg (r - 1)]
    by_contra hxc
    push Not at hxc
    have hfac : 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 - (148 * c ^ 3 - 296 * c ^ 2 + 90 * c - 1) =
        (x - c) * (148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90)) := by ring
    rw [hx, hc0, sub_zero] at hfac
    have hpos : 0 < (x - c) * (148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90)) := by
      apply mul_pos (by linarith)
      have k1 : 0 < (x - c) * (x + 2 * c - 2) := mul_pos (by linarith) (by linarith)
      have k2 : 1.5 * c ≤ c * c := by nlinarith
      have k3 : 148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90) =
          148 * ((x - c) * (x + 2 * c - 2)) + (444 * (c * c) - 592 * c + 90) := by ring
      rw [k3]
      nlinarith
    linarith
  · have hq2 : |r2 / r| < 1 := by
      rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos, abs_lt]; constructor <;> linarith
    have hq3 : |r3 / r| < 1 := by
      rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos, abs_lt]; constructor <;> linarith
    have e : ∀ n : ℕ, b n / r ^ (n + 1) = A / r + B / r * (r2 / r) ^ n + C / r * (r3 / r) ^ n := by
      intro n
      rw [closed n, div_pow, div_pow, pow_succ]
      field_simp
    simp only [e]
    have := ((tendsto_const_nhds (x := A / r)).add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq2).const_mul (B / r))).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq3).const_mul (C / r))
    simpa using this


open Filter Topology in
theorem sol : ∃ k c : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k ∧
      IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / k ^ n) atTop (𝓝 c) := by
  have hb : ∀ t, ((a (t + 1) : ℚ) : ℝ) = ((N (t + 1) : ℤ) : ℝ) / 20 := by
    intro t; unfold a; push_cast; rfl
  have b0 : ((a (0 + 1) : ℚ) : ℝ) = 5 := by rw [hb, N1]; norm_num
  have b1 : ((a (1 + 1) : ℚ) : ℝ) = 17 := by rw [hb, N2]; norm_num
  have b2 : ((a (2 + 1) : ℚ) : ℝ) = 54 := by rw [hb, N3]; norm_num
  have br : ∀ t, ((a (t + 3 + 1) : ℚ) : ℝ) = 3 * ((a (t + 2 + 1) : ℚ) : ℝ) + ((a (t + 1 + 1) : ℚ) : ℝ) -
      ((a (t + 1) : ℚ) : ℝ) := by
    intro t
    rw [hb, hb, hb, hb, show t + 3 + 1 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega,
      show t + 1 + 1 = t + 2 by omega]
    have h := recN t
    have h' : ((N (t + 4) : ℤ) : ℝ) = ((3 * N (t + 3) + N (t + 2) - N (t + 1) : ℤ) : ℝ) := by rw [h]
    push_cast at h' ⊢
    rw [h']; ring
  obtain ⟨k, c, hk, hc, hlim⟩ := asym (fun t => ((a (t + 1) : ℚ) : ℝ)) b0 b1 b2 br
  refine ⟨k, c, hk, hc, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact hlim

end OMA.Helpers_a183712

open OMA.Helpers_a183712 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183712.main := sol
