import OMAStatements.S_oeis_a336973
import Mathlib

namespace OMA.S_oeis_a336973

open PowerSeries in
section
end

open PowerSeries

lemma mk_add (u v : ℕ → ℤ) : mk (fun n => u n + v n) = mk u + mk v := by
  ext n; simp [coeff_mk]

lemma coeff_zmul (c : ℤ) (φ : ℤ⟦X⟧) (n : ℕ) : coeff n ((c : ℤ⟦X⟧) * φ) = c * coeff n φ := by
  rw [← map_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul]; simp

lemma mk_zmul (c : ℤ) (u : ℕ → ℤ) : mk (fun n => c * u n) = (c : ℤ⟦X⟧) * mk u := by
  ext n; rw [coeff_zmul]; simp [coeff_mk]

lemma ps_ne_zero (D : ℤ⟦X⟧) (h : constantCoeff D = 1) : D ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

def lat : List ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | [], N, w => if N = 0 then w [] else 0
  | c :: cs, N, w => ∑ y ∈ Finset.range (N / c + 1), lat cs (N - c * y) (fun l => w (y :: l))

def inc : List ℕ → List ℕ
  | [] => []
  | y :: l => (y + 1) :: l

lemma lat_nil (N : ℕ) (w : List ℕ → ℤ) : lat [] N w = if N = 0 then w [] else 0 := rfl
lemma lat_cons (c : ℕ) (cs : List ℕ) (N : ℕ) (w : List ℕ → ℤ) :
    lat (c :: cs) N w = ∑ y ∈ Finset.range (N / c + 1), lat cs (N - c * y) (fun l => w (y :: l)) := rfl

lemma lat_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) (w : List ℕ → ℤ) :
    lat (c :: cs) N w = lat cs N (fun l => w (0 :: l)) +
      (if c ≤ N then lat (c :: cs) (N - c) (fun l => w (inc l)) else 0) := by
  rw [lat_cons, Finset.sum_range_succ' _ (N / c)]
  by_cases h : c ≤ N
  · have hb : 1 ≤ N / c := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hb2 : (N - c) / c = N / c - 1 := by
      have : N = (N - c) + c := by omega
      conv_rhs => rw [this]
      rw [Nat.add_div_right _ (by omega)]; simp
    simp only [h, if_true]
    rw [lat_cons, hb2]
    have e : N / c - 1 + 1 = N / c := by omega
    rw [e, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Finset.mem_range] at hy
    have : N - c * (y + 1) = N - c - c * y := by rw [Nat.mul_succ]; omega
    rw [this]
    rfl
  · have : N / c = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]

def wi (i : ℕ) (l : List ℕ) : ℤ := ((l.getD i 0 : ℕ) : ℤ)
def lc (cs : List ℕ) (N : ℕ) : ℤ := lat cs N (fun _ => 1)
def lw (i : ℕ) (cs : List ℕ) (N : ℕ) : ℤ := lat cs N (wi i)

lemma lc_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) :
    lc (c :: cs) N = lc cs N + (if c ≤ N then lc (c :: cs) (N - c) else 0) := by
  unfold lc; rw [lat_peel c hc]

lemma lat_cong : ∀ (cs : List ℕ) (N : ℕ) (w w' : List ℕ → ℤ),
    (∀ l : List ℕ, l.length = cs.length → w l = w' l) → lat cs N w = lat cs N w'
  | [], N, w, w', h => by
    rw [lat_nil, lat_nil]; split_ifs
    · exact h [] rfl
    · rfl
  | c :: cs, N, w, w', h => by
    rw [lat_cons, lat_cons]
    apply Finset.sum_congr rfl
    intro y _
    apply lat_cong
    intro l hl
    apply h
    simp [hl]

lemma lat_add : ∀ (cs : List ℕ) (N : ℕ) (w w' : List ℕ → ℤ),
    lat cs N (fun l => w l + w' l) = lat cs N w + lat cs N w'
  | [], N, w, w' => by rw [lat_nil, lat_nil, lat_nil]; split_ifs <;> simp
  | c :: cs, N, w, w' => by
    rw [lat_cons, lat_cons, lat_cons, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    exact lat_add cs _ _ _

lemma lat_zero : ∀ (cs : List ℕ) (N : ℕ), lat cs N (fun _ => 0) = 0
  | [], N => by rw [lat_nil]; split_ifs <;> rfl
  | c :: cs, N => by
    rw [lat_cons]
    apply Finset.sum_eq_zero
    intro y _
    exact lat_zero cs _

lemma lw0_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) :
    lw 0 (c :: cs) N = (if c ≤ N then lw 0 (c :: cs) (N - c) + lc (c :: cs) (N - c) else 0) := by
  unfold lw lc
  rw [lat_peel c hc]
  have e0 : lat cs N (fun l => wi 0 (0 :: l)) = 0 := by
    rw [← lat_zero cs N]; apply lat_cong; intro l _; simp [wi]
  rw [e0, zero_add]
  split_ifs with h
  · have e1 : lat (c :: cs) (N - c) (fun l => wi 0 (inc l)) =
        lat (c :: cs) (N - c) (fun l => wi 0 l + 1) := by
      apply lat_cong; intro l hl
      match l, hl with
      | y :: t, _ => simp [wi, inc]
    rw [e1, lat_add]
  · rfl

lemma lwS_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (i N : ℕ) :
    lw (i+1) (c :: cs) N = lw i cs N + (if c ≤ N then lw (i+1) (c :: cs) (N - c) else 0) := by
  unfold lw
  rw [lat_peel c hc]
  have e0 : lat cs N (fun l => wi (i+1) (0 :: l)) = lat cs N (wi i) := by
    apply lat_cong; intro l _; simp [wi]
  rw [e0]
  congr 2

lemma ps_peel (F G H : ℕ → ℤ) (c : ℕ) (h : ∀ N, F N = G N + if c ≤ N then H (N - c) else 0) :
    PowerSeries.mk F = PowerSeries.mk G + PowerSeries.X ^ c * PowerSeries.mk H := by
  ext N
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_mk, h N]
  try (split_ifs <;> simp)

lemma lat_smul : ∀ (cs : List ℕ) (N : ℕ) (r : ℤ) (w : List ℕ → ℤ),
    lat cs N (fun l => r * w l) = r * lat cs N w
  | [], N, r, w => by rw [lat_nil, lat_nil]; split_ifs <;> simp
  | c :: cs, N, r, w => by
    rw [lat_cons, lat_cons, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact lat_smul cs _ r _

lemma lat_lin (cs : List ℕ) (N : ℕ) (α β γ δ : ℤ) :
    lat cs N (fun l => α * wi 0 l + β * wi 1 l + γ * wi 2 l + δ * 1) =
      α * lw 0 cs N + β * lw 1 cs N + γ * lw 2 cs N + δ * lc cs N := by
  rw [lat_add, lat_add, lat_add, lat_smul, lat_smul, lat_smul, lat_smul]
  rfl

lemma mkZ : mk (fun _ : ℕ => (0:ℤ)) = 0 := by ext n; simp [coeff_mk]

lemma mkLc0 : mk (lc []) = 1 := by
  ext n; simp only [coeff_mk, lc, lat_nil, coeff_one]

def tri (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (n / 3), ∑ i ∈ (Finset.Icc k ((n - k) / 2)).filter (fun i => n - i - k < i + k),
    g k i (n - i - k)

lemma tri_eq (N : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    tri (N + 3) g = lat [4, 3, 2] N (fun l => g (l.getD 0 0 + l.getD 1 0 + 1)
      (l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + 1) (2 * l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + 1)) := by
  unfold tri
  simp only [lat_cons, lat_nil]
  rw [Finset.sum_sigma']
  simp only [Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => (⟨N+3-2*x.2-x.1, ⟨x.1 - 1 - (N+3-2*x.2-x.1), x.2 - x.1⟩⟩ : (_ : ℕ) × (_ : ℕ) × ℕ))
    (fun y _ => (⟨y.1+y.2.1+1, y.1+y.2.1+y.2.2+1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨e, f, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨e, f, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have h1 : k = (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + 1 := by omega
    have h2 : i = (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + (i - k) + 1 := by omega
    have h3 : N + 3 - i - k = 2 * (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + (i - k) + 1 := by omega
    rw [← h1, ← h2, ← h3]

lemma rel_c_2 : mk (lc [2]) = mk (lc []) + X^2 * mk (lc [2]) := ps_peel _ _ _ 2 (fun N => lc_peel 2 (by norm_num) [] N)

lemma rel_c_3_2 : mk (lc [3, 2]) = mk (lc [2]) + X^3 * mk (lc [3, 2]) := ps_peel _ _ _ 3 (fun N => lc_peel 3 (by norm_num) [2] N)

lemma rel_c_4_3_2 : mk (lc [4, 3, 2]) = mk (lc [3, 2]) + X^4 * mk (lc [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lc_peel 4 (by norm_num) [3, 2] N)

lemma rel_w0_4_3_2 : mk (lw 0 [4, 3, 2]) = X^4 * (mk (lw 0 [4, 3, 2]) + mk (lc [4, 3, 2])) := by
  have h := ps_peel (lw 0 [4, 3, 2]) (fun _ => 0) (fun N => lw 0 [4, 3, 2] N + lc [4, 3, 2] N) 4 (fun N => by rw [lw0_peel 4 (by norm_num) [3, 2] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w0_3_2 : mk (lw 0 [3, 2]) = X^3 * (mk (lw 0 [3, 2]) + mk (lc [3, 2])) := by
  have h := ps_peel (lw 0 [3, 2]) (fun _ => 0) (fun N => lw 0 [3, 2] N + lc [3, 2] N) 3 (fun N => by rw [lw0_peel 3 (by norm_num) [2] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w1_4_3_2 : mk (lw 1 [4, 3, 2]) = mk (lw 0 [3, 2]) + X^4 * mk (lw 1 [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lwS_peel 4 (by norm_num) [3, 2] 0 N)

lemma rel_w0_2 : mk (lw 0 [2]) = X^2 * (mk (lw 0 [2]) + mk (lc [2])) := by
  have h := ps_peel (lw 0 [2]) (fun _ => 0) (fun N => lw 0 [2] N + lc [2] N) 2 (fun N => by rw [lw0_peel 2 (by norm_num) [] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w1_3_2 : mk (lw 1 [3, 2]) = mk (lw 0 [2]) + X^3 * mk (lw 1 [3, 2]) := ps_peel _ _ _ 3 (fun N => lwS_peel 3 (by norm_num) [2] 0 N)

lemma rel_w2_4_3_2 : mk (lw 2 [4, 3, 2]) = mk (lw 1 [3, 2]) + X^4 * mk (lw 2 [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lwS_peel 4 (by norm_num) [3, 2] 1 N)

def bb : ℕ → ℤ := fun N => (3:ℤ) * lw 0 [4, 3, 2] N + (2:ℤ) * lw 1 [4, 3, 2] N + (1:ℤ) * lw 2 [4, 3, 2] N + (2:ℤ) * lc [4, 3, 2] N
noncomputable def a (n : ℕ) : ℤ := a336973 n

private theorem triangle_sum (n : ℕ) :
    a n = tri n (fun k _ z => ((k + z : ℕ) : ℤ)) := by
  classical
  unfold a a336973 triangles tri
  rw [Nat.cast_sum, Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun t _ => (⟨t.1, t.2.1⟩ : Σ _ : ℕ, ℕ))
    (fun p _ => (p.1, p.2, n - p.2 - p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isTriangle] at h
    simp [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    omega
  · rintro ⟨x,y⟩ h
    simp [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h
    simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isTriangle]
    omega
  · rintro ⟨x,y,z⟩ h
    simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isTriangle] at h
    simp [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨x,y⟩ _
    rfl
  · rintro ⟨x,y,z⟩ h
    simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isTriangle] at h
    have hz : n - y - x = z := by omega
    dsimp
    rw [hz]

lemma atri (n : ℕ) : a n = if 3 ≤ n then bb (n - 3) else 0 := by
  by_cases h : 3 ≤ n
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    rw [if_pos h, triangle_sum, tri_eq N (fun k i z => ((k + z : ℕ) : ℤ)), Nat.add_sub_cancel]
    refine (lat_cong _ N _ (fun l => (3:ℤ) * wi 0 l + (2:ℤ) * wi 1 l + (1:ℤ) * wi 2 l + (2:ℤ) * 1) (fun l _ => ?_)).trans ?_
    · simp only [wi]; push_cast; ring
    · rw [lat_lin]; rfl
  · rw [if_neg h, triangle_sum]
    have he : Finset.Icc 1 (n / 3) = ∅ := by ext k; simp; omega
    simp [tri, he]

theorem mkA : mk a = X^3 * mk bb := by
  ext n
  rw [coeff_mk, atri n, coeff_X_pow_mul', coeff_mk]
theorem keyB : (1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * mk bb = (2 + (2:ℤ⟦X⟧) * X + (3:ℤ⟦X⟧) * X^2 + (3:ℤ⟦X⟧) * X^3 + (5:ℤ⟦X⟧) * X^4 + (4:ℤ⟦X⟧) * X^5 + (4:ℤ⟦X⟧) * X^6) := by
  have hD_c_nil : (1:ℤ⟦X⟧) * mk (lc []) = 1 := by rw [mkLc0]; ring
  have hD_c_2 : (1 + (-1:ℤ⟦X⟧) * X^2) * mk (lc [2]) = (1) := by
    linear_combination (1) * rel_c_2 + (1) * hD_c_nil
  have hD_c_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * mk (lc [3, 2]) = (1) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2) * rel_c_3_2 + (1) * hD_c_2
  have hD_c_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + X^5 + X^6 + X^7 + (-1:ℤ⟦X⟧) * X^9) * mk (lc [4, 3, 2]) = (1) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * rel_c_4_3_2 + (1) * hD_c_3_2
  have hD_w0_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-2:ℤ⟦X⟧) * X^4 + X^5 + (2:ℤ⟦X⟧) * X^6 + (2:ℤ⟦X⟧) * X^7 + X^8 + (-2:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + (-1:ℤ⟦X⟧) * X^11 + X^13) * mk (lw 0 [4, 3, 2]) = (X^4) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + X^5 + X^6 + X^7 + (-1:ℤ⟦X⟧) * X^9) * rel_w0_4_3_2 + (X^4) * hD_c_4_3_2
  have hD_w0_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^8) * mk (lw 0 [3, 2]) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * rel_w0_3_2 + (X^3) * hD_c_3_2
  have hD_w1_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + (2:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (2:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^8 + (-2:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + X^12) * mk (lw 1 [4, 3, 2]) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^8) * rel_w1_4_3_2 + (1) * hD_w0_3_2
  have hD_w0_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + X^4) * mk (lw 0 [2]) = (X^2) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2) * rel_w0_2 + (X^2) * hD_c_2
  have hD_w1_3_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^4 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7) * mk (lw 1 [3, 2]) = (X^2) := by
    linear_combination (1 + (-2:ℤ⟦X⟧) * X^2 + X^4) * rel_w1_3_2 + (1) * hD_w0_2
  have hD_w2_4_3_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^8 + (-2:ℤ⟦X⟧) * X^9 + X^11) * mk (lw 2 [4, 3, 2]) = (X^2) := by
    linear_combination (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^4 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7) * rel_w2_4_3_2 + (1) * hD_w1_3_2
  have hb : mk bb = ((3:ℤ):ℤ⟦X⟧) * mk (lw 0 [4, 3, 2]) + ((2:ℤ):ℤ⟦X⟧) * mk (lw 1 [4, 3, 2]) + ((1:ℤ):ℤ⟦X⟧) * mk (lw 2 [4, 3, 2]) + ((2:ℤ):ℤ⟦X⟧) * mk (lc [4, 3, 2]) := by
    unfold bb
    simp only [mk_add, mk_zmul]
  rw [hb]
  linear_combination (3:ℤ) * ((1 + X + X^2)) * hD_w0_4_3_2 + (2:ℤ) * ((1 + X + X^2 + X^3)) * hD_w1_4_3_2 + (1:ℤ) * ((1 + X + (2:ℤ⟦X⟧) * X^2 + X^3 + X^4)) * hD_w2_4_3_2 + (2:ℤ) * ((1 + X + X^2 + (-1:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^6)) * hD_c_4_3_2
theorem keyZ : (1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * mk a = ((2:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^4 + (3:ℤ⟦X⟧) * X^5 + (3:ℤ⟦X⟧) * X^6 + (5:ℤ⟦X⟧) * X^7 + (4:ℤ⟦X⟧) * X^8 + (4:ℤ⟦X⟧) * X^9) := by
  apply mul_left_cancel₀ (ps_ne_zero ((1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15)) (by simp))
  rw [mkA]
  linear_combination ((1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * X^3) * keyB
theorem keyQ' : mk a - ((-1:ℤ):ℤ⟦X⟧) * (X^1 * mk a) - ((2:ℤ):ℤ⟦X⟧) * (X^3 * mk a) - ((4:ℤ):ℤ⟦X⟧) * (X^4 * mk a) - ((2:ℤ):ℤ⟦X⟧) * (X^5 * mk a) - ((-1:ℤ):ℤ⟦X⟧) * (X^6 * mk a) - ((-5:ℤ):ℤ⟦X⟧) * (X^7 * mk a) - ((-5:ℤ):ℤ⟦X⟧) * (X^8 * mk a) - ((-1:ℤ):ℤ⟦X⟧) * (X^9 * mk a) - ((2:ℤ):ℤ⟦X⟧) * (X^10 * mk a) - ((4:ℤ):ℤ⟦X⟧) * (X^11 * mk a) - ((2:ℤ):ℤ⟦X⟧) * (X^12 * mk a) - ((-1:ℤ):ℤ⟦X⟧) * (X^14 * mk a) - ((-1:ℤ):ℤ⟦X⟧) * (X^15 * mk a) = (((2:ℤ):ℤ⟦X⟧) * X^3 + ((2:ℤ):ℤ⟦X⟧) * X^4 + ((3:ℤ):ℤ⟦X⟧) * X^5 + ((3:ℤ):ℤ⟦X⟧) * X^6 + ((5:ℤ):ℤ⟦X⟧) * X^7 + ((4:ℤ):ℤ⟦X⟧) * X^8 + ((4:ℤ):ℤ⟦X⟧) * X^9) := by
  linear_combination keyZ
theorem key (n : ℕ) (hn : 15 < n) : (a n : ℤ) = (-1:ℤ) * (a (n - 1) : ℤ) + (2:ℤ) * (a (n - 3) : ℤ) + (4:ℤ) * (a (n - 4) : ℤ) + (2:ℤ) * (a (n - 5) : ℤ) + (-1:ℤ) * (a (n - 6) : ℤ) + (-5:ℤ) * (a (n - 7) : ℤ) + (-5:ℤ) * (a (n - 8) : ℤ) + (-1:ℤ) * (a (n - 9) : ℤ) + (2:ℤ) * (a (n - 10) : ℤ) + (4:ℤ) * (a (n - 11) : ℤ) + (2:ℤ) * (a (n - 12) : ℤ) + (-1:ℤ) * (a (n - 14) : ℤ) + (-1:ℤ) * (a (n - 15) : ℤ) := by
  have h := congrArg (coeff n) keyQ'
  simp only [map_sub, map_add, coeff_zmul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 14 ≤ n by omega), if_pos (show 15 ≤ n by omega), if_neg (show n ≠ 3 from by omega), if_neg (show n ≠ 4 from by omega), if_neg (show n ≠ 5 from by omega), if_neg (show n ≠ 6 from by omega), if_neg (show n ≠ 7 from by omega), if_neg (show n ≠ 8 from by omega), if_neg (show n ≠ 9 from by omega), mul_zero, add_zero, sub_zero] at h
  linarith

end OMA.S_oeis_a336973

open OMA.S_oeis_a336973 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336973.main := by
  intro n hn
  have h := key n hn
  unfold a at h
  linarith