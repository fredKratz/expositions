import OMAStatements.S_oeis_a357007
import Mathlib

/-!
Proof. The linear map `L (u, v) = (u + v/2, v √3/2)` sends the triangle with corners `(0,0)`,
`(1,0)`, `(0,1)` to the equilateral one and preserves segments, so we count in these affine
coordinates, where the division points of side `i` at parameter `t = k/(n+1)` are `P i t`:
`P 0 t = (t, 0)`, `P 1 t = (1 - t, t)`, `P 2 t = (0, 1 - t)`. With the cross product
`F a b p = (b - a) × (p - a)` one computes, for the chord from `P i s` to `P (i+1) s`,
`F (P i t) = s (s - t)`, `F (P (i+1) t) = (s - 1)(s - t)` and
`F (P (i+2) t) = (1 - s - t)^2 + t (1 - t) > 0`. Signs of `F` decide whether two segments are
disjoint, meet in an endpoint only, or cross in a single interior point. Hence:
* an internal side meets the boundary only at its two endpoints, two sides of the same internal
  triangle meet only at their common corner, and two sides of the big triangle at a corner;
* the sides `(i, j)` and `(i', k)` (`j ≠ k`) of two internal triangles cross in exactly one
  interior point when `i' = i`, or `i' = i + 1` and `k < j` (or the symmetric case), and are
  disjoint otherwise: `6` crossing pairs for each pair of internal triangles.
The vertices are thus the `3 + 3n` corners and division points, together with the interior
crossing points. When no interior point lies on three segments, different crossing pairs give
different points, so there are `6 C(n,2) = 3 n (n - 1)` interior vertices and
`3 + 3n + 3n(n-1) = 3n^2 + 3` vertices in all.
-/

namespace OMA.P_oeis_a357007

open OMA.S_oeis_a357007

/-! ## Affine coordinates -/

/-- Corners of the affine triangle. -/
noncomputable def cor (i : Fin 3) : ℝ × ℝ :=
  if i = 0 then (0, 0) else if i = 1 then (1, 0) else (0, 1)

noncomputable def dv (n : ℕ) (i : Fin 3) (k : ℕ) : ℝ × ℝ :=
  cor i + ((k : ℝ) / (n + 1)) • (cor (i + 1) - cor i)

noncomputable def ends' (n : ℕ) (σ : Fin 3 × ℕ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if σ.2 = 0 then (cor σ.1, cor (σ.1 + 1)) else (dv n σ.1 σ.2, dv n (σ.1 + 1) σ.2)

noncomputable def pts' (n : ℕ) (σ : Seg n) : Set (ℝ × ℝ) :=
  segment ℝ (ends' n σ.1).1 (ends' n σ.1).2

def vertices' (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ σ : Seg n, p = (ends' n σ.1).1 ∨ p = (ends' n σ.1).2} ∪
    {p | ∃ σ τ : Seg n, σ ≠ τ ∧ p ∈ pts' n σ ∧ p ∈ pts' n τ}

def OnlySimple' (n : ℕ) : Prop :=
  ∀ p : ℝ × ℝ, (∀ i : Fin 3, p ∉ segment ℝ (cor i) (cor (i + 1))) →
    ¬ ∃ σ₁ σ₂ σ₃ : Seg n, σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ ∧
      p ∈ pts' n σ₁ ∧ p ∈ pts' n σ₂ ∧ p ∈ pts' n σ₃

/-- The linear map from the affine picture to the equilateral one. -/
noncomputable def L (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 / 2, p.2 * (Real.sqrt 3 / 2))

theorem L_inj : Function.Injective L := by
  intro p q h
  simp only [L, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e2 : p.2 = q.2 := by
    have : (p.2 - q.2) * (Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  exact Prod.ext (by linarith) e2

theorem L_affine (a b : ℝ × ℝ) (θ : ℝ) : L (a + θ • (b - a)) = L a + θ • (L b - L a) := by
  refine Prod.ext ?_ ?_ <;> simp [L] <;> ring

theorem seg_L (a b : ℝ × ℝ) : segment ℝ (L a) (L b) = L '' segment ℝ a b := by
  rw [segment_eq_image', segment_eq_image', Set.image_image]
  congr 1
  funext θ
  exact (L_affine a b θ).symm

theorem corner_eq (i : Fin 3) : corner i = L (cor i) := by
  fin_cases i <;> simp [corner, cor, L]

theorem divPt_eq (n : ℕ) (i : Fin 3) (k : ℕ) : divPt n i k = L (dv n i k) := by
  unfold divPt dv
  rw [L_affine, corner_eq, corner_eq]

theorem ends_eq (n : ℕ) (σ : Fin 3 × ℕ) : ends n σ = (L (ends' n σ).1, L (ends' n σ).2) := by
  unfold ends ends'
  split_ifs <;> simp [corner_eq, divPt_eq]

theorem pts_eq (n : ℕ) (σ : Seg n) : pts n σ = L '' pts' n σ := by
  simp only [pts, pts', ends_eq]
  exact seg_L _ _

theorem outer_eq (i : Fin 3) :
    segment ℝ (corner i) (corner (i + 1)) = L '' segment ℝ (cor i) (cor (i + 1)) := by
  rw [corner_eq, corner_eq, seg_L]

theorem vertices_eq (n : ℕ) : vertices n = L '' vertices' n := by
  ext p
  simp only [vertices, vertices', Set.mem_union, Set.mem_setOf_eq, Set.mem_image, ends_eq,
    pts_eq]
  constructor
  · rintro (⟨σ, h | h⟩ | ⟨σ, τ, hne, ⟨q, hq, rfl⟩, ⟨q', hq', hqq⟩⟩)
    · exact ⟨_, Or.inl ⟨σ, Or.inl rfl⟩, h.symm⟩
    · exact ⟨_, Or.inl ⟨σ, Or.inr rfl⟩, h.symm⟩
    · exact ⟨q, Or.inr ⟨σ, τ, hne, hq, (L_inj hqq) ▸ hq'⟩, rfl⟩
  · rintro ⟨q, (⟨σ, h | h⟩ | ⟨σ, τ, hne, hq, hq'⟩), rfl⟩
    · exact Or.inl ⟨σ, Or.inl (by rw [h])⟩
    · exact Or.inl ⟨σ, Or.inr (by rw [h])⟩
    · exact Or.inr ⟨σ, τ, hne, ⟨q, hq, rfl⟩, ⟨q, hq', rfl⟩⟩

theorem simple_transfer (n : ℕ) (h : OnlySimple n) : OnlySimple' n := by
  intro p hp ⟨σ₁, σ₂, σ₃, h12, h13, h23, m1, m2, m3⟩
  refine h (L p) (fun i hi => hp i ?_) ⟨σ₁, σ₂, σ₃, h12, h13, h23, ?_, ?_, ?_⟩
  · rw [outer_eq] at hi
    obtain ⟨q, hq, hqp⟩ := hi
    rwa [← L_inj hqp]
  · rw [pts_eq]; exact ⟨p, m1, rfl⟩
  · rw [pts_eq]; exact ⟨p, m2, rfl⟩
  · rw [pts_eq]; exact ⟨p, m3, rfl⟩

/-! ## Points and cross products -/

/-- The point of side `i` at parameter `t`. -/
noncomputable def P (i : Fin 3) (t : ℝ) : ℝ × ℝ :=
  if i = 0 then (t, 0) else if i = 1 then (1 - t, t) else (0, 1 - t)

/-- Cross product `(b - a) × (p - a)`. -/
def F (a b p : ℝ × ℝ) : ℝ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

theorem e11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
theorem e12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide
theorem e21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
theorem e22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> decide

theorem rel3 (i i' : Fin 3) : i' = i ∨ i' = i + 1 ∨ i' = i + 2 := by
  fin_cases i <;> fin_cases i' <;> decide

theorem ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
theorem succ_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem succ_succ_ne (i : Fin 3) : i + 1 + 1 ≠ i := by fin_cases i <;> decide

theorem FA (i : Fin 3) (s t : ℝ) : F (P i s) (P (i + 1) s) (P i t) = s * (s - t) := by
  fin_cases i <;> simp [F, P] <;> ring

theorem FB (i : Fin 3) (s t : ℝ) :
    F (P i s) (P (i + 1) s) (P (i + 1) t) = (s - 1) * (s - t) := by
  fin_cases i <;> simp [F, P] <;> ring

theorem FC (i : Fin 3) (s t : ℝ) :
    F (P i s) (P (i + 1) s) (P (i + 2) t) = s ^ 2 + 2 * s * t - 2 * s - t + 1 := by
  fin_cases i <;> simp [F, P] <;> ring

theorem g_pos {s t : ℝ} (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1) :
    0 < s ^ 2 + 2 * s * t - 2 * s - t + 1 := by
  nlinarith [sq_nonneg (1 - s - t), mul_pos ht (sub_pos.2 ht1)]

theorem cor_eq (i : Fin 3) : cor i = P i 0 := by fin_cases i <;> simp [cor, P]

theorem dv_eq (n : ℕ) (i : Fin 3) (k : ℕ) : dv n i k = P i ((k : ℝ) / (n + 1)) := by
  fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [dv, cor, P] <;> ring

/-! ## Segments -/

theorem mem_seg {a b p : ℝ × ℝ} :
    p ∈ segment ℝ a b ↔ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ p = a + θ • (b - a) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ, h0, h1, rfl⟩
  · rintro ⟨θ, h0, h1, rfl⟩
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩

theorem F_param (a b c d : ℝ × ℝ) (θ : ℝ) :
    F a b (c + θ • (d - c)) = (1 - θ) * F a b c + θ * F a b d := by
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

theorem F_zero_of_mem {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) : F a b p = 0 := by
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 h
  rw [F_param]
  simp only [F]
  ring

theorem not_mem_of_pos {a b c d p : ℝ × ℝ} (hc : 0 < F a b c) (hd : 0 < F a b d)
    (hp : p ∈ segment ℝ c d) : p ∉ segment ℝ a b := by
  intro hab
  obtain ⟨θ, h0, h1, rfl⟩ := mem_seg.1 hp
  have := F_zero_of_mem hab
  rw [F_param] at this
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    linarith
  · nlinarith [mul_pos h hd, mul_nonneg (sub_nonneg.2 h1) hc.le]

theorem eq_of_mem_zero {a b c d p : ℝ × ℝ} (hc : F a b c = 0) (hd : F a b d ≠ 0)
    (hp : p ∈ segment ℝ c d) (hpab : p ∈ segment ℝ a b) : p = c := by
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 hp
  have := F_zero_of_mem hpab
  rw [F_param, hc] at this
  have hθ : θ = 0 := by
    rcases mul_eq_zero.1 (show θ * F a b d = 0 by linarith) with h | h
    · exact h
    · exact absurd h hd
  subst hθ
  simp

theorem uniq2 {a b c d x y : ℝ × ℝ} (hx1 : F a b x = 0) (hy1 : F a b y = 0)
    (hx2 : F c d x = 0) (hy2 : F c d y = 0) (hD : F a b d - F a b c ≠ 0) : x = y := by
  unfold F at hx1 hy1 hx2 hy2 hD
  have k1 : (b.1 - a.1) * (x.2 - y.2) - (b.2 - a.2) * (x.1 - y.1) = 0 := by
    linear_combination hx1 - hy1
  have k2 : (d.1 - c.1) * (x.2 - y.2) - (d.2 - c.2) * (x.1 - y.1) = 0 := by
    linear_combination hx2 - hy2
  have hD' : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 := by
    intro h; apply hD; linear_combination h
  have w1 : x.1 - y.1 = 0 := by
    have : ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (x.1 - y.1) = 0 := by
      linear_combination (d.1 - c.1) * k1 - (b.1 - a.1) * k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD'
    · exact h
  have w2 : x.2 - y.2 = 0 := by
    have : ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (x.2 - y.2) = 0 := by
      linear_combination (d.2 - c.2) * k1 - (b.2 - a.2) * k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD'
    · exact h
  exact Prod.ext (by linarith) (by linarith)

theorem ratio_mem {ga gb : ℝ} (h : ga * gb < 0) :
    0 ≤ ga / (ga - gb) ∧ ga / (ga - gb) ≤ 1 ∧ ga / (ga - gb) * (ga - gb) = ga := by
  have hd : ga - gb ≠ 0 := by
    intro h'
    have : ga = gb := by linarith
    rw [this] at h
    nlinarith [sq_nonneg gb]
  set l := ga / (ga - gb) with hl
  have hm : l * (ga - gb) = ga := div_mul_cancel₀ ga hd
  have e : l * (ga - gb) ^ 2 = ga * (ga - gb) := by linear_combination (ga - gb) * hm
  refine ⟨?_, ?_, hm⟩
  · by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (ga - gb), sq_nonneg ga,
      mul_nonneg (le_of_lt (neg_pos.2 hneg)) (sq_nonneg (ga - gb))]
  · by_contra hgt
    push Not at hgt
    have e2 : (l - 1) * (ga - gb) ^ 2 = gb * (ga - gb) := by linear_combination (ga - gb) * hm
    nlinarith [sq_nonneg (ga - gb), sq_nonneg gb,
      mul_nonneg (le_of_lt (sub_pos.2 hgt)) (sq_nonneg (ga - gb))]

/-- The crossing point of two segments. -/
noncomputable def xpt (a b c d : ℝ × ℝ) : ℝ × ℝ :=
  a + (F c d a / (F c d a - F c d b)) • (b - a)

theorem cross {a b c d : ℝ × ℝ} (h1 : F c d a * F c d b < 0) (h2 : F a b c * F a b d < 0) :
    xpt a b c d ∈ segment ℝ a b ∧ xpt a b c d ∈ segment ℝ c d ∧
      ∀ p, p ∈ segment ℝ a b → p ∈ segment ℝ c d → p = xpt a b c d := by
  obtain ⟨l0, l1, hl⟩ := ratio_mem h1
  obtain ⟨m0, m1, hm⟩ := ratio_mem h2
  have hx : xpt a b c d ∈ segment ℝ a b := mem_seg.2 ⟨_, l0, l1, rfl⟩
  have hxF : F c d (xpt a b c d) = 0 := by
    unfold xpt
    rw [F_param]
    linear_combination (-1 : ℝ) * hl
  set y := c + (F a b c / (F a b c - F a b d)) • (d - c) with hy
  have hyseg : y ∈ segment ℝ c d := mem_seg.2 ⟨_, m0, m1, rfl⟩
  have hyF : F a b y = 0 := by
    rw [hy, F_param]
    linear_combination (-1 : ℝ) * hm
  have hD : F a b d - F a b c ≠ 0 := by
    intro h
    have : F a b c = F a b d := by linarith
    rw [this] at h2
    nlinarith [sq_nonneg (F a b d)]
  have hxy : xpt a b c d = y :=
    uniq2 (F_zero_of_mem hx) hyF hxF (F_zero_of_mem hyseg) hD
  refine ⟨hx, by rw [hxy]; exact hyseg, fun p hp hq => ?_⟩
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 hp
  have hz := F_zero_of_mem hq
  rw [F_param] at hz
  have hd : F c d a - F c d b ≠ 0 := by
    intro h
    have : F c d a = F c d b := by linarith
    rw [this] at h1
    nlinarith [sq_nonneg (F c d b)]
  have : θ = F c d a / (F c d a - F c d b) := by
    rw [eq_div_iff hd]
    linarith
  rw [this]
  rfl

/-! ## The configuration -/

theorem P_on_side (i : Fin 3) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    P i t ∈ segment ℝ (P i 0) (P (i + 1) 0) := by
  refine mem_seg.2 ⟨t, h0, h1, ?_⟩
  fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [P] <;> ring

/-- Points on the sides of the big triangle. -/
def Bd : Set (ℝ × ℝ) := {p | ∃ i : Fin 3, p ∈ segment ℝ (P i 0) (P (i + 1) 0)}

theorem P_mem_Bd (i : Fin 3) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : P i t ∈ Bd :=
  ⟨i, P_on_side i h0 h1⟩

/-- An internal side meets the boundary only at its endpoints. -/
theorem inner_bd {i : Fin 3} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (P i t) (P (i + 1) t)) (hb : p ∈ Bd) :
    p = P i t ∨ p = P (i + 1) t := by
  obtain ⟨i', hi'⟩ := hb
  rcases rel3 i i' with h | rfl | rfl
  · subst i'
    left
    have h1 := FA i 0 t
    have h2 := FB i 0 t
    exact eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; intro h; nlinarith) hp hi'
  · right
    have h1 := FA (i + 1) 0 t
    have h2 := FC (i + 1) 0 t
    rw [e12] at h2
    rw [segment_symm] at hp
    exact eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; intro h; nlinarith) hp hi'
  · exfalso
    have h1 := FB (i + 2) 0 t
    have h2 := FC (i + 2) 0 t
    rw [e21] at h1 h2 hi'
    rw [e22] at h2
    exact not_mem_of_pos (by rw [h1]; nlinarith) (by rw [h2]; nlinarith) hp hi'

/-- Two sides of the big triangle meet at a corner. -/
theorem outer_outer {i i' : Fin 3} (hne : i ≠ i') {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (P i 0) (P (i + 1) 0)) (hq : p ∈ segment ℝ (P i' 0) (P (i' + 1) 0)) :
    ∃ j : Fin 3, p = P j 0 := by
  rcases rel3 i i' with h | rfl | rfl
  · exact absurd h.symm hne
  · have h1 := FB i 0 0
    have h2 := FC i 0 0
    rw [← e11] at h2
    exact ⟨i + 1, eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; norm_num) hq hp⟩
  · have h1 := FB (i + 2) 0 0
    have h2 := FC (i + 2) 0 0
    rw [e21] at h1 h2 hq
    rw [e22] at h2
    exact ⟨i, eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; norm_num) hp hq⟩

/-- Two sides of the same internal triangle meet only at their common corner. -/
theorem same_tri {i i' : Fin 3} (hi : i' = i + 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ (P i t) (P (i + 1) t))
    (hq : p ∈ segment ℝ (P i' t) (P (i' + 1) t)) : p = P i' t := by
  subst hi
  have h1 := FB i t t
  have h2 := FC i t t
  rw [← e11] at h2
  exact eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; nlinarith [sq_nonneg (t - 1 / 2)]) hq hp

theorem cross_same (i : Fin 3) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht1 : t < 1) :
    F (P i t) (P (i + 1) t) (P i s) * F (P i t) (P (i + 1) t) (P (i + 1) s) < 0 ∧
      F (P i s) (P (i + 1) s) (P i t) * F (P i s) (P (i + 1) s) (P (i + 1) t) < 0 := by
  rw [FA, FB, FA, FB]
  have hq : 0 < (t - s) ^ 2 := pow_pos (sub_pos.2 hst) 2
  constructor
  · have : t * (t - s) * ((t - 1) * (t - s)) = -(t * (1 - t) * (t - s) ^ 2) := by ring
    rw [this]
    exact neg_neg_of_pos (mul_pos (mul_pos (by linarith) (by linarith)) hq)
  · have : s * (s - t) * ((s - 1) * (s - t)) = -(s * (1 - s) * (t - s) ^ 2) := by ring
    rw [this]
    exact neg_neg_of_pos (mul_pos (mul_pos hs (by linarith)) hq)

theorem cross_adj {i i' : Fin 3} (hi : i' = i + 1) {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (hs1 : s < 1) :
    F (P i' t) (P (i' + 1) t) (P i s) * F (P i' t) (P (i' + 1) t) (P (i + 1) s) < 0 ∧
      F (P i s) (P (i + 1) s) (P i' t) * F (P i s) (P (i + 1) s) (P (i' + 1) t) < 0 := by
  subst hi
  have h1 := FC (i + 1) t s
  rw [e12] at h1
  have h2 := FA (i + 1) t s
  have h3 := FB i s t
  have h4 := FC i s t
  rw [← e11] at h4
  rw [h1, h2, h3, h4]
  constructor
  · exact mul_neg_of_pos_of_neg (g_pos (by linarith) (by linarith) hs1)
      (mul_neg_of_pos_of_neg ht (by linarith))
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (g_pos (by linarith) ht (by linarith))

theorem disj_adj {i i' : Fin 3} (hi : i' = i + 1) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht1 : t < 1) {p : ℝ × ℝ} (hp : p ∈ segment ℝ (P i s) (P (i + 1) s))
    (hq : p ∈ segment ℝ (P i' t) (P (i' + 1) t)) : False := by
  subst hi
  have h3 := FB i s t
  have h4 := FC i s t
  rw [← e11] at h4
  have c1 : 0 < F (P i s) (P (i + 1) s) (P (i + 1) t) := by rw [h3]; nlinarith
  have c2 : 0 < F (P i s) (P (i + 1) s) (P (i + 1 + 1) t) := by
    rw [h4]; exact g_pos (by linarith) (by linarith) ht1
  exact not_mem_of_pos c1 c2 hq hp

/-! ## Segments of the configuration -/

/-- Parameter of the `k`-th division points. -/
noncomputable def tt (n k : ℕ) : ℝ := (k : ℝ) / (n + 1)

theorem tt_pos {n k : ℕ} (hk : k ≠ 0) : 0 < tt n k := by
  unfold tt
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.pos_of_ne_zero hk

theorem tt_lt_one {n k : ℕ} (hk : k ≤ n) : tt n k < 1 := by
  unfold tt
  rw [div_lt_one (by positivity)]
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith

theorem tt_lt {n j k : ℕ} (h : j < k) : tt n j < tt n k := by
  unfold tt
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast h

theorem tt_inj {n j k : ℕ} (h : tt n j = tt n k) : j = k := by
  unfold tt at h
  rw [div_left_inj' (by positivity)] at h
  exact_mod_cast h

theorem ends'_zero (n : ℕ) (i : Fin 3) : ends' n (i, 0) = (P i 0, P (i + 1) 0) := by
  simp [ends', cor_eq]

theorem ends'_pos (n : ℕ) (i : Fin 3) {k : ℕ} (hk : k ≠ 0) :
    ends' n (i, k) = (P i (tt n k), P (i + 1) (tt n k)) := by
  simp [ends', hk, dv_eq, tt]

theorem seg_eq_iff {n : ℕ} {i i' : Fin 3} {a b : ℕ} {ha : a ≤ n} {hb : b ≤ n} :
    (⟨(i, a), ha⟩ : Seg n) = ⟨(i', b), hb⟩ ↔ i = i' ∧ a = b := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Endpoints of drawn segments. -/
def Ends (n : ℕ) : Set (ℝ × ℝ) := {p | ∃ σ : Seg n, p = (ends' n σ.1).1 ∨ p = (ends' n σ.1).2}

/-- Interior vertices. -/
def Xi (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∉ Bd ∧ ∃ σ τ : Seg n, σ ≠ τ ∧ p ∈ pts' n σ ∧ p ∈ pts' n τ}

theorem ends_sub_Bd {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ Ends n) : p ∈ Bd := by
  obtain ⟨⟨⟨i, k⟩, hk⟩, h | h⟩ := hp
  · by_cases k0 : k = 0
    · subst k0
      simp only [ends'_zero] at h
      rw [h]; exact P_mem_Bd i le_rfl zero_le_one
    · simp only [ends'_pos n i k0] at h
      rw [h]; exact P_mem_Bd i (tt_pos k0).le (tt_lt_one hk).le
  · by_cases k0 : k = 0
    · subst k0
      simp only [ends'_zero] at h
      rw [h]; exact P_mem_Bd (i + 1) le_rfl zero_le_one
    · simp only [ends'_pos n i k0] at h
      rw [h]; exact P_mem_Bd (i + 1) (tt_pos k0).le (tt_lt_one hk).le

theorem common_bd {n : ℕ} {σ τ : Seg n} (hne : σ ≠ τ) {p : ℝ × ℝ} (hp : p ∈ pts' n σ)
    (hq : p ∈ pts' n τ) (hb : p ∈ Bd) : p ∈ Ends n := by
  obtain ⟨⟨i, k⟩, hk⟩ := σ
  obtain ⟨⟨i', k'⟩, hk'⟩ := τ
  by_cases k0 : k = 0
  · subst k0
    by_cases k0' : k' = 0
    · subst k0'
      simp only [pts', ends'_zero] at hp hq
      have hii : i ≠ i' := fun h => hne (seg_eq_iff.2 ⟨h, rfl⟩)
      obtain ⟨j, rfl⟩ := outer_outer hii hp hq
      exact ⟨⟨(j, 0), Nat.zero_le _⟩, Or.inl (by simp [ends'_zero])⟩
    · simp only [pts', ends'_pos n i' k0'] at hq
      rcases inner_bd (tt_pos k0') (tt_lt_one hk') hq hb with h | h
      · exact ⟨⟨(i', k'), hk'⟩, Or.inl (by simp [ends'_pos n i' k0', h])⟩
      · exact ⟨⟨(i', k'), hk'⟩, Or.inr (by simp [ends'_pos n i' k0', h])⟩
  · simp only [pts', ends'_pos n i k0] at hp
    rcases inner_bd (tt_pos k0) (tt_lt_one hk) hp hb with h | h
    · exact ⟨⟨(i, k), hk⟩, Or.inl (by simp [ends'_pos n i k0, h])⟩
    · exact ⟨⟨(i, k), hk⟩, Or.inr (by simp [ends'_pos n i k0, h])⟩

theorem vertices'_split (n : ℕ) : vertices' n = Ends n ∪ Xi n := by
  ext p
  simp only [vertices', Ends, Xi, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨σ, τ, hne, hp, hq⟩)
    · exact Or.inl h
    · by_cases hb : p ∈ Bd
      · exact Or.inl (common_bd hne hp hq hb)
      · exact Or.inr ⟨hb, σ, τ, hne, hp, hq⟩
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h

/-! ## Counting the endpoints -/

noncomputable def fE (n : ℕ) : Fin 3 ⊕ (Fin 3 × Fin n) → ℝ × ℝ
  | Sum.inl i => P i 0
  | Sum.inr (i, k) => P i (tt n (k.val + 1))

theorem P_inj {i j : Fin 3} {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : P i s = P j t) : i = j ∧ s = t := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [P] at h1 h2 ⊢ <;> linarith

theorem fE_inj (n : ℕ) : Function.Injective (fE n) := by
  intro x y h
  rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, k'⟩ <;> simp only [fE] at h
  · rw [(P_inj le_rfl zero_lt_one le_rfl zero_lt_one h).1]
  · have := (P_inj le_rfl zero_lt_one (tt_pos (Nat.succ_ne_zero _)).le
      (tt_lt_one k'.isLt) h).2
    linarith [tt_pos (n := n) (Nat.succ_ne_zero k'.val)]
  · have := (P_inj (tt_pos (Nat.succ_ne_zero _)).le (tt_lt_one k.isLt) le_rfl zero_lt_one h).2
    linarith [tt_pos (n := n) (Nat.succ_ne_zero k.val)]
  · obtain ⟨h1, h2⟩ := P_inj (tt_pos (Nat.succ_ne_zero _)).le (tt_lt_one k.isLt)
      (tt_pos (Nat.succ_ne_zero _)).le (tt_lt_one k'.isLt) h
    have h3 := tt_inj h2
    rw [h1, Fin.ext (by omega : k.val = k'.val)]

theorem ends_eq_range (n : ℕ) : Ends n = Set.range (fE n) := by
  ext p
  constructor
  · rintro ⟨⟨⟨i, k⟩, hk⟩, h | h⟩
    · by_cases k0 : k = 0
      · subst k0
        simp only [ends'_zero] at h
        exact ⟨Sum.inl i, h.symm⟩
      · simp only [ends'_pos n i k0] at h
        refine ⟨Sum.inr (i, ⟨k - 1, by omega⟩), ?_⟩
        simp only [fE]
        rw [show k - 1 + 1 = k by omega]
        exact h.symm
    · by_cases k0 : k = 0
      · subst k0
        simp only [ends'_zero] at h
        exact ⟨Sum.inl (i + 1), h.symm⟩
      · simp only [ends'_pos n i k0] at h
        refine ⟨Sum.inr (i + 1, ⟨k - 1, by omega⟩), ?_⟩
        simp only [fE]
        rw [show k - 1 + 1 = k by omega]
        exact h.symm
  · rintro ⟨x, rfl⟩
    rcases x with i | ⟨i, k⟩
    · exact ⟨⟨(i, 0), Nat.zero_le _⟩, Or.inl (by simp [ends'_zero, fE])⟩
    · exact ⟨⟨(i, k.val + 1), k.isLt⟩, Or.inl (by simp [ends'_pos n i (Nat.succ_ne_zero _), fE])⟩

theorem ncard_ends (n : ℕ) : (Ends n).ncard = 3 + 3 * n := by
  rw [ends_eq_range, Set.ncard_range_of_injective (fE_inj n)]
  simp [Nat.card_sum, Nat.card_prod]

/-! ## Crossing pairs -/

/-- Crossing pairs: `(i, false, ⟨k, j⟩)` is the pair of sides `(i, j+1)`, `(i, k+1)`;
`(i, true, ⟨k, j⟩)` is the pair `(i, k+1)`, `(i+1, j+1)` (here `j < k`). -/
abbrev Cr (n : ℕ) := Fin 3 × Bool × (Σ k : Fin n, Fin k)

def sgA {n : ℕ} : Cr n → Seg n
  | (i, false, ⟨k, j⟩) => ⟨(i, j.val + 1), by have := j.isLt; have := k.isLt; omega⟩
  | (i, true, ⟨k, _⟩) => ⟨(i, k.val + 1), k.isLt⟩

def sgB {n : ℕ} : Cr n → Seg n
  | (i, false, ⟨k, _⟩) => ⟨(i, k.val + 1), k.isLt⟩
  | (i, true, ⟨k, j⟩) => ⟨(i + 1, j.val + 1), by have := j.isLt; have := k.isLt; omega⟩

noncomputable def fX {n : ℕ} (c : Cr n) : ℝ × ℝ :=
  xpt (ends' n (sgA c).1).1 (ends' n (sgA c).1).2 (ends' n (sgB c).1).1 (ends' n (sgB c).1).2

theorem cross_data {n : ℕ} (c : Cr n) :
    F (ends' n (sgB c).1).1 (ends' n (sgB c).1).2 (ends' n (sgA c).1).1 *
        F (ends' n (sgB c).1).1 (ends' n (sgB c).1).2 (ends' n (sgA c).1).2 < 0 ∧
      F (ends' n (sgA c).1).1 (ends' n (sgA c).1).2 (ends' n (sgB c).1).1 *
        F (ends' n (sgA c).1).1 (ends' n (sgA c).1).2 (ends' n (sgB c).1).2 < 0 := by
  obtain ⟨i, b, k, j⟩ := c
  have hj := j.isLt
  have hk := k.isLt
  cases b
  · simp only [sgA, sgB]
    rw [ends'_pos n i (Nat.succ_ne_zero j.val), ends'_pos n i (Nat.succ_ne_zero k.val)]
    exact cross_same i (tt_pos (Nat.succ_ne_zero _)) (tt_lt (by omega)) (tt_lt_one hk)
  · simp only [sgA, sgB]
    rw [ends'_pos n i (Nat.succ_ne_zero k.val), ends'_pos n (i + 1) (Nat.succ_ne_zero j.val)]
    exact cross_adj rfl (tt_pos (Nat.succ_ne_zero _)) (tt_lt (by omega)) (tt_lt_one hk)

theorem inner_A {n : ℕ} (c : Cr n) : (sgA c).1.2 ≠ 0 ∧ (sgB c).1.2 ≠ 0 := by
  obtain ⟨i, b, k, j⟩ := c
  cases b <;> simp [sgA, sgB]

theorem fX_mem {n : ℕ} (c : Cr n) : fX c ∈ pts' n (sgA c) ∧ fX c ∈ pts' n (sgB c) :=
  ⟨(cross (cross_data c).1 (cross_data c).2).1, (cross (cross_data c).1 (cross_data c).2).2.1⟩

theorem fX_uniq {n : ℕ} (c : Cr n) (p : ℝ × ℝ) (hA : p ∈ pts' n (sgA c))
    (hB : p ∈ pts' n (sgB c)) : p = fX c :=
  (cross (cross_data c).1 (cross_data c).2).2.2 p hA hB

theorem fX_notBd {n : ℕ} (c : Cr n) : fX c ∉ Bd := by
  intro hb
  have hd := cross_data c
  have hz := F_zero_of_mem (fX_mem c).2
  rcases hA : sgA c with ⟨⟨i, k⟩, hk⟩
  have hk0 : k ≠ 0 := by have := (inner_A c).1; rw [hA] at this; exact this
  have hmem := (fX_mem c).1
  rw [hA] at hmem hd
  simp only [pts', ends'_pos n i hk0] at hmem
  simp only [ends'_pos n i hk0] at hd
  rcases inner_bd (tt_pos hk0) (tt_lt_one hk) hmem hb with h | h
  · rw [← h, hz, zero_mul] at hd
    exact lt_irrefl _ hd.1
  · rw [← h, hz, mul_zero] at hd
    exact lt_irrefl _ hd.1

theorem sgA_ne_sgB {n : ℕ} (c : Cr n) : sgA c ≠ sgB c := by
  obtain ⟨i, b, k, j⟩ := c
  have hj := j.isLt
  cases b <;> simp only [sgA, sgB]
  · intro h; have := (seg_eq_iff.1 h).2; omega
  · exact fun h => ne_succ i (seg_eq_iff.1 h).1

theorem pair_inj {n : ℕ} {c c' : Cr n} (hA : sgA c = sgA c') (hB : sgB c = sgB c') : c = c' := by
  obtain ⟨i, b, k, j⟩ := c
  obtain ⟨i', b', k', j'⟩ := c'
  cases b <;> cases b' <;> simp only [sgA, sgB] at hA hB <;>
    replace hA := seg_eq_iff.1 hA <;> replace hB := seg_eq_iff.1 hB
  · obtain ⟨rfl, hj⟩ := hA
    obtain ⟨-, hk⟩ := hB
    have ek : k = k' := Fin.ext (by omega)
    subst ek
    have ej : j = j' := Fin.ext (by omega)
    subst ej
    rfl
  · exact absurd (hA.1.symm.trans hB.1) (ne_succ i')
  · exact absurd (hB.1.trans hA.1.symm) (succ_ne i)
  · obtain ⟨rfl, hk⟩ := hA
    obtain ⟨-, hj⟩ := hB
    have ek : k = k' := Fin.ext (by omega)
    subst ek
    have ej : j = j' := Fin.ext (by omega)
    subst ej
    rfl

theorem swap_impossible {n : ℕ} {c c' : Cr n} (h1 : sgA c' = sgB c) (h2 : sgB c' = sgA c) :
    False := by
  obtain ⟨i, b, k, j⟩ := c
  obtain ⟨i', b', k', j'⟩ := c'
  have := j.isLt
  have := j'.isLt
  cases b <;> cases b' <;> simp only [sgA, sgB] at h1 h2 <;>
    replace h1 := seg_eq_iff.1 h1 <;> replace h2 := seg_eq_iff.1 h2
  · omega
  · exact succ_ne i' (h2.1.trans h1.1.symm)
  · exact succ_ne i (h1.1.symm.trans h2.1)
  · exact succ_succ_ne i (by rw [← h1.1]; exact h2.1)

theorem fX_inj {n : ℕ} (hs : OnlySimple' n) : Function.Injective (fX (n := n)) := by
  intro c c' he
  by_contra hne
  have hbd : ∀ i : Fin 3, fX c ∉ segment ℝ (cor i) (cor (i + 1)) := by
    intro i hi
    rw [cor_eq, cor_eq] at hi
    exact fX_notBd c ⟨i, hi⟩
  obtain ⟨mA, mB⟩ := fX_mem c
  obtain ⟨mA', mB'⟩ := fX_mem c'
  rw [← he] at mA' mB'
  have d0 := sgA_ne_sgB c
  apply hs (fX c) hbd
  by_cases h1 : sgA c' = sgA c
  · by_cases h2 : sgB c' = sgB c
    · exact absurd (pair_inj h1.symm h2.symm) hne
    · by_cases h3 : sgB c' = sgA c
      · exact absurd (h1.trans h3.symm) (sgA_ne_sgB c')
      · exact ⟨sgA c, sgB c, sgB c', d0, Ne.symm h3, Ne.symm h2, mA, mB, mB'⟩
  · by_cases h4 : sgA c' = sgB c
    · by_cases h5 : sgB c' = sgA c
      · exact (swap_impossible h4 h5).elim
      · by_cases h6 : sgB c' = sgB c
        · exact absurd (h4.trans h6.symm) (sgA_ne_sgB c')
        · exact ⟨sgA c, sgB c, sgB c', d0, Ne.symm h5, Ne.symm h6, mA, mB, mB'⟩
    · exact ⟨sgA c, sgB c, sgA c', d0, Ne.symm h1, Ne.symm h4, mA, mB, mA'⟩

theorem xi_eq_range (n : ℕ) : Xi n = Set.range (fX (n := n)) := by
  ext p
  constructor
  · rintro ⟨hb, σ, τ, hne, hp, hq⟩
    obtain ⟨⟨i, k⟩, hk⟩ := σ
    obtain ⟨⟨i', k'⟩, hk'⟩ := τ
    have hp0 := hp
    have hq0 := hq
    have k0 : k ≠ 0 := by
      rintro rfl
      apply hb
      simp only [pts', ends'_zero] at hp
      exact ⟨i, hp⟩
    have k0' : k' ≠ 0 := by
      rintro rfl
      apply hb
      simp only [pts', ends'_zero] at hq
      exact ⟨i', hq⟩
    simp only [pts', ends'_pos n _ k0, ends'_pos n _ k0'] at hp hq
    rcases rel3 i i' with h | rfl | rfl
    · subst i'
      have hkk : k ≠ k' := fun h => hne (seg_eq_iff.2 ⟨rfl, h⟩)
      rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
      · let c : Cr n := (i, false, ⟨⟨k' - 1, by omega⟩, ⟨k - 1, by show k - 1 < k' - 1; omega⟩⟩)
        have eA : sgA c = ⟨(i, k), hk⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k - 1 + 1 = k by omega))
        have eB : sgB c = ⟨(i, k'), hk'⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k' - 1 + 1 = k' by omega))
        exact ⟨c, (fX_uniq c p (by rw [eA]; exact hp0) (by rw [eB]; exact hq0)).symm⟩
      · let c : Cr n := (i, false, ⟨⟨k - 1, by omega⟩, ⟨k' - 1, by show k' - 1 < k - 1; omega⟩⟩)
        have eA : sgA c = ⟨(i, k'), hk'⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k' - 1 + 1 = k' by omega))
        have eB : sgB c = ⟨(i, k), hk⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k - 1 + 1 = k by omega))
        exact ⟨c, (fX_uniq c p (by rw [eA]; exact hq0) (by rw [eB]; exact hp0)).symm⟩
    · rcases lt_trichotomy k' k with hlt | heq | hgt
      · let c : Cr n := (i, true, ⟨⟨k - 1, by omega⟩, ⟨k' - 1, by show k' - 1 < k - 1; omega⟩⟩)
        have eA : sgA c = ⟨(i, k), hk⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k - 1 + 1 = k by omega))
        have eB : sgB c = ⟨(i + 1, k'), hk'⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k' - 1 + 1 = k' by omega))
        exact ⟨c, (fX_uniq c p (by rw [eA]; exact hp0) (by rw [eB]; exact hq0)).symm⟩
      · subst heq
        have := same_tri rfl (tt_pos k0) (tt_lt_one hk) hp hq
        exact absurd (this ▸ P_mem_Bd (i + 1) (tt_pos k0).le (tt_lt_one hk).le) hb
      · exact (disj_adj rfl (tt_pos k0) (tt_lt hgt) (tt_lt_one hk') hp hq).elim
    · rcases lt_trichotomy k k' with hlt | heq | hgt
      · let c : Cr n :=
          (i + 2, true, ⟨⟨k' - 1, by omega⟩, ⟨k - 1, by show k - 1 < k' - 1; omega⟩⟩)
        have eA : sgA c = ⟨(i + 2, k'), hk'⟩ := by
          exact Subtype.ext (Prod.ext rfl (show k' - 1 + 1 = k' by omega))
        have eB : sgB c = ⟨(i, k), hk⟩ := by
          exact Subtype.ext (Prod.ext (e21 i) (show k - 1 + 1 = k by omega))
        exact ⟨c, (fX_uniq c p (by rw [eA]; exact hq0) (by rw [eB]; exact hp0)).symm⟩
      · subst heq
        have := same_tri (e21 i).symm (tt_pos k0) (tt_lt_one hk) hq hp
        exact absurd (this ▸ P_mem_Bd i (tt_pos k0).le (tt_lt_one hk).le) hb
      · exact (disj_adj (e21 i).symm (tt_pos k0') (tt_lt hgt) (tt_lt_one hk) hq hp).elim
  · rintro ⟨c, rfl⟩
    exact ⟨fX_notBd c, sgA c, sgB c, sgA_ne_sgB c, fX_mem c⟩

theorem card_cr (n : ℕ) : Nat.card (Cr n) = 3 * (2 * ∑ i ∈ Finset.range n, i) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sigma]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun k => k) n

theorem count (n : ℕ) (hs : OnlySimple' n) : (vertices' n).ncard = 3 * n ^ 2 + 3 := by
  have hdisj : Disjoint (Ends n) (Xi n) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact hq.1 (ends_sub_Bd hp)
  rw [vertices'_split, Set.ncard_union_eq hdisj (by rw [ends_eq_range]; exact Set.finite_range _)
    (by rw [xi_eq_range]; exact Set.finite_range _), ncard_ends, xi_eq_range,
    Set.ncard_range_of_injective (fX_inj hs), card_cr]
  have h := Finset.sum_range_id_mul_two n
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

end OMA.P_oeis_a357007

open OMA.S_oeis_a357007 OMA.P_oeis_a357007 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357007.main := by
  intro n hs
  rw [vertices_eq, Set.ncard_image_of_injective _ L_inj]
  exact count n (simple_transfer n hs)
