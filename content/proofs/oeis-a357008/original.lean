import OMAStatements.S_oeis_a357008
import Mathlib

/-!
Proof. As for A357007, work in the affine coordinates where the corners are `(0,0)`, `(1,0)`,
`(0,1)`: the linear map `L (u, v) = (u + v/2, v √3/2)` carries this picture to the equilateral
one, segments to segments and open segments to open segments, so it identifies the edges. The
signs of the cross products `F a b p = (b - a) × (p - a)` show that two different drawn segments
have at most one common point, so every edge lies on exactly one drawn segment, and the edges on
a drawn segment are the pairs of consecutive vertices on it: one fewer than the number of those
vertices. A side of the big triangle carries its two corners and its `n` division points
(`n + 2` vertices). A side of an internal triangle carries its two endpoints and, when the
triangle only contains simple vertices, `2 (n - 1)` distinct crossing points: it crosses the side
with the same index of each of the `n - 1` other internal triangles, and one more side of each of
them (the next index for the smaller parameters, the previous index for the larger ones), and no
other drawn segment passes through these crossings. So there are
`3 (n + 1) + 3 n (2 n - 1) = 6 n^2 + 3` edges.
-/

namespace OMA.P_oeis_a357008


open OMA.S_oeis_a357008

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

/-! ## Edges in affine coordinates -/

def edges' (n : ℕ) : Set (Sym2 (ℝ × ℝ)) :=
  {e | ∃ p q : ℝ × ℝ, e = s(p, q) ∧ p ≠ q ∧ p ∈ vertices' n ∧ q ∈ vertices' n ∧
    (∃ σ : Seg n, p ∈ pts' n σ ∧ q ∈ pts' n σ) ∧ ∀ x ∈ openSegment ℝ p q, x ∉ vertices' n}

theorem oseg_L (a b : ℝ × ℝ) : openSegment ℝ (L a) (L b) = L '' openSegment ℝ a b := by
  rw [openSegment_eq_image', openSegment_eq_image', Set.image_image]
  congr 1
  funext θ
  exact (L_affine a b θ).symm

theorem edges_eq (n : ℕ) : edges n = Sym2.map L '' edges' n := by
  ext e
  constructor
  · rintro ⟨p, q, rfl, hpq, hp, hq, ⟨σ, hpσ, hqσ⟩, hx⟩
    rw [vertices_eq] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    rw [pts_eq] at hpσ hqσ
    obtain ⟨p'', hp'', hpp⟩ := hpσ
    obtain ⟨q'', hq'', hqq⟩ := hqσ
    rw [L_inj hpp] at hp''
    rw [L_inj hqq] at hq''
    refine ⟨s(p', q'), ⟨p', q', rfl, fun h => hpq (by rw [h]), hp', hq', ⟨σ, hp'', hq''⟩,
      fun x hx' hxV => ?_⟩, by simp⟩
    apply hx (L x)
    · rw [oseg_L]; exact ⟨x, hx', rfl⟩
    · rw [vertices_eq]; exact ⟨x, hxV, rfl⟩
  · rintro ⟨e', ⟨p, q, rfl, hpq, hp, hq, ⟨σ, hpσ, hqσ⟩, hx⟩, rfl⟩
    refine ⟨L p, L q, by simp, fun h => hpq (L_inj h), ?_, ?_, ⟨σ, ?_, ?_⟩, fun x hx' hxV => ?_⟩
    · rw [vertices_eq]; exact ⟨p, hp, rfl⟩
    · rw [vertices_eq]; exact ⟨q, hq, rfl⟩
    · rw [pts_eq]; exact ⟨p, hpσ, rfl⟩
    · rw [pts_eq]; exact ⟨q, hqσ, rfl⟩
    · rw [oseg_L] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      rw [vertices_eq] at hxV
      obtain ⟨z, hz, hzy⟩ := hxV
      rw [L_inj hzy] at hz
      exact hx y hy hz

/-! ## Two different drawn segments share at most one point -/

theorem collinear_of_two {a b c d p q : ℝ × ℝ} (hpq : p ≠ q) (hp : p ∈ segment ℝ c d)
    (hq : q ∈ segment ℝ c d) (hpab : p ∈ segment ℝ a b) (hqab : q ∈ segment ℝ a b) :
    F a b c = 0 ∧ F a b d = 0 := by
  obtain ⟨μ, -, -, rfl⟩ := mem_seg.1 hp
  obtain ⟨ν, -, -, rfl⟩ := mem_seg.1 hq
  have h1 := F_zero_of_mem hpab
  have h2 := F_zero_of_mem hqab
  rw [F_param] at h1 h2
  have hμν : μ - ν ≠ 0 := by
    intro h
    apply hpq
    rw [show μ = ν by linarith]
  have e : (μ - ν) * (F a b d - F a b c) = 0 := by linear_combination h1 - h2
  have hdc : F a b d - F a b c = 0 := by
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h hμν
    · exact h
  have hc : F a b c = 0 := by linear_combination h1 - μ * hdc
  exact ⟨hc, by linarith⟩

/-- If some endpoint of `τ` is off the line of `σ`, the two segments share at most one point. -/
theorem sub_of_off {a b c d p q : ℝ × ℝ} (h : F a b c ≠ 0 ∨ F a b d ≠ 0)
    (hp : p ∈ segment ℝ a b) (hp' : p ∈ segment ℝ c d) (hq : q ∈ segment ℝ a b)
    (hq' : q ∈ segment ℝ c d) : p = q := by
  by_contra hpq
  obtain ⟨h1, h2⟩ := collinear_of_two hpq hp' hq' hp hq
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem inter_sub {n : ℕ} {σ τ : Seg n} (hne : σ ≠ τ) {p q : ℝ × ℝ}
    (hp : p ∈ pts' n σ) (hp' : p ∈ pts' n τ) (hq : q ∈ pts' n σ) (hq' : q ∈ pts' n τ) :
    p = q := by
  obtain ⟨⟨i, k⟩, hk⟩ := σ
  obtain ⟨⟨i', k'⟩, hk'⟩ := τ
  by_cases k0 : k = 0
  · subst k0
    simp only [pts', ends'_zero] at hp hq
    by_cases k0' : k' = 0
    · subst k0'
      simp only [pts', ends'_zero] at hp' hq'
      have hii : i ≠ i' := fun h => hne (seg_eq_iff.2 ⟨h, rfl⟩)
      rcases rel3 i i' with h | rfl | rfl
      · exact absurd h.symm hii
      · have h2 := FC i 0 0
        rw [← e11] at h2
        exact sub_of_off (Or.inr (by rw [h2]; norm_num)) hp hp' hq hq'
      · have h2 := FC i 0 0
        exact sub_of_off (Or.inl (by rw [h2]; norm_num)) hp hp' hq hq'
    · simp only [pts', ends'_pos n i' k0'] at hp' hq'
      have ht := tt_pos (n := n) k0'
      have ht1 := tt_lt_one (n := n) hk'
      rcases rel3 i i' with h | rfl | rfl
      · subst i'
        have h2 := FB i 0 (tt n k')
        exact sub_of_off (Or.inr (by rw [h2]; intro h; nlinarith)) hp hp' hq hq'
      · have h2 := FC i 0 (tt n k')
        rw [← e11] at h2
        exact sub_of_off (Or.inr (by rw [h2]; intro h; nlinarith)) hp hp' hq hq'
      · have h2 := FC i 0 (tt n k')
        exact sub_of_off (Or.inl (by rw [h2]; intro h; nlinarith)) hp hp' hq hq'
  · simp only [pts', ends'_pos n i k0] at hp hq
    have hs := tt_pos (n := n) k0
    have hs1 := tt_lt_one (n := n) hk
    by_cases k0' : k' = 0
    · subst k0'
      simp only [pts', ends'_zero] at hp' hq'
      rcases rel3 i' i with h | rfl | rfl
      · subst i
        have h2 := FB i' 0 (tt n k)
        exact sub_of_off (Or.inr (by rw [h2]; intro h; nlinarith)) hp' hp hq' hq
      · have h2 := FC i' 0 (tt n k)
        rw [← e11] at h2
        exact sub_of_off (Or.inr (by rw [h2]; intro h; nlinarith)) hp' hp hq' hq
      · have h2 := FC i' 0 (tt n k)
        exact sub_of_off (Or.inl (by rw [h2]; intro h; nlinarith)) hp' hp hq' hq
    · simp only [pts', ends'_pos n i' k0'] at hp' hq'
      have ht := tt_pos (n := n) k0'
      have ht1 := tt_lt_one (n := n) hk'
      rcases rel3 i i' with h | rfl | rfl
      · subst i'
        have hkk : k ≠ k' := fun h => hne (seg_eq_iff.2 ⟨rfl, h⟩)
        have h2 := FA i (tt n k) (tt n k')
        have hst : tt n k - tt n k' ≠ 0 := fun h => hkk (tt_inj (by linarith))
        exact sub_of_off (Or.inl (by rw [h2]; exact mul_ne_zero hs.ne' hst)) hp hp' hq hq'
      · have h2 := FC i (tt n k) (tt n k')
        rw [← e11] at h2
        exact sub_of_off (Or.inr (by rw [h2]; exact (g_pos hs1 ht ht1).ne')) hp hp' hq hq'
      · have h2 := FC (i + 2) (tt n k') (tt n k)
        rw [e21, e22] at h2
        rw [e21] at hp' hq'
        exact sub_of_off (Or.inr (by rw [h2]; exact (g_pos ht1 hs hs1).ne')) hp' hp hq' hq

/-! ## Consecutive points on a segment -/

theorem consec_card (T : Finset ℝ) (hT : T.Nonempty) :
    ((T ×ˢ T).filter (fun xy => xy.1 < xy.2 ∧ ∀ z ∈ T, ¬ (xy.1 < z ∧ z < xy.2))).card =
      T.card - 1 := by
  rw [← Finset.card_erase_of_mem (T.max'_mem hT)]
  apply Finset.card_bij (fun xy _ => xy.1)
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product] at hxy
    rw [Finset.mem_erase]
    exact ⟨ne_of_lt (lt_of_lt_of_le hxy.2.1 (T.le_max' _ hxy.1.2)), hxy.1.1⟩
  · intro xy hxy xy' hxy' h
    simp only [Finset.mem_filter, Finset.mem_product] at hxy hxy'
    have h2 : xy.2 = xy'.2 := by
      rcases lt_trichotomy xy.2 xy'.2 with hlt | heq | hgt
      · exact (hxy'.2.2 _ hxy.1.2 ⟨by rw [← h]; exact hxy.2.1, hlt⟩).elim
      · exact heq
      · exact (hxy.2.2 _ hxy'.1.2 ⟨by rw [h]; exact hxy'.2.1, hgt⟩).elim
    exact Prod.ext h h2
  · intro x hx
    rw [Finset.mem_erase] at hx
    have hlt : x < T.max' hT := lt_of_le_of_ne (T.le_max' _ hx.2) hx.1
    have hS : (T.filter (fun z => x < z)).Nonempty :=
      ⟨_, Finset.mem_filter.2 ⟨T.max'_mem hT, hlt⟩⟩
    have hy := Finset.min'_mem _ hS
    rw [Finset.mem_filter] at hy
    refine ⟨(x, (T.filter (fun z => x < z)).min' hS), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx.2, hy.1⟩, hy.2, fun z hz hzz => ?_⟩
    have := Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hzz.1⟩)
    linarith [hzz.2]

theorem edges_on_seg {a b : ℝ × ℝ} (hab : a ≠ b) {W : Set (ℝ × ℝ)} (hW : W.Finite)
    (hWs : W ⊆ segment ℝ a b) (hne : W.Nonempty) :
    {e : Sym2 (ℝ × ℝ) | ∃ p q : ℝ × ℝ, e = s(p, q) ∧ p ≠ q ∧ p ∈ W ∧ q ∈ W ∧
      ∀ x ∈ openSegment ℝ p q, x ∉ W}.ncard = W.ncard - 1 := by
  let φ : ℝ → ℝ × ℝ := fun θ => a + θ • (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have φinj : Function.Injective φ := by
    intro x y h
    have h' : (x - y) • (b - a) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 (add_left_cancel h)
    rcases smul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' hba
  have φaff : ∀ x y s : ℝ, φ x + s • (φ y - φ x) = φ (x + s * (y - x)) := by
    intro x y s
    refine Prod.ext ?_ ?_ <;> simp [φ] <;> ring
  have hWφ : W ⊆ Set.range φ := fun p hp => by
    obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 (hWs hp)
    exact ⟨θ, rfl⟩
  have hTf : (φ ⁻¹' W).Finite := hW.preimage φinj.injOn
  set T := hTf.toFinset with hT
  have memT : ∀ θ, θ ∈ T ↔ φ θ ∈ W := fun θ => by
    rw [hT, Set.Finite.mem_toFinset, Set.mem_preimage]
  have hWT : W = φ '' (T : Set ℝ) := by
    ext p
    constructor
    · intro hp
      obtain ⟨θ, rfl⟩ := hWφ hp
      exact ⟨θ, (memT θ).2 hp, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact (memT θ).1 hθ
  have hTne : T.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨θ, rfl⟩ := hWφ hp
    exact ⟨θ, (memT θ).2 hp⟩
  have oseg : ∀ x y z : ℝ, x < y → (φ z ∈ openSegment ℝ (φ x) (φ y) ↔ x < z ∧ z < y) := by
    intro x y z hxy
    rw [openSegment_eq_image']
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, hs⟩
      have hs : φ x + s • (φ y - φ x) = φ z := hs
      rw [φaff] at hs
      have hz := φinj hs
      constructor <;> nlinarith [mul_pos hs0 (sub_pos.2 hxy), mul_pos (sub_pos.2 hs1) (sub_pos.2 hxy)]
    · rintro ⟨h1, h2⟩
      have hyx : y - x ≠ 0 := by linarith
      refine ⟨(z - x) / (y - x), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
      show φ x + ((z - x) / (y - x)) • (φ y - φ x) = φ z
      rw [φaff]
      congr 1
      rw [div_mul_cancel₀ _ hyx]
      ring
  let CP : Finset (ℝ × ℝ) :=
    (T ×ˢ T).filter (fun xy => xy.1 < xy.2 ∧ ∀ z ∈ T, ¬ (xy.1 < z ∧ z < xy.2))
  have key : {e : Sym2 (ℝ × ℝ) | ∃ p q : ℝ × ℝ, e = s(p, q) ∧ p ≠ q ∧ p ∈ W ∧ q ∈ W ∧
      ∀ x ∈ openSegment ℝ p q, x ∉ W} = (fun xy : ℝ × ℝ => s(φ xy.1, φ xy.2)) '' (CP : Set _) := by
    ext e
    constructor
    · rintro ⟨p, q, rfl, hpq, hp, hq, hx⟩
      obtain ⟨x, rfl⟩ := hWφ hp
      obtain ⟨y, rfl⟩ := hWφ hq
      have hxy : x ≠ y := fun h => hpq (by rw [h])
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · refine ⟨(x, y), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(memT x).2 hp, (memT y).2 hq⟩, hlt,
          fun z hz hz' => hx (φ z) ((oseg x y z hlt).2 hz') ((memT z).1 hz)⟩
      · refine ⟨(y, x), ?_, Sym2.eq_swap⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨(memT y).2 hq, (memT x).2 hp⟩, hlt, fun z hz hz' => ?_⟩
        refine hx (φ z) ?_ ((memT z).1 hz)
        rw [openSegment_symm]
        exact (oseg y x z hlt).2 hz'
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxy
      refine ⟨φ x, φ y, rfl, fun h => (ne_of_lt hxy.2.1) (φinj h), (memT x).1 hxy.1.1,
        (memT y).1 hxy.1.2, fun w hw hwW => ?_⟩
      obtain ⟨z, rfl⟩ := hWφ hwW
      exact hxy.2.2 z ((memT z).2 hwW) ((oseg x y z hxy.2.1).1 hw)
  have inj : Set.InjOn (fun xy : ℝ × ℝ => s(φ xy.1, φ xy.2)) (CP : Set _) := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    rw [Finset.mem_coe, Finset.mem_filter] at hxy hxy'
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [φinj h1, φinj h2]
    · have := φinj h1
      have := φinj h2
      simp only at hxy hxy'
      linarith [hxy.2.1, hxy'.2.1]
  rw [key, inj.ncard_image, Set.ncard_coe_finset, hWT, Set.ncard_image_of_injective _ φinj,
    Set.ncard_coe_finset]
  exact consec_card T hTne

/-! ## Vertices on each drawn segment -/

def Vs (n : ℕ) (σ : Seg n) : Set (ℝ × ℝ) := {p | p ∈ vertices' n ∧ p ∈ pts' n σ}

def Es (n : ℕ) (σ : Seg n) : Set (Sym2 (ℝ × ℝ)) :=
  {e | ∃ p q : ℝ × ℝ, e = s(p, q) ∧ p ≠ q ∧ p ∈ Vs n σ ∧ q ∈ Vs n σ ∧
    ∀ x ∈ openSegment ℝ p q, x ∉ Vs n σ}

theorem vertices'_finite (n : ℕ) : (vertices' n).Finite := by
  rw [vertices'_split, ends_eq_range, xi_eq_range]
  exact (Set.finite_range _).union (Set.finite_range _)

theorem oseg_sub {n : ℕ} {σ : Seg n} {p q : ℝ × ℝ} (hp : p ∈ pts' n σ) (hq : q ∈ pts' n σ) :
    openSegment ℝ p q ⊆ pts' n σ :=
  (openSegment_subset_segment ℝ p q).trans ((convex_segment _ _).segment_subset hp hq)

theorem edges'_eq (n : ℕ) : edges' n = ⋃ σ : Seg n, Es n σ := by
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, q, rfl, hpq, hp, hq, ⟨σ, hpσ, hqσ⟩, hx⟩
    exact ⟨σ, p, q, rfl, hpq, ⟨hp, hpσ⟩, ⟨hq, hqσ⟩, fun x hx' hxV => hx x hx' hxV.1⟩
  · rintro ⟨σ, p, q, rfl, hpq, hp, hq, hx⟩
    exact ⟨p, q, rfl, hpq, hp.1, hq.1, ⟨σ, hp.2, hq.2⟩,
      fun x hx' hxV => hx x hx' ⟨hxV, oseg_sub hp.2 hq.2 hx'⟩⟩

theorem Es_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (Es n)) := by
  intro σ τ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro e ⟨p, q, rfl, hpq, hp, hq, -⟩ ⟨p', q', he, -, hp', hq', -⟩
  rw [Sym2.eq_iff] at he
  have hpτ : p ∈ pts' n τ := by
    rcases he with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact hp'.2
    · rw [h]; exact hq'.2
  have hqτ : q ∈ pts' n τ := by
    rcases he with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact hq'.2
    · rw [h]; exact hp'.2
  exact hpq (inter_sub hne hp.2 hpτ hq.2 hqτ)

theorem ncard_Es {n : ℕ} (σ : Seg n) : (Es n σ).ncard = (Vs n σ).ncard - 1 := by
  obtain ⟨⟨i, k⟩, hk⟩ := σ
  have hfin : (Vs n ⟨(i, k), hk⟩).Finite := (vertices'_finite n).subset (fun p hp => hp.1)
  have hsub : Vs n ⟨(i, k), hk⟩ ⊆ pts' n ⟨(i, k), hk⟩ := fun p hp => hp.2
  have hendV : (ends' n (i, k)).1 ∈ Vs n ⟨(i, k), hk⟩ :=
    ⟨Or.inl ⟨⟨(i, k), hk⟩, Or.inl rfl⟩, left_mem_segment _ _ _⟩
  have hab : (ends' n (i, k)).1 ≠ (ends' n (i, k)).2 := by
    by_cases k0 : k = 0
    · subst k0
      rw [ends'_zero]
      intro h
      exact succ_ne i (P_inj le_rfl zero_lt_one le_rfl zero_lt_one h).1.symm
    · rw [ends'_pos n i k0]
      intro h
      exact succ_ne i (P_inj (tt_pos k0).le (tt_lt_one hk) (tt_pos k0).le (tt_lt_one hk) h).1.symm
  exact edges_on_seg hab hfin hsub ⟨_, hendV⟩

theorem not_on_outer {i j : Fin 3} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : P j t ∈ segment ℝ (P i 0) (P (i + 1) 0)) : j = i ∨ (j = i + 1 ∧ t = 0) := by
  have hz := F_zero_of_mem h
  rcases rel3 i j with rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [FB] at hz
    right
    exact ⟨rfl, by nlinarith⟩
  · rw [FC] at hz
    exfalso
    nlinarith

/-- The vertices on side `i` of the big triangle: its two corners and its `n` division points. -/
def gO (n : ℕ) (i : Fin 3) : Fin 2 ⊕ Fin n → Fin 3 ⊕ (Fin 3 × Fin n)
  | Sum.inl j => Sum.inl (if j = 0 then i else i + 1)
  | Sum.inr k => Sum.inr (i, k)

theorem gO_inj (n : ℕ) (i : Fin 3) : Function.Injective (gO n i) := by
  intro x y h
  rcases x with j | k <;> rcases y with j' | k'
  · simp only [gO, Sum.inl.injEq] at h
    fin_cases j <;> fin_cases j'
    · rfl
    · exfalso
      simp at h <;> exact ne_succ i h
    · exfalso
      simp at h <;> exact succ_ne i h
    · rfl
  · simp [gO] at h
  · simp [gO] at h
  · simp only [gO, Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.2]

theorem ncard_Vs_outer {n : ℕ} (i : Fin 3) (hk : 0 ≤ n) :
    (Vs n ⟨(i, 0), hk⟩).ncard = n + 2 := by
  have : Vs n ⟨(i, 0), hk⟩ = Set.range (fE n ∘ gO n i) := by
    ext p
    constructor
    · rintro ⟨hpV, hpσ⟩
      simp only [pts', ends'_zero] at hpσ
      rw [vertices'_split] at hpV
      rcases hpV with hE | hX
      · rw [ends_eq_range] at hE
        obtain ⟨x, rfl⟩ := hE
        rcases x with j | ⟨j, k⟩
        · simp only [fE] at hpσ
          rcases not_on_outer le_rfl zero_lt_one hpσ with rfl | ⟨rfl, -⟩
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
        · simp only [fE] at hpσ
          rcases not_on_outer (tt_pos (n := n) (Nat.succ_ne_zero k.val)).le
            (tt_lt_one k.isLt) hpσ with rfl | ⟨-, h⟩
          · exact ⟨Sum.inr k, rfl⟩
          · exact absurd h (tt_pos (Nat.succ_ne_zero k.val)).ne'
      · exact absurd ⟨i, hpσ⟩ hX.1
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [vertices'_split, ends_eq_range]
        exact Or.inl ⟨gO n i x, rfl⟩
      · simp only [pts', ends'_zero]
        rcases x with j | k
        · fin_cases j
          · exact left_mem_segment _ _ _
          · exact right_mem_segment _ _ _
        · exact P_on_side i (tt_pos (Nat.succ_ne_zero k.val)).le (tt_lt_one k.isLt).le
  rw [this, Set.ncard_range_of_injective ((fE_inj n).comp (gO_inj n i)), Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
    add_comm]

theorem on_seg_of_simple {n : ℕ} (hs : OnlySimple' n) (c : Cr n) (σ : Seg n)
    (h : fX c ∈ pts' n σ) : sgA c = σ ∨ sgB c = σ := by
  by_contra hc
  push Not at hc
  have hbd : ∀ i : Fin 3, fX c ∉ segment ℝ (cor i) (cor (i + 1)) := by
    intro i hi
    rw [cor_eq, cor_eq] at hi
    exact fX_notBd c ⟨i, hi⟩
  exact hs (fX c) hbd ⟨sgA c, sgB c, σ, sgA_ne_sgB c, hc.1, hc.2, (fX_mem c).1, (fX_mem c).2, h⟩

/-- Crossing pairs in which a given internal side is the first segment. -/
noncomputable def hA {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (j : {j : Fin n // j ≠ ⟨k - 1, by omega⟩}) : Cr n :=
  if h : k - 1 < j.1.val then (i, false, ⟨j.1, ⟨k - 1, h⟩⟩)
  else (i, true, ⟨⟨k - 1, by omega⟩, ⟨j.1.val, by
    have := j.2
    have hne : j.1.val ≠ k - 1 := fun e => this (Fin.ext e)
    show j.1.val < k - 1
    omega⟩⟩)

/-- Crossing pairs in which a given internal side is the second segment. -/
noncomputable def hB {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (j : {j : Fin n // j ≠ ⟨k - 1, by omega⟩}) : Cr n :=
  if h : j.1.val < k - 1 then (i, false, ⟨⟨k - 1, by omega⟩, ⟨j.1.val, h⟩⟩)
  else (i + 2, true, ⟨j.1, ⟨k - 1, by
    have := j.2
    have hne : j.1.val ≠ k - 1 := fun e => this (Fin.ext e)
    show k - 1 < j.1.val
    omega⟩⟩)

theorem sgA_hA {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (j) :
    sgA (hA i k hk1 hk j) = ⟨(i, k), hk⟩ := by
  unfold hA
  split_ifs with h
  · exact seg_eq_iff.2 ⟨rfl, by first | omega | (dsimp only; omega)⟩
  · exact seg_eq_iff.2 ⟨rfl, by first | omega | (dsimp only; omega)⟩

theorem sgB_hB {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (j) :
    sgB (hB i k hk1 hk j) = ⟨(i, k), hk⟩ := by
  unfold hB
  split_ifs with h
  · exact seg_eq_iff.2 ⟨rfl, by first | omega | (dsimp only; omega)⟩
  · exact seg_eq_iff.2 ⟨e21 i, by first | omega | (dsimp only; omega)⟩

theorem hA_inj {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Function.Injective (hA i k hk1 hk) := by
  intro j j' h
  unfold hA at h
  apply Subtype.ext
  split_ifs at h with h1 h2 h2
  · exact (Sigma.mk.inj_iff.1 (Prod.mk.inj (Prod.mk.inj h).2).2).1
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  · have := eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj (Prod.mk.inj h).2).2).2
    exact Fin.ext (Fin.mk.inj this)

theorem hB_inj {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Function.Injective (hB i k hk1 hk) := by
  intro j j' h
  unfold hB at h
  apply Subtype.ext
  split_ifs at h with h1 h2 h2
  · have := eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj (Prod.mk.inj h).2).2).2
    exact Fin.ext (Fin.mk.inj this)
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  · exact (Sigma.mk.inj_iff.1 (Prod.mk.inj (Prod.mk.inj h).2).2).1

theorem range_hA {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Set.range (hA i k hk1 hk) = {c | sgA c = ⟨(i, k), hk⟩} := by
  have hkn : k - 1 < n := by omega
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact sgA_hA i k hk1 hk j
  · intro hc
    obtain ⟨i', b, K, J⟩ := c
    have hJ : J.val < K.val := J.isLt
    have hK := K.isLt
    cases b
    · simp only [Set.mem_setOf_eq, sgA] at hc
      obtain ⟨hi, hJk⟩ := seg_eq_iff.1 hc
      subst i'
      refine ⟨⟨K, fun e => by have h' : K.val = k - 1 := congrArg Fin.val e; omega⟩, ?_⟩
      unfold hA
      split_ifs with h
      · refine Prod.ext rfl (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
        show k - 1 = J.val
        omega
      · exfalso
        apply h
        show k - 1 < K.val
        omega
    · simp only [Set.mem_setOf_eq, sgA] at hc
      obtain ⟨hi, hKk⟩ := seg_eq_iff.1 hc
      subst i'
      have eK : K = ⟨k - 1, hkn⟩ := Fin.ext (by show K.val = k - 1; omega)
      subst eK
      have hJ' : J.val < k - 1 := J.isLt
      refine ⟨⟨⟨J.val, by omega⟩, fun e => by
        have h' : J.val = k - 1 := congrArg Fin.val e
        omega⟩, ?_⟩
      unfold hA
      split_ifs with h
      · exfalso
        have : k - 1 < J.val := h
        omega
      · rfl

theorem range_hB {n : ℕ} (i : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Set.range (hB i k hk1 hk) = {c | sgB c = ⟨(i, k), hk⟩} := by
  have hkn : k - 1 < n := by omega
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact sgB_hB i k hk1 hk j
  · intro hc
    obtain ⟨i', b, K, J⟩ := c
    have hJ : J.val < K.val := J.isLt
    have hK := K.isLt
    cases b
    · simp only [Set.mem_setOf_eq, sgB] at hc
      obtain ⟨hi, hKk⟩ := seg_eq_iff.1 hc
      subst i'
      have eK : K = ⟨k - 1, hkn⟩ := Fin.ext (by show K.val = k - 1; omega)
      subst eK
      have hJ' : J.val < k - 1 := J.isLt
      refine ⟨⟨⟨J.val, by omega⟩, fun e => by
        have h' : J.val = k - 1 := congrArg Fin.val e
        omega⟩, ?_⟩
      unfold hB
      split_ifs with h
      · rfl
      · exact (h hJ').elim
    · simp only [Set.mem_setOf_eq, sgB] at hc
      obtain ⟨hi, hJk⟩ := seg_eq_iff.1 hc
      have hi' : i' = i + 2 := by rw [← hi, e12]
      subst hi'
      refine ⟨⟨K, fun e => by have h' : K.val = k - 1 := congrArg Fin.val e; omega⟩, ?_⟩
      unfold hB
      split_ifs with h
      · exfalso
        have : K.val < k - 1 := h
        omega
      · refine Prod.ext rfl (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
        show k - 1 = J.val
        omega

theorem card_ne {n : ℕ} (a : Fin n) : Nat.card {j : Fin n // j ≠ a} = n - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne' Finset.univ a,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem ncard_Vs_inner {n : ℕ} (hs : OnlySimple' n) (i : Fin 3) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ n) : (Vs n ⟨(i, k), hk⟩).ncard = 2 * n := by
  have k0 : k ≠ 0 := by omega
  have ht := tt_pos (n := n) k0
  have ht1 := tt_lt_one (n := n) hk
  have hV : Vs n ⟨(i, k), hk⟩ = {P i (tt n k), P (i + 1) (tt n k)} ∪
      (Set.range (fX ∘ hA i k hk1 hk) ∪ Set.range (fX ∘ hB i k hk1 hk)) := by
    ext p
    constructor
    · rintro ⟨hpV, hpσ⟩
      simp only [pts', ends'_pos n i k0] at hpσ
      rw [vertices'_split] at hpV
      rcases hpV with hE | hX
      · left
        rcases inner_bd ht ht1 hpσ (ends_sub_Bd hE) with h | h
        · rw [h]; exact Set.mem_insert _ _
        · rw [h]; exact Set.mem_insert_of_mem _ rfl
      · right
        rw [xi_eq_range] at hX
        obtain ⟨c, rfl⟩ := hX
        have hσ : fX c ∈ pts' n ⟨(i, k), hk⟩ := by
          simp only [pts', ends'_pos n i k0]; exact hpσ
        rcases on_seg_of_simple hs c _ hσ with h | h
        · left
          have h' : c ∈ Set.range (hA i k hk1 hk) := by rw [range_hA]; exact h
          obtain ⟨j, rfl⟩ := h'
          exact ⟨j, rfl⟩
        · right
          have h' : c ∈ Set.range (hB i k hk1 hk) := by rw [range_hB]; exact h
          obtain ⟨j, rfl⟩ := h'
          exact ⟨j, rfl⟩
    · intro hp
      rcases hp with hp | hp
      · have hE : p ∈ Ends n := by
          rcases hp with rfl | hp
          · exact ⟨⟨(i, k), hk⟩, Or.inl (by simp [ends'_pos n i k0])⟩
          · rw [Set.mem_singleton_iff] at hp
            subst hp
            exact ⟨⟨(i, k), hk⟩, Or.inr (by simp [ends'_pos n i k0])⟩
        refine ⟨by rw [vertices'_split]; exact Or.inl hE, ?_⟩
        simp only [pts', ends'_pos n i k0]
        rcases hp with rfl | hp
        · exact left_mem_segment _ _ _
        · rw [Set.mem_singleton_iff] at hp
          subst hp
          exact right_mem_segment _ _ _
      · have hX : p ∈ Xi n := by
          rw [xi_eq_range]
          rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        refine ⟨by rw [vertices'_split]; exact Or.inr hX, ?_⟩
        rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have := (fX_mem (hA i k hk1 hk j)).1
          rw [sgA_hA] at this
          exact this
        · have := (fX_mem (hB i k hk1 hk j)).2
          rw [sgB_hB] at this
          exact this
  have hpair : P i (tt n k) ≠ P (i + 1) (tt n k) := fun h =>
    succ_ne i (P_inj ht.le ht1 ht.le ht1 h).1.symm
  have hd1 : Disjoint ({P i (tt n k), P (i + 1) (tt n k)} : Set (ℝ × ℝ))
      (Set.range (fX ∘ hA i k hk1 hk) ∪ Set.range (fX ∘ hB i k hk1 hk)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hbd : p ∈ Bd := by
      rcases hp with rfl | hp
      · exact P_mem_Bd i ht.le ht1.le
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        exact P_mem_Bd (i + 1) ht.le ht1.le
    rcases hq with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact fX_notBd _ hbd
    · exact fX_notBd _ hbd
  have hd2 : Disjoint (Set.range (fX ∘ hA i k hk1 hk)) (Set.range (fX ∘ hB i k hk1 hk)) := by
    rw [Set.disjoint_left]
    rintro p ⟨j, rfl⟩ ⟨j', hj'⟩
    have h := fX_inj hs hj'
    have e1 := sgA_hA i k hk1 hk j
    have e2 := sgB_hB i k hk1 hk j'
    rw [h] at e2
    exact sgA_ne_sgB _ (e1.trans e2.symm)
  rw [hV, Set.ncard_union_eq hd1 (Set.toFinite _) ((Set.finite_range _).union (Set.finite_range _)),
    Set.ncard_union_eq hd2 (Set.finite_range _) (Set.finite_range _), Set.ncard_pair hpair,
    Set.ncard_range_of_injective ((fX_inj hs).comp (hA_inj i k hk1 hk)),
    Set.ncard_range_of_injective ((fX_inj hs).comp (hB_inj i k hk1 hk)), card_ne]
  omega

/-! ## Summing over the segments -/

def segEquiv (n : ℕ) : Seg n ≃ Fin 3 × Fin (n + 1) where
  toFun σ := (σ.1.1, ⟨σ.1.2, Nat.lt_succ_of_le σ.2⟩)
  invFun x := ⟨(x.1, x.2.val), Nat.le_of_lt_succ x.2.isLt⟩
  left_inv σ := rfl
  right_inv x := rfl

noncomputable instance (n : ℕ) : Fintype (Seg n) := Fintype.ofEquiv _ (segEquiv n).symm

theorem count_edges (n : ℕ) (hs : OnlySimple' n) : (edges' n).ncard = 6 * n ^ 2 + 3 := by
  have hfin : ∀ σ : Seg n, (Es n σ).Finite := by
    intro σ
    have hV : (Vs n σ).Finite := (vertices'_finite n).subset (fun p hp => hp.1)
    refine ((hV.prod hV).image (fun pq => s(pq.1, pq.2))).subset ?_
    rintro e ⟨p, q, rfl, -, hp, hq, -⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  rw [edges'_eq, Set.ncard_iUnion_of_finite hfin (Es_disjoint n), finsum_eq_sum_of_fintype]
  have hval : ∀ σ : Seg n, (Es n σ).ncard =
      if σ.1.2 = 0 then n + 1 else 2 * n - 1 := by
    intro σ
    rw [ncard_Es]
    obtain ⟨⟨i, k⟩, hk⟩ := σ
    show (Vs n ⟨(i, k), hk⟩).ncard - 1 = if k = 0 then n + 1 else 2 * n - 1
    by_cases k0 : k = 0
    · rw [if_pos k0]
      subst k0
      rw [ncard_Vs_outer i hk]
      omega
    · rw [if_neg k0, ncard_Vs_inner hs i (by omega) hk]
  rw [Finset.sum_congr rfl (fun σ _ => hval σ)]
  rw [Fintype.sum_equiv (segEquiv n) (fun σ : Seg n => if σ.1.2 = 0 then n + 1 else 2 * n - 1)
    (fun x : Fin 3 × Fin (n + 1) => if x.2.val = 0 then n + 1 else 2 * n - 1) (fun σ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
    if_true, if_false, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, add_zero]
  rcases n with _ | m
  · simp
  · have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    simp only [e]
    ring

end OMA.P_oeis_a357008

open OMA.S_oeis_a357008 OMA.P_oeis_a357008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357008.main := by
  intro n hs
  rw [edges_eq, Set.ncard_image_of_injective _ (Sym2.map.injective L_inj)]
  exact count_edges n (simple_transfer n hs)
