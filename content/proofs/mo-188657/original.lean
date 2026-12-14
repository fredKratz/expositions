import OMAStatements.S_mo_188657

-- Problem: mo-188657 (statement written in this run, statements/mo-188657.lean)
-- Credit: @julianibarz

/-!
An order-three isometry can be fixed-point free in a complete uniquely
geodesic space. We extend the cyclic action on an equilateral triple,
preserving displacement one and a four-point inequality below perimeter two.
We alternate metric completion with attachment of missing unit segments.
Chain unions give a maximal stage that handles all pairs and Cauchy sequences.
-/

namespace OMA.Segment188657

open S_mo_188657

variable {X : Type*} [MetricSpace X]

def AtDist (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t ∧ dist z y = dist x y - t

def Param (x y : X) (G : Set.Icc (0 : ℝ) (dist x y) → X) : Prop :=
  Isometry G ∧ G ⟨0, le_rfl, dist_nonneg⟩ = x ∧
    G ⟨dist x y, dist_nonneg, le_rfl⟩ = y

lemma atDist_param {x y : X} {G : Set.Icc (0 : ℝ) (dist x y) → X}
    (hG : Param x y G) (t : Set.Icc (0 : ℝ) (dist x y)) :
    AtDist x y t (G t) := by
  obtain ⟨hG, h0, h1⟩ := hG
  constructor
  · have hd : dist (G ⟨0, le_rfl, dist_nonneg⟩) (G t) = |0 - (t : ℝ)| :=
      hG.dist_eq _ _
    calc
      dist x (G t) = dist (G ⟨0, le_rfl, dist_nonneg⟩) (G t) := congrArg (dist · (G t)) h0.symm
      _ = |0 - (t : ℝ)| := hd
      _ = t := by rw [zero_sub, abs_neg, abs_of_nonneg t.property.1]
  · have hd : dist (G t) (G ⟨dist x y, dist_nonneg, le_rfl⟩) = |(t : ℝ) - dist x y| :=
      hG.dist_eq _ _
    calc
      dist (G t) y = dist (G t) (G ⟨dist x y, dist_nonneg, le_rfl⟩) := congrArg (dist (G t)) h1.symm
      _ = |(t : ℝ) - dist x y| := hd
      _ = dist x y - t := by rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]; ring

lemma atDist_zero {x y z : X} (h : AtDist x y 0 z) : x = z :=
  dist_eq_zero.mp h.1

lemma atDist_end {x y z : X} (h : AtDist x y (dist x y) z) : z = y :=
  dist_eq_zero.mp (by simpa using h.2)

lemma param_of_atDist
    (h : ∀ (x y : X) (t : Set.Icc (0 : ℝ) (dist x y)), ∃! z, AtDist x y t z) :
    UniquelyGeodesic X := by
  classical
  intro x y
  let G : Set.Icc (0 : ℝ) (dist x y) → X := fun t => (h x y t).choose
  have hG (t : Set.Icc (0 : ℝ) (dist x y)) : AtDist x y t (G t) := (h x y t).choose_spec.1
  have hd (s t : Set.Icc (0 : ℝ) (dist x y)) (hst : (s : ℝ) ≤ t) :
      dist (G s) (G t) = (t : ℝ) - s := by
    obtain ⟨q, hq, _⟩ := h x (G t) ⟨s, s.property.1, hst.trans_eq (hG t).1.symm⟩
    have hqy : dist q y = dist x y - s := by
      have hq1 := hq.1
      have hq2 := hq.2
      have ht1 := (hG t).1
      have ht2 := (hG t).2
      dsimp at hq1 hq2
      linarith [dist_triangle x q y, dist_triangle q (G t) y]
    have hqs : q = G s := (h x y s).choose_spec.2 q ⟨hq.1, hqy⟩
    rw [← hqs]
    have ht := (hG t).1
    change dist q (G t) = _
    have hq2 : dist q (G t) = dist x (G t) - (s : ℝ) := hq.2
    linarith
  have hiso : Isometry G := by
    refine Isometry.of_dist_eq fun s t => ?_
    change dist (G s) (G t) = |(s : ℝ) - t|
    rcases le_total (s : ℝ) t with hst | hts
    · rw [hd s t hst, abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    · rw [dist_comm (G s), hd t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]
  refine ⟨G, ⟨hiso, (atDist_zero (hG _)).symm, atDist_end (hG _)⟩, ?_⟩
  intro η hη
  funext t
  exact (h x y t).choose_spec.2 (η t) (atDist_param hη t)

end OMA.Segment188657

namespace OMA.Segment188657

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

-- The four-point inequality only uses quadrilaterals of perimeter less than two.
def FourBelowTwo (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X, dist a b + dist b c + dist c d + dist d a < 2 →
    dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c)

def ShortPoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b : X, dist a b < 1 → ∀ t : ℝ, 0 ≤ t → t ≤ dist a b → ∃ p, AtDist a b t p

def UniquePoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : X) (t : ℝ) (p q : X), AtDist a b t p → AtDist a b t q → p = q

def Between (a z b : X) : Prop :=
  dist a z + dist z b = dist a b

lemma between_of_atDist {a b p : X} {t : ℝ} (h : AtDist a b t p) : Between a p b := by
  rcases h with ⟨h₁,h₂⟩
  unfold Between
  linarith

lemma atDist_of_between {a b p : X} (h : Between a p b) : AtDist a b (dist a p) p :=
  ⟨rfl, eq_sub_of_add_eq' h⟩

lemma between_symm {a b p : X} (h : Between a p b) : Between b p a := by
  unfold Between at *
  rw [dist_comm b p, dist_comm p a, dist_comm b a, add_comm]
  exact h

lemma atDist_comm {a b p : X} {t : ℝ} (h : AtDist a b t p) :
    AtDist b a (dist a b - t) p := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · rwa [dist_comm]
  · rw [dist_comm p a, dist_comm b a, h₁]
    ring

lemma atDist_map {i : X → Y} (hi : Isometry i) {a b p : X} {t : ℝ}
    (h : AtDist a b t p) : AtDist (i a) (i b) t (i p) := by
  simpa only [AtDist, hi.dist_eq] using h

lemma atDist_unmap {i : X → Y} (hi : Isometry i) {a b p : X} {t : ℝ}
    (h : AtDist (i a) (i b) t (i p)) : AtDist a b t p := by
  simpa only [AtDist, hi.dist_eq] using h

lemma point_pair_dist (hfour : FourBelowTwo X) {a b p q : X} {s t : ℝ}
    (hab : dist a b < 1) (hp : AtDist a b s p) (hq : AtDist a b t q)
    (hst : s ≤ t) : dist p q = t - s := by
  obtain ⟨hp₁,hp₂⟩ := hp
  obtain ⟨hq₁,hq₂⟩ := hq
  have hquad := hfour a p b q (by rw [dist_comm b q, dist_comm q a, hp₁, hp₂, hq₁, hq₂]; linarith)
  rw [dist_comm b q, hp₁, hp₂, hq₁, hq₂] at hquad
  rw [max_eq_right (by linarith)] at hquad
  linarith [dist_triangle a p q]

lemma short_unique (hfour : FourBelowTwo X) {a b p q : X} {t : ℝ} (h : dist a b < 1)
    (hp : AtDist a b t p) (hq : AtDist a b t q) : p = q :=
  dist_eq_zero.mp (by simpa using point_pair_dist hfour h hp hq le_rfl)

lemma shift_endpoint (hfour : FourBelowTwo X) {a b p z : X}
    (h : Between a z b)
    (hp : dist a p < dist a z)
    (hper : dist a b + dist b p + dist p a < 2) :
    Between p z b := by
  have hquad := hfour a z b p (by unfold Between at h; linarith)
  have hmax : dist a p + dist z b ≤ dist a z + dist b p := by
    linarith [dist_triangle a p b, dist_comm p b, (show dist a z + dist z b = _ from h)]
  rw [max_eq_left hmax, dist_comm z p, dist_comm b p] at hquad
  unfold Between at *
  linarith [dist_triangle p z b]

lemma shifted_bounds {a b a' b' : X} {e : ℝ}
    (ha : dist a a' < e) (hb : dist b b' < e) :
    |dist a b - dist a' b'| < 2 * e := by
  rw [abs_lt]
  have h₁ := dist_triangle a a' b
  have h₂ := dist_triangle a' b' b
  have h₃ := dist_triangle a' a b'
  have h₄ := dist_triangle a b b'
  rw [dist_comm b' b] at h₂
  rw [dist_comm a' a] at h₃
  constructor <;> linarith

lemma shift_both (hfour : FourBelowTwo X) {a b a' b' z : X} {e : ℝ}
    (h : Between a z b) (ha : dist a a' < e) (hb : dist b b' < e)
    (haz : e < dist a z) (hbz : e < dist z b) (hlab : dist a b + 2 * e ≤ 1) :
    Between a' z b' := by
  have he : 0 < e := lt_of_le_of_lt dist_nonneg ha
  have hmove₁ : Between a' z b := shift_endpoint hfour h (ha.trans haz) (by
    linarith [dist_triangle b a a', dist_comm b a, dist_comm a' a])
  have hmove₂ : Between b' z a' := shift_endpoint hfour (between_symm hmove₁)
    (by rw [dist_comm b z]; exact hb.trans hbz) (by
      linarith [dist_triangle a' b b', dist_triangle a' a b, dist_comm a' a,
        dist_comm b a', dist_comm b' b])
  exact between_symm hmove₂

lemma closed_four (hfour : FourBelowTwo X) {i : X → Y}
    (hi : Isometry i) (hden : DenseRange i) : FourBelowTwo Y := by
  let φ : X × X × X × X → Y × Y × Y × Y :=
    fun p => (i p.1, i p.2.1, i p.2.2.1, i p.2.2.2)
  have hd : DenseRange φ := hden.prodMap (hden.prodMap (hden.prodMap hden))
  let per : Y × Y × Y × Y → ℝ := fun p =>
    dist p.1 p.2.1 + dist p.2.1 p.2.2.1 + dist p.2.2.1 p.2.2.2 + dist p.2.2.2 p.1
  let lhs : Y × Y × Y × Y → ℝ := fun p => dist p.1 p.2.2.1 + dist p.2.1 p.2.2.2
  let rhs : Y × Y × Y × Y → ℝ := fun p =>
    max (dist p.1 p.2.1 + dist p.2.2.1 p.2.2.2) (dist p.1 p.2.2.2 + dist p.2.1 p.2.2.1)
  have hper : Continuous per := by fun_prop
  have hlhs : Continuous lhs := by fun_prop
  have hrhs : Continuous rhs := by fun_prop
  have hclosed : IsClosed {p | 2 ≤ per p ∨ lhs p ≤ rhs p} :=
    (isClosed_le continuous_const hper).union (isClosed_le hlhs hrhs)
  have hφ (p : X × X × X × X) : 2 ≤ per (φ p) ∨ lhs (φ p) ≤ rhs (φ p) := by
    dsimp [per, lhs, rhs, φ]
    simp only [hi.dist_eq]
    by_cases hp : dist p.1 p.2.1 + dist p.2.1 p.2.2.1 +
        dist p.2.2.1 p.2.2.2 + dist p.2.2.2 p.1 < 2
    · exact Or.inr (hfour _ _ _ _ hp)
    · exact Or.inl (le_of_not_gt hp)
  intro a b c d h
  have hy : 2 ≤ per (a,b,c,d) ∨ lhs (a,b,c,d) ≤ rhs (a,b,c,d) :=
    hd.induction_on (a,b,c,d) hclosed hφ
  exact hy.resolve_left (not_le_of_gt h)

lemma interior_mem_dense (hfour : FourBelowTwo Y) (hex : ShortPoints X) {i : X → Y}
    (hi : Isometry i) (hden : DenseRange i)
    {a b z : Y} (hab : dist a b < 1) (hz : Between a z b) (haz : 0 < dist a z)
    (hzb : 0 < dist z b) : z ∈ Set.range i := by
  let e : ℝ := min (dist a z) (min (dist z b) (1 - dist a b)) / 4
  have he : 0 < e := by dsimp [e]; positivity
  have h₁ : e < dist a z := by
    dsimp [e]
    linarith [min_le_left (dist a z) (min (dist z b) (1 - dist a b))]
  have h₂ : e < dist z b := by
    dsimp [e]
    linarith [(min_le_right (dist a z) _).trans (min_le_left (dist z b) (1 - dist a b))]
  have h₃ : dist a b + 2 * e < 1 := by
    dsimp [e]
    linarith [(min_le_right (dist a z) _).trans (min_le_right (dist z b) (1 - dist a b))]
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hden a e he
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hden b e he
  have hnew : Between (i x) z (i y) := shift_both hfour hz hx hy h₁ h₂ h₃.le
  have hdist : dist (i x) (i y) < 1 := by
    linarith [(abs_lt.mp (shifted_bounds hx hy)).1]
  obtain ⟨p, hp⟩ := hex x y (by rwa [hi.dist_eq] at hdist) (dist (i x) z) dist_nonneg
    (by rw [← hi.dist_eq x y]; linarith [(show dist (i x) z + dist z (i y) = _ from hnew), dist_nonneg (x := z) (y := i y)])
  exact ⟨p, short_unique hfour hdist (atDist_map hi hp) (atDist_of_between hnew)⟩

end OMA.Segment188657

namespace OMA.Segment188657

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma dense_short_exists (hfour : FourBelowTwo Y) (hex : ShortPoints X) {i : X → Y}
    (hi : Isometry i) (hden : DenseRange i) : ShortPoints Y := by
  intro a b hab t ht htd
  by_cases h0 : t = 0
  · subst t
    exact ⟨a, by simp [AtDist]⟩
  by_cases h1 : t = dist a b
  · subst t
    exact ⟨b, by simp [AtDist]⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
  have ht1 : t < dist a b := lt_of_le_of_ne htd h1
  let e : ℝ := min t (min (dist a b - t) (1 - dist a b)) / 16
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : 8 * e < t := by
    dsimp [e]
    linarith [min_le_left t (min (dist a b - t) (1 - dist a b))]
  have he₂ : t + 8 * e < dist a b := by
    dsimp [e]
    linarith [(min_le_right t _).trans (min_le_left (dist a b - t) (1 - dist a b))]
  have he₃ : dist a b + 8 * e < 1 := by
    dsimp [e]
    linarith [(min_le_right t _).trans (min_le_right (dist a b - t) (1 - dist a b))]
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hden a e he
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hden b e he
  have hxy := abs_lt.mp (shifted_bounds hx hy)
  let d := dist (i x) (i y)
  have hdl : dist a b - 2 * e < d := by dsimp [d]; linarith
  have hdu : d < dist a b + 2 * e := by dsimp [d]; linarith
  have hds : d + 2 * e < 1 := by linarith
  let s := t - 2 * e
  have hs₀ : e < s := by dsimp [s]; linarith
  have hsd : s < d := by dsimp [s]; linarith
  have hexist : ∀ r : ℝ, 0 ≤ r → r ≤ d → ∃ z : Y, AtDist (i x) (i y) r z := by
    intro r hr₀ hr₁
    have hdxy : d = dist x y := hi.dist_eq x y
    obtain ⟨z, hz⟩ := hex x y (by linarith) r hr₀ (by linarith)
    exact ⟨i z, atDist_map hi hz⟩
  obtain ⟨p, hp⟩ := hexist s (by linarith) hsd.le
  have hp₁ := hp.1
  have hp₂ := hp.2
  change dist p (i y) = d - s at hp₂
  have hpa₁ : dist a p < t := by
    have h := dist_triangle a (i x) p
    dsimp [s] at hp₁
    linarith
  have hpa₂ : t - 3 * e < dist a p := by
    have h := dist_triangle (i x) a p
    rw [dist_comm (i x) a] at h
    dsimp [s] at hp₁
    linarith
  let r := s + (t - dist a p)
  have hsr : s ≤ r := by dsimp [r]; linarith
  have hrt : r < t + e := by dsimp [r, s]; linarith
  have hrd : r < d := by linarith
  obtain ⟨q, hq⟩ := hexist r (by linarith) hrd.le
  have hq₁ := hq.1
  have hq₂ := hq.2
  change dist q (i y) = d - r at hq₂
  have hpq : dist p q = r - s :=
    point_pair_dist hfour (by change d < 1; linarith) hp hq hsr
  have hpbetween : Between (i x) p q := by
    unfold Between
    linarith
  have hshift : Between a p q := by
    apply shift_endpoint hfour hpbetween
    · rw [dist_comm, hp₁]
      exact hx.trans hs₀
    · rw [hq₁]
      have h := dist_triangle q (i x) a
      rw [dist_comm q (i x), dist_comm (i x) a, hq₁] at h
      linarith
  have haq : dist a q = t := by
    unfold Between at hshift
    dsimp [r] at hpq
    linarith
  have hqbetween : Between a q b := by
    apply shift_both hfour (between_of_atDist hq) (by rwa [dist_comm]) (by rwa [dist_comm])
    · linarith
    · linarith
    · change d + 2 * e ≤ 1
      exact hds.le
  exact ⟨q, haq, by unfold Between at hqbetween; linarith⟩

lemma interior_mem_dense_general (hfour : FourBelowTwo Y) (hex : ShortPoints X) {i : X → Y}
    (hi : Isometry i) (hden : DenseRange i) (hbound : ∀ a b : Y, dist a b ≤ 1)
    {a b z : Y} (hz : Between a z b) (haz : 0 < dist a z) (hzb : 0 < dist z b) :
    z ∈ Set.range i := by
  have hshort := dense_short_exists hfour hex hi hden
  have hla : dist a z < 1 := by
    linarith [hbound a b, (show dist a z + dist z b = _ from hz)]
  have hlb : dist z b < 1 := by
    linarith [hbound a b, (show dist a z + dist z b = _ from hz)]
  let e := min (dist a z) (dist z b) / 4
  have he : 0 < e := by dsimp [e]; positivity
  have hle₁ : e < dist a z := by
    dsimp [e]
    linarith [min_le_left (dist a z) (dist z b)]
  have hle₂ : e < dist z b := by
    dsimp [e]
    linarith [min_le_right (dist a z) (dist z b)]
  obtain ⟨p, hp⟩ := hshort a z hla (dist a z - e) (by linarith) (by linarith)
  obtain ⟨q, hq⟩ := hshort z b hlb e he.le hle₂.le
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  have hd : dist p q = 2 * e := by
    linarith [dist_triangle p z q, dist_triangle a p b, dist_triangle p q b,
      (show dist a z + dist z b = _ from hz)]
  apply interior_mem_dense hfour hex hi hden (a := p) (b := q)
  · have he' : 4 * e ≤ dist a z := by dsimp [e]; linarith [min_le_left (dist a z) (dist z b)]
    linarith
  · unfold Between
    linarith
  · linarith
  · linarith

lemma dense_unique_points (hfour : FourBelowTwo Y) (hex : ShortPoints X) (hu : UniquePoints X)
    {i : X → Y} (hi : Isometry i) (hden : DenseRange i) (hbound : ∀ a b : Y, dist a b ≤ 1) :
    UniquePoints Y := by
  have hshort := dense_short_exists hfour hex hi hden
  have hinter {a b z : Y} := interior_mem_dense_general hfour hex hi hden hbound (a := a) (b := b) (z := z)
  have hleft : ∀ (a b : Y) (t : ℝ) (p q : Y), AtDist a b t p → AtDist a b t q →
      a ∉ Set.range i → 0 < t → t < 1 → p = q := by
    intro a b t p q hp hq ha ht₀ ht₁
    let s : ℝ := t / 4
    have hs₀ : 0 < s := by dsimp [s]; positivity
    have hst : s < t := by dsimp [s]; linarith
    have hs₂ : 4 * s < 2 := by dsimp [s]; linarith
    obtain ⟨u, hu⟩ := hshort a p (by rw [hp.1]; exact ht₁) s hs₀.le (by rw [hp.1]; exact hst.le)
    obtain ⟨v, hv⟩ := hshort a q (by rw [hq.1]; exact ht₁) s hs₀.le (by rw [hq.1]; exact hst.le)
    have hu₁ := hu.1
    have hu₂ := hu.2
    have hv₁ := hv.1
    have hv₂ := hv.2
    have hdist : dist u v < 2 * s := by
      refine lt_of_le_of_ne ?_ ?_
      · linarith [dist_triangle u a v, dist_comm u a]
      · intro h
        apply ha
        apply hinter (a := u) (b := v)
        · unfold Between
          linarith [dist_comm u a]
        · linarith [dist_comm u a]
        · linarith
    let e := (2 * s - dist u v) / 4
    have he : 0 < e := by dsimp [e]; linarith
    have hse : e < s := by dsimp [e]; linarith [dist_nonneg (x := u) (y := v)]
    obtain ⟨w, hw⟩ := hshort a u (by rw [hu₁]; linarith) e he.le (by rw [hu₁]; exact hse.le)
    have hw₁ := hw.1
    have hw₂ := hw.2
    have hquad := hfour a w u v (by linarith [dist_comm v a])
    have hmax : dist a w + dist u v ≤ dist a v + dist w u := by
      dsimp [e] at hw₁ hw₂
      linarith
    rw [max_eq_right hmax] at hquad
    have hwv : dist w v ≤ s - e := by linarith
    have hwp : dist w p = t - e := by
      linarith [dist_triangle w u p, dist_triangle a w p, hp.1]
    have hwq : dist w q = t - e := by
      linarith [dist_triangle w v q, dist_triangle a w q, hq.1]
    have hwb : dist w b = dist a b - e := by
      linarith [dist_triangle w p b, dist_triangle a w b, hp.2]
    have hwb₁ : dist w b < 1 := by linarith [hbound a b]
    apply short_unique hfour hwb₁ (t := t - e)
    · exact ⟨hwp, by linarith [hp.2]⟩
    · exact ⟨hwq, by linarith [hq.2]⟩
  intro a b t p q hp hq
  by_cases h₀ : t = 0
  · subst t
    exact (atDist_zero hp).symm.trans (atDist_zero hq)
  by_cases h₁ : t = dist a b
  · subst t
    exact (atDist_end hp).trans (atDist_end hq).symm
  have ht₀ : 0 < t := by
    rw [← hp.1]
    exact lt_of_le_of_ne dist_nonneg (by rw [hp.1]; exact Ne.symm h₀)
  have ht₁ : t < dist a b := by
    have hh := dist_nonneg (x := p) (y := b)
    rw [hp.2] at hh
    exact lt_of_le_of_ne (by linarith) h₁
  by_cases ha : a ∈ Set.range i
  · by_cases hb : b ∈ Set.range i
    · obtain ⟨a₀,rfl⟩ := ha
      obtain ⟨b₀,rfl⟩ := hb
      obtain ⟨p₀,rfl⟩ := hinter (between_of_atDist hp) (by rw [hp.1]; exact ht₀)
        (by rw [hp.2]; linarith)
      obtain ⟨q₀,rfl⟩ := hinter (between_of_atDist hq) (by rw [hq.1]; exact ht₀)
        (by rw [hq.2]; linarith)
      exact congrArg i (hu a₀ b₀ t p₀ q₀ (atDist_unmap hi hp) (atDist_unmap hi hq))
    · exact hleft b a _ p q (atDist_comm hp) (atDist_comm hq) hb (by linarith)
        (by linarith [hbound a b])
  · exact hleft a b t p q hp hq ha ht₀ (ht₁.trans_le (hbound a b))

end OMA.Segment188657

namespace OMA.Edge188657

variable {X E : Type*} [MetricSpace X]

abbrev EdgePoint (E : Type*) := E × Set.Ioo (0 : ℝ) 1
abbrev Added (X E : Type*) := X ⊕ EdgePoint E

def endpoint (a b : E → X) : Added X E → Bool → X
  | Sum.inl x, _ => x
  | Sum.inr p, false => a p.1
  | Sum.inr p, true => b p.1

def toll : Added X E → Bool → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr p, false => p.2
  | Sum.inr p, true => 1 - p.2

lemma toll_nonneg (x : Added X E) (i : Bool) : 0 ≤ toll x i := by
  cases x with
  | inl x => rfl
  | inr p =>
    cases i
    · exact p.2.property.1.le
    · exact sub_nonneg.mpr p.2.property.2.le

def via (a b : E → X) (x y : Added X E) (i j : Bool) : ℝ :=
  toll x i + dist (endpoint a b x i) (endpoint a b y j) + toll y j

noncomputable def detour (a b : E → X) (x y : Added X E) : ℝ :=
  min (min (via a b x y false false) (via a b x y false true))
    (min (via a b x y true false) (via a b x y true true))

noncomputable def direct [DecidableEq E] : Added X E → Added X E → ℝ
  | Sum.inr p, Sum.inr q => if p.1 = q.1 then |(p.2 : ℝ) - q.2| else 1
  | _, _ => 1

-- A route stays in one new interval or passes through endpoints in the old space.
noncomputable def edgeDist [DecidableEq E] (a b : E → X) (x y : Added X E) : ℝ :=
  min (direct x y) (min 1 (detour a b x y))

variable {a b : E → X}

lemma via_nonneg (x y : Added X E) (i j : Bool) : 0 ≤ via a b x y i j :=
  add_nonneg (add_nonneg (toll_nonneg _ _) dist_nonneg) (toll_nonneg _ _)

lemma detour_eq_via (x y : Added X E) :
    ∃ i j, detour a b x y = via a b x y i j := by
  unfold detour
  rcases min_choice (min (via a b x y false false) (via a b x y false true))
      (min (via a b x y true false) (via a b x y true true)) with h | h
  · rw [h]
    exact (min_choice _ _).elim (fun h => ⟨false, false, h⟩) (fun h => ⟨false, true, h⟩)
  · rw [h]
    exact (min_choice _ _).elim (fun h => ⟨true, false, h⟩) (fun h => ⟨true, true, h⟩)

lemma detour_le_via (x y : Added X E) (i j : Bool) :
    detour a b x y ≤ via a b x y i j := by
  cases i <;> cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

variable [DecidableEq E]

lemma edgeDist_nonneg (x y : Added X E) : 0 ≤ edgeDist a b x y := by
  unfold edgeDist
  refine le_min ?_ (le_min zero_le_one ?_)
  · cases x <;> cases y <;> simp [direct]
    split_ifs <;> positivity
  · obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) x y
    rw [hij]
    exact via_nonneg _ _ _ _

lemma edgeDist_le_one (x y : Added X E) : edgeDist a b x y ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma edgeDist_le_via (x y : Added X E) (i j : Bool) :
    edgeDist a b x y ≤ via a b x y i j :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (detour_le_via _ _ _ _))

lemma via_comm (x y : Added X E) (i j : Bool) :
    via a b x y i j = via a b y x j i := by
  unfold via
  rw [dist_comm (endpoint a b x i)]
  ring

lemma detour_comm (x y : Added X E) : detour a b x y = detour a b y x := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := detour_eq_via (a := a) (b := b) y x
    rw [h, via_comm]
    exact detour_le_via _ _ _ _
  · obtain ⟨i, j, h⟩ := detour_eq_via (a := a) (b := b) x y
    rw [h, via_comm]
    exact detour_le_via _ _ _ _

lemma direct_comm (x y : Added X E) : direct x y = direct y x := by
  cases x <;> cases y <;> simp [direct, eq_comm, abs_sub_comm]

lemma edgeDist_comm (x y : Added X E) : edgeDist a b x y = edgeDist a b y x := by
  unfold edgeDist
  rw [direct_comm, detour_comm]

lemma edgeDist_self (x : Added X E) : edgeDist a b x x = 0 := by
  apply le_antisymm ?_ (edgeDist_nonneg _ _)
  cases x with
  | inl x => simpa [via, toll, endpoint] using
      (edgeDist_le_via (a := a) (b := b) (Sum.inl x) (Sum.inl x) false false)
  | inr p => exact (min_le_left _ _).trans (by simp [direct])

lemma endpoints_dist (hab : ∀ e, dist (a e) (b e) = 1)
    (y : Added X E) (j i : Bool) :
    dist (endpoint a b y j) (endpoint a b y i) ≤ toll y j + toll y i := by
  cases y with
  | inl y => simp [endpoint, toll]
  | inr p =>
    cases j <;> cases i <;> simp [endpoint, toll, hab, dist_comm (b p.1) (a p.1)]
    · exact p.2.property.1.le
    · exact p.2.property.2.le

lemma edgeDist_le_via_add_via (hab : ∀ e, dist (a e) (b e) = 1)
    (x y z : Added X E) (i j j' k : Bool) :
    edgeDist a b x z ≤ via a b x y i j + via a b y z j' k := by
  refine (edgeDist_le_via (a := a) (b := b) x z i k).trans ?_
  unfold via
  linarith [dist_triangle (endpoint a b x i) (endpoint a b y j) (endpoint a b z k),
    dist_triangle (endpoint a b y j) (endpoint a b y j') (endpoint a b z k),
    endpoints_dist hab y j j']

lemma direct_lt_one (x y : Added X E) (h : direct x y < 1) :
    ∃ (e : E) (s t : Set.Ioo (0 : ℝ) 1), x = Sum.inr (e, s) ∧ y = Sum.inr (e, t) := by
  cases x <;> cases y <;> simp [direct] at h
  rename_i p q
  rcases p with ⟨e, s⟩
  rcases q with ⟨f, t⟩
  by_cases he : e = f
  · subst f
    exact ⟨e, s, t, rfl, rfl⟩
  · simp [he] at h

lemma edgeDist_cases (a b : E → X) (x y : Added X E) :
    edgeDist a b x y = 1 ∨ (edgeDist a b x y = direct x y ∧ direct x y < 1) ∨
      ∃ i j, edgeDist a b x y = via a b x y i j := by
  by_cases h : edgeDist a b x y = 1
  · exact Or.inl h
  right
  have hlt := lt_of_le_of_ne (edgeDist_le_one (a := a) (b := b) x y) h
  rcases min_choice (direct x y) (min 1 (detour a b x y)) with hl | hr
  · exact Or.inl ⟨hl, hl ▸ hlt⟩
  · rcases min_choice 1 (detour a b x y) with hl | hd
    · exact False.elim (h (hr.trans hl))
    · obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) x y
      exact Or.inr ⟨i, j, hr.trans (hd.trans hij)⟩

lemma edgeDist_le_direct_add_via (x y z : Added X E) (h : direct x y < 1) (i j : Bool) :
    edgeDist a b x z ≤ direct x y + via a b y z i j := by
  obtain ⟨e, s, t, rfl, rfl⟩ := direct_lt_one x y h
  refine (edgeDist_le_via (a := a) (b := b) (Sum.inr (e, s)) z i j).trans ?_
  cases i
  · simp only [via, endpoint, toll, direct, if_true]
    linarith [le_abs_self ((s : ℝ) - t)]
  · simp only [via, endpoint, toll, direct, if_true]
    linarith [neg_le_abs ((s : ℝ) - t)]

lemma direct_triangle (x y z : Added X E) (hxy : direct x y < 1) (hyz : direct y z < 1) :
    direct x z ≤ direct x y + direct y z := by
  obtain ⟨e, s, t, rfl, rfl⟩ := direct_lt_one x y hxy
  obtain ⟨f, t', u, h, rfl⟩ := direct_lt_one (Sum.inr (e, t)) z hyz
  obtain ⟨rfl, rfl⟩ : e = f ∧ t = t' := by simpa using h
  simp only [direct, if_true]
  rw [show (s : ℝ) - u = ((s : ℝ) - t) + ((t : ℝ) - u) by ring]
  exact abs_add_le _ _

lemma edgeDist_triangle (hab : ∀ e, dist (a e) (b e) = 1) (x y z : Added X E) :
    edgeDist a b x z ≤ edgeDist a b x y + edgeDist a b y z := by
  rcases edgeDist_cases a b x y with hxy | ⟨hxy, hxy'⟩ | ⟨i, j, hxy⟩
  · rw [hxy]
    linarith [edgeDist_le_one (a := a) (b := b) x z, edgeDist_nonneg (a := a) (b := b) y z]
  · rcases edgeDist_cases a b y z with hyz | ⟨hyz, hyz'⟩ | ⟨i, j, hyz⟩
    · rw [hyz]
      linarith [edgeDist_le_one (a := a) (b := b) x z, edgeDist_nonneg (a := a) (b := b) x y]
    · rw [hxy, hyz]
      exact (min_le_left _ _).trans (direct_triangle x y z hxy' hyz')
    · rw [hxy, hyz]
      exact edgeDist_le_direct_add_via x y z hxy' i j
  · rcases edgeDist_cases a b y z with hyz | ⟨hyz, hyz'⟩ | ⟨j', k, hyz⟩
    · rw [hyz]
      linarith [edgeDist_le_one (a := a) (b := b) x z, edgeDist_nonneg (a := a) (b := b) x y]
    · rw [edgeDist_comm x z, hxy, hyz, via_comm (a := a) (b := b) x y, direct_comm y z, add_comm]
      exact edgeDist_le_direct_add_via z y x (by simpa only [direct_comm z y] using hyz') j i
    · rw [hxy, hyz]
      exact edgeDist_le_via_add_via hab x y z i j j' k

lemma toll_pos (p : EdgePoint E) (i : Bool) : 0 < toll (Sum.inr p : Added X E) i := by
  cases i
  · exact p.2.property.1
  · exact sub_pos.mpr p.2.property.2

lemma eq_of_edgeDist_eq_zero (x y : Added X E) (h : edgeDist a b x y = 0) : x = y := by
  rcases edgeDist_cases a b x y with hxy | ⟨hxy, hxy'⟩ | ⟨i, j, hxy⟩
  · linarith
  · obtain ⟨e, s, t, rfl, rfl⟩ := direct_lt_one x y hxy'
    have hst : (s : ℝ) = t := by
      simpa [direct, abs_eq_zero, sub_eq_zero] using hxy.symm.trans h
    rw [show s = t from Subtype.ext hst]
  · rw [h] at hxy
    have hx := toll_nonneg x i
    have hy := toll_nonneg y j
    have hd := dist_nonneg (x := endpoint a b x i) (y := endpoint a b y j)
    unfold via at hxy
    have htx : toll x i = 0 := by linarith
    have hty : toll y j = 0 := by linarith
    cases x with
    | inr p => exact False.elim ((toll_pos p i).ne' htx)
    | inl x =>
      cases y with
      | inr p => exact False.elim ((toll_pos p j).ne' hty)
      | inl y => simpa [toll, endpoint, eq_comm] using hxy

noncomputable def addMetric (a b : E → X) (hab : ∀ e, dist (a e) (b e) = 1) :
    MetricSpace (Added X E) where
  dist := edgeDist a b
  dist_self := edgeDist_self
  dist_comm := edgeDist_comm
  dist_triangle := edgeDist_triangle hab
  eq_of_dist_eq_zero := eq_of_edgeDist_eq_zero _ _

lemma old_edgeDist (hbound : ∀ x y : X, dist x y ≤ 1) (x y : X) :
    edgeDist a b (Sum.inl x) (Sum.inl y) = dist x y := by
  simp [edgeDist, detour, direct, via, toll, endpoint, min_eq_right (hbound x y)]

lemma edgeDist_same (hab : ∀ e, dist (a e) (b e) = 1) (e : E)
    (s t : Set.Ioo (0 : ℝ) 1) :
    edgeDist a b (Sum.inr (e, s)) (Sum.inr (e, t)) = |(s : ℝ) - t| := by
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  have hdir : direct (Sum.inr (e, s) : Added X E) (Sum.inr (e, t)) = |(s : ℝ) - t| := by
    simp [direct]
  unfold edgeDist
  rw [hdir, min_eq_left]
  refine le_min (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) (Sum.inr (e, s)) (Sum.inr (e, t))
  rw [hij]
  cases i <;> cases j <;>
    simp only [via, toll, endpoint, dist_self, hab, dist_comm (b e) (a e), add_zero]
  all_goals exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma edgeDist_end_left (hab : ∀ e, dist (a e) (b e) = 1) (e : E)
    (t : Set.Ioo (0 : ℝ) 1) :
    edgeDist a b (Sum.inr (e, t)) (Sum.inl (a e)) = (t : ℝ) := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  refine le_antisymm ?_ ?_
  · simpa [via, endpoint, toll] using
      (edgeDist_le_via (a := a) (b := b) (Sum.inr (e, t)) (Sum.inl (a e)) false false)
  · unfold edgeDist
    refine le_min (by simpa [direct] using h₁.le) (le_min h₁.le ?_)
    obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) (Sum.inr (e, t)) (Sum.inl (a e))
    rw [hij]
    cases i <;> simp only [via, toll, endpoint, dist_self, dist_comm (b e), hab, add_zero]
    · rfl
    · linarith

lemma edgeDist_end_right (hab : ∀ e, dist (a e) (b e) = 1) (e : E)
    (t : Set.Ioo (0 : ℝ) 1) :
    edgeDist a b (Sum.inr (e, t)) (Sum.inl (b e)) = 1 - (t : ℝ) := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  refine le_antisymm ?_ ?_
  · simpa [via, endpoint, toll] using
      (edgeDist_le_via (a := a) (b := b) (Sum.inr (e, t)) (Sum.inl (b e)) true false)
  · unfold edgeDist
    refine le_min (by simp [direct, h₀.le]) (le_min (by linarith) ?_)
    obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) (Sum.inr (e, t)) (Sum.inl (b e))
    rw [hij]
    cases i <;> simp only [via, toll, endpoint, dist_self, hab, add_zero]
    · linarith
    · rfl

def edgeMap (f : X → X) (g : E → E) : Added X E → Added X E
  | Sum.inl x => Sum.inl (f x)
  | Sum.inr p => Sum.inr (g p.1, p.2)

lemma toll_edgeMap (f : X → X) (g : E → E) (x : Added X E) (i : Bool) :
    toll (edgeMap f g x) i = toll x i := by
  cases x <;> cases i <;> rfl

lemma edgeDist_map {f : X → X} {g : E → E} (hf : Isometry f) (hg : Function.Injective g)
    (ha : ∀ e, a (g e) = f (a e)) (hb : ∀ e, b (g e) = f (b e)) (x y : Added X E) :
    edgeDist a b (edgeMap f g x) (edgeMap f g y) = edgeDist a b x y := by
  have hi (z : Added X E) (j : Bool) : endpoint a b (edgeMap f g z) j = f (endpoint a b z j) := by
    cases z <;> cases j <;> simp [edgeMap, endpoint, ha, hb]
  have hv (i j : Bool) : via a b (edgeMap f g x) (edgeMap f g y) i j = via a b x y i j := by
    simp only [via, toll_edgeMap, hi, hf.dist_eq]
  have hd : direct (edgeMap f g x) (edgeMap f g y) = direct x y := by
    cases x <;> cases y <;> simp [direct, edgeMap, hg.eq_iff]
  simp only [edgeDist, detour, hd, hv]

lemma edgeDist_map_displacement {f : X → X} {g : E → E}
    (hf : ∀ x, dist x (f x) = 1) (hg : ∀ e, g e ≠ e)
    (ha : ∀ e, a (g e) = f (a e)) (hb : ∀ e, b (g e) = f (b e)) (x : Added X E) :
    edgeDist a b x (edgeMap f g x) = 1 := by
  unfold edgeDist
  cases x with
  | inl x => simp [edgeMap, direct, detour, via, endpoint, toll, hf]
  | inr p =>
    obtain ⟨e, t⟩ := p
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    have hd : direct (Sum.inr (e, t) : Added X E) (edgeMap f g (Sum.inr (e, t))) = 1 := by
      simp [direct, edgeMap, Ne.symm (hg e)]
    rw [hd]
    suffices 1 ≤ detour a b (Sum.inr (e, t)) (edgeMap f g (Sum.inr (e, t))) by
      simp [min_eq_left this]
    obtain ⟨i, j, hij⟩ := detour_eq_via (a := a) (b := b) (Sum.inr (e, t)) (edgeMap f g (Sum.inr (e, t)))
    rw [hij]
    cases i <;> cases j <;> simp only [via, toll, endpoint, edgeMap, ha, hb, hf]
    all_goals linarith [dist_nonneg (x := a e) (y := f (b e)),
      dist_nonneg (x := b e) (y := f (a e))]

end OMA.Edge188657

namespace OMA.SingleEdge188657

open Edge188657 Segment188657

variable {X : Type*} [MetricSpace X]

abbrev OneAdded (X : Type*) := Added X Unit

abbrev Pos := Set.Ioo (0 : ℝ) 1

def old (x : X) : OneAdded X := Sum.inl x

def fresh {X : Type*} (s : Pos) : OneAdded X := Sum.inr ((), s)

noncomputable abbrev dd (a b : X) := edgeDist (fun _ : Unit => a) (fun _ => b)

def anchor (a b : X) : Bool → X
  | false => a
  | true => b

def side (s : Pos) : Bool → ℝ
  | false => s
  | true => 1 - s

variable {a b : X}

lemma dd_comm (x y : OneAdded X) : dd a b x y = dd a b y x :=
  edgeDist_comm x y

lemma dd_triangle (hab : dist a b = 1) (x y z : OneAdded X) :
    dd a b x z ≤ dd a b x y + dd a b y z :=
  edgeDist_triangle (fun _ => hab) x y z

lemma side_pos (s : Pos) (i : Bool) : 0 < side s i := by
  cases i
  · exact s.property.1
  · exact sub_pos.mpr s.property.2

lemma side_abs (s t : Pos) (i : Bool) : |side s i - side t i| = |(s : ℝ) - t| := by
  cases i
  · rfl
  · unfold side
    rw [show 1 - (s : ℝ) - (1 - (t : ℝ)) = -((s : ℝ) - t) by ring, abs_neg]

lemma dd_old (hbound : ∀ x y : X, dist x y ≤ 1) (x y : X) :
    dd a b (old x) (old y) = dist x y :=
  old_edgeDist hbound x y

lemma dd_new (hab : dist a b = 1) (s t : Pos) :
    dd a b (fresh s) (fresh t) = |(s : ℝ) - t| :=
  edgeDist_same (fun _ => hab) () s t

lemma dd_cost (x : X) (s : Pos) (i : Bool) :
    dd a b (old x) (fresh s) ≤ dist x (anchor a b i) + side s i := by
  cases i
  · simpa [via, endpoint, toll, anchor, side, old, fresh] using
      (edgeDist_le_via (old x) (fresh s) false false (a := fun _ : Unit => a) (b := fun _ => b))
  · simpa [via, endpoint, toll, anchor, side, old, fresh] using
      (edgeDist_le_via (old x) (fresh s) false true (a := fun _ : Unit => a) (b := fun _ => b))

lemma dd_cost_eq {x : X} {s : Pos} (h : dd a b (old x) (fresh s) < 1) :
    ∃ i, dd a b (old x) (fresh s) = dist x (anchor a b i) + side s i := by
  rcases edgeDist_cases (fun _ : Unit => a) (fun _ => b) (old x) (fresh s) with
    h₁ | ⟨_, h₁⟩ | ⟨j,i,h₁⟩
  · linarith
  · simp [old, direct] at h₁
  · use i
    cases i <;> simpa [via, endpoint, toll, anchor, side, old, fresh] using h₁

lemma run_sides_match (hab : dist a b = 1) (A B : X) (s t : Pos) (i j : Bool)
    (h : (dist A (anchor a b i) + side s i) + |(s : ℝ) - t| +
      (dist B (anchor a b j) + side t j) + dist A B < 2) : i = j := by
  have ho : dist (anchor a b i) (anchor a b j) ≤
      dist A (anchor a b i) + dist A B + dist B (anchor a b j) := by
    linarith [dist_triangle (anchor a b i) A (anchor a b j),
      dist_triangle A B (anchor a b j), dist_comm (anchor a b i) A]
  have hst₁ := le_abs_self ((s : ℝ) - t)
  have hst₂ := neg_le_abs ((s : ℝ) - t)
  cases i <;> cases j
  · rfl
  · simp only [anchor, side, hab] at h ho
    linarith
  · simp only [anchor, side, dist_comm b a, hab] at h ho
    linarith
  · rfl

def Quad (d : OneAdded X → OneAdded X → ℝ) (A B C D : OneAdded X) : Prop :=
  d A B + d B C + d C D + d D A < 2 →
    d A C + d B D ≤ max (d A B + d C D) (d A D + d B C)

lemma quad_rot {A B C D : OneAdded X}
    (h : Quad (dd a b) B C D A) : Quad (dd a b) A B C D := by
  intro hp
  have hh := h (by linarith : dd a b B C + dd a b C D + dd a b D A + dd a b A B < 2)
  rw [dd_comm C A, dd_comm B A, dd_comm D A, add_comm (dd a b B D),
    add_comm (dd a b B C), max_comm] at hh
  exact hh

lemma quad_side_lt (hab : dist a b = 1) {A B C D : OneAdded X}
    (h : dd a b A B + dd a b B C + dd a b C D + dd a b D A < 2) :
    dd a b A B < 1 := by
  have h₁ := dd_triangle hab A D B
  have h₂ := dd_triangle hab D C B
  rw [dd_comm A D] at h₁
  rw [dd_comm D C, dd_comm C B] at h₂
  linarith

lemma quad_sides_lt (hab : dist a b = 1) {A B C D : OneAdded X}
    (h : dd a b A B + dd a b B C + dd a b C D + dd a b D A < 2) :
    dd a b A B < 1 ∧ dd a b B C < 1 ∧ dd a b C D < 1 ∧ dd a b D A < 1 :=
  ⟨quad_side_lt hab h,
    quad_side_lt (A := B) (B := C) (C := D) (D := A) hab (by linarith),
    quad_side_lt (A := C) (B := D) (C := A) (D := B) hab (by linarith),
    quad_side_lt (A := D) (B := A) (C := B) (D := C) hab (by linarith)⟩

lemma quad_all_old (hbound : ∀ x y : X, dist x y ≤ 1) (hfour : FourBelowTwo X)
    (A B C D : X) : Quad (dd a b) (old A) (old B) (old C) (old D) := by
  unfold Quad
  simpa only [dd_old hbound] using hfour A B C D

lemma quad_one_new (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (hfour : FourBelowTwo X) (A B C : X) (s : Pos) :
    Quad (dd a b) (old A) (fresh s) (old B) (old C) := by
  intro h
  obtain ⟨i, hi⟩ := dd_cost_eq (quad_sides_lt hab h).1
  obtain ⟨j, hj⟩ := dd_cost_eq (by rw [dd_comm]; exact (quad_sides_lt hab h).2.1)
      (x := B) (s := s) (a := a) (b := b)
  rw [dd_comm (old B) (fresh s)] at hj
  have h' := h
  rw [hi, hj, dd_old hbound, dd_old hbound] at h'
  have hij : i = j := by
    apply run_sides_match hab A B s s
    rw [sub_self, abs_zero]
    linarith [dist_triangle A C B, dist_comm C B, dist_comm C A]
  subst j
  let e := anchor a b i
  have he : 0 < side s i := side_pos _ _
  have hquad := hfour A e B C (by dsimp [e]; linarith [dist_comm (anchor a b i) B])
  have hk := dd_cost (a := a) (b := b) C s i
  rw [dd_comm (old C) (fresh s)] at hk
  rw [hi, hj, dd_old hbound, dd_old hbound, dd_old hbound]
  simp only [e] at hquad
  rw [le_max_iff] at hquad ⊢
  rcases hquad with he₁ | he₂
  · left
    linarith [dist_comm C (anchor a b i)]
  · right
    linarith [dist_comm C (anchor a b i), dist_comm B (anchor a b i)]

lemma quad_two_adj (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (A B : X) (s t : Pos) : Quad (dd a b) (old A) (fresh s) (fresh t) (old B) := by
  intro h
  obtain ⟨i, hi⟩ := dd_cost_eq (quad_sides_lt hab h).1
  obtain ⟨j, hj⟩ := dd_cost_eq (by rw [dd_comm]; exact (quad_sides_lt hab h).2.2.1)
      (x := B) (s := t) (a := a) (b := b)
  rw [dd_comm (old B) (fresh t)] at hj
  have h' := h
  rw [hi, hj, dd_old hbound, dd_new hab] at h'
  have hij : i = j := by
    apply run_sides_match hab A B s t
    linarith [dist_comm A B]
  subst j
  have hA := dd_cost (a := a) (b := b) A t i
  have hB := dd_cost (a := a) (b := b) B s i
  rw [dd_comm (old B) (fresh s)] at hB
  rw [hi, hj]
  exact (show dd a b (old A) (fresh t) + dd a b (fresh s) (old B) ≤ _ by linarith).trans (le_max_left _ _)

lemma quad_two_alt (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (hfour : FourBelowTwo X) (A B : X) (s t : Pos) :
    Quad (dd a b) (old A) (fresh s) (old B) (fresh t) := by
  intro h
  obtain ⟨i, hi⟩ := dd_cost_eq (quad_sides_lt hab h).1
  obtain ⟨j, hj⟩ := dd_cost_eq (by rw [dd_comm]; exact (quad_sides_lt hab h).2.1)
      (x := B) (s := s) (a := a) (b := b)
  obtain ⟨k, hk⟩ := dd_cost_eq (quad_sides_lt hab h).2.2.1
      (x := B) (s := t) (a := a) (b := b)
  obtain ⟨l, hl⟩ := dd_cost_eq (by rw [dd_comm]; exact (quad_sides_lt hab h).2.2.2)
      (x := A) (s := t) (a := a) (b := b)
  rw [dd_comm (old B) (fresh s)] at hj
  rw [dd_comm (old A) (fresh t)] at hl
  have hAB := dd_triangle hab (old A) (fresh t) (old B)
  have hBA := dd_triangle hab (old B) (fresh s) (old A)
  rw [dd_old hbound, dd_comm (old A) (fresh t), dd_comm (fresh t) (old B)] at hAB
  rw [dd_old hbound, dd_comm (old B) (fresh s), dd_comm (fresh s) (old A)] at hBA
  have hij : i = j := by
    apply run_sides_match hab A B s s
    rw [sub_self, abs_zero]
    linarith
  have hkl : k = l := by
    apply run_sides_match hab B A t t
    rw [sub_self, abs_zero]
    linarith
  subst j
  subst l
  let e := anchor a b i
  let f := anchor a b k
  have he := side_pos s i
  have hf := side_pos t k
  have hquad := hfour A e B f (by
    dsimp [e, f]
    linarith [dist_comm (anchor a b i) B, dist_comm (anchor a b k) A])
  have hst : dd a b (fresh s) (fresh t) ≤ side s i + dist e f + side t k := by
    have hcost := edgeDist_le_via (fresh s) (fresh t) i k (a := fun _ : Unit => a) (b := fun _ => b)
    cases i <;> cases k <;> exact hcost
  rw [dd_old hbound, hi, hj, hk, dd_comm (old A) (fresh t), hl]
  simp only [e, f] at *
  rw [le_max_iff] at hquad ⊢
  rcases hquad with hq | hq
  · left
    linarith
  · right
    linarith [dist_comm (anchor a b i) B]

lemma real_four (A B C D : ℝ) :
    |A - C| + |B - D| ≤ max (|A - B| + |C - D|) (|A - D| + |B - C|) := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

lemma quad_three (hab : dist a b = 1) (A : X) (s t u : Pos) :
    Quad (dd a b) (old A) (fresh s) (fresh t) (fresh u) := by
  intro h
  obtain ⟨i, hi⟩ := dd_cost_eq (quad_sides_lt hab h).1
  obtain ⟨j, hj⟩ := dd_cost_eq (by rw [dd_comm]; exact (quad_sides_lt hab h).2.2.2)
      (x := A) (s := u) (a := a) (b := b)
  rw [dd_comm (old A) (fresh u)] at hj
  have h' := h
  rw [hi, hj, dd_new hab, dd_new hab] at h'
  have hs := abs_add_le ((s : ℝ) - t) ((t : ℝ) - u)
  rw [show (s : ℝ) - t + ((t : ℝ) - u) = (s : ℝ) - u by ring] at hs
  have hij : i = j := by
    apply run_sides_match hab A A s u
    rw [dist_self]
    linarith
  subst j
  have hr := real_four 0 (side s i) (side t i) (side u i)
  simp only [zero_sub, abs_neg, abs_of_nonneg (side_pos s i).le,
    abs_of_nonneg (side_pos t i).le, abs_of_nonneg (side_pos u i).le, side_abs] at hr
  rw [hi, dd_comm (old A) (fresh u), hj, dd_new hab, dd_new hab, dd_new hab]
  have hAt := dd_cost (a := a) (b := b) A t i
  rw [le_max_iff] at hr ⊢
  rcases hr with hr | hr
  · left; linarith
  · right; linarith

lemma quad_all_new (hab : dist a b = 1) (r s t u : Pos) :
    Quad (dd a b) (fresh r) (fresh s) (fresh t) (fresh u) := by
  intro _
  simpa only [dd_new hab] using real_four r s t u

lemma attach_four (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (hfour : FourBelowTwo X) :
    @FourBelowTwo (OneAdded X) (addMetric (fun _ : Unit => a) (fun _ => b) (fun _ => hab)) := by
  intro A B C D
  change Quad (dd a b) A B C D
  rcases A with A | ⟨⟨⟩, A⟩ <;> rcases B with B | ⟨⟨⟩, B⟩ <;>
    rcases C with C | ⟨⟨⟩, C⟩ <;> rcases D with D | ⟨⟨⟩, D⟩
  · exact quad_all_old hbound hfour A B C D
  · exact quad_rot (quad_rot (quad_one_new hab hbound hfour C A B D))
  · exact quad_rot (quad_one_new hab hbound hfour B D A C)
  · exact quad_rot (quad_two_adj hab hbound B A C D)
  · exact quad_one_new hab hbound hfour A C D B
  · exact quad_two_alt hab hbound hfour A C B D
  · exact quad_two_adj hab hbound A D B C
  · exact quad_three hab A B C D
  · exact quad_rot (quad_rot (quad_rot (quad_one_new hab hbound hfour D B C A)))
  · exact quad_rot (quad_rot (quad_two_adj hab hbound C B D A))
  · exact quad_rot (quad_two_alt hab hbound hfour B D C A)
  · exact quad_rot (quad_three hab B C D A)
  · exact quad_rot (quad_rot (quad_rot (quad_two_adj hab hbound D C A B)))
  · exact quad_rot (quad_rot (quad_three hab C D A B))
  · exact quad_rot (quad_rot (quad_rot (quad_three hab D A B C)))
  · exact quad_all_new hab A B C D

end OMA.SingleEdge188657

namespace OMA.SingleEdge188657

open Edge188657 Segment188657

variable {X : Type*} [MetricSpace X] {a b : X}

def Missing (a b : X) : Prop :=
  ∀ p : X, Between a p b → 0 < dist a p → 0 < dist p b → False

lemma missing_comm (h : Missing a b) : Missing b a := by
  intro p hp hbp hpa
  apply h p (between_symm hp)
  · rwa [dist_comm]
  · rwa [dist_comm]

lemma old_pair_new (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    {x y : X} {s : Pos} {t : ℝ}
    (h₁ : dd a b (old x) (fresh s) = t)
    (h₂ : dd a b (fresh s) (old y) = dd a b (old x) (old y) - t)
    (ht : 0 < t) (ht' : t < dd a b (old x) (old y)) :
    (x = a ∧ y = b ∧ t = s) ∨ (x = b ∧ y = a ∧ t = 1 - (s : ℝ)) := by
  rw [dd_old hbound] at h₂ ht'
  obtain ⟨i, hi⟩ := dd_cost_eq (x := x) (s := s) (a := a) (b := b) (by
    rw [h₁]; exact ht'.trans_le (hbound x y))
  obtain ⟨j, hj⟩ := dd_cost_eq (x := y) (s := s) (a := a) (b := b) (by
    rw [dd_comm, h₂]; linarith [hbound x y])
  rw [dd_comm (old y) (fresh s)] at hj
  rw [h₁] at hi
  rw [h₂] at hj
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  cases i <;> cases j <;> simp only [anchor, side] at hi hj
  · linarith [dist_triangle x a y, dist_comm a y]
  · obtain ⟨hx, hy⟩ : dist x a = 0 ∧ dist y b = 0 := by
      constructor <;> linarith [hbound x y, dist_nonneg (x := x) (y := a),
        dist_nonneg (x := y) (y := b)]
    exact Or.inl ⟨dist_eq_zero.mp hx, dist_eq_zero.mp hy, by linarith⟩
  · obtain ⟨hx, hy⟩ : dist x b = 0 ∧ dist y a = 0 := by
      constructor <;> linarith [hbound x y, dist_nonneg (x := x) (y := b),
        dist_nonneg (x := y) (y := a)]
    exact Or.inr ⟨dist_eq_zero.mp hx, dist_eq_zero.mp hy, by linarith⟩
  · linarith [dist_triangle x b y, dist_comm b y]

def Route (a b x : X) (s : Pos) (t : ℝ) (z : OneAdded X) (i : Bool) : Prop :=
  dist x (anchor a b i) + side s i = 1 ∧
    match z with
    | Sum.inl p => AtDist x (anchor a b i) t p
    | Sum.inr p => dist x (anchor a b i) + side p.2 i = t

lemma route_of_mid (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    {x : X} {s : Pos} {t : ℝ} {z : OneAdded X}
    (hxs : dd a b (old x) (fresh s) = 1)
    (h₁ : dd a b (old x) z = t)
    (h₂ : dd a b z (fresh s) = 1 - t)
    (ht : 0 < t) (ht' : t < 1) :
    ∃ i, Route a b x s t z i := by
  rcases z with p | ⟨⟨⟩, r⟩
  · change dd a b (old x) (old p) = t at h₁
    change dd a b (old p) (fresh s) = 1 - t at h₂
    rw [dd_old hbound] at h₁
    obtain ⟨i, hi⟩ := dd_cost_eq (a := a) (b := b) (x := p) (s := s) (by rw [h₂]; linarith)
    rw [h₂] at hi
    have hcost := dd_cost (a := a) (b := b) x s i
    rw [hxs] at hcost
    have he := dist_triangle x p (anchor a b i)
    have hr : dist x (anchor a b i) + side s i = 1 := by linarith
    exact ⟨i, hr, h₁, by linarith⟩
  · change dd a b (old x) (fresh r) = t at h₁
    change dd a b (fresh r) (fresh s) = 1 - t at h₂
    obtain ⟨i, hi⟩ := dd_cost_eq (a := a) (b := b) (x := x) (s := r) (by rwa [h₁])
    rw [h₁] at hi
    rw [dd_new hab, ← side_abs r s i] at h₂
    have hcost := dd_cost (a := a) (b := b) x s i
    rw [hxs] at hcost
    have hr : dist x (anchor a b i) + side s i = 1 := by
      linarith [neg_le_abs (side r i - side s i)]
    exact ⟨i, hr, hi.symm⟩

lemma two_routes_same (hab : dist a b = 1) (hmiss : Missing a b)
    {x : X} {s : Pos} {i j : Bool}
    (h₁ : dist x (anchor a b i) + side s i = 1)
    (h₂ : dist x (anchor a b j) + side s j = 1) : i = j := by
  have no_dual (ha : dist x a + (s : ℝ) = 1) (hb : dist x b + (1 - (s : ℝ)) = 1) : False := by
    apply hmiss x
    · unfold Between
      linarith [dist_comm a x]
    · linarith [s.property.2, dist_comm a x]
    · linarith [s.property.1]
  cases i <;> cases j
  · rfl
  · exact False.elim (no_dual h₁ h₂)
  · exact False.elim (no_dual h₂ h₁)
  · rfl

lemma fixed_route_unique (hfour : FourBelowTwo X) {x : X} {s : Pos} {t : ℝ}
    {z w : OneAdded X} {i : Bool} (hz : Route a b x s t z i) (hw : Route a b x s t w i) :
    z = w := by
  have hanch : dist x (anchor a b i) < 1 := by linarith [hz.1, side_pos s i]
  rcases z with z | ⟨⟨⟩, z⟩ <;> rcases w with w | ⟨⟨⟩, w⟩
  · exact congrArg Sum.inl (short_unique hfour hanch hz.2 hw.2)
  · have h₁ : dist z (anchor a b i) = dist x (anchor a b i) - t := hz.2.2
    have h₂ : dist x (anchor a b i) + side w i = t := hw.2
    linarith [side_pos w i, dist_nonneg (x := z) (y := anchor a b i)]
  · have h₁ : dist w (anchor a b i) = dist x (anchor a b i) - t := hw.2.2
    have h₂ : dist x (anchor a b i) + side z i = t := hz.2
    linarith [side_pos z i, dist_nonneg (x := w) (y := anchor a b i)]
  · have h₁ : dist x (anchor a b i) + side z i = t := hz.2
    have h₂ : dist x (anchor a b i) + side w i = t := hw.2
    have he : z = w := by
      apply Subtype.ext
      change (z : ℝ) = w
      cases i <;> simp only [side] at h₁ h₂ <;> linarith
    rw [he]

lemma attach_unique (hab : dist a b = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (hfour : FourBelowTwo X) (hu : UniquePoints X) (hmiss : Missing a b) :
    @UniquePoints (OneAdded X) (addMetric (fun _ : Unit => a) (fun _ => b) (fun _ => hab)) := by
  letI : MetricSpace (OneAdded X) := addMetric (fun _ : Unit => a) (fun _ => b) (fun _ => hab)
  have hf : FourBelowTwo (OneAdded X) := attach_four hab hbound hfour
  have hi : Isometry (old : X → OneAdded X) :=
    Isometry.of_dist_eq (dd_old (a := a) (b := b) hbound)
  have holdnew : ∀ (x : X) (s : Pos) (r : ℝ) (p q : OneAdded X),
      AtDist (old x) (fresh s) r p → AtDist (old x) (fresh s) r q →
      dd a b (old x) (fresh s) = 1 → 0 < r → r < 1 → p = q := by
    intro x s r p q hp hq hd hr hr'
    obtain ⟨i, hi⟩ := route_of_mid hab hbound hd hp.1 (by rw [← hd]; exact hp.2) hr hr'
    obtain ⟨j, hj⟩ := route_of_mid hab hbound hd hq.1 (by rw [← hd]; exact hq.2) hr hr'
    have he := two_routes_same hab hmiss hi.1 hj.1
    subst j
    exact fixed_route_unique hfour hi hj
  intro x y t p q hp hq
  by_cases h0 : t = 0
  · subst t
    exact (atDist_zero hp).symm.trans (atDist_zero hq)
  by_cases h1 : t = dist x y
  · subst t
    exact (atDist_end hp).trans (atDist_end hq).symm
  have ht : 0 < t := lt_of_le_of_ne (hp.1 ▸ dist_nonneg) (Ne.symm h0)
  have ht' : t < dist x y := lt_of_le_of_ne (by linarith [hp.2, dist_nonneg (x := p) (y := y)]) h1
  by_cases hxy : dist x y < 1
  · exact short_unique hf hxy hp hq
  have hD : dist x y = 1 := le_antisymm (edgeDist_le_one x y) (not_lt.mp hxy)
  rcases x with x | ⟨⟨⟩, x⟩ <;> rcases y with y | ⟨⟨⟩, y⟩
  · change dd a b (old x) (old y) = 1 at hD
    have t_lt : t < dd a b (old x) (old y) := ht'
    have hpold (r : X) (hr : AtDist (old x) (old y) t (old r))
        (s : Pos) (hs : AtDist (old x) (old y) t (fresh s)) : False := by
      have hro := atDist_unmap hi hr
      have hcase := old_pair_new hab hbound hs.1 hs.2 ht t_lt
      have hxy₁ : dist x y = 1 := (dd_old hbound x y).symm.trans hD
      rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · apply hmiss r (between_of_atDist hro)
        · rwa [hro.1]
        · rw [hro.2]; linarith
      · apply missing_comm hmiss r (between_of_atDist hro)
        · rwa [hro.1]
        · rw [hro.2]; linarith
    rcases p with p | ⟨⟨⟩, p⟩ <;> rcases q with q | ⟨⟨⟩, q⟩
    · exact congrArg old (hu x y t p q (atDist_unmap hi hp) (atDist_unmap hi hq))
    · exact False.elim (hpold p hp q hq)
    · exact False.elim (hpold q hq p hp)
    · have hh := old_pair_new hab hbound hp.1 hp.2 ht t_lt
      have hh' := old_pair_new hab hbound hq.1 hq.2 ht t_lt
      have he : a ≠ b := by intro h; simp [h] at hab
      suffices hh : p = q by rw [hh]
      apply Subtype.ext
      change (p : ℝ) = q
      rcases hh with ⟨hx, hy, hp'⟩ | ⟨hx, hy, hp'⟩ <;>
        rcases hh' with ⟨hx', hy', hq'⟩ | ⟨hx', hy', hq'⟩
      · linarith
      · exact False.elim (he (hx.symm.trans hx'))
      · exact False.elim (he (hx'.symm.trans hx))
      · linarith
  · exact holdnew x y t p q hp hq hD ht (ht'.trans_eq hD)
  · have hD' : dd a b (old y) (fresh x) = 1 := by
      rw [dd_comm]; exact hD
    change t < dist (fresh x) (old y) at ht'
    exact holdnew y x _ p q (atDist_comm hp) (atDist_comm hq) hD' (by linarith)
      (by linarith [show dist (fresh x) (old y) = 1 from hD])
  · have habs : |(x : ℝ) - y| < 1 := abs_lt.mpr
      ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2, y.property.1]⟩
    exact False.elim ((ne_of_lt habs) ((dd_new hab x y).symm.trans hD))

end OMA.SingleEdge188657

namespace OMA.Batch188657

open Edge188657 Segment188657 SingleEdge188657

variable {X E F : Type*} [MetricSpace X] [DecidableEq E] [DecidableEq F]
variable (a b : E → X)

def relabel (g : F → E) : Added X F → Added X E
  | Sum.inl x => Sum.inl x
  | Sum.inr p => Sum.inr (g p.1, p.2)

lemma relabel_dist {g : F → E} (hg : Function.Injective g) (x y : Added X F) :
    edgeDist a b (relabel g x) (relabel g y) = edgeDist (a ∘ g) (b ∘ g) x y := by
  have hv (i j : Bool) : via a b (relabel g x) (relabel g y) i j = via (a ∘ g) (b ∘ g) x y i j := by
    cases x <;> cases y <;> cases i <;> cases j <;> rfl
  have hd : direct (relabel g x) (relabel g y) = direct x y := by
    cases x <;> cases y <;> simp [relabel, direct, hg.eq_iff]
  simp only [edgeDist, detour, hv, hd]

lemma old_new_formula (x : X) (e : E) (t : Pos) :
    edgeDist a b (Sum.inl x) (Sum.inr (e, t)) =
      min 1 (min (dist x (a e) + (t : ℝ)) (dist x (b e) + (1 - (t : ℝ)))) := by
  simp [edgeDist, direct, detour, via, endpoint, toll]

lemma new_other_formula (e f : E) (hef : e ≠ f) (s t : Pos) :
    edgeDist a b (Sum.inr (e,s)) (Sum.inr (f,t)) =
      min 1 (min (edgeDist a b (Sum.inr (e,s)) (Sum.inl (a f)) + (t : ℝ))
        (edgeDist a b (Sum.inr (e,s)) (Sum.inl (b f)) + (1 - (t : ℝ)))) := by
  have hminadd (u v : ℝ) (hv : 0 ≤ v) : min 1 (min 1 u + v) = min 1 (u + v) := by
    by_cases hu : u ≤ 1
    · rw [min_eq_right hu]
    · have h₁ : 1 ≤ u := le_of_not_ge hu
      rw [min_eq_left h₁, min_eq_left (by linarith : (1 : ℝ) ≤ 1 + v),
        min_eq_left (by linarith : (1 : ℝ) ≤ u + v)]
  have hsplit (u v : ℝ) : min 1 (min u v) = min (min 1 u) (min 1 v) := by
    apply le_antisymm
    · exact le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _))
        (le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
  rw [edgeDist_comm (Sum.inr (e,s)) (Sum.inl (a f)), old_new_formula,
    edgeDist_comm (Sum.inr (e,s)) (Sum.inl (b f)), old_new_formula, hsplit,
    hminadd _ _ t.property.1.le, hminadd _ _ (sub_nonneg.mpr t.property.2.le), ← hsplit]
  have hclip (v : ℝ) : min 1 (min 1 v) = min 1 v := by rw [← min_assoc, min_self]
  simp only [edgeDist, direct, if_neg hef, hclip, detour, via, endpoint, toll,
    ← min_add_add_right, dist_comm (a f), dist_comm (b f)]
  congr 1
  ac_rfl

lemma old_missing (hab : ∀ e, dist (a e) (b e) = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    {x y : X} (hmiss : Missing x y)
    (hends : ∀ e, ¬ (x = a e ∧ y = b e) ∧ ¬ (x = b e ∧ y = a e)) :
    @Missing (Added X E) (addMetric a b hab) (Sum.inl x) (Sum.inl y) := by
  letI : MetricSpace (Added X E) := addMetric a b hab
  intro z h hp hq
  have hi : Isometry (Sum.inl : X → Added X E) :=
    Isometry.of_dist_eq (old_edgeDist (a := a) (b := b) hbound)
  rcases z with z | ⟨e,s⟩
  · apply hmiss z
    · simpa only [Between, hi.dist_eq] using h
    · simpa only [hi.dist_eq] using hp
    · simpa only [hi.dist_eq] using hq
  · have hmap (u v : OneAdded X) :
        edgeDist a b (relabel (fun _ : Unit => e) u) (relabel (fun _ : Unit => e) v) =
          dd (a e) (b e) u v :=
      relabel_dist a b (fun _ _ _ => Subsingleton.elim _ _) u v
    change edgeDist a b (relabel (fun _ : Unit => e) (old x))
        (relabel (fun _ : Unit => e) (fresh s)) +
      edgeDist a b (relabel (fun _ : Unit => e) (fresh s))
        (relabel (fun _ : Unit => e) (old y)) =
      edgeDist a b (relabel (fun _ : Unit => e) (old x))
        (relabel (fun _ : Unit => e) (old y)) at h
    change 0 < edgeDist a b (relabel (fun _ : Unit => e) (old x))
      (relabel (fun _ : Unit => e) (fresh s)) at hp
    change 0 < edgeDist a b (relabel (fun _ : Unit => e) (fresh s))
      (relabel (fun _ : Unit => e) (old y)) at hq
    rw [hmap, hmap, hmap] at h
    rw [hmap] at hp hq
    have hc := old_pair_new (a := a e) (b := b e) (hab e) hbound rfl
      (by linarith only [h]) hp (by linarith only [h, hq])
    rcases hc with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
    · exact (hends e).1 ⟨h₁,h₂⟩
    · exact (hends e).2 ⟨h₁,h₂⟩

lemma four_transport {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    (h : FourBelowTwo Y) : FourBelowTwo X := by
  intro x y z w hper
  simpa only [hf.dist_eq] using h (f x) (f y) (f z) (f w) (by simpa only [hf.dist_eq] using hper)

lemma unique_transport {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    (h : UniquePoints Y) : UniquePoints X := by
  intro x y t p q hp hq
  exact hf.injective (h (f x) (f y) t (f p) (f q) (atDist_map hf hp) (atDist_map hf hq))

lemma four_surjection {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    (hs : Function.Surjective f) (h : FourBelowTwo X) : FourBelowTwo Y := by
  intro x y z w hper
  obtain ⟨x,rfl⟩ := hs x
  obtain ⟨y,rfl⟩ := hs y
  obtain ⟨z,rfl⟩ := hs z
  obtain ⟨w,rfl⟩ := hs w
  simpa only [hf.dist_eq] using h x y z w (by simpa only [hf.dist_eq] using hper)

lemma unique_surjection {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    (hs : Function.Surjective f) (h : UniquePoints X) : UniquePoints Y := by
  intro x y t p q hp hq
  obtain ⟨x,rfl⟩ := hs x
  obtain ⟨y,rfl⟩ := hs y
  obtain ⟨p,rfl⟩ := hs p
  obtain ⟨q,rfl⟩ := hs q
  exact congrArg f (h x y t p q (atDist_unmap hf hp) (atDist_unmap hf hq))

variable {a b}

lemma attach_four_unique_batch (hab : ∀ e, dist (a e) (b e) = 1)
    (hbound : ∀ x y : X, dist x y ≤ 1) (hfour : FourBelowTwo X)
    (hu : UniquePoints X) (hm : ∀ e, Missing (a e) (b e))
    (hne : ∀ e f, e ≠ f → ¬ (a e = a f ∧ b e = b f) ∧ ¬ (a e = b f ∧ b e = a f)) :
    @FourBelowTwo (Added X E) (addMetric a b hab) ∧
      @UniquePoints (Added X E) (addMetric a b hab) := by
  classical
  have hin : ∀ s : Finset E,
      @FourBelowTwo (Added X ↥s)
        (addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun (e : ↥s) => hab e)) ∧
      @UniquePoints (Added X ↥s)
        (addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun (e : ↥s) => hab e)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      letI : MetricSpace (Added X (∅ : Finset E)) :=
        addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun e => hab e)
      have hI : Isometry (Sum.inl : X → Added X (∅ : Finset E)) :=
        Isometry.of_dist_eq (old_edgeDist (a := a ∘ Subtype.val) (b := b ∘ Subtype.val) hbound)
      have hS : Function.Surjective (Sum.inl : X → Added X (∅ : Finset E)) := by
        rintro (x | ⟨e,_⟩)
        · exact ⟨x,rfl⟩
        · exact False.elim (Finset.notMem_empty _ e.property)
      exact ⟨four_surjection hI hS hfour, unique_surjection hI hS hu⟩
    | @insert e s he ih =>
      let es : (insert e s : Finset E) := ⟨e, Finset.mem_insert_self e s⟩
      let g : s → (insert e s : Finset E) :=
        fun v => ⟨v, Finset.mem_insert_of_mem v.property⟩
      have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun q : (insert e s : Finset E) => q.val) h)
      letI : MetricSpace (Added X s) :=
        addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun e => hab e)
      letI : MetricSpace (Added X (insert e s : Finset E)) :=
        addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun e => hab e)
      let ae : Added X s := Sum.inl (a e)
      let be : Added X s := Sum.inl (b e)
      have hA : dist ae be = 1 := (old_edgeDist (a := a ∘ Subtype.val)
        (b := b ∘ Subtype.val) hbound _ _).trans (hab e)
      have hMb : ∀ x y : Added X s, dist x y ≤ 1 := edgeDist_le_one
      have hM : Missing ae be := old_missing (a ∘ Subtype.val) (b ∘ Subtype.val)
        (fun (v : ↥s) => hab v.val) hbound (hm e) (fun v => hne e v (by
          intro h
          apply he
          rw [h]
          exact v.property))
      letI : MetricSpace (OneAdded (Added X s)) :=
        addMetric (fun _ : Unit => ae) (fun _ => be) (fun _ => hA)
      let J : OneAdded (Added X s) → Added X (insert e s : Finset E) :=
        fun p => match p with
          | Sum.inl q => relabel g q
          | Sum.inr q => Sum.inr (es, q.2)
      have hJ : Isometry J := by
        refine Isometry.of_dist_eq fun p q => ?_
        have mixed (u : Added X s) (t : Pos) : dist (J (old u)) (J (fresh t)) =
            dist (old u) (fresh t) := by
          change edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) (relabel g u) (Sum.inr (es,t)) =
            dd ae be (old u) (fresh t)
          have hₐ (x : X) : edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val)
              (relabel g u) (Sum.inl x) =
            edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) u (Sum.inl x) :=
            relabel_dist (a ∘ Subtype.val) (b ∘ Subtype.val) hg u (Sum.inl x)
          rw [show dd ae be (old u) (fresh t) = min 1
              (min (dist u ae + (t : ℝ)) (dist u be + (1 - (t : ℝ)))) from
            old_new_formula _ _ _ () t]
          rcases u with x | ⟨v,r⟩
          · rw [show relabel g (Sum.inl x) = Sum.inl x from rfl, old_new_formula]
            change min 1 (min (dist x (a e) + (t : ℝ)) (dist x (b e) + (1 - (t : ℝ)))) = _
            change _ = min 1 (min (edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) (Sum.inl x) (Sum.inl (a e)) + (t : ℝ))
              (edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) (Sum.inl x) (Sum.inl (b e)) + (1 - (t : ℝ))))
            rw [old_edgeDist hbound, old_edgeDist hbound]
          · have hgs : g v ≠ es := by
              intro h
              have h' : v.val = e := congrArg (fun q : (insert e s : Finset E) => q.val) h
              have hv := v.property
              exact he (h' ▸ hv)
            rw [show relabel g (Sum.inr (v,r)) = Sum.inr (g v,r) from rfl]
            rw [new_other_formula _ _ _ _ hgs, ← show relabel g (Sum.inr (v,r)) = Sum.inr (g v,r) from rfl,
              show (a ∘ Subtype.val) es = a e from rfl, show (b ∘ Subtype.val) es = b e from rfl,
              hₐ (a e), hₐ (b e)]
            rfl
        rcases p with p | ⟨⟨⟩,p⟩ <;> rcases q with q | ⟨⟨⟩,q⟩
        · change edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) (relabel g p) (relabel g q) =
            dd ae be (old p) (old q)
          rw [dd_old hMb]
          exact relabel_dist (a ∘ Subtype.val) (b ∘ Subtype.val) hg p q
        · exact mixed p q
        · rw [dist_comm, dist_comm (Sum.inr _)]
          exact mixed q p
        · change edgeDist (a ∘ Subtype.val) (b ∘ Subtype.val) (Sum.inr (es,p)) (Sum.inr (es,q)) =
            dd ae be (fresh p) (fresh q)
          exact (edgeDist_same (a := a ∘ Subtype.val) (b := b ∘ Subtype.val)
            (fun (v : (insert e s : Finset E)) => hab v.val) es p q).trans (dd_new hA p q).symm
      have hJS : Function.Surjective J := by
        rintro (x | ⟨v,t⟩)
        · exact ⟨old (Sum.inl x),rfl⟩
        · obtain ⟨v,hv⟩ := v
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact ⟨fresh t,rfl⟩
          · exact ⟨old (Sum.inr (⟨v,hvs⟩,t)),rfl⟩
      exact ⟨four_surjection hJ hJS (attach_four hA hMb ih.1),
        unique_surjection hJ hJS (attach_unique hA hMb ih.1 ih.2 hM)⟩
  letI : MetricSpace (Added X E) := addMetric a b hab
  have liftPts (x y z w : Added X E) :
      ∃ (s : Finset E) (x' y' z' w' : Added X s),
        relabel Subtype.val x' = x ∧ relabel Subtype.val y' = y ∧
          relabel Subtype.val z' = z ∧ relabel Subtype.val w' = w := by
    let labels : Added X E → Finset E := fun q => match q with
      | Sum.inl _ => ∅
      | Sum.inr p => {p.1}
    let s := labels x ∪ labels y ∪ labels z ∪ labels w
    have liftOne (q : Added X E) (h : labels q ⊆ s) : ∃ q' : Added X s, relabel Subtype.val q' = q := by
      rcases q with q | ⟨e,r⟩
      · exact ⟨Sum.inl q,rfl⟩
      · exact ⟨Sum.inr (⟨e,h (Finset.mem_singleton_self e)⟩,r),rfl⟩
    obtain ⟨x', hx⟩ := liftOne x (by intro a ha; simp [s,ha])
    obtain ⟨y', hy⟩ := liftOne y (by intro a ha; simp [s,ha])
    obtain ⟨z', hz⟩ := liftOne z (by intro a ha; simp [s,ha])
    obtain ⟨w', hw⟩ := liftOne w (by intro a ha; simp [s,ha])
    exact ⟨s,x',y',z',w',hx,hy,hz,hw⟩
  constructor
  · intro x y z w h
    obtain ⟨s,x',y',z',w',rfl,rfl,rfl,rfl⟩ := liftPts x y z w
    letI : MetricSpace (Added X s) :=
      addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun e => hab e)
    have hi' : Isometry (relabel Subtype.val : Added X s → Added X E) :=
      Isometry.of_dist_eq (relabel_dist a b Subtype.val_injective)
    simpa only [hi'.dist_eq] using (hin s).1 x' y' z' w' (by simpa only [hi'.dist_eq] using h)
  · intro x y t z w hz hw
    obtain ⟨s,x',y',z',w',rfl,rfl,rfl,rfl⟩ := liftPts x y z w
    letI : MetricSpace (Added X s) :=
      addMetric (a ∘ Subtype.val) (b ∘ Subtype.val) (fun e => hab e)
    have hi' : Isometry (relabel Subtype.val : Added X s → Added X E) :=
      Isometry.of_dist_eq (relabel_dist a b Subtype.val_injective)
    exact congrArg (relabel Subtype.val) ((hin s).2 x' y' t z' w'
      (atDist_unmap hi' hz) (atDist_unmap hi' hw))

end OMA.Batch188657

namespace OMA.Fill188657

open Segment188657 Edge188657 SingleEdge188657

variable {X E : Type*} [MetricSpace X] [DecidableEq E] {a b : E → X}

def HasPoints {X : Type*} [MetricSpace X] (x y : X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ dist x y → ∃ p, AtDist x y t p

lemma hasPoints_map {Y : Type*} [MetricSpace Y] {i : X → Y} (hi : Isometry i)
    {x y : X} (h : HasPoints x y) : HasPoints (i x) (i y) := by
  intro t ht htd
  obtain ⟨p,hp⟩ := h t ht (by simpa only [hi.dist_eq] using htd)
  exact ⟨i p, atDist_map hi hp⟩

lemma hasPoints_symm {x y : X} (h : HasPoints x y) : HasPoints y x := by
  intro t ht htd
  rw [dist_comm y x] at htd
  obtain ⟨p,hp⟩ := h (dist x y - t) (by linarith) (by linarith)
  exact ⟨p, by convert atDist_comm hp using 2; ring⟩

lemma hasPoints_concat {x y z : X} (h : Between x y z)
    (h₁ : HasPoints x y) (h₂ : HasPoints y z) : HasPoints x z := by
  intro t ht htd
  unfold Between at h
  by_cases hy : t ≤ dist x y
  · obtain ⟨p,hp₁,hp₂⟩ := h₁ t ht hy
    exact ⟨p,hp₁,by linarith [dist_triangle p y z, dist_triangle x p z]⟩
  · obtain ⟨p,hp₁,hp₂⟩ := h₂ (t - dist x y) (by linarith) (by linarith)
    exact ⟨p,by linarith [dist_triangle x y p, dist_triangle x p z],by linarith⟩

lemma hasPoints_chain {x y z w : X}
    (h : dist x w = dist x y + dist y z + dist z w)
    (h₁ : HasPoints x y) (h₂ : HasPoints y z) (h₃ : HasPoints z w) :
    HasPoints x w := by
  have hxy : Between x y z := by
    unfold Between
    linarith [dist_triangle x y z, dist_triangle x z w]
  have hzw : Between x z w := by unfold Between at *; linarith
  exact hasPoints_concat hzw (hasPoints_concat hxy h₁ h₂) h₃

lemma hasPoints_self (x : X) : HasPoints x x := by
  intro t ht hu
  have he : t = 0 := by simpa using le_antisymm (by simpa using hu) ht
  subst t
  exact ⟨x, by simp [AtDist]⟩

lemma hasPoints_interval (s t : Set.Icc (0 : ℝ) 1) : HasPoints s t := by
  suffices point : ∀ {s t : Set.Icc (0 : ℝ) 1}, (s : ℝ) ≤ t → HasPoints s t by
    rcases le_total (s : ℝ) t with h | h
    · exact point h
    · exact hasPoints_symm (point h)
  intro s t hst r hr hrd
  change r ≤ |(s : ℝ) - t| at hrd
  rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hrd
  let p : Set.Icc (0 : ℝ) 1 := ⟨(s : ℝ) + r, by
    constructor <;> linarith [s.property.1, t.property.2]⟩
  refine ⟨p, ?_⟩
  change |(s : ℝ) - ((s : ℝ) + r)| = r ∧
    |(s : ℝ) + r - t| = |(s : ℝ) - t| - r
  rw [abs_of_nonpos (by linarith : (s : ℝ) - ((s : ℝ) + r) ≤ 0),
    abs_of_nonpos (by linarith : (s : ℝ) + r - t ≤ 0),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  constructor <;> ring

noncomputable def edgeParam (a b : E → X) (e : E) (s : Set.Icc (0 : ℝ) 1) : Added X E :=
  if h₀ : (s : ℝ) = 0 then Sum.inl (a e)
  else if h₁ : (s : ℝ) = 1 then Sum.inl (b e)
  else Sum.inr (e, ⟨s, lt_of_le_of_ne s.property.1 (Ne.symm h₀),
    lt_of_le_of_ne s.property.2 h₁⟩)

lemma edgeParam_dist (hab : ∀ e, dist (a e) (b e) = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (e : E) (s t : Set.Icc (0 : ℝ) 1) :
    edgeDist a b (edgeParam a b e s) (edgeParam a b e t) = |(s : ℝ) - t| := by
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  unfold edgeParam
  split_ifs
  · rw [edgeDist_self]
    simp_all
  · rw [old_edgeDist hbound]
    norm_num [*]
  · rw [edgeDist_comm (Sum.inl _) (Sum.inr _), edgeDist_end_left hab]
    simp_all [abs_of_nonneg ht₀]
  · rw [old_edgeDist hbound, dist_comm, hab]
    norm_num [*]
  · rw [edgeDist_self]
    simp_all
  · rw [edgeDist_comm (Sum.inl _) (Sum.inr _), edgeDist_end_right hab]
    simp_all [abs_of_nonneg (sub_nonneg.mpr ht₁)]
  · rw [edgeDist_end_left hab]
    simp_all [abs_of_nonneg hs₀]
  · rw [edgeDist_end_right hab]
    simp_all [abs_of_nonpos (sub_nonpos.mpr hs₁)]
  · exact edgeDist_same hab e _ _

lemma edgeParam_isometry (hab : ∀ e, dist (a e) (b e) = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (e : E) :
    @Isometry _ (Added X E) inferInstance (addMetric a b hab).toPseudoEMetricSpace (edgeParam a b e) := by
  letI : MetricSpace (Added X E) := addMetric a b hab
  exact Isometry.of_dist_eq (edgeParam_dist hab hbound e)

lemma edgeParam_fresh (e : E) (t : Pos) :
    edgeParam a b e ⟨t,t.property.1.le,t.property.2.le⟩ = Sum.inr (e,t) := by
  simp [edgeParam, (ne_of_gt t.property.1), (ne_of_lt t.property.2)]

lemma endpoint_points (hab : ∀ e, dist (a e) (b e) = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (x : Added X E) (i : Bool) :
    letI : MetricSpace (Added X E) := addMetric a b hab
    HasPoints x (Sum.inl (endpoint a b x i)) ∧
      dist x (Sum.inl (endpoint a b x i)) = toll x i := by
  letI : MetricSpace (Added X E) := addMetric a b hab
  rcases x with x | ⟨e,t⟩
  · exact ⟨hasPoints_self (Sum.inl x), dist_self _⟩
  · have hi : Isometry (edgeParam a b e) := edgeParam_isometry hab hbound e
    let r : Set.Icc (0 : ℝ) 1 := ⟨t,t.property.1.le,t.property.2.le⟩
    have hR : edgeParam a b e r = Sum.inr (e,t) := edgeParam_fresh e t
    cases i
    · have h := hasPoints_map hi (hasPoints_interval r ⟨0, le_rfl, zero_le_one⟩)
      constructor
      · rw [hR] at h
        have h0 : edgeParam a b e ⟨0, le_rfl, zero_le_one⟩ = Sum.inl (a e) := by simp [edgeParam]
        rw [h0] at h
        exact h
      · exact edgeDist_end_left hab e t
    · have h := hasPoints_map hi (hasPoints_interval r ⟨1, zero_le_one, le_rfl⟩)
      constructor
      · rw [hR] at h
        have h1 : edgeParam a b e ⟨1, zero_le_one, le_rfl⟩ = Sum.inl (b e) := by simp [edgeParam]
        rw [h1] at h
        exact h
      · exact edgeDist_end_right hab e t

lemma short_batch (hab : ∀ e, dist (a e) (b e) = 1) (hbound : ∀ x y : X, dist x y ≤ 1)
    (hs : ShortPoints X) :
    @ShortPoints (Added X E) (addMetric a b hab) := by
  letI : MetricSpace (Added X E) := addMetric a b hab
  have hi : Isometry (Sum.inl : X → Added X E) :=
    Isometry.of_dist_eq (old_edgeDist (a := a) (b := b) hbound)
  intro x y hxy
  change HasPoints x y
  rcases edgeDist_cases a b x y with he | ⟨he,hl⟩ | ⟨i,j,he⟩
  · exact False.elim ((ne_of_lt hxy) he)
  · obtain ⟨e,s,t,rfl,rfl⟩ := direct_lt_one x y hl
    have he : Isometry (edgeParam a b e) := edgeParam_isometry hab hbound e
    have h := hasPoints_map he (hasPoints_interval ⟨s,s.property.1.le,s.property.2.le⟩
      ⟨t,t.property.1.le,t.property.2.le⟩)
    simpa only [edgeParam_fresh] using h
  · have hx := endpoint_points hab hbound x i
    have hy := endpoint_points hab hbound y j
    have hmid : dist (endpoint a b x i) (endpoint a b y j) < 1 := by
      change edgeDist a b x y < 1 at hxy
      rw [he] at hxy
      unfold via at hxy
      linarith [toll_nonneg x i, toll_nonneg y j]
    have hcentral : HasPoints (Sum.inl (endpoint a b x i) : Added X E) (Sum.inl (endpoint a b y j)) :=
      hasPoints_map hi (hs _ _ hmid)
    have hD : dist x y = dist x (Sum.inl (endpoint a b x i)) +
        dist (Sum.inl (endpoint a b x i) : Added X E) (Sum.inl (endpoint a b y j)) +
        dist (Sum.inl (endpoint a b y j)) y := by
      rw [hx.2, dist_comm (Sum.inl (endpoint a b y j)) y, hy.2, hi.dist_eq]
      exact he
    exact hasPoints_chain hD hx.1 hcentral (hasPoints_symm hy.1)

lemma exists_points_of_not_missing {x y : X} (hs : ShortPoints X)
    (hbound : dist x y ≤ 1) (hm : ¬ Missing x y) : HasPoints x y := by
  classical
  have h : ∃ p : X, Between x p y ∧ 0 < dist x p ∧ 0 < dist p y := by
    by_contra! H
    exact hm (fun p hp h₁ h₂ => (not_lt_of_ge (H p hp h₁)) h₂)
  obtain ⟨p,hp,h₁,h₂⟩ := h
  apply hasPoints_concat hp
  · exact hs _ _ (by unfold Between at hp; linarith)
  · exact hs _ _ (by unfold Between at hp; linarith)

end OMA.Fill188657

namespace OMA.Action188657

open Segment188657 Edge188657 SingleEdge188657 Batch188657 Fill188657

variable {X : Type*} [MetricSpace X]

def Cube {X : Type*} (f : X → X) : Prop := ∀ x, f (f (f x)) = x

lemma cube_injective {α : Type*} {f : α → α} (h : Cube f) : Function.Injective f := by
  intro x y he
  simpa only [h x, h y] using congrArg (fun z => f (f z)) he

def orbitSetoid {α : Type*} (f : α → α) (h : Cube f) : Setoid α where
  r x y := x = y ∨ f x = y ∨ f (f x) = y
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro x y he
    rcases he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (h x))
    · exact Or.inr (Or.inl (h x)),
    by
      intro x y z hxy hyz
      rcases hxy with rfl | rfl | rfl
      · exact hyz
      · rcases hyz with rfl | rfl | hz
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ((h x).symm.trans hz)
      · rcases hyz with rfl | hz | hz
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ((h x).symm.trans hz)
        · have he := congrArg f (h x)
          exact Or.inr (Or.inl (he.symm.trans hz))⟩

def pairAct (f : X → X) (p : X × X) : X × X := (f p.1, f p.2)

lemma pair_cube {f : X → X} (h : Cube f) : Cube (pairAct f) :=
  fun p => Prod.ext (h p.1) (h p.2)

def orbitPair {f : X → X} (h : Cube f) (p : X × X) : Quotient (orbitSetoid (pairAct f) (pair_cube h)) :=
  Quotient.mk _ p

lemma pairAct_orbit {f : X → X} (h : Cube f) (p : X × X) :
    orbitPair h (pairAct f p) = orbitPair h p := by
  symm
  exact Quotient.sound (Or.inr (Or.inl rfl))

lemma orbit_ne_swap {f : X → X} (h : Cube f) {p : X × X} (hp : p.1 ≠ p.2) :
    orbitPair h p ≠ orbitPair h p.swap := by
  intro he
  have hc : p = p.swap ∨ pairAct f p = p.swap ∨ pairAct f (pairAct f p) = p.swap :=
    Quotient.exact he
  rcases hc with hc | hc | hc
  · exact hp (congrArg Prod.fst hc)
  · have h₁ : f p.1 = p.2 := congrArg Prod.fst hc
    have h₂ : f p.2 = p.1 := congrArg Prod.snd hc
    have hf : f (f p.1) = p.1 := h₁ ▸ h₂
    exact hp ((h p.1).symm.trans ((congrArg f hf).trans h₁))
  · have h₁ : f (f p.1) = p.2 := congrArg Prod.fst hc
    have h₂ : f (f p.2) = p.1 := congrArg Prod.snd hc
    have hf : f (f (f (f p.1))) = p.1 := h₁ ▸ h₂
    rw [h p.1] at hf
    rw [hf, hf] at h₁
    exact hp h₁

-- Choose an orientation on each orbit of unordered pairs, equivariantly.
def Selected {f : X → X} (h : Cube f) (p : X × X) : Prop :=
  WellOrderingRel (orbitPair h p) (orbitPair h p.swap)

lemma selected_or_swap {f : X → X} (h : Cube f) {p : X × X} (hp : p.1 ≠ p.2) :
    Selected h p ∨ Selected h p.swap := by
  rcases trichotomous (r := WellOrderingRel) (orbitPair h p) (orbitPair h p.swap) with H | H | H
  · exact Or.inl H
  · exact False.elim (orbit_ne_swap h hp H)
  · exact Or.inr (by simpa [Selected] using H)

lemma selected_nonswap {f : X → X} (h : Cube f) {p : X × X} (hp : Selected h p) :
    ¬ Selected h p.swap := by
  intro hq
  have hq' : WellOrderingRel (orbitPair h p.swap) (orbitPair h p) := by
    simpa [Selected] using hq
  exact asymm hp hq'

lemma selected_map {f : X → X} (h : Cube f) {p : X × X} (hp : Selected h p) :
    Selected h (pairAct f p) := by
  unfold Selected at *
  change WellOrderingRel (orbitPair h (pairAct f p)) (orbitPair h (pairAct f p.swap))
  rw [pairAct_orbit, pairAct_orbit]
  exact hp

lemma missing_map {f : X → X} (h : Cube f) (hi : Isometry f)
    {a b : X} (hm : Missing a b) : Missing (f a) (f b) := by
  intro z hz h₁ h₂
  let p := f (f z)
  have hp : f p = z := h z
  rw [← hp] at hz h₁ h₂
  exact hm p (by simpa [Between, hi.dist_eq] using hz)
    (by simpa only [hi.dist_eq] using h₁) (by simpa only [hi.dist_eq] using h₂)

def Edges {f : X → X} (h : Cube f) :=
  {p : X × X // dist p.1 p.2 = 1 ∧ Missing p.1 p.2 ∧ Selected h p}

def firstEnd {f : X → X} {h : Cube f} (p : Edges h) : X := p.val.1

def secondEnd {f : X → X} {h : Cube f} (p : Edges h) : X := p.val.2

def edgeAct {f : X → X} (h : Cube f) (hi : Isometry f) (p : Edges h) : Edges h :=
  ⟨pairAct f p.val, (hi.dist_eq _ _).trans p.property.1, missing_map h hi p.property.2.1,
    selected_map h p.property.2.2⟩

lemma edge_act_cube {f : X → X} (h : Cube f) (hi : Isometry f) : Cube (edgeAct h hi) :=
  fun e => Subtype.ext (pair_cube h e.val)

lemma edge_act_ne {f : X → X} (h : Cube f) (hi : Isometry f) (hd : ∀ x, dist x (f x) = 1)
    (p : Edges h) : edgeAct h hi p ≠ p := by
  intro he
  have he' : f p.val.1 = p.val.1 := congrArg firstEnd he
  have hc := hd p.val.1
  rw [he', dist_self] at hc
  norm_num at hc

lemma edges_dist {f : X → X} {h : Cube f} (e : Edges h) : dist (firstEnd e) (secondEnd e) = 1 :=
  e.property.1

lemma edges_nonparallel {f : X → X} {h : Cube f} (e g : Edges h) (he : e ≠ g) :
    ¬ (firstEnd e = firstEnd g ∧ secondEnd e = secondEnd g) ∧
      ¬ (firstEnd e = secondEnd g ∧ secondEnd e = firstEnd g) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact he (Subtype.ext (Prod.ext h₁ h₂))
  · rintro ⟨h₁,h₂⟩
    have hs : e.val = g.val.swap := Prod.ext h₁ h₂
    have hr := e.property.2.2
    rw [hs] at hr
    exact selected_nonswap h g.property.2.2 hr

structure Geometry (X : Type*) [MetricSpace X] : Prop where
  bound : ∀ x y : X, dist x y ≤ 1
  four : FourBelowTwo X
  short : ShortPoints X
  unique : UniquePoints X

structure Rotation {X : Type*} [MetricSpace X] (f : X → X) : Prop where
  iso : Isometry f
  cube : Cube f
  disp : ∀ x, dist x (f x) = 1

lemma completed_geometry (g : Geometry X) :
    Geometry (UniformSpace.Completion X) := by
  let i : X → UniformSpace.Completion X := fun x => x
  have hi : Isometry i := UniformSpace.Completion.coe_isometry
  have hd : DenseRange i := UniformSpace.Completion.denseRange_coe
  have hbound : ∀ x y : UniformSpace.Completion X, dist x y ≤ 1 :=
    hd.induction_on₂ (isClosed_le (by fun_prop) continuous_const)
      (fun x y => (hi.dist_eq x y).trans_le (g.bound x y))
  have hfour := closed_four g.four hi hd
  exact ⟨hbound, hfour, dense_short_exists hfour g.short hi hd,
    dense_unique_points hfour g.short g.unique hi hd hbound⟩

lemma completed_rotation {f : X → X} (hf : Rotation f) :
    Rotation (UniformSpace.Completion.map f) := by
  let F := UniformSpace.Completion.map f
  have hc : Continuous F := UniformSpace.Completion.continuous_map
  have hmap (p : X) : F (p : UniformSpace.Completion X) =
      (f p : UniformSpace.Completion X) := UniformSpace.Completion.map_coe hf.iso.uniformContinuous p
  have hd : DenseRange (fun x : X => (x : UniformSpace.Completion X)) :=
    UniformSpace.Completion.denseRange_coe
  have hiso : Isometry F := hf.iso.completion_map
  refine ⟨hiso, ?_, ?_⟩
  · intro x
    change F (F (F x)) = x
    refine hd.induction_on (p := fun q => F (F (F q)) = q) x
      (isClosed_eq (by fun_prop) continuous_id) ?_
    intro p
    simp only [hmap, hf.cube p]
  · intro x
    change dist x (F x) = 1
    refine hd.induction_on (p := fun q => dist q (F q) = 1) x
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro p
    rw [hmap, UniformSpace.Completion.coe_isometry.dist_eq]
    exact hf.disp p

lemma fill_geometry {f : X → X} (hf : Rotation f) (g : Geometry X) :
    letI : DecidableEq (Edges hf.cube) := Classical.decEq _
    letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
    Geometry (Added X (Edges hf.cube)) := by
  letI : DecidableEq (Edges hf.cube) := Classical.decEq _
  letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
  have H := attach_four_unique_batch (a := @firstEnd X _ f hf.cube)
    (b := @secondEnd X _ f hf.cube) edges_dist g.bound g.four g.unique
    (fun e => e.property.2.1) edges_nonparallel
  exact ⟨edgeDist_le_one, H.1, short_batch edges_dist g.bound g.short, H.2⟩

lemma fill_rotation {f : X → X} (hf : Rotation f) :
    letI : DecidableEq (Edges hf.cube) := Classical.decEq _
    letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
    Rotation (edgeMap f (edgeAct hf.cube hf.iso)) := by
  letI : DecidableEq (Edges hf.cube) := Classical.decEq _
  letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
  refine ⟨Isometry.of_dist_eq (edgeDist_map (a := @firstEnd X _ f hf.cube) (b := @secondEnd X _ f hf.cube) hf.iso (cube_injective (edge_act_cube hf.cube hf.iso))
    (fun _ => rfl) (fun _ => rfl)), ?_, ?_⟩
  · intro p
    rcases p with x | ⟨e,t⟩
    · exact congrArg Sum.inl (hf.cube x)
    · have he := edge_act_cube hf.cube hf.iso e
      exact congrArg (fun e => Sum.inr (e,t)) he
  · exact edgeDist_map_displacement (a := @firstEnd X _ f hf.cube) (b := @secondEnd X _ f hf.cube) hf.disp (edge_act_ne hf.cube hf.iso hf.disp)
      (fun _ => rfl) (fun _ => rfl)

lemma fill_old_points {f : X → X} (hf : Rotation f) (g : Geometry X) (x y : X) :
    letI : DecidableEq (Edges hf.cube) := Classical.decEq _
    letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
    HasPoints (Sum.inl x : Added X (Edges hf.cube)) (Sum.inl y) := by
  classical
  letI : DecidableEq (Edges hf.cube) := Classical.decEq _
  letI : MetricSpace (Added X (Edges hf.cube)) := addMetric firstEnd secondEnd edges_dist
  have hi : Isometry (Sum.inl : X → Added X (Edges hf.cube)) :=
    Isometry.of_dist_eq (old_edgeDist (a := firstEnd) (b := secondEnd) g.bound)
  by_cases hlt : dist x y < 1
  · exact hasPoints_map hi (g.short x y hlt)
  have hD : dist x y = 1 := le_antisymm (g.bound x y) (le_of_not_gt hlt)
  by_cases hm : Missing x y
  · have hp : x ≠ y := by intro h; simp [h] at hD
    rcases selected_or_swap hf.cube (p := (x,y)) hp with h₁ | h₂
    · let e : Edges hf.cube := ⟨(x,y), hD,hm,h₁⟩
      have hE : Isometry (edgeParam firstEnd secondEnd e) := edgeParam_isometry edges_dist g.bound e
      have hp := hasPoints_map hE (hasPoints_interval ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩)
      simpa [edgeParam, e, firstEnd, secondEnd] using hp
    · let e : Edges hf.cube := ⟨(y,x), by rwa [dist_comm], missing_comm hm,h₂⟩
      have hE : Isometry (edgeParam firstEnd secondEnd e) := edgeParam_isometry edges_dist g.bound e
      have hp := hasPoints_map hE (hasPoints_interval ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩)
      exact hasPoints_symm (by simpa [edgeParam, e, firstEnd, secondEnd] using hp)
  · exact hasPoints_map hi (exists_points_of_not_missing g.short (g.bound x y) hm)

end OMA.Action188657

namespace OMA.Stage188657

open Segment188657 Edge188657 SingleEdge188657 Batch188657 Fill188657 Action188657

noncomputable def cutoff : Ordinal.{0} := (Order.succ Cardinal.aleph0).ord

abbrev Index := cutoff.ToType

abbrev Alphabet := Index ⊕ ℝ

abbrev Code := ℕ → Alphabet

abbrev Ambient := Index × Code

noncomputable def indexOf (i : Index) : Ordinal.{0} := Ordinal.typein (α := Index) (· < ·) i

noncomputable def tier (p : Ambient) : Ordinal.{0} := indexOf p.1

lemma index_lt_cutoff (i : Index) : indexOf i < cutoff := by
  unfold indexOf
  have h := Ordinal.typein_lt_type (α := Index) (· < ·) i
  simpa only [Ordinal.type_toType] using h

lemma ordinal_to_index {o : Ordinal.{0}} (ho : o < cutoff) :
    ∃ i : Index, indexOf i = o := by
  have ht : o < Ordinal.type (α := Index) (· < ·) := by
    simpa only [Ordinal.type_toType] using ho
  exact ⟨Ordinal.enum (· < ·) ⟨o,ht⟩, Ordinal.typein_enum (α := Index) (· < ·) ht⟩

lemma cutoff_cof : cutoff.cof = Order.succ Cardinal.aleph0 :=
  (Cardinal.isRegular_succ le_rfl).cof_ord

lemma cutoff_ne_succ (o : Ordinal.{0}) : Order.succ o ≠ cutoff := by
  intro h
  have hc : cutoff.cof = 1 := by rw [← h]; exact Ordinal.cof_succ o
  rw [cutoff_cof] at hc
  have hle : Cardinal.aleph0 ≤ Order.succ Cardinal.aleph0 := Order.le_succ _
  rw [hc] at hle
  exact (not_le_of_gt (Cardinal.nat_lt_aleph0 1)) hle

lemma countable_tiers (p : ℕ → Ambient) : ∃ o < cutoff, ∀ n, tier (p n) < o := by
  let f : ℕ → Ordinal.{0} := fun n => Order.succ (tier (p n))
  have hf (n : ℕ) : f n < cutoff :=
    lt_of_le_of_ne (Order.succ_le_of_lt (index_lt_cutoff (p n).1)) (cutoff_ne_succ _)
  have hc : Cardinal.mk ℕ < cutoff.cof := by
    rw [cutoff_cof, Cardinal.mk_nat]
    exact Order.lt_succ Cardinal.aleph0
  exact ⟨⨆ n, f n, Ordinal.iSup_lt_of_lt_cof hc hf,
    fun n => (Order.lt_succ (tier (p n))).trans_le (Ordinal.le_iSup f n)⟩

def CauchyData {Z : Type*} [MetricSpace Z] (u : ℕ → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε

def LimitData {Z : Type*} [MetricSpace Z] (u : ℕ → Z) (a : Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, dist (u n) a < ε

lemma cauchy_map {Z W : Type*} [MetricSpace Z] [MetricSpace W] {f : Z → W} (hf : Isometry f)
    {u : ℕ → Z} (h : CauchyData u) : CauchyData (fun n => f (u n)) := by
  simpa only [CauchyData, hf.dist_eq] using h

lemma cauchy_unmap {Z W : Type*} [MetricSpace Z] [MetricSpace W] {f : Z → W} (hf : Isometry f)
    {u : ℕ → Z} (h : CauchyData (fun n => f (u n))) : CauchyData u := by
  simpa only [CauchyData, hf.dist_eq] using h

lemma limit_map {Z W : Type*} [MetricSpace Z] [MetricSpace W] {f : Z → W} (hf : Isometry f)
    {u : ℕ → Z} {a : Z} (h : LimitData u a) : LimitData (fun n => f (u n)) (f a) := by
  simpa only [LimitData, hf.dist_eq] using h

-- An extension may use only new levels, so restrictions to earlier levels are stable.
structure Stage where
  height : Ordinal.{0}
  space : Set Ambient
  metric : MetricSpace space
  action : space → space
  nonempty : space.Nonempty
  height_le : height ≤ cutoff
  levels_lt : ∀ x : space, tier x.val < height
  geometry : @Geometry space metric
  rotation : @Rotation space metric action
  prepared : letI := metric
    ∀ o < height,
      (∀ x y : space, tier x.val < o → tier y.val < o → HasPoints x y) ∧
      (∀ u : ℕ → space, (∀ n, tier (u n).val < o) → CauchyData u → ∃ p, LimitData u p)

def sd (S : Stage) (x y : S.space) : ℝ := @dist _ S.metric.toDist x y

def liftSub {S T : Stage} (h : S.space ⊆ T.space) (x : S.space) : T.space :=
  ⟨x.val, h x.property⟩

structure Extends (S T : Stage) : Prop where
  height : S.height ≤ T.height
  inc : S.space ⊆ T.space
  cut : ∀ (x : T.space), tier x.val < S.height → x.val ∈ S.space
  metric : ∀ x y, sd T (liftSub inc x) (liftSub inc y) = sd S x y
  action : ∀ x, T.action (liftSub inc x) = liftSub inc (S.action x)

instance : Preorder Stage where
  le := Extends
  le_refl S := ⟨le_rfl, fun _ h => h, fun x _ => x.property, fun _ _ => rfl, fun _ => rfl⟩
  le_trans S T U h g :=
    ⟨h.height.trans g.height, h.inc.trans g.inc,
     fun x hx => h.cut ⟨x.val, g.cut x (hx.trans_le h.height)⟩ hx,
     fun x y => (g.metric (liftSub h.inc x) (liftSub h.inc y)).trans (h.metric x y),
     fun x => (g.action (liftSub h.inc x)).trans (congrArg (liftSub g.inc) (h.action x))⟩

def unionSpace (C : Set Stage) : Set Ambient := {x | ∃ S ∈ C, x ∈ S.space}

lemma chain_compare {C : Set Stage} (hc : IsChain (· ≤ ·) C) {S T : Stage}
    (hS : S ∈ C) (hT : T ∈ C) : S ≤ T ∨ T ≤ S := by
  by_cases h : S = T
  · exact Or.inl (h ▸ le_rfl)
  · exact hc hS hT h

lemma common_finite {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    (l : List (unionSpace C)) :
    ∃ S ∈ C, ∀ x ∈ l, x.val ∈ S.space := by
  induction l with
  | nil =>
    obtain ⟨S,hS⟩ := hn
    exact ⟨S,hS,by simp⟩
  | cons x l ih =>
    obtain ⟨S,hSC,hSx⟩ := x.property
    obtain ⟨T,hTC,hTl⟩ := ih
    rcases chain_compare hc hSC hTC with hST | hTS
    · refine ⟨T,hTC,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hST.inc hSx
      · exact hTl y hy
    · refine ⟨S,hSC,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hSx
      · exact hTS.inc (hTl y hy)

lemma common_pair {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    (x y : unionSpace C) : ∃ S ∈ C, x.val ∈ S.space ∧ y.val ∈ S.space := by
  obtain ⟨S,hS,h⟩ := common_finite hc hn [x,y]
  exact ⟨S,hS,h x (by simp),h y (by simp)⟩

noncomputable def unionDist {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    (x y : unionSpace C) : ℝ :=
  let S := (common_pair hc hn x y).choose
  let h := (common_pair hc hn x y).choose_spec.2
  sd S ⟨x.val,h.1⟩ ⟨y.val,h.2⟩

lemma unionDist_agree {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    {S : Stage} (hs : S ∈ C) {x y : unionSpace C} (hx : x.val ∈ S.space) (hy : y.val ∈ S.space) :
    unionDist hc hn x y = sd S ⟨x.val,hx⟩ ⟨y.val,hy⟩ := by
  unfold unionDist
  let T := (common_pair hc hn x y).choose
  have hT := (common_pair hc hn x y).choose_spec
  change sd T ⟨x.val,hT.2.1⟩ ⟨y.val,hT.2.2⟩ = _
  rcases chain_compare hc hs hT.1 with hST | hTS
  · exact hST.metric ⟨x.val,hx⟩ ⟨y.val,hy⟩
  · exact (hTS.metric ⟨x.val,hT.2.1⟩ ⟨y.val,hT.2.2⟩).symm

noncomputable def unionMetric {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) :
    MetricSpace (unionSpace C) where
  dist := unionDist hc hn
  dist_self x := by
    obtain ⟨S,hs,hx⟩ := x.property
    rw [unionDist_agree hc hn hs hx hx]
    exact @dist_self S.space S.metric.toPseudoMetricSpace ⟨x.val,hx⟩
  dist_comm x y := by
    obtain ⟨S,hs,hx,hy⟩ := common_pair hc hn x y
    rw [unionDist_agree hc hn hs hx hy, unionDist_agree hc hn hs hy hx]
    exact @dist_comm S.space S.metric.toPseudoMetricSpace _ _
  dist_triangle x y z := by
    obtain ⟨S,hs,hp⟩ := common_finite hc hn [x,y,z]
    have hx := hp x (by simp)
    have hy := hp y (by simp)
    have hz := hp z (by simp)
    rw [unionDist_agree hc hn hs hx hz, unionDist_agree hc hn hs hx hy,
      unionDist_agree hc hn hs hy hz]
    exact @dist_triangle S.space S.metric.toPseudoMetricSpace _ _ _
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨S,hs,hx,hy⟩ := common_pair hc hn x y
    rw [unionDist_agree hc hn hs hx hy] at h
    letI := S.metric
    have he : (⟨x.val,hx⟩ : S.space) = ⟨y.val,hy⟩ := dist_eq_zero.mp h
    exact Subtype.ext (congrArg (fun q : S.space => q.val) he)

def unionInc {C : Set Stage} {S : Stage} (hS : S ∈ C) (x : S.space) : unionSpace C :=
  ⟨x.val, S, hS, x.property⟩

lemma unionInc_iso {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    {S : Stage} (hS : S ∈ C) :
    @Isometry S.space (unionSpace C) S.metric.toPseudoEMetricSpace
      (unionMetric hc hn).toPseudoEMetricSpace (unionInc hS) := by
  letI := S.metric
  letI := unionMetric hc hn
  exact Isometry.of_dist_eq (fun x y => unionDist_agree hc hn hS x.property y.property)

noncomputable def unionAction {C : Set Stage} (x : unionSpace C) : unionSpace C :=
  let S := x.property.choose
  let h := x.property.choose_spec
  unionInc h.1 (S.action ⟨x.val,h.2⟩)

lemma unionAction_agree {C : Set Stage} (hc : IsChain (· ≤ ·) C)
    {S : Stage} (hs : S ∈ C) (x : S.space) :
    unionAction (unionInc hs x) = unionInc hs (S.action x) := by
  let y := unionInc hs x
  let T := y.property.choose
  have ht := y.property.choose_spec
  let z : T.space := ⟨y.val,ht.2⟩
  change unionInc ht.1 (T.action z) = _
  apply Subtype.ext
  rcases chain_compare hc hs ht.1 with hST | hTS
  · exact congrArg (fun q : T.space => q.val) (hST.action x)
  · exact (congrArg (fun q : S.space => q.val) (hTS.action z)).symm

lemma unionGeom {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) :
    @Geometry (unionSpace C) (unionMetric hc hn) := by
  letI := unionMetric hc hn
  have htwo (x y : unionSpace C) :
      ∃ (S : Stage) (hs : S ∈ C) (p q : S.space), unionInc hs p = x ∧ unionInc hs q = y := by
    obtain ⟨S,hs,hx,hy⟩ := common_pair hc hn x y
    exact ⟨S,hs,⟨x.val,hx⟩,⟨y.val,hy⟩,rfl,rfl⟩
  have hfour (x y z w : unionSpace C) :
      ∃ (S : Stage) (hs : S ∈ C) (p q r t : S.space),
        unionInc hs p = x ∧ unionInc hs q = y ∧ unionInc hs r = z ∧ unionInc hs t = w := by
    obtain ⟨S,hs,h⟩ := common_finite hc hn [x,y,z,w]
    exact ⟨S,hs,⟨x.val,h x (by simp)⟩,⟨y.val,h y (by simp)⟩,
      ⟨z.val,h z (by simp)⟩,⟨w.val,h w (by simp)⟩,rfl,rfl,rfl,rfl⟩
  constructor
  · intro x y
    obtain ⟨S,hs,p,q,rfl,rfl⟩ := htwo x y
    letI := S.metric
    exact ((unionInc_iso hc hn hs).dist_eq p q).trans_le (S.geometry.bound p q)
  · intro x y z w hp
    obtain ⟨S,hs,p,q,r,t,rfl,rfl,rfl,rfl⟩ := hfour x y z w
    letI := S.metric
    have hi := unionInc_iso hc hn hs
    simpa only [hi.dist_eq] using S.geometry.four p q r t (by simpa only [hi.dist_eq] using hp)
  · intro x y hp
    obtain ⟨S,hs,p,q,rfl,rfl⟩ := htwo x y
    letI := S.metric
    have hi := unionInc_iso hc hn hs
    exact hasPoints_map hi (S.geometry.short p q (by simpa only [hi.dist_eq] using hp))
  · intro x y r z w hz hw
    obtain ⟨S,hs,p,q,s,t,rfl,rfl,rfl,rfl⟩ := hfour x y z w
    letI := S.metric
    have hi := unionInc_iso hc hn hs
    exact congrArg _ (S.geometry.unique p q r s t (atDist_unmap hi hz) (atDist_unmap hi hw))

lemma unionRot {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) :
    @Rotation (unionSpace C) (unionMetric hc hn) (unionAction (C := C)) := by
  letI := unionMetric hc hn
  refine ⟨Isometry.of_dist_eq ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨S,hs,hx,hy⟩ := common_pair hc hn x y
    letI := S.metric
    obtain ⟨p,rfl⟩ : ∃ p : S.space, unionInc hs p = x := ⟨⟨x.val,hx⟩,rfl⟩
    obtain ⟨q,rfl⟩ : ∃ q : S.space, unionInc hs q = y := ⟨⟨y.val,hy⟩,rfl⟩
    simp only [unionAction_agree hc, (unionInc_iso hc hn hs).dist_eq, S.rotation.iso.dist_eq]
  · intro x
    obtain ⟨S,hs,hx⟩ := x.property
    obtain ⟨p,rfl⟩ : ∃ p : S.space, unionInc hs p = x := ⟨⟨x.val,hx⟩,rfl⟩
    letI := S.metric
    simp only [unionAction_agree hc, S.rotation.cube p]
  · intro x
    obtain ⟨S,hs,hx⟩ := x.property
    obtain ⟨p,rfl⟩ : ∃ p : S.space, unionInc hs p = x := ⟨⟨x.val,hx⟩,rfl⟩
    letI := S.metric
    simp only [unionAction_agree hc, (unionInc_iso hc hn hs).dist_eq, S.rotation.disp]

lemma unionCut {C : Set Stage} (hc : IsChain (· ≤ ·) C)
    {S : Stage} (hs : S ∈ C) (x : unionSpace C) (h : tier x.val < S.height) : x.val ∈ S.space := by
  obtain ⟨T,ht,hx⟩ := x.property
  rcases chain_compare hc hs ht with hST | hTS
  · exact hST.cut ⟨x.val,hx⟩ h
  · exact hTS.inc hx

noncomputable def unionHeight (C : Set Stage) : Ordinal.{0} := sSup (Stage.height '' C)

lemma heights_bdd (C : Set Stage) : BddAbove (Stage.height '' C) :=
  ⟨cutoff, fun _ ⟨S,_,h⟩ => h ▸ S.height_le⟩

lemma height_le_union {C : Set Stage} {S : Stage} (hs : S ∈ C) : S.height ≤ unionHeight C :=
  le_csSup (heights_bdd C) ⟨S,hs,rfl⟩

lemma lt_unionHeight {C : Set Stage} (hn : C.Nonempty) {o : Ordinal.{0}} (ho : o < unionHeight C) :
    ∃ S ∈ C, o < S.height := by
  by_contra! h
  exact (not_le_of_gt ho) (csSup_le (hn.image Stage.height) (by rintro _ ⟨S,hs,rfl⟩; exact h S hs))

noncomputable def unionStage {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) : Stage where
  height := unionHeight C
  space := unionSpace C
  metric := unionMetric hc hn
  action := unionAction
  nonempty := by
    obtain ⟨S,hs⟩ := hn
    obtain ⟨x,hx⟩ := S.nonempty
    exact ⟨x,S,hs,hx⟩
  height_le := csSup_le (hn.image Stage.height) (by rintro _ ⟨S,_,rfl⟩; exact S.height_le)
  levels_lt x := by
    obtain ⟨S,hs,hx⟩ := x.property
    exact (S.levels_lt ⟨x.val,hx⟩).trans_le (height_le_union hs)
  geometry := unionGeom hc hn
  rotation := unionRot hc hn
  prepared := by
    letI := unionMetric hc hn
    intro o ho
    obtain ⟨S,hs,hS⟩ := lt_unionHeight hn ho
    letI := S.metric
    let f := unionInc hs
    have hi := unionInc_iso hc hn hs
    constructor
    · intro x y hx hy
      let p : S.space := ⟨x.val,unionCut hc hs x (hx.trans hS)⟩
      let q : S.space := ⟨y.val,unionCut hc hs y (hy.trans hS)⟩
      exact hasPoints_map hi ((S.prepared o hS).1 p q hx hy)
    · intro u hu hcau
      let v (n : ℕ) : S.space := ⟨(u n).val,unionCut hc hs (u n) ((hu n).trans hS)⟩
      have hc' : CauchyData v := cauchy_unmap (f := f) hi hcau
      obtain ⟨p,hp⟩ := (S.prepared o hS).2 v hu hc'
      exact ⟨f p,limit_map hi hp⟩

lemma le_unionStage {C : Set Stage} (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    {S : Stage} (hs : S ∈ C) : S ≤ unionStage hc hn :=
  ⟨height_le_union hs, fun x hx => ⟨S,hs,hx⟩, unionCut hc hs,
    fun x y => unionDist_agree hc hn hs x.property y.property, unionAction_agree hc hs⟩

end OMA.Stage188657

namespace OMA.Stage188657

open Segment188657 Edge188657 SingleEdge188657 Batch188657 Fill188657 Action188657

def prepend (a : Alphabet) (c : Code) : Code
  | 0 => a
  | n + 1 => c n

lemma prepend_inj {a b : Alphabet} {c d : Code} (h : prepend a c = prepend b d) :
    a = b ∧ c = d :=
  ⟨congrFun h 0, funext (fun i => congrFun h (i + 1))⟩

def ambientCode (x : Ambient) : Code := prepend (Sum.inl x.1) x.2

lemma ambientCode_inj : Function.Injective ambientCode := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := prepend_inj h
  exact Prod.ext (Sum.inl.inj h₁) h₂

def flatten (cs : ℕ → Code) : Code :=
  fun n => cs n.unpair.1 n.unpair.2

lemma flatten_inj : Function.Injective flatten := by
  intro a b h
  funext n m
  simpa [flatten, Nat.unpair_pair] using congrFun h (Nat.pair n m)

def codePair (a b : Code) : Code := flatten (fun n => if n = 0 then a else b)

lemma codePair_inj {a b c d : Code} (h : codePair a b = codePair c d) :
    a = c ∧ b = d := by
  have he := flatten_inj h
  exact ⟨by simpa using congrFun he 0, by simpa using congrFun he 1⟩

lemma completion_sequence {X : Type*} [MetricSpace X] (p : UniformSpace.Completion X) :
    ∃ u : ℕ → X, Filter.Tendsto (fun n => (u n : UniformSpace.Completion X))
      Filter.atTop (nhds p) := by
  let i : X → UniformSpace.Completion X := fun x => x
  have hden : DenseRange i := UniformSpace.Completion.denseRange_coe
  have hp : p ∈ closure (Set.range i) := hden p
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose u hu using hs
  exact ⟨u, by simpa only [show ∀ n, (u n : UniformSpace.Completion X) = s n from hu] using ht⟩

noncomputable def completionApproximants {X : Type*} [MetricSpace X]
    (p : UniformSpace.Completion X) : ℕ → X :=
  (completion_sequence p).choose

lemma completionApproximants_tendsto {X : Type*} [MetricSpace X] (p : UniformSpace.Completion X) :
    Filter.Tendsto (fun n => (completionApproximants (X := X) p n : UniformSpace.Completion X))
      Filter.atTop (nhds p) :=
  (completion_sequence p).choose_spec

noncomputable def completionCode {X : Type*} [MetricSpace X] (c : X → Code)
    (p : UniformSpace.Completion X) : Code :=
  flatten (fun n => c (completionApproximants (X := X) p n))

lemma completionCode_inj {X : Type*} [MetricSpace X] {c : X → Code} (hc : Function.Injective c) :
    Function.Injective (completionCode c) := by
  intro p q h
  have hseq : (fun n => (completionApproximants (X := X) p n : UniformSpace.Completion X)) =
      (fun n => (completionApproximants (X := X) q n : UniformSpace.Completion X)) := by
    funext n
    exact congrArg (fun x : X => (x : UniformSpace.Completion X))
      (hc (congrFun (flatten_inj h) n))
  have hp := completionApproximants_tendsto p
  rw [hseq] at hp
  exact tendsto_nhds_unique hp (completionApproximants_tendsto q)

def addedCode {X E : Type*} (c : X → Code) (a b : E → X) (p : Added X E) : Code :=
  match p with
  | Sum.inl x => prepend (Sum.inr 0) (c x)
  | Sum.inr p => prepend (Sum.inr 1)
    (prepend (Sum.inr p.2.val) (codePair (c (a p.1)) (c (b p.1))))

lemma addedCode_inj {X E : Type*} {c : X → Code} (hc : Function.Injective c)
    {a b : E → X} (hE : Function.Injective (fun e => (a e,b e))) :
    Function.Injective (addedCode c a b) := by
  rintro (p | ⟨e,s⟩) (q | ⟨f,t⟩) he
  · exact congrArg Sum.inl (hc (prepend_inj he).2)
  · have h : (0 : ℝ) = 1 := Sum.inr.inj (prepend_inj he).1
    norm_num at h
  · have h : (1 : ℝ) = 0 := Sum.inr.inj (prepend_inj he).1
    norm_num at h
  · obtain ⟨h₁,h₂⟩ := prepend_inj (prepend_inj he).2
    have hst : s = t := Subtype.ext (Sum.inr.inj h₁)
    obtain ⟨h₃,h₄⟩ := codePair_inj h₂
    have hef : e = f := hE (Prod.ext (hc h₃) (hc h₄))
    rw [hef,hst]

def Ready {Y : Type*} [MetricSpace Y] (o : Ordinal.{0}) (e : Y → Ambient) : Prop :=
  ∀ β < o,
    (∀ x y : Y, tier (e x) < β → tier (e y) < β → HasPoints x y) ∧
    (∀ u : ℕ → Y, (∀ n, tier (e (u n)) < β) → CauchyData u → ∃ p, LimitData u p)

noncomputable def pack {Y : Type} [MetricSpace Y] [Nonempty Y]
    (o : Ordinal.{0}) (e : Y → Ambient) (he : Function.Injective e)
    (ho : o ≤ cutoff) (hl : ∀ x, tier (e x) < o)
    (f : Y → Y) (g : Geometry Y) (r : Rotation f) (hready : Ready o e) : Stage := by
  let E : Y ≃ Set.range e := Equiv.ofInjective e he
  let m : MetricSpace (Set.range e) := MetricSpace.induced E.symm E.symm.injective ‹MetricSpace Y›
  letI : MetricSpace (Set.range e) := m
  have hi : Isometry E := Isometry.of_dist_eq (fun x y => by
    change dist (E.symm (E x)) (E.symm (E y)) = _
    simp)
  have his : Isometry E.symm := Isometry.of_dist_eq (fun x y => rfl)
  let F := fun x => E (f (E.symm x))
  have hmap (x : Y) : F (E x) = E (f x) := by simp [F]
  refine ⟨o, Set.range e, m, F, ?_, ho, ?_, ?_, ?_, ?_⟩
  · let x := Classical.choice ‹Nonempty Y›
    exact ⟨e x, x, rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := E.surjective x
    exact hl y
  · refine ⟨fun x y => g.bound (E.symm x) (E.symm y), four_transport his g.four, ?_,
       unique_transport his g.unique⟩
    intro x y hxy
    obtain ⟨p,rfl⟩ := E.surjective x
    obtain ⟨q,rfl⟩ := E.surjective y
    exact hasPoints_map hi (g.short p q (by simpa only [hi.dist_eq] using hxy))
  · refine ⟨Isometry.of_dist_eq ?_, ?_, ?_⟩
    · intro x y
      obtain ⟨p,rfl⟩ := E.surjective x
      obtain ⟨q,rfl⟩ := E.surjective y
      simp only [hmap, hi.dist_eq, r.iso.dist_eq]
    · intro x
      obtain ⟨p,rfl⟩ := E.surjective x
      simp only [hmap, r.cube p]
    · intro x
      obtain ⟨p,rfl⟩ := E.surjective x
      simp only [hmap, hi.dist_eq, r.disp]
  · intro β hβ
    constructor
    · intro x y hx hy
      obtain ⟨p,rfl⟩ := E.surjective x
      obtain ⟨q,rfl⟩ := E.surjective y
      exact hasPoints_map hi ((hready β hβ).1 p q hx hy)
    · intro u h₁ h₂
      let v (n : ℕ) := E.symm (u n)
      have hev (n : ℕ) : E (v n) = u n := E.apply_symm_apply _
      have hve : (fun n => E (v n)) = u := funext hev
      have hv₁ (n : ℕ) : tier (e (v n)) < β := by
        change tier (E (v n)).val < β
        rw [hev]
        exact h₁ n
      have hv₂ : CauchyData v := cauchy_map his h₂
      obtain ⟨a,ha⟩ := (hready β hβ).2 v hv₁ hv₂
      use E a
      simpa only [hve] using limit_map hi ha

lemma pack_isometry {Y : Type} [MetricSpace Y] [Nonempty Y]
    {o : Ordinal.{0}} {e : Y → Ambient} {he : Function.Injective e} {ho : o ≤ cutoff}
    {hl : ∀ x, tier (e x) < o} {f : Y → Y} {g : Geometry Y} {r : Rotation f} {hready : Ready o e} :
    let S := pack o e he ho hl f g r hready
    @Isometry Y S.space inferInstance S.metric.toPseudoEMetricSpace (fun y : Y => ⟨e y, y, rfl⟩) := by
  let S := pack o e he ho hl f g r hready
  letI : MetricSpace S.space := S.metric
  change Isometry (fun y : Y => (⟨e y, y, rfl⟩ : S.space))
  refine Isometry.of_dist_eq fun x y => ?_
  change dist ((Equiv.ofInjective e he).symm ((Equiv.ofInjective e he) x))
    ((Equiv.ofInjective e he).symm ((Equiv.ofInjective e he) y)) = _
  simp

lemma pack_rotate {Y : Type} [MetricSpace Y] [Nonempty Y]
    {o : Ordinal.{0}} {e : Y → Ambient} {he : Function.Injective e} {ho : o ≤ cutoff}
    {hl : ∀ x, tier (e x) < o} {f : Y → Y} {g : Geometry Y} {r : Rotation f} {hready : Ready o e}
    (y : Y) :
    let S := pack o e he ho hl f g r hready
    S.action ⟨e y,y,rfl⟩ = ⟨e (f y),f y,rfl⟩ := by
  change (Equiv.ofInjective e he) (f ((Equiv.ofInjective e he).symm ((Equiv.ofInjective e he) y))) =
    (Equiv.ofInjective e he) (f y)
  simp

end OMA.Stage188657

namespace OMA.Stage188657

open Segment188657 Edge188657 SingleEdge188657 Batch188657 Fill188657 Action188657

lemma has_stage_successor (S : Stage) (hS : S.height < cutoff) :
    ∃ T : Stage, S ≤ T ∧ S.height < T.height := by
  classical
  let X := S.space
  letI : MetricSpace X := S.metric
  haveI : Nonempty X := by
    obtain ⟨p,hp⟩ := S.nonempty
    exact ⟨⟨p,hp⟩⟩
  let Z := UniformSpace.Completion X
  let c : X → Z := fun x => x
  have hc : Isometry c := UniformSpace.Completion.coe_isometry
  let g : Z → Z := UniformSpace.Completion.map S.action
  have hg : Rotation g := completed_rotation S.rotation
  have hgeo : Geometry Z := completed_geometry S.geometry
  let L := Edges hg.cube
  letI : DecidableEq L := Classical.decEq _
  let Y := Added Z L
  letI : MetricSpace Y := addMetric firstEnd secondEnd edges_dist
  let f : Y → Y := edgeMap g (edgeAct hg.cube hg.iso)
  let j : Z → Y := Sum.inl
  let i : X → Y := fun x => j (c x)
  have hG : Geometry Y := fill_geometry hg hgeo
  have hF : Rotation f := fill_rotation hg
  have hj : Isometry j := Isometry.of_dist_eq (old_edgeDist hgeo.bound)
  have hi : Isometry i := hj.comp hc
  have hcomm (x : X) : f (i x) = i (S.action x) :=
    congrArg j (UniformSpace.Completion.map_coe (S.rotation.iso.uniformContinuous) x)
  haveI : Nonempty Y := ⟨i (Classical.choice ‹Nonempty X›)⟩
  let eZ := completionCode (fun x : X => ambientCode x.val)
  have hZ : Function.Injective eZ :=
    completionCode_inj (ambientCode_inj.comp Subtype.val_injective)
  let eY : Y → Code := addedCode eZ firstEnd secondEnd
  have hY : Function.Injective eY :=
    addedCode_inj hZ (fun _ _ h => Subtype.ext h)
  obtain ⟨k,hk⟩ := ordinal_to_index hS
  let e : Y → Ambient := fun y => if h : y ∈ Set.range i then h.choose.val else (k,eY y)
  have he_mem (x : X) : e (i x) = x.val := by
    have hx : i x ∈ Set.range i := ⟨x,rfl⟩
    have heq : hx.choose = x := hi.injective hx.choose_spec
    change (if h : i x ∈ Set.range i then h.choose.val else (k,eY (i x))) = x.val
    rw [dif_pos hx, heq]
  have he_other {y : Y} (hy : y ∉ Set.range i) : e y = (k,eY y) := by
    change (if h : y ∈ Set.range i then h.choose.val else (k,eY y)) = _
    rw [dif_neg hy]
  have he_tier (x : X) : tier (e (i x)) < S.height := he_mem x ▸ S.levels_lt x
  have he_tier' (y : Y) (hy : y ∉ Set.range i) : tier (e y) = S.height := by
    rw [he_other hy]
    exact hk
  have hexact (y : Y) (hy : tier (e y) < S.height) : y ∈ Set.range i := by
    by_contra h
    exact (ne_of_lt hy) (he_tier' y h)
  have he : Function.Injective e := by
    intro x y heq
    by_cases hx : x ∈ Set.range i
    · obtain ⟨p,rfl⟩ := hx
      have hy : y ∈ Set.range i := hexact y (heq ▸ he_tier p)
      obtain ⟨q,rfl⟩ := hy
      rw [he_mem,he_mem] at heq
      exact congrArg i (Subtype.ext heq)
    · by_cases hy : y ∈ Set.range i
      · obtain ⟨p,rfl⟩ := hy
        exact False.elim (hx (hexact x (heq.symm ▸ he_tier p)))
      · rw [he_other hx,he_other hy] at heq
        exact hY (congrArg Prod.snd heq)
  have hlt (y : Y) : tier (e y) < Order.succ S.height := by
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hy
      exact (he_tier x).trans (Order.lt_succ _)
    · rw [he_tier' y hy]
      exact Order.lt_succ _
  have hready : Ready (Order.succ S.height) e := by
    intro β hβ
    have hβ' : β ≤ S.height := Order.lt_succ_iff.mp hβ
    constructor
    · intro x y hx hy
      obtain ⟨p,rfl⟩ := hexact x (hx.trans_le hβ')
      obtain ⟨q,rfl⟩ := hexact y (hy.trans_le hβ')
      exact fill_old_points hg hgeo (c p) (c q)
    · intro u hu hca
      have hex (n : ℕ) : ∃ x : X, i x = u n := hexact (u n) ((hu n).trans_le hβ')
      let v (n : ℕ) := (hex n).choose
      have hv : (fun n => i (v n)) = u := funext (fun n => (hex n).choose_spec)
      have hca' : CauchyData v := cauchy_unmap hi (hv ▸ hca)
      obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete
        (Metric.cauchySeq_iff.mpr (cauchy_map hc hca'))
      have hlim : LimitData (fun n => c (v n)) p := Metric.tendsto_atTop.mp hp
      use j p
      exact hv ▸ limit_map hj hlim
  let T := pack (Order.succ S.height) e he (Order.succ_le_of_lt hS) hlt f hG hF hready
  letI : MetricSpace T.space := T.metric
  let I : Y → T.space := fun y => ⟨e y,y,rfl⟩
  have hin : S.space ⊆ T.space := fun x hx => ⟨i ⟨x,hx⟩,he_mem ⟨x,hx⟩⟩
  have hin_eq (x : S.space) : liftSub hin x = I (i x) :=
    Subtype.ext (he_mem x).symm
  have hI : @Isometry Y T.space inferInstance T.metric.toPseudoEMetricSpace I :=
    pack_isometry (e := e) (he := he) (hl := hlt) (r := hF) (g := hG) (hready := hready)
  refine ⟨T, ⟨Order.le_succ _,hin,?_ ,?_ ,?_⟩, Order.lt_succ _⟩
  · rintro ⟨x,hx⟩ ht
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨p,rfl⟩ := hexact y ht
    change e (i p) ∈ S.space
    rw [he_mem]
    exact p.property
  · intro p q
    rw [hin_eq,hin_eq]
    exact (hI.dist_eq (i p) (i q)).trans (hi.dist_eq p q)
  · intro p
    rw [hin_eq,hin_eq]
    have hpa : T.action (I (i p)) = I (f (i p)) :=
      pack_rotate (e := e) (he := he) (hl := hlt) (r := hF) (g := hG) (hready := hready) (i p)
    rw [hpa, hcomm]

def seedDist (x y : Fin 3) : ℝ := if x = y then 0 else 1

noncomputable def seedMetric : MetricSpace (Fin 3) where
  dist := seedDist
  dist_self x := by simp [seedDist]
  dist_comm x y := by simp [seedDist,eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · simp [seedDist,hxy]
    · by_cases hyz : y = z
      · simp [seedDist,hyz]
      · by_cases hxz : x = z <;> simp [seedDist,hxy,hyz,Ne.symm hyz,hxz] <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    simp [seedDist,hn] at h

lemma seed_geometry : @Geometry (Fin 3) seedMetric := by
  letI := seedMetric
  have hbd (x y : Fin 3) : dist x y ≤ 1 := by
    change seedDist x y ≤ 1
    unfold seedDist
    split_ifs <;> norm_num
  have hl (x y : Fin 3) (h : dist x y < 1) : x = y := by
    by_contra hn
    change seedDist x y < 1 at h
    simp [seedDist,hn] at h
  refine ⟨hbd,?_ ,?_ ,?_⟩
  · intro a b c d h
    have hl₁ : dist a b < 1 := by
      linarith [dist_triangle a d b, dist_triangle d c b, dist_comm a d,
        dist_comm d c, dist_comm c b]
    have hl₂ : dist b c < 1 := by
      linarith [dist_triangle b a c, dist_triangle a d c, dist_comm b a,
        dist_comm a d, dist_comm d c]
    have hl₃ : dist c d < 1 := by
      linarith [dist_triangle c b d, dist_triangle b a d, dist_comm c b,
        dist_comm b a, dist_comm a d]
    rw [hl a b hl₁, hl b c hl₂, hl c d hl₃]
    simp
  · intro x y h
    rw [hl x y h]
    exact hasPoints_self y
  · intro x y t p q hp hq
    by_cases ht : t = 0
    · subst t
      exact (atDist_zero hp).symm.trans (atDist_zero hq)
    · have hp' : ¬ dist x p < 1 := by
        intro h
        have h' := hp.1
        rw [hl x p h, dist_self] at h'
        exact ht h'.symm
      have htp : t = 1 := by
        rw [← hp.1]
        exact le_antisymm (hbd x p) (not_lt.mp hp')
      have h₁ : p = y := dist_eq_zero.mp (by linarith [hp.2,hbd x y,dist_nonneg (x := p) (y := y)])
      have h₂ : q = y := dist_eq_zero.mp (by linarith [hq.2,hbd x y,dist_nonneg (x := q) (y := y)])
      exact h₁.trans h₂.symm

def seedAction (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 2 else 0

lemma seed_cube : Cube seedAction := by
  intro x
  fin_cases x <;> decide

lemma seed_rotation : @Rotation (Fin 3) seedMetric seedAction := by
  letI := seedMetric
  have hi := cube_injective seed_cube
  refine ⟨Isometry.of_dist_eq ?_, seed_cube, ?_⟩
  · intro x y
    change seedDist (seedAction x) (seedAction y) = seedDist x y
    simp [seedDist,hi.eq_iff]
  · intro x
    change seedDist x (seedAction x) = 1
    fin_cases x <;> norm_num [seedDist,seedAction] <;> decide

lemma cutoff_pos : 0 < cutoff := by
  by_contra! h
  have he : cutoff = 0 := le_antisymm h bot_le
  have hc := cutoff_cof
  rw [he, Ordinal.cof_zero] at hc
  have ha : (0 : Cardinal) < Cardinal.aleph0 := by
    simpa only [Nat.cast_zero] using
      (Cardinal.natCast_lt_aleph0 : ((0 : ℕ) : Cardinal) < Cardinal.aleph0)
  exact (not_le_of_gt (ha.trans_le (Order.le_succ _))) hc.ge

lemma stage_nonempty : Nonempty Stage := by
  letI := seedMetric
  obtain ⟨z,hz⟩ := ordinal_to_index cutoff_pos
  let e : Fin 3 → Ambient := fun x => (z,fun _ => Sum.inr (x.val : ℝ))
  have he : Function.Injective e := by
    intro x y h
    apply Fin.ext
    have he : (x.val : ℝ) = y.val := Sum.inr.inj (congrFun (congrArg Prod.snd h) 0)
    exact_mod_cast he
  have ho : Order.succ (0 : Ordinal.{0}) ≤ cutoff := Order.succ_le_of_lt cutoff_pos
  have hl (x : Fin 3) : tier (e x) < Order.succ (0 : Ordinal.{0}) := by
    change indexOf z < _
    rw [hz]
    exact Order.lt_succ _
  have hready : Ready (Order.succ 0) e := by
    intro β hβ
    have hβ' := Order.lt_succ_iff.mp hβ
    constructor
    · intro x y hx hy
      change indexOf z < β at hx
      rw [hz] at hx
      exact False.elim ((not_lt_of_ge hβ') hx)
    · intro u hu hc
      have hx := hu 0
      change indexOf z < β at hx
      rw [hz] at hx
      exact False.elim ((not_lt_of_ge hβ') hx)
  exact ⟨pack _ e he ho hl seedAction seed_geometry seed_rotation hready⟩

lemma exists_full_stage : ∃ S : Stage, S.height = cutoff := by
  haveI := stage_nonempty
  obtain ⟨S,hS⟩ := zorn_le_nonempty (α := Stage) (by
    intro C hc hn
    exact ⟨unionStage hc hn, fun T ht => le_unionStage hc hn ht⟩)
  by_contra! h
  have hlt : S.height < cutoff := lt_of_le_of_ne S.height_le (h S)
  obtain ⟨T,hT,hlt'⟩ := has_stage_successor S hlt
  exact (not_le_of_gt hlt') (hS hT).height

lemma full_complete {S : Stage} (hS : S.height = cutoff) :
    @CompleteSpace S.space S.metric.toUniformSpace := by
  letI := S.metric
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨o,ho,hp⟩ := countable_tiers (fun n => (u n).val)
  obtain ⟨p,hp'⟩ := (S.prepared o (hS ▸ ho)).2 u hp (Metric.cauchySeq_iff.mp hu)
  exact ⟨p,Metric.tendsto_atTop.mpr hp'⟩

lemma full_points {S : Stage} (hS : S.height = cutoff) (x y : S.space) :
    @HasPoints S.space S.metric x y := by
  obtain ⟨o,ho,hp⟩ := countable_tiers (fun n => if n = 0 then x.val else y.val)
  refine (S.prepared o (hS ▸ ho)).1 x y ?_ ?_
  · simpa using hp 0
  · simpa using hp 1

end OMA.Stage188657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188657.main) := by
  intro h
  obtain ⟨S,hS⟩ := OMA.Stage188657.exists_full_stage
  letI := S.metric
  haveI : CompleteSpace S.space := OMA.Stage188657.full_complete hS
  let X := ULift S.space
  letI : MetricSpace X := MetricSpace.induced ULift.down ULift.down_injective S.metric
  have hd : Isometry (ULift.down : X → S.space) := Isometry.of_dist_eq fun _ _ => rfl
  haveI : Nonempty X := by
    obtain ⟨p,hp⟩ := S.nonempty
    exact ⟨ULift.up ⟨p,hp⟩⟩
  let de : X ≃ᵢ S.space :=
    ⟨⟨ULift.down, ULift.up, fun _ => rfl, fun _ => rfl⟩, hd⟩
  haveI : CompleteSpace X := de.completeSpace
  have hgeo : OMA.S_mo_188657.UniquelyGeodesic X := by
    apply OMA.Segment188657.param_of_atDist
    intro x y t
    obtain ⟨p,hp⟩ := OMA.Stage188657.full_points hS x.down y.down t t.property.1 t.property.2
    refine ⟨ULift.up p,hp,?_⟩
    intro q hq
    exact ULift.down_injective (S.geometry.unique x.down y.down t q.down p
      (OMA.Segment188657.atDist_map hd hq) hp)
  let f : X → X := fun x => ULift.up (S.action x.down)
  have hf : Isometry f := Isometry.of_dist_eq fun x y => S.rotation.iso.dist_eq x.down y.down
  have hf3 : f^[3] = id := by
    funext x
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, id]
    exact ULift.down_injective (S.rotation.cube x.down)
  obtain ⟨x,hx⟩ := h X hgeo f hf ⟨3, by norm_num, hf3⟩
  have hfix : S.action x.down = x.down := congrArg ULift.down hx
  have hdisp := S.rotation.disp x.down
  rw [hfix, dist_self] at hdisp
  norm_num at hdisp
