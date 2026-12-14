import OMAStatements.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
theorem left_val : (left : UnitI).val = 0 := by rfl
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
theorem right_val : (right : UnitI).val = 1 := by rfl
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
noncomputable def planeCDF (a b : ℝ) : CDF where
  toFun z := min (min (z.1 : ℝ) z.2) (max 0 (a*((z.1 : ℝ)+z.2)+b))
  continuous_toFun := by fun_prop
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
theorem planeCDF_left (a b : ℝ) (x : UnitI) : planeCDF a b (left,x) = 0 ∧ planeCDF a b (x,left) = 0 := by
  change min (min 0 (x:ℝ)) _ = 0 ∧ min (min (x:ℝ) 0) _ = 0
  simp [min_eq_left x.property.1, min_eq_right x.property.1]
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
theorem planeCDF_right {a b : ℝ} (ha : a ≤ 1) (hb : 1-2*a ≤ b) (x : UnitI) : planeCDF a b (right,x) = x.val ∧ planeCDF a b (x,right) = x.val := by
  change min (min 1 (x:ℝ)) (max 0 (a*(1+x)+b)) = _ ∧ min (min (x:ℝ) 1) (max 0 (a*(x+1)+b)) = _
  have h : (x:ℝ) ≤ a*(1+x)+b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr x.property.2)]
  simp [min_eq_left x.property.2, min_eq_right x.property.2, min_eq_left (h.trans (le_max_right _ _)), add_comm (x:ℝ) 1]
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

theorem copula_left_zero (F : CDF) (hF : Copula F) (x : UnitI) :
    F (left, x) = 0 := hF.1 x |>.1

theorem copula_right_value (F : CDF) (hF : Copula F) (x : UnitI) :
    F (right, x) = x.val := hF.2.1 x |>.1

theorem copula_left_second_zero (F : CDF) (hF : Copula F) (x : UnitI) :
    F (x, left) = 0 := hF.1 x |>.2

theorem copula_right_second_value (F : CDF) (hF : Copula F) (x : UnitI) :
    F (x, right) = x.val := hF.2.1 x |>.2

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma min_supmod_nums {a b c d A B C D : ℝ} (h : b+c ≤ a+d) (H : B+C ≤ A+D)
    (hx : B-A ≤ b-a) (hy : c-a ≤ C-A) (hx' : D-C ≤ d-c) (hy' : d-b ≤ D-B) :
    min b B + min c C ≤ min a A + min d D := by
  have hb := min_le_left b B
  have hB := min_le_right b B
  have hc := min_le_left c C
  have hC := min_le_right c C
  rcases le_total a A with h₁|h₁ <;> rcases le_total d D with h₂|h₂ <;>
    simp only [min_eq_left, * , min_eq_right] <;> linarith
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma max_zero_add_rect (x i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    max 0 (x+i) + max 0 (x+j) ≤ max 0 x + max 0 (x+i+j) := by
  have h1 := le_max_left (0:ℝ) x
  have h2 := le_max_right (0:ℝ) x
  have h3 := le_max_left (0:ℝ) (x+i+j)
  have h4 := le_max_right (0:ℝ) (x+i+j)
  rcases le_total 0 (x+i) with h|h <;> rcases le_total 0 (x+j) with k|k <;> simp only [min_eq_left, max_eq_left, max_eq_right, *] <;> linarith
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
structure GoodPlane (f : ℝ → ℝ → ℝ) : Prop where
  dx : ∀ x X y, x ≤ X → f X y - f x y ∈ Set.Icc 0 (X-x)
  dy : ∀ x y Y, y ≤ Y → f x Y - f x y ∈ Set.Icc 0 (Y-y)
  rect : ∀ x X y Y, x ≤ X → y ≤ Y → f X y + f x Y ≤ f x y + f X Y
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma min_inc_bound {a b c d s : ℝ} (h : b-a ∈ Set.Icc 0 s) (k : d-c ∈ Set.Icc 0 s) :
    min b d-min a c ∈ Set.Icc 0 s := by
  constructor
  · exact sub_nonneg.mpr (min_le_min (by linarith [h.1]) (by linarith [k.1]))
  · have hh : min b d ≤ min (a+s) (c+s) :=
      min_le_min (by linarith [h.2]) (by linarith [k.2])
    calc
      min b d - min a c ≤ min (a+s) (c+s) - min a c := sub_le_sub_right hh _
      _ = s := by rw [min_add_add_right]; ring
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma GoodPlane.capX {f : ℝ → ℝ → ℝ} (h : GoodPlane f) : GoodPlane (fun x y => min x (f x y)) := by
  constructor
  · intro x X y hx
    exact min_inc_bound ⟨sub_nonneg.mpr hx, le_rfl⟩ (h.dx x X y hx)
  · intro x y Y hy
    exact min_inc_bound (by constructor <;> linarith) (h.dy x y Y hy)
  · intro x X y Y hx hy
    apply min_supmod_nums (by linarith) (h.rect _ _ _ _ hx hy) (h.dx _ _ _ hx).2 _ (h.dx _ _ _ hx).2 _
    · linarith [(h.dy x y Y hy).1]
    · linarith [(h.dy X y Y hy).1]
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma GoodPlane.swap {f : ℝ → ℝ → ℝ} (h : GoodPlane f) : GoodPlane (fun x y => f y x) := by
  constructor
  · intro x X y hx; exact h.dy y x X hx
  · intro x y Y hy; exact h.dx y Y x hy
  · intro x X y Y hx hy; linarith [h.rect y Y x X hy hx]
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

namespace OMA.S_arxiv_2602_06918
lemma pospart_increment {u v t : ℝ} (hu : u ≤ v) (ht : v-u ≤ t) : max 0 v - max 0 u ∈ Set.Icc 0 t := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_left _ hu)
  · have h₀ := le_max_left (0:ℝ) u
    have h₁ := le_max_right (0:ℝ) u
    rcases le_total 0 v with hv|hv <;> simp only [max_eq_left, max_eq_right, *] <;> linarith
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

theorem clip_mono {l w : ℝ} (hw : 0 < w) : Monotone (clip l w) := by
  intro x y h
  change (x:ℝ) ≤ y at h
  change min (1:ℝ) _ ≤ min 1 _
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (sub_le_sub_right h _) hw.le))

theorem clip_lo {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : (x:ℝ) ≤ l) : clip l w x = left := by
  apply Subtype.ext
  change min 1 (max 0 ((↑x-l)/w)) = 0
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le),min_eq_right zero_le_one]

theorem clip_hi {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : l+w ≤ (x:ℝ)) : clip l w x = right := by
  apply Subtype.ext
  change min 1 (max 0 ((↑x-l)/w)) = 1
  exact min_eq_left (le_trans ((le_div_iff₀ hw).2 (by linarith)) (le_max_right _ _))

theorem clip_inside {l w : ℝ} (hw : 0 < w) {x : UnitI} (h1 : l ≤ (x:ℝ)) (h2 : (x:ℝ) ≤ l+w) : w*(clip l w x : ℝ) = x-l := by
  change w*min 1 (max 0 ((↑x-l)/w)) = _
  rw [max_eq_right (div_nonneg (sub_nonneg.mpr h1) hw.le), min_eq_right ((div_le_iff₀ hw).2 (by linarith))]
  field_simp

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

theorem clip_decomp {r : ℝ} (hr : 0 < r) (hs : r < 1/2) (x : UnitI) : r*(low r x : ℝ)+(1-2*r)*(mid r x : ℝ)+r*(high r x : ℝ) = x := by
  unfold low mid high
  have hw : 0 < 1-2*r := by linarith
  by_cases hx : (x:ℝ) ≤ r
  · rw [clip_inside hr x.2.1 (by linarith),clip_lo hw hx,clip_lo hr (by linarith : (x:ℝ) ≤ 1-r),left_val]; ring
  · by_cases hy : (x:ℝ) ≤ 1-r
    · rw [clip_hi hr (by linarith : 0+r ≤ (x:ℝ)),clip_inside hw (by linarith) (by linarith),clip_lo hr hy,right_val,left_val]; ring
    · rw [clip_hi hr (by linarith : 0+r ≤ (x:ℝ)),clip_hi hw (by linarith : r+(1-2*r) ≤ (x:ℝ)),clip_inside hr (by linarith : 1-r ≤ (x:ℝ)) (by linarith [x.2.2]),right_val]; ring

theorem clip_endpoints {r : ℝ} (hr : 0 < r) (hs : r < 1/2) : low r left = left ∧ mid r left = left ∧ high r left = left ∧ low r right = right ∧ mid r right = right ∧ high r right = right := by
  refine ⟨clip_lo hr ?_,clip_lo (by linarith) ?_,clip_lo hr ?_,clip_hi hr ?_,clip_hi (by linarith) ?_,clip_hi hr ?_⟩ <;> simp only [left_val,right_val] <;> linarith

namespace OMA.S_arxiv_2602_06918
lemma affinePlaneGood {a : ℝ} (ha : 0 ≤ a) (hA : a ≤ 1) (b : ℝ) : GoodPlane (fun x y => max 0 (a*(x+y)+b)) := by
  constructor
  · intro x X y h
    apply pospart_increment <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h)]
  · intro x y Y h
    apply pospart_increment <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h)]
  · intro x X y Y hx hy
    have H := max_zero_add_rect (a*(x+y)+b) (a*(X-x)) (a*(Y-y)) (mul_nonneg ha (sub_nonneg.mpr hx)) (mul_nonneg ha (sub_nonneg.mpr hy))
    rw [show a*(x+y)+b+a*(X-x) = a*(X+y)+b by ring, show a*(x+y)+b+a*(Y-y) = a*(x+Y)+b by ring, show a*(X+y)+b+a*(Y-y) = a*(X+Y)+b by ring] at H
    exact H
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma planeCDF_copula {a b : ℝ} (ha : 0 ≤ a) (hA : a ≤ 1) (hb : 1-2*a ≤ b) : Copula (planeCDF a b) := by
  refine ⟨planeCDF_left a b, planeCDF_right hA hb, ?_⟩
  intro x X y Y hx hy
  have h := (affinePlaneGood ha hA b).swap.capX.swap.capX.rect x.val X.val y.val Y.val hx hy
  simpa only [planeCDF, ContinuousMap.coe_mk, min_assoc] using h
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

theorem transform_copula {r a : ℝ} (hr : 0 < r) (hs : r < 1/2) (ha : 0 ≤ a) (ha' : a ≤ r) {F : CDF} (hf : Copula F) : Copula (transform r a F) := by
  rcases clip_endpoints hr hs with ⟨l,m,h,L,M,H⟩
  refine ⟨fun x => ?_,fun x => ?_,fun x y z w hxy hzw => ?_⟩
  · simp [transform,l,m,h,copula_left_zero F hf,copula_left_second_zero F hf]
  · simp only [transform, ContinuousMap.coe_mk, L,M,H,copula_right_value F hf,copula_right_second_value F hf]
    constructor <;> linarith [clip_decomp hr hs x]
  · have monoL : Monotone (low r) := clip_mono hr
    have monoM : Monotone (mid r) := clip_mono (by linarith)
    have monoH : Monotone (high r) := clip_mono hr
    have aux (f g : UnitI → UnitI) (u : Monotone f) (v : Monotone g) (k : ℝ) (hk : 0 ≤ k) := mul_le_mul_of_nonneg_left (hf.2.2 _ _ _ _ (u hxy) (v hzw)) hk
    simp only [transform, ContinuousMap.coe_mk]
    linarith [aux _ _ monoL monoL (r-a) (by linarith),aux _ _ monoH monoH (r-a) (by linarith),aux _ _ monoM monoM (1-2*r) (by linarith),aux _ _ monoL monoH a ha,aux _ _ monoH monoL a ha]

namespace OMA.S_arxiv_2602_06918
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
lemma planeCDF_copula_zero : Copula (planeCDF 1 0) := by
  apply planeCDF_copula (a := (1 : ℝ)) (b := 0)
  · norm_num
  · norm_num
  · norm_num
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

open OMA.S_arxiv_2602_06918 Set

theorem copula_closed_set : IsClosed {F : CDF | Copula F} := by
  change IsClosed {F : CDF | _ ∧ _ ∧ _}
  simp only [setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter | intro i | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

theorem copula_convex_set : Convex ℝ {F : CDF | Copula F} := by
  intro F hF G hG a b ha hb hab
  change Copula F at hF
  change Copula G at hG
  refine ⟨fun x => ?_, fun x => ?_, fun x y z w hxy hzw => ?_⟩
  · simp [hF.1 x, hG.1 x]
  · simp [hF.2.1 x, hG.2.1 x, ← add_mul, hab]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hF.2.2 x y z w hxy hzw) ha, mul_le_mul_of_nonneg_left (hG.2.2 x y z w hxy hzw) hb]

open OMA.S_arxiv_2602_06918 Set

open OMA.S_arxiv_2602_06918 Set

theorem transform_one_sided {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F G : CDF} (hf : Copula F) (hg : Copula G) (x y : UnitI) : transform r (r/2) F (x,y) - transform r (r/2) G (x,y) ≤ (1-r)*dist F G := by
  have B (u v : UnitI) (k : ℝ) (hk : 0 ≤ k) : k*(F (u,v)-G (u,v)) ≤ k*dist F G := by
    apply mul_le_mul_of_nonneg_left _ hk
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f:=F) (g:=G) (u,v)))
  have bM := B (mid r x) (mid r y) (1-2*r) (by linarith)
  have bL := B (low r x) (low r y) (r/2) (by linarith)
  have bLH := B (low r x) (high r y) (r/2) (by linarith)
  have bH := B (high r x) (high r y) (r/2) (by linarith)
  have bHL := B (high r x) (low r y) (r/2) (by linarith)
  by_cases hx : (x:ℝ) ≤ 1-r
  · have e : high r x = left := clip_lo hr hx
    simp only [transform,ContinuousMap.coe_mk,e,copula_left_zero F hf,copula_left_zero G hg]
    linarith
  · have e : low r x = right := clip_hi hr (by linarith)
    simp only [transform,ContinuousMap.coe_mk,e,copula_right_value F hf,copula_right_value G hg]
    linarith

open OMA.S_arxiv_2602_06918 Set

theorem transform_contract_bound {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F G : CDF} (hf : Copula F) (hg : Copula G) : dist (transform r (r/2) F) (transform r (r/2) G) ≤ (1-r)*dist F G := by
  apply (ContinuousMap.dist_le (mul_nonneg (by linarith) dist_nonneg)).2
  rintro ⟨x,y⟩
  rw [Real.dist_eq,abs_le]
  have h := transform_one_sided hr hs hg hf x y
  rw [dist_comm G F] at h
  exact ⟨by linarith, transform_one_sided hr hs hf hg x y⟩

theorem exists_invariant_copula {r : ℝ} (hr : 0 < r) (hs : r < 1/2) : ∃ F : CDF, Copula F ∧ transform r (r/2) F = F := by
  let S : Set CDF := {F | Copula F}
  letI : IsClosed S := copula_closed_set
  letI : Nonempty S := ⟨⟨_,planeCDF_copula_zero⟩⟩
  let T : S → S := fun F => ⟨transform r (r/2) F, transform_copula hr hs (by linarith) (by linarith) F.property⟩
  let K : NNReal := ⟨1-r,by linarith⟩
  have hT : ContractingWith K T := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul (fun F G => transform_contract_bound hr hs F.property G.property)⟩
    change 1-r < (1:ℝ)
    linarith
  let F := hT.fixedPoint T
  exact ⟨F.val,F.property,congrArg Subtype.val hT.fixedPoint_isFixedPt⟩

namespace OMA.S_arxiv_2602_06918

lemma planeCDF_diag_zero {a t : ℝ} (ha : 0 ≤ a) (x : UnitI) (hx : (x:ℝ) ≤ t) : planeCDF a (-(2*a*t)) (x,x) = 0 := by
  change min (min (x:ℝ) x) (max 0 _) = 0
  rw [min_self, max_eq_left (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hx)]), min_eq_right x.property.1]

lemma planeCDF_diag_pos {a t : ℝ} (ha : 0 < a) (x : UnitI) (hx : t < (x:ℝ)) (hx' : 0 < (x:ℝ)) : 0 < planeCDF a (-(2*a*t)) (x,x) := by
  change 0 < min (min (x:ℝ) x) (max 0 _)
  exact lt_min (lt_min hx' hx') (lt_max_of_lt_right (by nlinarith [mul_pos ha (sub_pos.mpr hx)]))

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma planeCDF_indep_seq {a : ℝ} (ha : 0 < a) (t : ℕ → UnitI) (ht : StrictMono t) : LinearIndependent ℝ (fun i => planeCDF a (-(2*a*(t i : ℝ)))) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let x := t (i+1)
    have hx : (t i : ℝ) < (x : ℝ) := ht (Nat.lt_succ_self i)
    have he := congrArg (fun F : CDF => F (x,x)) h
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (planeCDF_diag_pos ha x hx (lt_of_le_of_lt (t i).property.1 hx)))
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj, zero_mul]
      · rw [planeCDF_diag_zero ha.le x (ht.monotone (Nat.succ_le_of_lt hgt)), mul_zero]
    · exact fun hn => False.elim (hn hi)

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma scaled_add_le_lp {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((2:ℝ)^p⁻¹ / 2)*(u+v) ≤ (u^p+v^p)^p⁻¹ := by
  have H := (convexOn_rpow hp).2 (show u ∈ Set.Ici (0:ℝ) from hu) (show v ∈ Set.Ici (0:ℝ) from hv) (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at H
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) H (inv_nonneg.mpr (by linarith : 0 ≤ p))
  rw [Real.rpow_rpow_inv (by positivity) (by linarith)] at H'
  calc
    _ = (2:ℝ)^p⁻¹ * ((1/2:ℝ)*u+(1/2:ℝ)*v) := by ring
    _ ≤ (2:ℝ)^p⁻¹ * ((1/2:ℝ)*u^p+(1/2:ℝ)*v^p)^p⁻¹ := mul_le_mul_of_nonneg_left H' (by positivity)
    _ = _ := by rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma coord_le_lp_aux {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) : u ≤ (u^p+v^p)^p⁻¹ := by
  calc u = (u^p)^p⁻¹ := (Real.rpow_rpow_inv hu (by linarith)).symm
       _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_nonneg hv p]) (by positivity)
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma threshold_seq {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (h : l < u) : ∃ t : ℕ → UnitI, StrictMono t ∧ ∀ n, l ≤ (t n : ℝ) ∧ (t n : ℝ) ≤ u := by
  let f (n : ℕ) : ℝ := u-(u-l)/((n:ℝ)+1)
  have hle (n : ℕ) : l ≤ f n := by
    dsimp [f]
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (Nat.cast_nonneg (α := ℝ) n)]
  have hge (n : ℕ) : f n ≤ u := by
    dsimp [f]
    linarith [div_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (n:ℝ)+1 by positivity)]
  refine ⟨fun n => ⟨f n,hl.trans (hle n),(hge n).trans hu⟩, ?_,fun n => ⟨hle n,hge n⟩⟩
  intro i j hij
  change f i < f j
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_left (sub_pos.mpr h) (by positivity)
  norm_num [Nat.cast_add, Nat.cast_one]
  exact_mod_cast hij

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma lp_diag_value {q : ℝ} (hq : 0 < q) (x y : UnitI) : lp q (x,x) (y,y) = (2:ℝ)^q⁻¹ * |(x:ℝ)-y| := by
  unfold lp
  rw [← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hq.ne', Real.rpow_one]

lemma sharp_of_diagonal {p : ℝ} (hp : 0 < p) {x y : UnitI} (hxy : x < y) {F : CDF} (hc : Copula F) (hl : Lip p F) (he : F (y,y)-F (x,x) = (2:ℝ)^p⁻¹ * ((y:ℝ)-x)) : F ∈ sharpClass p := by
  have hpos : 0 < (y:ℝ)-x := sub_pos.mpr hxy
  have hs : 1 < (2:ℝ)^p⁻¹ := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hp)
  refine ⟨hc,hl,?_,?_⟩
  · intro q hq hL
    have H := hL (y,y) (x,x)
    rw [he, lp_diag_value (hp.trans hq), abs_of_pos hpos, abs_of_pos (mul_pos (by positivity) hpos)] at H
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (inv_lt_inv₀ (hp.trans hq) hp |>.2 hq)) hpos)
  · intro hL
    have H := hL (y,y) (x,x)
    simp only [he, abs_of_pos hpos, max_self, abs_of_pos (mul_pos (by positivity : 0 < (2:ℝ)^p⁻¹) hpos)] at H
    nlinarith [mul_pos (sub_pos.mpr hs) hpos]

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma planeCDF_lip {p : ℝ} (hp : 1 ≤ p) (b : ℝ) : Lip p (planeCDF ((2:ℝ)^p⁻¹ / 2) b) := by
  intro x y
  let a := (2:ℝ)^p⁻¹ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let d := lp p x y
  have h1 : |(x.1:ℝ)-y.1| ≤ d := coord_le_lp_aux hp (abs_nonneg _) (abs_nonneg _)
  have h2 : |(x.2:ℝ)-y.2| ≤ d := by
    dsimp [d,lp]; rw [add_comm]; exact coord_le_lp_aux hp (abs_nonneg _) (abs_nonneg _)
  have h3 : |(a*((x.1:ℝ)+x.2)+b) - (a*((y.1:ℝ)+y.2)+b)| ≤ d := by
    rw [show (a*((x.1:ℝ)+x.2)+b) - (a*((y.1:ℝ)+y.2)+b) = a*(((x.1:ℝ)-y.1)+((x.2:ℝ)-y.2)) by ring, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha).trans (scaled_add_le_lp hp (abs_nonneg _) (abs_nonneg _))
  change |min (min _ _) (max 0 (a*_+b)) - min (min _ _) (max 0 (a*_+b))| ≤ d
  rw [abs_sub_le_iff] at h1 h2 h3 ⊢
  grind
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
lemma rect_cop_nonneg {F : CDF} (h : Copula F) {x y : Square} (hx : x.1 ≤ y.1) (hy : x.2 ≤ y.2) : 0 ≤ rectangleMass x y F := by
  have H := h.2.2 _ _ _ _ hx hy
  rcases x with ⟨x,u⟩; rcases y with ⟨y,v⟩
  change 0 ≤ F (y,v) + F (x,u) - F (x,v) - F (y,u)
  dsimp at H; linarith
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
noncomputable def massBand (F : CDF) : Set CDF :=
  {G | Copula G ∧ ∀ x y : Square, x.1 ≤ y.1 → x.2 ≤ y.2 →
    rectangleMass x y F / 2 ≤ rectangleMass x y G ∧ rectangleMass x y G ≤ 2 * rectangleMass x y F}
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
lemma massBand_support {F G : CDF} (hG : G ∈ massBand F) : copulaSupport G = copulaSupport F := by
  ext x
  constructor <;> intro h t ht
  all_goals
    let l : Square := (lower x.1 t ht,lower x.2 t ht)
    let u : Square := (upper x.1 t ht,upper x.2 t ht)
    have hlu (w : UnitI) : lower w t ht ≤ upper w t ht := by
      change max 0 (_-t) ≤ min 1 (_+t)
      have := w.property.1; have := w.property.2; grind
    have H := hG.2 l u (hlu _) (hlu _)
    specialize h t ht
    change 0 < rectangleMass l u _ at h ⊢
    linarith [H.1,H.2]
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma sharp_plane_family {p : ℝ} (hp : 1 ≤ p) : ∃ x y : UnitI, x < y ∧ ∃ F : ℕ → CDF, LinearIndependent ℝ F ∧ ∀ n, Copula (F n) ∧ Lip p (F n) ∧ F n (y,y)-F n (x,x) = (2:ℝ)^p⁻¹ * ((y:ℝ)-x) := by
  let s := (2:ℝ)^p⁻¹
  have h1 : 1 < s := Real.one_lt_rpow (by norm_num) (inv_pos.mpr (by linarith))
  have h2 : s ≤ 2 := by
    calc s ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hp)
         _ = _ := Real.rpow_one _
  let d := (s-1)/16
  have hd : 0 < d := by dsimp [d]; linarith
  have hD : 5*d ≤ 1 := by dsimp [d]; linarith
  let x : UnitI := ⟨4*d,by constructor <;> linarith⟩
  let y : UnitI := ⟨5*d,by constructor <;> linarith⟩
  obtain ⟨t,ht,H⟩ := threshold_seq (l:=3*d) (u:=4*d) (by linarith) (by linarith) (by linarith)
  refine ⟨x,y,show 4*d < 5*d by linarith,_, planeCDF_indep_seq (a:=s/2) (by linarith) t ht, ?_⟩
  intro n
  obtain ⟨hl,hu⟩ := H n
  have hst : s*(t n:ℝ) ≤ s-1 := by
    have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith)
    have h' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*d by linarith)
    dsimp [d] at h h'; linarith
  refine ⟨planeCDF_copula (by linarith) (by linarith) (by linarith),planeCDF_lip hp _,?_⟩
  have ev (z : UnitI) (hz : 4*d ≤ (z:ℝ)) (hZ : (z:ℝ) ≤ 5*d) : planeCDF (s/2) (-(2*(s/2)*(t n:ℝ))) (z,z) = s*((z:ℝ)-t n) := by
    change min (min (z:ℝ) z) (max 0 _) = _
    rw [min_self, show s/2*((z:ℝ)+z)+ -(2*(s/2)*(t n:ℝ)) = s*((z:ℝ)-t n) by ring, max_eq_right (mul_nonneg (by linarith) (by linarith)), min_eq_right]
    calc s*((z:ℝ)-t n) ≤ 2*((z:ℝ)-t n) := mul_le_mul_of_nonneg_right h2 (by linarith)
         _ ≤ _ := by linarith
  rw [ev x (by rfl) (show 4*d ≤ 5*d by linarith), ev y (show 4*d ≤ 5*d by linarith) (by rfl)]
  change s*((y:ℝ)-t n)-s*((x:ℝ)-t n) = s*((y:ℝ)-x)
  ring

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
lemma rect_cont (x y : Square) : Continuous (rectangleMass x y) := by
  change Continuous (fun G : CDF => G y + G x - G (x.1,y.2) - G (y.1,x.2))
  fun_prop
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
lemma massBand_closed (F : CDF) : IsClosed (massBand F) := by
  change IsClosed ({G : CDF | Copula G} ∩ {G | ∀ x y : Square, x.1 ≤ y.1 → x.2 ≤ y.2 → rectangleMass x y F / 2 ≤ rectangleMass x y G ∧ rectangleMass x y G ≤ 2 * rectangleMass x y F})
  apply copula_closed_set.inter
  simp only [setOf_forall]
  repeat apply isClosed_iInter; intro
  exact (isClosed_le continuous_const (rect_cont _ _)).inter (isClosed_le (rect_cont _ _) continuous_const)
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
open Set
lemma massBand_convex (F : CDF) : Convex ℝ (massBand F) := by
  intro G hG H hH a b ha hb hab
  refine ⟨copula_convex_set hG.1 hH.1 ha hb hab, ?_⟩
  intro x y hx hy
  have h₁ := hG.2 x y hx hy; have h₂ := hH.2 x y hx hy
  simp only [map_add,map_smul,smul_eq_mul]
  constructor
  · calc _ = a*(rectangleMass x y F/2) + b*(rectangleMass x y F/2) := by rw [← add_mul,hab,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
  · calc _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
         _ = _ := by rw [← add_mul,hab,one_mul]
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

open Set

lemma lip_closed (p : ℝ) : IsClosed {F : CDF | Lip p F} := by
  simp only [Lip, setOf_forall]
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro y
  exact isClosed_le (by fun_prop) continuous_const

lemma lip_convex (p : ℝ) : Convex ℝ {F : CDF | Lip p F} := by
  intro F h G k a b ha hb hab x y
  have h1 := h x y
  have h2 := k x y
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [show a*F x+b*G x-(a*F y+b*G y) = a*(F x-F y)+b*(G x-G y) by ring]
  calc _ ≤ _ := abs_add_le _ _
       _ = a*|F x-F y|+b*|G x-G y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
       _ ≤ a*lp p x y+b*lp p x y := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
       _ = _ := by rw [← add_mul, hab, one_mul]

lemma sharp_spaceable (p : ℝ) (hp : 1 ≤ p) : Spaceable (sharpClass p) := by
  obtain ⟨x,y,hxy,F,hF,H⟩ := sharp_plane_family hp
  let c := (2:ℝ)^p⁻¹ * ((y:ℝ)-x)
  let E := {G : CDF | G (y,y)-G (x,x) = c}
  have hE : IsClosed E := isClosed_eq (by fun_prop) continuous_const
  have kE : Convex ℝ E := by
    intro f hf g hg a b ha hb hab
    change f (y,y)-f (x,x) = c at hf
    change g (y,y)-g (x,x) = c at hg
    change (a • f + b • g) (y,y)-(a • f + b • g) (x,x) = c
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linear_combination a*hf + b*hg + c*hab
  refine ⟨{G | Copula G} ∩ ({G | Lip p G} ∩ E), copula_closed_set.inter ((lip_closed p).inter hE),copula_convex_set.inter ((lip_convex p).inter kE), ?_, F,hF,H⟩
  intro G h
  exact sharp_of_diagonal (by linarith) hxy h.1 h.2.1 h.2.2

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

noncomputable def cornerPt (r : ℝ) (hr : 0 < r) (hs : r < 1/2) (n : ℕ) : UnitI := ⟨r^n, pow_nonneg hr.le _, pow_le_one₀ hr.le (by linarith)⟩

lemma transform_corner {r a : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hF : Copula F) (n : ℕ) :
    let z := cornerPt r hr hs
    transform r a F (z (n+1),z (n+1)) = (r-a)*F (z n,z n) := by
  let z := cornerPt r hr hs
  have hz : (z (n+1):ℝ) ≤ r := by
    change r^(n+1) ≤ r
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right (z n).property.2 hr.le, show (z n:ℝ)=r^n by rfl]
  have hl : low r (z (n+1)) = z n := by
    apply Subtype.ext
    have h := clip_inside (l:=0) hr (z (n+1)).property.1 (by linarith : (z (n+1):ℝ) ≤ 0+r)
    change r*(low r (z (n+1)):ℝ) = r^(n+1)-0 at h
    rw [pow_succ] at h
    change _ = r^n
    nlinarith
  have hm : mid r (z (n+1)) = left := clip_lo (by linarith) hz
  have hh : high r (z (n+1)) = left := clip_lo hr (by linarith)
  change (r-a)*F (_,_) + a*F (_,_) + (1-2*r)*F (_,_) + a*F (_,_) + (r-a)*F (_,_) = _
  change (r-a)*F (low r (z (n+1)),low r (z (n+1))) + a*F (low r (z (n+1)),high r (z (n+1))) + (1-2*r)*F (mid r (z (n+1)),mid r (z (n+1))) + a*F (high r (z (n+1)),low r (z (n+1))) + (r-a)*F (high r (z (n+1)),high r (z (n+1))) = _
  rw [hl,hm,hh,(hF.1 _).2,(hF.1 _).1,(hF.1 _).1]; ring

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
noncomputable def cellRect (x y : Square) (F : CDF) (u v : UnitI → UnitI) := rectangleMass (u x.1,v x.2) (u y.1,v y.2) F
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma transform_rect (r a : ℝ) (x y : Square) (F : CDF) :
  rectangleMass x y (transform r a F) =
    (r-a)*cellRect x y F (low r) (low r) + a*cellRect x y F (low r) (high r) + (1-2*r)*cellRect x y F (mid r) (mid r) + a*cellRect x y F (high r) (low r) + (r-a)*cellRect x y F (high r) (high r) := by
  dsimp [rectangleMass,transform,cellRect]; ring
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma cornerPt_zero {r : ℝ} (hr : 0 < r) (hs : r < 1/2) : cornerPt r hr hs 0 = right := by
  apply Subtype.ext
  simp [cornerPt, right]

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma orbit_corner_values {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hf : Copula F) (hfix : transform r (r/2) F = F) {G : ℕ → CDF} (hc : ∀ n, Copula (G n)) (h0 : G 0 = transform r (r/4) F) (hstep : ∀ n, G (n+1) = transform r (r/2) (G n)) :
    let z := cornerPt r hr hs
    ∀ k n, G n (z k,z k) = (r/2)^k * (if n < k then (3/2 : ℝ) else 1) := by
  intro z
  have hz : z 0 = right := cornerPt_zero hr hs
  have h1 (g : CDF) (h : Copula g) : g (z 0,z 0) = 1 := by rw [hz,(h.2.1 _).1]; rfl
  have hF (k : ℕ) : F (z k,z k) = (r/2)^k := by
    induction k with
    | zero => simpa using h1 F hf
    | succ k ih =>
      calc F (z (k+1),z (k+1)) = transform r (r/2) F (z (k+1),z (k+1)) := by rw [hfix]
           _ = _ := transform_corner hr hs hf k
           _ = _ := by rw [ih,pow_succ]; ring
  intro k
  induction k with
  | zero => intro n; simpa using h1 (G n) (hc n)
  | succ k ih =>
    intro n
    cases n with
    | zero => rw [h0,transform_corner hr hs hf]; change (r-r/4)*F (z k,z k) = _; rw [hF, pow_succ, if_pos (Nat.zero_lt_succ _)]; ring
    | succ n => rw [hstep, transform_corner hr hs (hc n)]; change (r-r/2)*G n (z k,z k) = _; rw [ih,pow_succ]; simp only [Nat.succ_lt_succ_iff]; ring

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma band_step {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F G : CDF} (hfix : transform r (r/2) F = F) (hG : G ∈ massBand F) : transform r (r/2) G ∈ massBand F := by
  refine ⟨transform_copula hr hs (by linarith) (by linarith) hG.1, ?_⟩
  intro x y hx hy
  have B (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) : cellRect x y F u v / 2 ≤ cellRect x y G u v ∧ cellRect x y G u v ≤ 2 * cellRect x y F u v := hG.2 _ _ (hu hx) (hv hy)
  have M (w : ℝ) (hw : 0 ≤ w) (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) := And.intro (mul_le_mul_of_nonneg_left (B u v hu hv).1 hw) (mul_le_mul_of_nonneg_left (B u v hu hv).2 hw)
  have hl : Monotone (low r) := clip_mono hr
  have hm : Monotone (mid r) := clip_mono (by linarith)
  have hh : Monotone (high r) := clip_mono hr
  conv_lhs => skip
  rw [← hfix, transform_rect, transform_rect]
  constructor <;> linarith only [(M (r/2) (by linarith) _ _ hl hl).1,(M (r/2) (by linarith) _ _ hl hh).1,(M (1-2*r) (by linarith) _ _ hm hm).1,(M (r/2) (by linarith) _ _ hh hl).1,(M (r/2) (by linarith) _ _ hh hh).1,(M (r/2) (by linarith) _ _ hl hl).2,(M (r/2) (by linarith) _ _ hl hh).2,(M (1-2*r) (by linarith) _ _ hm hm).2,(M (r/2) (by linarith) _ _ hh hl).2,(M (r/2) (by linarith) _ _ hh hh).2]
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918

lemma orbit_independent {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hf : Copula F) (hfix : transform r (r/2) F = F) {G : ℕ → CDF} (hc : ∀ n, Copula (G n)) (h0 : G 0 = transform r (r/4) F) (hstep : ∀ n, G (n+1) = transform r (r/2) (G n)) : LinearIndependent ℝ G := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  let z := cornerPt r hr hs
  have H (k : ℕ) : ∑ j ∈ s, g j * (if j < k then (3/2:ℝ) else 1) = 0 := by
    have h' := congrArg (fun f : CDF => f (z k,z k)) h
    simp only [ContinuousMap.sum_apply,ContinuousMap.zero_apply,ContinuousMap.smul_apply,smul_eq_mul] at h'
    have E := orbit_corner_values hr hs hf hfix hc h0 hstep
    change ∀ k n, G n (z k,z k) = _ at E
    simp only [E, mul_left_comm (g _) ((r/2)^k), ← Finset.mul_sum] at h'
    exact (mul_eq_zero.mp h').resolve_left (by positivity)
  have hd := sub_eq_zero.mpr ((H (i+1)).trans (H i).symm)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hd
  · simp at hd
    linarith
  · intro j hj hji
    have e : j < i+1 ↔ j < i := by omega
    simp [e]
  · exact fun hn => False.elim (hn hi)

end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
lemma band_init {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hf : Copula F) (hfix : transform r (r/2) F = F) : transform r (r/4) F ∈ massBand F := by
  refine ⟨transform_copula hr hs (by linarith) (by linarith) hf, ?_⟩
  intro x y hx hy
  have N (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) : 0 ≤ cellRect x y F u v := rect_cop_nonneg hf (hu hx) (hv hy)
  have hl : Monotone (low r) := clip_mono hr
  have hm : Monotone (mid r) := clip_mono (by linarith)
  have hh : Monotone (high r) := clip_mono hr
  have R (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) := mul_nonneg hr.le (N u v hu hv)
  have E := congrArg (rectangleMass x y) hfix
  rw [transform_rect] at E
  rw [transform_rect, ← E]
  constructor <;> linarith only [R _ _ hl hl, R _ _ hl hh, R _ _ hh hl, R _ _ hh hh, mul_nonneg (show 0 ≤ 1-2*r by linarith) (N _ _ hm hm)]
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
noncomputable def varyOrbit (r : ℝ) (F : CDF) : ℕ → CDF
  | 0 => transform r (r/4) F
  | n+1 => transform r (r/2) (varyOrbit r F n)
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
end
end OMA.S_arxiv_2602_06918

namespace OMA.S_arxiv_2602_06918
section
open OMA.S_arxiv_2602_06918 Set
end
end OMA.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06918.main := by
  refine ⟨?_,sharp_spaceable⟩
  intro r hr hs
  obtain ⟨F,hf,hfix⟩ := exists_invariant_copula hr hs
  have hm (n : ℕ) : varyOrbit r F n ∈ massBand F := by
    induction n with
    | zero => exact band_init hr hs hf hfix
    | succ n ih => exact band_step hr hs hfix ih
  refine ⟨F,hf,hfix,massBand F,massBand_closed F,massBand_convex F,?_,varyOrbit r F,orbit_independent hr hs hf hfix (fun n => (hm n).1) rfl (fun _ => rfl),hm⟩
  intro G hg
  exact ⟨hg.1,congrArg _ (massBand_support hg)⟩
