import OMAStatements.S_arxiv_2010_00945

namespace OMA.P_arxiv_2010_00945
open OMA.S_arxiv_2010_00945 Polynomial Filter
open scoped Topology Polynomial

private theorem flip (a z : Sphere) : chart a (chart a z) = z := by
  cases a <;> cases z <;> simp [chart, apply_ite] <;> split_ifs <;> simp_all [chart]

private theorem center (a : Sphere) : chart a a = some 0 := by cases a <;> simp [chart]
private theorem uncenter (a : Sphere) : chart a (some 0) = a := by cases a <;> simp [chart]

private theorem onto_or_const {g : Sphere → Sphere} (hg : RationalMap g) :
    Function.Surjective g ∨ ∃ c, ∀ x, g x = c := by
  classical
  rcases hg with h | ⟨d,p,q,hd,hp,hq,hcop,he⟩
  · exact Or.inr h
  left
  intro b
  let r := match b with
    | none => q
    | some v => p - C v * q
  have hit (z : Sphere) (hz : valAt d r z = 0) : g z = b := by
    rw [he]
    have h := hcop z
    cases b with
    | none => simpa [point,show valAt d q z = 0 from hz]
    | some v =>
      have heq : valAt d p z = v * valAt d q z := by
        cases z <;> simpa [r,valAt,sub_eq_zero] using hz
      have hne : valAt d q z ≠ 0 := by intro h0; simp [h0] at heq; tauto
      simp [point,hne,heq]
  by_cases hr : r.degree = 0
  · have hc := eq_C_of_natDegree_eq_zero (p := r) (Nat.eq_zero_of_le_zero
       (natDegree_le_of_degree_le (show r.degree ≤ (0:ℕ) from hr.le)))
    exact ⟨none,hit none (by change r.coeff d = 0; rw [hc, coeff_C]; simp [hd.ne'])⟩
  · obtain ⟨z,hz : r.eval z = 0⟩ := IsAlgClosed.exists_root r hr
    exact ⟨some z,hit (some z) hz⟩

private noncomputable def coord (f : Sphere → Sphere) (a : Sphere) (z : ℂ) : ℂ :=
  (chart (f a) (f (chart a (some z)))).getD 0

private theorem zero_coord (f : Sphere → Sphere) (a : Sphere) : coord f a 0 = 0 := by
  simp [coord, uncenter, center]

private theorem pr_scale {u v t : ℂ} (h : t ≠ 0) : point (u*t) (v*t) = point u v := by
  by_cases hv : v = 0 <;> simp [point,hv,h,mul_div_mul_right]

private noncomputable def localPoly (d : ℕ) (p : ℂ[X]) : Sphere → ℂ → ℂ
  | some a => fun z => p.eval (a-z)
  | none => (reflect d p).eval

private theorem local_analytic (d : ℕ) (p : ℂ[X]) (a : Sphere) :
    AnalyticAt ℂ (localPoly d p a) 0 := by
  cases a with
  | none => exact AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ trivial
  | some a =>
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p _ trivial).comp
      (show AnalyticAt ℂ (fun z : ℂ => a-z) 0 by fun_prop)

private theorem reflected {d : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ d) (z : ℂ) (hz : z ≠ 0) :
    p.eval z⁻¹ = (reflect d p).eval z * (z⁻¹)^d := by
  letI := invertibleOfNonzero (inv_ne_zero hz)
  symm
  simpa [invOf_eq_inv,eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d p hp

private theorem reg {f : Sphere → Sphere} (hf : RationalMap f) (a : Sphere) :
    AnalyticAt ℂ (coord f a) 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), chart (f a) (f (chart a (some z))) = some (coord f a z) := by
  rcases hf with ⟨c,hc⟩ | ⟨d,p,q,hd,hp,hq,hcop,he⟩
  · have he : coord f a = fun _ => 0 := by funext z; simp [coord, hc, center]
    simp [he,hc,center,analyticAt_const]
  let u := localPoly d p a
  let v := localPoly d q a
  have hua : AnalyticAt ℂ u 0 := local_analytic _ _ _
  have hva : AnalyticAt ℂ v 0 := local_analytic _ _ _
  have e0 (s : ℂ[X]) : localPoly d s a 0 = valAt d s a := by
    cases a <;> simp [localPoly,valAt,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]
  have huv : u 0 ≠ 0 ∨ v 0 ≠ 0 := by simpa [u,v,e0] using hcop a
  have hh (z : ℂ) : f (chart a (some z)) = point (u z) (v z) := by
    rw [he]
    cases a with
    | some a => rfl
    | none =>
      by_cases hz : z = 0
      · subst z; simp [u,v,localPoly,chart,valAt,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]
      · simp only [chart,hz,if_false,valAt,u,v,localPoly]
        rw [reflected p hp z hz,reflected q hq z hz,pr_scale (pow_ne_zero _ (inv_ne_zero hz))]
  have h0 := hh 0
  rw [uncenter] at h0
  by_cases hv : v 0 = 0
  · have hu := huv.resolve_right (not_not_intro hv)
    have hloc := hua.continuousAt.eventually_ne hu
    have ha : f a = none := by simpa [hv,point] using h0
    have H : ∀ᶠ z in 𝓝 0, chart (f a) (f (chart a (some z))) = some (v z / u z) := by
      filter_upwards [hloc] with z hz
      rw [ha,hh]
      by_cases h : v z = 0 <;> simp [point,h,chart,hz,div_ne_zero]
    have E : coord f a =ᶠ[𝓝 0] fun z => v z / u z := H.mono fun z hz => by simp [coord,hz]
    exact ⟨(hva.div hua hu).congr E.symm,H.mp (E.mono fun _ he' h' => he'.symm ▸ h')⟩
  · have hloc := hva.continuousAt.eventually_ne hv
    have ha : f a = some (u 0 / v 0) := by simpa [hv,point] using h0
    have H : ∀ᶠ z in 𝓝 0, chart (f a) (f (chart a (some z))) = some (u 0 / v 0 - u z / v z) := by
      filter_upwards [hloc] with z hz
      rw [ha,hh]
      simp [point,hz,chart]
    have E : coord f a =ᶠ[𝓝 0] fun z => u 0 / v 0 - u z / v z := H.mono fun z hz => by simp [coord,hz]
    exact ⟨(analyticAt_const.sub (hua.div hva hv)).congr E.symm,H.mp (E.mono fun _ he' h' => he'.symm ▸ h')⟩

private noncomputable def ram (f : Sphere → Sphere) (a : Sphere) : ℕ :=
  (analyticOrderAt (coord f a) 0).toNat

private theorem chain {f g : Sphere → Sphere} (hf : RationalMap f) (hg : RationalMap g) (a : Sphere) :
    ram (f ∘ g) a = ram f (g a) * ram g a := by
  obtain ⟨hg',hl⟩ := reg hg a
  have hf' := (reg hf (g a)).1
  have H : coord (f ∘ g) a =ᶠ[𝓝 0] coord f (g a) ∘ coord g a := by
    filter_upwards [hl] with z hz
    change _ = (chart _ (f (chart (g a) (some (coord g a z))))).getD 0
    rw [← hz,flip]
    rfl
  have h := (show AnalyticAt ℂ (coord f (g a)) (coord g a 0) by simpa [zero_coord] using hf').analyticOrderAt_comp hg'
  simpa [ram,analyticOrderAt_congr H,h,zero_coord] 

private def good (f : Sphere → Sphere) := Function.Surjective f ∧ ∀ a, Odd (ram f a)

private theorem good_comp {f g : Sphere → Sphere} (hf : RationalMap f) (hg : RationalMap g) :
    good (f ∘ g) ↔ good f ∧ good g := by
  constructor
  · rintro ⟨ho,h⟩
    have hs : Function.Surjective g := by
      rcases onto_or_const hg with h' | ⟨c,hc⟩
      · exact h'
      obtain ⟨x,hx⟩ := ho none
      obtain ⟨y,hy⟩ := ho (some 0)
      simp [Function.comp_apply,hc] at hx hy
      exact False.elim (by simp_all)
    simp_rw [chain hf hg,Nat.odd_mul] at h
    exact ⟨⟨Function.Surjective.of_comp ho,fun b => by obtain ⟨a,rfl⟩ := hs b; exact (h a).1⟩,
      hs,fun a => (h a).2⟩
  · rintro ⟨⟨hf',h1⟩,hg',h2⟩
    exact ⟨hf'.comp hg',fun a => by rw [chain hf hg,Nat.odd_mul]; exact ⟨h1 _,h2 _⟩⟩

private theorem cube_good : good (polynomialMap (X ^ 3)) := by
  have deg : (X ^ 3 : ℂ[X]).natDegree = 3 := by simp
  have hpow : analyticOrderAt (fun z : ℂ => z ^ 3) 0 = 3 := by
    simpa [Pi.pow_def] using analyticOrderAt_pow (n := 3) (f := id) (z₀ := (0:ℂ)) analyticAt_id
  constructor
  · intro b
    cases b with
    | none => exact ⟨none, by simp [polynomialMap, deg]⟩
    | some b =>
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 3) (by decide)
      exact ⟨some z,by simp [polynomialMap,hz]⟩
  · intro a
    cases a with
    | none =>
      have hh : coord (polynomialMap (X^3)) none = fun z : ℂ => z^3 := by
        funext z
        by_cases hz : z = 0 <;> simp [coord,chart,polynomialMap,deg,hz]
      norm_num [ram,hh,hpow,neg_pow,Nat.odd_iff]
    | some a =>
      have hh : coord (polynomialMap (X^3)) (some a) = fun z : ℂ => a^3 - (a-z)^3 := by
        funext z; simp [coord,chart,polynomialMap]
      by_cases ha : a = 0
      · subst a
        norm_num [ram,hh,hpow,neg_pow,Nat.odd_iff]
      · have hd : HasDerivAt (fun z : ℂ => a^3 - (a-z)^3) (3*a^2) 0 := by
          convert (hasDerivAt_const (0:ℂ) (a^3)).sub (((hasDerivAt_const (0:ℂ) a).sub (hasDerivAt_id (0:ℂ))).pow 3) using 1 <;> first | rfl | (simp <;> ring) | (ext z; simp; ring) | ring
        have han : AnalyticAt ℂ (fun z : ℂ => a^3 - (a-z)^3) 0 := by fun_prop
        have ho := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)))
        simp [ram,hh,show analyticOrderAt (fun z : ℂ => a^3-(a-z)^3) 0 = 1 by simpa using ho]

private theorem mixed_bad : ¬ good (polynomialMap (X ^ 3 + X ^ 2)) := by
  rintro ⟨_,h⟩
  have hh : coord (polynomialMap (X^3+X^2)) (some 0) = fun z : ℂ => z^2 * (z-1) := by
    funext z; simp [coord,chart,polynomialMap]; ring
  have hp : analyticOrderAt (fun z : ℂ => z^2) 0 = 2 := by
    simpa [Pi.pow_def] using analyticOrderAt_pow (n := 2) (f := id) (z₀ := (0:ℂ)) analyticAt_id
  have hlin : analyticOrderAt (fun z : ℂ => z-1) 0 = 0 := analyticOrderAt_id_sub_const_of_ne (by norm_num)
  have hmul := analyticOrderAt_mul (f := fun z : ℂ => z^2) (g := fun z : ℂ => z-1) (z₀ := (0:ℂ)) (by fun_prop) (by fun_prop)
  have hx := h (some 0)
  simp only [Pi.mul_def] at hmul
  norm_num [ram,hh,hmul,hp,hlin,Nat.odd_iff] at hx

private theorem poly_rational (p : ℂ[X]) : RationalMap (polynomialMap p) := by
  by_cases h : p.natDegree = 0
  · left
    refine ⟨some (p.eval 0),fun z => ?_⟩
    have hp := eq_C_of_natDegree_eq_zero h
    cases z <;> simp [polynomialMap,h]
    rw [hp]
    simp
  · right
    have hd := Nat.pos_of_ne_zero h
    have hlead : p.coeff p.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at h)
    refine ⟨p.natDegree,p,1,hd,le_rfl,by simp,?_,?_⟩
    · intro z
      cases z with
      | none => exact Or.inl hlead
      | some z => exact Or.inr (by simp [valAt])
    · intro z
      cases z <;> simp [polynomialMap,point,valAt,h,coeff_one]

theorem main : ∃ χ : (Sphere → Sphere) → ℂ,
    (∀ f g, RationalMap f → RationalMap g → χ (f ∘ g) = χ f * χ g) ∧
    ∃ p q : ℂ[X], p.natDegree = q.natDegree ∧
      RationalMap (polynomialMap p) ∧ RationalMap (polynomialMap q) ∧
      χ (polynomialMap p) ≠ χ (polynomialMap q) := by
  classical
  refine ⟨fun f => if good f then 1 else 0, ?_, X^3, X^3+X^2, ?_, poly_rational _, poly_rational _, ?_⟩
  · intro f g hf hg
    dsimp only
    rw [good_comp hf hg]
    split_ifs <;> simp_all
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
  · simp [cube_good,mixed_bad]

end OMA.P_arxiv_2010_00945

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00945.main := OMA.P_arxiv_2010_00945.main
