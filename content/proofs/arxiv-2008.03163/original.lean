import OMAStatements.S_arxiv_2008_03163

open OMA.S_arxiv_2008_03163 Set
open scoped BigOperators
namespace DOHProof
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
private abbrev V (n : ℕ) (X : Type*) := (Fin n → X) × (Fin n → X)
private def cost (z : V n X) : ℝ := ∑ i, (‖z.1 i‖+‖z.2 i‖)
private lemma csmul (r : ℝ) (z : V n X) : cost (r • z) = |r| * cost z := by
  simp only [cost, Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    ← mul_add,Finset.mul_sum]
private lemma cadd (z w : V n X) : cost (z+w) ≤ cost z + cost w := by
  simp only [cost,← Finset.sum_add_distrib,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  exact Finset.sum_le_sum (fun i _ => by linarith [norm_add_le (z.1 i) (w.1 i),norm_add_le (z.2 i) (w.2 i)])
private lemma cconv (r : ℝ) : Convex ℝ {z : V n X | cost z < r} := by
  intro z hz w hw a b ha hb hab
  change cost z < r at hz
  change cost w < r at hw
  change cost _ < r
  have h := cadd (a • z) (b • w)
  rw [csmul,csmul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  apply h.trans_lt
  have hz' := mul_le_mul_of_nonneg_left hz.le ha
  have hw' := mul_le_mul_of_nonneg_left hw.le hb
  rcases ha.eq_or_lt with e|e
  · subst a; simp_all
  · nlinarith [mul_lt_mul_of_pos_left hz e,congrArg (· * r) hab]
private def point (u : Fin n → X) (y : Fin n → X) (a b : Fin n → ℝ) : V n X :=
  (fun i => a i • u i + y i,fun i => b i • u i-y i)
private def C (u : Fin n → X) (w : X) : Set (V n X) :=
  {v | ∃ (y : Fin n → X) (a b : Fin n → ℝ) (t : ℝ), 0 ≤ t ∧
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧ (∑ i, y i) = t • w ∧
    (∑ i, (a i + b i))+2*t=1 ∧ point u y a b = v}
private lemma Cconv (u : Fin n → X) (w : X) : Convex ℝ (C u w) := by
  rintro _ ⟨y,a,b,t,ht,hab,hy,htot,rfl⟩ _ ⟨z,c,d,s,hs,hcd,hz,hsum,rfl⟩ A B hA hB hAB
  refine ⟨A • y+B • z,A • a+B • c,A • b+B • d,A*t+B*s,by positivity,?_,?_,?_,?_⟩
  · intro i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have := hab i; have := hcd i
    exact ⟨add_nonneg (mul_nonneg hA (hab i).1) (mul_nonneg hB (hcd i).1),
      add_nonneg (mul_nonneg hA (hab i).2) (mul_nonneg hB (hcd i).2)⟩
  · simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,← Finset.smul_sum,hy,hz,
      add_smul,mul_smul]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum] at *
    nlinarith [congrArg (A * ·) htot,congrArg (B * ·) hsum]
  · ext i <;> simp [point, add_smul,mul_smul,smul_add,smul_sub] <;> abel
private lemma Ccost {u : Fin n → X} (hu : ∀ i, ‖u i‖ = 1) {w : X} {η : ℝ}
    (hη : 0 ≤ η)
    (hw : ∀ (z : Fin n → X) (a b : Fin n → ℝ), (∑ i, z i)=w →
      (∀ i, 0 ≤ a i ∧ 0 ≤ b i) → (1-η)*((∑ i, (a i+b i))+2) ≤ cost (point u z a b))
    {v : V n X} (hv : v ∈ C u w) : 1-η ≤ cost v := by
  obtain ⟨z,a,b,t,ht,hab,hs,hm,rfl⟩ := hv
  rcases ht.eq_or_lt with he|hp
  · subst t
    have H : ∀ i, a i + b i ≤ ‖a i • u i+z i‖ + ‖b i • u i-z i‖ := by
      intro i
      have h := norm_add_le (a i • u i+z i) (b i • u i-z i)
      rw [show a i • u i+z i+(b i • u i-z i)=(a i+b i) • u i by rw [add_smul]; abel,
        norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hab i).1 (hab i).2),mul_one] at h
      exact h
    change 1-η ≤ ∑ i, (‖a i • u i+z i‖ + ‖b i • u i-z i‖)
    linarith [Finset.sum_le_sum (s:=Finset.univ) (fun i _ => H i)]
  · have h := hw (t⁻¹ • z) (t⁻¹ • a) (t⁻¹ • b) (by
      simp only [Pi.smul_apply,← Finset.smul_sum,hs,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]) (fun i => by
        simp only [Pi.smul_apply,smul_eq_mul]; exact ⟨mul_nonneg (inv_nonneg.mpr ht) (hab i).1,mul_nonneg (inv_nonneg.mpr ht) (hab i).2⟩)
    have e : point u (t⁻¹ • z) (t⁻¹ • a) (t⁻¹ • b) = t⁻¹ • point u z a b := by
      ext i <;> simp [point,mul_smul,smul_add,smul_sub]
    rw [e,csmul,abs_of_pos (inv_pos.mpr hp)] at h
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add,← Finset.mul_sum] at h
    have ht' := mul_le_mul_of_nonneg_left h ht
    field_simp [hp.ne'] at ht'
    nlinarith [congrArg ((1-η)* ·) hm]

private noncomputable def pos (i : Fin n) : X →L[ℝ] V n X :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => X) i)
private noncomputable def neg (i : Fin n) : X →L[ℝ] V n X :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => X) i)
private lemma posval (i : Fin n) (x : X) : pos i x = (Pi.single i x,0) := rfl
private lemma negval (i : Fin n) (x : X) : neg i x = (0,Pi.single i x) := rfl
private lemma costs (i : Fin n) (x : X) : cost (pos i x) = ‖x‖ ∧ cost (neg i x) = ‖x‖ := by
  simp [cost,posval,negval,Pi.single_apply,apply_ite]

private lemma extract [NeZero n] (u : Fin n → X) {w : X} (hw : ‖w‖=1)
    (L : V n X →L[ℝ] ℝ) {r : ℝ} (hLC : ∀ z ∈ C u w, r ≤ L z)
    (hLA : ∀ z, L z ≤ cost z) :
    ∃ (p m : Fin n → X →L[ℝ] ℝ) (g : X →L[ℝ] ℝ), ‖g‖ ≤ 1 ∧ r ≤ ‖g‖ ∧
    ∀ i, ‖p i‖ ≤ 1 ∧ ‖m i‖ ≤ 1 ∧ r ≤ p i (u i) ∧ r ≤ m i (u i) ∧
      p i - m i = (2:ℝ) • g := by
  classical
  let p (i : Fin n) := L.comp (pos i : X →L[ℝ] V n X)
  let m (i : Fin n) := L.comp (neg i : X →L[ℝ] V n X)
  let d (i : Fin n) := p i-m i
  have ns (i : Fin n) : ‖p i‖ ≤ 1 ∧ ‖m i‖ ≤ 1 := by
    have hn (e : X →L[ℝ] V n X) (he : ∀ x, cost (e x) = ‖x‖) : ‖L.comp e‖ ≤ 1 := by
      apply (L.comp e).opNorm_le_bound zero_le_one
      intro x; rw [Real.norm_eq_abs,one_mul,abs_le]
      have h1 := hLA (e x); have h2 := hLA (e (-x))
      rw [he] at h1
      rw [he,map_neg,map_neg,norm_neg] at h2
      exact ⟨by change -‖x‖ ≤ L (e x); linarith,h1⟩
    exact ⟨hn _ (fun x => (costs i x).1),hn _ (fun x => (costs i x).2)⟩
  have sl (i : Fin n) : r ≤ p i (u i) ∧ r ≤ m i (u i) := by
    have e (a b : Fin n → ℝ) (hab : ∀ j, 0 ≤ a j ∧ 0 ≤ b j) (hs : ∑ j, (a j+b j)=1) :
        r ≤ L (point u 0 a b) :=
      hLC _ ⟨0,a,b,0,le_rfl,hab,by simp,by simpa using hs,rfl⟩
    have hp := e (Pi.single i 1) 0 (by intro j; simp [Pi.single_apply]; split <;> norm_num) (by simp)
    have hm := e 0 (Pi.single i 1) (by intro j; simp [Pi.single_apply]; split <;> norm_num) (by simp)
    have ep : point u 0 (Pi.single i 1) 0 = pos i (u i) := by
      ext j <;> simp [point,posval,Pi.single_apply] <;> split <;> simp_all
    have em : point u 0 0 (Pi.single i 1) = neg i (u i) := by
      ext j <;> simp [point,negval,Pi.single_apply] <;> split <;> simp_all
    rw [ep] at hp; rw [em] at hm
    exact ⟨hp,hm⟩
  let ins (i : Fin n) := (pos i : X →L[ℝ] V n X)-neg i
  have app (i : Fin n) (v : X) : L (ins i v) = d i v := by simp [ins,d,p,m]
  have comb (i j : Fin n) (v : X) :
      r ≤ d i v - d j v + (1/2:ℝ)*d j w := by
    let y : Fin n → X := Pi.single i v-Pi.single j v+Pi.single j ((1/2:ℝ) • w)
    have h := hLC _ (show point u y 0 0 ∈ C u w from
      ⟨y,0,0,1/2,by norm_num,by simp,by simp [y,Finset.sum_add_distrib,Finset.sum_sub_distrib],
       by norm_num,rfl⟩)
    have he : point u y 0 0 = ins i v - ins j v + (1/2:ℝ) • ins j w := by
      ext k <;> simp [point,y,ins,posval,negval,Pi.single_apply] <;> split_ifs <;> simp <;> module
    rw [he,map_add,map_sub,map_smul,app,app,app,smul_eq_mul] at h
    exact h
  have de (i : Fin n) : d i = d 0 := by
    ext v
    by_contra h
    let c : ℝ := (r-((1/2:ℝ)*d 0 w)-1)/(d i v-d 0 v)
    have hc : c*(d i v-d 0 v)=r-(1/2)*d 0 w-1 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have H := comb i 0 (c • v)
    simp only [map_smul,smul_eq_mul] at H
    linarith [show c*(d i v-d 0 v)=c*d i v-c*d 0 v by ring]
  let g := (1/2:ℝ) • d 0
  have gn : ‖g‖ ≤ 1 := by
    simp only [g,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hd := norm_sub_le (p 0) (m 0)
    change (1/2)*‖p 0-m 0‖ ≤ 1
    linarith [(ns 0).1,(ns 0).2]
  have gr := comb 0 0 (0:X)
  have hl := g.le_opNorm w
  simp [hw,Real.norm_eq_abs] at hl
  have hg : r ≤ g w := by simpa [g] using gr
  refine ⟨p,m,g,gn, hg.trans ((le_abs_self _).trans hl),fun i => ⟨(ns i).1,(ns i).2,
    (sl i).1,(sl i).2,?_⟩⟩
  change d i = 2 • g
  rw [de]; simp [g,smul_smul]

end DOHProof

open DOHProof
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_03163.main := by
  classical
  intro X _ _ _ hD n u δ hu ε hε
  cases n with
  | zero =>
    obtain ⟨w,hw,_⟩ := hD 0 u (fun i => (hu i).1) 1 zero_lt_one
    obtain ⟨g,hg,-⟩ := exists_dual_vector ℝ w (by rw [hw]; norm_num)
    exact ⟨Fin.elim0,g,hg.le,by linarith,fun i => i.elim0⟩
  | succ n =>
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
    let η : ℝ := min 1 (min ε (δ j))/4
    have hη : 0 < η := div_pos (lt_min zero_lt_one (lt_min hε (hu j).2)) (by norm_num)
    have η1 : 4*η ≤ 1 := by dsimp [η]; linarith [min_le_left (1:ℝ) (min ε (δ j))]
    have ηε : 4*η ≤ ε := by dsimp [η]; linarith [(min_le_right (1:ℝ) (min ε (δ j))).trans (min_le_left _ _)]
    have ηδ (i) : 4*η ≤ δ i := by
      dsimp [η]; linarith [(min_le_right (1:ℝ) (min ε (δ j))).trans (min_le_right _ _),hj i (Finset.mem_univ _)]
    let r := 1-2*η
    have hr : 0 < r := by dsimp [r]; linarith
    obtain ⟨w,hw,how⟩ := hD _ u (fun i => (hu i).1) _ hη
    let A := {z : V (n+1) X | cost z < 1-η}
    have ho : IsOpen A := isOpen_lt (by unfold cost; fun_prop) continuous_const
    have dis : Disjoint A (C u w) := by
      apply Set.disjoint_left.mpr
      intro v hv hvc
      apply (not_lt_of_ge (Ccost (fun i => (hu i).1) hη.le
        (fun z a b hs hab => how _ id z a b hs hab) hvc)) hv
    obtain ⟨F,T,hA,hC⟩ := geometric_hahn_banach_open (s:=A) (t:=C u w) (cconv (n:=n+1) (X:=X) (1-η)) ho (Cconv u w) dis
    have hT : 0 < T := by
      have h := hA 0 (by change cost (0:V (n+1) X)<1-η; simp [cost]; linarith)
      simpa using h
    let L := (r/T) • F
    have lc (z) (hz : z ∈ C u w) : r ≤ L z := by
      change r ≤ (r/T)*F z
      have := mul_le_mul_of_nonneg_left (hC z hz) (div_pos hr hT).le
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    have la (z) : L z ≤ cost z := by
      apply le_of_forall_pos_le_add
      intro ξ hξ
      have hz : 0 ≤ cost z := Finset.sum_nonneg (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      let b := r/(cost z+ξ)
      have hb : 0 < b := div_pos hr (by positivity)
      have hbc : b*(cost z+ξ)=r := div_mul_cancel₀ _ (by positivity)
      have HA := hA (b • z) (by
        change cost (b • z) < 1-η
        rw [csmul,abs_of_pos hb]
        dsimp [r] at hbc; nlinarith [mul_pos hb hξ])
      rw [map_smul,smul_eq_mul] at HA
      change (r/T)*F z ≤ cost z+ξ
      have H := mul_lt_mul_of_pos_right HA (show 0 < cost z + ξ by positivity)
      rw [show b*F z*(cost z+ξ)=r*F z by rw [← hbc]; ring] at H
      rw [show r/T*F z=r*F z/T by ring]
      exact (div_le_iff₀ hT).mpr (by linarith)
    obtain ⟨p,m,g,hgn,hgr,hpm⟩ := extract u hw L lc la
    let f := fun i => (1/2:ℝ) • (p i + m i)
    refine ⟨f,g,hgn,by dsimp [r] at hgr; linarith,?_⟩
    intro i
    obtain ⟨pn,mn,pv,mv,eq⟩ := hpm i
    have fplus : f i+g=p i := by
      change (1/2:ℝ) • (p i+m i)+g=p i
      linear_combination (norm := module) (-1/2:ℝ) • eq
    have fminus : f i-g=m i := by
      change (1/2:ℝ) • (p i+m i)-g=m i
      linear_combination (norm := module) (1/2:ℝ) • eq
    have fn : ‖f i‖ ≤ 1 := by
      dsimp [f]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith [norm_add_le (p i) (m i)]
    have fl : r ≤ f i (u i) := by
      change r ≤ (1/2:ℝ)*(p i (u i)+m i (u i)); linarith
    rw [fplus,fminus]
    exact ⟨⟨fn,by dsimp [r] at fl; linarith [ηδ i]⟩,⟨pn,by dsimp [r] at pv; linarith [ηδ i]⟩,
      ⟨mn,by dsimp [r] at mv; linarith [ηδ i]⟩⟩
