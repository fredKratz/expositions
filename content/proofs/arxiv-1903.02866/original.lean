import OMAStatements.S_arxiv_1903_02866

open OMA.S_arxiv_1903_02866
open scoped BigOperators
namespace CoveringGeometry

def H1 : Prop :=
  ∀ (d : ℕ) (V : Finset (Fin d → ℤ)) (p : Fin d → ℤ),
    toReal p ∈ interior (convexHull ℝ (toReal '' (V : Set (Fin d → ℤ)))) →
    ∀ x : Fin d → ℝ, ∃ a : ↥V → ℝ, (∀ i, 0 ≤ a i) ∧
      x = ∑ i : ↥V, a i • toReal (i.val - p)

def H2 : Prop :=
  ∀ (d : ℕ) (I : Type) [Fintype I] (u : I → Fin d → ℤ)
    (L : Submodule ℝ (Fin d → ℝ)),
    (∀ x : Fin d → ℝ, ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • toReal (u i)) →
    (∃ W : Set (Fin d → ℤ), L = Submodule.span ℝ (toReal '' W)) → L ≠ ⊤ →
    ∃ (s : ℕ) (v : Fin (s+1) → I) (L' : Submodule ℝ (Fin d → ℝ)),
      0 < s ∧ Module.finrank ℝ L' = Module.finrank ℝ L + s ∧
      (∃ W : Set (Fin d → ℤ), L' = Submodule.span ℝ (toReal '' W)) ∧
      (∀ x ∈ L', ∃ a : Fin (s+1) → ℝ, x - ∑ i, a i • toReal (u (v i)) ∈ L) ∧
      ∃ w : Fin (s+1) → ℕ, (∀ i, 0 < w i) ∧ ∑ i, (w i : ℝ) • toReal (u (v i)) ∈ L

end CoveringGeometry

namespace OMA.S_arxiv_1903_02866

theorem rounding_floor_count (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : x < (n : ℝ) + 1) :
    (∑ k : Fin n, if (k.val : ℝ) + 1 ≤ x then (1 : ℝ) else 0) = (⌊x⌋ : ℝ) := by
  induction n with
  | zero =>
    have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx,by simpa using hn⟩
    simp [hf]
  | succ n ih =>
    by_cases h : x < (n : ℝ) + 1
    · rw [Fin.sum_univ_castSucc]
      simpa [not_le.mpr h] using ih h
    · have hle := le_of_not_gt h
      have top : ⌊x⌋ = (n : ℤ) + 1 := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast hle, by push_cast; simpa using hn⟩
      have all (k : Fin (n+1)) : (k.val : ℝ) + 1 ≤ x := by
        have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
        have hkr : (k.val : ℝ) ≤ n := by exact_mod_cast hkn
        linarith
      simp [all,top]

theorem rounding_jump_sum (n : ℕ) (hn : 0 < n) (b : ℝ) :
    (∑ k : Fin n, ((k.val : ℝ) + 1 - b) / n) = ((n : ℝ) + 1) / 2 - b := by
  have triangular (r : ℕ) :
      (∑ k : Fin r, ((k.val : ℝ) + 1)) = (r : ℝ) * (r+1) / 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      rw [ih]
      ring
  rw [← Finset.sum_div,Finset.sum_sub_distrib,triangular]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem rounding_pair_count {κ : Type*} [Fintype κ] (t : κ → ℝ) :
    (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) + 1) ≤
      2 * ∑ u : κ, ∑ v : κ, (if t v ≤ t u then (1 : ℝ) else 0) := by
  classical
  let C (u v : κ) : ℝ := if t v ≤ t u then 1 else 0
  have each (u v : κ) : 1 + (if u = v then (1 : ℝ) else 0) ≤ C u v + C v u := by
    by_cases e : u = v
    · subst v; simp [C]
    · by_cases s : t v ≤ t u
      · by_cases r : t u ≤ t v <;> simp [C,e,s,r]
      · simp [C,e,s,le_of_lt (lt_of_not_ge s)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset κ))
    (fun u _ => Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun v _ => each u v))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hsum
  have rev : (∑ u : κ, ∑ v : κ, C v u) = ∑ u : κ, ∑ v : κ, C u v := Finset.sum_comm
  rw [rev] at hsum
  change _ ≤ 2 * ∑ u : κ, ∑ v : κ, C u v
  nlinarith

theorem weighted_fract_rounding {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ t : ℝ, ∑ i, Int.fract (a i + (w i : ℝ) * t) ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
  classical
  let J := Σ i, Fin (w i)
  let _ : Nonempty J := ⟨⟨Classical.arbitrary ι, ⟨0, hw _⟩⟩⟩
  let d (i : ι) := Int.fract (a i)
  let time (z : J) : ℝ := ((z.2.val : ℝ) + 1 - d z.1) / (w z.1 : ℝ)
  let W : ℝ := Fintype.card J
  let C (u v : J) : ℝ := if time v ≤ time u then 1 else 0
  have hW : (∑ i, (w i : ℝ)) = W := by simp [W,J,Fintype.card_sigma]
  have hwR (i : ι) : 0 < (w i : ℝ) := by exact_mod_cast hw i
  have tpos (z : J) : 0 < time z := by
    apply div_pos _ (hwR _)
    have hd : d z.1 < 1 := Int.fract_lt_one _
    have hk : 0 ≤ (z.2.val : ℝ) := by positivity
    linarith
  have ttop (z : J) : time z ≤ 1 := by
    apply (div_le_iff₀ (hwR _)).2
    have hk : z.2.val + 1 ≤ w z.1 := z.2.isLt
    have hR : (z.2.val : ℝ) + 1 ≤ w z.1 := by exact_mod_cast hk
    have hd : 0 ≤ d z.1 := Int.fract_nonneg _
    linarith
  have ts : (∑ z : J, time z) = (W + Fintype.card ι) / 2 - ∑ i, d i := by
    change (∑ z : Σ i, Fin (w i), time z) = _
    rw [Fintype.sum_sigma]
    simp only [time,rounding_jump_sum _ (hw _), Finset.sum_sub_distrib,
      ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,hW]
  have frac (u : J) (i : ι) :
      Int.fract (a i + (w i : ℝ)*time u) =
      d i + (w i : ℝ)*time u - ∑ k : Fin (w i), C u ⟨i,k⟩ := by
    let x := d i + (w i : ℝ)*time u
    have h0 : 0 ≤ x := add_nonneg (Int.fract_nonneg _) (mul_nonneg (hwR i).le (tpos u).le)
    have h1 : x < (w i : ℝ) + 1 := by
      have hd : d i < 1 := Int.fract_lt_one _
      have hh := mul_le_mul_of_nonneg_left (ttop u) (hwR i).le
      dsimp [x]; linarith
    have transform (k : Fin (w i)) : C u ⟨i,k⟩ =
        (if (k.val : ℝ)+1 ≤ x then 1 else 0) := by
      dsimp [C,time,x]
      congr 1
      apply propext
      rw [div_le_iff₀ (hwR i)]
      constructor <;> intro h <;> linarith
    have hf : Int.fract (a i + (w i : ℝ) * time u) = Int.fract x := by
      apply Int.fract_eq_fract.mpr
      refine ⟨⌊a i⌋, ?_⟩
      change a i + (w i : ℝ)*time u - (d i + (w i : ℝ)*time u) = (⌊a i⌋ : ℝ)
      have hadd : d i + (⌊a i⌋ : ℝ) = a i := Int.fract_add_floor _
      linarith only [hadd]
    simp_rw [transform]
    rw [rounding_floor_count _ x h0 h1,hf]
    rfl
  let F (u : J) := ∑ i, Int.fract (a i + (w i : ℝ)*time u)
  have hF (u : J) : F u = (∑ i, d i) + W*time u - ∑ v : J, C u v := by
    dsimp only [F]
    simp_rw [frac]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hW]
    rw [← Fintype.sum_sigma]
  have total : (∑ u : J, F u) =
      W*(∑ i, d i) + W*((W+Fintype.card ι)/2 - ∑ i, d i) -
      ∑ u : J, ∑ v : J, C u v := by
    simp_rw [hF]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ts]
    simp [W]
  have pairs : W*(W+1) ≤ 2 * ∑ u : J, ∑ v : J, C u v := rounding_pair_count time
  by_contra! h
  have strict := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
    (fun u _ => h (time u))
  change (∑ _ : J, ((Fintype.card ι : ℝ)-1)/2) < ∑ u : J, F u at strict
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at strict
  change W * _ < _ at strict
  rw [total] at strict
  nlinarith

end OMA.S_arxiv_1903_02866

open OMA.S_arxiv_1903_02866
namespace CoveringGeometry

theorem scalar_retraction_mem {d : ℕ} {I : Type*} [Fintype I]
    (T : ℝ →ₗ[ℚ] ℝ) (u : I → Fin d → ℤ) (a : I → ℝ)
    (L : Submodule ℝ (Fin d → ℝ)) (W : Set (Fin d → ℤ))
    (hL : L = Submodule.span ℝ (toReal '' W))
    (h : ∑ i, a i • toReal (u i) ∈ L) :
    ∑ i, T (a i) • toReal (u i) ∈ L := by
  classical
  have scalar_int (x : ℝ) (z : ℤ) : T (x * (z : ℝ)) = T x * (z : ℝ) := by
    simpa [zsmul_eq_mul,mul_comm x,mul_comm (T x)] using (map_zsmul T z x)
  have stable (v : Fin d → ℝ) (hv : v ∈ L) :
      ∀ c : ℝ, (fun j => T (c * v j)) ∈ L := by
    rw [hL] at hv ⊢
    induction hv using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨z,hz,rfl⟩ := hv
        intro c
        have H := (Submodule.span ℝ (toReal '' W)).smul_mem (T c)
          (Submodule.subset_span (Set.mem_image_of_mem toReal hz))
        simpa only [toReal,scalar_int,Pi.smul_def,smul_eq_mul] using H
    | zero =>
        intro c
        simp only [Pi.zero_apply,mul_zero,map_zero]
        exact (Submodule.span ℝ (toReal '' W)).zero_mem
    | add x y hx hy ix iy =>
        intro c
        simpa only [Pi.add_apply,mul_add,map_add,Pi.add_def] using
          (Submodule.span ℝ (toReal '' W)).add_mem (ix c) (iy c)
    | smul r x hx ih =>
        intro c
        simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using ih (c*r)
  have H := stable _ h 1
  convert H using 1
  ext j
  simp [toReal, Finset.sum_apply, scalar_int]

theorem clear_positive_denominators {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 < q i) :
    ∃ (D : ℕ) (w : I → ℕ), 0 < D ∧ (∀ i, 0 < w i) ∧
      ∀ i, (w i : ℝ) = (D : ℝ) * (q i : ℝ) := by
  classical
  let E (i : I) := ∏ j ∈ Finset.univ.erase i, (q j).den
  let D := ∏ j, (q j).den
  let w (i : I) := E i * (q i).num.natAbs
  have numpos (i : I) := Rat.num_pos.mpr (hq i)
  have prodpos (s : Finset I) : 0 < ∏ j ∈ s, (q j).den :=
    Finset.prod_pos (fun j _ => (q j).pos)
  refine ⟨D,w,prodpos _, fun i => Nat.mul_pos (prodpos _)
    (Int.natAbs_pos.mpr (numpos i).ne'), ?_⟩
  intro i
  have hD : D = E i * (q i).den := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have hnum : (((q i).num.natAbs : ℕ) : ℝ) = ((q i).num : ℝ) := by
    exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z : ℝ))
      (Int.natAbs_of_nonneg (numpos i).le))
  have den : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
  rw [hD]
  simp only [w,Nat.cast_mul,hnum,Rat.cast_def]
  field_simp

theorem rational_circuit {d : ℕ} {I : Type*} [Fintype I]
    (u : I → Fin d → ℤ) (L : Submodule ℝ (Fin d → ℝ))
    (hL : ∃ W : Set (Fin d → ℤ), L = Submodule.span ℝ (toReal '' W))
    (a : I → ℝ) (hpos : ∀ i, 0 < a i) (hs : ∑ i, a i = 1)
    (h0 : ∑ i, a i • L.mkQ (toReal (u i)) = 0)
    (hi : AffineIndependent ℝ (fun i => L.mkQ (toReal (u i)))) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∑ i, (w i : ℝ) • toReal (u i) ∈ L := by
  classical
  let e := Algebra.linearMap ℚ ℝ
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective (fun x : ℚ => (x : ℝ))))
  let T := e.comp r
  have rf : r (1 : ℝ) = 1 := by
    have h := LinearMap.congr_fun hr 1
    simpa [e] using h
  have ht : T 1 = 1 := by simp [T,e,rf]
  obtain ⟨W,hW⟩ := hL
  have hm : ∑ i, a i • toReal (u i) ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ _ = 0
    simpa only [map_sum,map_smul] using! h0
  have htm := scalar_retraction_mem T u a L W hW hm
  have hts : ∑ i, T (a i) = 1 := by rw [← map_sum,hs,ht]
  have ht0 : ∑ i, T (a i) • L.mkQ (toReal (u i)) = 0 := by
    have h := (Submodule.Quotient.mk_eq_zero L).mpr htm
    change L.mkQ _ = 0 at h
    simpa only [map_sum,map_smul] using h
  let f (i : I) := L.mkQ (toReal (u i))
  let δ (i : I) := T (a i) - a i
  have hδ : ∑ i, δ i = 0 := by simp only [δ,Finset.sum_sub_distrib,hts,hs,sub_self]
  have hδf : ∑ i, δ i • f i = 0 := by
    simp only [δ,f,sub_smul,Finset.sum_sub_distrib,ht0,h0,sub_self]
  have coeff : ∀ i, δ i = 0 := by
    apply (affineIndependent_iff_of_fintype ℝ f).mp hi δ hδ
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hδ 0,
        Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub,sub_zero] using hδf
  have rat (i : I) : ((r (a i) : ℚ) : ℝ) = a i := sub_eq_zero.mp (coeff i)
  obtain ⟨D,w,_,hw,he⟩ := clear_positive_denominators (fun i => r (a i))
    (fun i => by exact_mod_cast (show 0 < ((r (a i) : ℚ) : ℝ) by rw [rat]; exact hpos i))
  refine ⟨w,hw,?_⟩
  have hh := L.smul_mem (D : ℝ) hm
  simpa only [he,rat,mul_smul,Finset.smul_sum] using! hh

end CoveringGeometry

open OMA.S_arxiv_1903_02866
namespace CoveringGeometry

theorem nonzero_hull_of_cone {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (y : I → E) (k : I) (hk : y k ≠ 0)
    (h : ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ -y k = ∑ i, a i • y i) :
    (0 : E) ∈ convexHull ℝ (Set.range y \ {0}) := by
  classical
  obtain ⟨a,ha,heq⟩ := h
  let z (i : I) := if y i = 0 then y k else y i
  let w (i : I) := if y i = 0 then (0 : ℝ) else a i
  let c (i : I) := w i + if k = i then 1 else 0
  have hw (i : I) : 0 ≤ w i := by dsimp [w]; split <;> simp [ha]
  have hc (i : I) : 0 ≤ c i := by dsimp [c]; split <;> linarith [hw i]
  have hck : 0 < c k := by have := hw k; simp [c,show 0 < w k+1 by linarith]
  let T := ∑ i, c i
  have hT : 0 < T := Finset.sum_pos' (fun i _ => hc i) ⟨k,Finset.mem_univ _,hck⟩
  have wz (i : I) : w i • z i = a i • y i := by
    dsimp [w,z]; split <;> simp_all
  have cv : ∑ i, c i • z i = 0 := by
    simp only [c,add_smul,Finset.sum_add_distrib,wz,← heq]
    have hh : (∑ i, (if k=i then (1:ℝ) else 0) • z i) = z k := by
      simp [ite_smul]
    rw [hh]
    simp [z,hk]
  refine mem_convexHull_of_exists_fintype (fun i => T⁻¹*c i) z
    (fun i => mul_nonneg (inv_nonneg.mpr hT.le) (hc i)) ?_ ?_ ?_
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hT.ne'
  · intro i
    by_cases h : y i = 0
    · simpa [z,h,hk] using (show y k ∈ Set.range y \ {0} from ⟨⟨k,rfl⟩,by simpa⟩)
    · simpa [z,h] using (show y i ∈ Set.range y \ {0} from ⟨⟨i,rfl⟩,by simpa⟩)
  · simp only [mul_smul,← Finset.smul_sum,cv,smul_zero]

theorem circuit_span_rank {I E : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup E] [Module ℝ E] (v : I → E)
    (ai : AffineIndependent ℝ v) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) (h0 : ∑ i, a i • v i = 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 = Fintype.card I := by
  let A := affineSpan ℝ (Set.range v)
  have z : (0:E) ∈ A := convexHull_subset_affineSpan _ <|
    mem_convexHull_of_exists_fintype a v ha h1 (fun i => ⟨i,rfl⟩) h0
  have d1 : Submodule.span ℝ (Set.range v) ≤ vectorSpan ℝ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v i ∈ vectorSpan ℝ (Set.range v)
    have H : v i -ᵥ (0:E) ∈ A.direction := A.vsub_mem_direction
      (subset_affineSpan ℝ _ ⟨i,rfl⟩) z
    simpa only [A,direction_affineSpan,vsub_eq_sub,sub_zero] using H
  have d2 : vectorSpan ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range v) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (Submodule.span ℝ (Set.range v)).sub_mem (Submodule.subset_span hx)
      (Submodule.subset_span hy)
  rw [le_antisymm d1 d2]
  exact ai.finrank_vectorSpan_add_one

theorem select_projected_circuit {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (y : I → E) (hz : (0:E) ∈ convexHull ℝ (Set.range y \ {0})) :
    ∃ (s : ℕ) (v : Fin (s+1) → I) (a : Fin (s+1) → ℝ),
      0 < s ∧ AffineIndependent ℝ (fun i => y (v i)) ∧
      (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • y (v i) = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => y (v i)))) = s := by
  classical
  obtain ⟨J,inst,z,c,hzset,hi,hc,h1,h0⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have lift (j : J) : ∃ i, y i = z j := (hzset (Set.mem_range_self j)).1
  choose g hg using lift
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let v (i : Fin n) := g (e i)
  let a (i : Fin n) := c (e i)
  have vn (i : Fin n) : y (v i) = z (e i) := hg _
  have nz (i : Fin n) : y (v i) ≠ 0 := by
    rw [vn]
    exact (hzset (Set.mem_range_self _)).2
  have ha (i : Fin n) : 0 < a i := hc _
  have hs : ∑ i, a i = 1 := (e.sum_comp c).trans h1
  have hv : ∑ i, a i • y (v i) = 0 := by
    simp_rw [vn]
    exact (e.sum_comp (fun j => c j • z j)).trans h0
  have hi' : AffineIndependent ℝ (fun i => y (v i)) := by
    simp_rw [vn]
    exact hi.comp_embedding e.toEmbedding
  have result (N : ℕ) (v' : Fin N → I) (a' : Fin N → ℝ)
      (hn : ∀ i, y (v' i) ≠ 0) (hp : ∀ i, 0 < a' i)
      (hS : ∑ i, a' i = 1) (hV : ∑ i, a' i • y (v' i) = 0)
      (hI : AffineIndependent ℝ (fun i => y (v' i))) :
      ∃ (s : ℕ) (f : Fin (s+1) → I) (b : Fin (s+1) → ℝ),
        0 < s ∧ AffineIndependent ℝ (fun i => y (f i)) ∧
        (∀ i, 0 < b i) ∧ ∑ i, b i = 1 ∧ ∑ i, b i • y (f i) = 0 ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => y (f i)))) = s := by
    cases N with
    | zero => simp at hS
    | succ s =>
      have hsp : 0 < s := by
        by_contra! h
        have : s=0 := by omega
        subst s
        have bad : a' 0 • y (v' 0) = 0 := by simpa using hV
        exact (smul_ne_zero (hp 0).ne' (hn 0)) bad
      obtain hdim := circuit_span_rank (fun i => y (v' i)) hI a' (fun i => (hp i).le) hS hV
      simp only [Fintype.card_fin] at hdim
      exact ⟨s,v',a',hsp,hI,hp,hS,hV,by omega⟩
  exact result n v a nz ha hs hv hi'

end CoveringGeometry

open OMA.S_arxiv_1903_02866
namespace CoveringGeometry

theorem flag_step_core (d : ℕ) (I : Type) [Fintype I] (u : I → Fin d → ℤ)
    (L : Submodule ℝ (Fin d → ℝ))
    (hcone : ∀ x : Fin d → ℝ, ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • toReal (u i))
    (hL : ∃ W : Set (Fin d → ℤ), L = Submodule.span ℝ (toReal '' W)) (hproper : L ≠ ⊤) :
    ∃ (s : ℕ) (v : Fin (s+1) → I), 0 < s ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => L.mkQ (toReal (u (v i)))))) = s ∧
      ∃ w : Fin (s+1) → ℕ, (∀ i, 0 < w i) ∧ ∑ i, (w i : ℝ) • toReal (u (v i)) ∈ L := by
  classical
  have outside : ∃ i, toReal (u i) ∉ L := by
    by_contra! h
    apply hproper
    refine top_unique (fun x _ => ?_)
    obtain ⟨a,_,rfl⟩ := hcone x
    exact L.sum_mem (fun i _ => L.smul_mem _ (h i))
  obtain ⟨k,hk⟩ := outside
  let y (i : I) := L.mkQ (toReal (u i))
  have nonzero : y k ≠ 0 := by
    intro h
    exact hk ((Submodule.Quotient.mk_eq_zero L).mp h)
  obtain ⟨a,ha,he⟩ := hcone (-toReal (u k))
  have projected : -(y k) = ∑ i, a i • y i := by
    have hh := congrArg L.mkQ he
    simpa only [map_neg,map_sum,map_smul,y] using hh
  have hull := nonzero_hull_of_cone y k nonzero ⟨a,ha,projected⟩
  obtain ⟨s,v,b,hs,ind,hp,h1,h0,dim⟩ := select_projected_circuit y hull
  exact ⟨s,v,hs,dim,rational_circuit (fun i => u (v i)) L hL b hp h1 h0 ind⟩

end CoveringGeometry

open OMA.S_arxiv_1903_02866
namespace CoveringGeometry

theorem flag_growth : H2 := by
  classical
  intro d I inst u L hcone hL hproper
  obtain ⟨s,v,hs,hRank,w,hw,hwSum⟩ := flag_step_core d I u L hcone hL hproper
  let z (j : Fin (s+1)) := toReal (u (v j))
  let A := Submodule.span ℝ (Set.range z)
  let S := L ⊔ A
  have leS : L ≤ S := le_sup_left
  let f := L.mkQ.domRestrict S
  have ker : LinearMap.ker f = L.submoduleOf S := by
    rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
    rfl
  have ran : LinearMap.range f = Submodule.span ℝ (Set.range (fun i => L.mkQ (z i))) := by
    rw [LinearMap.range_domRestrict]
    change (L ⊔ A).map L.mkQ = _
    rw [Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq]
    change (Submodule.span ℝ (Set.range z)).map L.mkQ = _
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℝ) (Set.range_comp L.mkQ z).symm
  have dim : Module.finrank ℝ S = Module.finrank ℝ L + s := by
    have h := f.finrank_range_add_finrank_ker
    rw [ker,ran,(Submodule.submoduleOfEquivOfLe leS).finrank_eq,hRank] at h
    omega
  refine ⟨s,v,S,hs,dim,?_,?_,w,hw,hwSum⟩
  · obtain ⟨W,hW⟩ := hL
    refine ⟨W ∪ Set.range (fun i => u (v i)), ?_⟩
    change L ⊔ Submodule.span ℝ (Set.range z) = _
    rw [hW,Set.image_union,Submodule.span_union]
    have seteq : Set.range z = toReal '' (Set.range (fun i => u (v i))) := by
      exact Set.range_comp toReal (fun i => u (v i))
    rw [seteq]
  · intro x hx
    obtain ⟨l,hl,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
    refine ⟨c, ?_⟩
    change l+b-(∑ i, c i • z i) ∈ L
    simpa [hc] using hl

end CoveringGeometry

open OMA.S_arxiv_1903_02866
open scoped BigOperators
namespace CoveringGeometry

theorem normalize_combination {ι : Type} [Fintype ι] {d : ℕ}
    {P : Set (Fin d → ℝ)} (conv : Convex ℝ P) (p : Fin d → ℝ) (hp : p ∈ P)
    (v : ι → Fin d → ℝ) (hv : ∀ i, v i ∈ P)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) {M : ℝ} (hM : 0 < M)
    (mass : ∑ i, b i ≤ M) :
    ∃ y ∈ P, M • y = M • p + ∑ i, b i • (v i - p) := by
  classical
  let w : Option ι → ℝ := Option.elim' (M - ∑ i, b i) b
  let u : Option ι → (Fin d → ℝ) := Option.elim' p v
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none => exact sub_nonneg.mpr mass
    | some i => exact hb i
  have hu : ∀ i, u i ∈ P := by
    intro i
    cases i with
    | none => exact hp
    | some i => exact hv i
  have total : ∑ i, w i = M := by simp [Fintype.sum_option,w]
  refine ⟨Finset.univ.centerMass w u, conv.centerMass_mem
    (fun i _ => hw i) (by simpa [total] using hM) (fun i _ => hu i), ?_⟩
  rw [Finset.centerMass, total, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  simp only [Fintype.sum_option, u, w, Option.elim', smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sub_smul]
  abel

theorem lift_integer_sum {ι : Type} [Fintype ι] {d : ℕ} (k : ι → ℤ)
    (v : ι → Fin d → ℤ) :
    toReal (∑ i, k i • v i) = ∑ i, (k i : ℝ) • toReal (v i) := by
  classical
  ext a
  simp [toReal,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul]

def WeightedResidue {d : ℕ} (V : Finset (Fin d → ℤ)) (p : Fin d → ℤ)
    (C : ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : Fin d → ℤ) (b : ι → ℝ) (v : ι → Fin d → ℤ),
    (∀ i, v i ∈ V) ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i ≤ C) ∧
    x = toReal z + ∑ i, b i • (toReal (v i) - toReal p)

theorem zero_residue {d : ℕ} (V : Finset (Fin d → ℤ)) (p : Fin d → ℤ) :
    WeightedResidue V p 0 0 := by
  refine ⟨Fin 0, inferInstance, 0, Fin.elim0, Fin.elim0,
    (fun i => nomatch i), (fun i => nomatch i), ?_, ?_⟩
  · simp
  · ext a
    simp [toReal, Finset.sum_apply]

theorem append_residue {d : ℕ} {V : Finset (Fin d → ℤ)} {p : Fin d → ℤ}
    {C D : ℝ} {r : Fin d → ℝ} (hr : WeightedResidue V p C r)
    {ι : Type} [Fintype ι] (v : ι → Fin d → ℤ) (hv : ∀ i, v i ∈ V)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i ≤ D) (u : Fin d → ℤ) :
    WeightedResidue V p (C+D) (r + toReal u + ∑ i, b i • (toReal (v i) - toReal p)) := by
  classical
  obtain ⟨J,iJ,z,c,vv,hv',hc,hs,hx⟩ := hr
  letI : Fintype J := iJ
  refine ⟨Sum J ι, inferInstance, z+u, Sum.elim c b, Sum.elim vv v,
    (fun i => by cases i <;> first | apply hv' | apply hv),
    (fun i => by cases i <;> first | apply hc | apply hb), ?_, ?_⟩
  · simpa [Fintype.sum_sum_type] using add_le_add hs mass
  · have addz : toReal (z+u) = toReal z + toReal u := by ext a; simp [toReal]
    rw [hx,addz,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    abel

end CoveringGeometry

open OMA.S_arxiv_1903_02866
open scoped BigOperators Topology
namespace CoveringGeometry

theorem interior_positive_span : H1 := by
  classical
  intro d V p h x
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let r := ε / (‖x‖+1)
  have hden : 0 < ‖x‖+1 := by positivity
  have hr : 0 < r := div_pos hε hden
  have prod : r*(‖x‖+1) = ε := div_mul_cancel₀ ε hden.ne'
  have inside : toReal p + r • x ∈ convexHull ℝ (toReal '' (V : Set (Fin d → ℤ))) := by
    apply ball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    linarith
  let v (i : ↥V) := toReal i.val
  have im : Set.range v = toReal '' (V : Set (Fin d → ℤ)) := by
    ext y
    exact ⟨fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩, fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
  rw [← im, convexHull_range_eq_exists_affineCombination] at inside
  obtain ⟨s,w,pos,mass,rep⟩ := inside
  rw [Finset.affineCombination_eq_linear_combination s v w mass] at rep
  let c (i : ↥V) := if i ∈ s then w i else 0
  have inter : V.attach ∩ s = s := Finset.inter_eq_right.mpr (by intro i _; exact Finset.mem_attach _ _)
  have wc : ∑ i, c i = 1 := by simpa [c,inter] using mass
  have comb : ∑ i, c i • v i = toReal p+r • x := by
    simpa [c,ite_smul,inter] using rep
  refine ⟨fun i => r⁻¹ * c i, ?_, ?_⟩
  · intro i
    apply mul_nonneg (inv_nonneg.mpr hr.le)
    by_cases hi : i ∈ s
    · simpa [c,hi] using pos i hi
    · simp [c,hi]
  · have sub (i : ↥V) : toReal (i.val-p) = v i-toReal p := by ext j; simp [v,toReal]
    simp only [sub,mul_smul]
    rw [← Finset.smul_sum]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, comb, wc,
      one_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']

end CoveringGeometry

open OMA.S_arxiv_1903_02866
open scoped BigOperators
namespace CoveringGeometry

theorem translated_vectors {d : ℕ} (u p : Fin d → ℤ) :
    toReal (u-p) = toReal u - toReal p := by
  ext j
  simp [toReal]

theorem extend_rounding {d s : ℕ} {V : Finset (Fin d → ℤ)} (p : Fin d → ℤ)
    (L L' : Submodule ℝ (Fin d → ℝ)) (v : Fin (s+1) → ↥V)
    (rep : ∀ x ∈ L', ∃ a : Fin (s+1) → ℝ,
      x - ∑ i, a i • toReal ((v i).val - p) ∈ L)
    (w : Fin (s+1) → ℕ) (pos : ∀ i, 0 < w i)
    (rel : ∑ i, (w i : ℝ) • toReal ((v i).val - p) ∈ L)
    {C : ℝ} (previous : ∀ x ∈ L, WeightedResidue V p C x) :
    ∀ x ∈ L', WeightedResidue V p (C + (s : ℝ)/2) x := by
  intro x hx
  obtain ⟨a,ha⟩ := rep x hx
  obtain ⟨t,ht⟩ := weighted_fract_rounding a w pos
  let c (i : Fin (s+1)) := a i+t*(w i : ℝ)
  let f (i : Fin (s+1)) := Int.fract (c i)
  let u (i : Fin (s+1)) := (v i).val - p
  have residue : x - ∑ i, c i • toReal (u i) ∈ L := by
    have h := L.sub_mem ha (L.smul_mem t rel)
    simpa only [c,u,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum,sub_sub] using h
  obtain q := append_residue (previous _ residue) (fun i => (v i).val) (fun i => (v i).property)
    f (fun i => Int.fract_nonneg _) (D := (s : ℝ)/2) (by simpa [f,c,mul_comm t] using ht)
    (∑ i, ⌊c i⌋ • u i)
  convert q using 1
  rw [lift_integer_sum]
  have split : ∑ i, c i • toReal (u i) =
      (∑ i, (⌊c i⌋ : ℝ) • toReal (u i)) + ∑ i, f i • (toReal (v i).val - toReal p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← translated_vectors, ← add_smul, Int.floor_add_fract]
  rw [split]
  abel

theorem main_from_steps : H1 → H2 → type_of% @OMA.S_arxiv_1903_02866.main := by
  classical
  intro interiorCone extend d hd V hp x
  obtain ⟨p,hp⟩ := hp
  let Good (n : ℕ) : Prop := ∃ L : Submodule ℝ (Fin d → ℝ),
    Module.finrank ℝ L = n ∧ (∃ W : Set (Fin d → ℤ), L = Submodule.span ℝ (toReal '' W)) ∧
      ∀ z ∈ L, WeightedResidue V p ((n : ℝ)/2) z
  have start : Good 0 := by
    refine ⟨⊥, by simp, ⟨∅, by simp⟩, ?_⟩
    intro z hz
    have hz' : z = 0 := hz
    simpa [hz'] using zero_residue V p
  let n := Nat.findGreatest Good d
  obtain ⟨L,hr,ratL,prev⟩ : Good n := Nat.findGreatest_spec (Nat.zero_le d) start
  have top : L = ⊤ := by
    by_contra proper
    obtain ⟨s,v,L',hs,hr',ratL',rep,w,hw,rel⟩ :=
      extend d (↥V) (fun i => i.val-p) L (interiorCone d V p hp) ratL proper
    have next : Good (n+s) := by
      refine ⟨L', hr'.trans (congrArg (·+s) hr), ratL', ?_⟩
      intro z hz
      have z' := extend_rounding p L L' v rep w hw rel prev z hz
      convert z' using 1 <;> push_cast <;> ring
    have bound : n+s ≤ d := by
      have lb := L'.finrank_le
      simpa [hr',hr] using lb
    have mx : n+s ≤ n := Nat.le_findGreatest bound next
    omega
  have nd : n = d := by rw [← hr, top, finrank_top]; simp
  let M := (d : ℝ)/2
  have masspos : 0 < M := by dsimp [M]; positivity
  obtain ⟨ι,fi,z,b,v,hv,hb,mass,heq⟩ := prev (x-M • toReal p) (by simp [top])
  letI : Fintype ι := fi
  have pIn := interior_subset hp
  obtain ⟨y,hy,hy'⟩ := normalize_combination (convex_convexHull ℝ _) (toReal p) pIn
    (fun i => toReal (v i)) (fun i => subset_convexHull ℝ _ ⟨v i,hv i,rfl⟩)
    b hb masspos (by simpa [M,nd] using mass)
  refine ⟨z,y,hy,?_⟩
  change x = M • y + toReal z
  rw [hy']
  have h := congrArg (fun t => t + M • toReal p) heq
  rw [sub_add_cancel] at h
  rw [h]
  abel

end CoveringGeometry

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_02866.main :=
  CoveringGeometry.main_from_steps CoveringGeometry.interior_positive_span CoveringGeometry.flag_growth
