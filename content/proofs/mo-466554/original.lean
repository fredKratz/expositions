import OMAStatements.S_mo_466554
import Mathlib

namespace W207P466

lemma av_comm {k : Type*} [Field k] {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) [Fintype H]
    (y : Matrix (Fin n) (Fin n) k) (h : H) :
    (h : (Matrix (Fin n) (Fin n) k)ˣ).val * (∑ g : H, (g : (Matrix (Fin n) (Fin n) k)ˣ).val * y
      * ((g : (Matrix (Fin n) (Fin n) k)ˣ)⁻¹).val)
    = (∑ g : H, (g : (Matrix (Fin n) (Fin n) k)ˣ).val * y
      * ((g : (Matrix (Fin n) (Fin n) k)ˣ)⁻¹).val) * (h : (Matrix (Fin n) (Fin n) k)ˣ).val := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => by simp [mul_assoc])

lemma schur {k : Type*} [Field k] {n : ℕ} (hn : 0 < n) (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (hirr : ∀ W : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k),
      (∀ (g : H) (v : Fin n → AlgebraicClosure k), v ∈ W →
        (g.val.val.map (algebraMap k (AlgebraicClosure k))).mulVec v ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (T : Matrix (Fin n) (Fin n) k) (hT : ∀ g : H, g.val.val * T = T * g.val.val) :
    ∃ c : k, ∀ i j, T i j = if i = j then c else 0 := by
  set f := algebraMap k (AlgebraicClosure k) with hf
  set T' := T.map f with hT'
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T')
  have hW := hirr (Module.End.eigenspace (Matrix.toLin' T') μ) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    have hc : T' * (g.val.val).map f = (g.val.val).map f * T' := by
      rw [hT', ← Matrix.map_mul, ← Matrix.map_mul, hT g]
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases hW with hW | hW
  · exact absurd hW (Module.End.hasEigenvalue_iff.1 hμ)
  · have key : ∀ v, T'.mulVec v = μ • v := fun v => by
      have : v ∈ Module.End.eigenspace (Matrix.toLin' T') μ := hW ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at this; exact this
    have hent : ∀ i j, f (T i j) = if i = j then μ else 0 := by
      intro i j
      have := congrFun (key (Pi.single j 1)) i
      have e1 : (T'.mulVec (Pi.single j 1)) i = f (T i j) := by
        rw [Matrix.mulVec_single]; simp [hT']
      rw [e1] at this
      rw [this]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨T ⟨0, hn⟩ ⟨0, hn⟩, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      apply f.injective
      rw [hent, hent, if_pos rfl, if_pos rfl]
    · rw [if_neg hij]
      apply f.injective
      rw [hent, if_neg hij, map_zero]

end W207P466

open W207P466 in
theorem OMA.solution : type_of% @OMA.S_mo_466554.main := by
  intro k _ _ p n _ _ hn H hcop hirr conjH stable A hA0 hstab hne hirrA
  classical
  letI : Fintype H := Fintype.ofFinite H
  have hn0 : 0 < n := by omega
  -- abbreviations
  obtain ⟨G, hG⟩ : ∃ G : H → Matrix (Fin n) (Fin n) k, ∀ g, G g = g.val.val := ⟨_, fun _ => rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : H → Matrix (Fin n) (Fin n) k, ∀ g, Gi g = (g.val⁻¹).val :=
    ⟨_, fun _ => rfl⟩
  have GGi : ∀ g, G g * Gi g = 1 := fun g => by rw [hG, hGi]; exact Units.mul_inv _
  have GiG : ∀ g, Gi g * G g = 1 := fun g => by rw [hG, hGi]; exact Units.inv_mul _
  have Gmul : ∀ g h : H, G (g * h) = G g * G h := fun g h => by
    rw [hG, hG, hG, Subgroup.coe_mul, Units.val_mul]
  have Gimul : ∀ g h : H, Gi (g * h) = Gi h * Gi g := fun g h => by
    rw [hGi, hGi, hGi, Subgroup.coe_mul, mul_inv_rev, Units.val_mul]
  have Ginv : ∀ g : H, G g⁻¹ = Gi g := fun g => by
    rw [hG, hGi, Subgroup.coe_inv]
  have Giinv : ∀ g : H, Gi g⁻¹ = G g := fun g => by
    rw [hG, hGi, Subgroup.coe_inv, inv_inv]
  have Gione : G 1 = 1 := by rw [hG]; rfl
  have hconj : ∀ g x, conjH g x = G g * x * Gi g := fun g x => by rw [hG, hGi]
  -- card
  set cH : k := (Fintype.card H : k) with hcH
  have hcH0 : cH ≠ 0 := by
    rw [hcH, Ne, CharP.cast_eq_zero_iff k p]
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out)).1 hcop.symm
  -- averaging
  obtain ⟨Av, hAv⟩ : ∃ Av : Matrix (Fin n) (Fin n) k → Matrix (Fin n) (Fin n) k,
      ∀ y, Av y = ∑ g : H, G g * y * Gi g := ⟨_, fun _ => rfl⟩
  have Avc : ∀ y, ∃ c : k, ∀ i j, Av y i j = if i = j then c else 0 := fun y =>
    schur hn0 H hirr (Av y) (fun h => by
      have := av_comm H y h
      rw [hAv]; simp only [hG, hGi] at this ⊢; exact this)
  have trAv : ∀ y, Matrix.trace (Av y) = cH * Matrix.trace y := by
    intro y
    rw [hAv, Matrix.trace_sum]
    have : ∀ g : H, Matrix.trace (G g * y * Gi g) = Matrix.trace y := fun g => by
      rw [Matrix.trace_mul_comm, ← mul_assoc, GiG, one_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcH]
  choose c hc using fun i j => Avc (Matrix.single i j (1 : k))
  have hcn : ∀ i j, (n : k) * c i j = cH * (if i = j then 1 else 0) := by
    intro i j
    have h1 := trAv (Matrix.single i j 1)
    have h2 : Matrix.trace (Av (Matrix.single i j 1)) = (n : k) * c i j := by
      simp [Matrix.trace, hc i j]
    rw [← h2, h1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.trace_single_eq_of_ne _ _ _ hij]
  have hn0k : (n : k) ≠ 0 := by
    intro h0
    have := hcn ⟨0, hn0⟩ ⟨0, hn0⟩
    rw [h0, zero_mul, if_pos rfl, mul_one] at this
    exact hcH0 this.symm
  have hcij : ∀ i j, c i j = if i = j then cH / n else 0 := by
    intro i j
    have := hcn i j
    by_cases hij : i = j
    · rw [if_pos hij, mul_one] at this; rw [if_pos hij, eq_div_iff hn0k, mul_comm, this]
    · rw [if_neg hij, mul_zero] at this; rw [if_neg hij]
      exact (mul_eq_zero.1 this).resolve_left hn0k
  have hentry : ∀ i j a b, Av (Matrix.single i j 1) a b = ∑ g : H, G g a i * Gi g j b := by
    intro i j a b
    rw [hAv, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro m _ hm; rw [Matrix.mul_single_apply_of_ne (hbj := hm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hPhi : ∀ y : Matrix (Fin n) (Fin n) k,
      ∑ g : H, Matrix.trace (G g * y) • Gi g = (cH / n) • y := by
    intro y
    ext j l
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ g : H, (Matrix.trace (G g * y) • Gi g) j l
        = ∑ g : H, (∑ a, ∑ i, G g a i * y i a) * Gi g j l := by
          simp [Matrix.trace, Matrix.mul_apply]
      _ = ∑ a, ∑ i, y i a * (∑ g : H, G g a i * Gi g j l) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun g _ => by ring)
      _ = ∑ a, ∑ i, y i a * (if a = l then c i j else 0) := by
          simp_rw [← hentry, hc]
      _ = cH / n * y j l := by
          rw [Finset.sum_comm]
          have e : ∀ i, ∑ a, y i a * (if a = l then c i j else 0) = y i l * c i j := fun i => by
            simp [mul_ite]
          simp_rw [e, hcij, mul_ite, mul_zero]
          simp [Finset.sum_ite_eq']
          ring
  -- projection
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A
  set π0 : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k :=
    A.subtype ∘ₗ Submodule.projectionOnto A C hC with hπ0
  have π0A : ∀ a ∈ A, π0 a = a := fun a ha => by
    rw [hπ0, LinearMap.comp_apply]
    have := Submodule.projectionOnto_apply_left hC ⟨a, ha⟩
    rw [this]; rfl
  have π0mem : ∀ y, π0 y ∈ A := fun y => by
    rw [hπ0, LinearMap.comp_apply]; exact Submodule.coe_mem _
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k,
      π = ∑ h : H, (LinearMap.mulLeft k (G h)) ∘ₗ (LinearMap.mulRight k (Gi h)) ∘ₗ π0 ∘ₗ
      (LinearMap.mulLeft k (Gi h)) ∘ₗ (LinearMap.mulRight k (G h)) := ⟨_, rfl⟩
  have πapp : ∀ y, π y = ∑ h : H, G h * (π0 (Gi h * (y * G h)) * Gi h) := by
    intro y; rw [hπ, LinearMap.sum_apply]; rfl
  have πmem : ∀ y, π y ∈ A := by
    intro y; rw [πapp]
    refine Submodule.sum_mem _ (fun h _ => ?_)
    have := hstab h (π0 (Gi h * (y * G h))) (π0mem _)
    rw [hconj, mul_assoc] at this; exact this
  have πA : ∀ a ∈ A, π a = cH • a := by
    intro a ha
    rw [πapp]
    have : ∀ h : H, G h * (π0 (Gi h * (a * G h)) * Gi h) = a := by
      intro h
      have hm : Gi h * (a * G h) ∈ A := by
        have := hstab h⁻¹ a ha
        rw [hconj, Ginv, Giinv, mul_assoc] at this; exact this
      rw [π0A _ hm]
      rw [← mul_assoc, ← mul_assoc, GGi, one_mul, mul_assoc, GGi, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, hcH]
    rw [Nat.cast_smul_eq_nsmul]
  have πeq : ∀ g : H, ∀ y, π (G g * y * Gi g) = G g * π y * Gi g := by
    intro g y
    rw [πapp, πapp, Finset.mul_sum, Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    simp only [Equiv.coe_mulLeft, Gmul, Gimul]
    have e : Gi h * Gi g * (G g * y * Gi g * (G g * G h)) = Gi h * (y * G h) := by
      simp only [mul_assoc]
      rw [← mul_assoc (Gi g) (G g), GiG, one_mul, ← mul_assoc (Gi g) (G g), GiG, one_mul]
    rw [e]
    simp only [mul_assoc]
  -- nontrivial H
  have hnt : ∃ g0 : H, g0 ≠ 1 := by
    by_contra hall
    push Not at hall
    let W : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k) :=
      LinearMap.ker (LinearMap.proj (R := AlgebraicClosure k) (φ := fun _ : Fin n => AlgebraicClosure k)
        (⟨0, hn0⟩ : Fin n))
    have hW := hirr W (by
      intro g v hv
      rw [hall g]
      simpa using hv)
    rcases hW with hW | hW
    · have hmem : (Pi.single (⟨1, by omega⟩ : Fin n) (1 : AlgebraicClosure k)) ∈ W := by
        simp [W, Fin.ext_iff]
      rw [hW, Submodule.mem_bot] at hmem
      have := congrFun hmem ⟨1, by omega⟩
      simp at this
    · have hmem : (Pi.single (⟨0, hn0⟩ : Fin n) (1 : AlgebraicClosure k)) ∈ W := by
        rw [hW]; exact Submodule.mem_top
      simp [W] at hmem
  obtain ⟨g0, hg0⟩ := hnt
  by_contra hcon
  push Not at hcon
  have hπG : ∀ g : H, π (G g) = 0 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, Gione]
      by_contra hne0
      apply hcon (π 1) (πmem 1) hne0 g0 hg0
      have := πeq g0 1
      rw [mul_one, GGi] at this
      rw [hconj]; exact this.symm
    · by_contra hne0
      apply hcon (π (G g)) (πmem _) hne0 g hg
      have := πeq g (G g)
      rw [mul_assoc, GGi, mul_one] at this
      rw [hconj]; exact this.symm
  have hπ0 : ∀ y, π y = 0 := by
    intro y
    have h1 := congrArg π (hPhi y)
    rw [map_sum, map_smul] at h1
    have h2 : ∀ g : H, π (Matrix.trace (G g * y) • Gi g) = 0 := by
      intro g; rw [map_smul, ← Ginv, hπG, smul_zero]
    rw [Finset.sum_eq_zero (fun g _ => h2 g)] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact absurd h (div_ne_zero hcH0 hn0k)
    · exact h
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := πA a ha
  rw [hπ0] at this
  exact ha0 ((smul_eq_zero.1 this.symm).resolve_left hcH0)
