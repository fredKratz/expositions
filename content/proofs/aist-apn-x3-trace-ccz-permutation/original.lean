import OMAStatements.S_aist_apn_x3_trace_ccz_permutation

-- Problem: Is x³ + a⁻¹Tr(a³x⁹) never CCZ-equivalent to a permutation in even dimension?
-- Upstream: formal-conjectures statements/aist-apn-x3-trace-ccz-permutation.lean:0 (declaration OMA.S_aist_apn_x3_trace_ccz_permutation.main)
-- Credit: @aliuyar1234
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace BelliniAPN

open OMA.S_aist_apn_x3_trace_ccz_permutation

/-- Integer character `(-1)^(t.val)` of a bit `t : ZMod 2`. -/
def chi (t : ZMod 2) : ℤ :=
  if t = 0 then 1 else -1

/-- Absolute trace `𝔽_{2^n} → 𝔽₂`. -/
noncomputable def tr2 (n : ℕ) (x : GaloisField 2 n) : ZMod 2 :=
  Algebra.trace (ZMod 2) (GaloisField 2 n) x

/-- Walsh transform `W_f(u, b) = ∑ x, (-1)^(Tr(u*x + b*f(x)))`. -/
noncomputable def walsh (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n)
    (u b : GaloisField 2 n) : ℤ :=
  ∑ᶠ x : GaloisField 2 n, chi (tr2 n (u * x + b * f x))

/-- An `n`-dimensional `𝔽₂`-subspace of `𝔽_{2^n} × 𝔽_{2^n}` on which `W_f` vanishes off zero. -/
def IsWalshZeroSpace (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n)
    (W : Submodule (ZMod 2) (GaloisField 2 n × GaloisField 2 n)) : Prop :=
  Module.finrank (ZMod 2) W = n ∧ ∀ p ∈ W, p ≠ 0 → walsh n f p.1 p.2 = 0

/-- A nonzero mask `b` is non-bent if `W_f(u, b) = 0` for some `u`. -/
def IsNonBent (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n) (b : GaloisField 2 n) : Prop :=
  b ≠ 0 ∧ ∃ u : GaloisField 2 n, walsh n f u b = 0

/-- Polar alternating form of the `b`-component of `F_a`. -/
noncomputable def polarForm (n : ℕ) (a b x y : GaloisField 2 n) : ZMod 2 :=
  tr2 n (b * (F n a (x + y) + F n a x + F n a y))

/-- Radical of the `b`-component polar form of `F_a`. -/
def radicalSet (n : ℕ) (a b : GaloisField 2 n) : Set (GaloisField 2 n) :=
  {z | ∀ x : GaloisField 2 n, polarForm n a b z x = 0}

/-- Nonzero cubes in `𝔽_{2^n}`. -/
def IsCube (n : ℕ) (x : GaloisField 2 n) : Prop :=
  x ≠ 0 ∧ ∃ y : GaloisField 2 n, y ^ 3 = x

end BelliniAPN

namespace BelliniAPN.Part1

open OMA.S_aist_apn_x3_trace_ccz_permutation
open BelliniAPN
open scoped Classical

private theorem graph_param {n : ℕ} {f g : GaloisField 2 n → GaloisField 2 n}
    {A : AffineEquiv (ZMod 2) (GaloisField 2 n × GaloisField 2 n)
      (GaloisField 2 n × GaloisField 2 n)} (hA : A '' graph n f = graph n g) :
    ∃ e : GaloisField 2 n ≃ GaloisField 2 n,
      ∀ x, A (x, f x) = (e x, g (e x)) := by
  let k := fun x => (A (x, f x)).1
  have hk (x) : A (x, f x) = (k x, g (k x)) := by
    refine Prod.ext ?_ ?_
    · rfl
    have hh : A (x, f x) ∈ graph n g := hA ▸ Set.mem_image_of_mem A (show (x, f x) ∈ graph n f from rfl)
    exact hh
  have hi : Function.Injective k := by
    intro x y h
    have heq : A (x, f x) = A (y, f y) := (hk x).trans ((congrArg (fun t => (t, g t)) h).trans (hk y).symm)
    exact congrArg Prod.fst (A.injective heq)
  have hs : Function.Surjective k := by
    intro y
    have hh : (y, g y) ∈ A '' graph n f := hA.symm ▸ (show (y, g y) ∈ graph n g from rfl)
    obtain ⟨⟨x, z⟩, hz, he⟩ := hh
    change z = f x at hz
    subst z
    exact ⟨x, congrArg Prod.fst he⟩
  exact ⟨Equiv.ofBijective k ⟨hi, hs⟩, hk⟩

theorem case_n_eq_2 (a : GaloisField 2 2) (ha : a ≠ 0) :
    ¬ ∃ g : GaloisField 2 2 → GaloisField 2 2,
      CCZEquiv 2 (F 2 a) g ∧ Function.Bijective g := by
  classical
  let E := GaloisField 2 2
  let : Fintype E := Fintype.ofFinite _
  have hc : Fintype.card E = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hcub (x : E) (hx : x ≠ 0) : x ^ 3 = 1 := by
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  have ht : tr 2 (1 : E) = 0 := by
    unfold tr
    rw [← (algebraMap (ZMod 2) E).map_one, Algebra.trace_algebraMap, GaloisField.finrank 2 (by decide)]
    norm_num
    decide
  have hf (x : E) : F 2 a x = if x = 0 then 0 else 1 := by
    by_cases h : x = 0
    · simp [h, F, tr]
    · have h9 : x ^ 9 = 1 := by rw [show 9 = 3 * 3 by decide, pow_mul, hcub x h, one_pow]
      simp [F, hcub a ha, hcub x h, h9, ht, h]
  have hsum : ∑ x : E, x = 0 := by
    simpa using FiniteField.sum_pow_lt_card_sub_one E 1 (by omega)
  have hfs : ∑ x : E, F 2 a x = 1 := by
    simp_rw [hf]
    simp [Finset.sum_ite, hc, Finset.filter_ne', Finset.card_erase_of_mem]
    change (3 : GaloisField 2 2) = 1
    have hh := CharP.cast_eq_zero (GaloisField 2 2) 2
    push_cast at hh
    linear_combination hh
  rintro ⟨g, ⟨A, hA⟩, hg⟩
  obtain ⟨e, he⟩ := graph_param hA
  have hgs : ∑ x : E, g x = 0 := (Equiv.ofBijective g hg).sum_comp id |>.trans hsum
  have hvec : (∑ x : E, (x, F 2 a x)) = (0, 1) := by
    exact Prod.ext (by simpa [Prod.fst_sum] using hsum) (by simpa [Prod.snd_sum] using hfs)
  have hvecg : (∑ x : E, (e x, g (e x))) = 0 := by
    exact Prod.ext (by simpa [Prod.fst_sum] using (e.sum_comp id).trans hsum)
      (by simpa [Prod.snd_sum] using (e.sum_comp g).trans hgs)
  have hlin (p : E × E) : A p = A.linear p + A 0 := by
    simpa using A.map_vadd 0 p
  have hadd : (4 : ℕ) • A (0 : E × E) = 0 := by
    rw [show 4 = 2 * 2 by decide, mul_smul]
    apply Prod.ext <;> simp [two_smul, CharTwo.add_self_eq_zero]
  have heq : A.linear (0, 1) = 0 := by
    calc
      _ = ∑ x : E, (A.linear (x, F 2 a x) + A 0) := by
        rw [Finset.sum_add_distrib, ← map_sum, hvec, Finset.sum_const, Finset.card_univ, hc, hadd, add_zero]
      _ = ∑ x : E, (e x, g (e x)) := Finset.sum_congr rfl fun x _ => (hlin _).symm.trans (he x)
      _ = 0 := hvecg
  have hbad := A.linear.injective (heq.trans (map_zero A.linear).symm)
  exact one_ne_zero (congrArg Prod.snd hbad)

private theorem chi_add (s t : ZMod 2) : chi (s + t) = chi s * chi t := by
  revert s t
  decide

private theorem lin_sum_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (l : V →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) : ∑ x : V, chi (l x) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  have hc : chi (l y) = -1 := if_neg hy
  have hh := Equiv.sum_comp (Equiv.addRight y) (fun x => chi (l x))
  change (∑ x : V, chi (l (x+y))) = _ at hh
  simp only [map_add, chi_add, hc, mul_neg_one, Finset.sum_neg_distrib] at hh
  omega

private noncomputable def traceDual (n : ℕ) [NeZero n] :
    GaloisField 2 n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (GaloisField 2 n) :=
  (Algebra.traceForm (ZMod 2) (GaloisField 2 n)).toDual (traceForm_nondegenerate _ _)

private noncomputable def pairDual (n : ℕ) [NeZero n] :
    (GaloisField 2 n × GaloisField 2 n) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (GaloisField 2 n × GaloisField 2 n) :=
  ((traceDual n).prodCongr (traceDual n)).trans (Module.dualProdDualEquivDual _ _ _)

private theorem pairDual_apply {n : ℕ} [NeZero n] (p x : GaloisField 2 n × GaloisField 2 n) :
    pairDual n p x = tr2 n (p.1 * x.1 + p.2 * x.2) := by
  rw [tr2, map_add]
  rfl

private theorem axis_left {n : ℕ} [NeZero n] [Fintype (GaloisField 2 n)]
    (g : GaloisField 2 n → GaloisField 2 n) (u : GaloisField 2 n) (hu : u ≠ 0) :
    ∑ x : GaloisField 2 n, chi (pairDual n (u,0) (x,g x)) = 0 := by
  simp only [pairDual_apply, zero_mul, add_zero]
  exact lin_sum_zero (traceDual n u) (by simpa using hu)

private theorem axis_right {n : ℕ} [NeZero n] [Fintype (GaloisField 2 n)]
    (g : GaloisField 2 n → GaloisField 2 n) (hg : Function.Bijective g)
    (u : GaloisField 2 n) (hu : u ≠ 0) :
    ∑ x : GaloisField 2 n, chi (pairDual n (0,u) (x,g x)) = 0 := by
  simp only [pairDual_apply, zero_mul, zero_add]
  exact ((Equiv.ofBijective g hg).sum_comp (fun y => chi (tr2 n (u * y)))).trans
    (lin_sum_zero (traceDual n u) (by simpa using hu))

theorem exists_large_walsh_zero_space (m : ℕ) (hm : 1 ≤ m)
    (a : GaloisField 2 (2 * m)) (g : GaloisField 2 (2 * m) → GaloisField 2 (2 * m))
    (hccz : CCZEquiv (2 * m) (F (2 * m) a) g) (hbij : Function.Bijective g) :
    ∃ W : Submodule (ZMod 2) (GaloisField 2 (2 * m) × GaloisField 2 (2 * m)),
      IsWalshZeroSpace (2 * m) (F (2 * m) a) W ∧
        m ≤ Module.finrank (ZMod 2)
          (W.map (LinearMap.snd (ZMod 2) (GaloisField 2 (2 * m)) (GaloisField 2 (2 * m)))) := by
  classical
  let n := 2 * m
  let E := GaloisField 2 n
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  let : Fintype E := Fintype.ofFinite _
  let f := F n a
  obtain ⟨A, hA⟩ := hccz
  obtain ⟨e, he⟩ := graph_param hA
  let D := pairDual n
  let T : (E × E) ≃ₗ[ZMod 2] E × E := D.trans (A.linear.dualMap.trans D.symm)
  have hT (p v : E × E) : D (T p) v = D p (A.linear v) := by
    change D (D.symm _) v = _
    rw [D.apply_symm_apply]
    rfl
  have transfer (p : E × E) (hz : ∑ x : E, chi (D p (x,g x)) = 0) :
      walsh n f (T p).1 (T p).2 = 0 := by
    have hc (v : E × E) : D p (A v) = D p (A.linear v) + D p (A 0) := by
      have hh : A v = A.linear v + A 0 := by simpa using A.map_vadd 0 v
      rw [hh, map_add]
    have h1 := (e.sum_comp (fun x => chi (D p (x,g x)))).trans hz
    change ∑ x : E, chi (D p (e x, g (e x))) = 0 at h1
    have hh (x : E) : chi (D p (e x, g (e x))) = chi (D (T p) (x,f x)) * chi (D p (A 0)) := by
      rw [← he, hc, chi_add, hT]
    simp_rw [hh] at h1
    rw [← Finset.sum_mul] at h1
    rw [walsh, finsum_eq_sum_of_fintype]
    change ∑ x : E, chi (tr2 n ((T p).1 * x + (T p).2 * f x)) = 0
    simpa only [D, pairDual_apply] using (mul_eq_zero.mp h1).resolve_right (by unfold chi; split <;> decide)
  let i := LinearMap.inl (ZMod 2) E E
  let j := LinearMap.inr (ZMod 2) E E
  let s := LinearMap.snd (ZMod 2) E E
  let U := (LinearMap.range i).map T.toLinearMap
  let V := (LinearMap.range j).map T.toLinearMap
  have hdim := GaloisField.finrank 2 (NeZero.ne n)
  have hU : IsWalshZeroSpace n f U := by
    refine ⟨?_, ?_⟩
    · rw [show Module.finrank (ZMod 2) U = _ from T.finrank_map_eq _,
        LinearMap.finrank_range_of_inj (LinearMap.inl_injective ..)]
      exact hdim
    · rintro p ⟨_, ⟨x, rfl⟩, rfl⟩ hp
      exact transfer _ (axis_left g x (fun h => hp (by simp [h, i])))
  have hV : IsWalshZeroSpace n f V := by
    refine ⟨?_, ?_⟩
    · rw [show Module.finrank (ZMod 2) V = _ from T.finrank_map_eq _,
        LinearMap.finrank_range_of_inj (LinearMap.inr_injective ..)]
      exact hdim
    · rintro p ⟨_, ⟨x, rfl⟩, rfl⟩ hp
      exact transfer _ (axis_right g hbij x (fun h => hp (by simp [h, j])))
  have hfull : U.map s ⊔ V.map s = ⊤ := by
    rw [← Submodule.map_sup]
    change ((LinearMap.range i).map _ ⊔ (LinearMap.range j).map _).map s = ⊤
    rw [← Submodule.map_sup, LinearMap.sup_range_inl_inr, Submodule.map_top,
      LinearEquiv.range, Submodule.map_top, LinearMap.range_eq_top.mpr LinearMap.snd_surjective]
  have H := Submodule.finrank_sup_add_finrank_inf_eq (U.map s) (V.map s)
  rw [hfull, finrank_top, hdim] at H
  by_cases h : m ≤ Module.finrank (ZMod 2) (U.map s)
  · exact ⟨U, hU, h⟩
  · exact ⟨V, hV, by change m ≤ Module.finrank (ZMod 2) (V.map s); dsimp [n] at H; omega⟩

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem trace_sq {n : ℕ} [NeZero n] (x : GaloisField 2 n) :
    tr2 n (x ^ 2) = tr2 n x := by
  simpa [tr2, FiniteField.frobeniusAlgEquiv_apply, ZMod.card] using
    Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquiv (ZMod 2) (GaloisField 2 n) 2) x

private theorem trace_one_even (m : ℕ) [NeZero (2*m)] : tr2 (2*m) 1 = 0 := by
  unfold tr2
  rw [← (algebraMap (ZMod 2) (GaloisField 2 (2*m))).map_one, Algebra.trace_algebraMap,
    GaloisField.finrank 2 (NeZero.ne _), mul_smul, two_smul, CharTwo.add_self_eq_zero]

private noncomputable def switchMap (n : ℕ) (a y : GaloisField 2 n) :
    GaloisField 2 n := y + a⁻¹ * tr n ((a*y)^3)

private theorem switched_cube (n : ℕ) (a x : GaloisField 2 n) :
    F n a x = switchMap n a (x^3) := by
  simp [F, switchMap, mul_pow, ← pow_mul]

private theorem switch_invol (m : ℕ) [NeZero (2*m)] {a : GaloisField 2 (2*m)} (ha : a ≠ 0) :
    Function.Involutive (switchMap (2*m) a) := by
  let n := 2*m
  let E := GaloisField 2 n
  let t (y : E) := tr2 n ((a*y)^3)
  have hc : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have ht (y : E) : t (y+a⁻¹) = t y := by
    have hh : (a*(y+a⁻¹))^3 = (a*y)^3 + (a*y)^2 + (a*y) + 1 := by
      rw [mul_add, mul_inv_cancel₀ ha]
      linear_combination ((a*y)^2 + (a*y)) * hc
    change tr2 n _ = tr2 n _
    rw [hh]
    simp only [tr2, map_add]
    change _ + tr2 n ((a*y)^2) + tr2 n (a*y) + tr2 n 1 = _
    rw [trace_sq, trace_one_even, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  intro y
  change switchMap n a (switchMap n a y) = y
  have hmap (z : E) : switchMap n a z = z + a⁻¹ * algebraMap (ZMod 2) E (t z) := rfl
  rcases bit_cases (t y) with h | h
  · simp [hmap, h]
  · simp [hmap, h, ht, add_assoc, CharTwo.add_self_eq_zero]

private theorem cube_fiber_card (m : ℕ) [NeZero (2*m)] (x : GaloisField 2 (2*m)) (hx : x ≠ 0) :
    Nat.card {y : GaloisField 2 (2*m) // y^3 = x^3} = 3 := by
  let E := GaloisField 2 (2*m)
  let u : Eˣ := Units.mk0 x hx
  let p := (powMonoidHom 3 : Eˣ →* Eˣ)
  let e : {y : E // y^3 = x^3} ≃ (p ⁻¹' {p u} : Set Eˣ) :=
    { toFun := fun y => ⟨Units.mk0 y (by
        intro h
        have := y.property
        simp [h] at this
        exact pow_ne_zero 3 hx this.symm), Units.ext y.property⟩
      invFun := fun y => ⟨y.val.val, congrArg Units.val (show p y.val = p u from y.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext; rfl }
  rw [Nat.card_congr (e.trans (p.fiberEquivKer u)), IsCyclic.card_powMonoidHom_ker,
    Nat.card_units, GaloisField.card 2 (2*m) (NeZero.ne _)]
  apply Nat.gcd_eq_right
  have h : 2^(2*m) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  omega

private theorem counts (m : ℕ) [NeZero (2*m)] {a : GaloisField 2 (2*m)} (ha : a ≠ 0)
    (x : GaloisField 2 (2*m)) :
    Nat.card {y // F (2*m) a y = F (2*m) a x} = if x = 0 then 1 else 3 := by
  have eqv (y : GaloisField 2 (2*m)) : F (2*m) a y = F (2*m) a x ↔ y^3 = x^3 := by
    rw [switched_cube, switched_cube, (switch_invol m ha).injective.eq_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eqv)]
  split_ifs with h
  · subst x
    simp
  · exact cube_fiber_card m x h

private noncomputable def multiplicity {E : Type*} (f : E → E) (y : E) : ℤ :=
  Nat.card {x // f x = y}

private theorem sum_test {E : Type*} [Fintype E] (f : E → E) (y : E) (k : ℤ) :
    (∑ x : E, if f x = y then k else 0) = multiplicity f y * k := by
  classical
  simp [multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]

private theorem regroup {E : Type*} [Fintype E] (f : E → E) (h : E → ℤ) :
    (∑ x : E, h (f x)) = ∑ y : E, multiplicity f y * h y := by
  classical
  simp_rw [← sum_test]
  rw [Finset.sum_comm]
  simp

private theorem mult_values (m : ℕ) [NeZero (2*m)] {a : GaloisField 2 (2*m)} (ha : a ≠ 0) :
    multiplicity (F (2*m) a) 0 = 1 ∧ ∀ y ≠ 0, multiplicity (F (2*m) a) y = 0 ∨
      multiplicity (F (2*m) a) y = 3 := by
  have hh (x : GaloisField 2 (2*m)) :
      multiplicity (F (2*m) a) (F (2*m) a x) = if x = 0 then 1 else 3 := by
    unfold multiplicity
    rw [counts m ha x]
    split <;> rfl
  have h0 : F (2*m) a 0 = 0 := by simp [F, tr]
  constructor
  · simpa [h0] using hh 0
  intro y hy
  by_cases h : ∃ x, F (2*m) a x = y
  · obtain ⟨x, rfl⟩ := h
    have hx : x ≠ 0 := fun h => hy (h ▸ h0)
    exact Or.inr ((hh x).trans (if_neg hx))
  · have : IsEmpty {x // F (2*m) a x = y} := ⟨fun x => h ⟨x.val,x.property⟩⟩
    simp [multiplicity]

private theorem walsh_at_zero {n : ℕ} [Fintype (GaloisField 2 n)]
    (f : GaloisField 2 n → GaloisField 2 n) (b : GaloisField 2 n) :
    walsh n f 0 b = ∑ x, chi (tr2 n (b * f x)) := by
  simp [walsh, finsum_eq_sum_of_fintype]

private theorem orth {n : ℕ} [NeZero n] [Fintype (GaloisField 2 n)] (y : GaloisField 2 n) :
    (∑ b, chi (tr2 n (b*y))) = if y = 0 then (Fintype.card (GaloisField 2 n) : ℤ) else 0 := by
  split_ifs with h
  · simp [h, tr2, chi]
  · simp_rw [mul_comm _ y]
    exact lin_sum_zero (traceDual n y) (by simpa using h)

private theorem correlation {n : ℕ} [NeZero n] [Fintype (GaloisField 2 n)]
    (f : GaloisField 2 n → GaloisField 2 n) (y : GaloisField 2 n) :
    (∑ b, walsh n f 0 b * chi (tr2 n (b*y))) =
      multiplicity f y * Fintype.card (GaloisField 2 n) := by
  simp_rw [walsh_at_zero, Finset.sum_mul, ← chi_add, tr2, ← map_add, ← mul_add]
  rw [Finset.sum_comm]
  change (∑ x, ∑ b, chi (tr2 n (b*(f x+y)))) = _
  simp_rw [orth, CharTwo.add_eq_zero]
  exact sum_test f y _

private theorem spectra_moments (m : ℕ) [NeZero (2*m)] [Fintype (GaloisField 2 (2*m))]
    {a : GaloisField 2 (2*m)} (ha : a ≠ 0) :
    let E := GaloisField 2 (2*m)
    let w := walsh (2*m) (F (2*m) a) 0
    let N : ℤ := Fintype.card E
    (∀ b, w b % 3 = 1) ∧ (∑ b : E, w b) = N ∧ (∑ b : E, (w b)^2) = (3*N-2)*N := by
  let n := 2*m
  let E := GaloisField 2 n
  let f := F n a
  let w := walsh n f 0
  let N : ℤ := Fintype.card E
  obtain ⟨h0, hnon⟩ := mult_values m ha
  change multiplicity f 0 = 1 at h0
  change ∀ y ≠ 0, multiplicity f y = 0 ∨ multiplicity f y = 3 at hnon
  constructor
  · intro b
    change walsh n f 0 b % 3 = 1
    rw [walsh_at_zero, regroup f (fun y => chi (tr2 n (b*y))), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))]
    have hd : 3 ∣ ∑ y ∈ (Finset.univ : Finset E).erase 0, multiplicity f y * chi (tr2 n (b*y)) := by
      apply Finset.dvd_sum
      intro y hy
      rcases hnon y (Finset.mem_erase.mp hy).1 with h | h <;> simp [h]
    have hfirst : multiplicity f 0 * chi (tr2 n (b*0)) = 1 := by simp [h0, tr2, chi]
    rw [hfirst, Int.add_emod, Int.emod_eq_zero_of_dvd hd]
    decide
  constructor
  · simpa [tr2, chi, h0] using correlation f 0
  · have hin : ∑ x : E, multiplicity f (f x) = 3*N-2 := by
      have hh (x : E) : multiplicity f (f x) = if x = 0 then 1 else 3 := by
        unfold multiplicity
        rw [counts m ha x]
        split <;> rfl
      simp only [hh]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))]
      rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_erase.mp hx).1)]
      simp [Finset.card_erase_of_mem, N, Nat.cast_sub (show 1 ≤ Fintype.card E from Fintype.card_pos)]
      ring
    change ∑ b : E, (w b)^2 = (3*N-2)*N
    calc
      _ = ∑ b : E, ∑ x : E, w b * chi (tr2 n (b*f x)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.mul_sum, ← walsh_at_zero, pow_two]
      _ = ∑ x : E, multiplicity f (f x) * N := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => correlation f (f x)
      _ = _ := by rw [← Finset.sum_mul, hin]

private noncomputable def phase {n : ℕ} (a u b x : GaloisField 2 n) : ZMod 2 :=
  tr2 n (u*x + b*F n a x)

private theorem phase_add {n : ℕ} (a u b z x : GaloisField 2 n) :
    phase a u b (z+x) = phase a u b z + phase a u b x + polarForm n a b z x := by
  simp only [phase, polarForm, tr2, mul_add, map_add]
  generalize Algebra.trace (ZMod 2) (GaloisField 2 n) (b * F n a z) = t
  generalize Algebra.trace (ZMod 2) (GaloisField 2 n) (b * F n a x) = s
  rw [← sub_eq_zero]
  linear_combination -(t+s) * (by decide : (2 : ZMod 2) = 0)

private theorem quad_expand {n : ℕ} (x z : GaloisField 2 n) (k : ℕ) :
    (z+x)^(2^k+1) = z^(2^k+1) + x^(2^k+1) + (z^(2^k)*x + z*x^(2^k)) := by
  simp only [pow_succ, add_pow_char_pow]
  ring

private theorem polar_explicit {n : ℕ} (a b z x : GaloisField 2 n) :
    polarForm n a b z x = tr2 n (b * ((z^2*x+z*x^2) +
      a⁻¹ * tr n (a^3 * (z^8*x+z*x^8)))) := by
  have h3 := quad_expand x z 1
  have h9 := quad_expand x z 3
  norm_num at h3 h9
  simp only [polarForm, F, h3, h9, tr, mul_add, map_add]
  congr 1
  ring_nf
  simp [CharTwo.two_eq_zero]

private theorem polar_add {n : ℕ} (a b z x y : GaloisField 2 n) :
    polarForm n a b z (x+y) = polarForm n a b z x + polarForm n a b z y := by
  have h2 := add_pow_char_pow x y 2 1
  have h8 := add_pow_char_pow x y 2 3
  norm_num at h2 h8
  simp only [polar_explicit, h2, h8, tr, tr2, mul_add, map_add]
  abel

private noncomputable def polarLin {n : ℕ} (a b z : GaloisField 2 n) :
    GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
  (AddMonoidHom.mk' (polarForm n a b z) (polar_add a b z)).toZModLinearMap 2

private theorem zero_mem_rad {n : ℕ} (a b : GaloisField 2 n) : 0 ∈ radicalSet n a b := by
  intro x
  simp [polar_explicit, tr2, tr]

private theorem rad_spectrum {n : ℕ} [NeZero n] [Fintype (GaloisField 2 n)]
    (a u b : GaloisField 2 n) :
    (walsh n (F n a) u b = 0 ↔ ∃ z ∈ radicalSet n a b, phase a u b z = 1) ∧
    (walsh n (F n a) u b ≠ 0 → walsh n (F n a) u b ^ 2 =
      (Fintype.card (GaloisField 2 n) : ℤ) * (radicalSet n a b).ncard) := by
  classical
  let E := GaloisField 2 n
  let p := phase a u b
  let R := radicalSet n a b
  let w := walsh n (F n a) u b
  have hw : w = ∑ x : E, chi (p x) := finsum_eq_sum_of_fintype _
  have bad (z : E) (hz : z ∈ R) (h1 : p z = 1) : w = 0 := by
    have hh := Equiv.sum_comp (Equiv.addLeft z) (fun x => chi (p x))
    change (∑ x : E, chi (phase a u b (z+x))) = _ at hh
    have H (x : E) : chi (phase a u b (z+x)) = chi 1 * chi (p x) := by
      rw [phase_add, hz x, add_zero, show phase a u b z = 1 from h1, chi_add]
    simp_rw [H] at hh
    change (∑ x : E, chi 1 * chi (p x)) = ∑ x : E, chi (p x) at hh
    rw [← Finset.mul_sum, ← hw, show chi 1 = -1 by decide] at hh
    omega
  have good (h : ∀ z ∈ R, p z = 0) : w^2 = (Fintype.card E : ℤ) * R.ncard := by
    have inner (z : E) : (∑ x : E, chi (polarForm n a b z x)) =
        if z ∈ R then (Fintype.card E : ℤ) else 0 := by
      split_ifs with hz
      · simp [hz _, chi]
      · apply lin_sum_zero (polarLin a b z)
        intro he
        exact hz (fun x => congrArg (fun l : E →ₗ[ZMod 2] ZMod 2 => l x) he)
    have hx (x z : E) : chi (p x) * chi (p (z+x)) = chi (p z) * chi (polarForm n a b z x) := by
      rw [← chi_add, ← chi_add]
      congr 1
      change phase a u b x + phase a u b (z+x) = _
      rw [phase_add]
      generalize phase a u b x = t
      change t + (phase a u b z + t + _) = phase a u b z + _
      linear_combination t * (by decide : (2 : ZMod 2) = 0)
    calc
      w^2 = ∑ x : E, ∑ y : E, chi (p x) * chi (p y) := by rw [hw, pow_two, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ x : E, ∑ z : E, chi (p x) * chi (p (z+x)) := by
        exact Finset.sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addRight x) (fun y => chi (p x)*chi (p y))).symm
      _ = ∑ z : E, chi (p z) * (if z ∈ R then (Fintype.card E : ℤ) else 0) := by
        simp_rw [hx]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, inner]
      _ = _ := by
        have hh (z : E) : chi (p z) * (if z ∈ R then (Fintype.card E : ℤ) else 0) =
            if z ∈ R then (Fintype.card E : ℤ) else 0 := by
          by_cases hz : z ∈ R <;> simp [hz, h, chi]
        simp_rw [hh]
        simp [Finset.sum_ite, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
        congr 1
  have pos : 0 < (Fintype.card E : ℤ) * R.ncard := by
    have hpos : 0 < R.ncard := (Set.ncard_pos (Set.toFinite R)).mpr ⟨0, zero_mem_rad a b⟩
    positivity
  change (w = 0 ↔ ∃ z ∈ R, p z = 1) ∧ _
  constructor
  · constructor
    · intro hw0
      by_contra! h
      have hh := good fun z hz => (bit_cases _).resolve_right (h z hz)
      rw [hw0] at hh
      exact pos.ne' (hh.symm.trans (by decide))
    · rintro ⟨z,hz,h1⟩
      exact bad z hz h1
  · intro hn
    exact good fun z hz => (bit_cases _).resolve_right (fun h => hn (bad z hz h))

private theorem moment_roots {E : Type*} [Zero E] [Fintype E] (w : E → ℤ) (d : ℤ)
    (hd : d^2 = Fintype.card E) (hd3 : d % 3 = 1)
    (hdiv : ∀ b, d ∣ w b) (hw3 : ∀ b, w b % 3 = 1)
    (hw0 : w 0 = Fintype.card E) (h1 : ∑ b, w b = Fintype.card E)
    (h2 : ∑ b, w b ^ 2 = (3*(Fintype.card E : ℤ)-2)*Fintype.card E) :
    ∀ b ≠ 0, w b = d ∨ w b = -2*d := by
  classical
  let P (b : E) := (w b-d)*(w b+2*d)
  have nonneg (b : E) : 0 ≤ P b := by
    obtain ⟨k,hk⟩ := hdiv b
    have H := hw3 b
    rw [hk, Int.mul_emod, hd3, one_mul, Int.emod_emod] at H
    have Hk : k ≤ -2 ∨ 1 ≤ k := by omega
    have hh : 0 ≤ (k-1)*(k+2) := Hk.elim
      (fun h => mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
      (fun h => mul_nonneg (by omega) (by omega))
    dsimp [P]
    rw [hk, show (d*k-d)*(d*k+2*d) = d^2*((k-1)*(k+2)) by ring]
    exact mul_nonneg (sq_nonneg d) hh
  have H : ∑ b, P b = P 0 := by
    have hP (b : E) : P b = w b^2 + d*w b - 2*d^2 := by dsimp [P]; ring
    simp_rw [hP]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h1, hd, hw0]
    simp
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))] at H
  have hh : ∑ b ∈ Finset.univ.erase (0 : E), P b = 0 := by omega
  intro b hb
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nonneg b)).mp hh b (Finset.mem_erase_of_ne_of_mem hb (Finset.mem_univ b))
  exact (mul_eq_zero.mp hp).imp (by omega) (by omega)

private theorem separate {n : ℕ} [NeZero n] {z : GaloisField 2 n} (hz : z ≠ 0) :
    ∃ u, tr2 n (u*z) = 1 := by
  by_contra! h
  apply hz
  apply (traceDual n).injective
  rw [map_zero]
  apply LinearMap.ext
  intro u
  change tr2 n (z*u) = 0
  rw [mul_comm]
  exact (bit_cases _).resolve_right (h u)

theorem walsh_zero_spec (m : ℕ) (hm : 1 ≤ m)
    (a : GaloisField 2 (2 * m)) (ha : a ≠ 0)
    (b : GaloisField 2 (2 * m)) (hb : b ≠ 0) :
    (walsh (2 * m) (F (2 * m) a) 0 b =
      if IsNonBent (2 * m) (F (2 * m) a) b
      then (-1 : ℤ) ^ (m - 1) * 2 * (2 ^ m : ℤ)
      else (-1 : ℤ) ^ m * (2 ^ m : ℤ)) ∧
    (IsNonBent (2 * m) (F (2 * m) a) b ↔ Set.ncard (radicalSet (2 * m) a b) = 4) ∧
    (∀ u : GaloisField 2 (2 * m),
      walsh (2 * m) (F (2 * m) a) u b = 0 ↔
        ∃ z ∈ radicalSet (2 * m) a b, tr2 (2 * m) (u * z) = 1) := by
  classical
  let n := 2*m
  let E := GaloisField 2 n
  let : NeZero (2*m) := ⟨by omega⟩
  let : Fintype E := Fintype.ofFinite _
  let f := F n a
  let w := walsh n f 0
  let R := radicalSet n a b
  let d := (-2 : ℤ)^m
  have hc : (Fintype.card E : ℤ) = (2^m : ℤ)^2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n (NeZero.ne _)]
    push_cast
    rw [← pow_mul]
    congr 1
    exact Nat.mul_comm _ _
  have hd : d^2 = Fintype.card E := by
    rw [hc]
    change ((-2 : ℤ)^m)^2 = ((2 : ℤ)^m)^2
    rw [pow_right_comm, pow_right_comm (2 : ℤ) m 2]
    norm_num
  obtain ⟨hw3,h1,h2⟩ := spectra_moments m ha
  have hnon (v : E) : w v ≠ 0 := by
    have h : w v % 3 = 1 := hw3 v
    omega
  have hsq (v : E) : w v ^ 2 = (Fintype.card E : ℤ) * (radicalSet n a v).ncard :=
    (rad_spectrum a 0 v).2 (hnon v)
  have hdiv (v : E) : d ∣ w v := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨(radicalSet n a v).ncard, by rw [hd]; exact hsq v⟩
  have hd3 : d % 3 = 1 := by
    simpa [d, Int.ModEq] using (show (-2 : ℤ) ≡ 1 [ZMOD 3] by decide).pow m
  have hw0 : w 0 = Fintype.card E := by
    simp [w, walsh_at_zero, tr2, chi, ← Nat.card_eq_fintype_card, E]
  have hroot := moment_roots w d hd hd3 hdiv hw3 hw0 h1 h2 b hb
  have hq (z : E) (hz : z ∈ R) : tr2 n (b*f z) = 0 := by
    apply (bit_cases _).resolve_right
    intro h
    exact hnon b ((rad_spectrum a 0 b).1.mpr ⟨z,hz, by simpa [phase, f] using h⟩)
  have hsup (u : E) : walsh n f u b = 0 ↔ ∃ z ∈ R, tr2 n (u*z) = 1 := by
    rw [(rad_spectrum a u b).1]
    apply exists_congr
    intro z
    apply and_congr_right
    intro hz
    have hh : phase a u b z = tr2 n (u*z) + tr2 n (b*f z) := map_add _ _ _
    rw [hh, hq z hz, add_zero]
  have hzc : (∀ z ∈ R, z = 0) ↔ R.ncard = 1 := by
    have hz : (0 : E) ∈ R := zero_mem_rad a b
    constructor
    · intro h
      have hh : R = {0} := Set.Subset.antisymm (fun x hx => h x hx) (Set.singleton_subset_iff.mpr hz)
      simp [hh]
    · intro h
      obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp h
      rw [ht] at hz ⊢
      simpa using hz.symm
  have hNB : IsNonBent n f b ↔ R.ncard ≠ 1 := by
    constructor
    · rintro ⟨_,u,hu⟩ hcard
      obtain ⟨z,hz,ht⟩ := (hsup u).mp hu
      simp [(hzc.mpr hcard) z hz, tr2] at ht
    · intro hh
      have hh' : ¬ ∀ z ∈ R, z = 0 := fun h => hh (hzc.mp h)
      push Not at hh'
      obtain ⟨z,hz,hne⟩ := hh'
      obtain ⟨u,hu⟩ := separate hne
      exact ⟨hb,u,(hsup u).mpr ⟨z,hz,hu⟩⟩
  have hcpos : (0 : ℤ) < Fintype.card E := by positivity
  have hneg : (-1 : ℤ)^(m-1)*2*2^m = -2*d := by
    dsimp [d]
    rw [show (-2 : ℤ) = (-1)*2 by norm_num, mul_pow]
    have hsg : (-1 : ℤ)^m = -((-1)^(m-1)) := by
      conv_lhs => rw [show m = (m-1)+1 by omega, pow_succ]
      ring
    rw [hsg]
    ring
  have hpos : (-1 : ℤ)^m*2^m = d := by rw [← mul_pow]; rfl
  change (w b = if IsNonBent n f b then _ else _) ∧ (IsNonBent n f b ↔ R.ncard = 4) ∧ _
  refine ⟨?_, ?_, hsup⟩ <;> rcases hroot with hh | hh
  all_goals have hs := hsq b
  all_goals change w b ^ 2 = (Fintype.card E : ℤ) * R.ncard at hs
  all_goals rw [hh] at hs
  · have hc1 : R.ncard = 1 := by exact_mod_cast (show (R.ncard : ℤ) = 1 by nlinarith [hd])
    rw [if_neg (fun h => (hNB.mp h) hc1), hpos, hh]
  · have hc4 : R.ncard = 4 := by exact_mod_cast (show (R.ncard : ℤ) = 4 by nlinarith [hd])
    rw [if_pos (hNB.mpr (by omega)), hneg, hh]
  · have hc1 : R.ncard = 1 := by exact_mod_cast (show (R.ncard : ℤ) = 1 by nlinarith [hd])
    rw [hNB, hc1]; decide
  · have hc4 : R.ncard = 4 := by exact_mod_cast (show (R.ncard : ℤ) = 4 by nlinarith [hd])
    rw [hNB, hc4]; decide

private theorem proj_nonbent {n : ℕ} {f : GaloisField 2 n → GaloisField 2 n}
    {W : Submodule (ZMod 2) (GaloisField 2 n × GaloisField 2 n)} (hW : IsWalshZeroSpace n f W)
    {b : GaloisField 2 n} (hb : b ∈ W.map (LinearMap.snd _ _ _)) (hn : b ≠ 0) :
    IsNonBent n f b := by
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := hb
  exact ⟨hn,u,hW.2 _ hp (fun h => hn (congrArg Prod.snd h))⟩

private theorem space_sum_bounds (m : ℕ) [NeZero (2*m)] (a : GaloisField 2 (2*m)) (ha : a ≠ 0)
    (B : Submodule (ZMod 2) (GaloisField 2 (2*m))) [Fintype B] :
    let S := ∑ b : B, walsh (2*m) (F (2*m) a) 0 b
    0 ≤ S ∧ S ≤ 3*(2^m : ℤ)^2 := by
  classical
  let n := 2*m
  let E := GaloisField 2 n
  let : Fintype E := Fintype.ofFinite _
  let f := F n a
  let X (y : E) := ∑ b : B, chi (tr2 n (b.val*y))
  have hX (y : E) : 0 ≤ X y := by
    let l' : B →ₗ[ZMod 2] ZMod 2 := (traceDual n y).comp B.subtype
    have H : X y = ∑ b : B, chi (l' b) := by
      dsimp [X]; exact Finset.sum_congr rfl fun b _ => congrArg chi (congrArg (tr2 n) (mul_comm b.val y))
    rw [H]
    by_cases h : l' = 0
    · simp [h, chi]
    · rw [lin_sum_zero l' h]
  have hT : ∑ y : E, X y = (2^m : ℤ)^2 := by
    dsimp [X]
    rw [Finset.sum_comm]
    have hh (b : B) : (∑ y : E, chi (tr2 n (b.val*y))) =
        if b = 0 then (Fintype.card E : ℤ) else 0 := by
      simpa only [mul_comm b.val, Submodule.coe_eq_zero] using orth b.val
    simp_rw [hh]
    simp [← Nat.card_eq_fintype_card, GaloisField.card 2 n (NeZero.ne _), E, n, pow_mul]
    rw [pow_right_comm (2 : ℤ) m 2]
    norm_num
  have H : (∑ b : B, walsh n f 0 b.val) = ∑ y : E, multiplicity f y * X y := by
    simp_rw [walsh_at_zero]
    rw [Finset.sum_comm]
    exact regroup f X
  change 0 ≤ (∑ b : B, walsh n f 0 b.val) ∧ _
  rw [H]
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hX y)
  · rw [← hT, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_right _ (hX y)
    obtain ⟨h0, hn⟩ := mult_values m ha
    by_cases hy : y = 0
    · exact le_of_eq_of_le (hy ▸ h0) (by decide)
    · rcases hn y hy with h | h <;> change multiplicity (F (2*m) a) y ≤ 3 <;> omega

private theorem proj_sum (m : ℕ) (hm : 1 ≤ m) (a : GaloisField 2 (2*m)) (ha : a ≠ 0)
    (B : Submodule (ZMod 2) (GaloisField 2 (2*m))) [Fintype B]
    (hB : ∀ b ∈ B, b ≠ 0 → IsNonBent (2*m) (F (2*m) a) b) :
    (∑ b : B, walsh (2*m) (F (2*m) a) 0 b) =
      (2^m : ℤ)^2 + (2^Module.finrank (ZMod 2) B - 1) * ((-1 : ℤ)^(m-1)*2*2^m) := by
  classical
  let n := 2*m
  let E := GaloisField 2 n
  let : NeZero (2*m) := ⟨by omega⟩
  let : Fintype E := Fintype.ofFinite _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : B))]
  have hh (x : B) (hx : x ∈ Finset.univ.erase (0 : B)) :
      walsh n (F n a) 0 x = (-1 : ℤ)^(m-1)*2*2^m := by
    have hn : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    rw [(walsh_zero_spec m hm a ha x.val hn).1, if_pos (hB x.val x.property hn)]
  rw [Finset.sum_congr rfl hh]
  have h0 : walsh n (F n a) 0 0 = (2^m : ℤ)^2 := by
    simp [walsh_at_zero, tr2, chi, ← Nat.card_eq_fintype_card, GaloisField.card 2 n (NeZero.ne _), n, pow_mul]
    rw [pow_right_comm (2 : ℤ) m 2]
    norm_num
  change walsh n (F n a) 0 0 + _ = _
  rw [h0]
  have hc : Fintype.card B = 2^Module.finrank (ZMod 2) B := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  simp [Finset.card_erase_of_mem, hc]

theorem case_even_m (m : ℕ) (hm : 2 ≤ m) (heven : Even m)
    (a : GaloisField 2 (2 * m)) (ha : a ≠ 0) :
    ¬ ∃ g : GaloisField 2 (2 * m) → GaloisField 2 (2 * m),
      CCZEquiv (2 * m) (F (2 * m) a) g ∧ Function.Bijective g := by
  classical
  rintro ⟨g,hg,hp⟩
  obtain ⟨W,hW,hd⟩ := exists_large_walsh_zero_space m (by omega) a g hg hp
  let : NeZero (2*m) := ⟨by omega⟩
  let B := W.map (LinearMap.snd (ZMod 2) _ _)
  let : Fintype B := Fintype.ofFinite _
  have hs := (space_sum_bounds m a ha B).1
  rw [proj_sum m (by omega) a ha B (fun _ h hn => proj_nonbent hW h hn)] at hs
  have hh : Odd (m-1) := by obtain ⟨k,hk⟩ := heven; exact ⟨k-1, by omega⟩
  rw [hh.neg_one_pow] at hs
  have hge : (2 : ℤ)^m ≤ 2^Module.finrank (ZMod 2) B := pow_le_pow_right₀ (by decide) hd
  have hfour : (4 : ℤ) ≤ 2^m := (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm : (2 : ℤ)^2 ≤ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show (0 : ℤ) ≤ 2^m by positivity),
    mul_nonneg (sub_nonneg.mpr hfour) (show (0 : ℤ) ≤ 2^m by positivity)]

private theorem gold_rule (m : ℕ) (hm : 1 ≤ m) (a : GaloisField 2 (2*m)) (ha : a ≠ 0)
    (b : GaloisField 2 (2*m)) (hb : b ≠ 0) (htr : tr2 (2*m) (b*a⁻¹) = 0) :
    (IsNonBent (2*m) (F (2*m) a) b ↔ IsCube (2*m) b) ∧
    ∀ z, z ∈ radicalSet (2*m) a b ↔ z = 0 ∨ b*z^3 = 1 := by
  let n := 2*m
  let E := GaloisField 2 n
  let : NeZero (2*m) := ⟨by omega⟩
  have polar (z x : E) : polarForm n a b z x =
      tr2 n (((b*z^2)^2+b*z)*x^2) := by
    rw [polar_explicit]
    have drop (c : E) : tr2 n (b*(a⁻¹*tr n c)) = 0 := by
      change tr2 n (b*(a⁻¹*algebraMap (ZMod 2) E (tr2 n c))) = 0
      rcases bit_cases (tr2 n c) with h | h
      · rw [h, map_zero, mul_zero, mul_zero]; exact map_zero _
      · rw [h, map_one, mul_one]; exact htr
    rw [mul_add, show ∀ v w : E, tr2 n (v+w) = tr2 n v + tr2 n w from fun _ _ => map_add _ _ _, drop, add_zero]
    have ht (v w : E) : tr2 n (v+w) = tr2 n v + tr2 n w := map_add _ _ _
    rw [mul_add, ht, add_mul, ht, ← trace_sq (b*(z^2*x))]
    congr 1 <;> congr 1 <;> ring
  have rad (z : E) : z ∈ radicalSet n a b ↔ z = 0 ∨ b*z^3 = 1 := by
    have H : z ∈ radicalSet n a b ↔ (b*z^2)^2+b*z = 0 := by
      constructor
      · intro hz
        by_contra hn
        obtain ⟨y,hy⟩ := separate hn
        obtain ⟨x,hx⟩ := (frobeniusEquiv E 2).surjective y
        change x^2 = y at hx
        have h := hz x
        rw [polar, hx, mul_comm, hy] at h
        exact one_ne_zero h
      · intro h x
        simp [polar, h, tr2]
    rw [H]
    have hh : (b*z^2)^2+b*z = b*z*(b*z^3+1) := by ring
    rw [hh, mul_eq_zero, mul_eq_zero, CharTwo.add_eq_zero]
    tauto
  refine ⟨?_, rad⟩
  have supp := (walsh_zero_spec m hm a ha b hb).2.2
  constructor
  · rintro ⟨_,u,hu⟩
    obtain ⟨z,hz,h1⟩ := (supp u).1 hu
    rcases (rad z).1 hz with h | h
    · simp [h, tr2] at h1
    · exact ⟨hb,z⁻¹, by rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left h).symm⟩
  · rintro ⟨_,y,hy⟩
    have hn : y ≠ 0 := by rintro rfl; simp [← hy] at hb
    have hz : y⁻¹ ∈ radicalSet n a b := (rad _).2 (.inr (by simp [← hy, inv_pow, hn]))
    obtain ⟨u,hu⟩ := separate (inv_ne_zero hn)
    exact ⟨hb,u,(supp u).2 ⟨y⁻¹,hz,hu⟩⟩

private theorem polar_symm {n : ℕ} (a b x y : GaloisField 2 n) :
    polarForm n a b x y = polarForm n a b y x := by
  unfold polarForm
  rw [add_comm x y]
  rw [add_right_comm (F n a (y+x))]

private def radSpace {n : ℕ} (a b : GaloisField 2 n) : Submodule (ZMod 2) (GaloisField 2 n) where
  carrier := radicalSet n a b
  zero_mem' := zero_mem_rad a b
  add_mem' := by
    intro x y hx hy z
    rw [polar_symm, polar_add, polar_symm a b z x, polar_symm a b z y, hx z, hy z, add_zero]
  smul_mem' := by
    intro c x hx
    rcases bit_cases c with h | h <;> simp [h, hx, zero_mem_rad]

private theorem find_witness {n : ℕ} [NeZero n] (H R : Submodule (ZMod 2) (GaloisField 2 n))
    (v : GaloisField 2 n)
    (h : ∀ t ∈ H, ∃ z ∈ R, tr2 n ((v+t)*z) = 1) :
    ∃ z ∈ (Algebra.traceForm (ZMod 2) (GaloisField 2 n)).orthogonal H,
      z ∈ R ∧ tr2 n (v*z) = 1 := by
  let T := Algebra.traceForm (ZMod 2) (GaloisField 2 n)
  have hd (S : Submodule (ZMod 2) (GaloisField 2 n)) : T.orthogonal (T.orthogonal S) = S :=
    LinearMap.BilinForm.orthogonal_orthogonal (traceForm_nondegenerate _ _) (Algebra.traceForm_isSymm _).isRefl S
  let S := H ⊔ T.orthogonal R
  have hn : v ∉ S := by
    intro hv
    obtain ⟨t,ht,u,hu,he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨z,hz,h1⟩ := h t ht
    have hh : v+t = u := by rw [← he, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [hh, mul_comm] at h1
    have hh0 : tr2 n (z*u) = 0 := hu z hz
    exact one_ne_zero (h1.symm.trans hh0)
  have hh : ¬ ∀ z ∈ T.orthogonal S, T z v = 0 := by
    intro he
    exact hn (hd S ▸ (show v ∈ T.orthogonal (T.orthogonal S) from he))
  push Not at hh
  obtain ⟨z,hz,h1⟩ := hh
  have hzH : z ∈ T.orthogonal H := fun t ht => hz t (Submodule.mem_sup_left ht)
  have hzR : z ∈ T.orthogonal (T.orthogonal R) := fun t ht => hz t (Submodule.mem_sup_right ht)
  rw [hd] at hzR
  refine ⟨z,hzH,hzR,?_⟩
  rw [mul_comm]
  exact (bit_cases _).resolve_left h1

set_option maxHeartbeats 900000 in
theorem odd_m_witness (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m)
    (a : GaloisField 2 (2 * m)) (ha : a ≠ 0)
    (W : Submodule (ZMod 2) (GaloisField 2 (2 * m) × GaloisField 2 (2 * m)))
    (hW : IsWalshZeroSpace (2 * m) (F (2 * m) a) W)
    (hdim : m ≤ Module.finrank (ZMod 2)
      (W.map (LinearMap.snd (ZMod 2) (GaloisField 2 (2 * m)) (GaloisField 2 (2 * m))))) :
    ∃ (B P : Submodule (ZMod 2) (GaloisField 2 (2 * m)))
      (φ : B →ₗ[ZMod 2] GaloisField 2 (2 * m)),
      Module.finrank (ZMod 2) B = m ∧
      Module.finrank (ZMod 2) P = m ∧
      (∀ b ∈ B, b ≠ 0 → IsNonBent (2 * m) (F (2 * m) a) b) ∧
      (∀ b : B, (b : GaloisField 2 (2 * m)) ≠ 0 →
        ∃ z ∈ P, z ∈ radicalSet (2 * m) a b ∧ tr2 (2 * m) (φ b * z) = 1) ∧
      (∀ b : GaloisField 2 (2 * m), b ≠ 0 → tr2 (2 * m) (b * a⁻¹) = 0 →
        (IsNonBent (2 * m) (F (2 * m) a) b ↔ IsCube (2 * m) b) ∧
        (∀ z : GaloisField 2 (2 * m), z ∈ radicalSet (2 * m) a b ↔ z = 0 ∨ b * z ^ 3 = 1)) := by
  classical
  let n := 2*m
  let E := GaloisField 2 n
  let : NeZero (2*m) := ⟨by omega⟩
  let B := W.map (LinearMap.snd (ZMod 2) E E)
  let : Fintype B := Fintype.ofFinite _
  have hB (b : E) (h : b ∈ B) (hn : b ≠ 0) : IsNonBent n (F n a) b := proj_nonbent hW h hn
  have hdB : Module.finrank (ZMod 2) B = m := by
    refine le_antisymm ?_ hdim
    by_contra! h
    have hs := (space_sum_bounds m a ha B).2
    rw [proj_sum m (by omega) a ha B hB] at hs
    have hh : Even (m-1) := by obtain ⟨k,hk⟩ := hodd; exact ⟨k,by omega⟩
    rw [hh.neg_one_pow] at hs
    have hge : (2 : ℤ)^(m+1) ≤ 2^Module.finrank (ZMod 2) B := pow_le_pow_right₀ (by decide) h
    rw [pow_succ] at hge
    have h8 : (8 : ℤ) ≤ 2^m := (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm : (2 : ℤ)^3 ≤ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show (0 : ℤ) ≤ 2^m by positivity),
      mul_nonneg (sub_nonneg.mpr h8) (show (0 : ℤ) ≤ 2^m by positivity)]
  let fst := (LinearMap.fst (ZMod 2) E E).domRestrict W
  let snd := (LinearMap.snd (ZMod 2) E E).domRestrict W
  let π := snd.codRestrict B (fun w => ⟨w.val,w.property,rfl⟩)
  have hsur : Function.Surjective π := by
    rintro ⟨b,⟨w,hw,rfl⟩⟩
    exact ⟨⟨w,hw⟩,rfl⟩
  have hr := LinearMap.range_eq_top.mpr hsur
  obtain ⟨ι,hι⟩ := π.exists_rightInverse_of_surjective hr
  let φ := fst.comp ι
  have hlift (b : B) : (φ b,b.val) ∈ W := by
    have hπ : π (ι b) = b := LinearMap.congr_fun hι b
    have hh : (ι b).val = (φ b,b.val) := Prod.ext rfl (congrArg Subtype.val hπ)
    exact hh ▸ (ι b).property
  let k := fst.domRestrict π.ker
  let H := LinearMap.range k
  let T := Algebra.traceForm (ZMod 2) E
  let P := T.orthogonal H
  have hk (x : π.ker) : x.val.val.2 = 0 := congrArg Subtype.val (show π x.val = 0 from x.property)
  have hi : Function.Injective k := by
    intro x y h
    exact Subtype.ext (Subtype.ext (Prod.ext h ((hk x).trans (hk y).symm)))
  have hdP : Module.finrank (ZMod 2) P = m := by
    have hD := π.finrank_range_add_finrank_ker
    rw [hr, finrank_top, hdB, hW.1] at hD
    change Module.finrank (ZMod 2) (T.orthogonal (LinearMap.range k)) = m
    rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate _ _),
      LinearMap.finrank_range_of_inj hi, GaloisField.finrank 2 (NeZero.ne _)]
    dsimp [n]; omega
  refine ⟨B,P,φ,hdB,hdP,hB,?_,gold_rule m (by omega) a ha⟩
  intro b hb
  apply find_witness H (radSpace a b.val)
  rintro t ⟨v,rfl⟩
  have ht : (k v,(0 : E)) ∈ W := (show v.val.val = (k v,0) from Prod.ext rfl (hk v)) ▸ v.val.property
  have hpair : (φ b + k v,b.val) ∈ W := by simpa using W.add_mem (hlift b) ht
  have hn : (φ b + k v,b.val) ≠ 0 := fun h => hb (congrArg Prod.snd h)
  exact ((walsh_zero_spec m (by omega) a ha b hb).2.2 _).mp (hW.2 _ hpair hn)

end BelliniAPN.Part1

namespace BelliniAPN.Part2

open BelliniAPN
open Finset
open scoped Classical

section Moments

variable {E : Type*} [Field E] [CharP E 2]
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

private def pt (v : D → E) (t : D → Bool) : E := ∑ j, if t j then v j else 0

-- Each unused coordinate doubles the contribution, making it zero in characteristic two.
omit [DecidableEq I] in
private lemma selectors (f : I → D) :
    (∑ t : D → Bool, (if ∀ i, t (f i) = true then (1 : E) else 0)) =
      (if Function.Surjective f then 1 else 0) := by
  classical
  let g (j : D) (b : Bool) : E := if j ∈ Set.range f → b = true then 1 else 0
  have H (t : D → Bool) :
      (if ∀ i, t (f i) = true then (1 : E) else 0) = ∏ j, g j (t j) := by
    simp only [g, prod_boole, mem_univ, true_implies]
    congr 1
    exact propext ⟨fun h j ⟨i, hi⟩ => hi ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩
  simp_rw [H]
  rw [← Fintype.prod_sum]
  by_cases hf : Function.Surjective f
  · simp [hf, g, show ∀ j, j ∈ Set.range f from hf]
  · obtain ⟨j, hj⟩ := not_forall.mp hf
    rw [if_neg hf]
    apply prod_eq_zero (mem_univ j)
    rw [Fintype.sum_bool]
    simp only [g, show j ∉ Set.range f from hj, false_implies, if_true,
      CharTwo.add_self_eq_zero]

private lemma moment (r : I → ℕ) (v : D → E) :
    (∑ t : D → Bool, (pt v t) ^ (∑ i, 2 ^ r i)) =
    ∑ f : I → D, if Function.Surjective f then ∏ i, v (f i) ^ (2 ^ r i) else 0 := by
  classical
  simp_rw [← Finset.prod_pow_eq_pow_sum, pt, sum_pow_char_pow, Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have H (t : D → Bool) :
      (∏ i, (if t (f i) then v (f i) else 0) ^ (2 ^ r i)) =
      (if ∀ i, t (f i) = true then (1 : E) else 0) * ∏ i, v (f i) ^ (2 ^ r i) := by
    have hh (i : I) : (if t (f i) then v (f i) else 0) ^ (2 ^ r i) =
        (if t (f i) then v (f i) ^ (2 ^ r i) else 0) := by
      split <;> simp
    simp_rw [hh]
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies]
    split <;> simp_all
  simp_rw [H]
  rw [← sum_mul, selectors]
  split <;> simp

private lemma smallMoment (r : I → ℕ) (v : D → E) (h : Fintype.card I < Fintype.card D) :
    (∑ t : D → Bool, (pt v t) ^ (∑ i, 2 ^ r i)) = 0 := by
  classical
  rw [moment]
  apply sum_eq_zero
  intro f _
  simp [show ¬ Function.Surjective f from fun hf => h.not_ge (Fintype.card_le_of_surjective f hf)]

-- For a square matrix, the surviving selections are exactly the permutations.
private lemma squareMoment (r : D → ℕ) (v : D → E) :
    (∑ t : D → Bool, (pt v t) ^ (∑ i, 2 ^ r i)) =
      (Matrix.of fun j i => v j ^ (2 ^ r i)).det := by
  classical
  rw [moment, ← sum_filter, Matrix.det_apply]
  refine sum_bij' (fun f hf => Equiv.ofBijective f
    (Finite.surjective_iff_bijective.mp (mem_filter.mp hf).2))
    (fun (σ : Equiv.Perm D) _ => (σ : D → D)) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro σ _
    simp [σ.surjective]
  · intros
    rfl
  · intros
    ext
    rfl
  · intro f hf
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective f
      (Finite.surjective_iff_bijective.mp (mem_filter.mp hf).2))) with h | h <;>
      simp [h, Units.smul_def, CharTwo.neg_eq]

end Moments

private def cubeExp (m : ℕ) : ℕ := ∑ j ∈ range m, 2 ^ (2 * j)

private lemma cubeExp_spec (m : ℕ) : 3 * cubeExp m + 1 = 2 ^ (2 * m) := by
  simpa [cubeExp, pow_mul, mul_comm 3] using geom_sum_mul_add (3 : ℕ) m

private lemma momentShift {m : ℕ} (hm : 0 < m) (x : GaloisField 2 (2 * m)) (e : ℕ)
    (he : 0 < e) (hx : x ≠ 0 → IsCube (2 * m) x) :
    x ^ e = x ^ (e + cubeExp m) := by
  classical
  by_cases hz : x = 0
  · simp [hz, he.ne']
  obtain ⟨_, y, hy⟩ := hx hz
  have hyn : y ≠ 0 := by rintro rfl; simp_all
  let _ := Fintype.ofFinite (GaloisField 2 (2 * m))
  have hc := GaloisField.card 2 (2 * m) (by omega)
  rw [Nat.card_eq_fintype_card] at hc
  have H := FiniteField.pow_card_sub_one_eq_one y hyn
  rw [hc, show 2 ^ (2 * m) - 1 = 3 * cubeExp m by have := cubeExp_spec m; omega,
    pow_mul, hy] at H
  rw [pow_add, H, mul_one]

-- Carry at the two central even positions, then remove or split the bit at twice k.
private lemma shiftBits {E : Type*} [Field E] [CharP E 2] {m i e : ℕ}
    (hm : 5 ≤ m) (ho : Odd m) (hi : 0 < i) (hi' : i ≤ m - 3)
    (he : e + 2 ^ i + 1 = 2 ^ m + 2 ^ (m - 1)) (v : Fin (m-1) → E) :
    (∑ t : Fin (m-1) → Bool, (pt v t) ^ (e + cubeExp m)) = 0 := by
  classical
  obtain ⟨h, hh⟩ := ho
  let k := (i + 1) / 2
  have hk : 0 < k ∧ k < h := by dsimp [k]; omega
  let f (j : ℕ) := 2 ^ (2 * j)
  let s := (((range m).erase 0).erase h).erase (h+1)
  let u := s.erase k
  have h0 : 0 ∈ range m := by simp; omega
  have h1 : h ∈ (range m).erase 0 := by simp; omega
  have h2 : h+1 ∈ ((range m).erase 0).erase h := by simp; omega
  have h3 : k ∈ s := by simp [s]; omega
  have H0 := add_sum_erase _ f h0
  have H1 := add_sum_erase _ f h1
  have H2 := add_sum_erase _ f h2
  have H3 := add_sum_erase _ f h3
  change f k + ∑ j ∈ u, f j = ∑ j ∈ s, f j at H3
  change f (h+1) + ∑ j ∈ s, f j = _ at H2
  change _ = cubeExp m at H0
  have hc : u.card = m-4 := by
    simp only [u, s, card_erase_of_mem h3, card_erase_of_mem h2, card_erase_of_mem h1,
      card_erase_of_mem h0, card_range]
    omega
  have Hh : f h = 2 ^ (m-1) := by unfold f; congr 1; omega
  have Hp : f (h+1) = 2 ^ m * 2 := by
    rw [← pow_succ]; unfold f; congr 1; omega
  have Hm : 2 ^ m = 2 ^ (m-1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have Hbig : 2 ^ (m+2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
  have H : e + cubeExp m + 2 ^ i = (∑ j ∈ u, f j) + f k + 2 ^ (m+2) := by
    have Hf : f 0 = 1 := rfl
    omega
  by_cases hev : 2*k = i
  · have Hk : f k = 2 ^ i := by simp [f, hev]
    have eqn : e + cubeExp m = 2^(m+2) + ∑ j ∈ u, f j := by omega
    let r : Option u → ℕ := Option.elim' (m+2) (fun j => 2 * j.val)
    have hr : (∑ j, 2 ^ r j) = e + cubeExp m := by
      rw [eqn, Fintype.sum_option]; simp [r, f]; exact sum_attach u f
    rw [← hr]
    exact smallMoment r v (by simp [hc]; omega)
  · have Hk : f k = 2 ^ i * 2 := by
      rw [← pow_succ]; unfold f; congr 1; dsimp [k] at *; omega
    have eqn : e + cubeExp m = 2^i + (2^(m+2) + ∑ j ∈ u, f j) := by omega
    let r : Option (Option u) → ℕ := Option.elim' i
      (Option.elim' (m+2) (fun j => 2 * j.val))
    have hr : (∑ j, 2 ^ r j) = e + cubeExp m := by
      rw [eqn, Fintype.sum_option, Fintype.sum_option]; simp [r, f]; exact sum_attach u f
    rw [← hr]
    exact smallMoment r v (by simp [hc]; omega)

section Moore

variable {E : Type*} [Field E] [CharP E 2] {d : ℕ}

private lemma ptPow (v : Fin d → E) (t : Fin d → Bool) (k : ℕ) :
    pt v t ^ (2 ^ k) = pt (fun j => v j ^ (2 ^ k)) t := by
  unfold pt
  rw [sum_pow_char_pow]
  apply sum_congr rfl
  intro j _
  split <;> simp

private lemma ptCombine (v : Fin d → E) (c : Fin d → E) (t : Fin d → Bool) :
    ∑ i : Fin d, c i * pt v t ^ (2 ^ i.val) =
      pt (fun j => ∑ i : Fin d, c i * v j ^ (2 ^ i.val)) t := by
  simp_rw [ptPow, pt, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split <;> simp_all

private def moore (v : Fin d → E) : Matrix (Fin d) (Fin d) E :=
  Matrix.of fun j i => v j ^ (2 ^ i.val)

-- A dependence would give a nonzero polynomial with more roots than its degree.
private lemma moore_regular [Module (ZMod 2) E] (hd : 0 < d) (v : Fin d → E)
    {V : Submodule (ZMod 2) E} [Fintype V]
    (hv : ∀ x : V, ∃ t, x.val = pt v t) (hV : Fintype.card V = 2 ^ d) :
    (moore v).det ≠ 0 := by
  classical
  intro h
  obtain ⟨c, hc, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let P : Polynomial E := ∑ i : Fin d, Polynomial.monomial (2 ^ i.val) (c i)
  have he (x : V) : P.eval x.val = 0 := by
    obtain ⟨t, ht⟩ := hv x
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ht]
    rw [ptCombine]
    have hz (j : Fin d) : ∑ i : Fin d, c i * v j ^ (2 ^ i.val) = 0 := by
      simpa [Matrix.mulVec, dotProduct, moore, mul_comm] using congrFun hcv j
    simp [hz, pt]
  have hdeg : P.natDegree ≤ 2 ^ (d-1) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide)
      (show i.val ≤ d-1 by omega))
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    Subtype.val_injective he (by
      rw [hV]
      exact hdeg.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  apply hc
  funext j
  have H := congrArg (fun p : Polynomial E => p.coeff (2 ^ j.val)) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Nat.pow_right_inj (by decide : 1 < 2), Fin.val_inj] using H

end Moore

-- Replacing an interior column gives a moment that vanishes after shifting the exponent.
private lemma replacement {m : ℕ} (hm : 5 ≤ m) (ho : Odd m)
    (v : Fin (m-1) → GaloisField 2 (2*m))
    (hv : ∀ t, pt v t ≠ 0 → IsCube (2*m) (pt v t))
    (i : Fin (m-1)) (hi : 0 < i.val) (hi' : i.val ≤ m-3) :
    ((moore v).updateCol i (fun j => v j ^ (2^m))).det = 0 := by
  classical
  let r := Function.update (fun j : Fin (m-1) => j.val) i m
  let e := ∑ j, 2 ^ r j
  have he : e + 2 ^ i.val + 1 = 2 ^ m + 2 ^ (m-1) := by
    have H := univ.add_sum_erase (fun j : Fin (m-1) => 2 ^ j.val) (mem_univ i)
    have G := geom_sum_mul_add (1 : ℕ) (m-1)
    rw [← Fin.sum_univ_eq_sum_range] at G
    have H' := univ.add_sum_erase (fun j => 2 ^ r j) (mem_univ i)
    have eqs : ∑ j ∈ univ.erase i, 2 ^ r j =
        ∑ j ∈ univ.erase i, 2 ^ j.val := by
      apply sum_congr rfl
      intro j hj
      simp [r, (mem_erase.mp hj).1]
    rw [eqs] at H'
    change _ + _ = e at H'
    simp [r] at H'
    norm_num at G
    omega
  have hepos : 0 < e := by
    have h := single_le_sum (f := fun j => 2 ^ r j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact lt_of_lt_of_le (by positivity) h
  have HM : (moore v).updateCol i (fun j => v j ^ (2^m)) =
      Matrix.of (fun j k => v j ^ (2 ^ r k)) := by
    ext j k
    by_cases h : k = i <;> simp [moore, r, h]
  rw [HM, ← squareMoment]
  change (∑ t, pt v t ^ e) = 0
  calc
    _ = ∑ t, pt v t ^ (e + cubeExp m) :=
      sum_congr rfl (fun t _ => momentShift (by omega) _ _ hepos (hv t))
    _ = 0 := shiftBits hm ho hi hi' he v

private lemma sparse {m : ℕ} (hm : 5 ≤ m) (ho : Odd m)
    (V : Submodule (ZMod 2) (GaloisField 2 (2*m)))
    (hdim : Module.finrank (ZMod 2) V = m-1)
    (hcube : ∀ x ∈ V, x ≠ 0 → IsCube (2*m) x) :
    ∃ a b : GaloisField 2 (2*m), ∀ x ∈ V,
      x ^ (2^m) = a * x + b * x ^ (2^(m-2)) := by
  classical
  let E := GaloisField 2 (2*m)
  let _ := Fintype.ofFinite V
  let B := Module.finBasisOfFinrankEq (ZMod 2) V hdim
  let v (i : Fin (m-1)) : E := (B i : V).val
  have hv (x : V) : ∃ t, x.val = pt v t := by
    refine ⟨fun j => decide (B.repr x j = 1), ?_⟩
    have H := congrArg Subtype.val (B.sum_repr x)
    change (∑ i, B.repr x i • B i : V).val = x.val at H
    rw [← H, Submodule.coe_sum]
    apply sum_congr rfl
    intro j _
    have hb (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hb (B.repr x j) with hh | hh <;> simp [hh, v]
  have hcard : Fintype.card V = 2 ^ (m-1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hdim, ZMod.card]
  have hreg := moore_regular (by omega : 0 < m-1) v hv hcard
  let A := moore v
  obtain ⟨c, hcv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hreg))) (fun j => v j ^ (2^m))
  have H (j) : (∑ i : Fin (m-1), c i * v j ^ (2 ^ i.val)) = v j ^ (2^m) := by
    simpa [A, Matrix.mulVec, dotProduct, moore, mul_comm] using congrFun hcv j
  have hn (i : Fin (m-1)) (hi : 0 < i.val) (hi' : i.val ≤ m-3) : c i = 0 := by
    have hvMem (t) : pt v t ∈ V := by
      apply V.sum_mem
      intro j _
      split <;> simp [v, (B j).property]
    have K := replacement hm ho v (fun t => hcube _ (hvMem t)) i hi hi'
    have G := Matrix.det_updateCol_sum A i c
    have HR : (fun k => ∑ j, c j • A k j) = fun k => v k ^ (2^m) := funext H
    rw [HR, K] at G
    exact (mul_eq_zero.mp G.symm).resolve_right hreg
  let lo : Fin (m-1) := ⟨0, by omega⟩
  let top : Fin (m-1) := ⟨m-2, by omega⟩
  refine ⟨c lo, c top, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := hv ⟨x, hx⟩
  change x = pt v t at ht
  have hxpow : x ^ (2^m) = ∑ i : Fin (m-1), c i * x ^ (2 ^ i.val) := by
    rw [ht, ptCombine, ptPow]
    simp_rw [H]
  rw [hxpow]
  have hl : lo ≠ top := by intro h; have := congrArg Fin.val h; dsimp [lo, top] at this; omega
  rw [← sum_subset (s₁ := {lo, top}) (subset_univ _)]
  · simp [hl, lo, top]
  · intro j _ hj
    have h1 : j.val ≠ 0 := fun h => hj (by simp [show j = lo from Fin.ext h])
    have h2 : j.val ≠ m-2 := fun h => hj (by simp [show j = top from Fin.ext h])
    simp [hn j (by omega) (by omega)]

-- The nonzero vectors outnumber the possible values of their (q - 1)st powers.
private lemma collision {m : ℕ} (hm : 5 ≤ m) (ho : Odd m)
    (V : Submodule (ZMod 2) (GaloisField 2 (2*m)))
    (hdim : Module.finrank (ZMod 2) V = m-1)
    (hcube : ∀ x ∈ V, x ≠ 0 → IsCube (2*m) x) :
    ∃ x ∈ V, x ≠ 0 ∧ ∃ r : GaloisField 2 (2*m),
      r ≠ 0 ∧ r ≠ 1 ∧ r*x ∈ V ∧ r ^ (2^m) = r := by
  classical
  let E := GaloisField 2 (2*m)
  let _ := Fintype.ofFinite V
  let q := 2 ^ m
  have Hq : 32 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have Hdiv : 3 ∣ q+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 : ZMod 3) = -1 from rfl, ho.neg_one_pow]
    simp
  obtain ⟨n, hn⟩ := Hdiv
  have HN : (q-1)*n = cubeExp m := by
    have H := cubeExp_spec m
    rw [Nat.mul_comm 2 m, pow_mul] at H
    change 3 * cubeExp m + 1 = q^2 at H
    have Ht : q-1+1 = q := by omega
    nlinarith [congrArg (fun z : ℕ => z * (q-1)) hn,
      congrArg (fun z : ℕ => z*q) Ht]
  let s := (univ : Finset V).erase 0
  let roots := (Polynomial.nthRoots n (1 : E)).toFinset
  have hr : roots.card ≤ n := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  have size : Fintype.card V = 2 ^ (m-1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hdim, ZMod.card]
  have hq : q = 2 ^ (m-1) * 2 := by
    rw [← pow_succ]; dsimp [q]; congr 1; omega
  have hlt : roots.card < s.card := by
    simp only [s, card_erase_of_mem (mem_univ _), card_univ, size]
    omega
  have maps : Set.MapsTo (fun x : V => x.val ^ (q-1)) s roots := by
    intro x hx
    have hz : x.val ≠ 0 := fun h => (mem_erase.mp hx).1 (Subtype.ext h)
    have H := momentShift (m := m) (by omega) x.val 1 (by decide) (hcube _ x.property)
    rw [pow_add, pow_one] at H
    have hone : x.val ^ cubeExp m = 1 := by
      exact mul_left_cancel₀ hz ((mul_one x.val).trans H).symm
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_nthRoots (by omega), ← pow_mul, HN, hone]
  obtain ⟨x, hx, y, hy, hxy, Heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt maps
  have hx0 : x.val ≠ 0 := fun h => (mem_erase.mp hx).1 (Subtype.ext h)
  have hy0 : y.val ≠ 0 := fun h => (mem_erase.mp hy).1 (Subtype.ext h)
  let r := y.val / x.val
  have Hr : r*x.val = y.val := div_mul_cancel₀ _ hx0
  refine ⟨x.val, x.property, hx0, r, div_ne_zero hy0 hx0, ?_, Hr ▸ y.property, ?_⟩
  · intro h
    exact hxy (Subtype.ext (by simpa [h] using Hr))
  · have Hr1 : r ^ (q-1) = 1 := by
      dsimp [r]; rw [div_pow, Heq, div_self (pow_ne_zero _ hy0)]
    change r ^ q = r
    calc
      _ = r ^ ((q-1)+1) := by congr 1; omega
      _ = r := by rw [pow_succ, Hr1, one_mul]

theorem cube_rigidity (m : ℕ) (hm : 5 ≤ m) (hodd : Odd m)
    (V : Submodule (ZMod 2) (GaloisField 2 (2 * m)))
    (hdim : Module.finrank (ZMod 2) V = m - 1)
    (hcube : ∀ x ∈ V, x ≠ 0 → IsCube (2 * m) x) :
    ∃ c : GaloisField 2 (2 * m), IsCube (2 * m) c ∧
      ∀ x ∈ V, (x / c) ^ (2 ^ m) = x / c := by
  obtain ⟨a, b, H⟩ := sparse hm hodd V hdim hcube
  obtain ⟨x, hx, hx0, r, hr0, hr1, hrx, hr⟩ := collision hm hodd V hdim hcube
  have hn : r ^ (2 ^ (m-2)) ≠ r := by
    intro h
    let F (z : GaloisField 2 (2*m)) := z ^ 2
    have h1 : Function.IsPeriodicPt F m r := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, F, pow_iterate] using hr
    have h2 : Function.IsPeriodicPt F (m-2) r := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, F, pow_iterate] using h
    have hg : Nat.Coprime m (m-2) := (Nat.coprime_self_sub_right (by omega)).mpr
      hodd.coprime_two_right
    have hh := h1.gcd h2
    rw [hg.gcd_eq_one] at hh
    have hsq : r*r = r := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, F, pow_two] using hh
    exact hr1 (mul_left_cancel₀ hr0 (hsq.trans (mul_one r).symm))
  have hb : b = 0 := by
    have h := H _ hrx
    rw [mul_pow, hr, H x hx, mul_pow] at h
    have hz : b * (r ^ (2 ^ (m-2)) - r) * x ^ (2 ^ (m-2)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hx0))).resolve_right
      (sub_ne_zero.mpr hn)
  have Hlin (z) (hz : z ∈ V) : z ^ (2^m) = a*z := by simpa [hb] using H z hz
  have ha : a ≠ 0 := by
    intro ha
    exact pow_ne_zero (2^m) hx0 (by rw [Hlin x hx, ha, zero_mul])
  refine ⟨x, hcube _ hx hx0, fun z hz => ?_⟩
  rw [div_pow, Hlin z hz, Hlin x hx]
  field_simp

end BelliniAPN.Part2

namespace BelliniAPN.Part3

open BelliniAPN

private abbrev F := ZMod 2

private lemma extractSpace {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (B : Submodule F U) (l : U →ₗ[F] F) {m : ℕ}
    (hB : Module.finrank F B = m) :
    ∃ V : Submodule F U, V ≤ B ∧ V ≤ l.ker ∧ Module.finrank F V = m - 1 := by
  let f := l.comp B.subtype
  have hr := f.finrank_range_add_finrank_ker
  have hr' := f.range.finrank_le
  rw [Module.finrank_self] at hr'
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (R := F) (M := f.ker) (n := m-1) (by omega)
  let W := Submodule.span F (Set.range v)
  refine ⟨((W.map f.ker.subtype).map B.subtype), B.map_subtype_le _, ?_, ?_⟩
  · rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
    exact u.property
  · rw [Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
    simpa [W] using finrank_span_eq_card hv

private def exponent : ℕ → ℕ
  | 0 => 0
  | j + 1 => exponent j + 2 ^ (2*j+1)

private lemma exponent_spec (j : ℕ) : 3 * exponent j + 2 = 2^(2*j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [exponent, show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add (2:ℕ) (2*j+1) 2]
    omega

private lemma exponent_sum (j : ℕ) : exponent j = ∑ i : Fin j, 2^(2*i.val+1) := by
  induction j with
  | zero => simp [exponent]
  | succ j ih => rw [exponent, ih, Fin.sum_univ_castSucc]; rfl

private lemma exponent_ne_zero {j : ℕ} (hj : 0 < j) : exponent j ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [exponent]; positivity

private lemma cube_power {E : Type*} [Field E] (j : ℕ) (x : E)
    (hx : x^(2^(2*j+1)) = x) (hj : 0 < j) : (x^exponent j)^3 = x⁻¹ := by
  have he := exponent_spec j
  have hp : 2 < 2 ^ (2*j+1) := by
    calc 2 = 2^1 := by decide
         _ < (2:ℕ)^(2*j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases hz : x = 0
  · simp [hz, show exponent j ≠ 0 by omega]
  · have hh : x^(exponent j * 3) * x * x = 1*x := by
      convert hx using 1
      · rw [← pow_succ, ← pow_succ]
        congr 1; omega
      · simp
    have hh' := mul_right_cancel₀ hz hh
    rw [← pow_mul]
    calc _ = (x^(exponent j*3)*x)*x⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]
         _ = x⁻¹ := by rw [hh', one_mul]

private lemma powers_injective {E : Type*} [Field E] (j : ℕ) (hj : 0 < j)
    {x y : E} (hx : x^(2^(2*j+1)) = x) (hy : y^(2^(2*j+1)) = y)
    (h : x^exponent j = y^exponent j) : x = y := by
  apply inv_injective
  rw [← cube_power j x hx hj, ← cube_power j y hy hj, h]

private lemma line_count {m r s t : ℕ} (hm : 5 ≤ m)
    (hrs : r+s ≤ m) (hrt : r+t ≤ m) (hst : s+t ≤ m)
    (hc : 2^(m-1)+2 ≤ 2^r + 2^s + 2^t) :
    m-1 ≤ r ∨ m-1 ≤ s ∨ m-1 ≤ t := by
  by_contra! h
  have hb : ∀ i ≤ m-3, 2^i ≤ 2^(m-3) := fun i hi => Nat.pow_le_pow_right (by decide) hi
  have h8 : 8 ≤ 2^(m-2) := calc
    8 = 2^3 := by decide
    _ ≤ 2^(m-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^(m-1) = 2^(m-2)*2 := by rw [← pow_succ]; congr 1; omega
  have he' : 2^(m-2) = 2^(m-3)*2 := by rw [← pow_succ]; congr 1; omega
  have h4 : ∀ i ≤ 2, 2^i ≤ 4 := fun i hi => Nat.pow_le_pow_right (by decide) hi
  by_cases hr : r = m-2
  · have := h4 s (by omega); have := h4 t (by omega); rw [hr] at hc; omega
  by_cases hs : s = m-2
  · have := h4 r (by omega); have := h4 t (by omega); rw [hs] at hc; omega
  by_cases ht : t = m-2
  · have := h4 r (by omega); have := h4 s (by omega); rw [ht] at hc; omega
  have := hb r (by omega); have := hb s (by omega); have := hb t (by omega)
  omega

-- Expand in a binary basis. Each product misses a coordinate, so translating
-- by the corresponding basis vector pairs equal summands in characteristic two.
private lemma sum_prod_linear {E U : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    {I : Type*} [Fintype I] (L : I → U →ₗ[F] E)
    (hd : Fintype.card I < Module.finrank F U) : ∑ x : U, ∏ i, L i x = 0 := by
  classical
  let b := Module.finBasis F U
  let n := Module.finrank F U
  have hex (i : I) (x : U) : L i x = ∑ k : Fin n, b.repr x k • L i (b k) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp [n]
  conv_lhs => enter [2, x]; rw [Finset.prod_congr rfl (fun i _ => hex i x), Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  have hn : ¬ Function.Surjective f := fun h =>
    (by simpa [n] using Fintype.card_le_of_surjective f h : Module.finrank F U ≤ _) |>.not_gt hd
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  apply Finset.sum_involution (fun x _ => x + b k)
  · intro x _
    have he (i : I) : b.repr (x+b k) (f i) = b.repr x (f i) := by
      simp [map_add, Ne.symm (hk i)]
    simp_rw [he]
    exact CharTwo.add_self_eq_zero _
  · intro x _ _
    simpa using b.ne_zero k
  · simp
  · intro x _
    rw [add_assoc, ← two_smul F, show (2 : F) = 0 by decide, zero_smul, add_zero]

private noncomputable def frobLin (E : Type*) [Field E] [CharP E 2] [Algebra F E]
    (i : ℕ) : E →ₗ[F] E :=
  (iterateFrobenius E 2 i).toAddMonoidHom.toZModLinearMap 2

private lemma sum_power_linear {E U : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    (L : U →ₗ[F] E) (j : ℕ) (h : j < Module.finrank F U) :
    ∑ x : U, (L x)^exponent j = 0 := by
  have H := sum_prod_linear (fun i : Fin j => (frobLin E (2*i.val+1)).comp L)
    (by simpa using h)
  change ∑ x : U, ∏ i : Fin j, (L x)^(2^(2*i.val+1)) = 0 at H
  simpa only [Finset.prod_pow_eq_pow_sum, ← exponent_sum] using H

private lemma sum_weighted_power {E U : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    (L M : U →ₗ[F] E) (j : ℕ) (h : j+1 < Module.finrank F U) :
    ∑ x : U, M x * (L x)^exponent j = 0 := by
  let A := fun i : Fin j => (frobLin E (2*i.val+1)).comp L
  have H := sum_prod_linear (Fin.cons M A) (by simpa using h)
  simp_rw [Fin.prod_univ_succ] at H
  change ∑ x : U, M x * ∏ i : Fin j, (L x)^(2^(2*i.val+1)) = 0 at H
  simpa only [Finset.prod_pow_eq_pow_sum, ← exponent_sum] using H

-- Lagrange interpolation of the highest monomial has leading coefficient one.
-- Translation in the additive space makes its denominator independent of the node.
private lemma last_moment {E U : Type*} [Field E] [AddCommGroup U]
    [Module F U] [Algebra F E] [Fintype U] (L : U →ₗ[F] E)
    (hi : Function.Injective L) :
    (∑ x : U, (L x)^(Fintype.card U - 1)) ≠ 0 := by
  classical
  let D := ∏ x ∈ (Finset.univ : Finset U).erase 0, L x
  have hd (x : U) : ∏ y ∈ (Finset.univ : Finset U).erase x, (L x - L y) = D := by
    apply Finset.prod_bij (fun y _ => x-y)
    · simp [Finset.mem_erase, sub_ne_zero, ne_comm]
    · intro _ _ _ _ h
      exact sub_right_inj.mp h
    · intro y hy
      refine ⟨x-y, ?_, by abel⟩
      simp_all [Finset.mem_erase]
    · intro y _
      rw [map_sub]
  have hc : 0 < Fintype.card U := Fintype.card_pos
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := fun x => L x)
    (P := Polynomial.X ^ (Fintype.card U-1)) hi.injOn (by
      simp only [Polynomial.degree_X_pow, Finset.card_univ]
      exact_mod_cast (show Fintype.card U - 1 < Fintype.card U by omega))
  simp only [Finset.card_univ, Polynomial.coeff_X_pow,
    Polynomial.eval_pow, Polynomial.eval_X, hd, ← Finset.sum_div] at h
  intro hz
  simp [hz] at h

-- Squaring the last moment gives the reciprocal sum on a fixed space of size q/2.
private lemma reciprocal_moment {E U : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [Fintype U] (L : U →ₗ[F] E)
    (hi : Function.Injective L) (m : ℕ) (hm : 2 ≤ m)
    (hc : Fintype.card U = 2^(m-1))
    (hf : ∀ x, (L x)^(2^m) = L x) :
    ∑ x : U, (L x)⁻¹ ≠ 0 := by
  have hp : 1 < 2^(m-1) := one_lt_pow₀ (by decide) (by omega)
  have he : 2^m = 2^(m-1)*2 := by rw [← pow_succ]; congr 1; omega
  have hx (x : U) : (L x)⁻¹ = ((L x)^(Fintype.card U-1))^2 := by
    by_cases hz : L x = 0
    · simp [hz, hc, show 2^(m-1)-1 ≠ 0 by omega]
    · have h := hf x
      have hh : ((L x)^(Fintype.card U-1))^2 * L x * L x = 1 * L x := by
        rw [← pow_mul, ← pow_succ, ← pow_succ, one_mul, ← h]
        congr 1; omega
      have H := mul_right_cancel₀ hz hh
      field_simp [hz]
      linear_combination -H
  simp_rw [hx, ← frobenius_def (R := E) (p := 2)]
  rw [← map_sum, map_ne_zero]
  exact last_moment L hi

private lemma card_binary (U : Type*) [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [Fintype U] :
    Fintype.card U = 2^Module.finrank F U := by
  simpa only [Fintype.card_eq_nat_card, Nat.card_zmod] using
    Module.natCard_eq_pow_finrank (K := F) (V := U)

private lemma card_punctured (U : Type*) [Zero U] [Fintype U] [DecidableEq U] :
    Fintype.card {x : U // x ≠ 0} = Fintype.card U - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

private lemma dominant {U P : Type*} [Fintype U] [Fintype P] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    (S : Fin 3 → Submodule F P) (hs : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (m : ℕ) (hm : 5 ≤ m) (hu : Module.finrank F U = m-1) (hp : Module.finrank F P = m)
    (enc : {x : U // x ≠ 0} → (i : Fin 3) × {z : S i // z ≠ 0})
    (hi : Function.Injective enc) :
    ∃ i, m-1 ≤ Module.finrank F (S i) := by
  classical
  let r (i : Fin 3) := Module.finrank F (S i)
  have he (i j : Fin 3) (hne : i ≠ j) : r i + r j ≤ m := by
    have H := (S i).finrank_sup_add_finrank_inf_eq (S j)
    rw [(hs i j hne).eq_bot, finrank_bot, add_zero] at H
    exact H ▸ (hp ▸ (S i ⊔ S j).finrank_le)
  have hc := Fintype.card_le_of_injective enc hi
  simp only [Fintype.card_sigma, card_punctured, card_binary, hu] at hc
  change 2^(m-1)-1 ≤ ∑ i : Fin 3, (2^(r i)-1) at hc
  rw [Fin.sum_univ_three] at hc
  have hpos (i : Fin 3) : 0 < 2^(r i) := by positivity
  obtain H | H | H := line_count hm (he 0 1 (by decide)) (he 0 2 (by decide))
    (he 1 2 (by decide)) (by have := hpos 0; have := hpos 1; have := hpos 2; omega)
  · exact ⟨0,H⟩
  · exact ⟨1,H⟩
  · exact ⟨2,H⟩

private lemma single_exception {U E : Type*} [Fintype U] [Field E] [Algebra F E]
    (H : Submodule F E) (y : U → E) (hs : ∑ x, y x = 0)
    (he : ∀ x x', y x ∉ H → y x' ∉ H → x = x') : ∀ x, y x ∈ H := by
  classical
  intro x
  by_contra hn
  have hsum : ∑ u ∈ Finset.univ.erase x, y u ∈ H :=
    H.sum_mem (fun u hu => by
      by_contra huh
      exact (Finset.mem_erase.mp hu).1 (he u x huh hn))
  have hz := Finset.add_sum_erase Finset.univ y (Finset.mem_univ x)
  rw [hs] at hz
  exact hn ((eq_neg_of_add_eq_zero_left hz) ▸ H.neg_mem hsum)

private lemma cube_sum {E P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P] [Fintype P]
    (J : P →ₗ[F] E) (h : 2 < Module.finrank F P) : ∑ x : P, (J x)^3 = 0 := by
  let A : Fin 2 → P →ₗ[F] E := ![J, (frobLin E 1).comp J]
  have H := sum_prod_linear A (by simpa using h)
  simp_rw [Fin.prod_univ_two] at H
  change ∑ x : P, J x * (J x)^(2^1) = 0 at H
  simpa only [pow_one, ← pow_succ'] using H

private lemma trace_obstruction {E U : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    (L M : U →ₗ[F] E) (tr : E →ₗ[F] F) (w : E) (j : ℕ)
    (hd : j+1 < Module.finrank F U)
    (h : ∀ x : U, x ≠ 0 → tr (M x * (w * (L x)^exponent j)) = 1) : False := by
  classical
  let f (x : U) := tr (M x * (w * (L x)^exponent j))
  have hs : ∑ x, f x = 0 := by
    change ∑ x : U, tr (M x * (w * (L x)^exponent j)) = 0
    simp_rw [mul_left_comm (M _) w]
    rw [← map_sum, ← Finset.mul_sum, sum_weighted_power L M j hd, mul_zero, map_zero]
  have hf (x : U) : f x + 1 = if x = 0 then 1 else 0 := by
    split_ifs with hx
    · simp [hx,f]
    · simp [f,h x hx, show (1:F)+1 = 0 by decide]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hf x)
  rw [Finset.sum_add_distrib, hs, zero_add] at H
  simp [card_binary, show Module.finrank F U ≠ 0 by omega] at H
  exact (by decide : (2:F) ≠ 1) H

private lemma root_quad {E : Type*} [Field E] {u w : E} (hu : u^3 = 1) (hw : w^3 = 1)
    (hn : u ≠ w) : u^2 + u*w + w^2 = 0 := by
  apply (mul_eq_zero.mp (show (u-w)*(u^2+u*w+w^2) = 0 by linear_combination hu-hw)).resolve_left
  exact sub_ne_zero.mpr hn

private lemma cube_roots {E : Type*} [Field E] [CharP E 2] {w : E} (hw : w^3 = 1)
    (hn : w ≠ 1) :
    ∃ a : Fin 3 → E, Function.Injective a ∧ (∀ i, a i ^ 3 = 1) ∧
        ∀ u : E, u^3 = 1 → ∃ i, a i = u := by
  have hwq := root_quad hw (one_pow 3) hn
  simp only [mul_one, one_pow] at hwq
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hn2 : w^2 ≠ 1 := by intro h; rw [pow_succ, h, one_mul] at hw; contradiction
  have hn3 : w^2 ≠ w := by
    intro h
    apply hn
    apply mul_left_cancel₀ hw0
    simpa [pow_two] using h
  let a : Fin 3 → E := ![1,w,w^2]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a, Ne.symm hn, Ne.symm hn2, Ne.symm hn3]
  · intro i
    fin_cases i <;> simp [a, ← pow_mul, show 2*3=3*2 by decide, pow_mul w 3 2, hw]
  · intro u hu
    by_cases h : u = 1
    · exact ⟨0,h.symm⟩
    by_cases h' : u = w
    · exact ⟨1,h'.symm⟩
    have huq := root_quad hu (one_pow 3) h
    simp only [mul_one, one_pow] at huq
    have huu : (u-w)*(u+w+1) = 0 := by linear_combination huq - hwq
    have H := (mul_eq_zero.mp huu).resolve_left (sub_ne_zero.mpr h')
    refine ⟨2, ?_⟩
    change w^2 = u
    linear_combination hwq-H

-- Its kernel is the intersection with the chosen line. On the other two lines
-- its value at a candidate is the same nonzero multiple of the power parameter.
private noncomputable def defect {E P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup P] [Module F P] (D : P →ₗ[F] E) (m : ℕ) (w : E) : P →ₗ[F] E :=
  (frobLin E m).comp D - (LinearMap.mulLeft F w).comp D

private lemma defect_apply {E P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup P] [Module F P] (D : P →ₗ[F] E) (m : ℕ) (w : E) (z : P) :
    defect D m w z = (D z)^(2^m) - w*D z := rfl

private lemma root_frob {E : Type*} [Field E] (j : ℕ) {u : E} (hu : u^3 = 1) :
    u^(2^(2*j+1)) = u^2 := by
  rw [← exponent_spec, pow_add, pow_mul, hu, one_pow, one_mul]

private lemma select_line {E U P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P] [Fintype P]
    (D : P →ₗ[F] E) (hD : Function.Injective D) (j : ℕ) (hj : 2 ≤ j)
    (hu : Module.finrank F U = 2*j) (hp : Module.finrank F P = 2*j+1)
    (y : U → E) (hyi : Function.Injective y) (hy0 : y 0 = 0)
    (hyf : ∀ x, (y x)^(2^(2*j+1)) = y x)
    (a : Fin 3 → E) (hai : Function.Injective a) (ha : ∀ i, (a i)^3 = 1)
    (hc : ∀ x : U, x ≠ 0 → ∃ i z, D z = a i * y x) :
    ∃ i, 2*j ≤ Module.finrank F (defect D (2*j+1) (a i)).ker := by
  classical
  let S (i : Fin 3) := (defect D (2*j+1) (a i)).ker
  have ha0 (i) : a i ≠ 0 := by intro h; simpa [h] using ha i
  have ds (i k) (hik : i ≠ k) : Disjoint (S i) (S k) := by
    rw [Submodule.disjoint_def]
    intro z h1 h2
    change (D z)^(2^(2*j+1)) - a i * D z = 0 at h1
    change (D z)^(2^(2*j+1)) - a k * D z = 0 at h2
    have H := (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)
    have H' : (a i-a k)*D z = 0 := by linear_combination H
    exact hD (by rw [map_zero]; exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr (hai.ne hik)))
  let C := (i : Fin 3) × {z : S i // z ≠ 0}
  let recover (p : C) := (a p.1)⁻¹ * D p.2.val.val
  have code (x : {x : U // x ≠ 0}) : ∃ p : C, recover p = y x.val := by
    obtain ⟨i,z,hz⟩ := hc x x.property
    have hs : z ∈ S i := by
      change (D z)^(2^(2*j+1)) - a i * D z = 0
      rw [hz,mul_pow,root_frob j (ha i),hyf]
      ring
    have hn : D z ≠ 0 := by
      rw [hz]
      exact mul_ne_zero (ha0 _) (fun h => x.property (hyi (h.trans hy0.symm)))
    have hn' : (⟨z, hs⟩ : S i) ≠ 0 := fun h =>
      hn (by have he := congrArg (fun u : S i => D u.val) h; simpa using he)
    refine ⟨⟨i,⟨⟨z,hs⟩,hn'⟩⟩, ?_⟩
    change (a i)⁻¹ * D z = _
    rw [hz, inv_mul_cancel_left₀ (ha0 i)]
  choose enc he using code
  have hh : Function.Injective enc := fun x x' h =>
    Subtype.ext (hyi ((he x).symm.trans ((congrArg recover h).trans (he x'))))
  simpa only [Nat.add_sub_cancel] using
    dominant S ds (2*j+1) (by omega) (by omega) hp enc hh

private lemma selected_obstruction {E U P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P] [Fintype P]
    (L M : U →ₗ[F] E) (D : P →ₗ[F] E) (tr : E →ₗ[F] F)
    (hi : Function.Injective L)
    (j : ℕ) (hj : 2 ≤ j) (hu : Module.finrank F U = 2*j)
    (hp : Module.finrank F P = 2*j+1) (hf : ∀ x, (L x)^(2^(2*j+1)) = L x)
    (w : E) (hw : w^3 = 1) (hr : 2*j ≤ Module.finrank F (defect D (2*j+1) w).ker)
    (sol : ∀ x : U, x ≠ 0 → ∃ z : P, ∃ u : E, u^3 = 1 ∧
      D z = u*(L x)^exponent j ∧ tr (M x*D z) = 1) : False := by
  classical
  let y (x : U) := (L x)^exponent j
  have he := exponent_ne_zero (show 0 < j by omega)
  have hy0 : y 0 = 0 := by simp [y,he]
  have hyi : Function.Injective y := fun x x' h =>
    hi (powers_injective j (by omega) (hf x) (hf x') h)
  have hyf (x : U) : (y x)^(2^(2*j+1)) = y x := by
    change ((L x)^exponent j)^(2^(2*j+1)) = _
    rw [← pow_mul, Nat.mul_comm (exponent j), pow_mul, hf]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let A := defect D (2*j+1) w
  have act (z : P) (u : E) (x : U) (hau : u^3 = 1) (hz : D z = u*y x) :
      A z = (u^2 - w*u)*y x := by
    dsimp only [A, defect_apply]
    rw [hz,mul_pow,root_frob j hau,hyf]
    ring
  have alt (z : P) (u : E) (x : U) (hau : u^3 = 1) (hz : D z = u*y x) (hn : u ≠ w) :
      A z = w^2*y x := by
    rw [act z u x hau hz, CharTwo.sub_eq_add, mul_comm w u,
      CharTwo.add_eq_zero.mp (root_quad hau hw hn)]
  have rk := A.finrank_range_add_finrank_ker
  change 2*j ≤ Module.finrank F A.ker at hr
  by_cases full : Module.finrank F A.ker = Module.finrank F P
  · have allz := Submodule.eq_top_of_finrank_eq full
    apply trace_obstruction L M tr w j (by omega)
    intro x hx
    obtain ⟨z,u,hau,hz,ht⟩ := sol x hx
    change D z = u*y x at hz
    have hu' : u = w := by
      by_contra hn
      have hker : z ∈ A.ker := allz ▸ Submodule.mem_top
      have ha0 : A z = 0 := hker
      rw [alt z u x hau hz hn] at ha0
      exact (mul_ne_zero (pow_ne_zero _ hw0) (fun h => hx (hyi (h.trans hy0.symm)))) ha0
    simpa only [hz,hu',y] using ht
  have hdim : Module.finrank F A.ker = 2*j := by omega
  have hdim' : Module.finrank F A.range = 1 := by omega
  let J := ((LinearMap.mulLeft F w⁻¹).comp D).comp A.ker.subtype
  have hsmall : Fintype.card {v : A.range // v ≠ 0} ≤ 1 := by
    rw [card_punctured,card_binary,hdim']; decide
  -- At most one power can miss the line. Their sum is zero, so none can miss.
  have hyall : ∀ x, y x ∈ J.range := by
    apply single_exception J.range y (sum_power_linear L j (by omega))
    have mem (x : U) (hn : y x ∉ J.range) : w^2*y x ∈ A.range := by
      have hx : x ≠ 0 := fun h => hn (by rw [h,hy0]; exact J.range.zero_mem)
      obtain ⟨z,u,hau,hz,_⟩ := sol x hx
      change D z = u*y x at hz
      by_cases hh : u = w
      · subst u
        have hker : z ∈ A.ker := by
          change A z = 0
          rw [act z w x hw hz,pow_two,sub_self,zero_mul]
        apply False.elim (hn _)
        refine ⟨⟨z,hker⟩, ?_⟩
        change w⁻¹*D z = _
        rw [hz, inv_mul_cancel_left₀ hw0]
      · exact ⟨z, alt z u x hau hz hh⟩
    let pt (x : U) (hn : y x ∉ J.range) : {v : A.range // v ≠ 0} :=
      ⟨⟨_,mem x hn⟩, fun h => hn (by
        have hz : w^2*y x = 0 := congrArg Subtype.val h
        rw [(mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hw0)]
        exact J.range.zero_mem)⟩
    intro x x' hx hx'
    have hh := Fintype.card_le_one_iff.mp hsmall (pt x hx) (pt x' hx')
    exact hyi (mul_left_cancel₀ (pow_ne_zero _ hw0) (congrArg (fun v => v.val.val) hh))
  -- The spaces now have equal size. Summing cubes on the line gives zero,
  -- whereas the same sum over the power parameters is the nonzero reciprocal sum.
  choose f hfe using hyall
  have hfi : Function.Injective f := fun x x' h =>
    hyi ((hfe x).symm.trans ((congrArg J h).trans (hfe x')))
  have hfb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfi,by rw [card_binary,card_binary,hu,hdim]⟩
  have H := hfb.sum_comp (fun z => (J z)^3)
  simp_rw [hfe] at H
  have hh (x : U) : (y x)^3 = (L x)⁻¹ := cube_power j _ (hf x) (by omega)
  simp_rw [hh] at H
  rw [cube_sum J (by omega)] at H
  exact reciprocal_moment L hi (2*j+1) (by omega) (by rw [card_binary,hu]; simp) hf H

private lemma nonlifting {E U P : Type*} [Field E] [CharP E 2] [Algebra F E]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P] [Fintype P]
    (L M : U →ₗ[F] E) (D : P →ₗ[F] E) (tr : E →ₗ[F] F)
    (hi : Function.Injective L) (hD : Function.Injective D)
    (j : ℕ) (hj : 2 ≤ j) (hu : Module.finrank F U = 2*j)
    (hp : Module.finrank F P = 2*j+1) (hf : ∀ x, (L x)^(2^(2*j+1)) = L x)
    (hw : ∀ x : U, x ≠ 0 → ∃ z : P, L x*(D z)^3 = 1 ∧ tr (M x*D z) = 1) :
    False := by
  classical
  let y (x : U) := (L x)^exponent j
  have he := exponent_ne_zero (show 0 < j by omega)
  have hy0 : y 0 = 0 := by simp [y,he]
  have hyi : Function.Injective y := fun x x' h =>
    hi (powers_injective j (by omega) (hf x) (hf x') h)
  have hyf (x : U) : (y x)^(2^(2*j+1)) = y x := by
    change ((L x)^exponent j)^(2^(2*j+1)) = _
    rw [← pow_mul, Nat.mul_comm, pow_mul, hf]
  have sol (x : U) (hx : x ≠ 0) : ∃ z : P, ∃ u : E, u^3 = 1 ∧
      D z = u*y x ∧ tr (M x*D z) = 1 := by
    obtain ⟨z,hz,ht⟩ := hw x hx
    have hn : y x ≠ 0 := fun h => hx (hyi (h.trans hy0.symm))
    refine ⟨z,D z / y x, ?_, by field_simp,ht⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn)]
    have hh : (y x)^3 = (L x)⁻¹ := cube_power j _ (hf x) (by omega)
    rw [hh]
    have hl : L x ≠ 0 := fun h => hx (hi (h.trans L.map_zero.symm))
    field_simp [hl]
    linear_combination hz
  by_cases hn : ∃ u : E, u^3 = 1 ∧ u ≠ 1
  · obtain ⟨v,hv,hv'⟩ := hn
    obtain ⟨a,hai,ha,hall⟩ := cube_roots hv hv'
    obtain ⟨i,hr⟩ := select_line D hD j hj hu hp y hyi hy0 hyf a hai ha (by
      intro x hx
      obtain ⟨z,u,hau,hz,_⟩ := sol x hx
      obtain ⟨i,rfl⟩ := hall u hau
      exact ⟨i,z,hz⟩)
    exact selected_obstruction L M D tr hi j hj hu hp hf (a i) (ha i) hr sol
  · apply trace_obstruction L M tr 1 j (by omega)
    intro x hx
    obtain ⟨z,u,hau,hz,ht⟩ := sol x hx
    have h : u = 1 := by by_contra hu'; exact hn ⟨u,hau,hu'⟩
    simpa only [hz,h,y] using ht

theorem no_lift_odd_ge_5 (m : ℕ) (hm : 5 ≤ m) (hodd : Odd m)
    (a : GaloisField 2 (2 * m)) (ha : a ≠ 0)
    (B P : Submodule (ZMod 2) (GaloisField 2 (2 * m)))
    (φ : B →ₗ[ZMod 2] GaloisField 2 (2 * m))
    (hB : Module.finrank (ZMod 2) B = m)
    (hP : Module.finrank (ZMod 2) P = m)
    (hcube_on_Ha : ∀ b ∈ B, b ≠ 0 → tr2 (2 * m) (b * a⁻¹) = 0 → IsCube (2 * m) b)
    (hwitness : ∀ b : B, (b : GaloisField 2 (2 * m)) ≠ 0 →
      tr2 (2 * m) ((b : GaloisField 2 (2 * m)) * a⁻¹) = 0 →
      ∃ z ∈ P, (b : GaloisField 2 (2 * m)) * z ^ 3 = 1 ∧ tr2 (2 * m) (φ b * z) = 1)
    (hrigid : ∀ V : Submodule (ZMod 2) (GaloisField 2 (2 * m)),
      Module.finrank (ZMod 2) V = m - 1 →
      (∀ x ∈ V, x ≠ 0 → IsCube (2 * m) x) →
      ∃ c : GaloisField 2 (2 * m), IsCube (2 * m) c ∧
        ∀ x ∈ V, (x / c) ^ (2 ^ m) = x / c) :
    False := by
  classical
  obtain ⟨j,rfl⟩ := hodd
  let m := 2*j+1
  let E := GaloisField 2 (2*m)
  let tr := Algebra.trace F E
  let l := tr.comp (LinearMap.mulRight F (↑((Units.mk0 a ha)⁻¹) : E))
  obtain ⟨V,hVB,hVl,hV⟩ := extractSpace B l hB
  obtain ⟨c,⟨hc,d,hd⟩,hfix⟩ := hrigid V hV
    (fun x hx hn => hcube_on_Ha x (hVB hx) hn (hVl hx))
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd; exact hc hd.symm
  let L := (LinearMap.mulRight F c⁻¹).comp V.subtype
  let M := (LinearMap.mulRight F d⁻¹).comp (φ.comp (Submodule.inclusion hVB))
  let D := (LinearMap.mulRight F d).comp P.subtype
  let : Fintype V := Fintype.ofFinite V
  let : Fintype P := Fintype.ofFinite P
  apply nonlifting L M D tr
    (fun _ _ h => Subtype.ext (mul_right_cancel₀ (inv_ne_zero hc) h))
    (fun _ _ h => Subtype.ext (mul_right_cancel₀ hd0 h))
    j (by omega) (by omega) hP (fun x => hfix _ x.property)
  intro x hx
  have hn : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨z,hz,hz',ht⟩ := hwitness (Submodule.inclusion hVB x) hn (hVl x.property)
  refine ⟨⟨z,hz⟩,?_,?_⟩
  · change ((x:E)*c⁻¹)*(z*d)^3 = 1
    calc _ = ((x:E)*z^3)*(c⁻¹*c) := by rw [mul_pow,hd]; ring
         _ = 1 := by rw [inv_mul_cancel₀ hc,mul_one]; exact hz'
  · change tr ((φ _ * d⁻¹)*(z*d)) = 1
    convert ht using 1
    change tr _ = tr _
    congr 1
    field_simp

end BelliniAPN.Part3

namespace BelliniAPN.Part4

open OMA.S_aist_apn_x3_trace_ccz_permutation
open BelliniAPN
open Polynomial

private abbrev E := GaloisField 2 6
private abbrev W := Fin 64

private lemma root_exists : ∃ t : E, t ^ 6 = t + 1 := by
  have hc : Nat.card E = 64 := GaloisField.card 2 6 (by decide)
  have hs := Polynomial.splits_X_pow_nat_card_sub_X (K := E)
  rw [hc] at hs
  have hn : (X ^ 64 - X : E[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : E[X] => p.coeff 64) h
    simp [coeff_X_pow, coeff_X] at this
  have hd : (X ^ 6 + X + 1 : E[X]) ∣ X ^ 64 - X := by
    use X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12 + X ^ 13 + X ^ 16 + X ^ 17 + X ^ 19 + X ^ 20 + X ^ 21 + X ^ 23 + X ^ 24 + X ^ 26 + X ^ 29 + X ^ 32 + X ^ 33 + X ^ 34 + X ^ 38 + X ^ 40 + X ^ 41 + X ^ 42 + X ^ 43 + X ^ 46 + X ^ 48 + X ^ 52 + X ^ 53 + X ^ 58
    ring_nf
    simp [CharTwo.two_eq_zero, CharTwo.neg_eq]
  have hdeg : (X ^ 6 + X + 1 : E[X]).natDegree = 6 := by compute_degree!
  obtain ⟨t, ht⟩ := (hs.of_dvd hn hd).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne (by rw [hdeg]; decide))
  refine ⟨t, ?_⟩
  simp at ht
  linear_combination ht - CharTwo.add_self_eq_zero (t + 1)

private noncomputable def t : E := root_exists.choose
private lemma t_rel : t ^ 6 = t + 1 := root_exists.choose_spec

private def bit (u : W) (i : Nat) := u.val.testBit i
private def plus (u v : W) : W := ⟨(u.val ^^^ v.val) % 64, Nat.mod_lt _ (by decide)⟩
private def shift (u : W) : W :=
  ⟨((u.val * 2) ^^^ (if bit u 5 then 67 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
private noncomputable def bt (b : Bool) : E := if b then 1 else 0
private lemma bt_xor (a b : Bool) : bt (a ^^ b) = bt a + bt b := by
  cases a <;> cases b <;> simp [bt, CharTwo.add_self_eq_zero]
private noncomputable def ev (v : W) : E :=
  bt (bit v 0) * t ^ 0 + bt (bit v 1) * t ^ 1 + bt (bit v 2) * t ^ 2 + bt (bit v 3) * t ^ 3 + bt (bit v 4) * t ^ 4 + bt (bit v 5) * t ^ 5
private lemma ev_zero : ev 0 = 0 := by simp [ev, bit, bt]
private lemma ev_one : ev 1 = 1 := by
  change (1:E)*t^0 + 0*t^1 + 0*t^2 + 0*t^3 + 0*t^4 + 0*t^5 = 1
  simp

private lemma ev_plus (u v : W) : ev (plus u v) = ev u + ev v := by
  have hb (i : Nat) (hi : i < 6) : bit (plus u v) i = (bit u i ^^ bit v i) := by
    change (((u.val ^^^ v.val) % 2^6).testBit i) = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_xor]
    simp [hi,bit]
  simp only [ev, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide), bt_xor]
  ring

private lemma ev_shift (u : W) : ev (shift u) = t * ev u := by
  have hh : ∀ v : W,
    bit (shift v) 0 = bit v 5 ∧ bit (shift v) 1 = (bit v 0 ^^ bit v 5) ∧
    bit (shift v) 2 = bit v 1 ∧ bit (shift v) 3 = bit v 2 ∧
    bit (shift v) 4 = bit v 3 ∧ bit (shift v) 5 = bit v 4 := by decide
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hh u
  simp only [ev, h0,h1,h2,h3,h4,h5,bt_xor]
  linear_combination -bt (bit u 5) * t_rel

-- Tables pack entry i into bits 6i through 6i+5. The cycle under
-- multiplication by the polynomial root certifies the logarithm tables.
private def lookup (tab : Nat) (i : W) : W :=
  ⟨(tab >>> (6 * i.val)) % 64, Nat.mod_lt _ (by decide)⟩

private def expT := lookup 940605322250984108772726490676196882743530777773902963601981541261238457387376853275589790716968309261933763117185
private def logT := lookup 36265302912251042761276606936058182247505748789568104052998051136038197467810438868035313606317156396572587524100096
private def powerOfT (n : Nat) : W := expT ⟨n % 63, by omega⟩

private lemma ev_powerOfT (n : Nat) : ev (powerOfT n) = t ^ n := by
  induction n with
  | zero => exact ev_one.trans (pow_zero _).symm
  | succ n ih =>
    have step : ∀ i : Fin 63, powerOfT (i.val+1) = shift (powerOfT i.val) := by decide
    have hh := step ⟨n % 63, Nat.mod_lt _ (by decide)⟩
    simp only [powerOfT, Nat.mod_add_mod, Nat.mod_mod] at hh
    change ev (expT _) = _
    rw [hh, ev_shift, ← powerOfT, ih, pow_succ, mul_comm]

private lemma decode_log {u : W} (hu : u ≠ 0) : powerOfT (logT u).val = u :=
  (show ∀ x : W, x ≠ 0 → powerOfT (logT x).val = x by decide) u hu

private def prod (u v : W) : W :=
  if u = 0 ∨ v = 0 then 0 else powerOfT ((logT u).val + (logT v).val)

private lemma ev_prod (u v : W) : ev (prod u v) = ev u * ev v := by
  by_cases hu : u = 0
  · simp [prod, hu, ev_zero]
  by_cases hv : v = 0
  · simp [prod, hv, ev_zero]
  simp only [prod, hu, hv, or_self, if_false, ev_powerOfT, pow_add]
  rw [← ev_powerOfT, ← ev_powerOfT, decode_log hu, decode_log hv]

private def invT := lookup 19732398229173840748559954079076619136622676836520223617306375390398845260501883447046173684575261311757802393964608
private lemma inv_check : ∀ v : W, v ≠ 0 → prod v (invT v) = 1 := by decide
private lemma ev_ne_zero {v : W} (h : v ≠ 0) : ev v ≠ 0 := by
  intro hv
  have := congrArg ev (inv_check v h)
  simp [ev_prod, hv, ev_one] at this

private lemma plus_eq_zero (x y : W) : plus x y = 0 ↔ x = y := by
  have hlt : x.val ^^^ y.val < 64 := Nat.xor_lt_two_pow (n := 6) x.isLt y.isLt
  have hval : (plus x y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt hlt
  constructor
  · intro h
    have hz : x.val ^^^ y.val = 0 := hval.symm.trans (congrArg Fin.val h)
    apply Fin.ext
    have hh := congrArg (· ^^^ y.val) hz
    simpa [Nat.xor_assoc] using hh
  · rintro rfl
    apply Fin.ext
    simpa using hval

private lemma ev_inj : Function.Injective ev := by
  intro u v huv
  by_contra hn
  have hp : plus u v ≠ 0 := fun h => hn ((plus_eq_zero u v).mp h)
  exact ev_ne_zero hp (by rw [ev_plus, huv, CharTwo.add_self_eq_zero])

private lemma ev_surj : Function.Surjective ev := by
  classical
  let := Fintype.ofFinite E
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ev_inj, ?_⟩).surjective
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  rfl

private def wp (x : W) (n : Nat) : W :=
  if n = 0 then 1 else if x = 0 then 0 else powerOfT ((logT x).val * n)

private lemma ev_wp (x : W) (n : Nat) : ev (wp x n) = ev x ^ n := by
  by_cases hn : n = 0
  · simp [wp, hn, ev_one]
  by_cases hx : x = 0
  · simp [wp, hn, hx, ev_zero]
  simp only [wp, hn, hx, if_false, ev_powerOfT, pow_mul]
  rw [← ev_powerOfT, decode_log hx]

private def trW (x : W) : W := if bit x 5 then 1 else 0

set_option maxRecDepth 10000 in
private lemma tr_check : ∀ x : W, trW x =
    plus (plus (plus (plus (plus (wp x 1) (wp x 2)) (wp x 4)) (wp x 8)) (wp x 16)) (wp x 32) := by
  decide

private lemma ev_trace (x : W) : ev (trW x) = tr 6 (ev x) := by
  rw [tr_check, tr, FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by decide : 6 ≠ 0)]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, ev_plus, ev_wp]
  rfl

private def rep : Fin 3 → W := ![1,2,4]
private def sw (r : Fin 3) : W → W := lookup (![8250620362711487853439470165051479814762532630333680074880726185192103892019293053439235745437768453649641651339328, 27330929490527743257097290168240867161294985139570635056726079656135290488803391890799261887344082018189236942438464, 8394799740547148408572787125841335763797520231193830788378653908472394922927461876035872427185379109099464426229824] r)
private lemma ev_inv {x : W} (hx : x ≠ 0) : ev (invT x) = (ev x)⁻¹ := by
  apply mul_left_cancel₀ (ev_ne_zero hx)
  rw [← ev_prod, inv_check x hx, ev_one, mul_inv_cancel₀ (ev_ne_zero hx)]

set_option maxRecDepth 10000 in
private lemma sw_check : ∀ r x, sw r x =
    plus (wp x 3) (prod (invT (rep r)) (trW (prod (wp (rep r) 3) (wp x 9)))) := by decide
private lemma ev_sw (r : Fin 3) (x : W) : ev (sw r x) = F 6 (ev (rep r)) (ev x) := by
  rw [sw_check, ev_plus, ev_wp, ev_prod, ev_inv ((show ∀ i, rep i ≠ 0 by decide) r),
    ev_trace, ev_prod, ev_wp, ev_wp, F]

-- A nonzero difference z can lie in the radical only for the mask
-- recorded at z. The six coordinate directions suffice to exclude every
-- other nonzero mask; no converse about these six tests is required.
private def radMask (r : Fin 3) : W → W := lookup (![24771318688491376306488924153428960206500195792869792828756997030716624558066084806963970534416209874049134930399296, 24871423787465195879056169998669637643705452889981858575708153327498502932580136796249943722940540905572234732836288, 24778684612494656293157301455378132896650555609968283508873588370607735450940195695894858776200771937566305587684928] r)
private def good (r : Fin 3) (b : W) : Bool := bit (lookup (![9619667697353143884731538079565168138355963810217728088117097710707287914855110815630126154951934835845281087552, 9619630992416309074876135464201074182691133952692965313070455700333868091355352409856867388683615179689114468352, 36704936869519775138461325470673803957377599912652841182470903203154016295338492377184818896184425622802432] r) b) 0
private def testDir : Fin 6 → W := ![1,2,4,8,16,32]
private def polarBit (r : Fin 3) (b z e : W) : Bool :=
  bit (prod b (plus (plus (sw r (plus z e)) (sw r z)) (sw r e))) 5

private lemma polar_spec (r : Fin 3) (b z e : W)
    (h : ev z ∈ radicalSet 6 (ev (rep r)) (ev b)) : polarBit r b z e = false := by
  have hh := congrArg (algebraMap (ZMod 2) E) (h (ev e))
  change tr 6 _ = _ at hh
  rw [map_zero, ← ev_plus z e] at hh
  simp only [← ev_sw, ← ev_plus, ← ev_prod, ← ev_trace] at hh
  unfold polarBit
  cases hbit : bit _ 5 with
  | false => rfl
  | true => simp [trW, hbit, ev_one] at hh

private def scaleW : W → W := lookup 2501757210903468315964990194607646635050890467860600546592788137472198989351970170046881608370461726739331311734848
private lemma scale_check : ∀ a : W, a ≠ 0 → scaleW a ≠ 0 ∧
    ∃ r : Fin 3, prod a (wp (scaleW a) 3) = rep r := by decide

private lemma scale_graph (a s : E) (hs : s ≠ 0) :
    CCZEquiv 6 (F 6 (a*s^3)) (F 6 a) := by
  let L := (Units.mk0 s hs).mulLeftLinearEquiv (ZMod 2) E
  let M := (Units.mk0 (s^3) (pow_ne_zero _ hs)).mulLeftLinearEquiv (ZMod 2) E
  let A := (L.prodCongr M).toAffineEquiv
  have hf (x : E) : F 6 a (s*x) = s^3 * F 6 (a*s^3) x := by
    unfold F
    have hh : a^3 * (s*x)^9 = (a*s^3)^3 * x^9 := by ring
    rw [hh, mul_inv_rev]
    field_simp
  refine ⟨A, Set.ext ?_⟩
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩, huv, hxy⟩
    change v = _ at huv
    change (s*u,s^3*v) = (x,y) at hxy
    cases hxy
    exact (congrArg (s^3 * ·) huv).trans (hf u).symm
  · intro h
    change y = F 6 a x at h
    let u := s⁻¹*x
    have hu : s*u=x := by simp [u, hs]
    refine ⟨(u,F 6 (a*s^3) u), rfl, ?_⟩
    change (s*u,s^3 * F 6 (a*s^3) u) = (x,y)
    rw [← hf, hu, h]

-- Encode the 64 trace pairings with a fixed word in one machine-sized
-- bit mask. OR of six such masks tests all 64 candidate masks at once.
private def pairBits (x : W) : Nat :=
  (0x96696996966969966996966996696996699669966996699696699669699669966969969669699696969669696969969696969696969696966969696996969696669999666699996699666699669999669966996699669966669966999966996699996666999966666666999999996666666666666666666699999999666666665aa5a55a5aa5a55aa55a5aa55aa5a55aa55aa55aa55aa55a5aa55aa5a55aa55aa5a55a5aa5a55a5a5a5aa5a5a5a55a5a5a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aaa5555aaaa5555aa55aaaa55aa5555aa55aa55aa55aa55aaaa55aa5555aa55aa5555aaaa5555aaaaaaaa55555555aaaaaaaaaaaaaaaaaaaa55555555aaaaaaaac33c3cc33cc3c33c3cc3c33c3cc3c33c3cc33cc3c33cc33cc33cc33cc33cc33c3c3cc3c3c3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3c3c3c3c3c3c3c3c3c3c3c33cccc33cc3333cccc3333cccc3333cccc33cc3333cc33cc33cc33cc33cc33cccccc33333333cccc3333cccc3333cccc33333333cccccccccccccccccccccccc0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00ff00f0ff00ff00ff00ff00ff00ff0f0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0ff0000ff00ffff0000ffff0000ffff0000ff00ffff00ff00ff00ff00ff00ff000000ffffffff0000ffff0000ffff0000ffffffff000000000000000000000000 >>> (64*x.val)) % 2^64

set_option maxHeartbeats 1000000 in
private lemma pairBits_spec : ∀ b x : W, (pairBits x).testBit b.val = bit (prod b x) 5 := by
  decide +kernel

private def rejects (r : Fin 3) (z : W) (i : Fin 6) : Nat :=
  let e := testDir i
  pairBits (plus (plus (sw r (plus z e)) (sw r z)) (sw r e))

private lemma packed_check : ∀ (r : Fin 3) (z : W), z ≠ 0 →
    rejects r z 0 ||| rejects r z 1 ||| rejects r z 2 ||| rejects r z 3 |||
    rejects r z 4 ||| rejects r z 5 ||| 2^(radMask r z).val ||| 1 = 2^64-1 := by decide

private lemma rad_check (r : Fin 3) (z : W) (hz : z ≠ 0) (b : W) (hb : b ≠ 0)
    (h : ∀ i : Fin 6, polarBit r b z (testDir i) = false) : radMask r z = b := by
  have hh := congrArg (fun n : Nat => n.testBit b.val) (packed_check r z hz)
  have he (i : Fin 6) : (rejects r z i).testBit b.val = false := (pairBits_spec b _).trans (h i)
  have hn : (1 : Nat).testBit b.val = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    exact hb (Fin.ext (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
  have full : (2^64-1 : Nat).testBit b.val = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true b.isLt]
  apply Fin.ext
  simpa only [Nat.testBit_or, Nat.testBit_two_pow, he, hn, full,
    Bool.false_or, Bool.or_false, decide_eq_true_eq] using hh

private lemma good_check : ∀ (r : Fin 3) (z : W), z ≠ 0 → good r (radMask r z) = true := by decide

private def cube (u v w : W) : Fin 8 → W :=
  ![0,u,v,plus u v,w,plus u w,plus v w,plus (plus u v) w]
private def basisRow (q : Fin 3) : Fin 3 → W :=
  ![![1,14,22], ![3,17,40], ![5,8,51]] q
private def row (q : Fin 3) := cube (basisRow q 0) (basisRow q 1) (basisRow q 2)

-- A good first direction has eight possible independent partners v
-- for which u+v is good. Enumerating this short list twice suffices.
private def neighbor (r : Fin 3) (u : W) (i : Fin 8) : W :=
  let table : Nat := ![0xef6ce858d205000000000000000000000000fbadb3348141ef9ae84910c1eb6ae84913c3000000000000000000000000fbbe733cd205000000000000000000000000fbbdab60d205000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb9ce8612443000000000000000000000000fbae6b5924430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006175913ce201ceb65758f3816585923ce141fa86585cf381000000000000000000000000000000000000eb9ae85d1143eb9ae8652203000000000000e766585d63816585d63cd0c1fbbdb3388143000000000000000000000000000000000000000000000000fbbdb3651345000000000000000000000000fbbdb35d2348000000000000eb9ae849138d000000000000efa6585d63ce000000000000,
    0xda88e17dd588000000000000000000000000000000000000ceba23652449000000000000000000000000000000000000fb3ae1757205000000000000000000000000eb6ae1612245000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb6ce3758448000000000000000000000000fba8e15922c9000000000000000000000000000000000000000000000000fbaae87592c8000000000000fb6ce87d7489000000000000fa15d644e248000000000000fb6ae36162c5000000000000000000000000000000000000ea35d244e2c8ceb75644e245da17d948e205fa87dd60e2c9000000000000000000000000000000000000eb3a216572c5eab7d960e2480000000000000000000000007d96175912c5000000000000000000000000a23759592385000000000000eb3a217d8591fb6ae37d95d1000000000000000000000000db37585d238b000000000000000000000000000000000000000000000000000000000000,
    0xe76d7338d202000000000000ef6c6844f202000000000000000000000000ef9d6878f343ef6ceb78e183000000000000ef5c6b608182000000000000e73ae8699202000000000000000000000000000000000000000000000000000000000000d73c6879a603000000000000000000000000e76c6b799443000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db5ae86113c6000000000000000000000000000000000000c6b6585cd0c2c6869744e203ceb79a5cf1826996113ce346000000000000000000000000000000000000000000000000000000000000e687995cf206000000000000e767985d1342ef5657348183ef66973ce0c2000000000000000000000000000000000000000000000000ef9cf1651386000000000000d737985d1388000000000000000000000000db5ae869938def9cf16983cd000000000000000000000000] r
  ⟨(table >>> (6*(8*u.val+i.val))) % 64, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
private lemma neighbors_cover : ∀ (r : Fin 3) (u : W), good r u = true →
    ∀ v : W, good r v = true → good r (plus u v) = true →
    ∃ j : Fin 8, neighbor r u j = v := by decide +kernel

set_option maxRecDepth 10000 in
private lemma extensions : ∀ (r : Fin 3) (u : W), good r u = true →
    ∀ (j k : Fin 8), let v := neighbor r u j; let w := neighbor r u k
    good r (plus v w) = true → good r (plus (plus u v) w) = true →
    ∃ q : Fin 3, r = 0 ∧ ∀ l : Fin 3, ∃ i : Fin 8, cube u v w i = basisRow q l := by
  decide +kernel

private lemma row_check (r : Fin 3) (u : W) (hu : good r u = true) (v : W)
    (hv : good r v = true) (huv : good r (plus u v) = true) (w : W)
    (hw : good r w = true) (h : ∀ i : Fin 7, good r (cube u v w i.succ) = true) :
    ∃ q : Fin 3, r = 0 ∧ ∀ j : Fin 3, ∃ i : Fin 8, cube u v w i = basisRow q j := by
  obtain ⟨j,rfl⟩ := neighbors_cover r u hu v hv huv
  obtain ⟨k,rfl⟩ := neighbors_cover r u hu w hw (h 4)
  exact extensions r u hu j k (h 5) (h 6)

private lemma cube_mem (B : Submodule (ZMod 2) E) {u v w : W}
    (hu : ev u ∈ B) (hv : ev v ∈ B) (hw : ev w ∈ B) (i : Fin 8) :
    ev (cube u v w i) ∈ B := by
  fin_cases i
  · change ev 0 ∈ B; rw [ev_zero]; exact B.zero_mem
  · exact hu
  · exact hv
  · change ev (plus u v) ∈ B; rw [ev_plus]; exact B.add_mem hu hv
  · exact hw
  · change ev (plus u w) ∈ B; rw [ev_plus]; exact B.add_mem hu hw
  · change ev (plus v w) ∈ B; rw [ev_plus]; exact B.add_mem hv hw
  · change ev (plus (plus u v) w) ∈ B
    rw [ev_plus, ev_plus]; exact B.add_mem (B.add_mem hu hv) hw

private noncomputable def points (B : Submodule (ZMod 2) E) : Finset W := by
  classical
  exact Finset.univ.filter (fun x => ev x ∈ B)

private lemma mem_points (B : Submodule (ZMod 2) E) (x : W) : x ∈ points B ↔ ev x ∈ B := by
  classical
  simp [points]

private lemma card_points (B : Submodule (ZMod 2) E) (h : Module.finrank (ZMod 2) B = 3) :
    (points B).card = 8 := by
  classical
  let f (x : ↥(points B)) : B := ⟨ev x, (mem_points B x).mp x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (ev_inj (congrArg Subtype.val huv))
    · intro y
      obtain ⟨x,hx⟩ := ev_surj y
      exact ⟨⟨x, (mem_points B x).mpr (hx ▸ y.2)⟩, Subtype.ext hx⟩
  have hh := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Module.natCard_eq_pow_finrank (K := ZMod 2),
    h, Nat.card_eq_fintype_card, ZMod.card] at hh
  exact hh

private lemma find_row (r : Fin 3) (B : Submodule (ZMod 2) E)
    (hB : Module.finrank (ZMod 2) B = 3)
    (hg : ∀ x : W, ev x ∈ B → x ≠ 0 → good r x = true) :
    ∃ q : Fin 3, r = 0 ∧ ∀ j : Fin 3, ev (basisRow q j) ∈ B := by
  classical
  have hc := card_points B hB
  obtain ⟨u,hu,hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0} : Finset W)) (t := points B) (by simp [hc])
  obtain ⟨v,hv,hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0,u} : Finset W)) (t := points B) (by
      have := Finset.card_insert_le (s := ({u} : Finset W)) 0
      simp only [Finset.card_singleton] at this
      omega)
  obtain ⟨w,hw,hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0,u,v,plus u v} : Finset W)) (t := points B) (by
      calc
        _ ≤ _ := Finset.card_insert_le ..
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1
        _ < _ := by simp [hc])
  have hm := cube_mem B ((mem_points B u).mp hu) ((mem_points B v).mp hv) ((mem_points B w).mp hw)
  have hall (i : Fin 7) : good r (cube u v w i.succ) = true := by
    apply hg _ (hm _)
    fin_cases i <;> simp_all [cube, plus_eq_zero, ne_comm]
  obtain ⟨q,hr,hq⟩ := row_check r u (hall 0) v (hall 1) (hall 2) w (hall 3) hall
  exact ⟨q,hr, fun j => by obtain ⟨i,hi⟩ := hq j; rw [← hi]; exact hm i⟩

-- For each surviving mask space, list the three possible radical
-- witnesses at each of its three basis vectors.
private def choices : Fin 3 → Fin 3 → Fin 3 → W :=
  ![![![1, 58, 59], ![5, 18, 23], ![24, 43, 51]], ![![30, 47, 49], ![10, 36, 46], ![19, 44, 63]], ![![27, 38, 61], ![29, 33, 60], ![9, 35, 42]]]

private lemma choice_check : ∀ (q j : Fin 3) (z : W), radMask 0 z = basisRow q j →
    ∃ k : Fin 3, z = choices q j k := by decide

private def zcube (q i j k : Fin 3) :=
  cube (choices q 0 i) (choices q 1 j) (choices q 2 k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma zcheck : ∀ q i j k, (∀ s t : Fin 8, zcube q i j k s = zcube q i j k t → s = t) ∧
    ∀ (s : Fin 8) (l : Fin 7), radMask 0 (zcube q i j k s) = row q l.succ → s = l.succ := by
  decide +kernel

private def sums {V : Type*} [AddZeroClass V] (a b c : V) : Fin 8 → V :=
  ![0,a,b,a+b,c,a+c,b+c,a+b+c]

private lemma ev_cube (a b c : W) (i : Fin 8) :
    ev (cube a b c i) = sums (ev a) (ev b) (ev c) i := by
  fin_cases i <;> simp [cube,sums,ev_zero,ev_plus]

-- Every product of two linear coordinates occurs an even number of times
-- in the sum over the seven nonzero binary triples.
private lemma parity (a b c u v w : E)
    (h : ∀ i : Fin 7, tr2 6 (sums a b c i.succ * sums u v w i.succ) = 1) : False := by
  have hp : a*u + b*v + (a+b)*(u+v) + c*w + (a+c)*(u+w) + (b+c)*(v+w) +
      (a+b+c)*(u+v+w) = 0 := by
    ring_nf
    simp [CharTwo.two_eq_zero, show (4 : E) = 0 by linear_combination 2 * (CharTwo.two_eq_zero (R := E))]
  have hh := congrArg (Algebra.trace (ZMod 2) E) hp
  simp only [map_add, map_zero] at hh
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have e6 := h 6
  change Algebra.trace (ZMod 2) E (a*u) = 1 at e0
  change Algebra.trace (ZMod 2) E (b*v) = 1 at e1
  change Algebra.trace (ZMod 2) E ((a+b)*(u+v)) = 1 at e2
  change Algebra.trace (ZMod 2) E (c*w) = 1 at e3
  change Algebra.trace (ZMod 2) E ((a+c)*(u+w)) = 1 at e4
  change Algebra.trace (ZMod 2) E ((b+c)*(v+w)) = 1 at e5
  change Algebra.trace (ZMod 2) E ((a+b+c)*(u+v+w)) = 1 at e6
  rw [e0,e1,e2,e3,e4,e5,e6] at hh
  exact (by decide : (1+1+1+1+1+1+1 : ZMod 2) ≠ 0) hh

private lemma map_sums {V U : Type*} [AddMonoid V] [AddMonoid U] (f : V →+ U)
    (a b c : V) (i : Fin 8) : f (sums a b c i) = sums (f a) (f b) (f c) i := by
  fin_cases i <;> simp [sums]

set_option maxHeartbeats 2000000 in
private lemma exclude (r : Fin 3) (B P : Submodule (ZMod 2) E) (φ : B →ₗ[ZMod 2] E)
    (hB : Module.finrank (ZMod 2) B = 3) (hP : Module.finrank (ZMod 2) P = 3)
    (h : ∀ b : B, (b : E) ≠ 0 →
      ∃ z ∈ P, z ∈ radicalSet 6 (ev (rep r)) b ∧ tr2 6 (φ b * z) = 1) : False := by
  classical
  have wit (b : W) (hb : ev b ∈ B) (hn : b ≠ 0) :
      ∃ z : W, ev z ∈ P ∧ z ≠ 0 ∧ radMask r z = b ∧ tr2 6 (φ ⟨ev b,hb⟩ * ev z) = 1 := by
    obtain ⟨z,hz,hr,ht⟩ := h ⟨_,hb⟩ (ev_ne_zero hn)
    obtain ⟨z,rfl⟩ := ev_surj z
    have hz0 : z ≠ 0 := by rintro rfl; simp [ev_zero,tr2] at ht
    exact ⟨z,hz,hz0,rad_check r z hz0 b hn (fun i => polar_spec r b z _ hr),ht⟩
  obtain ⟨q,rfl,hq⟩ := find_row r B hB (fun b hb hn => by
    obtain ⟨z,_,hz,he,_⟩ := wit b hb hn
    rw [← he]; exact good_check _ z hz)
  have pick (j : Fin 3) : ∃ k : Fin 3, ev (choices q j k) ∈ P := by
    obtain ⟨z,hz,_,he,_⟩ := wit _ (hq j) ((show ∀ q j, basisRow q j ≠ 0 by decide) q j)
    obtain ⟨k,rfl⟩ := choice_check q j z he
    exact ⟨k,hz⟩
  obtain ⟨i,hi⟩ := pick 0
  obtain ⟨j,hj⟩ := pick 1
  obtain ⟨k,hk⟩ := pick 2
  have zmem (s : Fin 8) : ev (zcube q i j k s) ∈ P := cube_mem P hi hj hk s
  let m (s : Fin 8) : ↥(points P) := ⟨_, (mem_points P _).mpr (zmem s)⟩
  have hsur : Function.Surjective m := by
    apply ((Fintype.bijective_iff_injective_and_card m).mpr ⟨?_,?_⟩).surjective
    · exact fun s t hst => (zcheck q i j k).1 s t (congrArg Subtype.val hst)
    · rw [Fintype.card_fin,Fintype.card_coe,card_points P hP]
  let X (s : Fin 3) : B := ⟨ev (basisRow q s),hq s⟩
  have bm (l : Fin 8) : ev (row q l) ∈ B := cube_mem B (hq 0) (hq 1) (hq 2) l
  have ph (l : Fin 8) : φ ⟨ev (row q l),bm l⟩ = sums (φ (X 0)) (φ (X 1)) (φ (X 2)) l := by
    have he : (⟨ev (row q l),bm l⟩ : B) = sums (X 0) (X 1) (X 2) l := by
      apply Subtype.ext
      change ev (row q l) = B.subtype.toAddMonoidHom (sums (X 0) (X 1) (X 2) l)
      rw [row,ev_cube,map_sums]
      rfl
    rw [he]
    exact map_sums φ.toAddMonoidHom _ _ _ l
  apply parity (φ (X 0)) (φ (X 1)) (φ (X 2)) (ev (choices q 0 i)) (ev (choices q 1 j)) (ev (choices q 2 k))
  intro l
  obtain ⟨z,hz,_,he,ht⟩ := wit _ (bm l.succ) ((show ∀ q (l : Fin 7), row q l.succ ≠ 0 by decide) q l)
  obtain ⟨s,hs⟩ := hsur ⟨z,(mem_points P z).mpr hz⟩
  have hs' : zcube q i j k s = z := congrArg Subtype.val hs
  have sl := (zcheck q i j k).2 s l (by rw [hs']; exact he)
  subst s
  rw [← hs', ph, zcube, ev_cube] at ht
  exact ht

theorem case_n_eq_6
    (hspec : ∀ a : GaloisField 2 6, a ≠ 0 → ∀ b : GaloisField 2 6, b ≠ 0 →
      (IsNonBent 6 (F 6 a) b ↔ walsh 6 (F 6 a) 0 b = 16) ∧
      (IsNonBent 6 (F 6 a) b → Set.ncard (radicalSet 6 a b) = 4))
    (hwit : ∀ a : GaloisField 2 6, a ≠ 0 →
      (∃ g : GaloisField 2 6 → GaloisField 2 6,
        CCZEquiv 6 (F 6 a) g ∧ Function.Bijective g) →
      ∃ (B P : Submodule (ZMod 2) (GaloisField 2 6))
        (φ : B →ₗ[ZMod 2] GaloisField 2 6),
        Module.finrank (ZMod 2) B = 3 ∧
        Module.finrank (ZMod 2) P = 3 ∧
        (∀ b ∈ B, b ≠ 0 → IsNonBent 6 (F 6 a) b) ∧
        (∀ b : B, (b : GaloisField 2 6) ≠ 0 →
          ∃ z ∈ P, z ∈ radicalSet 6 a b ∧ tr2 6 (φ b * z) = 1)) :
    ∀ a : GaloisField 2 6, a ≠ 0 →
      ¬ ∃ g : GaloisField 2 6 → GaloisField 2 6,
        CCZEquiv 6 (F 6 a) g ∧ Function.Bijective g := by
  have _spectral := hspec
  rintro a ha ⟨g,⟨A,hA⟩,hg⟩
  obtain ⟨u,rfl⟩ := ev_surj a
  have hu : u ≠ 0 := by rintro rfl; exact ha ev_zero
  obtain ⟨hs,r,hr⟩ := scale_check u hu
  have he := congrArg ev hr
  rw [ev_prod,ev_wp] at he
  obtain ⟨C,hC⟩ := scale_graph (ev u) (ev (scaleW u)) (ev_ne_zero hs)
  rw [he] at hC
  have hr0 : ev (rep r) ≠ 0 := ev_ne_zero ((show ∀ j, rep j ≠ 0 by decide) r)
  apply Exists.elim (hwit _ hr0 ⟨g,⟨C.trans A,?_⟩,hg⟩)
  · rintro B ⟨P,φ,hB,hP,_,h⟩
    exact exclude r B P φ hB hP h
  · change (A ∘ C) '' _ = _
    rw [Set.image_comp, hC, hA]

end BelliniAPN.Part4

theorem OMA.solution : type_of% @OMA.S_aist_apn_x3_trace_ccz_permutation.main := by
  intro n hn0 hneven a ha
  rcases hneven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := (two_mul m).symm
  revert a ha hn0
  rw [h2m]
  intro hn0 a ha
  have hm1 : 1 ≤ m := by omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    exact BelliniAPN.Part1.case_n_eq_2 a ha
  · rcases Nat.even_or_odd m with hm_even | hm_odd
    · have hm2 : 2 ≤ m := by omega
      exact BelliniAPN.Part1.case_even_m m hm2 hm_even a ha
    · by_cases hm_eq3 : m = 3
      · subst hm_eq3
        refine BelliniAPN.Part4.case_n_eq_6 ?_ ?_ a ha
        · intro a' ha' b' hb'
          have hsp := BelliniAPN.Part1.walsh_zero_spec 3 (by decide) a' ha' b' hb'
          refine ⟨?_, hsp.2.1.mp⟩
          rw [hsp.1]
          by_cases hnb : BelliniAPN.IsNonBent 6 (OMA.S_aist_apn_x3_trace_ccz_permutation.F 6 a') b'
          · simp [hnb]
          · simp [hnb]
        · intro a' ha' ⟨g, hccz, hbij⟩
          obtain ⟨W, hW, hdim⟩ :=
            BelliniAPN.Part1.exists_large_walsh_zero_space 3 (by decide) a' g hccz hbij
          obtain ⟨B, P, φ, hB, hP, hBnb, hwit, _⟩ :=
            BelliniAPN.Part1.odd_m_witness 3 (by decide) (by decide) a' ha' W hW hdim
          exact ⟨B, P, φ, hB, hP, hBnb, hwit⟩
      · have hm5 : 5 ≤ m := by
          rcases hm_odd with ⟨k, rfl⟩
          omega
        rintro ⟨g, hccz, hbij⟩
        obtain ⟨W, hW, hdim⟩ :=
          BelliniAPN.Part1.exists_large_walsh_zero_space m hm1 a g hccz hbij
        obtain ⟨B, P, φ, hB, hP, hBnb, hwit, hHa⟩ :=
          BelliniAPN.Part1.odd_m_witness m (by omega) hm_odd a ha W hW hdim
        refine BelliniAPN.Part3.no_lift_odd_ge_5 m hm5 hm_odd a ha B P φ hB hP ?_ ?_
          (BelliniAPN.Part2.cube_rigidity m hm5 hm_odd)
        · intro b hb hb0 htr
          exact (hHa b hb0 htr).1.mp (hBnb b hb hb0)
        · intro b hb0 htr
          obtain ⟨z, hzP, hzrad, htr1⟩ := hwit b hb0
          have hz0 : z ≠ 0 := by
            intro hz
            rw [hz, mul_zero] at htr1
            have : BelliniAPN.tr2 (2 * m) 0 = 0 := map_zero _
            rw [this] at htr1
            exact zero_ne_one htr1
          have hcube_eq : (b : GaloisField 2 (2 * m)) * z ^ 3 = 1 :=
            ((hHa b hb0 htr).2 z).mp hzrad |>.resolve_left hz0
          exact ⟨z, hzP, hcube_eq, htr1⟩
