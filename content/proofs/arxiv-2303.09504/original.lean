import OMAStatements.S_arxiv_2303_09504
import Mathlib
namespace OMA_Helpers
open CoxeterSystem
open scoped BigOperators
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

private def form (c : ι → ι → K) (i : ι) (v : ι → K) : K :=
  ∑ j, c i j * v j

private def refl (c : ι → ι → K) (i : ι) (v : ι → K) : ι → K :=
  fun k => v k - if k = i then form c i v else 0

private theorem form_refl (c : ι → ι → K) (i j : ι) (v : ι → K) :
    form c i (refl c j v) = form c i v - c i j * form c j v := by
  simp [form, refl, mul_sub, Finset.sum_sub_distrib, mul_ite]

private def reflection (c : ι → ι → K) (i : ι) (h : c i i = 2) : Equiv.Perm (ι → K) :=
  Function.Involutive.toPerm (refl c i) (by
    intro v
    funext k
    simp only [refl, form_refl, h]
    by_cases hk : k = i
    · simp [hk]
      ring
    · simp [hk])

private theorem repr_pair (c : ι → ι → K) (i j : ι) (hne : i ≠ j)
    (hi : c i i = 2) (hj : c j j = 2) {z : K} (hz : z ≠ 0)
    (hd : z ^ 2 ≠ 1) (hc : c i j = -(z + z⁻¹)) (hc' : c j i = -(z + z⁻¹))
    (k : ℕ) :
    (reflection c i hi * reflection c j hj) ^ k = 1 ↔ (z ^ 2) ^ k = 1 := by
  let P := reflection c i hi * reflection c j hj
  let L := fun a v => form c i v + a * form c j v
  have act (a : K) (ha : a = z ∨ a = z⁻¹) (v : ι → K) :
      L a (P v) = a ^ 2 * L a v := by
    have aux (b : K) (hab : a * b = 1)
        (e : c i j = -(a + b)) (e' : c j i = -(a + b)) :
        L a (P v) = a ^ 2 * L a v := by
      change L a (refl c i (refl c j v)) = _
      simp only [L, form_refl, hi, hj, e, e']
      linear_combination
        (form c i v + (2 * a + b) * form c j v) * hab
    rcases ha with ha | ha
    · subst a
      exact aux z⁻¹ (mul_inv_cancel₀ hz) hc hc'
    · subst a
      exact aux z (inv_mul_cancel₀ hz) (by simpa [add_comm] using hc)
        (by simpa [add_comm] using hc')
  have acts (a : K) (ha : a = z ∨ a = z⁻¹) (v : ι → K) :
      L a ((P ^ k) v) = (a ^ 2) ^ k * L a v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' P, Equiv.Perm.mul_apply, act a ha, ih, pow_succ' (a ^ 2), mul_assoc]
  have zd : z ≠ z⁻¹ := by
    intro e
    apply hd
    rw [pow_two, ← inv_mul_cancel₀ hz]
    exact congrArg (· * z) e
  constructor
  · intro hp
    let v : ι → K := fun k => if k = i then 1 else 0
    have hv : L z v = 1 - z ^ 2 := by
      simp only [L, v, form, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hi, hc']
      field_simp
      ring
    have hv' : L z v ≠ 0 := by rw [hv]; exact sub_ne_zero.mpr (Ne.symm hd)
    have hh := acts z (Or.inl rfl) v
    change P ^ k = 1 at hp
    rw [hp, Equiv.Perm.one_apply] at hh
    exact mul_right_cancel₀ hv' (hh.symm.trans (one_mul _).symm)
  · intro hk
    have hk' : (z⁻¹ ^ 2) ^ k = 1 := by simp only [inv_pow, hk, inv_one]
    ext v l
    change (P ^ k) v l = v l
    let w := (P ^ k) v
    have out (t : ℕ) (l : ι) (il : l ≠ i) (jl : l ≠ j) : (P ^ t) v l = v l := by
      induction t with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change refl c i (refl c j ((P ^ k) v)) l = _
        simpa [refl, il, jl] using ih
    have e := acts z (Or.inl rfl) v
    have e' := acts z⁻¹ (Or.inr rfl) v
    simp only [hk, hk', one_mul] at e e'
    change form c i w + z * form c j w = _ at e
    change form c i w + z⁻¹ * form c j w = _ at e'
    have hz' : z - z⁻¹ ≠ 0 := sub_ne_zero.mpr zd
    have ej : form c j w = form c j v := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (z - z⁻¹) * (form c j w - form c j v) = 0)).resolve_left hz'
      linear_combination e - e'
    have ei : form c i w = form c i v := by
      exact add_right_cancel (by simpa only [ej, L] using e)
    have hv (r : ι) :
        form c r w - form c r v =
          c r i * (w i - v i) + c r j * (w j - v j) := by
      simp only [form, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset ι))]
      · simp [hne]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [w, out k l hl.1 hl.2]
    have di : 2 * (w i - v i) - (z + z⁻¹) * (w j - v j) = 0 := by
      have hh := hv i
      rw [ei, sub_self, hi, hc] at hh
      linear_combination -hh
    have dj : 2 * (w j - v j) - (z + z⁻¹) * (w i - v i) = 0 := by
      have hh := hv j
      rw [ej, sub_self, hj, hc'] at hh
      linear_combination -hh
    have det : 4 - (z + z⁻¹)^2 ≠ 0 := by
      have hh : 4 - (z + z⁻¹)^2 = -(z - z⁻¹)^2 := by field_simp; ring
      rw [hh]
      exact neg_ne_zero.mpr (pow_ne_zero _ hz')
    have vi : w i = v i := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (4 - (z + z⁻¹)^2) * (w i - v i) = 0)).resolve_left det
      linear_combination 2 * di + (z + z⁻¹) * dj
    have vj : w j = v j := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (4 - (z + z⁻¹)^2) * (w j - v j) = 0)).resolve_left det
      linear_combination 2 * dj + (z + z⁻¹) * di
    by_cases hli : l = i
    · simpa [hli] using vi
    by_cases hlj : l = j
    · simpa [hlj] using vj
    exact out k l hli hlj

private theorem finite_image {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : M.Group →* F),
      ∀ i j, i ≠ j → 0 < M i j →
        ∀ k, (f (M.simple i * M.simple j)) ^ k = 1 ↔ M i j ∣ k := by
  classical
  let L : ℕ := (∑ i : Fin n, ∑ j : Fin n, 2 * M i j).factorial
  obtain ⟨p, hp, hp', hmod⟩ := Nat.exists_prime_gt_modEq_one 2 (k := L) (Nat.factorial_ne_zero _)
  let _ : Fact p.Prime := ⟨hp⟩
  let K := ZMod p
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hg
  have hL : L ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have roots (m : ℕ) (hm : 0 < m) (hm' : 2 * m ∣ L) : ∃ z : K, orderOf z = 2 * m := by
    have hd := hm'.trans hL
    have hg' := hd
    rw [← hg] at hg'
    refine ⟨↑(g ^ ((p - 1) / (2 * m))), ?_⟩
    rw [orderOf_units, orderOf_pow_of_dvd (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)))]
    · rw [hg, Nat.div_div_self hd (by omega)]
    · rw [hg]
      exact Nat.div_dvd_of_dvd hd
  have rz (m : ℕ) (hm : 0 < m) (hm' : 2 * m ∣ L) := Classical.choose_spec (roots m hm hm')
  let z (m : ℕ) : K := if h : 0 < m ∧ 2 * m ∣ L then Classical.choose (roots m h.1 h.2) else 0
  have oz (i j : Fin n) (h : 0 < M i j) : orderOf (z (M i j)) = 2 * M i j := by
    have d : 2 * M i j ∣ L := Nat.dvd_factorial (by omega)
      ((Finset.single_le_sum (f := fun j => 2 * M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, 2 * M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    simpa [z, h, d] using rz (M i j) h d
  let c (i j : Fin n) : K := if i = j then 2 else -(z (M i j) + (z (M i j))⁻¹)
  have hc (i : Fin n) : c i i = 2 := by simp [c]
  let s (i : Fin n) := reflection c i (hc i)
  have e (i j : Fin n) (hij : i ≠ j) (h : 0 < M i j) (k : ℕ) :
      (s i * s j) ^ k = 1 ↔ M i j ∣ k := by
    have hh := oz i j h
    have hm : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
    have hz : z (M i j) ≠ 0 := by
      intro he
      simp [he] at hh
      omega
    have hd : (z (M i j)) ^ 2 ≠ 1 := by
      intro he
      have hh' := orderOf_dvd_of_pow_eq_one he
      rw [hh] at hh'
      exact (by omega : ¬2 * M i j ≤ 2) (Nat.le_of_dvd (by decide) hh')
    rw [repr_pair c i j hij (hc i) (hc j) hz hd (by simp [c, hij])
      (by simp [c, Ne.symm hij, M.symmetric j i]), ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hh]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2))
  have rel (r : FreeGroup (Fin n)) (hr : r ∈ M.relationsSet) : FreeGroup.lift s r = 1 := by
    rcases hr with ⟨⟨i,j⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.relation, map_pow, map_mul, FreeGroup.lift_apply_of]
    by_cases hij : i = j
    · subst j
      rw [M.diagonal, pow_one]
      ext v k
      exact congrFun ((s i).left_inv v) k
    by_cases h : 0 < M i j
    · exact (e i j hij h _).2 (dvd_refl _)
    · rw [show M i j = 0 by omega, pow_zero]
  let f : M.Group →* Equiv.Perm (Fin n → K) := PresentedGroup.toGroup rel
  refine ⟨_, inferInstance, inferInstance, f, ?_⟩
  intro i j hij hm k
  rw [f.map_mul]
  change ((PresentedGroup.toGroup rel (PresentedGroup.of i) *
    PresentedGroup.toGroup rel (PresentedGroup.of j)) ^ k = 1) ↔ _
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
  exact e i j hij hm k

private theorem infinite_reflections {n : ℕ} (M : CoxeterMatrix (Fin n)) [Infinite M.Group] :
    Infinite {t : M.Group // (M.toCoxeterSystem).IsReflection t} := by
  classical
  by_contra! h
  let T := {t : M.Group // (M.toCoxeterSystem).IsReflection t}
  let _ : Finite T := h
  let _ := Fintype.ofFinite T
  let cs := M.toCoxeterSystem
  let f : (Σ k : Fin (Fintype.card T + 1), Fin k.val → Fin n) → M.Group :=
    fun p => cs.wordProd (List.ofFn p.2)
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
    let l' := cs.leftInvSeq l
    let g (i : Fin l'.length) : T := ⟨l'.get i, cs.isReflection_of_mem_leftInvSeq l
      (List.get_mem l' i)⟩
    have hg : Function.Injective g := fun i j h' =>
      List.nodup_iff_injective_get.mp hl.nodup_leftInvSeq (congrArg Subtype.val h')
    have hc := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin, l', length_leftInvSeq] at hc
    exact ⟨⟨⟨l.length, by omega⟩, l.get⟩, by simpa [f] using hw.symm⟩
  let _ := Finite.of_surjective f hf
  exact not_finite M.Group

private abbrev PermR (V : Type) := (Equiv.Perm V)ᵐᵒᵖ

private def run {V : Type} (p : PermR V) (x : V) := p.unop x

@[local simp] private theorem run_one {V : Type} (x : V) : run (1 : PermR V) x = x := rfl
@[local simp] private theorem run_mul {V : Type} (p q : PermR V) (x : V) :
    run (p * q) x = run q (run p x) := rfl
@[local simp] private theorem run_inv_run {V : Type} (p : PermR V) (x : V) :
    run p⁻¹ (run p x) = x := p.unop.left_inv x
@[local simp] private theorem run_run_inv {V : Type} (p : PermR V) (x : V) :
    run p (run p⁻¹ x) = x := p.unop.right_inv x

section Gallery
variable {I W V : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

private def wall (w t : W) := w * t * w⁻¹

private theorem wall_step (w : W) (i : I) :
    wall (w * cs.simple i) (cs.simple i) = wall w (cs.simple i) := by
  simp [wall, mul_inv_rev, cs.inv_simple, cs.simple_mul_simple_cancel_right, mul_assoc]

private def step (c : W → PermR V) (i : I) : PermR (W × V) :=
  MulOpposite.op {
    toFun := fun (w,x) => (w * cs.simple i, run (c (wall w (cs.simple i))) x)
    invFun := fun (w,x) => (w * cs.simple i, run (c (wall w (cs.simple i)))⁻¹ x)
    left_inv := by
      rintro ⟨w,x⟩
      simp [wall_step, cs.simple_mul_simple_cancel_right]
    right_inv := by
      rintro ⟨w,x⟩
      simp [wall_step, cs.simple_mul_simple_cancel_right] }

@[local simp] private theorem run_step (c : W → PermR V) (i : I) (w : W) (x : V) :
    run (step cs c i) (w,x) = (w * cs.simple i, run (c (wall w (cs.simple i))) x) := rfl

private def alt (i j : I) : ℕ → List I
  | 0 => []
  | k + 1 => i :: alt j i k

private theorem alternating_alt (i j : I) (m : ℕ) :
    alternatingWord i j m = if Even m then alt i j m else alt j i m := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    rw [alternatingWord_succ', ih]
    by_cases h : Even m <;> simp [Nat.even_add_one, h, alt]

private theorem run_word_fst (c : W → PermR V) (l : List I) (w : W) (x : V) :
    (run (l.map (step cs c)).prod (w,x)).1 = w * cs.wordProd l := by
  induction l generalizing w x with
  | nil => simp
  | cons i l ih => simp [ih, cs.wordProd_cons, mul_assoc]

private theorem run_alt (c : W → PermR V) (i j : I) (m : ℕ) (w : W) (x : V) :
    (run ((alt i j m).map (step cs c)).prod (w,x)).2 =
      run (List.ofFn (fun k : Fin m =>
        c (wall w ((cs.simple i * cs.simple j) ^ k.val * cs.simple i)))).prod x := by
  induction m generalizing i j w x with
  | zero => simp [alt]
  | succ m ih =>
    rw [alt, List.map_cons, List.prod_cons, run_mul, run_step, ih, List.ofFn_succ, List.prod_cons, run_mul]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 2
    apply congrArg List.ofFn
    funext k
    apply congrArg c
    simp only [Fin.val_succ, wall, mul_inv_rev, cs.inv_simple]
    calc
      _ = w * ((cs.simple i * (cs.simple j * cs.simple i) ^ k.val) *
          cs.simple j * cs.simple i) * w⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [← mul_pow_mul, pow_succ]; simp only [mul_assoc]

end Gallery

section Braids
variable {I W V F : Type} [Group W] [Group F]
  {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

private theorem alt_prod_braid (c : W → PermR V) (f : W →* F) (color : F)
    (hc : ∀ w, c w ≠ 1 → f w = color) (i j : I) (m : ℕ)
    (hw : (cs.simple i * cs.simple j) ^ m = 1)
    (hf : orderOf (f (cs.simple i * cs.simple j)) = m) (w : W) (x : V) :
    (run ((alt i j m).map (step cs c)).prod (w,x)).2 =
      (run ((alt j i m).map (step cs c)).prod (w,x)).2 := by
  rw [run_alt, run_alt]
  let r := cs.simple i * cs.simple j
  let l (k : Fin m) := c (wall w (r ^ k.val * cs.simple i))
  have ho : ∀ k : Fin m, (cs.simple j * cs.simple i) ^ k.val * cs.simple j =
      r ^ (m - 1 - k.val) * cs.simple i := by
    intro k
    have hh : r ^ (m - 1 - k.val) * r ^ (k.val + 1) = 1 := by
      rw [← pow_add, show m - 1 - k.val + (k.val + 1) = m by omega]
      exact hw
    have ee : r ^ (m - 1 - k.val) = (r ^ (k.val + 1))⁻¹ := by
      calc
        _ = (r ^ (m - 1 - k.val) * r ^ (k.val + 1)) * (r ^ (k.val + 1))⁻¹ := by group
        _ = _ := by rw [hh, one_mul]
    have hr : cs.simple j * cs.simple i = r⁻¹ := by simp [r, mul_inv_rev, cs.inv_simple]
    rw [ee, pow_succ' r, mul_inv_rev, hr, inv_pow]
    simp [r, mul_inv_rev, cs.inv_simple, mul_assoc]
  have rev :
      (List.ofFn (fun k : Fin m =>
        c (wall w ((cs.simple j * cs.simple i) ^ k.val * cs.simple j)))) = (List.ofFn l).reverse := by
    apply List.ext_get
    · simp
    intro k hk hk'
    simp only [List.get_eq_getElem, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, l]
    exact congrArg (fun t => c (wall w t)) (ho ⟨k, by simpa using hk⟩)
  have comm : (List.ofFn l).Pairwise Commute := by
    rw [List.pairwise_ofFn]
    intro a b hab
    by_cases ha : l a = 1
    · simp [ha]
    by_cases hb : l b = 1
    · simp [hb]
    have h := (hc _ ha).trans (hc _ hb).symm
    simp only [wall, map_mul, map_pow, map_inv, mul_right_cancel_iff, mul_left_cancel_iff] at h
    have ee := pow_injOn_Iio_orderOf (x := f r)
      (show a.val ∈ Set.Iio (orderOf (f r)) from hf ▸ a.isLt)
      (show b.val ∈ Set.Iio (orderOf (f r)) from hf ▸ b.isLt) h
    exact (ne_of_lt hab (Fin.ext ee)).elim
  rw [rev, (List.reverse_perm (List.ofFn l)).symm.prod_eq' comm]

private def relations {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    Set (FreeGroup (Fin n)) :=
  {r | ∃ i j : Fin n, i ≠ j ∧ 0 < M i j ∧
    r = ((alternatingWord i j (M i j)).map FreeGroup.of).prod *
      (((alternatingWord j i (M i j)).map FreeGroup.of).prod)⁻¹}

private abbrev Artin {n : ℕ} (M : CoxeterMatrix (Fin n)) := PresentedGroup (relations M)

private def action {n : ℕ} (M : CoxeterMatrix (Fin n))
    (f : M.Group →* F) (color : F) (c : M.Group → PermR V)
    (hc : ∀ w, c w ≠ 1 → f w = color)
    (hf : ∀ i j, i ≠ j → 0 < M i j →
        ∀ k, f (M.simple i * M.simple j) ^ k = 1 ↔ M i j ∣ k) :
    Artin M →* PermR (M.Group × V) := by
  let cs := M.toCoxeterSystem
  refine PresentedGroup.toGroup (f := step cs c) ?_
  rintro r ⟨i, j, hij, hm, rfl⟩
  simp only [map_mul, map_inv, mul_inv_eq_one, map_list_prod, List.map_map,
    Function.comp_def, FreeGroup.lift_apply_of]
  apply MulOpposite.unop_injective
  apply Equiv.ext
  rintro ⟨w,x⟩
  change run ((alternatingWord i j (M i j)).map (step cs c)).prod (w,x) =
    run ((alternatingWord j i (M i j)).map (step cs c)).prod (w,x)
  apply Prod.ext
  · rw [run_word_fst, run_word_fst]
    congr 1
    simpa only [braidWord, M.symmetric j i] using cs.wordProd_braidWord_eq i j
  · have ord (i j : Fin n) (hij : i ≠ j) (hm : 0 < M i j) :
        orderOf (f (cs.simple i * cs.simple j)) = M i j := by
      change orderOf (f (M.simple i * M.simple j)) = M i j
      exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hf i j hij hm _).2 (dvd_refl _)))
        ((hf i j hij hm _).1 (pow_orderOf_eq_one _))
    simp only [alternating_alt]
    split
    · exact alt_prod_braid cs c f color hc i j _ (cs.simple_mul_simple_pow i j)
        (ord i j hij hm) w x
    · exact (alt_prod_braid cs c f color hc i j _ (cs.simple_mul_simple_pow i j)
        (ord i j hij hm) w x).symm

end Braids

private def gate (y : ℤ) : ℤ := if 0 < y then 1 else 0

private theorem gate_range (y : ℤ) : 0 ≤ gate y ∧ gate y ≤ 1 := by unfold gate; split <;> omega
private theorem gate_mono : Monotone gate := by
  intro a b hab
  unfold gate
  split <;> split <;> omega

private def offset (b : Bool) (y : ℤ) : ℤ := if b then gate y else 0

private def shift (b : Bool) : PermR (ℤ × ℤ) :=
  MulOpposite.op {
    toFun := fun (x,y) => (x + offset b y - offset b (y+1), y+1)
    invFun := fun (x,y) => (x + offset b y - offset b (y-1), y-1)
    left_inv := by
      rintro ⟨x,y⟩
      simp only [add_sub_cancel_right, Prod.mk.injEq, and_true]
      omega
    right_inv := by
      rintro ⟨x,y⟩
      simp only [sub_add_cancel, Prod.mk.injEq, and_true]
      omega }

@[local simp] private theorem run_shift (b : Bool) (x y : ℤ) :
    run (shift b) (x,y) = (x + offset b y - offset b (y+1), y+1) := rfl

private theorem shift_pow (b : Bool) (k : ℕ) (x y : ℤ) :
    run (shift b ^ k) (x,y) = (x + offset b y - offset b (y+k), y+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, run_mul, ih, run_shift, Nat.cast_succ]
    rw [← add_assoc]
    congr 1
    omega

private theorem shift_invpow (b : Bool) (k : ℕ) (x y : ℤ) :
    run (shift b ^ k)⁻¹ (x,y) = (x + offset b y - offset b (y-k), y-k) := by
  have hh : run (shift b ^ k) (x + offset b y - offset b (y-k), y-k) = (x,y) := by
    simp only [shift_pow, sub_add_cancel, add_sub_cancel_right]
  rw [← hh, run_inv_run]

private def label {W : Type} [DecidableEq W] (t u w : W) : PermR (ℤ × ℤ) :=
  if w = t then shift false else if w = u then shift true else 1

private theorem bounds_shift (b : Bool) (x y : ℤ) :
    (run (shift b) (x,y)).1 ≤ x ∧
      x + gate y ≤ (run (shift b) (x,y)).1 + gate (run (shift b) (x,y)).2 := by
  have h := gate_mono (show y ≤ y + 1 by omega)
  cases b <;> simp only [run_shift, offset, Bool.false_eq_true, if_false, if_true] <;> omega

section Prefix
variable {I W : Type} [Group W] [DecidableEq W] {M : CoxeterMatrix I}
  (cs : CoxeterSystem M W) (t u : W)

private theorem choose_prefix (w : W) (l : List I) (j : I)
    (hj : wall (w * cs.wordProd l) (cs.simple j) = u) :
    ∃ (l' : List I) (i : I) (k : ℕ),
      wall (w * cs.wordProd l') (cs.simple i) = u ∧
      ∀ x, run ((l'.map (step cs (label t u))).prod) (w,x) =
        (w * cs.wordProd l', run (shift false ^ k) x) := by
  induction l generalizing w with
  | nil => exact ⟨[], j, 0, hj, by simp⟩
  | cons a l ih =>
    by_cases h : wall w (cs.simple a) = u
    · exact ⟨[], a, 0, by simpa using h, by simp⟩
    obtain ⟨l', i, k, hi, hh⟩ := ih (w * cs.simple a) (by simpa [cs.wordProd_cons, mul_assoc] using hj)
    let e : ℕ := if wall w (cs.simple a) = t then 1 else 0
    refine ⟨a :: l', i, e+k, by simpa [cs.wordProd_cons, mul_assoc] using hi, ?_⟩
    intro x
    have he : label t u (wall w (cs.simple a)) = shift false ^ e := by
      by_cases he : wall w (cs.simple a) = t <;> simp [e, label, he, h]
    simp [run_step, cs.wordProd_cons, ← mul_assoc, hh, he, pow_add]

end Prefix

private theorem run_pair_inv {W V : Type} (p : PermR (W × V)) (q : PermR V)
    (w w' : W) (h : ∀ x, run p (w,x) = (w',run q x)) (x : V) :
    run p⁻¹ (w',x) = (w,run q⁻¹ x) := by
  have hh := h (run q⁻¹ x)
  rw [run_run_inv] at hh
  rw [← hh, run_inv_run]

private theorem run_pair_sq {W V : Type} [Group W] {I : Type} {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (c : W → PermR V) (w : W) (i : I) (x : V) :
    run (step cs c i ^ 2) (w,x) = (w, run (c (wall w (cs.simple i)) ^ 2) x) := by
  simp [run_step, pow_two, wall_step, cs.simple_mul_simple_cancel_right]

private def positives {n : ℕ} (M : CoxeterMatrix (Fin n)) : Submonoid (Artin M) :=
  Submonoid.closure (Set.range PresentedGroup.of)

private theorem reachable {n : ℕ} (M : CoxeterMatrix (Fin n)) (g : Artin M) :
    (SimpleGraph.mulCayley (positives M : Set (Artin M))).Reachable 1 g := by
  let G := SimpleGraph.mulCayley (positives M : Set (Artin M))
  have hr (a b : Artin M) (hb : b ∈ Set.range (PresentedGroup.of (rels := relations M))) :
      G.Reachable a (a*b) := by
    by_cases h : a = a*b
    · rw [← h]
    exact ((SimpleGraph.mulCayley_adj' _ _ _).mpr
      ⟨h, b, Submonoid.subset_closure hb, Or.inl rfl⟩).reachable
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := relations M))) :=
    by rw [PresentedGroup.closure_range_of]; trivial
  refine Subgroup.closure_induction_right (p := fun g _ => G.Reachable 1 g) ?_ ?_ ?_ hg
  · exact SimpleGraph.Reachable.rfl
  · intro a _ b hb h
    exact h.trans (hr a b hb)
  · intro a _ b hb h
    have hh := hr (a*b⁻¹) b hb
    rw [inv_mul_cancel_right] at hh
    exact h.trans hh.symm

private theorem unbounded {n : ℕ} (M : CoxeterMatrix (Fin n)) [Infinite M.Group] (R : ℕ) :
    ∃ g : Artin M, R < (SimpleGraph.mulCayley (positives M : Set (Artin M))).dist 1 g := by
  classical
  let cs := M.toCoxeterSystem
  obtain ⟨F, _, _, f, hf⟩ := finite_image M
  let _ := infinite_reflections M
  obtain ⟨t, u, hne, hcolor⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun z : {z : M.Group // cs.IsReflection z} => f z.val)
  have htu : t.val ≠ u.val := fun e => hne (Subtype.ext e)
  let c := label t.val u.val
  have hc (z : M.Group) (hz : c z ≠ 1) : f z = f t.val := by
    by_cases h : z = t.val
    · simp [h]
    by_cases h' : z = u.val
    · simpa [h'] using hcolor.symm
    · exact (hz (by simp [c, label, h, h'])).elim
  let φ := action M f (f t.val) c hc hf
  let a : Fin n → Artin M := PresentedGroup.of
  have ha (i : Fin n) : φ (a i) = step cs c i := by
    unfold φ action
    rw [PresentedGroup.toGroup.of]
  have hword (l : List (Fin n)) : φ (l.map a).prod = (l.map (step cs c)).prod := by
    simp [map_list_prod, List.map_map, Function.comp_def, ha]
  obtain ⟨w, i, hi⟩ := t.property
  obtain ⟨w', j', hj'⟩ := u.property
  have hi' : wall w (cs.simple i) = t.val := hi.symm
  obtain ⟨l, _, hl⟩ := cs.exists_isReduced (w⁻¹ * w')
  obtain ⟨l', j, k, hj, hpath⟩ := choose_prefix cs t.val u.val w l j' (by
    rw [← hl, mul_inv_cancel_left]
    exact hj'.symm)
  let v := w * cs.wordProd l'
  let p := (l'.map a).prod
  have hp (x : ℤ × ℤ) : run (φ p) (w,x) = (v, run (shift false ^ k) x) := by
    rw [show φ p = (l'.map (step cs c)).prod from hword l']
    exact hpath x
  have hp' := run_pair_inv (φ p) (shift false ^ k) w v hp
  have hs (x : ℤ × ℤ) : run (φ (a i ^ 2)) (w,x) =
      (w, run (shift false ^ 2) x) := by
    rw [map_pow, ha, run_pair_sq, hi']
    simp [c, label]
  have hs' (x : ℤ × ℤ) : run (φ (a j ^ 2)) (v,x) =
      (v, run (shift true ^ 2) x) := by
    rw [map_pow, ha, run_pair_sq, show wall v (cs.simple j) = u.val from hj]
    simp [c, label, htu.symm]
  have hinv := run_pair_inv (φ (a j ^ 2)) (shift true ^ 2) v v hs'
  let d := a i ^ 2 * p * (a j ^ 2)⁻¹ * p⁻¹
  have hd (x : ℤ) : run (φ d) (w, (x,-(k:ℤ))) = (w, (x+1,-(k:ℤ))) := by
    simp only [d, map_mul, map_inv, run_mul, hs, hp, hinv, hp', shift_pow, shift_invpow, offset,
      Bool.false_eq_true, if_false, if_true, add_zero, sub_zero, Nat.cast_ofNat]
    have h₁ : -(k : ℤ) + 2 + k = 2 := by omega
    rw [h₁]
    norm_num [gate]
  have hpows (m : ℕ) : run (φ (d ^ m)) (w, (0,-(k:ℤ))) = (w, ((m:ℤ),-(k:ℤ))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, map_mul, run_mul, ih, hd, Nat.cast_succ]
  let X (g : Artin M) : ℤ := (run (φ g) (w, (0,-(k:ℤ)))).2.1
  let Y (g : Artin M) : ℤ := X g + gate (run (φ g) (w, (0,-(k:ℤ)))).2.2
  have hpos (b : Artin M) (hb : b ∈ positives M) :
      ∀ a', X (a' * b) ≤ X a' ∧ Y a' ≤ Y (a' * b) := by
    refine Submonoid.closure_induction (motive := fun b _ =>
      ∀ a', X (a' * b) ≤ X a' ∧ Y a' ≤ Y (a' * b)) ?_ ?_ ?_ hb
    · rintro _ ⟨i, rfl⟩ a'
      simp only [X, Y, map_mul, run_mul, show φ (PresentedGroup.of i) = step cs c i from ha i]
      rcases run (φ a') (w, (0,-(k:ℤ))) with ⟨w₁,x,y⟩
      simp only [run_step, c, label]
      split
      · exact bounds_shift false x y
      split
      · exact bounds_shift true x y
      simp
    · simp
    · intro a' b' _ _ ha' hb' g
      exact ⟨(by simpa only [mul_assoc] using (hb' (g*a')).1.trans (ha' g).1),
        (by simpa only [mul_assoc] using (ha' g).2.trans (hb' (g*a')).2)⟩
  let G := SimpleGraph.mulCayley (positives M : Set (Artin M))
  have edge {a b : Artin M} (h : G.Adj a b) : X b ≤ X a + 1 := by
    obtain ⟨_, g, hg, he | he⟩ := (SimpleGraph.mulCayley_adj' _ _ _).mp h
    · rw [← he]
      have hh := (hpos g hg a).1
      omega
    · have hh := (hpos g hg b).2
      rw [← he] at hh
      dsimp only [Y] at hh
      have h₁ := gate_range (run (φ a) (w, (0,-(k:ℤ)))).2.2
      have h₂ := gate_range (run (φ b) (w, (0,-(k:ℤ)))).2.2
      omega
  have walk {a b : Artin M} (p' : G.Walk a b) : X b ≤ X a + (p'.length : ℤ) := by
    induction p' with
    | nil => simp
    | cons h p' ih =>
      have hh := edge h
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]
      omega
  refine ⟨d^(R+1), ?_⟩
  obtain ⟨p', hp'⟩ := (reachable M (d^(R+1))).exists_walk_length_eq_dist
  have hw := walk p'
  have hzero : X 1 = 0 := by simp [X]
  have hlast : X (d^(R+1)) = (R:ℤ)+1 := by
    change (run (φ (d^(R+1))) (w, (0,-(k:ℤ)))).2.1 = _
    rw [hpows, Nat.cast_succ]
  rw [hzero, hlast, hp', zero_add] at hw
  change (R:ℤ) + 1 ≤ (G.dist 1 (d^(R+1)) : ℤ) at hw
  change R < G.dist 1 (d^(R+1))
  omega

end OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09504.main := by
  intro n M h R
  exact OMA_Helpers.unbounded M R
