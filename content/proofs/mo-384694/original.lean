import OMAStatements.S_mo_384694
import Mathlib.LinearAlgebra.Matrix.Swap
open OMA.S_mo_384694 Matrix
namespace OMA.M384694
abbrev M (n : Type) := Matrix n n ℂ
abbrev F := blockDiagFour
abbrev K {m n : Type} (a : M m) (b : M n) : M (m × n) := kroneckerMap (· * ·) a b
abbrev C {n : Type} (a : M n) : M n := a.map (starRingEnd ℂ)
abbrev U {n : Type} [Fintype n] [DecidableEq n] (a : M n) := a ∈ unitaryGroup n ℂ
abbrev V {n : ℕ} (a : SU n) := a.val.val
abbrev L (a : M (Fin 3)) (b d : M (Fin 2)) := F (K a b) b (K (C a) d) d
abbrev N := Subgroup.normalizer H
abbrev Z := Subgroup.centralizer H

@[local simp] lemma f_mul (a e : M Six) (b f : M (Fin 2)) (c g : M Six) (d h : M (Fin 2)) :
    F a b c d * F e f g h = F (a * e) (b * f) (c * g) (d * h) := by simp [blockDiagFour, fromBlocks_multiply]
@[local simp] lemma f_adj (a : M Six) (b : M (Fin 2)) (c : M Six) (d : M (Fin 2)) :
    (F a b c d)ᴴ = F aᴴ bᴴ cᴴ dᴴ := by simp [blockDiagFour, fromBlocks_conjTranspose]
@[local simp] lemma f_one : F 1 1 1 1 = 1 := by simp [blockDiagFour, fromBlocks_one]
lemma f_eq {a e : M Six} {b f : M (Fin 2)} {c g : M Six} {d h : M (Fin 2)} :
    F a b c d = F e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by simp [blockDiagFour, fromBlocks_inj, and_assoc]
lemma f_unit {a : M Six} {b : M (Fin 2)} {c : M Six} {d : M (Fin 2)} :
    U (F a b c d) ↔ U a ∧ U b ∧ U c ∧ U d := by
  simp only [mem_unitaryGroup_iff, star_eq_conjTranspose, f_adj, f_mul, ← f_one, f_eq]
@[local simp] lemma k_mul {m n : Type} [Fintype m] [Fintype n] (a c : M m) (b d : M n) :
    K a b * K c d = K (a*c) (b*d) := (mul_kronecker_mul a c b d).symm
@[local simp] lemma k_one {m n : Type} [DecidableEq m] [DecidableEq n] :
    K (1 : M m) (1 : M n) = 1 := one_kronecker_one
@[local simp] lemma c_mul {n : Type} [Fintype n] (a b : M n) : C (a*b) = C a * C b := by simp
@[local simp] lemma c_one {n : Type} [DecidableEq n] : C (1 : M n) = 1 := by simp
@[local simp] lemma c_adj {n : Type} (a : M n) : C aᴴ = (C a)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
@[local simp] lemma c_c {n : Type} (a : M n) : C (C a) = a := by ext i j; simp
@[local simp] lemma c_det {n : Type} [Fintype n] [DecidableEq n] (a : M n) :
    (C a).det = star a.det := ((starRingEnd ℂ).map_det a).symm
lemma u_right {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : a * aᴴ = 1 := mem_unitaryGroup_iff.mp ha
lemma u_left {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : aᴴ * a = 1 := mem_unitaryGroup_iff'.mp ha
lemma c_unit {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : U (C a) := by
  apply mem_unitaryGroup_iff.mpr
  simpa only [star_eq_conjTranspose, c_mul, c_adj, c_one] using congrArg C (u_right ha)
lemma k_unit {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {a : M m} {b : M n} (ha : U a) (hb : U b) : U (K a b) := by
  apply mem_unitaryGroup_iff.mpr
  simp only [star_eq_conjTranspose, conjTranspose_kronecker, k_mul, u_right ha, u_right hb, k_one]
lemma u_adj {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : U aᴴ :=
  mem_unitaryGroup_iff.mpr (by simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using u_left ha)
lemma circ_star (z : Circle) : star (z : ℂ) = ↑(z⁻¹ : Circle) := (Circle.coe_inv_eq_conj z).symm
lemma circ_of_mul {z : ℂ} (h : z * star z = 1) : z ∈ Submonoid.unitSphere ℂ := by
  rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, Metric.mem_sphere, dist_zero_right]
  have hh := congrArg norm h
  simp only [norm_mul, norm_star, norm_one] at hh
  nlinarith [norm_nonneg z]
lemma det_star_mul {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : a.det * star a.det = 1 := by
  simpa using congrArg det (u_right ha)
lemma det_nz {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) : a.det ≠ 0 := left_ne_zero_of_mul_eq_one (det_star_mul ha)
lemma circ_det {n : Type} [Fintype n] [DecidableEq n] {a : M n} (ha : U a) :
    a.det ∈ Submonoid.unitSphere ℂ := circ_of_mul (det_star_mul ha)
lemma circ_unit (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [circ_star, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
lemma smul_unit {n : Type} [Fintype n] [DecidableEq n] {a : M n} (z : Circle) (ha : U a) :
    U ((z : ℂ) • a) := by
  apply mem_unitaryGroup_iff.mpr
  have h := circ_unit z
  rw [mul_comm] at h
  change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 at h
  simp [star_eq_conjTranspose, smul_smul, h, u_right ha]
lemma scalar_circle {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (z : ℂ)
    (h : U (z • (1 : M n))) : ∃ s : Circle, (s : ℂ) = z := by
  have h' := u_right h
  simp [smul_smul] at h'
  let i : n := Classical.choice inferInstance
  have hh := congrFun (congrFun h' i) i
  exact ⟨⟨z, circ_of_mul (by simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using hh)⟩, rfl⟩
lemma circle_root (z : Circle) (n : ℕ) (hn : n ≠ 0) : ∃ s : Circle, s ^ n = z := by
  refine ⟨Circle.exp ((z : ℂ).arg / n), ?_⟩
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Circle.exp_arg]
lemma split_unit {n : ℕ} (hn : n ≠ 0) (a : M (Fin n)) (ha : U a) :
    ∃ (A : SU n) (z : Circle), a = (z : ℂ) • V A := by
  obtain ⟨z, hz⟩ := circle_root ⟨a.det, circ_det ha⟩ n hn
  have he : (z : ℂ)^n = a.det := by simpa using congrArg (fun w : Circle => (w : ℂ)) hz
  refine ⟨⟨⟨(↑(z⁻¹ : Circle) : ℂ) • a, smul_unit z⁻¹ ha⟩, ?_⟩, z, ?_⟩
  · simp [inv_pow, ← he, Circle.coe_ne_zero]
  · change a = (z : ℂ) • ((↑(z⁻¹ : Circle) : ℂ) • a)
    rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
lemma k_smul {m n : Type} (a : M m) (b : M n) (x y : ℂ) : K (x • a) (y • b) = (x*y) • K a b := by
  ext i j; simp [kroneckerMap, Matrix.smul_apply, smul_eq_mul]; ring
lemma c_smul {n : Type} (a : M n) (x : ℂ) : C (x • a) = star x • C a := by
  ext i j; simp [Matrix.smul_apply, smul_eq_mul]
noncomputable def W (z : Circle) (k : ℤ) : ℂ := (↑(z^k : Circle) : ℂ)
lemma weights_mul (z : Circle) (k l : ℤ) : W z k * W z l = W z (k+l) := by
  unfold W; rw [← Circle.coe_mul, ← _root_.zpow_add]
lemma weights_pow (z : Circle) (k : ℤ) (n : ℕ) : W z k ^ n = W z (k * n) := by
  unfold W; rw [← Circle.coe_pow]
  exact congrArg (fun w : Circle => (w : ℂ)) (by rw [_root_.zpow_mul, zpow_natCast])
lemma weights_star (z : Circle) (k : ℤ) : star (W z k) = W z (-k) :=
  (circ_star (z^k)).trans (congrArg (fun w : Circle => (w : ℂ)) (_root_.zpow_neg z k).symm)
@[local simp] lemma wzero (z : Circle) : W z 0 = 1 := by simp [W]
@[local simp] lemma wone (z : Circle) : W z 1 = (z : ℂ) := by simp [W]
lemma block_l (A : SU 3) (B D : SU 2) (z : Circle) :
    blockMatrix A B D z = L (W z 4 • V A) (W z (-3) • V B) (W z 3 • V D) := by
  have he : L (W z 4 • V A) (W z (-3) • V B) (W z 3 • V D) =
      F (W z 1 • K (V A) (V B)) (W z (-3) • V B) (W z (-1) • K (C (V A)) (V D)) (W z 3 • V D) := by
    simp only [L, k_smul, c_smul, weights_star, weights_mul]; rfl
  rw [he, wone]; rfl
lemma l_det {n : ℕ} (a : M (Fin n)) (z : Circle) (k : ℤ) : (W z k • a).det = W z (k * n) * a.det := by
  rw [det_smul, Fintype.card_fin, weights_pow]
lemma in_h {g : U16} : g ∈ H ↔
    ∃ (a : M (Fin 3)) (b d : M (Fin 2)), U a ∧ U b ∧ U d ∧
      a.det = d.det ^ 2 ∧ b.det * d.det = 1 ∧ g.val = L a b d := by
  constructor
  · rintro ⟨A, B, D, z, he⟩
    refine ⟨W z 4 • V A, W z (-3) • V B, W z 3 • V D, smul_unit (z ^ (4 : ℤ)) A.val.property,
      smul_unit (z ^ (-3 : ℤ)) B.val.property, smul_unit (z ^ (3 : ℤ)) D.val.property, ?_, ?_,
      he.trans (block_l A B D z)⟩
    · rw [l_det, l_det, A.property, D.property, mul_one, mul_one, weights_pow]; rfl
    · rw [l_det, l_det, B.property, D.property, mul_one, mul_one, weights_mul]; exact wzero z
  · rintro ⟨a, b, d, ha, hb, hd, ha', hb', he⟩
    obtain ⟨z, hz⟩ := circle_root ⟨d.det, circ_det hd⟩ 6 (by decide)
    have hz' : W z 6 = d.det := congrArg (fun w : Circle => (w : ℂ)) ((zpow_ofNat z 6).trans hz)
    have make (n : ℕ) (m : M (Fin n)) (hm : U m) (k : ℤ)
        (hm' : W z (-k * n) * m.det = 1) : ∃ A : SU n, m = W z k • V A := by
      refine ⟨⟨⟨W z (-k) • m, smul_unit (z ^ (-k)) hm⟩, ?_⟩, ?_⟩
      · rw [l_det, hm']
      · change m = W z k • (W z (-k) • m)
        simp only [smul_smul, weights_mul, add_neg_cancel, wzero, one_smul]
    obtain ⟨A, hA⟩ := make 3 a ha 4 (by rw [ha', ← hz', weights_pow, weights_mul]; exact wzero z)
    obtain ⟨B, hB⟩ := make 2 b hb (-3) (by change W z 6 * b.det = 1; rw [hz', mul_comm]; exact hb')
    obtain ⟨D, hD⟩ := make 2 d hd 3 (by rw [← hz', weights_mul]; exact wzero z)
    exact ⟨A, B, D, z, by rw [he, block_l, ← hA, ← hB, ← hD]⟩
lemma h_block (A : SU 3) (B D : SU 2) (z : Circle) : ∃ h : U16, h ∈ H ∧ h.val = blockMatrix A B D z := by
  have ha := smul_unit (z ^ (4 : ℤ)) A.val.property
  have hb := smul_unit (z ^ (-3 : ℤ)) B.val.property
  have hd := smul_unit (z ^ (3 : ℤ)) D.val.property
  have hh : U (blockMatrix A B D z) := by
    rw [block_l, f_unit]; exact ⟨k_unit ha hb, hb, k_unit (c_unit ha) hd, hd⟩
  exact ⟨⟨_, hh⟩, ⟨A, B, D, z, rfl⟩, rfl⟩
def sone (n : ℕ) : SU n := ⟨1, det_one⟩
@[local simp] lemma vsone (n : ℕ) : V (sone n) = 1 := rfl
def sbar {n : ℕ} (a : SU n) : SU n := ⟨⟨C (V a), c_unit a.val.property⟩, by simp [a.property]⟩
@[local simp] lemma vsbar {n : ℕ} (a : SU n) : V (sbar a) = C (V a) := rfl
lemma test (A : SU 3) (B D : SU 2) : ∃ h : U16, h ∈ H ∧ h.val = L (V A) (V B) (V D) := by
  obtain ⟨h, hm, he⟩ := h_block A B D 1
  exact ⟨h, hm, by simpa [block_l, W] using he⟩
def HH : Subgroup U16 where
  carrier := H
  one_mem' := in_h.mpr ⟨1,1,1,one_mem _,one_mem _,one_mem _,by simp,by simp,by simp [L]⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨a,b,d,ha,hb,hd,h1,h2,he⟩ := in_h.mp hg
    obtain ⟨x,y,z,hx,hy,hz,h3,h4,hf⟩ := in_h.mp hh
    refine in_h.mpr ⟨a*x,b*y,d*z,mul_mem ha hx,mul_mem hb hy,mul_mem hd hz,?_,?_,?_⟩
    · simp [det_mul, h1,h3,mul_pow]
    · simp only [det_mul]; linear_combination (b.det * d.det) * h4 + h2
    · simp [he, hf, L]
  inv_mem' := by
    intro g hg
    obtain ⟨a,b,d,ha,hb,hd,h1,h2,he⟩ := in_h.mp hg
    refine in_h.mpr ⟨aᴴ,bᴴ,dᴴ,u_adj ha,u_adj hb,u_adj hd,?_,?_,?_⟩
    · simpa using congrArg (starRingEnd ℂ) h1
    · simpa [mul_comm] using congrArg (starRingEnd ℂ) h2
    · simp [UnitaryGroup.inv_val, star_eq_conjTranspose, he, L, conjTranspose_kronecker]
lemma conj_in {S : Set U16} {g h : U16} (hg : g ∈ Subgroup.normalizer S) (hh : h ∈ S) : g*h*g⁻¹ ∈ S :=
  (Subgroup.mem_set_normalizer_iff.mp hg h).mp hh
lemma conj_eq_val (g h : U16) : (g*h*g⁻¹).val = g.val*h.val*g.valᴴ := rfl
lemma commute_H {g h : U16} (hg : g ∈ Z) (hh : h ∈ H) : g.val*h.val = h.val*g.val :=
  congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hg h hh).symm
lemma norm_cent {g : U16} (hg : g ∈ N) {a : U16} (ha : a ∈ Z) : g*a*g⁻¹ ∈ Z := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro h hh
  have inv : g⁻¹ ∈ N := inv_mem hg
  have hc := Subgroup.mem_centralizer_iff.mp ha _ (conj_in inv hh)
  apply (MulAut.conj g⁻¹).injective
  simpa [MulAut.conj_apply, mul_assoc] using hc
lemma commute_norm {g : U16} (hg : g ∈ Z) : g ∈ N := by
  apply Subgroup.mem_set_normalizer_iff.mpr
  intro h
  by_cases hh : h ∈ H
  · have he := Subgroup.mem_centralizer_iff.mp hg h hh
    rw [← he, mul_assoc, mul_inv_cancel, mul_one]
  · refine iff_of_false hh (fun hh' => hh ?_)
    have he := Subgroup.mem_centralizer_iff.mp hg _ hh'
    have h1 : g*h*g⁻¹*g = g*h := by group
    exact (mul_left_cancel (he.symm.trans h1)) ▸ hh'

def label : Index → Fin 4
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3
noncomputable def flat (v : Fin 4 → ℂ) : M Index := diagonal (v ∘ label)
lemma flat_eq (v : Fin 4 → ℂ) : flat v = F (v 0 • 1) (v 1 • 1) (v 2 • 1) (v 3 • 1) := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [flat, diagonal, label, blockDiagFour, Matrix.one_apply, Matrix.smul_apply, mul_ite, smul_eq_mul]
lemma block_form (a : M Index) (h : ∀ i j, label i ≠ label j → a i j = 0) : ∃ x y z w, a = F x y z w := by
  refine ⟨a.toBlocks₁₁.toBlocks₁₁, a.toBlocks₁₁.toBlocks₂₂, a.toBlocks₂₂.toBlocks₁₁, a.toBlocks₂₂.toBlocks₂₂, ?_⟩
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    first | rfl | exact h _ _ (by simp only [label]; decide)
noncomputable def ρ : Circle := ⟨⟨3/5, 4/5⟩, circ_of_mul (by
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im])⟩
lemma coe_ρ : (ρ : ℂ) = ⟨3/5, 4/5⟩ := rfl
lemma wneg (z : Circle) (n : ℕ) : W z (-(n : ℤ)) = star ((z : ℂ)^n) := by
  unfold W; rw [_root_.zpow_neg, zpow_natCast, Circle.coe_inv_eq_conj, Circle.coe_pow]; rfl
lemma wnat (z : Circle) (n : ℕ) : W z n = (z : ℂ)^n := by simp [W]
noncomputable def vρ (k : Fin 4) : ℂ := ![(ρ : ℂ), W ρ (-3), W ρ (-1), W ρ 3] k
lemma vρ_inj : Function.Injective vρ := by
  intro i j h
  have h' := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [vρ, (show W ρ (-3) = star ((ρ : ℂ)^3) from wneg ρ 3),
      (show W ρ (-1) = star ((ρ : ℂ)^1) from wneg ρ 1),
      (show W ρ 3 = (ρ : ℂ)^3 from wnat ρ 3), coe_ρ, pow_succ, Complex.mul_re, Complex.mul_im] at h'
lemma rho_det_ne : W ρ 6 ≠ W ρ (-6) := by
  intro h
  have h' := congrArg Complex.im h
  norm_num [(show W ρ 6 = (ρ : ℂ)^6 from wnat ρ 6), (show W ρ (-6) = star ((ρ : ℂ)^6) from wneg ρ 6),
    coe_ρ, pow_succ, Complex.mul_re, Complex.mul_im] at h'
lemma h_rho : ∃ h : U16, h ∈ H ∧ h.val = flat vρ := by
  obtain ⟨h, hm, he⟩ := h_block (sone 3) (sone 2) (sone 2) ρ
  refine ⟨h, hm, he.trans ?_⟩
  rw [flat_eq]; simp [blockMatrix, vρ, W]

noncomputable def spike {n : Type} [DecidableEq n] (i : n) (z : ℂ) : M n := diagonal (fun j => if j = i then z else 1)
@[local simp] lemma spike_det {n : Type} [DecidableEq n] [Fintype n] (i : n) (z : ℂ) : (spike i z).det = z := by simp [spike]
lemma spike_unit {n : Type} [DecidableEq n] [Fintype n] (i : n) {z : ℂ} (hz : z * star z = 1) : U (spike i z) := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, spike, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j
  change z * (starRingEnd ℂ) z = 1 at hz
  by_cases hj : j = i <;> simp [hj, hz]
lemma perm_unit {n : Type} [Fintype n] [DecidableEq n] (p : Equiv.Perm n) : U (p.permMatrix ℂ) := by
  apply mem_unitaryGroup_iff.mpr
  simp only [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
lemma compare_diag {n : Type} [Fintype n] [DecidableEq n] {a : M n} {f g : n → ℂ}
    (h : a * diagonal f = diagonal g * a) {i j : n} (hij : g i ≠ f j) : a i j = 0 := by
  have he := congrFun (congrFun h i) j
  simp only [mul_diagonal, diagonal_mul] at he
  exact (mul_eq_zero.mp (show a i j * (g i - f j) = 0 by rw [mul_sub, mul_comm (a i j) (g i), ← he, sub_self])).resolve_right (sub_ne_zero.mpr hij)
lemma su_comm_scalar {n : ℕ} [NeZero n] (a : M (Fin n))
    (ha : ∀ b : SU n, a * V b = V b * a) : ∃ z : ℂ, a = z • 1 := by
  have off (i j : Fin n) (hij : i ≠ j) : a i j = 0 := by
    let d := spike i Complex.I * spike j (-Complex.I)
    have dd : d.det = 1 := by simp [d, det_mul, Complex.I_mul_I]
    have du : U d := mul_mem (spike_unit i (by simp [Complex.I_mul_I])) (spike_unit j (by simp [Complex.I_mul_I]))
    have h : a * d = d * a := ha ⟨⟨d, du⟩, dd⟩
    simp only [d, spike, diagonal_mul_diagonal] at h
    have hh : Complex.I ≠ -Complex.I := by intro e; have e' := congrArg Complex.im e; norm_num at e'
    exact compare_diag h (by simpa [hij, Ne.symm hij] using hh)
  have eqd (i j : Fin n) : a i i = a j j := by
    by_cases hij : i = j
    · subst j; rfl
    let s := spike i (-1) * Matrix.swap ℂ i j
    have sd : s.det = 1 := by simp [s, Matrix.swap, det_mul, Equiv.Perm.sign_swap hij]
    have su : U s := mul_mem (spike_unit i (by simp)) (perm_unit (Equiv.swap i j))
    have hh : a * s = s * a := ha ⟨⟨s, su⟩, sd⟩
    change a * (spike i (-1) * Matrix.swap ℂ i j) = spike i (-1) * Matrix.swap ℂ i j * a at hh
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (spike i (-1))] at hh
    have ee := congrFun (congrFun hh i) j
    simpa [Matrix.swap_mul_apply_left, spike] using ee
  refine ⟨a 0 0, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j; simpa [Matrix.smul_apply] using eqd i 0
  · simp [Matrix.smul_apply, h, off i j h]
abbrev rSlice {m n : Type} (x : M (m × n)) (i j : m) : M n := fun k l => x (i,k) (j,l)
lemma rSlice_mul {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (x : M (m × n)) (b : M n) (i j : m) :
    rSlice (x * K 1 b) i j = rSlice x i j * b := by
  ext k l; simp [rSlice, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap, Matrix.one_apply]
lemma rSlice_mul' {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (x : M (m × n)) (b : M n) (i j : m) :
    rSlice (K 1 b * x) i j = b * rSlice x i j := by
  ext k l; simp [rSlice, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap, Matrix.one_apply]
lemma tensor_comm (a : M Six) (ha : ∀ b : SU 2, a * K 1 (V b) = K 1 (V b) * a) :
    ∃ x : M (Fin 3), a = K x (1 : M (Fin 2)) := by
  refine ⟨fun i j => a (i,0) (j,0), Matrix.ext ?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨z, hz⟩ := su_comm_scalar (rSlice a i j) (fun b => by
    simpa only [rSlice_mul, rSlice_mul'] using congrArg (fun m => rSlice m i j) (ha b))
  have e := congrFun (congrFun hz k) l
  have e0 : a (i,0) (j,0) = z := by simpa [rSlice, Matrix.smul_apply] using congrFun (congrFun hz 0) 0
  change a (i,k) (j,l) = a (i,0) (j,0) * (1 : M (Fin 2)) k l
  simpa [rSlice, Matrix.smul_apply, smul_eq_mul, e0] using e
lemma pure_left {m n : Type} [Nonempty n] [DecidableEq n] {a b : M m} (h : K a (1 : M n) = K b (1 : M n)) : a = b := by
  let e : n := Classical.choice inferInstance
  ext i j; simpa [kroneckerMap] using congrFun (congrFun h (i,e)) (j,e)
lemma k_scalar (z : ℂ) : K (z • (1 : M (Fin 3))) (1 : M (Fin 2)) = z • 1 := by
  simpa only [one_smul, mul_one, k_one] using k_smul (1 : M (Fin 3)) (1 : M (Fin 2)) z 1
lemma tensor_scalar (a : M Six) (ha : ∀ b : SU 2, a * K 1 (V b) = K 1 (V b) * a)
    (hb : ∀ b : SU 3, a * K (V b) 1 = K (V b) 1 * a) : ∃ z : ℂ, a = z • 1 := by
  obtain ⟨x,rfl⟩ := tensor_comm a ha
  obtain ⟨z,rfl⟩ := su_comm_scalar x (fun b => by
    apply pure_left (n := Fin 2); simpa using hb b)
  exact ⟨z,k_scalar z⟩
lemma make_t (a b c d : Circle) : ∃ t : U16, t ∈ T ∧ t.val = F ((a : ℂ) • 1) ((b : ℂ) • 1) ((c : ℂ) • 1) ((d : ℂ) • 1) :=
  ⟨⟨_, f_unit.mpr ⟨smul_unit a (one_mem _), smul_unit b (one_mem _), smul_unit c (one_mem _), smul_unit d (one_mem _)⟩⟩,
    ⟨a,b,c,d,rfl⟩,rfl⟩
lemma central {g : U16} : g ∈ Z ↔ g ∈ T := by
  constructor
  · intro hg
    obtain ⟨h,hm,he⟩ := h_rho
    have e := commute_H hg hm
    rw [he] at e
    obtain ⟨a,b,c,d,eg⟩ := block_form g.val (fun i j hne => compare_diag e (fun h => hne (vρ_inj h)))
    have ht (A : SU 3) (B D : SU 2) :
        a*K (V A) (V B) = K (V A) (V B)*a ∧ b*V B = V B*b ∧
        c*K (C (V A)) (V D) = K (C (V A)) (V D)*c ∧ d*V D = V D*d := by
      obtain ⟨j,hj,ej⟩ := test A B D
      exact f_eq.mp (by simpa only [eg,ej,L,f_mul] using commute_H hg hj)
    obtain ⟨x,hx⟩ := tensor_scalar a (fun B => by simpa using (ht (sone 3) B (sone 2)).1)
      (fun A => by simpa using (ht A (sone 2) (sone 2)).1)
    obtain ⟨y,hy⟩ := su_comm_scalar b (fun B => (ht (sone 3) B (sone 2)).2.1)
    obtain ⟨z,hz⟩ := tensor_scalar c (fun D => by simpa using (ht (sone 3) (sone 2) D).2.2.1)
      (fun A => by simpa only [vsbar,vsone,c_c] using (ht (sbar A) (sone 2) (sone 2)).2.2.1)
    obtain ⟨w,hw⟩ := su_comm_scalar d (fun D => (ht (sone 3) (sone 2) D).2.2.2)
    have u := f_unit.mp (eg ▸ g.property)
    rw [hx,hy,hz,hw] at u
    obtain ⟨p,hp⟩ := scalar_circle x u.1
    obtain ⟨q,hq⟩ := scalar_circle y u.2.1
    obtain ⟨r,hr⟩ := scalar_circle z u.2.2.1
    obtain ⟨s,hs⟩ := scalar_circle w u.2.2.2
    exact ⟨p,q,r,s,by rw [eg,hx,hy,hz,hw,hp,hq,hr,hs]⟩
  · rintro ⟨a,b,c,d,he⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro h hh
    obtain ⟨x,y,z,_,_,_,_,_,eh⟩ := in_h.mp hh
    apply Subtype.ext
    change h.val*g.val = g.val*h.val
    simp [eh, he, L]

lemma flat_one : flat (fun _ => 1) = 1 := diagonal_one
lemma flat_sub (v w : Fin 4 → ℂ) : flat v - flat w = flat (fun k => v k - w k) := by simp [flat, diagonal_sub]
lemma flat_smul (v : Fin 4 → ℂ) (s : ℂ) : s • flat v = flat (fun k => s * v k) := by
  ext i j; by_cases h : i = j <;> simp [flat, Matrix.smul_apply, smul_eq_mul, diagonal, h]
lemma flat_mul (v w : Fin 4 → ℂ) : flat v * flat w = flat (fun k => v k * w k) := by simp [flat, diagonal_mul_diagonal]
lemma label_surj : Function.Surjective label := by
  intro k; fin_cases k
  · exact ⟨.inl (.inl (0,0)), rfl⟩
  · exact ⟨.inl (.inr 0), rfl⟩
  · exact ⟨.inr (.inl (0,0)), rfl⟩
  · exact ⟨.inr (.inr 0), rfl⟩
lemma flat_inj : Function.Injective flat := by
  intro v w h
  funext k
  obtain ⟨i, rfl⟩ := label_surj k
  simpa [flat] using congrFun (congrFun h i) i
lemma flat_trace (v : Fin 4 → ℂ) : (flat v).trace = 6 * v 0 + 2 * v 1 + (6 * v 2 + 2 * v 3) := by
  simp [flat, trace, Fintype.sum_sum_type, label, Function.comp_def, Fintype.card_prod]
noncomputable def P (k : Fin 4) : M Index := flat (fun l => if l = k then 1 else 0)
lemma p_inj : Function.Injective P := by
  intro i j h
  have e := congrFun (flat_inj h) i
  by_contra hn
  simp [hn] at e
lemma p_idem (k : Fin 4) : P k * P k = P k := by
  rw [P, flat_mul]; apply congrArg flat; funext i; by_cases h : i = k <;> simp [h]
def countB (q : Fin 4 → Bool) : ℕ :=
  (if q 0 then 6 else 0) + (if q 1 then 2 else 0) + ((if q 2 then 6 else 0) + (if q 3 then 2 else 0))
set_option maxRecDepth 4096 in
lemma small_count : ∀ (q : Fin 4 → Bool) (k : Fin 4), countB q = countB (fun i => decide (i = k)) →
    ∃ j : Fin 4, (∀ i, q i = decide (i = j)) ∧ j.val % 2 = k.val % 2 := by decide
lemma count_cast (q : Fin 4 → Bool) : ((countB q : ℕ) : ℂ) = (flat (fun i => if q i then 1 else 0)).trace := by
  rw [flat_trace, countB]; push_cast
  cases h0 : q 0 <;> cases h1 : q 1 <;> cases h2 : q 2 <;> cases h3 : q 3 <;> norm_num [h0,h1,h2,h3]
lemma proj_ident (v : Fin 4 → ℂ) (hv : ∀ i, v i * v i = v i) (k : Fin 4)
    (h : (flat v).trace = (P k).trace) : ∃ j : Fin 4, flat v = P j ∧ j.val % 2 = k.val % 2 := by
  classical
  let q : Fin 4 → Bool := fun i => decide (v i = 1)
  have hvq : (fun i => if q i then (1 : ℂ) else 0) = v := by
    funext i
    rcases mul_eq_zero.mp (show v i * (v i - 1) = 0 by rw [mul_sub, mul_one, hv, sub_self]) with h0|h1
    · simp [q, h0]
    · simp [q, sub_eq_zero.mp h1]
  have e : ((countB q : ℕ) : ℂ) = ((countB (fun i => decide (i = k)) : ℕ) : ℂ) := by
    simpa [count_cast, hvq, P] using h
  obtain ⟨j, hj, hj'⟩ := small_count q k (by exact_mod_cast e)
  refine ⟨j, ?_, hj'⟩
  rw [← hvq, P]; simp only [hj, decide_eq_true_eq]
set_option maxHeartbeats 2000000 in
lemma conj_proj {g : U16} (hg : g ∈ N) (k : Fin 4) :
    ∃ j : Fin 4, g.val * P k * g.valᴴ = P j ∧ j.val % 2 = k.val % 2 := by
  let s : Fin 4 → Circle := fun i => if i = k then -1 else 1
  obtain ⟨t, ht, htv⟩ := make_t (s 0) (s 1) (s 2) (s 3)
  have hts : t.val = flat (fun i => (s i : ℂ)) := htv.trans (flat_eq (fun i => (s i : ℂ))).symm
  obtain ⟨a,b,c,d,e⟩ := central.mp (norm_cent hg (central.mpr ht))
  let v : Fin 4 → ℂ := ![(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)]
  have eh : (g*t*g⁻¹).val = flat v := e.trans (flat_eq v).symm
  have ev : P k = (1/2 : ℂ) • (1 - t.val) := by
    rw [hts, ← flat_one, flat_sub, flat_smul, P]
    apply congrArg flat
    funext i; by_cases h : i = k <;> norm_num [h,s]
  let w : Fin 4 → ℂ := fun i => (1/2)*(1-v i)
  have ep : g.val * P k * g.valᴴ = flat w := by
    rw [ev, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, u_right g.property,
      ← conj_eq_val, eh, ← flat_one, flat_sub, flat_smul]
  have idem : flat w * flat w = flat w := calc
    _ = (g.val * P k) * (g.valᴴ * g.val) * P k * g.valᴴ := by rw [← ep]; simp only [Matrix.mul_assoc]
    _ = flat w := by rw [u_left g.property, mul_one, Matrix.mul_assoc g.val, p_idem, ep]
  have hww := flat_inj ((flat_mul w w).symm.trans idem)
  have tr : (flat w).trace = (P k).trace := by
    rw [← ep, trace_mul_comm, ← Matrix.mul_assoc, u_left g.property, one_mul]
  obtain ⟨j, hj, hj'⟩ := proj_ident w (fun i => congrFun hww i) k tr
  exact ⟨j, ep.trans hj, hj'⟩

noncomputable def shuffle (p q : Bool) : M Index :=
  let x : M Half := fromBlocks (if p then 0 else 1) 0 0 (if q then 0 else 1)
  let y : M Half := fromBlocks (if p then 1 else 0) 0 0 (if q then 1 else 0)
  fromBlocks x y y x
lemma sh_id : shuffle false false = 1 := by simp [shuffle, fromBlocks_one]
lemma sh_swap : shuffle true true = swapBlocks := by simp [shuffle, swapBlocks, fromBlocks_one]
lemma sh_sq (p q : Bool) : shuffle p q * shuffle p q = 1 := by
  cases p <;> cases q <;> simp [shuffle, fromBlocks_multiply, fromBlocks_one, fromBlocks_add]
lemma sh_adj (p q : Bool) : (shuffle p q)ᴴ = shuffle p q := by
  cases p <;> cases q <;> simp [shuffle, fromBlocks_conjTranspose]
lemma sh_unit (p q : Bool) : U (shuffle p q) :=
  mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, sh_adj, sh_sq])
lemma sh_move (p q : Bool) (a c : M Six) (b d : M (Fin 2)) :
    shuffle p q * F a b c d = F (if p then c else a) (if q then d else b)
    (if p then a else c) (if q then b else d) * shuffle p q := by
  cases p <;> cases q <;> simp [shuffle, blockDiagFour, fromBlocks_multiply]
def perm (p q : Bool) : Fin 4 → Fin 4 := ![if p then 2 else 0, if q then 3 else 1, if p then 0 else 2, if q then 1 else 3]
lemma perm_sq : ∀ (p q : Bool) (i : Fin 4), perm p q (perm p q i) = i := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma perm_type : ∀ (f : Fin 4 → Fin 4), Function.Injective f → (∀ i, (f i).val % 2 = i.val % 2) →
    ∃ p q : Bool, ∀ i, f i = perm p q i := by decide
lemma sh_flat (p q : Bool) (v : Fin 4 → ℂ) : shuffle p q * flat v = flat (v ∘ perm p q) * shuffle p q := by
  rw [flat_eq v, sh_move, flat_eq (v ∘ perm p q)]
  cases p <;> cases q <;> rfl
lemma sh_proj (p q : Bool) (k : Fin 4) : shuffle p q * P k = P (perm p q k) * shuffle p q := by
  rw [P, sh_flat, P]
  congr 2
  funext i
  have h : perm p q i = k ↔ i = perm p q k := by
    constructor <;> intro e <;> simpa only [perm_sq] using congrArg (perm p q) e
  simp only [Function.comp_apply, h]
lemma perm_shape {g : U16} (hg : g ∈ N) : ∃ (p q : Bool), ∃ a b c d, g.val * shuffle p q = F a b c d := by
  choose f hf ht using conj_proj hg
  have hinj : Function.Injective f := by
    intro i j h
    have e := (hf i).trans ((congrArg P h).trans (hf j).symm)
    have e' := congrArg (fun X => g.valᴴ * X * g.val) e
    apply p_inj
    simp only [← Matrix.mul_assoc, u_left g.property, one_mul] at e'
    simpa only [Matrix.mul_assoc, u_left g.property, mul_one] using e'
  obtain ⟨p,q,hp⟩ := perm_type f hinj ht
  have hs (k : Fin 4) : g.val * P k = P (perm p q k) * g.val := by
    have ee := congrArg (· * g.val) (hf k)
    simpa only [hp, Matrix.mul_assoc, u_left g.property, mul_one] using ee
  have hc (k : Fin 4) : (g.val * shuffle p q) * P k = P k * (g.val * shuffle p q) := by
    rw [Matrix.mul_assoc, sh_proj, ← Matrix.mul_assoc, hs, perm_sq, Matrix.mul_assoc]
  obtain ⟨a,b,c,d,he⟩ := block_form (g.val * shuffle p q) (fun i j h =>
    compare_diag (hc (label j)) (i := i) (j := j) (by change (if label i = label j then (1 : ℂ) else 0) ≠ (if label j = label j then 1 else 0); simp [h]))
  exact ⟨p,q,a,b,c,d,he⟩

noncomputable def shU (p q : Bool) : U16 := ⟨shuffle p q, sh_unit p q⟩
lemma shU_sq (p q : Bool) : shU p q * shU p q = 1 := Subtype.ext (sh_sq p q)
lemma shU_inv (p q : Bool) : (shU p q)⁻¹ = shU p q := Subtype.ext (sh_adj p q)
lemma shU_id : shU false false = 1 := Subtype.ext sh_id
lemma shU_swap : (shU true true).val = swapBlocks := sh_swap
lemma shU_norm (p : Bool) : shU p p ∈ N := by
  cases p
  · rw [shU_id]; exact one_mem _
  · let s := shU true true
    have help : ∀ h : U16, h ∈ H → s*h*s⁻¹ ∈ H := by
      intro h hh
      obtain ⟨a,b,d,ha,hb,hd,h1,h2,he⟩ := in_h.mp hh
      have hbd : star d.det = b.det := by
        calc star d.det = (b.det*d.det)*star d.det := by rw [h2,one_mul]
             _ = b.det := by rw [mul_assoc,det_star_mul hd,mul_one]
      refine in_h.mpr ⟨C a,d,b,c_unit ha,hd,hb,?_,mul_comm d.det b.det ▸ h2,?_⟩
      · rw [c_det,h1,star_pow,hbd]
      · change shuffle true true * h.val * (shuffle true true)ᴴ = _
        rw [he, sh_adj, L, sh_move, Matrix.mul_assoc, sh_sq, mul_one]
        simp only [if_true, c_c, L]
    apply Subgroup.mem_set_normalizer_iff.mpr
    intro h
    change h ∈ H ↔ s*h*s⁻¹ ∈ H
    refine ⟨help h, fun hh => ?_⟩
    have hx := help _ hh
    have heq : s*(s*h*s⁻¹)*s⁻¹ = h := by
      dsimp only [s]
      rw [shU_inv]
      calc
        _ = (shU true true * shU true true) * h * (shU true true * shU true true) := by group
        _ = _ := by rw [shU_sq,one_mul,mul_one]
    exact heq ▸ hx
lemma det_L (a : M (Fin 3)) (b d : M (Fin 2)) (h1 : a.det = d.det ^ 2) (h2 : b.det*d.det = 1) : (K a b).det = d.det := by
  simp only [det_kronecker, Fintype.card_fin, h1]
  have hh := congrArg (· ^ (3 : ℕ)) h2
  simp only [mul_pow, one_pow] at hh
  linear_combination d.det * hh
lemma rho_dets : ((vρ 0 • (1 : M Six)).det = W ρ 6) ∧ ((vρ 1 • (1 : M (Fin 2))).det = W ρ (-6)) ∧
    ((vρ 2 • (1 : M Six)).det = W ρ (-6)) ∧ ((vρ 3 • (1 : M (Fin 2))).det = W ρ 6) := by
  simp only [det_smul,Fintype.card_prod,Fintype.card_fin,det_one,mul_one]
  change (ρ : ℂ)^6 = W ρ 6 ∧ W ρ (-3)^2 = W ρ (-6) ∧ W ρ (-1)^6 = W ρ (-6) ∧ W ρ 3^2 = W ρ 6
  rw [← wone ρ]
  exact ⟨weights_pow ρ 1 6,weights_pow ρ (-3) 2,weights_pow ρ (-1) 6,weights_pow ρ 3 2⟩
lemma aligned {g : U16} (hg : g ∈ N) {p q : Bool} {a c : M Six} {b d : M (Fin 2)}
    (e : g.val * shuffle p q = F a b c d) : p = q := by
  obtain ⟨gρ,hmρ,heρ⟩ := h_rho
  rw [flat_eq] at heρ
  obtain ⟨x,y,z,_,_,_,h1,h2,ex⟩ := in_h.mp (conj_in hg hmρ)
  have hg' : g.val = F a b c d * shuffle p q := by
    simpa only [Matrix.mul_assoc,sh_sq,mul_one] using congrArg (· * shuffle p q) e
  have u : U (F a b c d) := e ▸ mul_mem g.property (sh_unit p q)
  obtain ⟨ua,_,_,ud⟩ := f_unit.mp u
  have eq : g.val*gρ.val = L x y z*g.val := by
    rw [conj_eq_val] at ex
    simpa only [Matrix.mul_assoc,u_left g.property,mul_one] using congrArg (· * g.val) ex
  have ee : F a b c d * F (if p then vρ 2 • 1 else vρ 0 • 1) (if q then vρ 3 • 1 else vρ 1 • 1)
      (if p then vρ 0 • 1 else vρ 2 • 1) (if q then vρ 1 • 1 else vρ 3 • 1) = L x y z * F a b c d := by
    rw [hg',heρ,Matrix.mul_assoc,sh_move] at eq
    simpa only [Matrix.mul_assoc,sh_sq,mul_one] using congrArg (· * shuffle p q) eq
  have e' := f_eq.mp (by simpa only [L,f_mul] using ee)
  have hA := congrArg det e'.1
  have hD := congrArg det e'.2.2.2
  simp only [det_mul,det_L x y z h1 h2,mul_comm z.det] at hA hD
  have eu := mul_left_cancel₀ (det_nz ua) hA
  have ev := mul_left_cancel₀ (det_nz ud) hD
  obtain ⟨e0,e1,e2,e3⟩ := rho_dets
  cases p <;> cases q <;> simp only [Bool.false_eq_true, if_false, if_true, e0,e1,e2,e3] at eu ev ⊢
  · exact (rho_det_ne (eu.trans ev.symm)).elim
  · exact (rho_det_ne (ev.trans eu.symm)).elim

lemma right_factor (a : M Six) (b : M (Fin 2)) (ua : U a) (ub : U b)
    (he : ∀ B : SU 2, a*K 1 (V B)*aᴴ = K 1 (b*V B*bᴴ)) : ∃ x : M (Fin 3), U x ∧ a = K x b := by
  obtain ⟨x,hx⟩ := tensor_comm (K 1 bᴴ * a) fun B => by
    have hbb : bᴴ * (b * V B * bᴴ) = V B * bᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u_left ub, one_mul]
    calc
      _ = K 1 bᴴ * (a*K 1 (V B)*aᴴ) * a := by simp only [Matrix.mul_assoc,u_left ua,mul_one]
      _ = _ := by rw [he B, k_mul, one_mul, hbb, ← Matrix.mul_assoc, k_mul, one_mul]
  have e : a = K x b := by
    have h := congrArg (K (1 : M (Fin 3)) b * ·) hx
    simpa only [← Matrix.mul_assoc,k_mul,one_mul,mul_one,u_right ub,k_one] using h
  refine ⟨x, mem_unitaryGroup_iff.mpr ?_, e⟩
  rw [star_eq_conjTranspose]
  apply pure_left (n := Fin 2)
  simpa only [e, conjTranspose_kronecker,k_mul,u_right ub,k_one] using u_right ua
lemma norm_diag_factors {g : U16} (hg : g ∈ N) {a c : M Six} {b d : M (Fin 2)} (eg : g.val = F a b c d) :
    ∃ x : M (Fin 3), ∃ s : Circle, U x ∧ a = K x b ∧ c = K ((s : ℂ) • C x) d := by
  obtain ⟨ua,ub,uc,ud⟩ := f_unit.mp (eg ▸ g.property)
  have ht (A : SU 3) (B D : SU 2) : ∃ (x : M (Fin 3)) (y z : M (Fin 2)),
      a*K (V A) (V B)*aᴴ = K x y ∧ b*V B*bᴴ = y ∧
      c*K (C (V A)) (V D)*cᴴ = K (C x) z ∧ d*V D*dᴴ = z := by
    obtain ⟨h,hh,eh⟩ := test A B D
    obtain ⟨x,y,z,_,_,_,_,_,ex⟩ := in_h.mp (conj_in hg hh)
    exact ⟨x,y,z,f_eq.mp (by simpa only [conj_eq_val,eg,eh,L,f_adj,f_mul] using ex)⟩
  obtain ⟨x,ux,hx⟩ := right_factor a b ua ub fun B => by
    obtain ⟨x,y,z,h1,h2,h3,h4⟩ := ht (sone 3) B (sone 2)
    have ez : z = 1 := by simpa only [vsone,mul_one,u_right ud] using h4.symm
    have ec : C x = 1 := pure_left (n := Fin 2) (by simpa only [vsone,c_one,k_one,mul_one,u_right uc,ez] using h3.symm)
    have ex : x = 1 := by simpa only [c_c,c_one] using congrArg C ec
    simpa only [vsone,ex,← h2] using h1
  obtain ⟨y,uy,hy⟩ := right_factor c d uc ud fun D => by
    obtain ⟨x,y,z,h1,h2,h3,h4⟩ := ht (sone 3) (sone 2) D
    have ey : y = 1 := by simpa only [vsone,mul_one,u_right ub] using h2.symm
    have ex : x = 1 := pure_left (n := Fin 2) (by simpa only [vsone,k_one,mul_one,u_right ua,ey] using h1.symm)
    simpa only [vsone,ex,c_one,← h4] using h3
  have same (A : SU 3) : y * C (V A) * yᴴ = C (x * V A * xᴴ) := by
    obtain ⟨w,j,k,h1,h2,h3,h4⟩ := ht A (sone 2) (sone 2)
    have ex : x * V A * xᴴ = w := pure_left (n := Fin 2) (by
      simpa only [hx,vsone,conjTranspose_kronecker,k_mul,mul_one,u_right ub] using (show _ = K w j from h1).trans (by rw [← h2,vsone,mul_one,u_right ub]))
    apply Eq.trans _ (congrArg C ex).symm
    apply pure_left (n := Fin 2)
    simpa only [hy,vsone,conjTranspose_kronecker,k_mul,mul_one,u_right ud] using (show _ = K (C w) k from h3).trans (by rw [← h4,vsone,mul_one,u_right ud])
  obtain ⟨s,hs⟩ := su_comm_scalar ((C x)ᴴ * y) fun A => by
    have eqA : y*V A*yᴴ = C x * V A * (C x)ᴴ := by simpa only [vsbar,c_c,c_mul,c_adj] using same (sbar A)
    calc
      _ = (C x)ᴴ*(y*V A*yᴴ)*y := by simp only [Matrix.mul_assoc,u_left uy,mul_one]
      _ = _ := by rw [eqA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u_left (c_unit ux), one_mul, Matrix.mul_assoc]
  have us : U (s • (1 : M (Fin 3))) := hs ▸ mul_mem (u_adj (c_unit ux)) uy
  obtain ⟨r,hr⟩ := scalar_circle s us
  refine ⟨x,r,ux,hx,?_⟩
  have e : y = (r : ℂ) • C x := by
    have h := congrArg (C x * ·) hs
    simpa only [hr,← Matrix.mul_assoc,u_right (c_unit ux),one_mul,mul_smul_comm,mul_one] using h
  rw [hy,e]
lemma norm_diag {g : U16} (hg : g ∈ N) {a c : M Six} {b d : M (Fin 2)} (eg : g.val = F a b c d) :
    ∃ h : U16, h ∈ H ∧ ∃ t : U16, t ∈ T ∧ g = h*t := by
  obtain ⟨x,s,ux,hx,hy⟩ := norm_diag_factors hg eg
  obtain ⟨_,ub,_,ud⟩ := f_unit.mp (eg ▸ g.property)
  obtain ⟨A,p,eA⟩ := split_unit (by decide) x ux
  obtain ⟨B,q,eB⟩ := split_unit (by decide) b ub
  obtain ⟨D,r,eD⟩ := split_unit (by decide) d ud
  obtain ⟨h,hm,eh⟩ := test A B D
  obtain ⟨t,tm,et⟩ := make_t (p*q) q (s*p⁻¹*r) r
  refine ⟨h,hm,t,tm,Subtype.ext ?_⟩
  change g.val = h.val*t.val
  rw [eg,hx,hy,eA,eB,eD,c_smul,smul_smul,circ_star,k_smul,k_smul,eh,et]
  simp [L,Circle.coe_mul]
lemma normal {g : U16} : g ∈ N ↔ ∃ h : U16, h ∈ H ∧ ∃ t : U16, t ∈ T ∧
    (g = h*t ∨ g.val = (h*t).val * swapBlocks) := by
  constructor
  · intro hg
    obtain ⟨p,q,a,b,c,d,he⟩ := perm_shape hg
    have hp := aligned hg he
    subst q
    have hm : g * shU p p ∈ N := mul_mem hg (shU_norm p)
    obtain ⟨h,hh,t,ht,ee⟩ := norm_diag hm he
    have hres : g = (h*t)*shU p p := by
      rw [← ee, mul_assoc, shU_sq, mul_one]
    refine ⟨h,hh,t,ht,?_⟩
    cases p
    · exact Or.inl (by simpa only [shU_id,mul_one] using hres)
    · exact Or.inr (by rw [hres]; change _ * (shU true true).val = _; rw [shU_swap])
  · rintro ⟨h,hh,t,ht,e|e⟩
    · rw [e]
      exact mul_mem (HH.le_normalizer hh) (commute_norm (central.mpr ht))
    · have eq : g = (h*t)*shU true true := Subtype.ext (e.trans (by rw [← shU_swap]; rfl))
      rw [eq]
      exact mul_mem (mul_mem (HH.le_normalizer hh) (commute_norm (central.mpr ht))) (shU_norm true)
end OMA.M384694

theorem OMA.solution : type_of% @OMA.S_mo_384694.main := by
  constructor
  · ext g; exact OMA.M384694.central
  · ext g; exact OMA.M384694.normal