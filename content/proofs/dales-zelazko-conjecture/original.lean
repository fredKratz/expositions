import OMAStatements.S_dales_zelazko_conjecture
import Mathlib

/-!
# Depth-0 Disproof of the Dales-Zelazko Conjecture

Joint formalization by OpenAI Astra and Gemini 4 Neon.

Constructs an explicit infinite-dimensional unital complex Banach algebra
`WeightedAlg dzData : Type` (in `Type 0`) whose unique maximal proper left ideal is the
algebraically 2-generated augmentation ideal `augIdeal dzData`, refuting the
Dales-Zelazko Conjecture (`OMA.S_dales_zelazko_conjecture.main`).
-/

namespace DalesZelazko.Counterexample

open scoped BigOperators InnerProductSpace
noncomputable section

/-! ### Section 1: Concrete Binary Tensor Hilbert Spaces (`d = 2`, `Type 0`) -/

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Word n)

/-- Isometric linear equivalence casting `Vec m` to `Vec n` along `h : m = n`. -/
def vecCast {m n : ℕ} (h : m = n) : Vec m ≃ₗᵢ[ℂ] Vec n := by
  subst h
  exact LinearIsometryEquiv.refl ℂ (Vec m)

@[simp]
lemma vecCast_rfl {n : ℕ} (x : Vec n) : vecCast rfl x = x := rfl

lemma inner_vecCast {m n : ℕ} (h : m = n) (x y : Vec m) :
    inner ℂ (vecCast h x) (vecCast h y) = inner ℂ x y := by
  subst h; rfl

lemma norm_vecCast {m n : ℕ} (h : m = n) (x : Vec m) :
    ‖vecCast h x‖ = ‖x‖ := by
  subst h; rfl

lemma vecCast_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) (x : Vec m) :
    vecCast h₂ (vecCast h₁ x) = vecCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma vecCast_symm_apply {m n : ℕ} (h : m = n) (y : Vec n) :
    (vecCast h).symm y = vecCast h.symm y := by
  subst h; rfl

lemma vecCast_apply_ofLp {m n : ℕ} (h : m = n) (x : Vec m) (w : Word n) :
    (vecCast h x).ofLp w = x.ofLp (fun i => w (Fin.cast h i)) := by
  subst h; rfl

lemma finrank_vec (n : ℕ) : Module.finrank ℂ (Vec n) = 2 ^ n := by
  rw [(EuclideanSpace.equiv (Word n) ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]
  simp

/-- Split a word of length `m + n` into prefix of length `m` and suffix of length `n`. -/
def splitWord {m n : ℕ} (w : Word (m + n)) : Word m × Word n :=
  (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))

/-- Concatenate a word of length `m` with a word of length `n`. -/
def appendWord {m n : ℕ} (u : Word m) (v : Word n) : Word (m + n) :=
  Fin.append u v

lemma appendWord_eq_dite {m n : ℕ} (u : Word m) (v : Word n) (k : Fin (m + n)) :
    appendWord u v k = if h : k.1 < m then u ⟨k.1, h⟩ else v ⟨k.1 - m, by have := k.isLt; omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [appendWord, i.isLt]
  · simp [appendWord]

lemma splitWord_appendWord {m n : ℕ} (u : Word m) (v : Word n) :
    splitWord (appendWord u v) = (u, v) := by
  ext i <;> simp [splitWord, appendWord]

lemma appendWord_splitWord {m n : ℕ} (w : Word (m + n)) :
    appendWord (splitWord w).1 (splitWord w).2 = w := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [splitWord, appendWord]

/-- Equivalence between `Word (m + n)` and `Word m × Word n`. -/
def wordSplitEquiv (m n : ℕ) : Word (m + n) ≃ Word m × Word n where
  toFun := splitWord
  invFun p := appendWord p.1 p.2
  left_inv := appendWord_splitWord
  right_inv p := splitWord_appendWord p.1 p.2

/-- Binary tensor product `u ⊗ v : Vec (m + n)` for `u : Vec m`, `v : Vec n`. -/
def tprod {m n : ℕ} (u : Vec m) (v : Vec n) : Vec (m + n) :=
  WithLp.toLp 2 (fun w => u.ofLp (splitWord w).1 * v.ofLp (splitWord w).2)

@[simp]
lemma tprod_apply {m n : ℕ} (u : Vec m) (v : Vec n) (w : Word (m + n)) :
    (tprod u v).ofLp w = u.ofLp (splitWord w).1 * v.ofLp (splitWord w).2 := rfl

lemma tprod_add_left {m n : ℕ} (u₁ u₂ : Vec m) (v : Vec n) :
    tprod (u₁ + u₂) v = tprod u₁ v + tprod u₂ v := by
  ext w; simp [add_mul]

lemma tprod_add_right {m n : ℕ} (u : Vec m) (v₁ v₂ : Vec n) :
    tprod u (v₁ + v₂) = tprod u v₁ + tprod u v₂ := by
  ext w; simp [mul_add]

lemma tprod_smul_left {m n : ℕ} (c : ℂ) (u : Vec m) (v : Vec n) :
    tprod (c • u) v = c • tprod u v := by
  ext w; simp [mul_assoc]

lemma tprod_smul_right {m n : ℕ} (c : ℂ) (u : Vec m) (v : Vec n) :
    tprod u (c • v) = c • tprod u v := by
  ext w; simp; ring

lemma inner_tprod {m n : ℕ} (u₁ u₂ : Vec m) (v₁ v₂ : Vec n) :
    inner ℂ (tprod u₁ v₁) (tprod u₂ v₂) = inner ℂ u₁ u₂ * inner ℂ v₁ v₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  have h1 : (∑ w : Word (m + n), inner ℂ ((tprod u₁ v₁).ofLp w) ((tprod u₂ v₂).ofLp w)) =
      ∑ p : Word m × Word n,
        inner ℂ (u₁.ofLp p.1) (u₂.ofLp p.1) * inner ℂ (v₁.ofLp p.2) (v₂.ofLp p.2) := by
    refine Fintype.sum_equiv (wordSplitEquiv m n) _ _ fun w => ?_
    simp [wordSplitEquiv, RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]
  rw [h1, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma norm_tprod {m n : ℕ} (u : Vec m) (v : Vec n) :
    ‖tprod u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖tprod u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have hre : ∀ {k₀ : ℕ} (z : Vec k₀), ‖z‖ ^ 2 = (inner ℂ z z).re := fun z => by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hre (tprod u v), inner_tprod]
    have hu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      push_cast
      rfl
    have hv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      push_cast
      rfl
    rw [hu, hv, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  exact (sq_eq_sq₀ (norm_nonneg (tprod u v)) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hsq

/-- Tensor span `U ⊗ W` inside `Vec (m + n)`. -/
def tprodSpan {m n : ℕ} (U : Submodule ℂ (Vec m)) (W : Submodule ℂ (Vec n)) :
    Submodule ℂ (Vec (m + n)) :=
  Submodule.span ℂ { z | ∃ u ∈ U, ∃ v ∈ W, z = tprod u v }

lemma tprod_mem_tprodSpan {m n : ℕ} {U : Submodule ℂ (Vec m)} {W : Submodule ℂ (Vec n)}
    {u : Vec m} {v : Vec n} (hu : u ∈ U) (hv : v ∈ W) :
    tprod u v ∈ tprodSpan U W :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

lemma tprodSpan_mono {m n : ℕ} {U₁ U₂ : Submodule ℂ (Vec m)} {W₁ W₂ : Submodule ℂ (Vec n)}
    (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂) : tprodSpan U₁ W₁ ≤ tprodSpan U₂ W₂ := by
  rw [tprodSpan, Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact tprod_mem_tprodSpan (hU hu) (hW hv)

lemma finrank_tprodSpan_le {m n : ℕ} (U : Submodule ℂ (Vec m)) (W : Submodule ℂ (Vec n)) :
    Module.finrank ℂ (tprodSpan U W) ≤ Module.finrank ℂ U * Module.finrank ℂ W := by
  let bU := stdOrthonormalBasis ℂ U
  let bW := stdOrthonormalBasis ℂ W
  let Φ : Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ W) → Vec (m + n) :=
    fun p => tprod (bU p.1 : Vec m) (bW p.2 : Vec n)
  have hle : tprodSpan U W ≤ Submodule.span ℂ (Set.range Φ) := by
    rw [tprodSpan, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu_exp : u = ∑ i, inner ℂ (bU i) ⟨u, hu⟩ • (bU i : Vec m) := by
      have h := congrArg Subtype.val (bU.sum_repr' ⟨u, hu⟩)
      simpa using h.symm
    have hv_exp : v = ∑ j, inner ℂ (bW j) ⟨v, hv⟩ • (bW j : Vec n) := by
      have h := congrArg Subtype.val (bW.sum_repr' ⟨v, hv⟩)
      simpa using h.symm
    have hprod : tprod u v = ∑ i, ∑ j,
        (inner ℂ (bU i) ⟨u, hu⟩ * inner ℂ (bW j) ⟨v, hv⟩) • Φ (i, j) := by
      conv_lhs => rw [hu_exp, hv_exp]
      have hL : ∀ (s : Finset (Fin (Module.finrank ℂ U))) (f : Fin (Module.finrank ℂ U) → Vec m)
          (w : Vec n), tprod (∑ i ∈ s, f i) w = ∑ i ∈ s, tprod (f i) w := by
        intro s f w
        induction s using Finset.induction with
        | empty => ext; simp
        | insert a s ha ih => rw [Finset.sum_insert ha, tprod_add_left, ih, Finset.sum_insert ha]
      have hR : ∀ (s : Finset (Fin (Module.finrank ℂ W))) (u₀ : Vec m)
          (g : Fin (Module.finrank ℂ W) → Vec n), tprod u₀ (∑ j ∈ s, g j) = ∑ j ∈ s, tprod u₀ (g j) := by
        intro s u₀ g
        induction s using Finset.induction with
        | empty => ext; simp
        | insert a s ha ih => rw [Finset.sum_insert ha, tprod_add_right, ih, Finset.sum_insert ha]
      rw [hL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tprod_smul_left, hR, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tprod_smul_right, smul_smul]
    rw [hprod]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  calc
    Module.finrank ℂ (tprodSpan U W)
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range Φ)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ W)) := by
      have hc := finrank_span_le_card (R := ℂ) (Set.range Φ)
      rw [Set.toFinset_range] at hc
      exact hc.trans (Finset.card_image_le)
    _ = Module.finrank ℂ U * Module.finrank ℂ W := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Equivalence between `Word (k * L)` and `Fin k → Word L` using `finProdFinEquiv`. -/
def wordBlockEquiv (k L : ℕ) : Word (k * L) ≃ (Fin k → Word L) where
  toFun w i j := w (finProdFinEquiv (i, j))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv w := funext fun idx => congrArg w (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := by
    ext i j
    simp [finProdFinEquiv.symm_apply_apply]

/-- Multi-block tensor product `⨂_{i : Fin k} u i` in `Vec (k * L)`. -/
def tprodFin {L : ℕ} (k : ℕ) (u : Fin k → Vec L) : Vec (k * L) :=
  WithLp.toLp 2 (fun w => ∏ i : Fin k, (u i).ofLp (wordBlockEquiv k L w i))

@[simp]
lemma tprodFin_apply {L : ℕ} (k : ℕ) (u : Fin k → Vec L) (w : Word (k * L)) :
    (tprodFin k u).ofLp w = ∏ i : Fin k, (u i).ofLp (wordBlockEquiv k L w i) := rfl

private lemma ofLp_sum {ι : Type*} [Fintype ι] {N : ℕ} (g : ι → Vec N) (w : Word N) :
    (∑ i : ι, g i).ofLp w = ∑ i : ι, (g i).ofLp w := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma tprodFin_sum_linear {L k : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin k → ι → ℂ) (b : ι → Vec L) :
    tprodFin k (fun i => ∑ j : ι, c i j • b j) =
      ∑ f : Fin k → ι, (∏ i : Fin k, c i (f i)) • tprodFin k (fun i => b (f i)) := by
  ext w
  rw [tprodFin_apply, ofLp_sum]
  have hL : ∀ i : Fin k, (∑ j : ι, c i j • b j).ofLp (wordBlockEquiv k L w i) =
      ∑ j : ι, c i j * (b j).ofLp (wordBlockEquiv k L w i) := fun i => by
    rw [ofLp_sum]
    rfl
  simp_rw [hL, Fintype.prod_sum, Finset.prod_mul_distrib]
  rfl

lemma inner_tprodFin {L k : ℕ} (u v : Fin k → Vec L) :
    inner ℂ (tprodFin k u) (tprodFin k v) = ∏ i : Fin k, inner ℂ (u i) (v i) := by
  rw [PiLp.inner_apply]
  have h1 : (∑ w : Word (k * L), inner ℂ ((tprodFin k u).ofLp w) ((tprodFin k v).ofLp w)) =
      ∑ f : Fin k → Word L, ∏ i : Fin k, inner ℂ ((u i).ofLp (f i)) ((v i).ofLp (f i)) := by
    refine Fintype.sum_equiv (wordBlockEquiv k L) _ _ fun w => ?_
    simp [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  rw [h1]
  have h2 : (∏ i : Fin k, inner ℂ (u i) (v i)) =
      ∏ i : Fin k, ∑ x : Word L, inner ℂ ((u i).ofLp x) ((v i).ofLp x) := by
    refine Finset.prod_congr rfl fun i _ => PiLp.inner_apply _ _
  rw [h2, Fintype.prod_sum]

/-- The `r`-fold tensor power subspace `E^{⊗ r} ⊆ Vec (r * L)`. -/
def packetSpace {L : ℕ} (E : Submodule ℂ (Vec L)) (r : ℕ) : Submodule ℂ (Vec (r * L)) :=
  Submodule.span ℂ { z | ∃ u : Fin r → E, z = tprodFin r (fun i => (u i : Vec L)) }

lemma tprodFin_mem_packetSpace {L : ℕ} {E : Submodule ℂ (Vec L)} {r : ℕ}
    (u : Fin r → Vec L) (hu : ∀ i, u i ∈ E) :
    tprodFin r u ∈ packetSpace E r :=
  Submodule.subset_span ⟨fun i => ⟨u i, hu i⟩, rfl⟩

lemma finrank_packetSpace_eq {L : ℕ} (E : Submodule ℂ (Vec L)) (r : ℕ) :
    Module.finrank ℂ (packetSpace E r) = (Module.finrank ℂ E) ^ r := by
  let d := Module.finrank ℂ E
  let b := stdOrthonormalBasis ℂ E
  let Φ : (Fin r → Fin d) → Vec (r * L) := fun f => tprodFin r (fun i => (b (f i) : Vec L))
  have hmem : ∀ f : Fin r → Fin d, Φ f ∈ packetSpace E r := fun f =>
    tprodFin_mem_packetSpace _ fun i => (b (f i)).2
  have hspan : packetSpace E r = Submodule.span ℂ (Set.range Φ) := by
    refine le_antisymm ?_ ?_
    · rw [packetSpace, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      have hu_exp : ∀ i : Fin r, (u i : Vec L) =
          ∑ j : Fin d, inner ℂ (b j) (u i) • (b j : Vec L) := fun i => by
        have h := congrArg Subtype.val (b.sum_repr' (u i))
        simpa using h.symm
      have hu_eq : (fun i : Fin r => (u i : Vec L)) =
          fun i => ∑ j : Fin d, inner ℂ (b j) (u i) • (b j : Vec L) := funext hu_exp
      have hEq : tprodFin r (fun i => (u i : Vec L)) =
          ∑ f : Fin r → Fin d, (∏ i : Fin r, inner ℂ (b (f i)) (u i)) • Φ f := by
        rw [hu_eq, tprodFin_sum_linear]
      rw [hEq]
      refine Submodule.sum_mem _ fun f _ => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      exact hmem f
  have hortho : Orthonormal ℂ Φ := by
    rw [orthonormal_iff_ite]
    intro f₁ f₂
    rw [inner_tprodFin]
    by_cases heq : f₁ = f₂
    · subst heq
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i _ => ?_
      have hnorm : ‖(b (f₁ i) : Vec L)‖ = 1 := b.orthonormal.1 (f₁ i)
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      norm_num
    · simp only [heq, ↓reduceIte]
      have hne : ∃ i₀ : Fin r, f₁ i₀ ≠ f₂ i₀ := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact b.orthonormal.inner_eq_zero hi₀
  let Φ_sub : (Fin r → Fin d) → packetSpace E r := fun f => ⟨Φ f, hmem f⟩
  have hortho_sub : Orthonormal ℂ Φ_sub := by
    rw [orthonormal_iff_ite]
    intro f₁ f₂
    exact orthonormal_iff_ite.mp hortho f₁ f₂
  have hli : LinearIndependent ℂ Φ_sub := hortho_sub.linearIndependent
  have hle₁ : d ^ r ≤ Module.finrank ℂ (packetSpace E r) := by
    have hc := hli.fintype_card_le_finrank
    simpa [Fintype.card_fun, Fintype.card_fin] using hc
  have hle₂ : Module.finrank ℂ (packetSpace E r) ≤ d ^ r := by
    rw [hspan]
    have hc := finrank_span_le_card (R := ℂ) (Set.range Φ)
    rw [Set.toFinset_range] at hc
    have hcard : (Finset.image Φ Finset.univ).card ≤ d ^ r := by
      refine (Finset.card_image_le).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hc.trans hcard
  exact le_antisymm hle₂ hle₁

lemma finrank_packetSpace_le {L : ℕ} (E : Submodule ℂ (Vec L)) (r : ℕ) :
    Module.finrank ℂ (packetSpace E r) ≤ (Module.finrank ℂ E) ^ r :=
  (finrank_packetSpace_eq E r).le

/-- Alternating `k`-fold product `⋀^k` inside `Vec (k * B)`. -/
def altProd {B : ℕ} (k : ℕ) (u : Fin k → Vec B) : Vec (k * B) :=
  ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) • tprodFin k (fun i => u (σ i))

/-- Exterior subspace `⋀^k F ⊆ Vec (k * B)`. -/
def extSpace {B : ℕ} (F : Submodule ℂ (Vec B)) (k : ℕ) : Submodule ℂ (Vec (k * B)) :=
  Submodule.span ℂ { z | ∃ u : Fin k → F, z = altProd k (fun i => (u i : Vec B)) }

lemma extSpace_le_packetSpace {B : ℕ} (F : Submodule ℂ (Vec B)) (k : ℕ) :
    extSpace F k ≤ packetSpace F k := by
  rw [extSpace, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  dsimp [altProd]
  refine Submodule.sum_mem _ fun σ _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact tprodFin_mem_packetSpace _ fun i => (u (σ i)).2

/-- If `2 ≤ k < Module.finrank ℂ F`, then `2 ≤ Module.finrank ℂ (extSpace F k)`. -/
theorem two_le_finrank_extSpace {B : ℕ} (F : Submodule ℂ (Vec B)) {k : ℕ}
    (hk2 : 2 ≤ k) (hkF : k < Module.finrank ℂ F) :
    2 ≤ Module.finrank ℂ (extSpace F k) := by
  let N := Module.finrank ℂ F
  let b := stdOrthonormalBasis ℂ F
  let s₀ : Fin k → Fin N := fun i => ⟨i.1, i.isLt.trans hkF⟩
  let s₁ : Fin k → Fin N := fun i =>
    if h : i.1 + 1 < k then ⟨i.1, (Nat.lt_trans (Nat.lt_succ_self _) h).trans hkF⟩
    else ⟨k, hkF⟩
  have hs₀_inj : Function.Injective s₀ := fun i₁ i₂ h => by
    have hv := congrArg Fin.val h
    dsimp [s₀] at hv
    exact Fin.ext hv
  have hs₁_inj : Function.Injective s₁ := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    simp only [s₁] at hv
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    split_ifs at hv with h₁ h₂ <;> dsimp at hv
    · exact Fin.ext hv
    · omega
    · omega
    · exact Fin.ext (by omega)
  let v₀ : Vec (k * B) := altProd k (fun i => (b (s₀ i) : Vec B))
  let v₁ : Vec (k * B) := altProd k (fun i => (b (s₁ i) : Vec B))
  have hv₀_mem : v₀ ∈ extSpace F k := Submodule.subset_span ⟨fun i => b (s₀ i), rfl⟩
  have hv₁_mem : v₁ ∈ extSpace F k := Submodule.subset_span ⟨fun i => b (s₁ i), rfl⟩
  have hnorm_sq : ∀ (s : Fin k → Fin N), Function.Injective s →
      inner ℂ (altProd k (fun i => (b (s i) : Vec B)))
        (altProd k (fun i => (b (s i) : Vec B))) = ((k.factorial : ℕ) : ℂ) := by
    intro s hs_inj
    dsimp [altProd]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tprodFin]
    have hdiag : ∀ σ τ : Equiv.Perm (Fin k),
        (∏ i : Fin k, inner ℂ (b (s (σ i)) : Vec B) (b (s (τ i)) : Vec B)) =
          if σ = τ then (1 : ℂ) else 0 := by
      intro σ τ
      by_cases hst : σ = τ
      · subst hst
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun i _ => ?_
        have hnorm : ‖(b (s (σ i)) : Vec B)‖ = 1 := b.orthonormal.1 (s (σ i))
        rw [inner_self_eq_norm_sq_to_K, hnorm]
        norm_num
      · simp only [hst, ↓reduceIte]
        have hne : ∃ i₀ : Fin k, σ i₀ ≠ τ i₀ := by
          by_contra hall
          push Not at hall
          exact hst (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        exact b.orthonormal.inner_eq_zero (fun h => hi₀ (hs_inj h))
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k),
          (starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin k, inner ℂ (b (s (σ i)) : Vec B) (b (s (τ i)) : Vec B))) = 1 := by
      intro σ
      have h2 : (∑ τ : Equiv.Perm (Fin k),
          (starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin k, inner ℂ (b (s (σ i)) : Vec B) (b (s (τ i)) : Vec B))) =
          ∑ τ : Equiv.Perm (Fin k), if σ = τ then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hdiag σ τ]
        by_cases hst : σ = τ
        · subst hst
          simp only [↓reduceIte, mul_one]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]
        · simp [hst]
      rw [h2, Finset.sum_ite_eq, if_pos (Finset.mem_univ σ)]
    calc
      (∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          (starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin k, inner ℂ (b (s (σ i)) : Vec B) (b (s (τ i)) : Vec B)))
          = ∑ _σ : Equiv.Perm (Fin k), (1 : ℂ) := Finset.sum_congr rfl fun σ _ => hterm σ
      _ = ((k.factorial : ℕ) : ℂ) := by simp [Fintype.card_perm, Fintype.card_fin]
  have horth : inner ℂ v₀ v₁ = 0 := by
    dsimp [v₀, v₁, altProd]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_tprodFin]
    let i₀ : Fin k := τ.symm ⟨k - 1, by omega⟩
    have hprod0 : (∏ i : Fin k, inner ℂ (b (s₀ (σ i)) : Vec B) (b (s₁ (τ i)) : Vec B)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hne : s₀ (σ i₀) ≠ s₁ (τ i₀) := by
        intro heq
        have hv := congrArg Fin.val heq
        have hτ : τ i₀ = ⟨k - 1, by omega⟩ := τ.apply_symm_apply _
        rw [hτ] at hv
        simp only [s₀, s₁] at hv
        have hlt_σ := (σ i₀).isLt
        split_ifs at hv with hlt <;> dsimp at hv
        · omega
        · omega
      exact b.orthonormal.inner_eq_zero hne
    rw [hprod0, mul_zero, mul_zero]
  have hv₀_sq : inner ℂ v₀ v₀ = ((k.factorial : ℕ) : ℂ) := hnorm_sq s₀ hs₀_inj
  have hv₁_sq : inner ℂ v₁ v₁ = ((k.factorial : ℕ) : ℂ) := hnorm_sq s₁ hs₁_inj
  have hv₀_ne : v₀ ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hv₀_sq
    have hne : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    exact hne hv₀_sq.symm
  have hv₁_ne : v₁ ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hv₁_sq
    have hne : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    exact hne hv₁_sq.symm
  let wPair : Fin 2 → extSpace F k := fun i => if i = 0 then ⟨v₀, hv₀_mem⟩ else ⟨v₁, hv₁_mem⟩
  have hli : LinearIndependent ℂ wPair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x : extSpace F k => inner ℂ (wPair i : Vec (k * B)) (x : Vec (k * B))) hc
    fin_cases i
    · have hsum : (inner ℂ v₀ (c 0 • v₀ + c 1 • v₁)) = 0 := by simpa [wPair] using h0
      rw [inner_add_right, inner_smul_right, inner_smul_right, hv₀_sq, horth,
        mul_zero, add_zero] at hsum
      have hne : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      exact (mul_eq_zero.mp hsum).resolve_right hne
    · have hsum : (inner ℂ v₁ (c 0 • v₀ + c 1 • v₁)) = 0 := by simpa [wPair] using h0
      have horth' : inner ℂ v₁ v₀ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth', hv₁_sq,
        mul_zero, zero_add] at hsum
      have hne : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      exact (mul_eq_zero.mp hsum).resolve_right hne
  simpa using hli.fintype_card_le_finrank

/-! ### Section 2: Window Slices & Stabilized Fibers -/

/-- Contract left `a` coords against `fL` and right `b` coords against `fR` on `x : Vec (a + n + b)`. -/
def slice {a n b : ℕ} (fL : Vec a) (fR : Vec b) (x : Vec (a + n + b)) : Vec n :=
  WithLp.toLp 2 fun w =>
    ∑ u : Word a, ∑ v : Word b,
      fL.ofLp u * x.ofLp (appendWord (appendWord u w) v) * fR.ofLp v

@[simp]
lemma slice_apply {a n b : ℕ} (fL : Vec a) (fR : Vec b) (x : Vec (a + n + b)) (w : Word n) :
    (slice fL fR x).ofLp w =
      ∑ u : Word a, ∑ v : Word b,
        fL.ofLp u * x.ofLp (appendWord (appendWord u w) v) * fR.ofLp v := rfl

lemma slice_add_x {a n b : ℕ} (fL : Vec a) (fR : Vec b) (x y : Vec (a + n + b)) :
    slice fL fR (x + y) = slice fL fR x + slice fL fR y := by
  ext w
  simp only [slice_apply, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma slice_smul_x {a n b : ℕ} (fL : Vec a) (fR : Vec b) (c : ℂ) (x : Vec (a + n + b)) :
    slice fL fR (c • x) = c • slice fL fR x := by
  ext w
  simp only [slice_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Window fiber `W_E(n) ⊆ Vec n`: span of all length-`n` contiguous window contractions of `E^{⊗ m}`. -/
def windowFiber {L : ℕ} (E : Submodule ℂ (Vec L)) (n : ℕ) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ
    { z | ∃ (m a b : ℕ) (h : m * L = a + n + b) (fL : Vec a) (fR : Vec b)
      (x : Vec (m * L)), x ∈ packetSpace E m ∧ z = slice fL fR (vecCast h x) }

private lemma packetSpace_mul_le {L c : ℕ} {E : Submodule ℂ (Vec L)}
    {E' : Submodule ℂ (Vec (c * L))} (hE' : E' ≤ packetSpace E c) (m : ℕ) :
    ∀ x' ∈ packetSpace E' m, vecCast (mul_assoc m c L).symm x' ∈ packetSpace E (m * c) := by
  intro x' hx'
  rw [packetSpace] at hx'
  refine Submodule.span_induction (p := fun y _ =>
      vecCast (mul_assoc m c L).symm y ∈ packetSpace E (m * c)) ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨u, rfl⟩
    have hu : ∀ i : Fin m, (u i : Vec (c * L)) ∈ packetSpace E c := fun i => hE' (u i).2
    have hsplit : ∀ (k : Fin m → Vec (c * L)),
        (∀ i, k i ∈ packetSpace E c) →
        vecCast (mul_assoc m c L).symm (tprodFin m k) ∈ packetSpace E (m * c) := by
      intro k hk
      let b := stdOrthonormalBasis ℂ (packetSpace E c)
      let D := Module.finrank ℂ (packetSpace E c)
      have hk_exp : ∀ i : Fin m, k i =
          ∑ j : Fin D, inner ℂ (b j) ⟨k i, hk i⟩ • (b j : Vec (c * L)) := fun i => by
        have h := congrArg Subtype.val (b.sum_repr' ⟨k i, hk i⟩)
        simpa using h.symm
      -- Expand `b j` in `tprodFin c (stdOrthonormalBasis ℂ E)`!
      let bE := stdOrthonormalBasis ℂ E
      let d := Module.finrank ℂ E
      have hb_span : ∀ j : Fin D, ∃ coeff : (Fin c → Fin d) → ℂ,
          (b j : Vec (c * L)) =
            ∑ g : Fin c → Fin d, coeff g • tprodFin c (fun t => (bE (g t) : Vec L)) := by
        intro j
        have hmem : (b j : Vec (c * L)) ∈ packetSpace E c := (b j).2
        have hE_basis : ∀ w : E, (w : Vec L) = ∑ t : Fin d, inner ℂ (bE t) w • (bE t : Vec L) :=
          fun w => by
            have h := congrArg Subtype.val (bE.sum_repr' w)
            simpa using h.symm
        have hsub : packetSpace E c ≤
            Submodule.span ℂ (Set.range (fun g : Fin c → Fin d =>
              tprodFin c (fun t => (bE (g t) : Vec L)))) := by
          rw [packetSpace, Submodule.span_le]
          rintro _ ⟨w, rfl⟩
          have hw_eq : (fun t : Fin c => (w t : Vec L)) =
              fun t => ∑ t' : Fin d, inner ℂ (bE t') (w t) • (bE t' : Vec L) :=
            funext fun t => hE_basis (w t)
          have heq : tprodFin c (fun t => (w t : Vec L)) =
              ∑ g : Fin c → Fin d, (∏ t : Fin c, inner ℂ (bE (g t)) (w t)) •
                tprodFin c (fun t => (bE (g t) : Vec L)) := by
            rw [hw_eq, tprodFin_sum_linear]
          rw [heq]
          exact Submodule.sum_mem _ fun g _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
        have hmem' := hsub hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
        obtain ⟨coeff, hcoeff⟩ := hmem'
        exact ⟨coeff, hcoeff.symm⟩
      -- Every `tprodFin m (fun i => b (f i))` expands into `tprodFin m (fun i => tprodFin c ...)`.
      have heq_tprod : ∀ g : Fin m → Fin c → Fin d,
          vecCast (mul_assoc m c L).symm
            (tprodFin m (fun i => tprodFin c (fun t => (bE (g i t) : Vec L)))) ∈
            packetSpace E (m * c) := by
        intro g
        let eIdx : Fin (m * c) ≃ Fin m × Fin c := finProdFinEquiv.symm
        have hmatch : vecCast (mul_assoc m c L).symm
            (tprodFin m (fun i => tprodFin c (fun t => (bE (g i t) : Vec L)))) =
            tprodFin (m * c) (fun p => (bE (g (eIdx p).1 (eIdx p).2) : Vec L)) := by
          ext w
          rw [vecCast_apply_ofLp, tprodFin_apply, tprodFin_apply]
          -- Both sides are products over `Fin m × Fin c` / `Fin (m * c)` of `(bE ...).ofLp ...`!
          have hfin : (∏ i : Fin m, ∏ t : Fin c,
              (bE (g i t) : Vec L).ofLp (fun s => w (Fin.cast (mul_assoc m c L).symm
                (finProdFinEquiv (i, finProdFinEquiv (t, s)))))) =
              ∏ p : Fin (m * c), (bE (g (eIdx p).1 (eIdx p).2) : Vec L).ofLp
                (fun s => w (finProdFinEquiv (p, s))) := by
            rw [← Fintype.prod_prod_type']
            refine Fintype.prod_equiv (finProdFinEquiv : Fin m × Fin c ≃ Fin (m * c)) _ _ ?_
            intro ⟨i, t⟩
            have heq_p : eIdx (finProdFinEquiv (i, t)) = (i, t) :=
              finProdFinEquiv.symm_apply_apply (i, t)
            rw [heq_p]
            refine congrArg (fun fn : Word L => (bE (g i t) : Vec L).ofLp fn) (funext fun s => ?_)
            have hval : (Fin.cast (mul_assoc m c L).symm
                (finProdFinEquiv (i, finProdFinEquiv (t, s)))).1 =
                (finProdFinEquiv (finProdFinEquiv (i, t), s)).1 := by
              simp [finProdFinEquiv]
              ring
            exact congrArg (fun idx => w idx) (Fin.ext hval)
          simpa [wordBlockEquiv] using hfin
        rw [hmatch]
        exact tprodFin_mem_packetSpace _ fun p => (bE _).2
      have hmul : k = fun i => ∑ j : Fin D, inner ℂ (b j) ⟨k i, hk i⟩ • (b j : Vec (c * L)) :=
        funext hk_exp
      rw [hmul, tprodFin_sum_linear, map_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hinner : tprodFin m (fun i => (b (f i) : Vec (c * L))) =
          tprodFin m (fun i => ∑ g : Fin c → Fin d,
            (hb_span (f i)).choose g • tprodFin c (fun t => (bE (g t) : Vec L))) :=
        congrArg (tprodFin m) (funext fun i => (hb_span (f i)).choose_spec)
      rw [hinner, tprodFin_sum_linear, map_sum]
      refine Submodule.sum_mem _ fun g _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (heq_tprod g)
    exact hsplit _ hu
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact (packetSpace E (m * c)).add_mem hx hy
  · intro c₀ x _ hx
    rw [map_smul]
    exact (packetSpace E (m * c)).smul_mem c₀ hx

/-- Monotonicity of `windowFiber` when `E' ≤ packetSpace E c`. -/
theorem windowFiber_mono {L c : ℕ} (E : Submodule ℂ (Vec L))
    (E' : Submodule ℂ (Vec (c * L))) (hE' : E' ≤ packetSpace E c) (n : ℕ) :
    windowFiber E' n ≤ windowFiber E n := by
  rw [windowFiber, Submodule.span_le]
  rintro _ ⟨m, a, b, h, fL, fR, x', hx', rfl⟩
  let x : Vec ((m * c) * L) := vecCast (mul_assoc m c L).symm x'
  have hx : x ∈ packetSpace E (m * c) := packetSpace_mul_le hE' m x' hx'
  have h2 : (m * c) * L = a + n + b := (mul_assoc m c L).trans h
  have hslice_eq : slice fL fR (vecCast h x') = slice fL fR (vecCast h2 x) := by
    dsimp [x]
    rw [vecCast_trans]
  rw [hslice_eq]
  exact Submodule.subset_span ⟨m * c, a, b, h2, fL, fR, x, hx, rfl⟩

/-- Nonvanishing of every `windowFiber E n` whenever `E ≠ ⊥` and `0 < L`. -/
theorem windowFiber_ne_bot {L : ℕ} (E : Submodule ℂ (Vec L)) (hE : E ≠ ⊥) (hL : 0 < L)
    (n : ℕ) : windowFiber E n ≠ ⊥ := by
  have hE_ex : ∃ e₀ : Vec L, e₀ ∈ E ∧ e₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hE
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr (hnone x hx)
  obtain ⟨e₀, he₀_mem, he₀_ne⟩ := hE_ex
  let m := n
  let x : Vec (m * L) := tprodFin m (fun _ => e₀)
  have hx_mem : x ∈ packetSpace E m := tprodFin_mem_packetSpace _ fun _ => he₀_mem
  have hpow_zero : ∀ {z : ℂ} (k : ℕ), z ^ k = 0 → z = 0 := fun k h => by
    induction k with
    | zero => simp at h
    | succ k ih => exact (mul_eq_zero.mp h).elim ih id
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h1 : inner ℂ x x = (inner ℂ e₀ e₀) ^ m := by
      dsimp [x]
      rw [inner_tprodFin, Finset.prod_const, Finset.card_fin]
    rw [hx0, inner_zero_left] at h1
    have h0 : inner ℂ e₀ e₀ = 0 := hpow_zero m h1.symm
    exact he₀_ne (inner_self_eq_zero.mp h0)
  have hx_coord : ∃ w₀ : Word (m * L), x.ofLp w₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hx_ne
    ext w
    exact hnone w
  obtain ⟨w₀, hw₀⟩ := hx_coord
  have hmL : n ≤ m * L := Nat.le_mul_of_pos_right n hL
  let b := m * L - n
  have hsplit_len : m * L = 0 + n + b := by dsimp [b]; omega
  let w' : Word (0 + n + b) := fun i => w₀ (Fin.cast hsplit_len.symm i)
  let u₀ : Word 0 := (splitWord (splitWord w').1).1
  let w_mid : Word n := (splitWord (splitWord w').1).2
  let v₀ : Word b := (splitWord w').2
  let fL : Vec 0 := (EuclideanSpace.basisFun (Word 0) ℂ) u₀
  let fR : Vec b := (EuclideanSpace.basisFun (Word b) ℂ) v₀
  let z : Vec n := slice fL fR (vecCast hsplit_len x)
  have hz_mem : z ∈ windowFiber E n :=
    Submodule.subset_span ⟨m, 0, b, hsplit_len, fL, fR, x, hx_mem, rfl⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcoord : z.ofLp w_mid = 0 := by rw [hz0]; rfl
    have hcalc : z.ofLp w_mid = x.ofLp w₀ := by
      dsimp [z]
      have hL_val : ∀ u : Word 0, fL.ofLp u = if u = u₀ then 1 else 0 := fun u => by
        simp [fL, EuclideanSpace.basisFun_apply]
      have hR_val : ∀ v : Word b, fR.ofLp v = if v = v₀ then 1 else 0 := fun v => by
        simp [fR, EuclideanSpace.basisFun_apply]
      simp_rw [hL_val, hR_val]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [vecCast_apply_ofLp]
      exact congrArg x.ofLp (funext fun k => by
        have happ : appendWord (appendWord u₀ w_mid) v₀ = w' := by
          dsimp [u₀, w_mid, v₀]
          rw [appendWord_splitWord, appendWord_splitWord]
        rw [happ]
        rfl)
    rw [hcalc] at hcoord
    exact hw₀ hcoord
  intro hbot
  rw [hbot] at hz_mem
  exact hz_ne ((Submodule.mem_bot ℂ).mp hz_mem)

private def projRight {m n : ℕ} (P : Vec n →ₗ[ℂ] Vec n) : Vec (m + n) →ₗ[ℂ] Vec (m + n) where
  toFun z := WithLp.toLp 2 fun w =>
    (P (WithLp.toLp 2 fun y : Word n => z.ofLp (appendWord (splitWord w).1 y))).ofLp (splitWord w).2
  map_add' z₁ z₂ := by
    ext w
    dsimp only
    have harg : (WithLp.toLp 2 fun y : Word n => (z₁ + z₂).ofLp (appendWord (splitWord w).1 y)) =
        (WithLp.toLp 2 fun y : Word n => z₁.ofLp (appendWord (splitWord w).1 y)) +
        (WithLp.toLp 2 fun y : Word n => z₂.ofLp (appendWord (splitWord w).1 y)) := by
      ext y; rfl
    rw [harg, P.map_add]; rfl
  map_smul' c z := by
    ext w
    dsimp only
    have harg : (WithLp.toLp 2 fun y : Word n => (c • z).ofLp (appendWord (splitWord w).1 y)) =
        c • (WithLp.toLp 2 fun y : Word n => z.ofLp (appendWord (splitWord w).1 y)) := by
      ext y; rfl
    rw [harg, P.map_smul]; rfl

private lemma projRight_tprod {m n : ℕ} (P : Vec n →ₗ[ℂ] Vec n) (u : Vec m) (v : Vec n) :
    projRight P (tprod u v) = tprod u (P v) := by
  ext w
  dsimp [projRight]
  have harg : (WithLp.toLp 2 fun y : Word n =>
        u.ofLp (splitWord (appendWord (splitWord w).1 y)).1 *
          v.ofLp (splitWord (appendWord (splitWord w).1 y)).2) =
      (u.ofLp (splitWord w).1) • v := by
    ext y
    simp [splitWord_appendWord]
  rw [harg, P.map_smul]
  rfl

private lemma mem_tprodSpan_of_left_right {m n : ℕ}
    (U : Submodule ℂ (Vec m)) (W : Submodule ℂ (Vec n)) {z : Vec (m + n)}
    (hU : z ∈ tprodSpan U ⊤) (hW : z ∈ tprodSpan ⊤ W) :
    z ∈ tprodSpan U W := by
  let bW := stdOrthonormalBasis ℂ W
  let P : Vec n →ₗ[ℂ] Vec n :=
    { toFun := fun v => ∑ j, inner ℂ (bW j : Vec n) v • (bW j : Vec n)
      map_add' := fun v₁ v₂ => by
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [inner_smul_right, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hP_mem : ∀ v : Vec n, P v ∈ W := fun v => by
    dsimp [P]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bW j).2
  have hP_id : ∀ w ∈ W, P w = w := fun w hw => by
    have h := congrArg Subtype.val (bW.sum_repr' ⟨w, hw⟩)
    simpa [P] using h
  have hz_UW : projRight P z ∈ tprodSpan U W := by
    rw [tprodSpan] at hU
    refine Submodule.span_induction
      (p := fun y _ => projRight P y ∈ tprodSpan U W) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨u, hu, v, _, rfl⟩
      rw [projRight_tprod]
      exact tprod_mem_tprodSpan hu (hP_mem v)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact (tprodSpan U W).add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact (tprodSpan U W).smul_mem c hx
  have hz_eq : projRight P z = z := by
    rw [tprodSpan] at hW
    refine Submodule.span_induction
      (p := fun y _ => projRight P y = y) ?_ ?_ ?_ ?_ hW
    · rintro _ ⟨u, _, v, hv, rfl⟩
      rw [projRight_tprod, hP_id v hv]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro c x _ hx; rw [map_smul, hx]
  rwa [← hz_eq]

/-- Split-submultiplicativity of `windowFiber`: `W_E(m + n) ≤ W_E(m) ⊗ W_E(n)`. -/
private lemma basisFun_ofLp {α : Type*} [Fintype α] [DecidableEq α] (y z : α) :
    ((EuclideanSpace.basisFun α ℂ) y).ofLp z = if z = y then 1 else 0 := by
  classical
  simp [EuclideanSpace.basisFun_apply]

theorem windowFiber_add_le_tprodSpan {L : ℕ} (E : Submodule ℂ (Vec L)) (m n : ℕ) :
    windowFiber E (m + n) ≤ tprodSpan (windowFiber E m) (windowFiber E n) := by
  rw [windowFiber, Submodule.span_le]
  rintro _ ⟨k, a, b, h, fL, fR, x, hx, rfl⟩
  refine mem_tprodSpan_of_left_right (windowFiber E m) (windowFiber E n) ?_ ?_
  · -- Show `slice fL fR (vecCast h x) ∈ tprodSpan (windowFiber E m) ⊤`:
    let z := slice fL fR (vecCast h x)
    have hz_eq : z = ∑ y : Word n,
        tprod (WithLp.toLp 2 (fun u : Word m => z.ofLp (appendWord u y)))
          ((EuclideanSpace.basisFun (Word n) ℂ) y) := by
      ext w
      rw [ofLp_sum]
      simp only [tprod_apply, basisFun_ofLp, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact congrArg z.ofLp (appendWord_splitWord w).symm
    change z ∈ tprodSpan (windowFiber E m) ⊤
    rw [hz_eq]
    refine Submodule.sum_mem _ fun y _ => tprod_mem_tprodSpan ?_ trivial
    let fR' : Vec (n + b) := tprod ((EuclideanSpace.basisFun (Word n) ℂ) y) fR
    have h' : k * L = a + m + (n + b) := by omega
    have hslice_eq : WithLp.toLp 2 (fun u : Word m => z.ofLp (appendWord u y)) =
        slice fL fR' (vecCast h' x) := by
      ext u
      change z.ofLp (appendWord u y) = (slice fL fR' (vecCast h' x)).ofLp u
      dsimp [z, slice]
      refine Finset.sum_congr rfl fun vL _ => ?_
      have hsplitR : ∀ v' : Word (n + b), fR'.ofLp v' =
          (if (splitWord v').1 = y then 1 else 0) * fR.ofLp (splitWord v').2 := fun v' => by
        dsimp [fR']
        rw [basisFun_ofLp]
      simp_rw [hsplitR]
      have hbij : (∑ v' : Word (n + b), fL.ofLp vL *
            (vecCast h' x).ofLp (appendWord (appendWord vL u) v') *
            ((if (splitWord v').1 = y then 1 else 0) * fR.ofLp (splitWord v').2)) =
          ∑ v₂ : Word b, fL.ofLp vL *
            (vecCast h x).ofLp (appendWord (appendWord vL (appendWord u y)) v₂) * fR.ofLp v₂ := by
        have heq_sum : (∑ v' : Word (n + b), fL.ofLp vL *
              (vecCast h' x).ofLp (appendWord (appendWord vL u) v') *
              ((if (splitWord v').1 = y then 1 else 0) * fR.ofLp (splitWord v').2)) =
            ∑ p : Word n × Word b, fL.ofLp vL *
              (vecCast h' x).ofLp (appendWord (appendWord vL u) (appendWord p.1 p.2)) *
              ((if p.1 = y then 1 else 0) * fR.ofLp p.2) := by
          refine Fintype.sum_equiv (wordSplitEquiv n b) _ _ fun v' => ?_
          simp only [wordSplitEquiv, appendWord_splitWord, Equiv.coe_fn_mk]
          rfl
        rw [heq_sum, Fintype.sum_prod_type]
        have hif : ∑ p₁ : Word n, ∑ p₂ : Word b,
            fL.ofLp vL * (vecCast h' x).ofLp (appendWord (appendWord vL u) (appendWord p₁ p₂)) *
              ((if p₁ = y then 1 else 0) * fR.ofLp p₂) =
            ∑ p₂ : Word b, fL.ofLp vL *
              (vecCast h' x).ofLp (appendWord (appendWord vL u) (appendWord y p₂)) * fR.ofLp p₂ := by
          have h0 : ∀ p₁ : Word n, (∑ p₂ : Word b,
              fL.ofLp vL * (vecCast h' x).ofLp (appendWord (appendWord vL u) (appendWord p₁ p₂)) *
                ((if p₁ = y then 1 else 0) * fR.ofLp p₂)) =
              if p₁ = y then ∑ p₂ : Word b,
                fL.ofLp vL * (vecCast h' x).ofLp (appendWord (appendWord vL u) (appendWord y p₂)) *
                  fR.ofLp p₂ else 0 := fun p₁ => by
            by_cases hp : p₁ = y
            · subst hp; simp
            · simp [hp]
          simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hif]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        congr 2
        rw [vecCast_apply_ofLp, vecCast_apply_ofLp]
        refine congrArg x.ofLp (funext fun s => ?_)
        simp only [appendWord_eq_dite, Fin.val_cast]
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
      exact hbij.symm
    rw [hslice_eq]
    exact Submodule.subset_span ⟨k, a, n + b, h', fL, fR', x, hx, rfl⟩
  · -- Show `slice fL fR (vecCast h x) ∈ tprodSpan ⊤ (windowFiber E n)`:
    let z := slice fL fR (vecCast h x)
    have hz_eq : z = ∑ y : Word m,
        tprod ((EuclideanSpace.basisFun (Word m) ℂ) y)
          (WithLp.toLp 2 (fun u : Word n => z.ofLp (appendWord y u))) := by
      ext w
      rw [ofLp_sum]
      simp only [tprod_apply, basisFun_ofLp, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact congrArg z.ofLp (appendWord_splitWord w).symm
    change z ∈ tprodSpan ⊤ (windowFiber E n)
    rw [hz_eq]
    refine Submodule.sum_mem _ fun y _ => tprod_mem_tprodSpan trivial ?_
    let fL' : Vec (a + m) := tprod fL ((EuclideanSpace.basisFun (Word m) ℂ) y)
    have h' : k * L = (a + m) + n + b := by omega
    have hslice_eq : WithLp.toLp 2 (fun u : Word n => z.ofLp (appendWord y u)) =
        slice fL' fR (vecCast h' x) := by
      ext u
      change z.ofLp (appendWord y u) = (slice fL' fR (vecCast h' x)).ofLp u
      dsimp [z, slice]
      have hsplitL : ∀ v' : Word (a + m), fL'.ofLp v' =
          fL.ofLp (splitWord v').1 * (if (splitWord v').2 = y then 1 else 0) := fun v' => by
        dsimp [fL']
        rw [basisFun_ofLp]
      simp_rw [hsplitL]
      have hbij : (∑ v' : Word (a + m), ∑ vR : Word b,
            (fL.ofLp (splitWord v').1 * (if (splitWord v').2 = y then 1 else 0)) *
              (vecCast h' x).ofLp (appendWord (appendWord v' u) vR) * fR.ofLp vR) =
          ∑ v₁ : Word a, ∑ vR : Word b,
            fL.ofLp v₁ * (vecCast h x).ofLp (appendWord (appendWord v₁ (appendWord y u)) vR) * fR.ofLp vR := by
        have heq_sum : (∑ v' : Word (a + m), ∑ vR : Word b,
              (fL.ofLp (splitWord v').1 * (if (splitWord v').2 = y then 1 else 0)) *
                (vecCast h' x).ofLp (appendWord (appendWord v' u) vR) * fR.ofLp vR) =
            ∑ p : Word a × Word m, ∑ vR : Word b,
              (fL.ofLp p.1 * (if p.2 = y then 1 else 0)) *
                (vecCast h' x).ofLp (appendWord (appendWord (appendWord p.1 p.2) u) vR) * fR.ofLp vR := by
          refine Fintype.sum_equiv (wordSplitEquiv a m) _ _ fun v' => ?_
          simp only [wordSplitEquiv, appendWord_splitWord, Equiv.coe_fn_mk]
          rfl
        rw [heq_sum, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_comm (s := Finset.univ)]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        have hif : (∑ p₂ : Word m, ∑ vR : Word b,
              (fL.ofLp v₁ * (if p₂ = y then 1 else 0)) *
                (vecCast h' x).ofLp (appendWord (appendWord (appendWord v₁ p₂) u) vR) * fR.ofLp vR) =
            ∑ vR : Word b,
              fL.ofLp v₁ *
                (vecCast h' x).ofLp (appendWord (appendWord (appendWord v₁ y) u) vR) * fR.ofLp vR := by
          have h0 : ∀ p₂ : Word m, (∑ vR : Word b,
                (fL.ofLp v₁ * (if p₂ = y then 1 else 0)) *
                  (vecCast h' x).ofLp (appendWord (appendWord (appendWord v₁ p₂) u) vR) * fR.ofLp vR) =
              if p₂ = y then ∑ vR : Word b, fL.ofLp v₁ *
                (vecCast h' x).ofLp (appendWord (appendWord (appendWord v₁ y) u) vR) * fR.ofLp vR
              else 0 := fun p₂ => by
            by_cases hp : p₂ = y
            · subst hp; simp
            · simp [hp]
          simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hif]
        refine Finset.sum_congr rfl fun vR _ => ?_
        congr 2
        rw [vecCast_apply_ofLp, vecCast_apply_ofLp]
        refine congrArg x.ofLp (funext fun s => ?_)
        simp only [appendWord_eq_dite, Fin.val_cast]
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
      exact hbij.symm
    rw [hslice_eq]
    exact Submodule.subset_span ⟨k, a + m, b, h', fL', fR, x, hx, rfl⟩

private lemma finrank_iSup_le {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (S : ι → Submodule ℂ V) :
    Module.finrank ℂ ↥(⨆ i : ι, S i) ≤ ∑ i : ι, Module.finrank ℂ ↥(S i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup S]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (s.sup S)
    omega

/-- Phase-counted dimension upper bound for `windowFiber E l`:
`finrank (windowFiber E l) ≤ L * 2^(2*L) * (finrank E)^(l/L)`. -/
theorem finrank_windowFiber_le {L : ℕ} (E : Submodule ℂ (Vec L)) (hL : 0 < L)
    (hq : 1 ≤ Module.finrank ℂ E) (l : ℕ) :
    Module.finrank ℂ (windowFiber E l) ≤ L * 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) := by
  by_cases hlL : l < L
  · have h1 : Module.finrank ℂ (windowFiber E l) ≤ Module.finrank ℂ (Vec l) :=
      Submodule.finrank_mono (le_top : windowFiber E l ≤ ⊤) |>.trans_eq (finrank_top ℂ (Vec l))
    rw [finrank_vec] at h1
    have hpow2 : 2 ^ l ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq_pow : 1 ≤ (Module.finrank ℂ E) ^ (l / L) := Nat.one_le_pow _ _ hq
    have hL2 : 2 ^ (2 * L) ≤ L * 2 ^ (2 * L) := Nat.le_mul_of_pos_left _ hL
    have hprod : L * 2 ^ (2 * L) ≤ L * 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) :=
      Nat.le_mul_of_pos_right _ hq_pow
    omega
  · have hl_ge : L ≤ l := not_lt.mp hlL
    let pPre : Fin L → ℕ := fun φ => L - φ.1
    let cBlk : Fin L → ℕ := fun φ => (l - pPre φ) / L
    let pSuf : Fin L → ℕ := fun φ => (l - pPre φ) % L
    have hpPre_le : ∀ φ : Fin L, pPre φ ≤ l := fun φ => by dsimp [pPre]; omega
    have hpSuf_lt : ∀ φ : Fin L, pSuf φ < L := fun φ => Nat.mod_lt _ hL
    have hcBlk_le : ∀ φ : Fin L, cBlk φ ≤ l / L := fun φ =>
      Nat.div_le_div_right (Nat.sub_le l (pPre φ))
    have hdecomp : ∀ φ : Fin L, pPre φ + (cBlk φ * L + pSuf φ) = l := fun φ => by
      have hdiv := Nat.div_add_mod (l - pPre φ) L
      rw [mul_comm] at hdiv
      have hsub : pPre φ + (l - pPre φ) = l := Nat.add_sub_cancel' (hpPre_le φ)
      dsimp [cBlk, pSuf]
      omega
    let phaseSpace : Fin L → Submodule ℂ (Vec l) := fun φ =>
      (tprodSpan (⊤ : Submodule ℂ (Vec (pPre φ)))
        (tprodSpan (packetSpace E (cBlk φ)) (⊤ : Submodule ℂ (Vec (pSuf φ))))).map
          (vecCast (hdecomp φ)).toLinearMap
    have hphase_dim : ∀ φ : Fin L,
        Module.finrank ℂ (phaseSpace φ) ≤ 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) := by
      intro φ
      let e := (vecCast (hdecomp φ)).toLinearEquiv
      rw [LinearEquiv.finrank_map_eq]
      have h1 := finrank_tprodSpan_le (⊤ : Submodule ℂ (Vec (pPre φ)))
        (tprodSpan (packetSpace E (cBlk φ)) (⊤ : Submodule ℂ (Vec (pSuf φ))))
      have h2 := finrank_tprodSpan_le (packetSpace E (cBlk φ)) (⊤ : Submodule ℂ (Vec (pSuf φ)))
      have h3 := finrank_packetSpace_le E (cBlk φ)
      simp only [finrank_top, finrank_vec] at h1 h2
      have hmul : 2 ^ pPre φ * ((Module.finrank ℂ E) ^ cBlk φ * 2 ^ pSuf φ) =
          2 ^ (pPre φ + pSuf φ) * (Module.finrank ℂ E) ^ cBlk φ := by
        rw [pow_add]; ring
      have hpow2 : 2 ^ (pPre φ + pSuf φ) ≤ 2 ^ (2 * L) :=
        Nat.pow_le_pow_right (by norm_num) (by have := hpSuf_lt φ; dsimp [pPre]; omega)
      have hpowq : (Module.finrank ℂ E) ^ cBlk φ ≤ (Module.finrank ℂ E) ^ (l / L) :=
        Nat.pow_le_pow_right hq (hcBlk_le φ)
      calc
        Module.finrank ℂ
            (tprodSpan (⊤ : Submodule ℂ (Vec (pPre φ)))
              (tprodSpan (packetSpace E (cBlk φ)) (⊤ : Submodule ℂ (Vec (pSuf φ)))))
            ≤ 2 ^ pPre φ * Module.finrank ℂ
                (tprodSpan (packetSpace E (cBlk φ)) (⊤ : Submodule ℂ (Vec (pSuf φ)))) := h1
        _ ≤ 2 ^ pPre φ * (Module.finrank ℂ (packetSpace E (cBlk φ)) * 2 ^ pSuf φ) :=
            Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ pPre φ * ((Module.finrank ℂ E) ^ cBlk φ * 2 ^ pSuf φ) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
        _ = 2 ^ (pPre φ + pSuf φ) * (Module.finrank ℂ E) ^ cBlk φ := hmul
        _ ≤ 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) := Nat.mul_le_mul hpow2 hpowq
    have hle_iSup : windowFiber E l ≤ ⨆ φ : Fin L, phaseSpace φ := by
      rw [windowFiber, Submodule.span_le]
      rintro _ ⟨k, a, b, h, fL, fR, x, hx, rfl⟩
      let q₀ := a / L
      let φ : Fin L := ⟨a % L, Nat.mod_lt a hL⟩
      have ha_eq : q₀ * L + φ.1 = a := by
        dsimp [q₀, φ]
        rw [mul_comm]
        exact Nat.div_add_mod a L
      have hbase_pre : a + pPre φ = (q₀ + 1) * L := by
        dsimp [pPre]
        have := φ.isLt
        calc
          a + (L - φ.1) = (q₀ * L + φ.1) + (L - φ.1) := by rw [ha_eq]
          _ = q₀ * L + L := by omega
          _ = (q₀ + 1) * L := by ring
      have hbase_mid : a + pPre φ + cBlk φ * L = (q₀ + 1 + cBlk φ) * L := by
        calc
          a + pPre φ + cBlk φ * L = (q₀ + 1) * L + cBlk φ * L := by rw [hbase_pre]
          _ = (q₀ + 1 + cBlk φ) * L := by ring
      have hbase_end : a + l = a + pPre φ + cBlk φ * L + pSuf φ := by
        have := hdecomp φ; omega
      have hphase_mem : slice fL fR (vecCast h x) ∈ phaseSpace φ := by
        rw [packetSpace] at hx
        refine Submodule.span_induction
          (p := fun y _ => slice fL fR (vecCast h y) ∈ phaseSpace φ) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, rfl⟩
          have hblk_bound : q₀ + 1 + cBlk φ ≤ k := by
            have hle_k : (q₀ + 1 + cBlk φ) * L ≤ k * L := by
              calc
                (q₀ + 1 + cBlk φ) * L = a + pPre φ + cBlk φ * L := hbase_mid.symm
                _ ≤ a + l := by omega
                _ ≤ a + l + b := Nat.le_add_right _ _
                _ = k * L := h.symm
            exact Nat.le_of_mul_le_mul_right hle_k hL
          let M : Vec (cBlk φ * L) :=
            tprodFin (cBlk φ) (fun t => (u ⟨q₀ + 1 + t.1, by omega⟩ : Vec L))
          have hM_mem : M ∈ packetSpace E (cBlk φ) :=
            tprodFin_mem_packetSpace _ fun t => (u _).2
          let S1 := Finset.univ.filter (fun i : Fin k => i.1 < q₀)
          let S4 := Finset.univ.filter (fun i : Fin k => q₀ + 1 + cBlk φ ≤ i.1)
          let A : Vec (pPre φ) := WithLp.toLp 2 fun wPre =>
            ∑ vL : Word a, fL.ofLp vL *
              (∏ i ∈ S1.attach,
                (u i.1 : Vec L).ofLp (fun j => vL ⟨i.1.1 * L + j.1, by
                  have hi : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                  have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi
                  have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                  have := j.isLt
                  omega⟩)) *
              (if hq0 : q₀ < k then
                (u ⟨q₀, hq0⟩ : Vec L).ofLp (fun j =>
                  if hj : j.1 < φ.1 then vL ⟨q₀ * L + j.1, by omega⟩
                  else wPre ⟨j.1 - φ.1, by dsimp [pPre]; have := j.isLt; omega⟩)
              else 1)
          let B : Vec (pSuf φ) := WithLp.toLp 2 fun wSuf =>
            ∑ vR : Word b, fR.ofLp vR *
              ∏ i ∈ S4.attach,
                (u i.1 : Vec L).ofLp (fun j =>
                  let pos := i.1.1 * L + j.1
                  if hpos : pos < a + l then
                    wSuf ⟨pos - (a + pPre φ + cBlk φ * L), by
                      have hi : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                      have hmul : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi
                      have := hbase_mid; have := hbase_end; omega⟩
                  else
                    vR ⟨pos - (a + l), by
                      have hmul : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                      have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                      have := j.isLt
                      omega⟩)
          have hfact : slice fL fR (vecCast h (tprodFin k (fun i => (u i : Vec L)))) =
              vecCast (hdecomp φ) (tprod A (tprod M B)) := by
            ext w
            rw [slice_apply, vecCast_apply_ofLp, tprod_apply, tprod_apply]
            set wPre := (splitWord (fun i => w (Fin.cast (hdecomp φ) i))).1
            set wM := (splitWord (splitWord (fun i => w (Fin.cast (hdecomp φ) i))).2).1
            set wSuf := (splitWord (splitWord (fun i => w (Fin.cast (hdecomp φ) i))).2).2
            have hword_split : ∀ (vL : Word a) (vR : Word b),
                (vecCast h (tprodFin k (fun i => (u i : Vec L)))).ofLp
                  (appendWord (appendWord vL w) vR) =
                (∏ i ∈ S1.attach,
                  (u i.1 : Vec L).ofLp (fun j => vL ⟨i.1.1 * L + j.1, by
                    have hi : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                    have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi
                    have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                    have := j.isLt
                    omega⟩)) *
                (if hq0 : q₀ < k then
                  (u ⟨q₀, hq0⟩ : Vec L).ofLp (fun j =>
                    if hj : j.1 < φ.1 then vL ⟨q₀ * L + j.1, by omega⟩
                    else wPre ⟨j.1 - φ.1, by dsimp [pPre]; have := j.isLt; omega⟩)
                else 1) *
                M.ofLp wM *
                (∏ i ∈ S4.attach,
                  (u i.1 : Vec L).ofLp (fun j =>
                    let pos := i.1.1 * L + j.1
                    if hpos : pos < a + l then
                      wSuf ⟨pos - (a + pPre φ + cBlk φ * L), by
                        have hi : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                        have hmul : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi
                        have := hbase_mid; have := hbase_end; omega⟩
                    else
                      vR ⟨pos - (a + l), by
                        have hmul : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                        have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                        have := j.isLt
                        omega⟩)) := by
              intro vL vR
              rw [vecCast_apply_ofLp, tprodFin_apply]
              let S2 := Finset.univ.filter (fun i : Fin k => i.1 = q₀)
              let S3 := Finset.univ.filter (fun i : Fin k => q₀ + 1 ≤ i.1 ∧ i.1 < q₀ + 1 + cBlk φ)
              have hS_union : Finset.univ = S1 ∪ S2 ∪ S3 ∪ S4 := by
                ext i
                simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter,
                  Finset.mem_univ, true_and, true_iff]
                by_cases h1 : i.1 < q₀
                · exact Or.inl (Or.inl (Or.inl h1))
                · by_cases h2 : i.1 = q₀
                  · exact Or.inl (Or.inl (Or.inr h2))
                  · by_cases h3 : i.1 < q₀ + 1 + cBlk φ
                    · exact Or.inl (Or.inr ⟨by omega, h3⟩)
                    · exact Or.inr (by omega)
              have hS12 : Disjoint S1 S2 := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp [S1, S2] at h1 h2; omega
              have hS123 : Disjoint (S1 ∪ S2) S3 := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp [S1, S2, S3] at h1 h2; omega
              have hS1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp [S1, S2, S3, S4] at h1 h2; omega
              conv_lhs => rw [hS_union, Finset.prod_union hS1234, Finset.prod_union hS123, Finset.prod_union hS12]
              have hfinVal : ∀ (x₀ : Fin k) (j₀ : Fin L),
                  (finProdFinEquiv (x₀, j₀)).1 = x₀.1 * L + j₀.1 := fun x₀ j₀ => by
                simp [finProdFinEquiv]; ring
              have hF1 : ∏ i ∈ S1, (u i : Vec L).ofLp (wordBlockEquiv k L
                    (fun t => (appendWord (appendWord vL w) vR) (Fin.cast h t)) i) =
                  ∏ i ∈ S1.attach, (u i.1 : Vec L).ofLp (fun j => vL ⟨i.1.1 * L + j.1, by
                    have hi : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                    have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi
                    have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                    have := j.isLt
                    omega⟩) := by
                rw [← Finset.prod_attach S1]
                refine Finset.prod_congr rfl fun i _ => ?_
                have hi1 : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                refine congrArg (fun fn : Word L => (u i.1 : Vec L).ofLp fn) (funext fun j => ?_)
                have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi1
                have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                have hval := hfinVal i.1 j
                have hval_cast : (Fin.cast h (finProdFinEquiv (i.1, j))).1 = i.1.1 * L + j.1 := by
                  rw [Fin.val_cast, hval]
                have hj := j.isLt
                have hpos : (Fin.cast h (finProdFinEquiv (i.1, j))).1 < a := by omega
                have hpos2 : (Fin.cast h (finProdFinEquiv (i.1, j))).1 < a + l := by omega
                dsimp [wordBlockEquiv]
                rw [appendWord_eq_dite, dif_pos hpos2, appendWord_eq_dite, dif_pos hpos]
                congr 1; exact Fin.ext (by dsimp; omega)
              have hF2 : (∏ i ∈ S2, (u i : Vec L).ofLp (wordBlockEquiv k L
                    (fun t => (appendWord (appendWord vL w) vR) (Fin.cast h t)) i)) =
                  (if hq0 : q₀ < k then
                    (u ⟨q₀, hq0⟩ : Vec L).ofLp (fun j =>
                      if hj : j.1 < φ.1 then vL ⟨q₀ * L + j.1, by omega⟩
                      else wPre ⟨j.1 - φ.1, by dsimp [pPre]; have := j.isLt; omega⟩)
                  else 1) := by
                have hq0 : q₀ < k := by omega
                rw [dif_pos hq0]
                have hS2_eq : S2 = {⟨q₀, hq0⟩} := by
                  ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff]
                rw [hS2_eq, Finset.prod_singleton]
                refine congrArg (fun fn : Word L => (u ⟨q₀, hq0⟩ : Vec L).ofLp fn) (funext fun j => ?_)
                dsimp [wordBlockEquiv]
                have hval := hfinVal ⟨q₀, hq0⟩ j
                change ((finProdFinEquiv (⟨q₀, hq0⟩, j)).1 = q₀ * L + j.1) at hval
                have hval_cast : (Fin.cast h (finProdFinEquiv (⟨q₀, hq0⟩, j))).1 = q₀ * L + j.1 := by
                  rw [Fin.val_cast, hval]
                by_cases hj : j.1 < φ.1
                · have hlt1 : (Fin.cast h (finProdFinEquiv (⟨q₀, hq0⟩, j))).1 < a + l := by omega
                  have hlt2 : (Fin.cast h (finProdFinEquiv (⟨q₀, hq0⟩, j))).1 < a := by omega
                  rw [appendWord_eq_dite, dif_pos hlt1, appendWord_eq_dite, dif_pos hlt2, dif_pos hj]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · have := j.isLt
                  have hlt1 : (Fin.cast h (finProdFinEquiv (⟨q₀, hq0⟩, j))).1 < a + l := by
                    dsimp [pPre] at *; omega
                  have hge2 : ¬ (Fin.cast h (finProdFinEquiv (⟨q₀, hq0⟩, j))).1 < a := by omega
                  rw [appendWord_eq_dite, dif_pos hlt1, appendWord_eq_dite, dif_neg hge2, dif_neg hj]
                  dsimp [wPre, splitWord]
                  congr 1; exact Fin.ext (by dsimp; omega)
              have hF3 : (∏ i ∈ S3, (u i : Vec L).ofLp (wordBlockEquiv k L
                    (fun t => (appendWord (appendWord vL w) vR) (Fin.cast h t)) i)) =
                  M.ofLp wM := by
                change _ = (tprodFin (cBlk φ) (fun t => (u ⟨q₀ + 1 + t.1, by omega⟩ : Vec L))).ofLp wM
                rw [tprodFin_apply]
                let eS3 : Fin (cBlk φ) ≃ S3 :=
                  { toFun := fun t => ⟨⟨q₀ + 1 + t.1, by omega⟩, by simp [S3]; omega⟩
                    invFun := fun i => ⟨i.1.1 - (q₀ + 1), by
                      have hi := (Finset.mem_filter.mp i.2).2; omega⟩
                    left_inv := fun t => Fin.ext (by dsimp; omega)
                    right_inv := fun i => Subtype.ext (Fin.ext (by
                      have hi := (Finset.mem_filter.mp i.2).2; dsimp; omega)) }
                rw [← Finset.prod_coe_sort S3]
                refine (Fintype.prod_equiv eS3
                  (fun t : Fin (cBlk φ) => (u ⟨q₀ + 1 + t.1, by omega⟩ : Vec L).ofLp
                    (wordBlockEquiv (cBlk φ) L wM t))
                  (fun i : S3 => (u i.1 : Vec L).ofLp (wordBlockEquiv k L
                    (fun s => (appendWord (appendWord vL w) vR) (Fin.cast h s)) i.1))
                  (fun t => ?_)).symm
                dsimp [eS3, wordBlockEquiv, wM, splitWord]
                refine congrArg (fun fn : Word L => (u ⟨q₀ + 1 + t.1, by omega⟩ : Vec L).ofLp fn)
                  (funext fun j => ?_)
                have hpos_val : (finProdFinEquiv ((⟨q₀ + 1 + t.1, by omega⟩ : Fin k), j)).1 =
                    (q₀ + 1 + t.1) * L + j.1 := by
                  simp [finProdFinEquiv]; ring
                have hval_cast : (Fin.cast h (finProdFinEquiv ((⟨q₀ + 1 + t.1, by omega⟩ : Fin k), j))).1 =
                    (q₀ + 1 + t.1) * L + j.1 := by
                  rw [Fin.val_cast, hpos_val]
                have ht_mul : (q₀ + 1 + t.1) * L = (q₀ + 1) * L + t.1 * L := by ring
                have ht_upper : (t.1 + 1) * L ≤ cBlk φ * L := Nat.mul_le_mul_right L t.isLt
                have ht_exp : t.1 * L + L = (t.1 + 1) * L := by ring
                have hj := j.isLt
                have hidx_lt_al : (Fin.cast h (finProdFinEquiv (⟨q₀ + 1 + t.1, by omega⟩, j))).1 < a + l := by omega
                have hidx_ge_a : ¬ (Fin.cast h (finProdFinEquiv (⟨q₀ + 1 + t.1, by omega⟩, j))).1 < a := by omega
                rw [appendWord_eq_dite, dif_pos hidx_lt_al, appendWord_eq_dite, dif_neg hidx_ge_a]
                dsimp
                have hval2 : (finProdFinEquiv (t, j)).1 = t.1 * L + j.1 := by
                  simp [finProdFinEquiv]; ring
                congr 1; exact Fin.ext (by
                  dsimp [Fin.cast]
                  rw [hpos_val, hval2]
                  omega)
              have hF4 : (∏ i ∈ S4, (u i : Vec L).ofLp (wordBlockEquiv k L
                    (fun t => (appendWord (appendWord vL w) vR) (Fin.cast h t)) i)) =
                  ∏ i ∈ S4.attach, (u i.1 : Vec L).ofLp (fun j =>
                    let pos := i.1.1 * L + j.1
                    if hpos : pos < a + l then
                      wSuf ⟨pos - (a + pPre φ + cBlk φ * L), by
                        have hi : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                        have hmul : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi
                        have := hbase_mid; have := hbase_end; omega⟩
                    else
                      vR ⟨pos - (a + l), by
                        have hmul : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                        have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                        have := j.isLt
                        omega⟩) := by
                rw [← Finset.prod_attach S4]
                refine Finset.prod_congr rfl fun i _ => ?_
                have hi4 : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                refine congrArg (fun fn : Word L => (u i.1 : Vec L).ofLp fn) (funext fun j => ?_)
                dsimp [wordBlockEquiv]
                have hval := hfinVal i.1 j
                have hval_cast : (Fin.cast h (finProdFinEquiv (i.1, j))).1 = i.1.1 * L + j.1 := by
                  rw [Fin.val_cast, hval]
                have hmul_lo : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi4
                have hmul_hi : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                have hj := j.isLt
                have hge_a : ¬ (Fin.cast h (finProdFinEquiv (i.1, j))).1 < a := by omega
                by_cases hpos : i.1.1 * L + j.1 < a + l
                · have hlt1 : (Fin.cast h (finProdFinEquiv (i.1, j))).1 < a + l := by omega
                  rw [appendWord_eq_dite, dif_pos hlt1, appendWord_eq_dite, dif_neg hge_a, dif_pos hpos]
                  dsimp [wSuf, splitWord]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · have hnot1 : ¬ (Fin.cast h (finProdFinEquiv (i.1, j))).1 < a + l := by omega
                  rw [appendWord_eq_dite, dif_neg hnot1, dif_neg hpos]
                  congr 1; exact Fin.ext (by dsimp; omega)
              rw [hF1, hF2, hF3, hF4]
            simp_rw [hword_split]
            have hL_indep : ∀ vL : Word a,
                ∑ vR : Word b, fL.ofLp vL * (
                  (∏ i ∈ S1.attach, (u i.1 : Vec L).ofLp (fun j => vL ⟨i.1.1 * L + j.1, by
                    have hi : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                    have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi
                    have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                    have := j.isLt
                    omega⟩)) *
                  (if hq0 : q₀ < k then
                    (u ⟨q₀, hq0⟩ : Vec L).ofLp (fun j =>
                      if hj : j.1 < φ.1 then vL ⟨q₀ * L + j.1, by omega⟩
                      else wPre ⟨j.1 - φ.1, by dsimp [pPre]; have := j.isLt; omega⟩)
                  else 1) *
                  M.ofLp wM *
                  (∏ i ∈ S4.attach, (u i.1 : Vec L).ofLp (fun j =>
                    let pos := i.1.1 * L + j.1
                    if hpos : pos < a + l then
                      wSuf ⟨pos - (a + pPre φ + cBlk φ * L), by
                        have hi : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                        have hmul : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi
                        have := hbase_mid; have := hbase_end; omega⟩
                    else
                      vR ⟨pos - (a + l), by
                        have hmul : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                        have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                        have := j.isLt
                        omega⟩))) * fR.ofLp vR =
                (fL.ofLp vL *
                  (∏ i ∈ S1.attach, (u i.1 : Vec L).ofLp (fun j => vL ⟨i.1.1 * L + j.1, by
                    have hi : i.1.1 < q₀ := (Finset.mem_filter.mp i.2).2
                    have hmul : (i.1.1 + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L hi
                    have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                    have := j.isLt
                    omega⟩)) *
                  (if hq0 : q₀ < k then
                    (u ⟨q₀, hq0⟩ : Vec L).ofLp (fun j =>
                      if hj : j.1 < φ.1 then vL ⟨q₀ * L + j.1, by omega⟩
                      else wPre ⟨j.1 - φ.1, by dsimp [pPre]; have := j.isLt; omega⟩)
                  else 1)) *
                (M.ofLp wM *
                  ∑ vR : Word b, fR.ofLp vR *
                    ∏ i ∈ S4.attach, (u i.1 : Vec L).ofLp (fun j =>
                      let pos := i.1.1 * L + j.1
                      if hpos : pos < a + l then
                        wSuf ⟨pos - (a + pPre φ + cBlk φ * L), by
                          have hi : q₀ + 1 + cBlk φ ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
                          have hmul : (q₀ + 1 + cBlk φ) * L ≤ i.1.1 * L := Nat.mul_le_mul_right L hi
                          have := hbase_mid; have := hbase_end; omega⟩
                      else
                        vR ⟨pos - (a + l), by
                          have hmul : (i.1.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.1.isLt
                          have hexp : i.1.1 * L + L = (i.1.1 + 1) * L := by ring
                          have := j.isLt
                          omega⟩)) := fun vL => by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun vR _ => by ring
            simp_rw [hL_indep, ← Finset.sum_mul]
            rfl
          rw [hfact]
          refine ⟨tprod A (tprod M B), ?_, rfl⟩
          exact tprod_mem_tprodSpan trivial (tprod_mem_tprodSpan hM_mem trivial)
        · have hzero : slice fL fR (vecCast h 0) = 0 := by
            ext w; simp [slice, vecCast]
          rw [hzero]
          exact (phaseSpace φ).zero_mem
        · intro x y _ _ hx hy
          rw [map_add, slice_add_x]
          exact (phaseSpace φ).add_mem hx hy
        · intro c₀ x _ hx
          rw [map_smul, slice_smul_x]
          exact (phaseSpace φ).smul_mem c₀ hx
      exact (le_iSup phaseSpace φ) hphase_mem
    calc
      Module.finrank ℂ (windowFiber E l)
          ≤ Module.finrank ℂ ↥(⨆ φ : Fin L, phaseSpace φ) := Submodule.finrank_mono hle_iSup
      _ ≤ ∑ φ : Fin L, Module.finrank ℂ ↥(phaseSpace φ) := finrank_iSup_le phaseSpace
      _ ≤ ∑ _φ : Fin L, 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) :=
          Finset.sum_le_sum fun φ _ => hphase_dim φ
      _ = L * 2 ^ (2 * L) * (Module.finrank ℂ E) ^ (l / L) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_assoc]

/-! ## Section 3: Growing Exterior Hierarchy (`stageData` & `H_fiber`) -/

section StageHierarchy

open Filter
open scoped Topology

private lemma nat_pow_four_succ_le_pow_two (m : ℕ) (hm : 17 ≤ m) : (m + 1) ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hlin : 17 * (m + 2) ≤ 18 * (m + 1) := by omega
    have hpow : (17 * (m + 2)) ^ 4 ≤ (18 * (m + 1)) ^ 4 := Nat.pow_le_pow_left hlin 4
    have hmul : 17 ^ 4 * (m + 2) ^ 4 ≤ 17 ^ 4 * (2 * (m + 1) ^ 4) := by
      calc
        17 ^ 4 * (m + 2) ^ 4 = (17 * (m + 2)) ^ 4 := by ring
        _ ≤ (18 * (m + 1)) ^ 4 := hpow
        _ = 18 ^ 4 * (m + 1) ^ 4 := by ring
        _ ≤ (2 * 17 ^ 4) * (m + 1) ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 17 ^ 4 * (2 * (m + 1) ^ 4) := by ring
    have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc
      (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma nat_succ_le_pow_two (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    calc
      m + 2 ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

/-- Stage multiplier existence: given previous length `L`, finrank `q ≥ 2`, previous boundary
`T_prev`, and stage index `j`, produces `m ≥ 17` such that `B = 8*m*L`, `M = m*L`,
`k = q^(4*m)`, `D = (M + 1)^2 * L * 2^(2*L) * q^m` satisfy `2 * T_prev ≤ M`, `2 ≤ k`,
`k + 1 ≤ q^(8*m)`, and `(j + 1)^3 * D^2 ≤ k`. -/
lemma exists_stage_mult (L q T_prev j : ℕ) (hL : 0 < L) (hq : 2 ≤ q) :
    ∃ m : ℕ, 17 ≤ m ∧
      (let B := 8 * m * L
       let M := m * L
       let k := q ^ (4 * m)
       let D_fiber := (M + 1) * L * 2 ^ (2 * L) * q ^ m
       let D := (M + 1) * D_fiber
       1 ≤ B ∧ 1 ≤ M ∧ 2 * T_prev ≤ M ∧ 2 ≤ k ∧ k + 1 ≤ q ^ (8 * m) ∧
         (j + 1) ^ 3 * D ^ 2 ≤ k) := by
  let m := max 17 (max (2 * T_prev) (L ^ 6 * 2 ^ (4 * L) * (j + 1) ^ 3))
  refine ⟨m, le_max_left _ _, ?_⟩
  dsimp only
  have hm17 : 17 ≤ m := le_max_left _ _
  have hmT : 2 * T_prev ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmC : L ^ 6 * 2 ^ (4 * L) * (j + 1) ^ 3 ≤ m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm_pos : 1 ≤ m := by omega
  have h1B : 1 ≤ 8 * m * L := Nat.mul_pos (Nat.mul_pos (by omega) hm_pos) hL
  have h1M : 1 ≤ m * L := Nat.mul_pos hm_pos hL
  have h2TM : 2 * T_prev ≤ m * L := by
    calc
      2 * T_prev ≤ m := hmT
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * L := Nat.mul_le_mul_left m hL
  have h2k : 2 ≤ q ^ (4 * m) := by
    have hpow : 2 ^ (4 * m) ≤ q ^ (4 * m) := Nat.pow_le_pow_left hq (4 * m)
    have h2 : 2 ≤ 2 ^ (4 * m) := by
      have : 1 ≤ 4 * m := by omega
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) this
    exact h2.trans hpow
  have hk_le : q ^ (4 * m) + 1 ≤ q ^ (8 * m) := by
    have hq2 : 2 * q ^ (4 * m) ≤ q ^ (8 * m) := by
      have hqm : 2 ≤ q ^ (4 * m) := h2k
      calc
        2 * q ^ (4 * m) ≤ q ^ (4 * m) * q ^ (4 * m) := Nat.mul_le_mul_right _ hqm
        _ = q ^ (4 * m + 4 * m) := (pow_add q (4 * m) (4 * m)).symm
        _ = q ^ (8 * m) := by ring_nf
    omega
  have hD_bound : (j + 1) ^ 3 * ((m * L + 1) * ((m * L + 1) * L * 2 ^ (2 * L) * q ^ m)) ^ 2 ≤
      q ^ (4 * m) := by
    have hML : m * L + 1 ≤ (m + 1) * L := by
      have : 1 ≤ L := hL
      nlinarith
    have hML4 : (m * L + 1) ^ 4 ≤ (m + 1) ^ 4 * L ^ 4 := by
      calc
        (m * L + 1) ^ 4 ≤ ((m + 1) * L) ^ 4 := Nat.pow_le_pow_left hML 4
        _ = (m + 1) ^ 4 * L ^ 4 := by ring
    have hm4_pow : (m + 1) ^ 4 ≤ 2 ^ m := nat_pow_four_succ_le_pow_two m hm17
    have hm_pow : m ≤ 2 ^ m := (Nat.le_succ m).trans (nat_succ_le_pow_two m)
    have h2q2 : 2 ^ (2 * m) ≤ q ^ (2 * m) := Nat.pow_le_pow_left hq (2 * m)
    calc
      (j + 1) ^ 3 * ((m * L + 1) * ((m * L + 1) * L * 2 ^ (2 * L) * q ^ m)) ^ 2
          = ((j + 1) ^ 3 * L ^ 2 * 2 ^ (4 * L)) * (m * L + 1) ^ 4 * q ^ (2 * m) := by ring
      _ ≤ ((j + 1) ^ 3 * L ^ 2 * 2 ^ (4 * L)) * ((m + 1) ^ 4 * L ^ 4) * q ^ (2 * m) := by
          gcongr
      _ = (L ^ 6 * 2 ^ (4 * L) * (j + 1) ^ 3) * (m + 1) ^ 4 * q ^ (2 * m) := by ring
      _ ≤ m * 2 ^ m * q ^ (2 * m) := by
          gcongr
      _ ≤ 2 ^ m * 2 ^ m * q ^ (2 * m) := by
          gcongr
      _ = 2 ^ (2 * m) * q ^ (2 * m) := by ring
      _ ≤ q ^ (2 * m) * q ^ (2 * m) := Nat.mul_le_mul_right _ h2q2
      _ = q ^ (4 * m) := by rw [← pow_add]; ring_nf
  exact ⟨h1B, h1M, h2TM, h2k, hk_le, hD_bound⟩

/-- Data attached to stage `j` of the growing exterior hierarchy (`Type 0`). -/
structure StageData where
  L : ℕ
  E : Submodule ℂ (Vec L)
  B : ℕ
  M : ℕ
  k : ℕ
  D_fiber : ℕ
  D : ℕ
  T : ℕ
  L_pos : 0 < L
  two_le_finrank : 2 ≤ Module.finrank ℂ E
  B_pos : 0 < B
  M_pos : 0 < M
  two_le_k : 2 ≤ k
  D_pos : 0 < D

private lemma stage_finrank_top_one :
    2 ≤ Module.finrank ℂ (⊤ : Submodule ℂ (Vec 1)) := by
  rw [finrank_top, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin]
  norm_num

private noncomputable def stageMult (j : ℕ) (s : StageData) : ℕ :=
  Classical.choose (exists_stage_mult s.L (Module.finrank ℂ s.E) s.T j s.L_pos s.two_le_finrank)

private lemma stageMult_spec (j : ℕ) (s : StageData) :
    17 ≤ stageMult j s ∧
      1 ≤ 8 * stageMult j s * s.L ∧
      1 ≤ stageMult j s * s.L ∧
      2 * s.T ≤ stageMult j s * s.L ∧
      2 ≤ (Module.finrank ℂ s.E) ^ (4 * stageMult j s) ∧
      (Module.finrank ℂ s.E) ^ (4 * stageMult j s) + 1 ≤
        (Module.finrank ℂ s.E) ^ (8 * stageMult j s) ∧
      (j + 1) ^ 3 *
          ((stageMult j s * s.L + 1) *
            ((stageMult j s * s.L + 1) * s.L * 2 ^ (2 * s.L) *
              (Module.finrank ℂ s.E) ^ stageMult j s)) ^ 2 ≤
        (Module.finrank ℂ s.E) ^ (4 * stageMult j s) :=
  Classical.choose_spec
    (exists_stage_mult s.L (Module.finrank ℂ s.E) s.T j s.L_pos s.two_le_finrank)

private noncomputable def nextStage (j : ℕ) (s : StageData) : StageData :=
  let m := stageMult j s
  let hSpec := stageMult_spec j s
  let r := 8 * m
  let B := r * s.L
  let M := m * s.L
  let k := (Module.finrank ℂ s.E) ^ (4 * m)
  let D_fiber := (M + 1) * s.L * 2 ^ (2 * s.L) * (Module.finrank ℂ s.E) ^ m
  let D := (M + 1) * D_fiber
  let F := packetSpace s.E r
  let E' := extSpace F k
  have h1B : 1 ≤ B := by dsimp [B, r]; exact hSpec.2.1
  have h1M : 1 ≤ M := hSpec.2.2.1
  have h2k : 2 ≤ k := hSpec.2.2.2.2.1
  have hk_le : k + 1 ≤ (Module.finrank ℂ s.E) ^ (8 * m) := hSpec.2.2.2.2.2.1
  have hB_pos : 0 < B := by omega
  have hL'_pos : 0 < k * B := Nat.mul_pos (by omega) hB_pos
  have hF_dim : Module.finrank ℂ F = (Module.finrank ℂ s.E) ^ r := finrank_packetSpace_eq s.E r
  have hk_lt_F : k < Module.finrank ℂ F := by rw [hF_dim]; exact Nat.lt_of_succ_le hk_le
  have hE'_dim : 2 ≤ Module.finrank ℂ E' := two_le_finrank_extSpace F h2k hk_lt_F
  have hDf_pos : 0 < D_fiber := by
    dsimp [D_fiber]
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos M) s.L_pos) ?_) ?_
    · exact Nat.one_le_pow _ 2 (by omega)
    · exact Nat.one_le_pow _ _ (by have := s.two_le_finrank; omega)
  have hD_pos : 0 < D := Nat.mul_pos (Nat.succ_pos M) hDf_pos
  { L := k * B
    E := E'
    B := B
    M := M
    k := k
    D_fiber := D_fiber
    D := D
    T := 2 * (k * B)
    L_pos := hL'_pos
    two_le_finrank := hE'_dim
    B_pos := hB_pos
    M_pos := h1M
    two_le_k := h2k
    D_pos := hD_pos }

/-- Recursive hierarchy of stages `stageData j` (`j = 0, 1, 2, ...`). -/
noncomputable def stageData : ℕ → StageData
  | 0 =>
    { L := 1
      E := (⊤ : Submodule ℂ (Vec 1))
      B := 1
      M := 1
      k := 2
      D_fiber := 16
      D := 32
      T := 0
      L_pos := by omega
      two_le_finrank := stage_finrank_top_one
      B_pos := by omega
      M_pos := by omega
      two_le_k := by omega
      D_pos := by omega }
  | j + 1 => nextStage j (stageData j)

lemma stageData_zero_T : (stageData 0).T = 0 := rfl

lemma stageData_succ_bounds (j : ℕ) :
    2 * (stageData j).T ≤ (stageData (j + 1)).M ∧
      (stageData (j + 1)).B = 8 * (stageData (j + 1)).M ∧
      (stageData (j + 1)).L = (stageData (j + 1)).k * (stageData (j + 1)).B ∧
      (stageData (j + 1)).T = 2 * (stageData (j + 1)).L ∧
      (j + 1) ^ 3 * (stageData (j + 1)).D ^ 2 ≤ (stageData (j + 1)).k := by
  have hSpec := stageMult_spec j (stageData j)
  refine ⟨hSpec.2.2.2.1, ?_, rfl, rfl, hSpec.2.2.2.2.2.2⟩
  dsimp [stageData, nextStage]
  ring

lemma stageData_T_lt_succ (j : ℕ) : (stageData j).T < (stageData (j + 1)).T := by
  have hb := stageData_succ_bounds j
  have hM : 0 < (stageData (j + 1)).M := (stageData (j + 1)).M_pos
  have hk : 2 ≤ (stageData (j + 1)).k := (stageData (j + 1)).two_le_k
  nlinarith

lemma stageData_T_strictMono : StrictMono (fun j => (stageData j).T) :=
  strictMono_nat_of_lt_succ stageData_T_lt_succ

lemma stageData_stage_bounds (j : ℕ) (hj : 0 < j) :
    (stageData (j - 1)).T ≤ (stageData j).M ∧
      (stageData j).M ≤ (stageData j).T ∧
      1 ≤ (stageData j).B ∧
      (stageData j).B ≤ 32 * ((stageData j).M - (stageData (j - 1)).T) := by
  cases j with
  | zero => omega
  | succ j' =>
    have hb := stageData_succ_bounds j'
    have hk : 2 ≤ (stageData (j' + 1)).k := (stageData (j' + 1)).two_le_k
    have hB : 0 < (stageData (j' + 1)).B := (stageData (j' + 1)).B_pos
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, ?_, hB, ?_⟩
    · nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.1]
    · have hM_diff : (stageData (j' + 1)).M ≤ 2 * ((stageData (j' + 1)).M - (stageData j').T) := by
        omega
      omega

/-- Intersection fiber `H_fiber n := ⨅ j, windowFiber (stageData j).E n`. -/
noncomputable def H_fiber (n : ℕ) : Submodule ℂ (Vec n) :=
  ⨅ j : ℕ, windowFiber (stageData j).E n

lemma windowFiber_stage_succ_le (j n : ℕ) :
    windowFiber (stageData (j + 1)).E n ≤ windowFiber (stageData j).E n := by
  dsimp only [stageData, nextStage]
  exact (windowFiber_mono _ _ (extSpace_le_packetSpace _ _) n).trans
    (windowFiber_mono _ _ le_rfl n)

lemma windowFiber_stage_antitone (n : ℕ) :
    Antitone (fun j => windowFiber (stageData j).E n) :=
  antitone_nat_of_succ_le fun j => windowFiber_stage_succ_le j n

/-- Every finite-dimensional antitone chain stabilizes at its minimum finrank stage. -/
private lemma H_fiber_eq_windowFiber_stage (n : ℕ) :
    ∃ j₀ : ℕ, H_fiber n = windowFiber (stageData j₀).E n := by
  let S : Set ℕ := Set.range (fun j => Module.finrank ℂ (windowFiber (stageData j).E n))
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨j₀, hj₀⟩ := Nat.sInf_mem hne
  dsimp only at hj₀
  refine ⟨j₀, ?_⟩
  refine le_antisymm (iInf_le _ j₀) (le_iInf fun j => ?_)
  by_cases hj : j ≤ j₀
  · exact windowFiber_stage_antitone n hj
  · have hj' : j₀ ≤ j := Nat.le_of_not_le hj
    have hle : windowFiber (stageData j).E n ≤ windowFiber (stageData j₀).E n :=
      windowFiber_stage_antitone n hj'
    have hrank_le : Module.finrank ℂ (windowFiber (stageData j).E n) ≤
        Module.finrank ℂ (windowFiber (stageData j₀).E n) :=
      Submodule.finrank_mono hle
    have hrank_ge : Module.finrank ℂ (windowFiber (stageData j₀).E n) ≤
        Module.finrank ℂ (windowFiber (stageData j).E n) := by
      rw [hj₀]
      exact Nat.sInf_le ⟨j, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hrank_le hrank_ge)).symm.le

theorem H_fiber_le_windowFiber (j n : ℕ) :
    H_fiber n ≤ windowFiber (stageData j).E n :=
  iInf_le _ j

theorem H_fiber_ne_bot (n : ℕ) : H_fiber n ≠ ⊥ := by
  obtain ⟨j₀, hj₀⟩ := H_fiber_eq_windowFiber_stage n
  rw [hj₀]
  exact windowFiber_ne_bot (stageData j₀).E
    (fun hbot => by
      have h2 := (stageData j₀).two_le_finrank
      rw [hbot, finrank_bot] at h2
      omega)
    (stageData j₀).L_pos n

theorem H_fiber_zero_eq_top : H_fiber 0 = ⊤ := by
  have hdim : Module.finrank ℂ (Vec 0) = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  exact Submodule.eq_top_of_finrank_eq (by
    have hle : Module.finrank ℂ (H_fiber 0) ≤ 1 := by
      simpa [hdim] using (H_fiber 0).finrank_le
    have hne : Module.finrank ℂ (H_fiber 0) ≠ 0 := fun h0 =>
      H_fiber_ne_bot 0 (Submodule.finrank_eq_zero.mp h0)
    omega)

theorem H_fiber_add_le_tprodSpan (m n : ℕ) :
    H_fiber (m + n) ≤ tprodSpan (H_fiber m) (H_fiber n) := by
  obtain ⟨jm, hjm⟩ := H_fiber_eq_windowFiber_stage m
  obtain ⟨jn, hjn⟩ := H_fiber_eq_windowFiber_stage n
  let j := max jm jn
  have hm : windowFiber (stageData j).E m = H_fiber m :=
    le_antisymm (hjm ▸ windowFiber_stage_antitone m (le_max_left jm jn)) (H_fiber_le_windowFiber j m)
  have hn : windowFiber (stageData j).E n = H_fiber n :=
    le_antisymm (hjn ▸ windowFiber_stage_antitone n (le_max_right jm jn)) (H_fiber_le_windowFiber j n)
  calc
    H_fiber (m + n) ≤ windowFiber (stageData j).E (m + n) := H_fiber_le_windowFiber j (m + n)
    _ ≤ tprodSpan (windowFiber (stageData j).E m) (windowFiber (stageData j).E n) :=
        windowFiber_add_le_tprodSpan (stageData j).E m n
    _ = tprodSpan (H_fiber m) (H_fiber n) := by rw [hm, hn]

theorem finrank_H_fiber_le_stage (j l : ℕ) :
    Module.finrank ℂ (H_fiber l) ≤
      (stageData j).L * 2 ^ (2 * (stageData j).L) *
        (Module.finrank ℂ (stageData j).E) ^ (l / (stageData j).L) := by
  refine (Submodule.finrank_mono (H_fiber_le_windowFiber j l)).trans ?_
  exact finrank_windowFiber_le (stageData j).E (stageData j).L_pos
    (by have := (stageData j).two_le_finrank; omega) l

theorem finrank_H_fiber_le_D_fiber (j l : ℕ) (hl : l ≤ (stageData (j + 1)).M) :
    Module.finrank ℂ (H_fiber l) ≤ (stageData (j + 1)).D_fiber := by
  have h1 := finrank_H_fiber_le_stage j l
  have hM_eq : (stageData (j + 1)).M = stageMult j (stageData j) * (stageData j).L := rfl
  have hDf_eq : (stageData (j + 1)).D_fiber =
      ((stageData (j + 1)).M + 1) * (stageData j).L * 2 ^ (2 * (stageData j).L) *
        (Module.finrank ℂ (stageData j).E) ^ stageMult j (stageData j) := rfl
  have hdiv : l / (stageData j).L ≤ stageMult j (stageData j) := by
    calc
      l / (stageData j).L ≤ (stageData (j + 1)).M / (stageData j).L := Nat.div_le_div_right hl
      _ = stageMult j (stageData j) := by
          rw [hM_eq, Nat.mul_div_cancel _ (stageData j).L_pos]
  have hq : 1 ≤ Module.finrank ℂ (stageData j).E := by
    have := (stageData j).two_le_finrank; omega
  have hpow : (Module.finrank ℂ (stageData j).E) ^ (l / (stageData j).L) ≤
      (Module.finrank ℂ (stageData j).E) ^ stageMult j (stageData j) :=
    Nat.pow_le_pow_right hq hdiv
  have hL_le : (stageData j).L ≤ ((stageData (j + 1)).M + 1) * (stageData j).L :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [hDf_eq]
  calc
    Module.finrank ℂ (H_fiber l)
        ≤ (stageData j).L * 2 ^ (2 * (stageData j).L) *
            (Module.finrank ℂ (stageData j).E) ^ (l / (stageData j).L) := h1
    _ ≤ ((stageData (j + 1)).M + 1) * (stageData j).L * 2 ^ (2 * (stageData j).L) *
          (Module.finrank ℂ (stageData j).E) ^ stageMult j (stageData j) := by
        gcongr

theorem sum_finrank_H_fiber_le_D (j : ℕ) :
    ∑ l ∈ Finset.range ((stageData (j + 1)).M + 1), Module.finrank ℂ (H_fiber l) ≤
      (stageData (j + 1)).D := by
  have hD_eq : (stageData (j + 1)).D =
      ((stageData (j + 1)).M + 1) * (stageData (j + 1)).D_fiber := rfl
  calc
    ∑ l ∈ Finset.range ((stageData (j + 1)).M + 1), Module.finrank ℂ (H_fiber l)
        ≤ ∑ _l ∈ Finset.range ((stageData (j + 1)).M + 1), (stageData (j + 1)).D_fiber := by
          refine Finset.sum_le_sum fun l hl => ?_
          exact finrank_H_fiber_le_D_fiber j l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    _ = (stageData (j + 1)).D := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hD_eq]

end StageHierarchy

/-! ## Section 4: Piecewise-Linear Concave Weight `gWeight : ℕ → ℝ` -/

section ConcaveWeight

open Filter
open scoped Topology

private lemma stageBoundary_unbounded (n : ℕ) : ∃ j : ℕ, n < (stageData j).T := by
  have h (j : ℕ) : j ≤ (stageData j).T := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (stageData j).T < (stageData (j + 1)).T := stageData_T_lt_succ j
      omega
  exact ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (h (n + 1))⟩

/-- First stage index `j` such that `n < (stageData j).T` (always `≥ 1`). -/
noncomputable def stageEndIndex (n : ℕ) : ℕ :=
  Nat.find (stageBoundary_unbounded n)

private lemma lt_stageEndIndex_T (n : ℕ) : n < (stageData (stageEndIndex n)).T :=
  Nat.find_spec (stageBoundary_unbounded n)

private lemma stageEndIndex_le {n j : ℕ} (hn : n < (stageData j).T) : stageEndIndex n ≤ j :=
  Nat.find_min' (stageBoundary_unbounded n) hn

private lemma stageEndIndex_pos (n : ℕ) : 0 < stageEndIndex n := by
  by_contra h
  have hzero : stageEndIndex n = 0 := Nat.eq_zero_of_not_pos h
  have hlt := lt_stageEndIndex_T n
  rw [hzero, stageData_zero_T] at hlt
  omega

private lemma stageEndIndex_mono : Monotone stageEndIndex := fun _ _ hmn =>
  stageEndIndex_le (hmn.trans_lt (lt_stageEndIndex_T _))

private lemma stageEndIndex_tendsto : Tendsto stageEndIndex atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun j => ⟨(stageData j).T, fun n hn => ?_⟩
  by_contra h
  have hle : stageEndIndex n ≤ j := (Nat.lt_of_not_ge h).le
  exact (not_lt_of_ge ((stageData_T_strictMono.monotone hle).trans hn)) (lt_stageEndIndex_T n)

/-- Slope of `gWeight` on the stage interval `[(stageData j).T, (stageData (j + 1)).T)`. -/
noncomputable def stageSlope (j : ℕ) : ℝ :=
  1 / ((j : ℝ) + 1)

private lemma stageSlope_pos (j : ℕ) : 0 < stageSlope j := by
  unfold stageSlope; positivity

private lemma stageSlope_antitone : Antitone stageSlope := by
  intro i j hij
  unfold stageSlope
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma stageSlope_tendsto : Tendsto stageSlope atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp h).congr' (Filter.Eventually.of_forall fun j => by
    simp [stageSlope, one_div])

/-- Discrete slope at unit step `[i, i + 1)`. -/
private noncomputable def stepSlope (i : ℕ) : ℝ :=
  stageSlope (stageEndIndex i - 1)

private lemma stepSlope_nonneg (i : ℕ) : 0 ≤ stepSlope i :=
  (stageSlope_pos _).le

private lemma stepSlope_antitone : Antitone stepSlope := fun _ _ hmn =>
  stageSlope_antitone (Nat.sub_le_sub_right (stageEndIndex_mono hmn) 1)

private lemma stepSlope_eq_of_interval {j i : ℕ}
    (hlo : (stageData j).T ≤ i) (hhi : i < (stageData (j + 1)).T) :
    stepSlope i = stageSlope j := by
  have hle : stageEndIndex i ≤ j + 1 := stageEndIndex_le hhi
  have hge : j + 1 ≤ stageEndIndex i := by
    by_contra hlt
    have hle' : stageEndIndex i ≤ j := by omega
    have hT := (stageData_T_strictMono.monotone hle').trans hlo
    exact not_lt_of_ge hT (lt_stageEndIndex_T i)
  have heq : stageEndIndex i = j + 1 := le_antisymm hle hge
  simp [stepSlope, heq]

/-- Concave piecewise-linear weight `gWeight : ℕ → ℝ` obtained by integrating stage slopes `1/(j+1)`. -/
noncomputable def gWeight (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, stepSlope i

theorem gWeight_zero : gWeight 0 = 0 := by
  simp [gWeight]

theorem gWeight_nonneg (n : ℕ) : 0 ≤ gWeight n :=
  Finset.sum_nonneg fun i _ => stepSlope_nonneg i

theorem gWeight_mono : Monotone gWeight := fun _ _ hmn =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => stepSlope_nonneg _

theorem gWeight_subadd (a b : ℕ) : gWeight (a + b) ≤ gWeight a + gWeight b := by
  unfold gWeight
  rw [Finset.sum_range_add]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    stepSlope_antitone (by omega : i ≤ a + i))

theorem gWeight_div_tendsto_zero :
    Tendsto (fun n : ℕ => gWeight n / (n : ℝ)) atTop (𝓝 0) := by
  have hstep : Tendsto stepSlope atTop (𝓝 0) := by
    refine stageSlope_tendsto.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp stageEndIndex_tendsto (b + 1)
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  simpa [gWeight, div_eq_mul_inv, smul_eq_mul, mul_comm] using hstep.cesaro_smul

theorem gWeight_ge_div_stage (j n : ℕ) :
    ((min n (stageData (j + 1)).T : ℕ) : ℝ) / ((j : ℝ) + 1) ≤ gWeight n := by
  calc
    ((min n (stageData (j + 1)).T : ℕ) : ℝ) / ((j : ℝ) + 1)
        = ∑ _i ∈ Finset.range (min n (stageData (j + 1)).T), stageSlope j := by
          simp [stageSlope, div_eq_mul_inv]
    _ ≤ gWeight (min n (stageData (j + 1)).T) := by
        unfold gWeight
        refine Finset.sum_le_sum fun i hi => ?_
        have hiT : i < (stageData (j + 1)).T := (Finset.mem_range.mp hi).trans_le (min_le_right _ _)
        have hle : stageEndIndex i - 1 ≤ j := by
          have := stageEndIndex_le hiT; omega
        exact stageSlope_antitone hle
    _ ≤ gWeight n := gWeight_mono (min_le_left _ _)

theorem gWeight_interval_charge {j a b : ℕ}
    (ha : (stageData j).T ≤ a) (hab : a ≤ b) (hb : b ≤ (stageData (j + 1)).T) :
    gWeight b - gWeight a = ((b - a : ℕ) : ℝ) / ((j : ℝ) + 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico stepSlope hab
  unfold gWeight
  rw [← hsplit, add_sub_cancel_left]
  have hs : ∀ i ∈ Finset.Ico a b, stepSlope i = stageSlope j := fun i hi => by
    rw [Finset.mem_Ico] at hi
    exact stepSlope_eq_of_interval (ha.trans hi.1) (hi.2.trans_le hb)
  rw [Finset.sum_congr rfl hs]
  simp [stageSlope, div_eq_mul_inv]

private lemma gWeight_concave_shift {A Tcut Δ : ℕ} (hTA : Tcut ≤ A) :
    gWeight (A + Δ) - gWeight A ≤ gWeight (Tcut + Δ) - gWeight Tcut := by
  unfold gWeight
  rw [← Finset.sum_range_add_sum_Ico stepSlope (Nat.le_add_right A Δ), add_sub_cancel_left]
  rw [← Finset.sum_range_add_sum_Ico stepSlope (Nat.le_add_right Tcut Δ), add_sub_cancel_left]
  have hL_sum : ∑ i ∈ Finset.Ico A (A + Δ), stepSlope i =
      ∑ i ∈ Finset.range Δ, stepSlope (A + i) := by
    simpa [Nat.zero_add, add_comm] using (Finset.sum_Ico_add stepSlope 0 Δ A).symm
  have hR_sum : ∑ i ∈ Finset.Ico Tcut (Tcut + Δ), stepSlope i =
      ∑ i ∈ Finset.range Δ, stepSlope (Tcut + i) := by
    simpa [Nat.zero_add, add_comm] using (Finset.sum_Ico_add stepSlope 0 Δ Tcut).symm
  rw [hL_sum, hR_sum]
  refine Finset.sum_le_sum fun i _ => stepSlope_antitone (by omega : Tcut + i ≤ A + i)

private lemma gWeight_block_loss {ι : Type*} (s : Finset ι) (l : ι → ℕ)
    (Tcut A Δ : ℕ) (hTA : Tcut ≤ A)
    (hΔ : Δ ≤ ∑ i ∈ s, (l i - min (l i) Tcut)) :
    gWeight (A + Δ) - gWeight A ≤
      ∑ i ∈ s, (gWeight (l i) - gWeight (min (l i) Tcut)) := by
  classical
  induction s using Finset.induction generalizing A Δ with
  | empty =>
    simp at hΔ
    subst hΔ
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hΔ ⊢
    let da := l a - min (l a) Tcut
    let ds := ∑ i ∈ s, (l i - min (l i) Tcut)
    let Δ₁ := min Δ da
    let Δ₂ := Δ - Δ₁
    have hΔ_sum : A + Δ = (A + Δ₁) + Δ₂ := by
      dsimp [Δ₁, Δ₂]; omega
    have hΔ₂_le : Δ₂ ≤ ds := by
      dsimp [Δ₁, Δ₂, da, ds] at hΔ ⊢; omega
    have hstep1 : gWeight (A + Δ₁) - gWeight A ≤ gWeight (l a) - gWeight (min (l a) Tcut) := by
      by_cases h0 : Δ₁ = 0
      · rw [h0, add_zero, sub_self]
        exact sub_nonneg.mpr (gWeight_mono (min_le_left _ _))
      · have hda_pos : 0 < da := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (min_le_right _ _)
        have hT_le : Tcut ≤ l a := by
          by_contra hlt
          have hlt' : l a < Tcut := Nat.lt_of_not_le hlt
          have : da = 0 := by dsimp [da]; rw [min_eq_left hlt'.le, Nat.sub_self]
          omega
        have hmin_eq : min (l a) Tcut = Tcut := min_eq_right hT_le
        have hTΔ_le : Tcut + Δ₁ ≤ l a := by
          have : Δ₁ ≤ l a - Tcut := by dsimp [Δ₁, da]; rw [hmin_eq]; exact min_le_right _ _
          omega
        calc
          gWeight (A + Δ₁) - gWeight A
              ≤ gWeight (Tcut + Δ₁) - gWeight Tcut := gWeight_concave_shift hTA
          _ ≤ gWeight (l a) - gWeight (min (l a) Tcut) := by
              rw [hmin_eq]
              exact sub_le_sub_right (gWeight_mono hTΔ_le) _
    have hstep2 : gWeight ((A + Δ₁) + Δ₂) - gWeight (A + Δ₁) ≤
        ∑ i ∈ s, (gWeight (l i) - gWeight (min (l i) Tcut)) :=
      ih (A + Δ₁) Δ₂ (hTA.trans (Nat.le_add_right A Δ₁)) hΔ₂_le
    rw [hΔ_sum]
    linarith

theorem gWeight_product_loss_ge {n : ℕ} (l : Fin n → ℕ) (S Tcut : ℕ)
    (hS : S ≤ ∑ i : Fin n, l i) :
    (∑ i : Fin n, gWeight (min (l i) Tcut)) - gWeight (n * Tcut) ≤
      (∑ i : Fin n, gWeight (l i)) - gWeight S := by
  have hgoal : gWeight S - gWeight (n * Tcut) ≤
      ∑ i : Fin n, (gWeight (l i) - gWeight (min (l i) Tcut)) := by
    by_cases hST : S ≤ n * Tcut
    · have h1 : gWeight S - gWeight (n * Tcut) ≤ 0 := sub_nonpos.mpr (gWeight_mono hST)
      have h2 : 0 ≤ ∑ i : Fin n, (gWeight (l i) - gWeight (min (l i) Tcut)) :=
        Finset.sum_nonneg fun i _ => sub_nonneg.mpr (gWeight_mono (min_le_left _ _))
      exact h1.trans h2
    · have hnT_lt : n * Tcut < S := Nat.lt_of_not_le hST
      have hn_pos : 1 ≤ n := by
        by_contra hn0
        have hn : n = 0 := by omega
        subst hn
        simp at hS hnT_lt
        omega
      have hTA : Tcut ≤ n * Tcut := by
        calc
          Tcut = 1 * Tcut := (one_mul Tcut).symm
          _ ≤ n * Tcut := Nat.mul_le_mul_right Tcut hn_pos
      have hΔ : S - n * Tcut ≤ ∑ i : Fin n, (l i - min (l i) Tcut) := by
        have hsum_eq : ∑ i : Fin n, l i =
            (∑ i : Fin n, min (l i) Tcut) + ∑ i : Fin n, (l i - min (l i) Tcut) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := min_le_left (l i) Tcut
          omega
        have hsum_min : ∑ i : Fin n, min (l i) Tcut ≤ n * Tcut := by
          calc
            ∑ i : Fin n, min (l i) Tcut ≤ ∑ _i : Fin n, Tcut :=
                Finset.sum_le_sum fun i _ => min_le_right (l i) Tcut
            _ = n * Tcut := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      have hA_eq : n * Tcut + (S - n * Tcut) = S := by omega
      have hb := gWeight_block_loss Finset.univ l Tcut (n * Tcut) (S - n * Tcut) hTA hΔ
      rwa [hA_eq] at hb
  rw [Finset.sum_sub_distrib] at hgoal
  linarith

theorem gWeight_rational (n : ℕ) : ∃ q : ℚ, gWeight n = (q : ℝ) := by
  let slopeQ : ℕ → ℚ := fun i => (1 : ℚ) / (((stageEndIndex i - 1 : ℕ) : ℚ) + 1)
  refine ⟨∑ i ∈ Finset.range n, slopeQ i, ?_⟩
  unfold gWeight stepSlope stageSlope
  push_cast
  refine Finset.sum_congr rfl fun i _ => by simp [slopeQ]

end ConcaveWeight


/-- Equivalence between `Word m × Word n` and `Word (m + n)`. -/
def appendWordEquiv (m n : ℕ) : Word m × Word n ≃ Word (m + n) where
  toFun p := appendWord p.1 p.2
  invFun w := splitWord w
  left_inv p := splitWord_appendWord p.1 p.2
  right_inv w := appendWord_splitWord w

@[simp]
lemma tprod_ofLp {m n : ℕ} (u : Vec m) (v : Vec n) (w : Word (m + n)) :
    (tprod u v).ofLp w = u.ofLp (splitWord w).1 * v.ofLp (splitWord w).2 := rfl

@[simp]
lemma tprod_zero_left {m n : ℕ} (v : Vec n) : tprod (0 : Vec m) v = 0 := by
  ext w; simp

@[simp]
lemma tprod_zero_right {m n : ℕ} (u : Vec m) : tprod u (0 : Vec n) = 0 := by
  ext w; simp

lemma tprod_neg_left {m n : ℕ} (u : Vec m) (v : Vec n) :
    tprod (-u) v = -tprod u v := by
  ext w; simp

lemma tprod_neg_right {m n : ℕ} (u : Vec m) (v : Vec n) :
    tprod u (-v) = -tprod u v := by
  ext w; simp

lemma tprod_sub_left {m n : ℕ} (u₁ u₂ : Vec m) (v : Vec n) :
    tprod (u₁ - u₂) v = tprod u₁ v - tprod u₂ v := by
  ext w; simp [sub_mul]

lemma tprod_sub_right {m n : ℕ} (u : Vec m) (v₁ v₂ : Vec n) :
    tprod u (v₁ - v₂) = tprod u v₁ - tprod u v₂ := by
  ext w; simp [mul_sub]

/-! ## Section 2: `GradedHilbertData` & Graded Orthogonal Projection Multiplication -/

/-- Graded Hilbert subspaces of `Vec n` together with a subadditive monotone log-weight `g`. -/
structure GradedHilbertData where
  H : (n : ℕ) → Submodule ℂ (Vec n)
  H_zero : H 0 = ⊤
  H_ne_bot : ∀ n, H n ≠ ⊥
  H_mul : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)
  g : ℕ → ℝ
  g_zero : g 0 = 0
  g_nonneg : ∀ n, 0 ≤ g n
  g_mono : Monotone g
  g_subadd : ∀ a b, g (a + b) ≤ g a + g b

instance (D : GradedHilbertData) (n : ℕ) : FiniteDimensional ℂ (D.H n) :=
  inferInstance

instance (D : GradedHilbertData) (n : ℕ) : CompleteSpace (D.H n) :=
  FiniteDimensional.complete ℂ (D.H n)

instance (D : GradedHilbertData) (n : ℕ) : (D.H n).HasOrthogonalProjection :=
  inferInstance

/-- Cast a vector in `Vec a` along a degree equality `a = b`. -/
def castVec {a b : ℕ} (h : a = b) (x : Vec a) : Vec b := h ▸ x

@[simp]
lemma castVec_rfl {a : ℕ} (x : Vec a) : castVec (rfl : a = a) x = x := rfl

lemma castVec_ofLp {a b : ℕ} (h : a = b) (x : Vec a) (w : Word b) :
    (castVec h x).ofLp w = x.ofLp (w ∘ Fin.cast h) := by
  subst h; rfl

@[simp]
lemma norm_castVec {a b : ℕ} (h : a = b) (x : Vec a) : ‖castVec h x‖ = ‖x‖ := by
  subst h; rfl

lemma castVec_add {a b : ℕ} (h : a = b) (x y : Vec a) :
    castVec h (x + y) = castVec h x + castVec h y := by
  subst h; rfl

lemma castVec_smul {a b : ℕ} (h : a = b) (c : ℂ) (x : Vec a) :
    castVec h (c • x) = c • castVec h x := by
  subst h; rfl

@[simp]
lemma castVec_zero {a b : ℕ} (h : a = b) : castVec h (0 : Vec a) = 0 := by
  subst h; rfl

lemma castVec_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : Vec a) :
    castVec h₂ (castVec h₁ x) = castVec (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Cast an element of `D.H a` along a degree equality `a = b`. -/
def castSub {D : GradedHilbertData} {a b : ℕ} (h : a = b) (u : D.H a) : D.H b :=
  ⟨castVec h (u : Vec a), by subst h; exact u.2⟩

@[simp]
lemma coe_castSub {D : GradedHilbertData} {a b : ℕ} (h : a = b) (u : D.H a) :
    ((castSub h u : D.H b) : Vec b) = castVec h (u : Vec a) := rfl

@[simp]
lemma castSub_rfl {D : GradedHilbertData} {a : ℕ} (u : D.H a) :
    castSub (rfl : a = a) u = u := rfl

lemma castSub_add {D : GradedHilbertData} {a b : ℕ} (h : a = b) (u v : D.H a) :
    castSub h (u + v) = castSub h u + castSub h v := by
  subst h; rfl

lemma castSub_smul {D : GradedHilbertData} {a b : ℕ} (h : a = b) (c : ℂ) (u : D.H a) :
    castSub h (c • u) = c • castSub h u := by
  subst h; rfl

@[simp]
lemma castSub_zero {D : GradedHilbertData} {a b : ℕ} (h : a = b) :
    castSub h (0 : D.H a) = 0 := by
  subst h; rfl

lemma castSub_trans {D : GradedHilbertData} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (u : D.H a) :
    castSub h₂ (castSub h₁ u) = castSub (h₁.trans h₂) u := by
  subst h₁; subst h₂; rfl

lemma castSub_eq_iff {D : GradedHilbertData} {a b : ℕ} (h : a = b) (u : D.H a) (v : D.H b) :
    castSub h u = v ↔ u = castSub h.symm v := by
  subst h; rfl

lemma castSub_orthogonalProjectionOnto {D : GradedHilbertData} {a b : ℕ} (h : a = b) (x : Vec a) :
    castSub h ((D.H a).orthogonalProjectionOnto x) = (D.H b).orthogonalProjectionOnto (castVec h x) := by
  subst h; rfl

/-- Graded orthogonal projection multiplication `D.H m × D.H n → D.H (m + n)`. -/
noncomputable def hMul {D : GradedHilbertData} {m n : ℕ} (u : D.H m) (v : D.H n) : D.H (m + n) :=
  (D.H (m + n)).orthogonalProjectionOnto (tprod (u : Vec m) (v : Vec n))

lemma norm_hMul_le {D : GradedHilbertData} {m n : ℕ} (u : D.H m) (v : D.H n) :
    ‖((hMul u v : D.H (m + n)) : Vec (m + n))‖ ≤ ‖(u : Vec m)‖ * ‖(v : Vec n)‖ := by
  dsimp [hMul]
  have hle : ‖(D.H (m + n)).orthogonalProjectionOnto (tprod (u : Vec m) (v : Vec n))‖ ≤
      ‖tprod (u : Vec m) (v : Vec n)‖ :=
    ((D.H (m + n)).orthogonalProjectionOnto.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (D.H (m + n)).orthogonalProjectionOnto_norm_le)
  exact hle.trans_eq (norm_tprod _ _)

lemma hMul_add_left {D : GradedHilbertData} {m n : ℕ} (u₁ u₂ : D.H m) (v : D.H n) :
    hMul (u₁ + u₂) v = hMul u₁ v + hMul u₂ v := by
  dsimp [hMul]
  simp only [tprod_add_left, map_add]

lemma hMul_add_right {D : GradedHilbertData} {m n : ℕ} (u : D.H m) (v₁ v₂ : D.H n) :
    hMul u (v₁ + v₂) = hMul u v₁ + hMul u v₂ := by
  dsimp [hMul]
  simp only [tprod_add_right, map_add]

lemma hMul_smul_left {D : GradedHilbertData} {m n : ℕ} (c : ℂ) (u : D.H m) (v : D.H n) :
    hMul (c • u) v = c • hMul u v := by
  dsimp [hMul]
  simp only [tprod_smul_left, map_smul]

lemma hMul_smul_right {D : GradedHilbertData} {m n : ℕ} (c : ℂ) (u : D.H m) (v : D.H n) :
    hMul u (c • v) = c • hMul u v := by
  dsimp [hMul]
  simp only [tprod_smul_right, map_smul]

@[simp]
lemma hMul_zero_left {D : GradedHilbertData} {m n : ℕ} (v : D.H n) :
    hMul (0 : D.H m) v = 0 := by
  dsimp [hMul]; simp

@[simp]
lemma hMul_zero_right {D : GradedHilbertData} {m n : ℕ} (u : D.H m) :
    hMul u (0 : D.H n) = 0 := by
  dsimp [hMul]; simp

lemma tprod_mem_orthogonal_left {m n : ℕ} {U : Submodule ℂ (Vec m)} {W : Submodule ℂ (Vec n)}
    {z : Vec m} (hz : z ∈ Uᗮ) (w : Vec n) :
    tprod z w ∈ (tprodSpan U W)ᗮ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨u, hu, v, _, rfl⟩
    rw [inner_tprod, hz u hu, zero_mul]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

lemma tprod_mem_orthogonal_right {m n : ℕ} {U : Submodule ℂ (Vec m)} {W : Submodule ℂ (Vec n)}
    (u : Vec m) {z : Vec n} (hz : z ∈ Wᗮ) :
    tprod u z ∈ (tprodSpan U W)ᗮ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨u', _, v, hv, rfl⟩
    rw [inner_tprod, hz v hv, mul_zero]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- If `z ⊥ D.H m`, then `tprod z w ⊥ D.H (m + n)`. -/
lemma orth_tprod_left {D : GradedHilbertData} {m n : ℕ} {z : Vec m}
    (hz : z ∈ (D.H m)ᗮ) (w : Vec n) :
    tprod z w ∈ (D.H (m + n))ᗮ :=
  Submodule.orthogonal_le (D.H_mul m n) (tprod_mem_orthogonal_left hz w)

/-- If `z ⊥ D.H n`, then `tprod u z ⊥ D.H (m + n)`. -/
lemma orth_tprod_right {D : GradedHilbertData} {m n : ℕ} (u : Vec m) {z : Vec n}
    (hz : z ∈ (D.H n)ᗮ) :
    tprod u z ∈ (D.H (m + n))ᗮ :=
  Submodule.orthogonal_le (D.H_mul m n) (tprod_mem_orthogonal_right u hz)

/-- Projecting onto `D.H m` before tensoring on the left does not affect projection onto `D.H (m + n)`. -/
lemma proj_tprod_proj_left (D : GradedHilbertData) {m n : ℕ} (x : Vec m) (w : Vec n) :
    (D.H (m + n)).orthogonalProjectionOnto
        (tprod ((D.H m).orthogonalProjectionOnto x : Vec m) w) =
      (D.H (m + n)).orthogonalProjectionOnto (tprod x w) := by
  have hz : x - ((D.H m).orthogonalProjectionOnto x : Vec m) ∈ (D.H m)ᗮ :=
    (D.H m).sub_starProjection_mem_orthogonal x
  have hdiff : tprod x w - tprod ((D.H m).orthogonalProjectionOnto x : Vec m) w =
      tprod (x - ((D.H m).orthogonalProjectionOnto x : Vec m)) w :=
    (tprod_sub_left _ _ _).symm
  have horth : (D.H (m + n)).orthogonalProjectionOnto
      (tprod (x - ((D.H m).orthogonalProjectionOnto x : Vec m)) w) = 0 :=
    (D.H (m + n)).orthogonalProjectionOnto_apply_of_mem_orthogonal (orth_tprod_left hz w)
  rw [← hdiff, map_sub, sub_eq_zero] at horth
  exact horth.symm

/-- Projecting onto `D.H m` before tensoring on the left (in `starProjection` form). -/
lemma proj_tprod_star_left (D : GradedHilbertData) {m n : ℕ} (x : Vec m) (w : Vec n) :
    (D.H (m + n)).orthogonalProjectionOnto (tprod ((D.H m).starProjection x) w) =
      (D.H (m + n)).orthogonalProjectionOnto (tprod x w) := by
  rw [Submodule.starProjection_apply]
  exact proj_tprod_proj_left D x w

/-- Projecting onto `D.H n` before tensoring on the right does not affect projection onto `D.H (m + n)`. -/
lemma proj_tprod_proj_right (D : GradedHilbertData) {m n : ℕ} (u : Vec m) (y : Vec n) :
    (D.H (m + n)).orthogonalProjectionOnto
        (tprod u ((D.H n).orthogonalProjectionOnto y : Vec n)) =
      (D.H (m + n)).orthogonalProjectionOnto (tprod u y) := by
  have hz : y - ((D.H n).orthogonalProjectionOnto y : Vec n) ∈ (D.H n)ᗮ :=
    (D.H n).sub_starProjection_mem_orthogonal y
  have hdiff : tprod u y - tprod u ((D.H n).orthogonalProjectionOnto y : Vec n) =
      tprod u (y - ((D.H n).orthogonalProjectionOnto y : Vec n)) :=
    (tprod_sub_right _ _ _).symm
  have horth : (D.H (m + n)).orthogonalProjectionOnto
      (tprod u (y - ((D.H n).orthogonalProjectionOnto y : Vec n))) = 0 :=
    (D.H (m + n)).orthogonalProjectionOnto_apply_of_mem_orthogonal (orth_tprod_right u hz)
  rw [← hdiff, map_sub, sub_eq_zero] at horth
  exact horth.symm

/-- Projecting onto `D.H n` before tensoring on the right (in `starProjection` form). -/
lemma proj_tprod_star_right (D : GradedHilbertData) {m n : ℕ} (u : Vec m) (y : Vec n) :
    (D.H (m + n)).orthogonalProjectionOnto (tprod u ((D.H n).starProjection y)) =
      (D.H (m + n)).orthogonalProjectionOnto (tprod u y) := by
  rw [Submodule.starProjection_apply]
  exact proj_tprod_proj_right D u y

/-- Associativity of bare tensor product `tprod` along `Nat.add_assoc`. -/
lemma tprod_assoc {m n k : ℕ} (a : Vec m) (b : Vec n) (c : Vec k) :
    castVec (Nat.add_assoc m n k) (tprod (tprod a b) c) = tprod a (tprod b c) := by
  ext w
  rw [castVec_ofLp]
  simp only [tprod_ofLp, splitWord, Function.comp_apply]
  have h1 : ∀ i : Fin m, Fin.cast (Nat.add_assoc m n k)
      (Fin.castAdd k (Fin.castAdd n i)) = Fin.castAdd (n + k) i := fun i => by
    ext; simp
  have h2 : ∀ j : Fin n, Fin.cast (Nat.add_assoc m n k)
      (Fin.castAdd k (Fin.natAdd m j)) = Fin.natAdd m (Fin.castAdd k j) := fun j => by
    ext; simp
  have h3 : ∀ l : Fin k, Fin.cast (Nat.add_assoc m n k)
      (Fin.natAdd (m + n) l) = Fin.natAdd m (Fin.natAdd n l) := fun l => by
    ext; simp; omega
  have hw1 : (fun i : Fin m => w (Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.castAdd n i)))) =
      (fun i : Fin m => w (Fin.castAdd (n + k) i)) := funext fun i => congrArg w (h1 i)
  have hw2 : (fun j : Fin n => w (Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.natAdd m j)))) =
      (fun j : Fin n => w (Fin.natAdd m (Fin.castAdd k j))) := funext fun j => congrArg w (h2 j)
  have hw3 : (fun l : Fin k => w (Fin.cast (Nat.add_assoc m n k) (Fin.natAdd (m + n) l))) =
      (fun l : Fin k => w (Fin.natAdd m (Fin.natAdd n l))) := funext fun l => congrArg w (h3 l)
  rw [hw1, hw2, hw3, mul_assoc]

/-- Associativity of graded orthogonal projection multiplication `hMul`. -/
theorem hMul_assoc {D : GradedHilbertData} {m n k : ℕ}
    (a : D.H m) (b : D.H n) (c : D.H k) :
    castSub (Nat.add_assoc m n k) (hMul (hMul a b) c) = hMul a (hMul b c) := by
  dsimp [hMul]
  rw [proj_tprod_star_left D (tprod (a : Vec m) (b : Vec n)) (c : Vec k)]
  rw [proj_tprod_star_right D (a : Vec m) (tprod (b : Vec n) (c : Vec k))]
  rw [castSub_orthogonalProjectionOnto, tprod_assoc]

/-- Graded identity vector in `D.H 0`. -/
noncomputable def hOne (D : GradedHilbertData) : D.H 0 :=
  ⟨WithLp.toLp 2 (fun _ : Word 0 => (1 : ℂ)), by rw [D.H_zero]; trivial⟩

lemma norm_hOne (D : GradedHilbertData) : ‖((hOne D : D.H 0) : Vec 0)‖ = 1 := by
  have hsq : ‖((hOne D : D.H 0) : Vec 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have huniq : (Finset.univ : Finset (Word 0)) = {Fin.elim0} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]
    simp [hOne]
  have hnn : 0 ≤ ‖((hOne D : D.H 0) : Vec 0)‖ := norm_nonneg _
  nlinarith

lemma tprod_hOne_left (D : GradedHilbertData) {n : ℕ} (x : Vec n) :
    castVec (Nat.zero_add n) (tprod ((hOne D : D.H 0) : Vec 0) x) = x := by
  ext w
  rw [castVec_ofLp]
  simp only [tprod_ofLp, splitWord, Function.comp_apply, hOne, one_mul]
  exact congrArg (WithLp.ofLp x) (funext fun j => by simp)

lemma tprod_hOne_right (D : GradedHilbertData) {n : ℕ} (x : Vec n) :
    castVec (Nat.add_zero n) (tprod x ((hOne D : D.H 0) : Vec 0)) = x := by
  ext w
  rw [castVec_ofLp]
  simp only [tprod_ofLp, splitWord, Function.comp_apply, hOne, mul_one]
  exact congrArg (WithLp.ofLp x) (funext fun i => by simp)

lemma hMul_one_left {D : GradedHilbertData} {n : ℕ} (u : D.H n) :
    castSub (Nat.zero_add n) (hMul (hOne D) u) = u := by
  dsimp [hMul]
  rw [castSub_orthogonalProjectionOnto, tprod_hOne_left]
  exact (D.H n).orthogonalProjectionOnto_mem_subspace_eq_self u

lemma hMul_one_right {D : GradedHilbertData} {n : ℕ} (u : D.H n) :
    castSub (Nat.add_zero n) (hMul u (hOne D)) = u := by
  have ht : tprod (u : Vec n) ((hOne D : D.H 0) : Vec 0) = (u : Vec n) := by
    simpa [castVec] using tprod_hOne_right D (u : Vec n)
  dsimp [hMul]
  change (D.H n).orthogonalProjectionOnto (tprod (u : Vec n) ((hOne D : D.H 0) : Vec 0)) = u
  rw [ht]
  exact (D.H n).orthogonalProjectionOnto_mem_subspace_eq_self u

/-- Casted graded multiplication landing in an arbitrary target grade `s`. -/
noncomputable def hMulAt {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (u : D.H m) (v : D.H k) : D.H s :=
  if h : m + k = s then castSub h (hMul u v) else 0

lemma hMulAt_of_eq {D : GradedHilbertData} {s m k : ℕ} (h : m + k = s)
    (u : D.H m) (v : D.H k) :
    hMulAt s u v = castSub h (hMul u v) := dif_pos h

lemma norm_hMulAt_le {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (u : D.H m) (v : D.H k) :
    ‖((hMulAt s u v : D.H s) : Vec s)‖ ≤ ‖(u : Vec m)‖ * ‖(v : Vec k)‖ := by
  by_cases h : m + k = s
  · rw [hMulAt_of_eq h, coe_castSub, norm_castVec]
    exact norm_hMul_le u v
  · rw [hMulAt, dif_neg h, Submodule.coe_zero, norm_zero]
    positivity

lemma hMulAt_add_left {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (u₁ u₂ : D.H m) (v : D.H k) :
    hMulAt s (u₁ + u₂) v = hMulAt s u₁ v + hMulAt s u₂ v := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h, hMul_add_left, castSub_add]
  · simp [hMulAt, dif_neg h]

lemma hMulAt_add_right {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (u : D.H m) (v₁ v₂ : D.H k) :
    hMulAt s u (v₁ + v₂) = hMulAt s u v₁ + hMulAt s u v₂ := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h, hMul_add_right, castSub_add]
  · simp [hMulAt, dif_neg h]

lemma hMulAt_smul_left {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (c : ℂ) (u : D.H m) (v : D.H k) :
    hMulAt s (c • u) v = c • hMulAt s u v := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h, hMul_smul_left, castSub_smul]
  · simp [hMulAt, dif_neg h]

lemma hMulAt_smul_right {D : GradedHilbertData} (s : ℕ) {m k : ℕ}
    (c : ℂ) (u : D.H m) (v : D.H k) :
    hMulAt s u (c • v) = c • hMulAt s u v := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h, hMul_smul_right, castSub_smul]
  · simp [hMulAt, dif_neg h]

@[simp]
lemma hMulAt_zero_left {D : GradedHilbertData} (s m k : ℕ) (v : D.H k) :
    hMulAt s (0 : D.H m) v = 0 := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h]
  · simp [hMulAt, dif_neg h]

@[simp]
lemma hMulAt_zero_right {D : GradedHilbertData} (s m k : ℕ) (u : D.H m) :
    hMulAt s u (0 : D.H k) = 0 := by
  by_cases h : m + k = s
  · simp [hMulAt_of_eq h]
  · simp [hMulAt, dif_neg h]

lemma hMulAt_sum_left {D : GradedHilbertData} {ι : Type*} (S : Finset ι) (s m k : ℕ)
    (u : ι → D.H m) (v : D.H k) :
    hMulAt s (∑ i ∈ S, u i) v = ∑ i ∈ S, hMulAt s (u i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, hMulAt_add_left, ih, Finset.sum_insert ha]

lemma hMulAt_sum_right {D : GradedHilbertData} {ι : Type*} (S : Finset ι) (s m k : ℕ)
    (u : D.H m) (v : ι → D.H k) :
    hMulAt s u (∑ i ∈ S, v i) = ∑ i ∈ S, hMulAt s u (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, hMulAt_add_right, ih, Finset.sum_insert ha]

lemma castSub_hMulAt {D : GradedHilbertData} {a b : ℕ} (h : a = b) {m k : ℕ}
    (u : D.H m) (v : D.H k) :
    castSub h (hMulAt a u v) = hMulAt b u v := by
  subst h; rfl

lemma hMulAt_castSub_left {D : GradedHilbertData} (s : ℕ) {m m' k : ℕ} (h : m = m')
    (u : D.H m) (v : D.H k) :
    hMulAt s (castSub h u) v = hMulAt s u v := by
  subst h; rfl

lemma hMulAt_castSub_right {D : GradedHilbertData} (s : ℕ) {m k k' : ℕ} (h : k = k')
    (u : D.H m) (v : D.H k) :
    hMulAt s u (castSub h v) = hMulAt s u v := by
  subst h; rfl

/-- Ternary graded multiplication `hMulAt3 s a b c` in grade `s`. -/
noncomputable def hMulAt3 {D : GradedHilbertData} (s : ℕ) {i j k : ℕ}
    (a : D.H i) (b : D.H j) (c : D.H k) : D.H s :=
  if h : i + j + k = s then castSub h (hMul (hMul a b) c) else 0

lemma hMulAt_left_eq_hMulAt3 {D : GradedHilbertData} {s m k i j : ℕ}
    (hm : m + k = s) (hij : i + j = m)
    (a : D.H i) (b : D.H j) (c : D.H k) :
    hMulAt s (hMulAt m a b) c = hMulAt3 s a b c := by
  subst hm; subst hij
  simp only [hMulAt_of_eq rfl, castSub_rfl, hMulAt3, dif_pos rfl]

lemma hMulAt_right_eq_hMulAt3 {D : GradedHilbertData} {s i m j k : ℕ}
    (_hm : i + m = s) (hjk : j + k = m)
    (a : D.H i) (b : D.H j) (c : D.H k) :
    hMulAt s a (hMulAt m b c) = hMulAt3 s a b c := by
  have hs : i + j + k = s := by omega
  rw [hMulAt_of_eq hjk, hMulAt_castSub_right, hMulAt_of_eq (by omega : i + (j + k) = s),
    hMulAt3, dif_pos hs, ← hMul_assoc, castSub_trans]

/-! ## Section 3: Weighted `ℓ¹` Graded Banach Algebra `WeightedAlg D : Type` -/

/-- Weighted `ℓ¹` direct sum of graded Hilbert subspaces `D.H n` with weight `exp (D.g n)`. -/
structure WeightedAlg (D : GradedHilbertData) : Type where
  coeff : ∀ n : ℕ, D.H n
  summable_norm : Summable (fun n : ℕ => Real.exp (D.g n) * ‖(coeff n : Vec n)‖)

namespace WeightedAlg

open Finset.HasAntidiagonal

section WeightedAlgVars

variable {D : GradedHilbertData}

private lemma ext_coeff {a b : WeightedAlg D} (h : ∀ n : ℕ, a.coeff n = b.coeff n) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact funext h

private noncomputable def wZero (D : GradedHilbertData) : WeightedAlg D where
  coeff := fun _ => 0
  summable_norm := by simp

private noncomputable def wAdd (a b : WeightedAlg D) : WeightedAlg D where
  coeff := fun n => a.coeff n + b.coeff n
  summable_norm := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (a.summable_norm.add b.summable_norm)
    have htri : ‖((a.coeff n + b.coeff n : D.H n) : Vec n)‖ ≤
        ‖(a.coeff n : Vec n)‖ + ‖(b.coeff n : Vec n)‖ := norm_add_le _ _
    calc
      Real.exp (D.g n) * ‖((a.coeff n + b.coeff n : D.H n) : Vec n)‖
          ≤ Real.exp (D.g n) * (‖(a.coeff n : Vec n)‖ + ‖(b.coeff n : Vec n)‖) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ +
            Real.exp (D.g n) * ‖(b.coeff n : Vec n)‖ := mul_add _ _ _

private noncomputable def wNeg (a : WeightedAlg D) : WeightedAlg D where
  coeff := fun n => -a.coeff n
  summable_norm := by simpa [norm_neg] using a.summable_norm

private noncomputable def wSMul (c : ℂ) (a : WeightedAlg D) : WeightedAlg D where
  coeff := fun n => c • a.coeff n
  summable_norm := by
    simpa [norm_smul, mul_left_comm] using a.summable_norm.mul_left ‖c‖

private noncomputable def wOne (D : GradedHilbertData) : WeightedAlg D where
  coeff := fun n => match n with | 0 => hOne D | _ + 1 => 0
  summable_norm := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rcases n with _ | n
    · exact False.elim (hn (Finset.mem_singleton_self 0))
    · simp

private noncomputable def wMulCoeff (a b : WeightedAlg D) (s : ℕ) : D.H s :=
  ∑ p ∈ antidiagonal s, hMulAt s (a.coeff p.1) (b.coeff p.2)

private lemma mul_summable_aux (a b : WeightedAlg D) :
    Summable (fun s : ℕ => Real.exp (D.g s) * ‖(wMulCoeff a b s : Vec s)‖) := by
  let f : ℕ → ℝ := fun n => Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖
  let g : ℕ → ℝ := fun n => Real.exp (D.g n) * ‖(b.coeff n : Vec n)‖
  have hfg : Summable fun p : ℕ × ℕ => f p.1 * g p.2 :=
    a.summable_norm.mul_of_nonneg b.summable_norm
      (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hab : Summable (fun s : ℕ => ∑ p ∈ antidiagonal s, f p.1 * g p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hfg
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun s => ?_) hab
  have hnorm : ‖(wMulCoeff a b s : Vec s)‖ ≤
      ∑ p ∈ antidiagonal s, ‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖ := by
    change ‖((∑ p ∈ antidiagonal s, hMulAt s (a.coeff p.1) (b.coeff p.2) : D.H s) : Vec s)‖ ≤ _
    rw [Submodule.coe_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_hMulAt_le s _ _)
  calc
    Real.exp (D.g s) * ‖(wMulCoeff a b s : Vec s)‖
        ≤ Real.exp (D.g s) *
            ∑ p ∈ antidiagonal s, ‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖ :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = ∑ p ∈ antidiagonal s,
          Real.exp (D.g s) * (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ antidiagonal s, f p.1 * g p.2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsum : p.1 + p.2 = s := mem_antidiagonal.mp hp
        have hexp : Real.exp (D.g s) ≤ Real.exp (D.g p.1) * Real.exp (D.g p.2) := by
          rw [← Real.exp_add, Real.exp_le_exp, ← hsum]
          exact D.g_subadd p.1 p.2
        calc
          Real.exp (D.g s) * (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖)
              ≤ (Real.exp (D.g p.1) * Real.exp (D.g p.2)) *
                  (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖) :=
                mul_le_mul_of_nonneg_right hexp (by positivity)
          _ = f p.1 * g p.2 := by dsimp [f, g]; ring

private noncomputable def wMul (a b : WeightedAlg D) : WeightedAlg D where
  coeff := wMulCoeff a b
  summable_norm := mul_summable_aux a b

private lemma wMul_assoc_coeff (a b c : WeightedAlg D) (s : ℕ) :
    (wMul (wMul a b) c).coeff s = (wMul a (wMul b c)).coeff s := by
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)) ×ˢ Finset.range (s + 1)).filter
      fun t => t.1.1 + t.1.2 + t.2 = s
  have hL : (wMul (wMul a b) c).coeff s =
      ∑ t ∈ T, hMulAt3 s (a.coeff t.1.1) (b.coeff t.1.2) (c.coeff t.2) := by
    dsimp [wMul, wMulCoeff]
    simp only [hMulAt_sum_left]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨p, q⟩ _ => ((q.1, q.2), p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_sigma, mem_antidiagonal] at hpq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨⟨p₁a, p₁b⟩, ⟨q₁a, q₁b⟩⟩ h₁ ⟨⟨p₂a, p₂b⟩, ⟨q₂a, q₂b⟩⟩ h₂ heq
      simp only [Finset.mem_sigma, mem_antidiagonal] at h₁ h₂
      have hq1 : q₁a = q₂a := congrArg (fun t => t.1.1) heq
      have hq2 : q₁b = q₂b := congrArg (fun t => t.1.2) heq
      have hp2 : p₁b = p₂b := congrArg (fun t => t.2) heq
      subst hq1; subst hq2; subst hp2
      have hp1 : p₁a = p₂a := by omega
      subst hp1; rfl
    · intro ⟨⟨i, j⟩, k⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨(i + j, k), (i, j)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_sigma, mem_antidiagonal] at hpq
      exact hMulAt_left_eq_hMulAt3 hpq.1 hpq.2 _ _ _
  have hR : (wMul a (wMul b c)).coeff s =
      ∑ t ∈ T, hMulAt3 s (a.coeff t.1.1) (b.coeff t.1.2) (c.coeff t.2) := by
    dsimp [wMul, wMulCoeff]
    simp only [hMulAt_sum_right]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨p, q⟩ _ => ((p.1, q.1), q.2)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_sigma, mem_antidiagonal] at hpq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨⟨p₁a, p₁b⟩, ⟨q₁a, q₁b⟩⟩ h₁ ⟨⟨p₂a, p₂b⟩, ⟨q₂a, q₂b⟩⟩ h₂ heq
      simp only [Finset.mem_sigma, mem_antidiagonal] at h₁ h₂
      have hp1 : p₁a = p₂a := congrArg (fun t => t.1.1) heq
      have hq1 : q₁a = q₂a := congrArg (fun t => t.1.2) heq
      have hq2 : q₁b = q₂b := congrArg (fun t => t.2) heq
      subst hp1; subst hq1; subst hq2
      have hp2 : p₁b = p₂b := by omega
      subst hp2; rfl
    · intro ⟨⟨i, j⟩, k⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨(i, j + k), (j, k)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_sigma, mem_antidiagonal] at hpq
      exact hMulAt_right_eq_hMulAt3 hpq.1 hpq.2 _ _ _
  exact hL.trans hR.symm

noncomputable instance instRing : Ring (WeightedAlg D) where
  zero := wZero D
  add := wAdd
  neg := wNeg
  sub := fun a b => wAdd a (wNeg b)
  sub_eq_add_neg _ _ := rfl
  nsmul := fun n a => wSMul (n : ℂ) a
  nsmul_zero a := ext_coeff fun n => by
    change ((0 : ℕ) : ℂ) • a.coeff n = 0
    simp
  nsmul_succ n a := ext_coeff fun m => by
    change ((n + 1 : ℕ) : ℂ) • a.coeff m = (n : ℂ) • a.coeff m + a.coeff m
    push_cast
    rw [add_smul, one_smul]
  zsmul := fun z a => wSMul (z : ℂ) a
  zsmul_zero' a := ext_coeff fun n => by
    change ((0 : ℤ) : ℂ) • a.coeff n = 0
    simp
  zsmul_succ' n a := ext_coeff fun m => by
    change ((n.succ : ℤ) : ℂ) • a.coeff m = (n : ℂ) • a.coeff m + a.coeff m
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' n a := ext_coeff fun m => by
    change ((Int.negSucc n : ℤ) : ℂ) • a.coeff m = -(((n + 1 : ℕ) : ℂ) • a.coeff m)
    push_cast
    rw [neg_smul]
  add_assoc a b c := ext_coeff fun n => add_assoc (a.coeff n) (b.coeff n) (c.coeff n)
  zero_add a := ext_coeff fun n => zero_add (a.coeff n)
  add_zero a := ext_coeff fun n => add_zero (a.coeff n)
  neg_add_cancel a := ext_coeff fun n => neg_add_cancel (a.coeff n)
  add_comm a b := ext_coeff fun n => add_comm (a.coeff n) (b.coeff n)
  one := wOne D
  mul := wMul
  mul_assoc a b c := ext_coeff fun s => wMul_assoc_coeff a b c s
  one_mul a := ext_coeff fun s => by
    change (wMul (wOne D) a).coeff s = a.coeff s
    dsimp [wMul, wMulCoeff]
    rw [Finset.sum_eq_single (0, s)]
    · rw [show (wOne D).coeff 0 = hOne D from rfl, hMulAt_of_eq (Nat.zero_add s), hMul_one_left]
    · rintro ⟨m, k⟩ hmk hne
      simp only [mem_antidiagonal] at hmk
      rcases m with _ | m
      · exact False.elim (hne (Prod.ext rfl (by omega)))
      · simp [wOne]
    · intro hmem; exact False.elim (hmem (mem_antidiagonal.mpr (Nat.zero_add s)))
  mul_one a := ext_coeff fun s => by
    change (wMul a (wOne D)).coeff s = a.coeff s
    dsimp [wMul, wMulCoeff]
    rw [Finset.sum_eq_single (s, 0)]
    · rw [show (wOne D).coeff 0 = hOne D from rfl, hMulAt_of_eq (Nat.add_zero s), hMul_one_right]
    · rintro ⟨m, k⟩ hmk hne
      simp only [mem_antidiagonal] at hmk
      rcases k with _ | k
      · exact False.elim (hne (Prod.ext (by omega) rfl))
      · simp [wOne]
    · intro hmem; exact False.elim (hmem (mem_antidiagonal.mpr (Nat.add_zero s)))
  zero_mul a := ext_coeff fun s => by
    change (wMul (wZero D) a).coeff s = 0
    simp [wMul, wMulCoeff, wZero]
  mul_zero a := ext_coeff fun s => by
    change (wMul a (wZero D)).coeff s = 0
    simp [wMul, wMulCoeff, wZero]
  left_distrib a b c := ext_coeff fun s => by
    change (wMul a (wAdd b c)).coeff s = (wAdd (wMul a b) (wMul a c)).coeff s
    simp [wMul, wMulCoeff, wAdd, hMulAt_add_right, Finset.sum_add_distrib]
  right_distrib a b c := ext_coeff fun s => by
    change (wMul (wAdd a b) c).coeff s = (wAdd (wMul a c) (wMul b c)).coeff s
    simp [wMul, wMulCoeff, wAdd, hMulAt_add_left, Finset.sum_add_distrib]
  natCast := fun n => wSMul (n : ℂ) (wOne D)
  natCast_zero := ext_coeff fun n => by
    change ((0 : ℕ) : ℂ) • (wOne D).coeff n = 0
    simp
  natCast_succ n := ext_coeff fun m => by
    change ((n + 1 : ℕ) : ℂ) • (wOne D).coeff m = (n : ℂ) • (wOne D).coeff m + (wOne D).coeff m
    push_cast
    rw [add_smul, one_smul]
  intCast := fun z => wSMul (z : ℂ) (wOne D)
  intCast_ofNat n := ext_coeff fun m => by
    change ((n : ℤ) : ℂ) • (wOne D).coeff m = (n : ℂ) • (wOne D).coeff m
    simp
  intCast_negSucc n := ext_coeff fun m => by
    change ((Int.negSucc n : ℤ) : ℂ) • (wOne D).coeff m = -(((n + 1 : ℕ) : ℂ) • (wOne D).coeff m)
    push_cast
    rw [neg_smul]

@[simp]
lemma zero_coeff (n : ℕ) : (0 : WeightedAlg D).coeff n = 0 := rfl

@[simp]
lemma add_coeff (a b : WeightedAlg D) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n := rfl

@[simp]
lemma neg_coeff (a : WeightedAlg D) (n : ℕ) : (-a).coeff n = -a.coeff n := rfl

@[simp]
lemma sub_coeff (a b : WeightedAlg D) (n : ℕ) :
    (a - b).coeff n = a.coeff n - b.coeff n := by
  change (wAdd a (wNeg b)).coeff n = a.coeff n - b.coeff n
  dsimp [wAdd, wNeg]
  rw [sub_eq_add_neg]

@[simp]
lemma one_coeff_zero : (1 : WeightedAlg D).coeff 0 = hOne D := rfl

@[simp]
lemma one_coeff_succ (n : ℕ) : (1 : WeightedAlg D).coeff (n + 1) = 0 := rfl

lemma mul_coeff (a b : WeightedAlg D) (s : ℕ) :
    (a * b).coeff s = ∑ p ∈ antidiagonal s, hMulAt s (a.coeff p.1) (b.coeff p.2) := rfl

noncomputable instance instModule : Module ℂ (WeightedAlg D) where
  smul := wSMul
  one_smul a := ext_coeff fun n => one_smul ℂ (a.coeff n)
  mul_smul c d a := ext_coeff fun n => mul_smul c d (a.coeff n)
  smul_zero c := ext_coeff fun _ => smul_zero c
  smul_add c a b := ext_coeff fun n => smul_add c (a.coeff n) (b.coeff n)
  add_smul c d a := ext_coeff fun n => add_smul c d (a.coeff n)
  zero_smul a := ext_coeff fun n => zero_smul ℂ (a.coeff n)

@[simp]
lemma smul_coeff (c : ℂ) (a : WeightedAlg D) (n : ℕ) :
    (c • a).coeff n = c • a.coeff n := rfl

noncomputable instance instAlgebra : Algebra ℂ (WeightedAlg D) :=
  Algebra.ofModule
    (fun c a b => ext_coeff fun s => by simp [mul_coeff, hMulAt_smul_left, Finset.smul_sum])
    (fun c a b => ext_coeff fun s => by simp [mul_coeff, hMulAt_smul_right, Finset.smul_sum])

private noncomputable def rawNorm (a : WeightedAlg D) : ℝ :=
  ∑' n : ℕ, Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖

noncomputable instance instNorm : Norm (WeightedAlg D) where
  norm := rawNorm

lemma norm_def (a : WeightedAlg D) :
    ‖a‖ = ∑' n : ℕ, Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ := rfl

private lemma rawNorm_nonneg (a : WeightedAlg D) : 0 ≤ ‖a‖ :=
  tsum_nonneg fun _ => by positivity

private lemma rawNorm_eq_zero {a : WeightedAlg D} (h : ‖a‖ = 0) : a = 0 := by
  refine ext_coeff fun n => ?_
  have hle : Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ ≤ ‖a‖ :=
    a.summable_norm.le_tsum n (fun _ _ => by positivity)
  rw [h] at hle
  have hterm : Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ = 0 := le_antisymm hle (by positivity)
  have hzero : ‖(a.coeff n : Vec n)‖ = 0 := by
    rcases mul_eq_zero.mp hterm with hexp | hn
    · exact False.elim ((Real.exp_pos _).ne' hexp)
    · exact hn
  exact Submodule.coe_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma rawNorm_add_le (a b : WeightedAlg D) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [norm_def, norm_def, norm_def, ← a.summable_norm.tsum_add b.summable_norm]
  refine (a + b).summable_norm.tsum_le_tsum (fun n => ?_) (a.summable_norm.add b.summable_norm)
  rw [add_coeff]
  have htri : ‖((a.coeff n + b.coeff n : D.H n) : Vec n)‖ ≤
      ‖(a.coeff n : Vec n)‖ + ‖(b.coeff n : Vec n)‖ := norm_add_le _ _
  calc
    Real.exp (D.g n) * ‖((a.coeff n + b.coeff n : D.H n) : Vec n)‖
        ≤ Real.exp (D.g n) * (‖(a.coeff n : Vec n)‖ + ‖(b.coeff n : Vec n)‖) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ +
          Real.exp (D.g n) * ‖(b.coeff n : Vec n)‖ := mul_add _ _ _

private lemma rawNorm_smul (c : ℂ) (a : WeightedAlg D) : ‖c • a‖ = ‖c‖ * ‖a‖ := by
  rw [norm_def, norm_def]
  have hfun : (fun n : ℕ => Real.exp (D.g n) * ‖((c • a).coeff n : Vec n)‖) =
      fun n : ℕ => ‖c‖ * (Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖) := funext fun n => by
    simp only [smul_coeff, SetLike.val_smul, norm_smul]
    ring
  rw [hfun, tsum_mul_left]

private lemma normedCore : NormedSpace.Core ℂ (WeightedAlg D) where
  norm_nonneg := rawNorm_nonneg
  norm_smul := rawNorm_smul
  norm_triangle := rawNorm_add_le
  norm_eq_zero_iff _ := ⟨rawNorm_eq_zero, fun h => by rw [h, norm_def]; simp⟩

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedAlg D) :=
  NormedAddCommGroup.ofCore normedCore

lemma norm_mul_le_weighted (a b : WeightedAlg D) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  let u : ℕ → ℝ := fun n => Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖
  let v : ℕ → ℝ := fun n => Real.exp (D.g n) * ‖(b.coeff n : Vec n)‖
  have hu_norm : Summable (fun n => ‖u n‖) := by
    simpa [u, Real.norm_of_nonneg (show 0 ≤ u _ by positivity)] using a.summable_norm
  have hv_norm : Summable (fun n => ‖v n‖) := by
    simpa [v, Real.norm_of_nonneg (show 0 ≤ v _ by positivity)] using b.summable_norm
  have hcauchy : ‖a‖ * ‖b‖ =
      ∑' s : ℕ, ∑ p ∈ antidiagonal s, u p.1 * v p.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu_norm hv_norm
  have hab : Summable (fun s : ℕ => ∑ p ∈ antidiagonal s, u p.1 * v p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg a.summable_norm b.summable_norm
        (fun _ => by positivity) (fun _ => by positivity))
  rw [norm_def, hcauchy]
  refine (a * b).summable_norm.tsum_le_tsum (fun s => ?_) hab
  have hnorm : ‖((a * b).coeff s : Vec s)‖ ≤
      ∑ p ∈ antidiagonal s, ‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖ := by
    rw [mul_coeff, Submodule.coe_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_hMulAt_le s _ _)
  calc
    Real.exp (D.g s) * ‖((a * b).coeff s : Vec s)‖
        ≤ Real.exp (D.g s) *
            ∑ p ∈ antidiagonal s, ‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖ :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = ∑ p ∈ antidiagonal s,
          Real.exp (D.g s) * (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ antidiagonal s, u p.1 * v p.2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsum : p.1 + p.2 = s := mem_antidiagonal.mp hp
        have hexp : Real.exp (D.g s) ≤ Real.exp (D.g p.1) * Real.exp (D.g p.2) := by
          rw [← Real.exp_add, Real.exp_le_exp, ← hsum]
          exact D.g_subadd p.1 p.2
        calc
          Real.exp (D.g s) * (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖)
              ≤ (Real.exp (D.g p.1) * Real.exp (D.g p.2)) *
                  (‖(a.coeff p.1 : Vec p.1)‖ * ‖(b.coeff p.2 : Vec p.2)‖) :=
                mul_le_mul_of_nonneg_right hexp (by positivity)
          _ = u p.1 * v p.2 := by dsimp [u, v]; ring

noncomputable instance instNormedRing : NormedRing (WeightedAlg D) where
  dist_eq _ _ := rfl
  norm_mul_le := norm_mul_le_weighted

noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (WeightedAlg D) where
  norm_smul_le c a := by
    rw [norm_def, norm_def]
    have hfun : (fun n : ℕ => Real.exp (D.g n) * ‖((c • a).coeff n : Vec n)‖) =
        fun n : ℕ => ‖c‖ * (Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖) := funext fun n => by
      change Real.exp (D.g n) * ‖((c • a.coeff n : D.H n) : Vec n)‖ =
        ‖c‖ * (Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖)
      simp only [SetLike.val_smul, norm_smul]
      ring
    rw [hfun, tsum_mul_left]

lemma coeff_norm_le (a : WeightedAlg D) (n : ℕ) :
    Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ ≤ ‖a‖ :=
  a.summable_norm.le_tsum n (fun _ _ => by positivity)

lemma coeff_norm_le_div (a : WeightedAlg D) (n : ℕ) :
    ‖a.coeff n‖ ≤ ‖a‖ / Real.exp (D.g n) := by
  rw [le_div_iff₀ (Real.exp_pos _)]
  calc
    ‖a.coeff n‖ * Real.exp (D.g n) = Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ := mul_comm _ _
    _ ≤ ‖a‖ := coeff_norm_le a n

lemma sum_coeff_norm_le (a : WeightedAlg D) (S : Finset ℕ) :
    ∑ n ∈ S, Real.exp (D.g n) * ‖(a.coeff n : Vec n)‖ ≤ ‖a‖ :=
  a.summable_norm.sum_le_tsum S (fun _ _ => by positivity)

@[simp]
lemma norm_one_eq (D : GradedHilbertData) : ‖(1 : WeightedAlg D)‖ = 1 := by
  rw [norm_def, tsum_eq_single 0]
  · simp [D.g_zero, norm_hOne]
  · intro n hn
    rcases n with _ | n
    · exact False.elim (hn rfl)
    · simp

noncomputable instance instCompleteSpace : CompleteSpace (WeightedAlg D) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcauchy_coord : ∀ n : ℕ, CauchySeq (fun i => (u i).coeff n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.exp (D.g n) * ε) (mul_pos (Real.exp_pos _) hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hdist : dist (u i) (u j) < Real.exp (D.g n) * ε := hN i hi j hj
    rw [dist_eq_norm] at hdist ⊢
    have hle : Real.exp (D.g n) * ‖(u i).coeff n - (u j).coeff n‖ ≤ ‖u i - u j‖ := by
      rw [← sub_coeff]
      exact coeff_norm_le (u i - u j) n
    have hmul : Real.exp (D.g n) * ‖(u i).coeff n - (u j).coeff n‖ < Real.exp (D.g n) * ε :=
      hle.trans_lt hdist
    exact lt_of_mul_lt_mul_left hmul (Real.exp_pos _).le
  have hlim_coord : ∀ n : ℕ, ∃ c : D.H n,
      Filter.Tendsto (fun i => (u i).coeff n) Filter.atTop (nhds c) :=
    fun n => cauchySeq_tendsto_of_complete (hcauchy_coord n)
  choose c hc using hlim_coord
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i : ℕ, ‖u i‖ ≤ M := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 one_pos
    let M₀ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun i => ‖u i‖
    refine ⟨max M₀ (‖u N‖ + 1), fun i => ?_⟩
    by_cases hi : i ≤ N
    · exact le_trans (Finset.le_sup' (fun k => ‖u k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
        (le_max_left _ _)
    · have hiN : N ≤ i := Nat.le_of_not_ge hi
      have hdist : ‖u i - u N‖ < 1 := by simpa [dist_eq_norm] using hN i hiN N le_rfl
      have htri : ‖u i‖ ≤ ‖u N‖ + ‖u i - u N‖ := by
        calc
          ‖u i‖ = ‖u N + (u i - u N)‖ := by simp
          _ ≤ ‖u N‖ + ‖u i - u N‖ := norm_add_le _ _
      exact le_trans (by linarith) (le_max_right _ _)
  have hc_sum_le : ∀ S : Finset ℕ, ∑ n ∈ S, Real.exp (D.g n) * ‖(c n : Vec n)‖ ≤ M := by
    intro S
    have htend : Filter.Tendsto (fun i => ∑ n ∈ S, Real.exp (D.g n) * ‖((u i).coeff n : Vec n)‖)
        Filter.atTop (nhds (∑ n ∈ S, Real.exp (D.g n) * ‖(c n : Vec n)‖)) :=
      tendsto_finsetSum S fun n _ =>
        tendsto_const_nhds.mul ((hc n).norm)
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun i => ?_)
    exact (sum_coeff_norm_le (u i) S).trans (hM i)
  have hc_summable : Summable (fun n : ℕ => Real.exp (D.g n) * ‖(c n : Vec n)‖) :=
    summable_of_sum_le (fun _ => by positivity) hc_sum_le
  let lim : WeightedAlg D := ⟨c, hc_summable⟩
  refine ⟨lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi => ?_⟩
  have hS_bd : ∀ S : Finset ℕ,
      ∑ n ∈ S, Real.exp (D.g n) * ‖((u i - lim).coeff n : Vec n)‖ ≤ ε / 2 := by
    intro S
    have htend : Filter.Tendsto
        (fun j => ∑ n ∈ S, Real.exp (D.g n) * ‖((u i - u j).coeff n : Vec n)‖)
        Filter.atTop
        (nhds (∑ n ∈ S, Real.exp (D.g n) * ‖((u i - lim).coeff n : Vec n)‖)) :=
      tendsto_finsetSum S fun n _ =>
        tendsto_const_nhds.mul (by
          simp only [sub_coeff, Submodule.coe_sub]
          exact (tendsto_const_nhds.sub ((continuous_subtype_val.tendsto _).comp (hc n))).norm)
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have hdist : ‖u i - u j‖ < ε / 2 := by simpa [dist_eq_norm] using hN i hi j hj
    exact (sum_coeff_norm_le (u i - u j) S).trans hdist.le
  rw [dist_eq_norm]
  change ∑' n : ℕ, Real.exp (D.g n) * ‖((u i - lim).coeff n : Vec n)‖ < ε
  have htsum_le : ∑' n : ℕ, Real.exp (D.g n) * ‖((u i - lim).coeff n : Vec n)‖ ≤ ε / 2 :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) hS_bd
  linarith

/-! ### Single-Grade Elements and Infinite-Dimensionality -/

/-- Element of `WeightedAlg D` supported solely at grade `n`. -/
noncomputable def single (D : GradedHilbertData) (n : ℕ) (v : D.H n) : WeightedAlg D where
  coeff k := if h : k = n then castSub h.symm v else 0
  summable_norm := by
    refine summable_of_ne_finset_zero (s := {n}) fun k hk => ?_
    have hkne : k ≠ n := Finset.mem_singleton.not.mp hk
    simp [hkne]

@[simp]
lemma single_coeff_self (D : GradedHilbertData) (n : ℕ) (v : D.H n) :
    (single D n v).coeff n = v := by
  simp [single]

@[simp]
lemma single_coeff_ne (D : GradedHilbertData) {k n : ℕ} (h : k ≠ n) (v : D.H n) :
    (single D n v).coeff k = 0 := by
  simp [single, h]

lemma single_add (D : GradedHilbertData) (n : ℕ) (u v : D.H n) :
    single D n (u + v) = single D n u + single D n v :=
  ext_coeff fun k => by
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]

lemma single_smul (D : GradedHilbertData) (n : ℕ) (c : ℂ) (v : D.H n) :
    single D n (c • v) = c • single D n v :=
  ext_coeff fun k => by
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]

@[simp]
lemma norm_single (D : GradedHilbertData) (n : ℕ) (v : D.H n) :
    ‖single D n v‖ = Real.exp (D.g n) * ‖(v : Vec n)‖ := by
  change (∑' k : ℕ, Real.exp (D.g k) * ‖((single D n v).coeff k : Vec k)‖) =
    Real.exp (D.g n) * ‖(v : Vec n)‖
  rw [tsum_eq_single n]
  · simp
  · intro k hk; simp [hk]

lemma single_mul_single (D : GradedHilbertData) (m n : ℕ) (u : D.H m) (v : D.H n) :
    single D m u * single D n v = single D (m + n) (hMul u v) := by
  refine ext_coeff fun s => ?_
  rw [mul_coeff]
  by_cases hs : s = m + n
  · subst hs
    rw [Finset.sum_eq_single (m, n)]
    · simp [hMulAt_of_eq rfl]
    · rintro ⟨a, b⟩ hab hne
      simp only [mem_antidiagonal] at hab
      by_cases ha : a = m
      · have hb : b ≠ n := fun hb => hne (Prod.ext ha hb)
        simp [hb]
      · simp [ha]
    · intro hmem; exact False.elim (hmem (mem_antidiagonal.mpr rfl))
  · simp only [single_coeff_ne D hs]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [mem_antidiagonal] at hp
    by_cases ha : p.1 = m
    · by_cases hb : p.2 = n
      · subst ha; subst hb; exact False.elim (hs hp.symm)
      · simp [hb]
    · simp [ha]

lemma mul_single_one_coeff (a : WeightedAlg D) (v : D.H 1) (l : ℕ) :
    (a * single D 1 v).coeff (l + 1) = hMul (a.coeff l) v := by
  rw [mul_coeff, Finset.sum_eq_single (l, 1)]
  · simp [hMulAt_of_eq rfl]
  · rintro ⟨m, k⟩ hmk hne
    simp only [mem_antidiagonal] at hmk
    by_cases hk : k = 1
    · have hm : m ≠ l := fun hm => hne (Prod.ext hm hk)
      have hbad : m + k ≠ l + 1 := by omega
      simp [hMulAt, hbad]
    · simp [hk]
  · intro hmem; exact False.elim (hmem (mem_antidiagonal.mpr rfl))

lemma mul_single_one_coeff_zero (a : WeightedAlg D) (v : D.H 1) :
    (a * single D 1 v).coeff 0 = 0 := by
  rw [mul_coeff, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp

/-- Every `WeightedAlg D` is infinite-dimensional over `ℂ`. -/
theorem not_finite_weightedAlg (D : GradedHilbertData) :
    ¬ Module.Finite ℂ (WeightedAlg D) := by
  have hex : ∀ n : ℕ, ∃ v : D.H n, v ≠ 0 := fun n => by
    have hne := D.H_ne_bot n
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨x, hx, hx0⟩ := hne
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  choose u hu using hex
  have hli : LinearIndependent ℂ (fun n : ℕ => single D n (u n)) := by
    rw [linearIndependent_iff']
    intro s c hc m hm
    have hcoeff : (∑ n ∈ s, c n • single D n (u n)).coeff m = 0 := by rw [hc]; rfl
    have hsum_coeff : ∀ S : Finset ℕ,
        (∑ n ∈ S, c n • single D n (u n)).coeff m = ∑ n ∈ S, c n • (single D n (u n)).coeff m := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih, smul_coeff]
    rw [hsum_coeff s, Finset.sum_eq_single m (fun n _ hn => by simp [hn.symm])
      (fun h => False.elim (h hm)), single_coeff_self] at hcoeff
    exact (smul_eq_zero.mp hcoeff).resolve_right (hu m)
  intro hfin
  have : Module.Finite ℂ (WeightedAlg D) := hfin
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ (WeightedAlg D) := by
    simpa using hli.cardinal_le_rank
  exact not_le_of_gt (Module.rank_lt_aleph0 ℂ (WeightedAlg D)) hrank

/-! ## Section 4: Augmentation Ideal & Exact Finite Left-Generation -/

/-- The augmentation left (in fact two-sided) ideal `{ a | a.coeff 0 = 0 }` of `WeightedAlg D`. -/
noncomputable def augIdeal (D : GradedHilbertData) : Ideal (WeightedAlg D) where
  carrier := { a : WeightedAlg D | a.coeff 0 = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a + b).coeff 0 = 0
    change a.coeff 0 = 0 at ha
    change b.coeff 0 = 0 at hb
    rw [add_coeff, ha, hb, add_zero]
  smul_mem' r x hx := by
    change (r • x).coeff 0 = 0
    change x.coeff 0 = 0 at hx
    rw [smul_eq_mul, mul_coeff, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx, hMulAt_zero_right]

lemma mem_augIdeal_iff {a : WeightedAlg D} : a ∈ augIdeal D ↔ a.coeff 0 = 0 := Iff.rfl

/-- Right contraction of `x : Vec (l + 1)` against `v : Vec 1`, producing a vector in `Vec l`. -/
noncomputable def contractRight {l : ℕ} (v : Vec 1) (x : Vec (l + 1)) : Vec l :=
  WithLp.toLp 2 fun w : Word l =>
    ∑ c : Fin 2, starRingEnd ℂ (v.ofLp (fun _ => c)) * x.ofLp (appendWord w (fun _ => c))

lemma contractRight_add {l : ℕ} (v : Vec 1) (x y : Vec (l + 1)) :
    contractRight v (x + y) = contractRight v x + contractRight v y := by
  ext w
  simp [contractRight, mul_add, Finset.sum_add_distrib]

lemma contractRight_smul {l : ℕ} (v : Vec 1) (c : ℂ) (x : Vec (l + 1)) :
    contractRight v (c • x) = c • contractRight v x := by
  ext w
  simp only [contractRight, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma contractRight_tprod {l : ℕ} (v : Vec 1) (u : Vec l) (w₀ : Vec 1) :
    contractRight v (tprod u w₀) = ⟪v, w₀⟫_ℂ • u := by
  ext w
  simp only [contractRight, tprod_ofLp, splitWord_appendWord, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp]
  have hinner : ⟪v, w₀⟫_ℂ = ∑ c : Fin 2, starRingEnd ℂ (v.ofLp (fun _ => c)) * w₀.ofLp (fun _ => c) := by
    rw [PiLp.inner_apply]
    let e1 : Fin 2 ≃ Word 1 :=
      { toFun := fun c _ => c
        invFun := fun f => f 0
        left_inv := fun c => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    rw [← e1.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [e1, Equiv.coe_fn_mk, RCLike.inner_apply]
    ring
  rw [hinner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma contractRight_mem_of_mem_tprodSpan {l : ℕ} {U : Submodule ℂ (Vec l)} {W : Submodule ℂ (Vec 1)}
    (v : Vec 1) {x : Vec (l + 1)} (hx : x ∈ tprodSpan U W) :
    contractRight v x ∈ U := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨u, hu, w₀, _, rfl⟩
    rw [contractRight_tprod]
    exact U.smul_mem _ hu
  | zero =>
    have hz : contractRight v (0 : Vec (l + 1)) = 0 := by ext w; simp [contractRight]
    rw [hz]
    exact U.zero_mem
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [contractRight_add]
    exact U.add_mem hx₁ hx₂
  | smul c x _ hx =>
    rw [contractRight_smul]
    exact U.smul_mem c hx

lemma norm_contractRight_le {l : ℕ} (v : Vec 1) (x : Vec (l + 1)) :
    ‖contractRight v x‖ ≤ ‖v‖ * ‖x‖ := by
  have hsq : ‖contractRight v x‖ ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hv_sq : ‖v‖ ^ 2 = ∑ c : Fin 2, ‖v.ofLp (fun _ => c)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let e1 : Fin 2 ≃ Word 1 :=
        { toFun := fun c _ => c
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by fin_cases i; rfl }
      rw [← e1.sum_comp]
      rfl
    have hx_sq : ‖x‖ ^ 2 = ∑ w : Word l, ∑ c : Fin 2, ‖x.ofLp (appendWord w (fun _ => c))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let e1 : Fin 2 ≃ Word 1 :=
        { toFun := fun c _ => c
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by fin_cases i; rfl }
      let eAll : Word l × Fin 2 ≃ Word (l + 1) := (Equiv.prodCongr (Equiv.refl _) e1).trans (appendWordEquiv l 1)
      rw [← eAll.sum_comp, Fintype.sum_prod_type]
      rfl
    have hpt : ∀ w : Word l, ‖(contractRight v x).ofLp w‖ ^ 2 ≤
        ‖v‖ ^ 2 * ∑ c : Fin 2, ‖x.ofLp (appendWord w (fun _ => c))‖ ^ 2 := fun w => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
        (fun c => ‖v.ofLp (fun _ => c)‖) (fun c => ‖x.ofLp (appendWord w (fun _ => c))‖)
      have hle : ‖(contractRight v x).ofLp w‖ ≤
          ∑ c : Fin 2, ‖v.ofLp (fun _ => c)‖ * ‖x.ofLp (appendWord w (fun _ => c))‖ := by
        dsimp [contractRight]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul, Complex.norm_conj]
      have hle_sq : ‖(contractRight v x).ofLp w‖ ^ 2 ≤
          (∑ c : Fin 2, ‖v.ofLp (fun _ => c)‖ * ‖x.ofLp (appendWord w (fun _ => c))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have := hle_sq.trans hcs
      rwa [← hv_sq] at this
    calc
      ∑ w : Word l, ‖(contractRight v x).ofLp w‖ ^ 2
          ≤ ∑ w : Word l, ‖v‖ ^ 2 * ∑ c : Fin 2, ‖x.ofLp (appendWord w (fun _ => c))‖ ^ 2 :=
            Finset.sum_le_sum fun w _ => hpt w
      _ = ‖v‖ ^ 2 * ∑ w : Word l, ∑ c : Fin 2, ‖x.ofLp (appendWord w (fun _ => c))‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ = (‖v‖ * ‖x‖) ^ 2 := by rw [← hx_sq]; ring
  nlinarith [norm_nonneg (contractRight v x), mul_nonneg (norm_nonneg v) (norm_nonneg x)]

private lemma reconstruct_tprodSpan_right (D : GradedHilbertData) {l : ℕ}
    (e : OrthonormalBasis (Fin (Module.finrank ℂ (D.H 1))) ℂ (D.H 1))
    {x : Vec (l + 1)} (hx : x ∈ tprodSpan (D.H l) (D.H 1)) :
    (∑ i : Fin (Module.finrank ℂ (D.H 1)),
        tprod (contractRight ((e i : D.H 1) : Vec 1) x) ((e i : D.H 1) : Vec 1)) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨u, _, w₀, hw₀, rfl⟩
    simp only [contractRight_tprod, tprod_smul_left]
    have hlin : (∑ i : Fin (Module.finrank ℂ (D.H 1)),
        ⟪((e i : D.H 1) : Vec 1), w₀⟫_ℂ • tprod u ((e i : D.H 1) : Vec 1)) =
        tprod u (∑ i : Fin (Module.finrank ℂ (D.H 1)),
          ⟪((e i : D.H 1) : Vec 1), w₀⟫_ℂ • ((e i : D.H 1) : Vec 1)) := by
      have hsum_smul : ∀ (S : Finset (Fin (Module.finrank ℂ (D.H 1))))
          (f : Fin (Module.finrank ℂ (D.H 1)) → ℂ),
          (∑ i ∈ S, f i • tprod u ((e i : D.H 1) : Vec 1)) =
            tprod u (∑ i ∈ S, f i • ((e i : D.H 1) : Vec 1)) := by
        intro S f
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, tprod_add_right, tprod_smul_right]
      exact hsum_smul Finset.univ _
    rw [hlin]
    congr 1
    let w₀' : D.H 1 := ⟨w₀, hw₀⟩
    have hrepr : (∑ i : Fin (Module.finrank ℂ (D.H 1)), ⟪e i, w₀'⟫_ℂ • e i) = w₀' :=
      e.sum_repr' w₀'
    have hval := congrArg Subtype.val hrepr
    rw [Submodule.coe_sum] at hval
    exact hval
  | zero =>
    have hz : ∀ v : Vec 1, contractRight v (0 : Vec (l + 1)) = 0 := fun v => by
      ext w; simp [contractRight]
    simp [hz]
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    simp only [contractRight_add, tprod_add_left, Finset.sum_add_distrib, hx₁, hx₂]
  | smul c x _ hx =>
    simp only [contractRight_smul, tprod_smul_left, ← Finset.smul_sum, hx]

/-- The augmentation ideal `augIdeal D` is finitely left-generated (by `dim(D.H 1)` generators). -/
theorem augIdeal_fg (D : GradedHilbertData) : (augIdeal D).FG := by
  classical
  let d₁ : ℕ := Module.finrank ℂ (D.H 1)
  let e : OrthonormalBasis (Fin d₁) ℂ (D.H 1) := stdOrthonormalBasis ℂ (D.H 1)
  let gen : Fin d₁ → WeightedAlg D := fun i => single D 1 (e i)
  let S : Finset (WeightedAlg D) := Finset.univ.image gen
  refine ⟨S, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨i, _, rfl⟩
    rw [SetLike.mem_coe, mem_augIdeal_iff]
    exact single_coeff_ne D Nat.zero_ne_one _
  · intro a ha
    rw [mem_augIdeal_iff] at ha
    have he_norm : ∀ i : Fin d₁, ‖((e i : D.H 1) : Vec 1)‖ = 1 := fun i => e.orthonormal.1 i
    let bcoeff : Fin d₁ → ∀ l : ℕ, D.H l := fun i l =>
      ⟨contractRight ((e i : D.H 1) : Vec 1) (a.coeff (l + 1) : Vec (l + 1)),
        contractRight_mem_of_mem_tprodSpan _ (D.H_mul l 1 (a.coeff (l + 1)).2)⟩
    have hb_summable : ∀ i : Fin d₁,
        Summable (fun l : ℕ => Real.exp (D.g l) * ‖(bcoeff i l : Vec l)‖) := by
      intro i
      have hasucc : Summable (fun l : ℕ => Real.exp (D.g (l + 1)) * ‖(a.coeff (l + 1) : Vec (l + 1))‖) :=
        a.summable_norm.comp_injective Nat.succ_injective
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_) hasucc
      have hnorm : ‖(bcoeff i l : Vec l)‖ ≤ ‖(a.coeff (l + 1) : Vec (l + 1))‖ := by
        calc
          ‖(bcoeff i l : Vec l)‖ ≤ ‖((e i : D.H 1) : Vec 1)‖ * ‖(a.coeff (l + 1) : Vec (l + 1))‖ :=
            norm_contractRight_le _ _
          _ = ‖(a.coeff (l + 1) : Vec (l + 1))‖ := by rw [he_norm i, one_mul]
      have hexp : Real.exp (D.g l) ≤ Real.exp (D.g (l + 1)) :=
        Real.exp_le_exp.mpr (D.g_mono (Nat.le_succ l))
      exact mul_le_mul hexp hnorm (norm_nonneg _) (Real.exp_pos _).le
    let b : Fin d₁ → WeightedAlg D := fun i => ⟨bcoeff i, hb_summable i⟩
    have hdecomp : a = ∑ i : Fin d₁, b i * gen i := by
      refine ext_coeff fun s => ?_
      have hsum_coeff : ∀ (T : Finset (Fin d₁)),
          (∑ i ∈ T, b i * gen i).coeff s = ∑ i ∈ T, (b i * gen i).coeff s := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_coeff, ih]
      rw [hsum_coeff Finset.univ]
      rcases s with _ | l
      · simp only [gen, mul_single_one_coeff_zero, Finset.sum_const_zero, ha]
      · simp only [gen, mul_single_one_coeff]
        have hrec := reconstruct_tprodSpan_right D e (D.H_mul l 1 (a.coeff (l + 1)).2)
        have hproj := congrArg (D.H (l + 1)).orthogonalProjectionOnto hrec
        rw [(D.H (l + 1)).orthogonalProjectionOnto_mem_subspace_eq_self (a.coeff (l + 1)),
          map_sum] at hproj
        exact hproj.symm
    rw [hdecomp]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ i)))

/-! ## Section 5: Unique Maximal Ideal & Counterexample Reduction -/

/-- In any unital Banach ring (no `NormOneClass` needed), if `‖a ^ n‖ < 1` for some `n ≥ 1`,
then `1 + a` is a two-sided unit. -/
theorem isUnit_one_add_of_pow_norm_lt_one {A : Type*} [NormedRing A] [CompleteSpace A]
    (a : A) {n : ℕ} (_hn : 1 ≤ n) (hlt : ‖a ^ n‖ < 1) : IsUnit (1 + a) := by
  have hneg_lt : ‖(-a) ^ n‖ < 1 := by
    rw [neg_pow]
    rcases neg_one_pow_eq_or A n with h | h <;> rw [h]
    · simpa using hlt
    · simpa using hlt
  have hu : IsUnit (1 - (-a) ^ n) := isUnit_one_sub_of_norm_lt_one hneg_lt
  let q : A := ∑ j ∈ Finset.range n, (-a) ^ j
  have hmul1 : (1 + a) * q = 1 - (-a) ^ n := by
    have h1a : (1 + a) = 1 - (-a) := (sub_neg_eq_add 1 a).symm
    rw [h1a]
    exact mul_neg_geom_sum (-a) n
  have hmul2 : q * (1 + a) = 1 - (-a) ^ n := by
    have h1a : (1 + a) = 1 - (-a) := (sub_neg_eq_add 1 a).symm
    rw [h1a]
    exact geom_sum_mul_neg (-a) n
  have hr : (1 + a) * (q * (hu.unit⁻¹ : Aˣ)) = 1 := by
    rw [← mul_assoc, hmul1]
    exact hu.unit.mul_inv
  have hl : ((hu.unit⁻¹ : Aˣ) * q) * (1 + a) = 1 := by
    rw [mul_assoc, hmul2]
    exact hu.unit.inv_mul
  have heq : ((hu.unit⁻¹ : Aˣ) * q) = q * (hu.unit⁻¹ : Aˣ) := left_inv_eq_right_inv hl hr
  exact ⟨⟨1 + a, q * (hu.unit⁻¹ : Aˣ), hr, heq ▸ hl⟩, rfl⟩

/-- If every element of `augIdeal D` has some power with norm `< 1`, then every maximal left
ideal of `WeightedAlg D` equals `augIdeal D`, hence is finitely left-generated. -/
theorem forall_isMaximal_fg_of_pow_lt_one (D : GradedHilbertData)
    (h : ∀ a ∈ augIdeal D, ∃ n : ℕ, 1 ≤ n ∧ ‖a ^ n‖ < 1) :
    ∀ M : Ideal (WeightedAlg D), M.IsMaximal → M.FG := by
  intro M hM
  have hsub : M ≤ augIdeal D := by
    intro x hx
    by_contra hx0
    rw [mem_augIdeal_iff] at hx0
    have hx_coeff : ∃ c : ℂ, c ≠ 0 ∧ x.coeff 0 = c • hOne D := by
      let c : ℂ := ((x.coeff 0 : D.H 0) : Vec 0).ofLp Fin.elim0
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        apply hx0
        ext w
        have hw : w = Fin.elim0 := funext fun i => i.elim0
        rw [hw, Submodule.coe_zero, PiLp.zero_apply]
        exact hc0
      · ext w
        have hw : w = Fin.elim0 := funext fun i => i.elim0
        rw [hw]
        simp [c, hOne]
    obtain ⟨c, hc0, hxc⟩ := hx_coeff
    let y : WeightedAlg D := c⁻¹ • x - 1
    have hy : y ∈ augIdeal D := by
      rw [mem_augIdeal_iff]
      simp [y, hxc, hc0]
    obtain ⟨n, hn, hlt⟩ := h y hy
    have hunit_sum : IsUnit (1 + y) := isUnit_one_add_of_pow_norm_lt_one y hn hlt
    have heq_y : 1 + y = c⁻¹ • x := by simp [y]
    rw [heq_y] at hunit_sum
    have hcx_mem : c⁻¹ • x ∈ M := by
      rw [Algebra.smul_def]
      exact M.mul_mem_left _ hx
    have htop : M = ⊤ := M.eq_top_of_isUnit_mem hcx_mem hunit_sum
    exact hM.ne_top htop
  have hM_eq : M = augIdeal D := by
    refine hM.eq_of_le ?_ hsub
    intro htop
    have h1 : (1 : WeightedAlg D) ∈ augIdeal D := htop ▸ Submodule.mem_top
    rw [mem_augIdeal_iff, one_coeff_zero] at h1
    have hn := norm_hOne D
    rw [h1, Submodule.coe_zero, norm_zero] at hn
    exact zero_ne_one hn
  rw [hM_eq]
  exact augIdeal_fg D

/-- **Disproof Bridge**: Once `D : GradedHilbertData` satisfies eventual norm `< 1` on `augIdeal D`,
the Dales–Żelazko conjecture is FALSE (with `A = WeightedAlg D : Type`). -/
theorem disproof_of_pow_lt_one (D : GradedHilbertData)
    (h : ∀ a ∈ augIdeal D, ∃ n : ℕ, 1 ≤ n ∧ ‖a ^ n‖ < 1) :
    ¬ (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A) := by
  intro hdz
  exact not_finite_weightedAlg D (hdz (WeightedAlg D) (forall_isMaximal_fg_of_pow_lt_one D h))

end WeightedAlgVars

/-! ## Section 6: Multilinear Tuple Expansion for Powers in `augIdeal D` -/

/-- `Finset` of `n`-tuples `l : Fin n → ℕ` with `∀ i, 1 ≤ l i` and `∑ i, l i = s`. -/
def tuplesOfSum (n s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 s).filter fun l => ∑ i, l i = s

lemma mem_tuplesOfSum {n s : ℕ} {l : Fin n → ℕ} :
    l ∈ tuplesOfSum n s ↔ (∀ i, 1 ≤ l i) ∧ ∑ i, l i = s := by
  simp only [tuplesOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hsum⟩
    exact ⟨fun i => (h1 i).1, hsum⟩
  · rintro ⟨h1, hsum⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, hsum⟩
    have hle : l i ≤ ∑ j : Fin n, l j :=
      Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Iterated tensor product of vectors `v i : Vec (l i)` into `Vec (∑ i, l i)` via `Fin.snoc` order. -/
noncomputable def tprodList {D : GradedHilbertData} :
    ∀ {n : ℕ} (l : Fin n → ℕ), (∀ i : Fin n, Vec (l i)) → Vec (∑ i, l i)
  | 0, _, _ => ((hOne D : D.H 0) : Vec 0)
  | n + 1, l, v =>
    castVec (Fin.sum_univ_castSucc l).symm
      (tprod (tprodList (D := D) (fun i => l i.castSucc) (fun i => v i.castSucc)) (v (Fin.last n)))

lemma norm_tprodList {D : GradedHilbertData} :
    ∀ {n : ℕ} (l : Fin n → ℕ) (v : ∀ i : Fin n, Vec (l i)),
      ‖tprodList (D := D) l v‖ = ∏ i : Fin n, ‖v i‖
  | 0, _, _ => by
    rw [tprodList, Fin.prod_univ_zero]
    exact norm_hOne D
  | n + 1, l, v => by
    rw [tprodList, norm_castVec, norm_tprod, norm_tprodList (D := D) (fun i => l i.castSucc),
      Fin.prod_univ_castSucc]

/-- Orthogonal projection from `Vec m` onto `D.H s` (zero if `m ≠ s`). -/
noncomputable def projAt (D : GradedHilbertData) (s : ℕ) {m : ℕ} (x : Vec m) : D.H s :=
  if h : m = s then (D.H s).orthogonalProjectionOnto (castVec h x) else 0

lemma projAt_of_eq {D : GradedHilbertData} {s m : ℕ} (h : m = s) (x : Vec m) :
    projAt D s x = (D.H s).orthogonalProjectionOnto (castVec h x) := dif_pos h

lemma norm_projAt_le (D : GradedHilbertData) (s : ℕ) {m : ℕ} (x : Vec m) :
    ‖((projAt D s x : D.H s) : Vec s)‖ ≤ ‖x‖ := by
  by_cases h : m = s
  · rw [projAt_of_eq h]
    have hle := ((D.H s).orthogonalProjectionOnto.le_opNorm (castVec h x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (D.H s).orthogonalProjectionOnto_norm_le)
    simpa [norm_castVec] using hle
  · rw [projAt, dif_neg h, Submodule.coe_zero, norm_zero]
    exact norm_nonneg x

lemma projAt_add (D : GradedHilbertData) (s : ℕ) {m : ℕ} (x y : Vec m) :
    projAt D s (x + y) = projAt D s x + projAt D s y := by
  by_cases h : m = s
  · simp [projAt_of_eq h, castVec_add]
  · simp [projAt, dif_neg h]

lemma projAt_sum (D : GradedHilbertData) {ι : Type*} (S : Finset ι) (s m : ℕ) (f : ι → Vec m) :
    projAt D s (∑ i ∈ S, f i) = ∑ i ∈ S, projAt D s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [projAt]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projAt_add, ih]

private lemma hMulAt_projAt_left (D : GradedHilbertData) (s m k : ℕ) (hm : m + k = s)
    {p : ℕ} (hp : p = m) (x : Vec p) (v : D.H k) :
    hMulAt s (projAt D m x) v = projAt D s (tprod x (v : Vec k)) := by
  subst hp; subst hm
  rw [projAt_of_eq rfl, projAt_of_eq rfl, hMulAt_of_eq rfl, castSub_rfl, castVec_rfl, castVec_rfl]
  dsimp [hMul]
  exact proj_tprod_proj_left D x (v : Vec k)

/-- **Power Expansion Lemma for `augIdeal D`**:
For every `a ∈ augIdeal D`, `n ≥ 1`, and `s : ℕ`,
`(a ^ n).coeff s = ∑ l ∈ tuplesOfSum n s, projAt D s (tprodList (D := D) l (fun i => (a.coeff (l i) : Vec (l i))))`. -/
theorem pow_coeff_eq_sum_tuples {D : GradedHilbertData} {a : WeightedAlg D} (ha : a ∈ augIdeal D) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ s : ℕ,
      (a ^ n).coeff s = ∑ l ∈ tuplesOfSum n s,
        projAt D s (tprodList (D := D) l (fun i => (a.coeff (l i) : Vec (l i))))
  | 0, hn, _ => False.elim (by omega)
  | 1, _, s => by
    rw [pow_one]
    by_cases hs : 1 ≤ s
    · let l₀ : Fin 1 → ℕ := fun _ => s
      have hl₀_mem : l₀ ∈ tuplesOfSum 1 s :=
        mem_tuplesOfSum.mpr ⟨fun _ => hs, by simp [l₀]⟩
      rw [Finset.sum_eq_single l₀]
      · have hsum : (∑ i : Fin 1, l₀ i) = s := by simp [l₀]
        rw [projAt_of_eq hsum]
        have h1 : castVec (Nat.zero_add s)
            (tprod ((hOne D : D.H 0) : Vec 0) (a.coeff s : Vec s)) = (a.coeff s : Vec s) :=
          tprod_hOne_left D (a.coeff s : Vec s)
        have heq : castVec hsum (tprodList (D := D) l₀ (fun i => (a.coeff (l₀ i) : Vec (l₀ i)))) =
            (a.coeff s : Vec s) := by
          change castVec hsum (castVec (Fin.sum_univ_castSucc l₀).symm
            (tprod ((hOne D : D.H 0) : Vec 0) (a.coeff (l₀ (Fin.last 0)) : Vec (l₀ (Fin.last 0))))) =
            (a.coeff s : Vec s)
          rw [castVec_trans]
          exact h1
        rw [heq]
        exact ((D.H s).orthogonalProjectionOnto_mem_subspace_eq_self (a.coeff s)).symm
      · intro l hl hne
        rw [mem_tuplesOfSum] at hl
        exfalso; apply hne; funext i; fin_cases i
        simpa [l₀] using hl.2
      · intro hmem; exact False.elim (hmem hl₀_mem)
    · have hs0 : s = 0 := by omega
      subst hs0
      have hemp : tuplesOfSum 1 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        rw [mem_tuplesOfSum] at hl
        have h1 := hl.1 0
        have h2 : l 0 = 0 := by simpa using hl.2
        omega
      rw [hemp, Finset.sum_empty]
      exact mem_augIdeal_iff.mp ha
  | n + 2, _, s => by
    have ih := pow_coeff_eq_sum_tuples ha (show 1 ≤ n + 1 by omega)
    rw [pow_succ, mul_coeff]
    have hsplit : ∀ m k : ℕ, m + k = s →
        hMulAt s ((a ^ (n + 1)).coeff m) (a.coeff k) =
          if k = 0 then 0 else
            ∑ l₀ ∈ tuplesOfSum (n + 1) m,
              projAt D s (tprod (tprodList (D := D) l₀ (fun i => (a.coeff (l₀ i) : Vec (l₀ i))))
                (a.coeff k : Vec k)) := by
      intro m k hmk
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, mem_augIdeal_iff.mp ha, hMulAt_zero_right]
      · rw [if_neg hk0, ih m, hMulAt_sum_left]
        refine Finset.sum_congr rfl fun l₀ hl₀ => ?_
        rw [mem_tuplesOfSum] at hl₀
        exact hMulAt_projAt_left D s m k hmk hl₀.2 _ _
    have hrewrite : (∑ p ∈ antidiagonal s, hMulAt s ((a ^ (n + 1)).coeff p.1) (a.coeff p.2)) =
        ∑ p ∈ (antidiagonal s).filter (fun p => 1 ≤ p.2),
          ∑ l₀ ∈ tuplesOfSum (n + 1) p.1,
            projAt D s (tprod (tprodList (D := D) l₀ (fun i => (a.coeff (l₀ i) : Vec (l₀ i))))
              (a.coeff p.2 : Vec p.2)) := by
      rw [← Finset.sum_filter_of_ne (p := fun p => 1 ≤ p.2)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, mem_antidiagonal] at hp
        have hk0 : p.2 ≠ 0 := by omega
        rw [hsplit p.1 p.2 hp.1, if_neg hk0]
      · intro p hp hne
        simp only [mem_antidiagonal] at hp
        by_contra hk
        apply hne
        have hk0 : p.2 = 0 := by omega
        rw [hsplit p.1 p.2 hp, if_pos hk0]
    rw [hrewrite, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun ⟨p, l₀⟩ _ => Fin.snoc l₀ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨m, k⟩, l₀⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at hmem
      rcases hmem with ⟨⟨hmk, hk1⟩, hl₀⟩
      rw [mem_tuplesOfSum] at hl₀ ⊢
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using hk1
        · intro j; simpa using hl₀.1 j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
    · rintro ⟨⟨m₁, k₁⟩, l₁⟩ h₁ ⟨⟨m₂, k₂⟩, l₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at h₁ h₂
      have hk : k₁ = k₂ := by
        have := congrFun heq (Fin.last (n + 1))
        simpa using this
      have hl : l₁ = l₂ := funext fun j => by
        have := congrFun heq j.castSucc
        simpa using this
      have hm : m₁ = m₂ := by omega
      subst hk; subst hl; subst hm; rfl
    · intro l hl
      rw [mem_tuplesOfSum] at hl
      let m := ∑ i : Fin (n + 1), l i.castSucc
      let k := l (Fin.last (n + 1))
      let l₀ : Fin (n + 1) → ℕ := fun i => l i.castSucc
      refine ⟨⟨(m, k), l₀⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal, mem_tuplesOfSum]
        refine ⟨⟨?_, hl.1 (Fin.last (n + 1))⟩, ⟨fun i => hl.1 i.castSucc, rfl⟩⟩
        rw [← hl.2, Fin.sum_univ_castSucc]
      · ext i
        refine Fin.lastCases ?_ ?_ i <;> simp [k, l₀]
    · rintro ⟨⟨m, k⟩, l₀⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at hmem
      rcases hmem with ⟨⟨hmk, _⟩, hl₀⟩
      rw [mem_tuplesOfSum] at hl₀
      let l : Fin (n + 2) → ℕ := Fin.snoc l₀ k
      have hsum_l : ∑ i : Fin (n + 2), l i = s := by
        rw [Fin.sum_univ_castSucc]
        simp only [l, Fin.snoc_castSucc, Fin.snoc_last]
        omega
      have hsum_l₀ : (∑ i : Fin (n + 1), l₀ i) = m := hl₀.2
      have hsum_cast : (∑ i : Fin (n + 1), l i.castSucc) = m := by
        simpa [l] using hsum_l₀
      rw [projAt_of_eq (by omega : (∑ i, l₀ i) + k = s), projAt_of_eq hsum_l]
      congr 1
      have hsub_l : ∀ i : Fin (n + 1), l i.castSucc = l₀ i := fun i => Fin.snoc_castSucc _ _ _
      have hsub_last : l (Fin.last (n + 1)) = k := Fin.snoc_last _ _
      have hl'_eq : (fun i : Fin (n + 1) => l i.castSucc) = l₀ := funext hsub_l
      have hfn : ∀ (k' : ℕ) (hk' : k = k') (l' : Fin (n + 1) → ℕ) (hl' : l₀ = l')
          (h1 : (∑ i, l₀ i) + k = s) (h2 : (∑ i, l' i) + k' = s),
          castVec h1 (tprod (tprodList (D := D) l₀ (fun i => (a.coeff (l₀ i) : Vec (l₀ i))))
            (a.coeff k : Vec k)) =
          castVec h2 (tprod (tprodList (D := D) l' (fun i => (a.coeff (l' i) : Vec (l' i))))
            (a.coeff k' : Vec k')) := fun k' hk' l' hl' h1 h2 => by
        subst hk'; subst hl'; rfl
      have ht : tprodList (D := D) l (fun i => (a.coeff (l i) : Vec (l i))) =
          castVec (Fin.sum_univ_castSucc l).symm
            (tprod (tprodList (D := D) (fun i => l i.castSucc) (fun i => (a.coeff (l i.castSucc) : Vec (l i.castSucc))))
              (a.coeff (l (Fin.last (n + 1))) : Vec (l (Fin.last (n + 1))))) := rfl
      rw [ht, castVec_trans]
      exact hfn (l (Fin.last (n + 1))) hsub_last.symm (fun i => l i.castSucc) hl'_eq.symm
        (by omega) ((Fin.sum_univ_castSucc l).symm.trans hsum_l)

end WeightedAlg


section Part3A

lemma vecCast_apply {m n : ℕ} (h : m = n) (v : Vec m) (w : Word n) :
    (vecCast h v).ofLp w = v.ofLp (fun i => w (Fin.cast h i)) := by
  subst h
  rfl

lemma mem_vecCast {H : (n : ℕ) → Submodule ℂ (Vec n)} {m n : ℕ} (h : m = n)
    {y : Vec m} (hy : y ∈ H m) : vecCast h y ∈ H n := by
  subst h
  exact hy

/-! ### Section 1: Explicit Shift & Concatenation Realization on `StateSpace H M` -/

def leftContract (c : Fin 2) {b : ℕ} (y : Vec (1 + b)) : Vec b :=
  WithLp.toLp 2 (fun v => y.ofLp (appendWord (fun _ : Fin 1 => c) v))

lemma leftContract_add (c : Fin 2) {b : ℕ} (y₁ y₂ : Vec (1 + b)) :
    leftContract c (y₁ + y₂) = leftContract c y₁ + leftContract c y₂ := by
  ext v; simp [leftContract]

lemma leftContract_smul (c : Fin 2) {b : ℕ} (a : ℂ) (y : Vec (1 + b)) :
    leftContract c (a • y) = a • leftContract c y := by
  ext v; simp [leftContract]

lemma leftContract_tprod (c : Fin 2) {b : ℕ} (u : Vec 1) (w : Vec b) :
    leftContract c (tprod u w) = u.ofLp (fun _ => c) • w := by
  ext v
  simp [leftContract, tprod, splitWord_appendWord]

lemma leftContract_mem {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    (c : Fin 2) {b : ℕ} {y : Vec (1 + b)} (hy : y ∈ H (1 + b)) :
    leftContract c y ∈ H b := by
  have hy' : y ∈ tprodSpan (H 1) (H b) := hH 1 b hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
  · rintro z ⟨u, _, w, hw, rfl⟩
    rw [leftContract_tprod]
    exact Submodule.smul_mem _ _ hw
  · have : leftContract c (0 : Vec (1 + b)) = 0 := by ext v; simp [leftContract]
    rw [this]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [leftContract_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [leftContract_smul]; exact Submodule.smul_mem _ _ hx

def leftContractLin {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    (c : Fin 2) (b : ℕ) : H (b + 1) →ₗ[ℂ] H b where
  toFun y := ⟨leftContract c (vecCast (Nat.add_comm b 1) (y : Vec (b + 1))),
    leftContract_mem hH c (mem_vecCast (Nat.add_comm b 1) y.2)⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    simp [leftContract_add]
  map_smul' a y := by
    apply Subtype.ext
    simp [leftContract_smul]

abbrev StateSpace (H : (n : ℕ) → Submodule ℂ (Vec n)) (M : ℕ) :=
  ∀ b : Fin (M + 1), H b

lemma finrank_stateSpace (H : (n : ℕ) → Submodule ℂ (Vec n)) (M : ℕ) :
    Module.finrank ℂ (StateSpace H M) = ∑ b : Fin (M + 1), Module.finrank ℂ (H b) := by
  simpa [StateSpace] using (Module.finrank_pi_fintype (R := ℂ) (M := fun b : Fin (M + 1) => H b))

lemma finrank_end_stateSpace (H : (n : ℕ) → Submodule ℂ (Vec n)) (M : ℕ) :
    Module.finrank ℂ (Module.End ℂ (StateSpace H M)) =
      (∑ b : Fin (M + 1), Module.finrank ℂ (H b)) ^ 2 := by
  rw [Module.finrank_linearMap, finrank_stateSpace, sq]

lemma vecCast_state {H : (n : ℕ) → Submodule ℂ (Vec n)} {M m n : ℕ}
    (h : m = n) (x : StateSpace H M) (hm : m < M + 1) (hn : n < M + 1) :
    vecCast h (x ⟨m, hm⟩ : Vec m) = (x ⟨n, hn⟩ : Vec n) := by
  subst h
  rfl

def shiftOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    (M : ℕ) (c : Fin 2) : Module.End ℂ (StateSpace H M) where
  toFun x b :=
    if h : b.val < M then
      leftContractLin hH c b.val (x ⟨b.val + 1, Nat.succ_lt_succ h⟩)
    else 0
  map_add' x y := by
    funext b
    by_cases h : b.val < M
    · simp [h, map_add]
    · simp [h]
  map_smul' a x := by
    funext b
    by_cases h : b.val < M
    · simp [h, map_smul]
    · simp [h]

def evalZero {H : (n : ℕ) → Submodule ℂ (Vec n)} (M : ℕ) : StateSpace H M →ₗ[ℂ] ℂ where
  toFun x := (x ⟨0, Nat.zero_lt_succ M⟩ : Vec 0).ofLp Fin.elim0
  map_add' x y := by
    change ((x ⟨0, Nat.zero_lt_succ M⟩ : Vec 0) + (y ⟨0, Nat.zero_lt_succ M⟩ : Vec 0)).ofLp Fin.elim0 = _
    simp
  map_smul' a x := by
    change (a • (x ⟨0, Nat.zero_lt_succ M⟩ : Vec 0)).ofLp Fin.elim0 = _
    simp

def resetOp {H : (n : ℕ) → Submodule ℂ (Vec n)} {M : ℕ} (p : StateSpace H M) :
    Module.End ℂ (StateSpace H M) :=
  LinearMap.id + (evalZero M).smulRight p

def stepOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    {M : ℕ} (p : StateSpace H M) (c : Fin 2) : Module.End ℂ (StateSpace H M) :=
  (resetOp p).comp (shiftOp hH M c)

/-- Compose operators along a word from left (`w 0` applied first) to right (`w (m-1)` applied last). -/
def wordOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) : ∀ {m : ℕ}, Word m → Module.End ℂ W
  | 0, _ => LinearMap.id
  | _ + 1, w => (wordOp T (fun i => w i.succ)).comp (T (w 0))

lemma wordOp_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) (w : Word 0) :
    wordOp T w = LinearMap.id := rfl

lemma wordOp_cast {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) {m n : ℕ} (h : m = n) (w : Word m) :
    wordOp T (fun i : Fin n => w (Fin.cast h.symm i)) = wordOp T w := by
  subst h
  rfl

lemma wordOp_cons {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) {m : ℕ} (c : Fin 2) (w : Word m) :
    wordOp T (Fin.cons c w) = (wordOp T w).comp (T c) := by
  simp [wordOp]

lemma wordOp_append {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) : ∀ {m n : ℕ} (u : Word m) (v : Word n),
    wordOp T (appendWord u v) = (wordOp T v).comp (wordOp T u)
  | 0, n, u, v => by
    have hEq : appendWord u v = fun i : Fin (0 + n) => v (Fin.cast (Nat.zero_add n) i) := by
      funext i
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) := by ext; simp
      rw [appendWord, hi, Fin.append_right]
      congr 1; ext; simp
    rw [hEq, wordOp_cast T (Nat.zero_add n).symm v, wordOp_zero, LinearMap.comp_id]
  | m + 1, n, u, v => by
    have hAdd : (m + n) + 1 = (m + 1) + n := by omega
    rw [← wordOp_cast T hAdd.symm (appendWord u v)]
    let w' : Word ((m + n) + 1) := fun i => appendWord u v (Fin.cast hAdd i)
    have h0 : w' 0 = u 0 := by
      have hi : Fin.cast hAdd (0 : Fin ((m + n) + 1)) = Fin.castAdd n (0 : Fin (m + 1)) := by
        ext; simp
      simp only [w', hi, appendWord, Fin.append_left]
    have htail : (fun i : Fin (m + n) => w' i.succ) =
        appendWord (fun i : Fin m => u i.succ) v := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have hi : Fin.cast hAdd (Fin.castAdd n a).succ = Fin.castAdd n a.succ := by
          ext; simp
        simp only [w', hi, appendWord, Fin.append_left]
      · have hi : Fin.cast hAdd (Fin.natAdd m b).succ = Fin.natAdd (m + 1) b := by
          ext; simp; omega
        simp only [w', hi, appendWord, Fin.append_right]
    change (wordOp T (fun i : Fin (m + n) => w' i.succ)).comp (T (w' 0)) = _
    rw [h0, htail, wordOp_append T (fun i => u i.succ) v]
    simp [wordOp, LinearMap.comp_assoc]

lemma leftContractLin_ofLp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    (c : Fin 2) (b : ℕ) (y : H (b + 1)) (v : Word b) :
    (leftContractLin hH c b y : Vec b).ofLp v =
      (y : Vec (b + 1)).ofLp (Fin.cons c v) := by
  change (leftContract c (vecCast (Nat.add_comm b 1) (y : Vec (b + 1)))).ofLp v = _
  rw [leftContract, WithLp.ofLp_toLp, vecCast_apply]
  refine congrArg (y : Vec (b + 1)).ofLp ?_
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hi : Fin.cast (Nat.add_comm b 1) (0 : Fin (b + 1)) = Fin.castAdd b (0 : Fin 1) := by
      ext; simp
    rw [hi, appendWord, Fin.append_left]; rfl
  · have hi : Fin.cast (Nat.add_comm b 1) j.succ = Fin.natAdd 1 j := by
      ext; simp; omega
    rw [hi, appendWord, Fin.append_right]; rfl

lemma shiftOp_wordOp_apply {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) (M : ℕ) :
    ∀ {m : ℕ} (w : Word m) (x : StateSpace H M) (b : Fin (M + 1)) (v : Word b.val),
      ((wordOp (shiftOp hH M) w x b : H b.val) : Vec b.val).ofLp v =
        if h : m + b.val ≤ M then
          (x ⟨m + b.val, Nat.lt_succ_of_le h⟩ : Vec (m + b.val)).ofLp (appendWord w v)
        else 0
  | 0, w, x, b, v => by
    have hb : 0 + b.val ≤ M := by omega
    rw [wordOp_zero, LinearMap.id_apply, dif_pos hb]
    have hx : vecCast (Nat.zero_add b.val) (x ⟨0 + b.val, Nat.lt_succ_of_le hb⟩ : Vec (0 + b.val)) =
        (x b : Vec b.val) :=
      vecCast_state (Nat.zero_add b.val) x (Nat.lt_succ_of_le hb) b.isLt
    rw [← hx, vecCast_apply]
    refine congrArg (x ⟨0 + b.val, Nat.lt_succ_of_le hb⟩ : Vec (0 + b.val)).ofLp ?_
    funext i
    have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add b.val) i) := by ext; simp
    rw [appendWord, hi, Fin.append_right]
    congr 1; ext; simp
  | m + 1, w, x, b, v => by
    change ((wordOp (shiftOp hH M) (fun i => w i.succ) (shiftOp hH M (w 0) x) b : H b.val) :
      Vec b.val).ofLp v = _
    rw [shiftOp_wordOp_apply hH M (fun i => w i.succ) (shiftOp hH M (w 0) x) b v]
    by_cases hmb : m + b.val ≤ M
    · rw [dif_pos hmb]
      simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hmb1 : m + b.val < M
      · have h1 : m + 1 + b.val ≤ M := by omega
        rw [dif_pos hmb1, dif_pos h1, leftContractLin_ofLp]
        have hEq : m + b.val + 1 = m + 1 + b.val := by omega
        have hx : vecCast hEq (x ⟨m + b.val + 1, Nat.succ_lt_succ hmb1⟩ : Vec (m + b.val + 1)) =
            (x ⟨m + 1 + b.val, Nat.lt_succ_of_le h1⟩ : Vec (m + 1 + b.val)) :=
          vecCast_state hEq x (Nat.succ_lt_succ hmb1) (Nat.lt_succ_of_le h1)
        rw [← hx, vecCast_apply]
        refine congrArg (x ⟨m + b.val + 1, Nat.succ_lt_succ hmb1⟩ : Vec (m + b.val + 1)).ofLp ?_
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hi : Fin.cast hEq (0 : Fin (m + b.val + 1)) = Fin.castAdd b.val (0 : Fin (m + 1)) := by
            ext; simp
          simp only [Fin.cons_zero, hi, appendWord, Fin.append_left]
        · refine Fin.addCases (fun a => ?_) (fun c => ?_) j
          · have hi : Fin.cast hEq (Fin.castAdd b.val a).succ = Fin.castAdd b.val a.succ := by
              ext; simp
            simp only [Fin.cons_succ, hi, appendWord, Fin.append_left]
          · have hi : Fin.cast hEq (Fin.natAdd m c).succ = Fin.natAdd (m + 1) c := by
              ext; simp; omega
            simp only [Fin.cons_succ, hi, appendWord, Fin.append_right]
      · have h1 : ¬ m + 1 + b.val ≤ M := by omega
        rw [dif_neg hmb1, dif_neg h1]
        simp
    · have h1 : ¬ m + 1 + b.val ≤ M := by omega
      rw [dif_neg hmb, dif_neg h1]

lemma evalZero_wordOp_shiftOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    (M : ℕ) {m : ℕ} (w : Word m) (x : StateSpace H M) :
    evalZero M (wordOp (shiftOp hH M) w x) =
      if h : m ≤ M then
        (x ⟨m, Nat.lt_succ_of_le h⟩ : Vec m).ofLp w
      else 0 := by
  have h1 := shiftOp_wordOp_apply hH M w x ⟨0, Nat.zero_lt_succ M⟩ Fin.elim0
  have hEq : appendWord w (Fin.elim0 : Word 0) = w := by
    funext i
    have hi : i = Fin.castAdd 0 i := by ext; simp
    conv_lhs => rw [hi]
    simp [appendWord]
  simpa [evalZero, hEq] using h1

lemma evalZero_comp_resetOp {H : (n : ℕ) → Submodule ℂ (Vec n)} {M : ℕ}
    (p : StateSpace H M) (hp0 : evalZero M p = 0) (x : StateSpace H M) :
    evalZero M (resetOp p x) = evalZero M x := by
  simp [resetOp, hp0]

/-- Recursive marked short-factorization sum of a word `w : Word m`. -/
def shortParseSum {H : (n : ℕ) → Submodule ℂ (Vec n)} {M : ℕ}
    (p : StateSpace H M) : ∀ {m : ℕ}, Word m → ℂ
  | 0, _ => 1
  | m + 1, w =>
    ∑ k : Fin (m + 1),
      (if h : k.val + 1 ≤ M then
        (p ⟨k.val + 1, Nat.lt_succ_of_le h⟩ : Vec (k.val + 1)).ofLp
          (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩)
      else 0) *
      shortParseSum p (m := m - k.val) (fun i => w ⟨k.val + 1 + i.val, by omega⟩)

lemma shortParseSum_cast {H : (n : ℕ) → Submodule ℂ (Vec n)} {M a b : ℕ}
    (p : StateSpace H M) (h : a = b) (w : Word a) :
    shortParseSum p (fun i : Fin b => w (Fin.cast h.symm i)) = shortParseSum p w := by
  subst h
  rfl

lemma shortParseSum_zero {H : (n : ℕ) → Submodule ℂ (Vec n)} {M a : ℕ}
    (p : StateSpace H M) (h : a = 0) (w : Word a) :
    shortParseSum p w = 1 := by
  subst h
  simp [shortParseSum]

/-- Helper: general `stepOp` word evaluation expands by first reset position. -/
lemma evalZero_wordOp_stepOp_aux {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M : ℕ}
    (p : StateSpace H M) (hp0 : evalZero M p = 0) :
    ∀ {m : ℕ} (w : Word (m + 1)) (x : StateSpace H M),
      evalZero M (wordOp (stepOp hH p) w x) =
        evalZero M (wordOp (shiftOp hH M) w x) +
          ∑ k : Fin m,
            evalZero M (wordOp (shiftOp hH M)
              (fun i : Fin (k.val + 1) => w ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ k.isLt)⟩) x) *
              shortParseSum p (m := m - k.val) (fun i => w ⟨k.val + 1 + i.val, by omega⟩)
  | 0, w, x => by
    simp [wordOp, stepOp, evalZero_comp_resetOp p hp0]
  | m + 1, w, x => by
    let w' : Word (m + 1) := fun i => w i.succ
    have hstep : wordOp (stepOp hH p) w x =
        wordOp (stepOp hH p) w' (shiftOp hH M (w 0) x) +
        evalZero M (shiftOp hH M (w 0) x) • wordOp (stepOp hH p) w' p := by
      change wordOp (stepOp hH p) w' (resetOp p (shiftOp hH M (w 0) x)) = _
      simp [resetOp, map_add, map_smul]
    rw [hstep, map_add, map_smul]
    rw [evalZero_wordOp_stepOp_aux hH p hp0 w' (shiftOp hH M (w 0) x)]
    rw [evalZero_wordOp_stepOp_aux hH p hp0 w' p]
    have hshift_eq : wordOp (shiftOp hH M) w' (shiftOp hH M (w 0) x) =
        wordOp (shiftOp hH M) w x := rfl
    rw [hshift_eq]
    have hp_short : evalZero M (wordOp (shiftOp hH M) w' p) +
        ∑ k : Fin m,
          evalZero M (wordOp (shiftOp hH M)
            (fun i : Fin (k.val + 1) => w' ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ k.isLt)⟩) p) *
            shortParseSum p (m := m - k.val) (fun i => w' ⟨k.val + 1 + i.val, by omega⟩) =
        shortParseSum p w' := by
      rw [shortParseSum, Fin.sum_univ_castSucc, add_comm (∑ _, _)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [evalZero_wordOp_shiftOp, shortParseSum_zero p (by simp), mul_one]
        simp only [Fin.val_last]
      · apply Finset.sum_congr rfl
        intro k _
        rw [evalZero_wordOp_shiftOp]
        rfl
    rw [hp_short, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    have h0term : evalZero M (shiftOp hH M (w 0) x) =
        evalZero M (wordOp (shiftOp hH M)
          (fun i : Fin 1 => w ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (Nat.zero_lt_succ m))⟩) x) := by
      simp [wordOp]
    have h0full : evalZero M (shiftOp hH M (w 0) x) * shortParseSum p w' =
        evalZero M (wordOp (shiftOp hH M)
          (fun i : Fin 1 => w ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (Nat.zero_lt_succ m))⟩) x) *
          shortParseSum p (m := m + 1 - 0) (fun i => w ⟨0 + 1 + i.val, by omega⟩) := by
      rw [h0term]
      congr 1
      have hcast := shortParseSum_cast p (a := m + 1) (b := m + 1 - 0) (by omega) w'
      rw [← hcast]
      congr 1
      funext i
      simp only [w']
      congr 1; ext; simp [Nat.add_comm]
    have htail :
        (∑ k : Fin m,
          evalZero M (wordOp (shiftOp hH M)
            (fun i : Fin (k.val + 1) => w' ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ k.isLt)⟩)
            (shiftOp hH M (w 0) x)) *
            shortParseSum p (m := m - k.val) (fun i => w' ⟨k.val + 1 + i.val, by omega⟩)) =
        ∑ k : Fin m,
          evalZero M (wordOp (shiftOp hH M)
            (fun i : Fin (k.succ.val + 1) => w ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ k.succ.isLt)⟩) x) *
            shortParseSum p (m := m + 1 - k.succ.val) (fun i => w ⟨k.succ.val + 1 + i.val, by omega⟩) := by
      apply Finset.sum_congr rfl
      intro k _
      refine congrArg₂ (· * ·) ?_ ?_
      · rfl
      · have hcast := shortParseSum_cast p (a := m - k.val) (b := m + 1 - k.succ.val) (by simp)
          (fun i => w' ⟨k.val + 1 + i.val, by omega⟩)
        rw [← hcast]
        congr 1
        funext i
        simp only [w', Fin.succ_mk]
        congr 1
        ext
        simp
        omega
    rw [htail, h0full]
    simp only [Fin.val_zero]
    ring

/-- Core concatenation theorem: `evalZero (wordOp (stepOp p) w p) = shortParseSum p w`. -/
theorem evalZero_wordOp_stepOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M : ℕ}
    (p : StateSpace H M) (hp0 : evalZero M p = 0)
    {m : ℕ} (w : Word (m + 1)) :
    evalZero M (wordOp (stepOp hH p) w p) = shortParseSum p w := by
  rw [evalZero_wordOp_stepOp_aux hH p hp0 w p, shortParseSum, Fin.sum_univ_castSucc, add_comm (∑ _, _)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [evalZero_wordOp_shiftOp, shortParseSum_zero p (by simp), mul_one]
    simp only [Fin.val_last]
  · apply Finset.sum_congr rfl
    intro k _
    rw [evalZero_wordOp_shiftOp]
    rfl

/-! ### Section 2: Abstract Multilinear & Fixed-Placement Alternation Vanishing Over `ℂ` -/

/-- If `dim W < |Good|`, any alternating multilinear functional on images of `Φ : V →ₗ[ℂ] W` vanishes. -/
theorem altSum_multilinear_eq_zero_of_finrank_lt {V W N Good : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup N] [Module ℂ N]
    [Fintype Good] [DecidableEq Good]
    (hm : Module.finrank ℂ W < Fintype.card Good)
    (Φ : V →ₗ[ℂ] W)
    (F : MultilinearMap ℂ (fun _ : Good => W) N)
    (v : Good → V) :
    ∑ σ : Equiv.Perm Good, Equiv.Perm.sign σ • F (fun i => Φ (v (σ i))) = 0 := by
  classical
  have hdep : ¬ LinearIndependent ℂ (fun i : Good => Φ (v i)) := by
    intro hli
    exact (not_le_of_gt hm) hli.fintype_card_le_finrank
  simpa [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply] using
    (MultilinearMap.alternatization F).map_linearDependent (fun i => Φ (v i)) hdep

/-- Subgroup-averaging global exterior alternation cancellation (following Astra's
`ExteriorPlacementAlternation`): once bad slots are frozen, if the good slots factor
multilinearly through a common linear map into a space `W` of dimension `< |Good|`,
the full alternating sum over `Perm Slot` vanishes! -/
theorem fixed_placement_altSum_eq_zero {V W N Good Bad Slot : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup N] [Module ℂ N]
    [Fintype Good] [DecidableEq Good]
    [Fintype Bad] [DecidableEq Bad]
    [Fintype Slot] [DecidableEq Slot]
    (hm : Module.finrank ℂ W < Fintype.card Good)
    (split : Good ⊕ Bad ≃ Slot)
    (Φ : V →ₗ[ℂ] W)
    (evaluate : (Slot → V) → N)
    (factor : ∀ bad : Bad → V,
      ∃ F : MultilinearMap ℂ (fun _ : Good => W) N,
        ∀ good : Good → V,
          evaluate (Sum.elim good bad ∘ split.symm) = F (fun i => Φ (good i)))
    (packet : Slot → V) :
    ∑ σ : Equiv.Perm Slot, Equiv.Perm.sign σ • evaluate (fun i => packet (σ i)) = 0 := by
  classical
  let eval' : (Good ⊕ Bad → V) → N := fun x => evaluate (x ∘ split.symm)
  let pkt' : Good ⊕ Bad → V := packet ∘ split
  have hsum_gb : ∑ σ : Equiv.Perm (Good ⊕ Bad),
      Equiv.Perm.sign σ • eval' (fun i => pkt' (σ i)) = 0 := by
    let lift : Equiv.Perm Good → Equiv.Perm (Good ⊕ Bad) :=
      fun τ => Equiv.sumCongr τ (1 : Equiv.Perm Bad)
    let signed : Equiv.Perm (Good ⊕ Bad) → N :=
      fun σ => Equiv.Perm.sign σ • eval' (fun i => pkt' (σ i))
    have hfiber : ∀ σ : Equiv.Perm (Good ⊕ Bad),
        ∑ τ : Equiv.Perm Good, signed (σ * lift τ) = 0 := by
      intro σ
      obtain ⟨F, hF⟩ := factor (fun i => pkt' (σ (Sum.inr i)))
      have he : ∀ τ : Equiv.Perm Good,
          (fun i => pkt' ((σ * lift τ) i)) =
            Sum.elim (fun i => pkt' (σ (Sum.inl (τ i)))) (fun i => pkt' (σ (Sum.inr i))) := by
        intro τ; ext i; cases i <;> rfl
      simp only [signed, Equiv.Perm.sign_mul, lift, Equiv.Perm.sign_sumCongr,
        Equiv.Perm.sign_one, mul_one, mul_smul, he, eval', hF]
      rw [← Finset.smul_sum, altSum_multilinear_eq_zero_of_finrank_lt hm Φ F
        (fun i => pkt' (σ (Sum.inl i))), smul_zero]
    have htot : (∑ σ, ∑ τ : Equiv.Perm Good, signed (σ * lift τ)) = 0 := by
      simp [hfiber]
    rw [Finset.sum_comm] at htot
    have hreindex : ∀ τ : Equiv.Perm Good,
        ∑ σ, signed (σ * lift τ) = ∑ σ, signed σ :=
      fun τ => Equiv.sum_comp (Equiv.mulRight (lift τ)) signed
    simp only [hreindex, Finset.sum_const, Finset.card_univ] at htot
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at htot
    exact htot.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← Equiv.sum_comp split.permCongr]
  simpa only [Equiv.Perm.sign_permCongr, Equiv.permCongr_apply, Function.comp_def,
    eval', pkt', Equiv.apply_symm_apply] using hsum_gb

/-! ### Section 3: Exact Clipped Aggregate-Length Contamination Inequality `(1)` -/

/-- A placement of `t` disjoint ordered long intervals `[start r, start r + len r)` inside `[0, s)`. -/
structure LongPlacement (s t : ℕ) where
  start : Fin t → ℕ
  len : Fin t → ℕ
  len_pos : ∀ r : Fin t, 1 ≤ len r
  end_le : ∀ r : Fin t, start r + len r ≤ s
  disjoint : ∀ r₁ r₂ : Fin t, r₁ < r₂ → start r₁ + len r₁ ≤ start r₂

def LongPlacement.isLong {s t : ℕ} (P : LongPlacement s t) (x : ℕ) : Prop :=
  ∃ r : Fin t, P.start r ≤ x ∧ x < P.start r + P.len r

instance {s t : ℕ} (P : LongPlacement s t) : DecidablePred P.isLong :=
  fun _ => Fintype.decidableExistsFintype

/-- Exact clipped contamination inequality `(1)` from `growing-exterior-radicality.md`:
if every complete aligned block `b < c₀` (of length `L = k * B` starting at `φ + b * L`)
has at most `D2` good (long-free) packets of length `B`, then the total number of short positions
`L_short` in `[0, s)` satisfies `L_short ≤ (D2 / k) * S_clip + 2 * B * t + 2 * L`. -/
theorem clipped_contamination_ineq {s t B k D2 φ c₀ : ℕ}
    (hB : 1 ≤ B) (hk : 1 ≤ k)
    (hφ : φ < k * B) (hc₀ : φ + c₀ * (k * B) ≤ s) (hrem : s - (φ + c₀ * (k * B)) < k * B)
    (P : LongPlacement s t)
    (hgood : ∀ b : Fin c₀,
      ((Finset.univ : Finset (Fin k)).filter (fun p =>
        ∀ x, φ + b.val * (k * B) + p.val * B ≤ x →
             x < φ + b.val * (k * B) + p.val * B + B → ¬ P.isLong x)).card ≤ D2) :
    let L := k * B
    let shortSet := (Finset.range s).filter (fun x => ¬ P.isLong x)
    let S_clip := shortSet.card + ∑ r : Fin t, min (P.len r) (2 * L)
    (shortSet.card : ℝ) ≤
      ((D2 : ℝ) / (k : ℝ)) * (S_clip : ℝ) + 2 * (B : ℝ) * (t : ℝ) + 2 * (L : ℝ) := by
  classical
  intro L shortSet S_clip
  have hL_def : L = k * B := rfl
  have hL_pos : 0 < L := Nat.mul_pos hk hB
  let endSet := shortSet.filter (fun x => x < φ ∨ φ + c₀ * L ≤ x)
  let midSet := shortSet.filter (fun x => φ ≤ x ∧ x < φ + c₀ * L)
  have hpart1 : shortSet.card ≤ endSet.card + midSet.card := by
    have hsub : shortSet ⊆ endSet ∪ midSet := by
      intro x hx
      rw [Finset.mem_union]
      by_cases h1 : x < φ ∨ φ + c₀ * L ≤ x
      · left; exact Finset.mem_filter.mpr ⟨hx, h1⟩
      · right; exact Finset.mem_filter.mpr ⟨hx, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Bound (A): `endSet.card ≤ 2 * L`
  have hend : endSet.card ≤ 2 * L := by
    have hsub : endSet ⊆ Finset.range φ ∪ Finset.Ico (φ + c₀ * L) s := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxs : x < s := Finset.mem_range.mp (Finset.mem_filter.mp hx'.1).1
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hx'.2 with hlt | hge
      · left; exact hlt
      · right; exact ⟨hge, hxs⟩
    calc
      endSet.card ≤ (Finset.range φ ∪ Finset.Ico (φ + c₀ * L) s).card := Finset.card_le_card hsub
      _ ≤ (Finset.range φ).card + (Finset.Ico (φ + c₀ * L) s).card := Finset.card_union_le _ _
      _ = φ + (s - (φ + c₀ * L)) := by simp
      _ ≤ 2 * L := by rw [hL_def]; omega
  let pktStart (b : Fin c₀) (p : Fin k) : ℕ := φ + b.val * L + p.val * B
  let isGoodPkt (b : Fin c₀) (p : Fin k) : Prop :=
    ∀ x, pktStart b p ≤ x → x < pktStart b p + B → ¬ P.isLong x
  let blkHasShort (b : Fin c₀) : Prop :=
    ∃ x, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L ∧ ¬ P.isLong x
  let shortBlks := (Finset.univ : Finset (Fin c₀)).filter blkHasShort
  let inGoodPkt (x : ℕ) : Prop :=
    ∃ (b : Fin c₀) (p : Fin k), pktStart b p ≤ x ∧ x < pktStart b p + B ∧ isGoodPkt b p
  let goodShort := midSet.filter inGoodPkt
  let badShort := midSet.filter (fun x => ¬ inGoodPkt x)
  have hpart2 : midSet.card ≤ goodShort.card + badShort.card := by
    have hsub : midSet ⊆ goodShort ∪ badShort := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hg : inGoodPkt x
      · left; exact Finset.mem_filter.mpr ⟨hx, hg⟩
      · right; exact Finset.mem_filter.mpr ⟨hx, hg⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Bound (B): `goodShort.card ≤ shortBlks.card * (D2 * B)`
  have hgoodShort : goodShort.card ≤ shortBlks.card * (D2 * B) := by
    have hsub : goodShort ⊆ shortBlks.biUnion (fun b =>
        ((Finset.univ : Finset (Fin k)).filter (isGoodPkt b)).biUnion (fun p =>
          Finset.Ico (pktStart b p) (pktStart b p + B))) := by
      intro x hx
      obtain ⟨hxm, b, p, hx1, hx2, hgp⟩ := Finset.mem_filter.mp hx
      have hxshort : ¬ P.isLong x := (Finset.mem_filter.mp (Finset.mem_filter.mp hxm).1).2
      rw [Finset.mem_biUnion]
      refine ⟨b, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, x, ?_, ?_, hxshort⟩
        · simp only [pktStart] at hx1; omega
        · have hp1 : (p.val + 1) * B ≤ L := by
            have := Nat.mul_le_mul_right B p.isLt
            simpa [L] using this
          simp only [pktStart] at hx2
          calc x < φ + b.val * L + p.val * B + B := hx2
            _ = φ + b.val * L + (p.val + 1) * B := by ring
            _ ≤ φ + b.val * L + L := by omega
            _ = φ + (b.val + 1) * L := by ring
      · rw [Finset.mem_biUnion]
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgp⟩, Finset.mem_Ico.mpr ⟨hx1, hx2⟩⟩
    calc
      goodShort.card ≤ ∑ b ∈ shortBlks,
          ∑ p ∈ (Finset.univ : Finset (Fin k)).filter (isGoodPkt b),
            (Finset.Ico (pktStart b p) (pktStart b p + B)).card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun b _ => Finset.card_biUnion_le))
      _ ≤ ∑ _b ∈ shortBlks, D2 * B := by
        apply Finset.sum_le_sum
        intro b _
        have hc : ∑ p ∈ (Finset.univ : Finset (Fin k)).filter (isGoodPkt b),
            (Finset.Ico (pktStart b p) (pktStart b p + B)).card =
            ((Finset.univ : Finset (Fin k)).filter (isGoodPkt b)).card * B := by
          simp
        rw [hc]
        exact Nat.mul_le_mul_right B (hgood b)
      _ = shortBlks.card * (D2 * B) := by simp
  -- Bound (B'): `shortBlks.card * L ≤ S_clip`
  have hshortBlks : shortBlks.card * L ≤ S_clip := by
    let U := shortBlks.biUnion (fun b => Finset.Ico (φ + b.val * L) (φ + (b.val + 1) * L))
    have hUcard : U.card = shortBlks.card * L := by
      rw [Finset.card_biUnion]
      · have h1 : ∀ b ∈ shortBlks, (Finset.Ico (φ + b.val * L) (φ + (b.val + 1) * L)).card = L := by
          intro b _
          have : φ + (b.val + 1) * L - (φ + b.val * L) = L := by
            have : (b.val + 1) * L = b.val * L + L := by ring
            omega
          simp [this]
        rw [Finset.sum_congr rfl h1]
        simp
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
          rw [Finset.mem_Ico] at hx₁ hx₂
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
          · have : (b₁.val + 1) * L ≤ b₂.val * L := Nat.mul_le_mul_right L h
            omega
          · have : (b₂.val + 1) * L ≤ b₁.val * L := Nat.mul_le_mul_right L h
            omega
    let Ushort := U.filter (fun x => ¬ P.isLong x)
    have hUshort_le : Ushort.card ≤ shortSet.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxU, hnl⟩ := Finset.mem_filter.mp hx
      obtain ⟨b, _, hxI⟩ := Finset.mem_biUnion.mp hxU
      rw [Finset.mem_Ico] at hxI
      have hxs : x < s := by
        have hb1 : (b.val + 1) * L ≤ c₀ * L := Nat.mul_le_mul_right L b.isLt
        have hc₀' : φ + c₀ * L ≤ s := hc₀
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxs, hnl⟩
    let Ulong (r : Fin t) := U.filter (fun x => P.start r ≤ x ∧ x < P.start r + P.len r)
    have hUcover : U ⊆ Ushort ∪ (Finset.univ : Finset (Fin t)).biUnion Ulong := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hl : P.isLong x
      · right
        obtain ⟨r, hr⟩ := hl
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hx, hr⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hx, hl⟩
    have hUlong_le : ∀ r : Fin t, (Ulong r).card ≤ min (P.len r) (2 * L) := by
      intro r
      rw [le_min_iff]
      constructor
      · have hsub : Ulong r ⊆ Finset.Ico (P.start r) (P.start r + P.len r) := by
          intro x hx; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
        exact (Finset.card_le_card hsub).trans (by simp)
      · let endIdx1 := P.start r
        let endIdx2 := P.start r + P.len r - 1
        have hblks_le : ((shortBlks).filter (fun b =>
            ∃ x ∈ Ulong r, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L)).card ≤ 2 := by
          let B_r := shortBlks.filter (fun b =>
            ∃ x ∈ Ulong r, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L)
          have hsubB : B_r ⊆
              (Finset.univ.filter (fun b : Fin c₀ => φ + b.val * L ≤ endIdx1 ∧ endIdx1 < φ + (b.val + 1) * L)) ∪
              (Finset.univ.filter (fun b : Fin c₀ => φ + b.val * L ≤ endIdx2 ∧ endIdx2 < φ + (b.val + 1) * L)) := by
            intro b hb
            obtain ⟨hbS, x, hxU, hx1, hx2⟩ := Finset.mem_filter.mp hb
            obtain ⟨_, y, hy1, hy2, hynl⟩ := Finset.mem_filter.mp hbS
            have hxr := (Finset.mem_filter.mp hxU).2
            have hy_not_r : ¬ (P.start r ≤ y ∧ y < P.start r + P.len r) :=
              fun h => hynl ⟨r, h⟩
            have hlen_pos := P.len_pos r
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hyl : y < P.start r
            · left; exact ⟨Finset.mem_univ b, by omega, by omega⟩
            · right; exact ⟨Finset.mem_univ b, by omega, by omega⟩
          have huniq : ∀ z : ℕ,
              (Finset.univ.filter (fun b : Fin c₀ => φ + b.val * L ≤ z ∧ z < φ + (b.val + 1) * L)).card ≤ 1 := by
            intro z
            refine Finset.card_le_one.mpr ?_
            intro b₁ hb₁ b₂ hb₂
            have h1 := (Finset.mem_filter.mp hb₁).2
            have h2 := (Finset.mem_filter.mp hb₂).2
            by_contra hne
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
            · have : (b₁.val + 1) * L ≤ b₂.val * L := Nat.mul_le_mul_right L h
              omega
            · have : (b₂.val + 1) * L ≤ b₁.val * L := Nat.mul_le_mul_right L h
              omega
          exact (Finset.card_le_card hsubB).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add (huniq endIdx1) (huniq endIdx2)))
        have hsubU : Ulong r ⊆
            (shortBlks.filter (fun b =>
              ∃ x ∈ Ulong r, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L)).biUnion
              (fun b => Finset.Ico (φ + b.val * L) (φ + (b.val + 1) * L)) := by
          intro x hx
          have hxU := (Finset.mem_filter.mp hx).1
          obtain ⟨b, hbS, hxI⟩ := Finset.mem_biUnion.mp hxU
          rw [Finset.mem_Ico] at hxI
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, x, hx, hxI.1, hxI.2⟩,
            Finset.mem_Ico.mpr hxI⟩
        calc
          (Ulong r).card ≤ ∑ b ∈ shortBlks.filter (fun b =>
              ∃ x ∈ Ulong r, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L),
              (Finset.Ico (φ + b.val * L) (φ + (b.val + 1) * L)).card :=
            (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
          _ = (shortBlks.filter (fun b =>
              ∃ x ∈ Ulong r, φ + b.val * L ≤ x ∧ x < φ + (b.val + 1) * L)).card * L := by
            have h1 : ∀ b : Fin c₀,
                (Finset.Ico (φ + b.val * L) (φ + (b.val + 1) * L)).card = L := by
              intro b
              have : (b.val + 1) * L = b.val * L + L := by ring
              simp; omega
            simp [h1]
          _ ≤ 2 * L := Nat.mul_le_mul_right L hblks_le
    calc
      shortBlks.card * L = U.card := hUcard.symm
      _ ≤ Ushort.card + ((Finset.univ : Finset (Fin t)).biUnion Ulong).card :=
        (Finset.card_le_card hUcover).trans (Finset.card_union_le _ _)
      _ ≤ shortSet.card + ∑ r : Fin t, (Ulong r).card :=
        Nat.add_le_add hUshort_le Finset.card_biUnion_le
      _ ≤ shortSet.card + ∑ r : Fin t, min (P.len r) (2 * L) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun r _ => hUlong_le r) _
  -- Bound (C): `badShort.card ≤ 2 * B * t`
  have hbadShort : badShort.card ≤ 2 * B * t := by
    let PktIdx := Fin c₀ × Fin k
    let hitPkt (z : ℕ) (bp : PktIdx) : Prop :=
      pktStart bp.1 bp.2 ≤ z ∧ z < pktStart bp.1 bp.2 + B
    have huniqPkt : ∀ z : ℕ, (Finset.univ.filter (hitPkt z)).card ≤ 1 := by
      intro z
      refine Finset.card_le_one.mpr ?_
      intro bp₁ h₁ bp₂ h₂
      have h1 : pktStart bp₁.1 bp₁.2 ≤ z ∧ z < pktStart bp₁.1 bp₁.2 + B :=
        (Finset.mem_filter.mp h₁).2
      have h2 : pktStart bp₂.1 bp₂.2 ≤ z ∧ z < pktStart bp₂.1 bp₂.2 + B :=
        (Finset.mem_filter.mp h₂).2
      have heq : bp₁.1.val * k + bp₁.2.val = bp₂.1.val * k + bp₂.2.val := by
        have hstart1 : pktStart bp₁.1 bp₁.2 = φ + (bp₁.1.val * k + bp₁.2.val) * B := by
          simp only [pktStart, L]; ring
        have hstart2 : pktStart bp₂.1 bp₂.2 = φ + (bp₂.1.val * k + bp₂.2.val) * B := by
          simp only [pktStart, L]; ring
        rw [hstart1] at h1; rw [hstart2] at h2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have : (bp₁.1.val * k + bp₁.2.val + 1) * B ≤ (bp₂.1.val * k + bp₂.2.val) * B :=
            Nat.mul_le_mul_right B h
          linarith
        · have : (bp₂.1.val * k + bp₂.2.val + 1) * B ≤ (bp₁.1.val * k + bp₁.2.val) * B :=
            Nat.mul_le_mul_right B h
          linarith
      have hdiv : bp₁.1.val = bp₂.1.val := by
        have h1' : (bp₁.1.val * k + bp₁.2.val) / k = bp₁.1.val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bp₁.2.isLt, add_zero]
        have h2' : (bp₂.1.val * k + bp₂.2.val) / k = bp₂.1.val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bp₂.2.isLt, add_zero]
        rw [← h1', ← h2', heq]
      have hmod : bp₁.2.val = bp₂.2.val := by
        rw [hdiv] at heq; omega
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    let badPkts := (Finset.univ : Finset (Fin t)).biUnion (fun r =>
      Finset.univ.filter (hitPkt (P.start r)) ∪
      Finset.univ.filter (hitPkt (P.start r + P.len r - 1)))
    have hbadPkts_card : badPkts.card ≤ 2 * t := by
      calc
        badPkts.card ≤ ∑ r : Fin t,
            (Finset.univ.filter (hitPkt (P.start r)) ∪
              Finset.univ.filter (hitPkt (P.start r + P.len r - 1))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _r : Fin t, (1 + 1) := by
          apply Finset.sum_le_sum
          intro r _
          exact (Finset.card_union_le _ _).trans
            (Nat.add_le_add (huniqPkt _) (huniqPkt _))
        _ = 2 * t := by simp [mul_comm]
    have hbadSub : badShort ⊆
        badPkts.biUnion (fun bp => Finset.Ico (pktStart bp.1 bp.2) (pktStart bp.1 bp.2 + B)) := by
      intro x hx
      obtain ⟨hxm, hng⟩ := Finset.mem_filter.mp hx
      have hx_short : ¬ P.isLong x := (Finset.mem_filter.mp (Finset.mem_filter.mp hxm).1).2
      have hx_mid := (Finset.mem_filter.mp hxm).2
      let q := (x - φ) / L
      let rem := (x - φ) % L
      let pval := rem / B
      have hq_lt : q < c₀ := by
        have hlt : x - φ < c₀ * L := by omega
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hp_lt : pval < k := by
        have hrem_lt : rem < L := Nat.mod_lt _ hL_pos
        exact Nat.div_lt_of_lt_mul (by simpa [L, mul_comm] using hrem_lt)
      let b : Fin c₀ := ⟨q, hq_lt⟩
      let p : Fin k := ⟨pval, hp_lt⟩
      have hx_in : pktStart b p ≤ x ∧ x < pktStart b p + B := by
        have h1 : q * L + rem = x - φ := by
          simpa [q, rem, mul_comm] using Nat.div_add_mod (x - φ) L
        have h2 : pval * B + rem % B = rem := by
          simpa [pval, mul_comm] using Nat.div_add_mod rem B
        have h3 : rem % B < B := Nat.mod_lt _ hB
        simp only [pktStart, b, p]
        omega
      have hnotgood : ¬ isGoodPkt b p := fun hg => hng ⟨b, p, hx_in.1, hx_in.2, hg⟩
      simp only [isGoodPkt, not_forall, Classical.not_not] at hnotgood
      obtain ⟨y, hy1, hy2, r, hr1, hr2⟩ := hnotgood
      have hx_not_r : ¬ (P.start r ≤ x ∧ x < P.start r + P.len r) := fun h => hx_short ⟨r, h⟩
      have hlen_pos := P.len_pos r
      rw [Finset.mem_biUnion]
      refine ⟨(b, p), ?_, Finset.mem_Ico.mpr hx_in⟩
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_univ r, ?_⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      dsimp only [hitPkt]
      by_cases hxl : x < P.start r
      · left; exact ⟨Finset.mem_univ _, by omega, by omega⟩
      · right; exact ⟨Finset.mem_univ _, by omega, by omega⟩
    calc
      badShort.card ≤ ∑ bp ∈ badPkts, (Finset.Ico (pktStart bp.1 bp.2) (pktStart bp.1 bp.2 + B)).card :=
        (Finset.card_le_card hbadSub).trans Finset.card_biUnion_le
      _ = badPkts.card * B := by simp
      _ ≤ (2 * t) * B := Nat.mul_le_mul_right B hbadPkts_card
      _ = 2 * B * t := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgoodR : (goodShort.card : ℝ) ≤ ((D2 : ℝ) / (k : ℝ)) * (S_clip : ℝ) := by
    have h1 : (goodShort.card : ℝ) * (k : ℝ) ≤ (D2 : ℝ) * (S_clip : ℝ) := by
      have hnat : goodShort.card * k ≤ D2 * S_clip := by
        calc
          goodShort.card * k ≤ (shortBlks.card * (D2 * B)) * k := Nat.mul_le_mul_right k hgoodShort
          _ = D2 * (shortBlks.card * L) := by simp only [L]; ring
          _ ≤ D2 * S_clip := Nat.mul_le_mul_left D2 hshortBlks
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
    exact h1
  have htotal : (shortSet.card : ℝ) ≤ (endSet.card : ℝ) + (goodShort.card : ℝ) + (badShort.card : ℝ) := by
    have : shortSet.card ≤ endSet.card + goodShort.card + badShort.card := by omega
    exact_mod_cast this
  have hendR : (endSet.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hend
  have hbadR : (badShort.card : ℝ) ≤ 2 * (B : ℝ) * (t : ℝ) := by exact_mod_cast hbadShort
  linarith

/-! ### Section 4: Fixed-Long-Placement Exterior Alternation Vanishing -/

/-- Start position of the `g`-th maximal short gap (`g : Fin (t + 1)`). -/
def LongPlacement.gapStart {s t : ℕ} (P : LongPlacement s t) (g : Fin (t + 1)) : ℕ :=
  if h : g.val = 0 then 0 else P.start ⟨g.val - 1, by omega⟩ + P.len ⟨g.val - 1, by omega⟩

/-- End position (exclusive) of the `g`-th maximal short gap (`g : Fin (t + 1)`). -/
def LongPlacement.gapEnd {s t : ℕ} (P : LongPlacement s t) (g : Fin (t + 1)) : ℕ :=
  if h : g.val < t then P.start ⟨g.val, h⟩ else s

lemma LongPlacement.gapStart_le_gapEnd {s t : ℕ} (P : LongPlacement s t) (g : Fin (t + 1)) :
    P.gapStart g ≤ P.gapEnd g := by
  unfold gapStart gapEnd
  split_ifs with h0 ht ht
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact P.disjoint ⟨g.val - 1, by omega⟩ ⟨g.val, ht⟩ (Fin.mk_lt_mk.mpr (by omega))
  · exact P.end_le ⟨g.val - 1, by omega⟩

lemma LongPlacement.gapEnd_le {s t : ℕ} (P : LongPlacement s t) (g : Fin (t + 1)) :
    P.gapEnd g ≤ s := by
  unfold gapEnd
  split_ifs with ht
  · have h1 := P.end_le ⟨g.val, ht⟩; omega
  · exact le_rfl

lemma LongPlacement.gapEnd_lt_gapStart_of_lt {s t : ℕ} (P : LongPlacement s t)
    {g₁ g₂ : Fin (t + 1)} (hlt : g₁ < g₂) : P.gapEnd g₁ < P.gapStart g₂ := by
  have hg1 : g₁.val < t := by omega
  have hg2 : g₂.val ≠ 0 := by omega
  simp only [gapEnd, dif_pos hg1, gapStart, dif_neg hg2]
  have hlen : 1 ≤ P.len ⟨g₁.val, hg1⟩ := P.len_pos ⟨g₁.val, hg1⟩
  by_cases heq : g₁.val = g₂.val - 1
  · have hfin : (⟨g₁.val, hg1⟩ : Fin t) = ⟨g₂.val - 1, by omega⟩ := Fin.ext heq
    rw [← hfin]; omega
  · have hlt' : (⟨g₁.val, hg1⟩ : Fin t) < ⟨g₂.val - 1, by omega⟩ := by
      change g₁.val < g₂.val - 1; omega
    have hd := P.disjoint ⟨g₁.val, hg1⟩ ⟨g₂.val - 1, by omega⟩ hlt'
    have hlen2 : 1 ≤ P.len ⟨g₂.val - 1, by omega⟩ := P.len_pos _
    omega

lemma LongPlacement.gap_isShort {s t : ℕ} (P : LongPlacement s t) (g : Fin (t + 1))
    {x : ℕ} (hx1 : P.gapStart g ≤ x) (hx2 : x < P.gapEnd g) : ¬ P.isLong x := by
  rintro ⟨r, hr1, hr2⟩
  by_cases hrg : r.val < g.val
  · have hg0 : g.val ≠ 0 := by omega
    simp only [gapStart, dif_neg hg0] at hx1
    by_cases heq : r.val = g.val - 1
    · have hfin : r = ⟨g.val - 1, by omega⟩ := Fin.ext heq
      rw [← hfin] at hx1; omega
    · have hlt : r < ⟨g.val - 1, by omega⟩ := by change r.val < g.val - 1; omega
      have hd := P.disjoint r ⟨g.val - 1, by omega⟩ hlt
      have hlen2 := P.len_pos ⟨g.val - 1, by omega⟩
      omega
  · have hg_lt : g.val < t := by omega
    simp only [gapEnd, dif_pos hg_lt] at hx2
    by_cases heq : r.val = g.val
    · have hfin : r = ⟨g.val, hg_lt⟩ := Fin.ext heq
      rw [← hfin] at hx2; omega
    · have hlt : (⟨g.val, hg_lt⟩ : Fin t) < r := by change g.val < r.val; omega
      have hd := P.disjoint ⟨g.val, hg_lt⟩ r hlt
      have hlen1 := P.len_pos ⟨g.val, hg_lt⟩
      omega

/-- Every nonempty long-free interval `[a, b) ⊆ [0, s)` lies inside a unique maximal short gap. -/
lemma LongPlacement.exists_unique_gap_of_good_interval {s t : ℕ} (P : LongPlacement s t)
    {a b : ℕ} (hab : a < b) (hbs : b ≤ s)
    (hshort : ∀ x, a ≤ x → x < b → ¬ P.isLong x) :
    ∃! g : Fin (t + 1), P.gapStart g ≤ a ∧ b ≤ P.gapEnd g := by
  classical
  let past := (Finset.univ : Finset (Fin t)).filter (fun r => P.start r + P.len r ≤ a)
  have hcard_le : past.card ≤ t := by
    calc past.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
      _ = t := by simp
  let g₀ : Fin (t + 1) := ⟨past.card, Nat.lt_succ_of_le hcard_le⟩
  have hmono : ∀ r₁ r₂ : Fin t, r₁ < r₂ → P.start r₁ + P.len r₁ < P.start r₂ + P.len r₂ := by
    intro r₁ r₂ hlt
    have hd := P.disjoint r₁ r₂ hlt
    have hlen := P.len_pos r₂
    omega
  -- `past` is an initial segment of `Fin t`
  have hpast_init : ∀ r : Fin t, r ∈ past ↔ r.val < past.card := by
    intro r
    have hsub : ∀ r₁ r₂ : Fin t, r₁ < r₂ → r₂ ∈ past → r₁ ∈ past := by
      intro r₁ r₂ hlt hr₂
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hm := hmono r₁ r₂ hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, by omega⟩
    have hEq : past = (Finset.univ : Finset (Fin t)).filter (fun x => x.val < past.card) := by
      by_cases hemp : past = ∅
      · simp [hemp]
      · have hne : past.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let m := past.max' hne
        have hm_mem : m ∈ past := Finset.max'_mem past hne
        have hpast_eq : past = Finset.univ.filter (fun x : Fin t => x.val ≤ m.val) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            exact Finset.le_max' past x hx
          · intro hx
            by_cases heq : x = m
            · exact heq ▸ hm_mem
            · exact hsub x m (lt_of_le_of_ne hx heq) hm_mem
        have hcard_m : past.card = m.val + 1 := by
          rw [hpast_eq]
          have hbij : (Finset.univ.filter (fun x : Fin t => x.val ≤ m.val)).card =
              (Finset.range (m.val + 1)).card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_range]
              have := (Finset.mem_filter.mp hx).2
              omega
            · intro x₁ _ x₂ _ h; exact Fin.ext h
            · intro y hy
              rw [Finset.mem_range] at hy
              have hm_lt := m.isLt
              refine ⟨⟨y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          simpa using hbij
        rw [hcard_m, hpast_eq]
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    conv_lhs => rw [hEq]
    simp
  refine ⟨g₀, ⟨?_, ?_⟩, ?_⟩
  · unfold gapStart
    split_ifs with h0
    · exact Nat.zero_le _
    · have hg0_pos : 0 < past.card := by simpa [g₀] using Nat.pos_of_ne_zero h0
      have hmem : (⟨g₀.val - 1, by omega⟩ : Fin t) ∈ past :=
        (hpast_init _).mpr (by change past.card - 1 < past.card; omega)
      exact (Finset.mem_filter.mp hmem).2
  · unfold gapEnd
    split_ifs with ht
    · have hnot : (⟨g₀.val, ht⟩ : Fin t) ∉ past := by
        rw [hpast_init]; simp [g₀]
      have hgt : a < P.start ⟨g₀.val, ht⟩ + P.len ⟨g₀.val, ht⟩ := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      -- Could `P.start ⟨g₀.val, ht⟩ < b`?
      by_contra hlt
      have hlt' : P.start ⟨g₀.val, ht⟩ < b := by omega
      have hlen := P.len_pos ⟨g₀.val, ht⟩
      by_cases hle_a : P.start ⟨g₀.val, ht⟩ ≤ a
      · exact hshort a le_rfl hab ⟨⟨g₀.val, ht⟩, hle_a, hgt⟩
      · exact hshort (P.start ⟨g₀.val, ht⟩) (by omega) hlt' ⟨⟨g₀.val, ht⟩, le_rfl, by omega⟩
    · exact hbs
  · intro g ⟨hg1, hg2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := P.gapEnd_lt_gapStart_of_lt hlt
      have hg0_start : P.gapStart g₀ ≤ a := by
        unfold gapStart
        split_ifs with h0
        · exact Nat.zero_le _
        · have hg0_pos : 0 < past.card := by simpa [g₀] using Nat.pos_of_ne_zero h0
          exact (Finset.mem_filter.mp ((hpast_init _).mpr (by change past.card - 1 < past.card; omega))).2
      omega
    · have hsep := P.gapEnd_lt_gapStart_of_lt hgt
      have hg0_end : b ≤ P.gapEnd g₀ := by
        unfold gapEnd
        split_ifs with ht
        · have hnot : (⟨g₀.val, ht⟩ : Fin t) ∉ past := by rw [hpast_init]; simp [g₀]
          have hgt' : a < P.start ⟨g₀.val, ht⟩ + P.len ⟨g₀.val, ht⟩ := by
            by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          by_contra hlt'
          have hlt'' : P.start ⟨g₀.val, ht⟩ < b := by omega
          have hlen := P.len_pos ⟨g₀.val, ht⟩
          by_cases hle_a : P.start ⟨g₀.val, ht⟩ ≤ a
          · exact hshort a le_rfl hab ⟨⟨g₀.val, ht⟩, hle_a, hgt'⟩
          · exact hshort (P.start ⟨g₀.val, ht⟩) (by omega) hlt'' ⟨⟨g₀.val, ht⟩, le_rfl, by omega⟩
        · exact hbs
      omega

/-- Extract a contiguous subword of length `len` starting at `a` from `w : Word s`. -/
def subword {s : ℕ} (w : Word s) (a len : ℕ) (h : a + len ≤ s) : Word len :=
  fun i => w ⟨a + i.val, by omega⟩

lemma wordOp_subword_split {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Fin 2 → Module.End ℂ W) {s : ℕ} (w : Word s) (a len₁ len₂ : ℕ)
    (h : a + (len₁ + len₂) ≤ s) :
    wordOp T (subword w a (len₁ + len₂) h) =
      (wordOp T (subword w (a + len₁) len₂ (by omega))).comp
        (wordOp T (subword w a len₁ (by omega))) := by
  rw [← wordOp_append]
  congr 1
  funext i
  refine Fin.addCases (fun u => ?_) (fun v => ?_) i
  · simp [subword, appendWord, Fin.append_left]
  · simp [subword, appendWord, Fin.append_right, Nat.add_assoc]

/-- Marked short-gap parse sum on gap `g` of placement `P`. -/
def shortGapVal {H : (n : ℕ) → Submodule ℂ (Vec n)} {M s t : ℕ}
    (p : StateSpace H M) (P : LongPlacement s t) (g : Fin (t + 1)) (w : Word s) : ℂ :=
  shortParseSum p (subword w (P.gapStart g) (P.gapEnd g - P.gapStart g) (by
    have h1 := P.gapStart_le_gapEnd g
    have h2 := P.gapEnd_le g
    omega))

/-- Fixed-long-placement tensor coordinate at `w : Word s`. -/
def longPlacementCoord {H : (n : ℕ) → Submodule ℂ (Vec n)} {M s t : ℕ}
    (p : StateSpace H M) (P : LongPlacement s t)
    (q : ∀ r : Fin t, Vec (P.len r)) (w : Word s) : ℂ :=
  (∏ r : Fin t, (q r).ofLp (subword w (P.start r) (P.len r) (P.end_le r))) *
  (∏ g : Fin (t + 1), shortGapVal p P g w)

/-- Linear transfer operator mapping a packet `v : Vec B` to `∑ u : Word B, v(u) • wordOp (stepOp p) u`. -/
def packetTransferOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M : ℕ}
    (p : StateSpace H M) (B : ℕ) : Vec B →ₗ[ℂ] Module.End ℂ (StateSpace H M) where
  toFun v := ∑ u : Word B, v.ofLp u • wordOp (stepOp hH p) u
  map_add' v₁ v₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Recursive walk across `[a, a + rem)`, inserting `op i` across each good slot `i` of width `B`
and applying `stepOp hH p (w x)` at every other position. -/
def intervalOpAux {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
    (w : Word s) : ℕ → ℕ → Module.End ℂ (StateSpace H M)
  | 0, _ => LinearMap.id
  | rem + 1, a =>
    if h : ∃ (slot : Fin k), isGood slot ∧ a = blkStart + slot.val * B ∧ B ≤ rem + 1 then
      let slot := Classical.choose h
      let hslot := Classical.choose_spec h
      (intervalOpAux hH p blkStart hB isGood op w (rem + 1 - B) (a + B)).comp
        (op ⟨slot, hslot.1⟩)
    else
      if ha : a < s then
        (intervalOpAux hH p blkStart hB isGood op w rem (a + 1)).comp
          (stepOp hH p (w ⟨a, ha⟩))
      else LinearMap.id
termination_by rem _ => rem
decreasing_by
  · omega
  · omega

/-- Uniqueness of slot index given starting coordinate `a = blkStart + slot * B` with `B ≥ 1`. -/
lemma slot_eq_of_start_eq {B k blkStart : ℕ} (hB : 1 ≤ B) {s₁ s₂ : Fin k}
    (h : blkStart + s₁.val * B = blkStart + s₂.val * B) : s₁ = s₂ := by
  have h1 : s₁.val * B = s₂.val * B := Nat.add_left_cancel h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hB h1)

/-- `intervalOpAux` agrees with `wordOp (stepOp p)` whenever every good slot operator
is `wordOp (stepOp p)` on that slot's subword. -/
lemma intervalOpAux_eq_wordOp {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (hblk : blkStart + k * B ≤ s)
    (w : Word s) :
    ∀ rem a (har : a + rem ≤ s),
      intervalOpAux hH p blkStart hB isGood
        (fun i => wordOp (stepOp hH p)
          (subword w (blkStart + i.val.val * B) B (by
            have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
            linarith))) w rem a =
      wordOp (stepOp hH p) (subword w a rem har) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro a har
    cases rem with
    | zero =>
      simp [intervalOpAux, wordOp]
    | succ r =>
      unfold intervalOpAux
      split_ifs with h ha
      · dsimp only
        set slot := Classical.choose h
        have hslot := Classical.choose_spec h
        have ha_eq : a = blkStart + slot.val * B := hslot.2.1
        have hBle : B ≤ r + 1 := hslot.2.2
        have hlt : r + 1 - B < r + 1 := by omega
        have hih := ih (r + 1 - B) hlt (a + B) (by omega)
        rw [hih]
        have hadd : B + (r + 1 - B) = r + 1 := by omega
        have hsplit := wordOp_subword_split (stepOp hH p) w a B (r + 1 - B) (by omega)
        have hcast := wordOp_cast (stepOp hH p) hadd (subword w a (B + (r + 1 - B)) (by omega))
        have hsub : (fun i : Fin (r + 1) =>
            subword w a (B + (r + 1 - B)) (by omega) (Fin.cast hadd.symm i)) =
            subword w a (r + 1) har := by
          funext i; rfl
        rw [← hsub, hcast, hsplit]
        refine congrArg (LinearMap.comp _) (congrArg (wordOp (stepOp hH p)) ?_)
        funext i; simp only [subword]; congr 1; ext; dsimp; omega
      · have hih := ih r (Nat.lt_succ_self r) (a + 1) (by omega)
        rw [hih]
        have h1 := wordOp_subword_split (stepOp hH p) w a 1 r (by omega)
        have hadd : 1 + r = r + 1 := Nat.add_comm 1 r
        have hcast := wordOp_cast (stepOp hH p) hadd (subword w a (1 + r) (by omega))
        have hsub : (fun i : Fin (r + 1) =>
            subword w a (1 + r) (by omega) (Fin.cast hadd.symm i)) =
            subword w a (r + 1) har := by
          funext i; rfl
        rw [← hsub, hcast, h1]
        simp [wordOp, subword]
      · omega

/-- If `w₁` and `w₂` agree outside all good slots, and no good slot strictly straddles `a` or `a + rem`,
then `intervalOpAux` gives the exact same operator on `w₁` and `w₂`. -/
lemma intervalOpAux_congr_word {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
    (w₁ w₂ : Word s)
    (hw : ∀ x : Fin s,
      (¬ ∃ i : { slot : Fin k // isGood slot },
        blkStart + i.val.val * B ≤ x.val ∧ x.val < blkStart + i.val.val * B + B) →
      w₁ x = w₂ x) :
    ∀ rem a,
      (∀ i : { slot : Fin k // isGood slot },
        blkStart + i.val.val * B < a → blkStart + i.val.val * B + B ≤ a) →
      (∀ i : { slot : Fin k // isGood slot },
        blkStart + i.val.val * B < a + rem → blkStart + i.val.val * B + B ≤ a + rem) →
      intervalOpAux hH p blkStart hB isGood op w₁ rem a =
      intervalOpAux hH p blkStart hB isGood op w₂ rem a := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro a hleft hright
    cases rem with
    | zero => simp [intervalOpAux]
    | succ r =>
      unfold intervalOpAux
      split_ifs with h ha
      · dsimp only
        set slot := Classical.choose h
        have hslot := Classical.choose_spec h
        have ha_eq : a = blkStart + slot.val * B := hslot.2.1
        have hBle : B ≤ r + 1 := hslot.2.2
        have hlt : r + 1 - B < r + 1 := by omega
        have hih := ih (r + 1 - B) hlt (a + B) ?_ ?_
        · rw [hih]
        · intro i hi
          have h1 : blkStart + i.val.val * B < blkStart + slot.val * B + B := by omega
          by_cases hlt' : i.val.val < slot.val
          · have : (i.val.val + 1) * B ≤ slot.val * B := Nat.mul_le_mul_right B hlt'
            linarith
          · by_cases heq : slot.val = i.val.val
            · rw [← heq]; omega
            · have : (slot.val + 1) * B ≤ i.val.val * B := Nat.mul_le_mul_right B (by omega)
              linarith
        · intro i hi
          have : a + B + (r + 1 - B) = a + (r + 1) := by omega
          rw [this] at hi ⊢
          exact hright i hi
      · have ha_out : ¬ ∃ i : { slot : Fin k // isGood slot },
            blkStart + i.val.val * B ≤ a ∧ a < blkStart + i.val.val * B + B := by
          rintro ⟨i, hi1, hi2⟩
          by_cases heq : blkStart + i.val.val * B = a
          · have hle : blkStart + i.val.val * B + B ≤ a + (r + 1) :=
              hright i (by omega)
            exact h ⟨i.val, i.2, heq.symm, by omega⟩
          · have hlt := hleft i (by omega)
            omega
        have hweq : w₁ ⟨a, ha⟩ = w₂ ⟨a, ha⟩ := hw ⟨a, ha⟩ ha_out
        have hih := ih r (Nat.lt_succ_self r) (a + 1) ?_ ?_
        · rw [hih, hweq]
        · intro i hi
          by_cases heq : blkStart + i.val.val * B = a
          · exfalso; exact ha_out ⟨i, by omega, by omega⟩
          · have := hleft i (by omega); omega
        · intro i hi
          have : a + 1 + r = a + (r + 1) := by omega
          rw [this] at hi ⊢
          exact hright i hi
      · rfl

/-- If good slot `i` starts outside `[a, a + rem)`, updating `op i` leaves `intervalOpAux` unchanged. -/
lemma intervalOpAux_indep {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
    (w : Word s) (i : { slot : Fin k // isGood slot })
    (A : Module.End ℂ (StateSpace H M)) :
    ∀ rem a, (blkStart + i.val.val * B < a ∨ a + rem ≤ blkStart + i.val.val * B) →
      intervalOpAux hH p blkStart hB isGood (Function.update op i A) w rem a =
      intervalOpAux hH p blkStart hB isGood op w rem a := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro a hout
    cases rem with
    | zero => simp [intervalOpAux]
    | succ r =>
      unfold intervalOpAux
      split_ifs with h ha
      · dsimp only
        set slot := Classical.choose h
        have hslot := Classical.choose_spec h
        have hne : (⟨slot, hslot.1⟩ : { slot : Fin k // isGood slot }) ≠ i := by
          intro heq
          have hv : slot.val = i.val.val := congrArg (fun z => z.val.val) heq
          rw [hv] at hslot
          omega
        rw [Function.update_of_ne hne]
        have hih := ih (r + 1 - B) (by omega) (a + B) (by omega)
        rw [hih]
      · have hih := ih r (Nat.lt_succ_self r) (a + 1) (by omega)
        rw [hih]
      · rfl

/-- If good slot `i` is contained in `[a, a + rem)` and no good slot straddles `a`,
then `intervalOpAux` is additive in `op i`. -/
lemma intervalOpAux_update_add {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
    (w : Word s) (i : { slot : Fin k // isGood slot })
    (A₁ A₂ : Module.End ℂ (StateSpace H M)) :
    ∀ rem a,
      a + rem ≤ s →
      a ≤ blkStart + i.val.val * B →
      blkStart + i.val.val * B + B ≤ a + rem →
      intervalOpAux hH p blkStart hB isGood (Function.update op i (A₁ + A₂)) w rem a =
      intervalOpAux hH p blkStart hB isGood (Function.update op i A₁) w rem a +
      intervalOpAux hH p blkStart hB isGood (Function.update op i A₂) w rem a := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro a har h1 h2
    cases rem with
    | zero => omega
    | succ r =>
      unfold intervalOpAux
      split_ifs with h ha
      · dsimp only
        set slot := Classical.choose h
        have hslot := Classical.choose_spec h
        have ha_eq : a = blkStart + slot.val * B := hslot.2.1
        have hBle : B ≤ r + 1 := hslot.2.2
        by_cases heq : (⟨slot, hslot.1⟩ : { slot : Fin k // isGood slot }) = i
        · have hv : slot.val = i.val.val := congrArg (fun z => z.val.val) heq
          rw [hv] at ha_eq
          rw [heq, Function.update_self, Function.update_self, Function.update_self]
          have hind1 := intervalOpAux_indep hH p blkStart hB isGood op w i (A₁ + A₂)
            (r + 1 - B) (a + B) (Or.inl (by omega))
          have hind2 := intervalOpAux_indep hH p blkStart hB isGood op w i A₁
            (r + 1 - B) (a + B) (Or.inl (by omega))
          have hind3 := intervalOpAux_indep hH p blkStart hB isGood op w i A₂
            (r + 1 - B) (a + B) (Or.inl (by omega))
          rw [hind1, hind2, hind3, LinearMap.comp_add]
        · rw [Function.update_of_ne heq, Function.update_of_ne heq, Function.update_of_ne heq]
          have hslot_lt : slot.val < i.val.val := by
            have hne_val : slot.val ≠ i.val.val := fun hv => heq (Subtype.ext (Fin.ext hv))
            by_contra hge
            have : i.val.val < slot.val := by omega
            have hmul : i.val.val * B < slot.val * B := Nat.mul_lt_mul_of_pos_right this hB
            omega
          have hstep_le : a + B ≤ blkStart + i.val.val * B := by
            have : (slot.val + 1) * B ≤ i.val.val * B := Nat.mul_le_mul_right B hslot_lt
            linarith
          have hih := ih (r + 1 - B) (by omega) (a + B) (by omega) hstep_le (by omega)
          rw [hih, LinearMap.add_comp]
      · have ha_lt : a < blkStart + i.val.val * B := by
          by_contra hge
          have ha_eq : a = blkStart + i.val.val * B := by omega
          exact h ⟨i.val, i.2, ha_eq, by omega⟩
        have hih := ih r (Nat.lt_succ_self r) (a + 1) (by omega) (by omega) (by omega)
        rw [hih, LinearMap.add_comp]
      · omega

/-- If good slot `i` is contained in `[a, a + rem)`, then `intervalOpAux` is homogeneous in `op i`. -/
lemma intervalOpAux_update_smul {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s B k : ℕ}
    (p : StateSpace H M) (blkStart : ℕ) (hB : 1 ≤ B)
    (isGood : Fin k → Prop) [DecidablePred isGood]
    (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
    (w : Word s) (i : { slot : Fin k // isGood slot })
    (c : ℂ) (A : Module.End ℂ (StateSpace H M)) :
    ∀ rem a,
      a + rem ≤ s →
      a ≤ blkStart + i.val.val * B →
      blkStart + i.val.val * B + B ≤ a + rem →
      intervalOpAux hH p blkStart hB isGood (Function.update op i (c • A)) w rem a =
      c • intervalOpAux hH p blkStart hB isGood (Function.update op i A) w rem a := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro a har h1 h2
    cases rem with
    | zero => omega
    | succ r =>
      unfold intervalOpAux
      split_ifs with h ha
      · dsimp only
        set slot := Classical.choose h
        have hslot := Classical.choose_spec h
        have ha_eq : a = blkStart + slot.val * B := hslot.2.1
        have hBle : B ≤ r + 1 := hslot.2.2
        by_cases heq : (⟨slot, hslot.1⟩ : { slot : Fin k // isGood slot }) = i
        · have hv : slot.val = i.val.val := congrArg (fun z => z.val.val) heq
          rw [hv] at ha_eq
          rw [heq, Function.update_self, Function.update_self]
          have hind1 := intervalOpAux_indep hH p blkStart hB isGood op w i (c • A)
            (r + 1 - B) (a + B) (Or.inl (by omega))
          have hind2 := intervalOpAux_indep hH p blkStart hB isGood op w i A
            (r + 1 - B) (a + B) (Or.inl (by omega))
          rw [hind1, hind2, LinearMap.comp_smul]
        · rw [Function.update_of_ne heq, Function.update_of_ne heq]
          have hslot_lt : slot.val < i.val.val := by
            have hne_val : slot.val ≠ i.val.val := fun hv => heq (Subtype.ext (Fin.ext hv))
            by_contra hge
            have : i.val.val < slot.val := by omega
            have hmul : i.val.val * B < slot.val * B := Nat.mul_lt_mul_of_pos_right this hB
            omega
          have hstep_le : a + B ≤ blkStart + i.val.val * B := by
            have : (slot.val + 1) * B ≤ i.val.val * B := Nat.mul_le_mul_right B hslot_lt
            linarith
          have hih := ih (r + 1 - B) (by omega) (a + B) (by omega) hstep_le (by omega)
          rw [hih, LinearMap.smul_comp]
      · have ha_lt : a < blkStart + i.val.val * B := by
          by_contra hge
          have ha_eq : a = blkStart + i.val.val * B := by omega
          exact h ⟨i.val, i.2, ha_eq, by omega⟩
        have hih := ih r (Nat.lt_succ_self r) (a + 1) (by omega) (by omega) (by omega)
        rw [hih, LinearMap.smul_comp]
      · omega

/-- Product of gap evaluations packaged as a single `MultilinearMap` in the good-slot operators! -/
def gapMultilinear {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s t B k : ℕ}
    (p : StateSpace H M) (P : LongPlacement s t)
    (blkStart : ℕ) (hB : 1 ≤ B) (hblk : blkStart + k * B ≤ s)
    (w : Word s) :
    MultilinearMap ℂ
      (fun _ : { slot : Fin k // ∀ x, blkStart + slot.val * B ≤ x → x < blkStart + slot.val * B + B → ¬ P.isLong x } =>
        Module.End ℂ (StateSpace H M)) ℂ := by
  classical
  let isGood : Fin k → Prop := fun slot =>
    ∀ x, blkStart + slot.val * B ≤ x → x < blkStart + slot.val * B + B → ¬ P.isLong x
  let gapFactor (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
      (g : Fin (t + 1)) : ℂ :=
    if P.gapStart g = P.gapEnd g then 1
    else evalZero M (intervalOpAux hH p blkStart hB isGood op w
      (P.gapEnd g - P.gapStart g) (P.gapStart g) p)
  have hgood_gap : ∀ i : { slot : Fin k // isGood slot },
      ∃! g : Fin (t + 1), P.gapStart g ≤ blkStart + i.val.val * B ∧
        blkStart + i.val.val * B + B ≤ P.gapEnd g := by
    intro i
    have hi_le : blkStart + i.val.val * B + B ≤ s := by
      have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
      linarith
    exact P.exists_unique_gap_of_good_interval (by omega) hi_le i.2
  have hgap_indep : ∀ (op : { slot : Fin k // isGood slot } → Module.End ℂ (StateSpace H M))
      (i : { slot : Fin k // isGood slot }) (A : Module.End ℂ (StateSpace H M))
      (g : Fin (t + 1)),
      ¬ (P.gapStart g ≤ blkStart + i.val.val * B ∧ blkStart + i.val.val * B + B ≤ P.gapEnd g) →
      gapFactor (Function.update op i A) g = gapFactor op g := by
    intro op i A g hnot
    obtain ⟨g₀, hg₀, huniq⟩ := hgood_gap i
    have hne : g ≠ g₀ := fun heq => hnot (heq ▸ hg₀)
    have hout : blkStart + i.val.val * B < P.gapStart g ∨
        P.gapStart g + (P.gapEnd g - P.gapStart g) ≤ blkStart + i.val.val * B := by
      have hge := P.gapStart_le_gapEnd g
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsep := P.gapEnd_lt_gapStart_of_lt hlt
        right; omega
      · have hsep := P.gapEnd_lt_gapStart_of_lt hgt
        left; omega
    dsimp only [gapFactor]
    split_ifs with heq
    · rfl
    · rw [intervalOpAux_indep hH p blkStart hB isGood op w i A _ _ hout]
  exact
    { toFun := fun op => ∏ g : Fin (t + 1), gapFactor op g
      map_update_add' := by
        intro inst op i A₁ A₂
        obtain rfl : inst = Subtype.instDecidableEq := Subsingleton.elim _ _
        obtain ⟨g₀, hg₀, huniq⟩ := hgood_gap i
        have hg₀_ne : P.gapStart g₀ ≠ P.gapEnd g₀ := by omega
        have hsplit : ∀ A, (∏ g : Fin (t + 1), gapFactor (Function.update op i A) g) =
            gapFactor (Function.update op i A) g₀ *
            ∏ g ∈ Finset.univ.erase g₀, gapFactor op g := by
          intro A
          rw [← Finset.mul_prod_erase Finset.univ (fun g => gapFactor (Function.update op i A) g)
            (Finset.mem_univ g₀)]
          congr 1
          apply Finset.prod_congr rfl
          intro g hg
          have hne : g ≠ g₀ := Finset.ne_of_mem_erase hg
          exact hgap_indep op i A g (fun h => hne (huniq g h))
        rw [hsplit (A₁ + A₂), hsplit A₁, hsplit A₂, ← add_mul]
        congr 1
        dsimp only [gapFactor]
        rw [if_neg hg₀_ne, if_neg hg₀_ne, if_neg hg₀_ne]
        have har : P.gapStart g₀ + (P.gapEnd g₀ - P.gapStart g₀) ≤ s := by
          have := P.gapStart_le_gapEnd g₀; have := P.gapEnd_le g₀; omega
        rw [intervalOpAux_update_add hH p blkStart hB isGood op w i A₁ A₂ _ _ har hg₀.1 (by omega)]
        simp [LinearMap.add_apply, map_add]
      map_update_smul' := by
        intro inst op i c A
        obtain rfl : inst = Subtype.instDecidableEq := Subsingleton.elim _ _
        obtain ⟨g₀, hg₀, huniq⟩ := hgood_gap i
        have hg₀_ne : P.gapStart g₀ ≠ P.gapEnd g₀ := by omega
        have hsplit : ∀ A', (∏ g : Fin (t + 1), gapFactor (Function.update op i A') g) =
            gapFactor (Function.update op i A') g₀ *
            ∏ g ∈ Finset.univ.erase g₀, gapFactor op g := by
          intro A'
          rw [← Finset.mul_prod_erase Finset.univ (fun g => gapFactor (Function.update op i A') g)
            (Finset.mem_univ g₀)]
          congr 1
          apply Finset.prod_congr rfl
          intro g hg
          have hne : g ≠ g₀ := Finset.ne_of_mem_erase hg
          exact hgap_indep op i A' g (fun h => hne (huniq g h))
        rw [hsplit (c • A), hsplit A, smul_eq_mul, ← mul_assoc]
        congr 1
        dsimp only [gapFactor]
        rw [if_neg hg₀_ne, if_neg hg₀_ne]
        have har : P.gapStart g₀ + (P.gapEnd g₀ - P.gapStart g₀) ≤ s := by
          have := P.gapStart_le_gapEnd g₀; have := P.gapEnd_le g₀; omega
        rw [intervalOpAux_update_smul hH p blkStart hB isGood op w i c A _ _ har hg₀.1 (by omega)]
        simp [LinearMap.smul_apply, map_smul, smul_eq_mul] }

/-- **Main Fixed-Placement Exterior Alternation Vanishing Theorem:**
If a complete aligned block `[blkStart, blkStart + k * B) ⊆ [0, s)` has strictly more than
`(∑_{b ≤ M} finrank (H b)) ^ 2` good (long-free) packets for a fixed `LongPlacement s t`,
then for EVERY short-factor state `p` with `evalZero M p = 0`, EVERY long-factor tensor `q`,
EVERY `outerWeight : Word s → ℂ` depending only on positions outside the good packets of that block,
and EVERY `packet : Fin k → Vec B`, the alternating pairing vanishes identically! -/
theorem fixed_placement_pairing_eq_zero {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n)) {M s t B k : ℕ}
    (p : StateSpace H M) (hp0 : evalZero M p = 0)
    (P : LongPlacement s t) (q : ∀ r : Fin t, Vec (P.len r))
    (blkStart : ℕ) (hB : 1 ≤ B) (hblk : blkStart + k * B ≤ s)
    (outerWeight : Word s → ℂ)
    (houter : ∀ w₁ w₂ : Word s,
      (∀ x : Fin s,
        (¬ ∃ slot : Fin k,
          (∀ y, blkStart + slot.val * B ≤ y → y < blkStart + slot.val * B + B → ¬ P.isLong y) ∧
          blkStart + slot.val * B ≤ x.val ∧ x.val < blkStart + slot.val * B + B) →
        w₁ x = w₂ x) →
      outerWeight w₁ = outerWeight w₂)
    (hdim : (∑ b : Fin (M + 1), Module.finrank ℂ (H b)) ^ 2 <
      ((Finset.univ : Finset (Fin k)).filter (fun slot =>
        ∀ y, blkStart + slot.val * B ≤ y → y < blkStart + slot.val * B + B → ¬ P.isLong y)).card)
    (packet : Fin k → Vec B) :
    ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
      (∑ w : Word s, outerWeight w *
        (∏ j : Fin k, (packet (σ j)).ofLp (subword w (blkStart + j.val * B) B (by
          have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
          linarith))) *
        longPlacementCoord p P q w) = 0 := by
  classical
  let isGood : Fin k → Prop := fun slot =>
    ∀ y, blkStart + slot.val * B ≤ y → y < blkStart + slot.val * B + B → ¬ P.isLong y
  let Good := { slot : Fin k // isGood slot }
  let Bad := { slot : Fin k // ¬ isGood slot }
  let split : Good ⊕ Bad ≃ Fin k := Equiv.sumCompl isGood
  have hcardGood : Module.finrank ℂ (Module.End ℂ (StateSpace H M)) < Fintype.card Good := by
    rw [finrank_end_stateSpace]
    have hEq : Fintype.card Good =
        ((Finset.univ : Finset (Fin k)).filter isGood).card := by
      simpa [Good] using Fintype.card_subtype isGood
    rw [hEq]
    exact hdim
  -- Split `Word s` into outside positions and good-packet subwords.
  let inGood (x : Fin s) : Prop :=
    ∃ i : Good, blkStart + i.val.val * B ≤ x.val ∧ x.val < blkStart + i.val.val * B + B
  let Outside := { x : Fin s // ¬ inGood x }
  have hinGood_uniq : ∀ (x : Fin s) (i₁ i₂ : Good),
      blkStart + i₁.val.val * B ≤ x.val → x.val < blkStart + i₁.val.val * B + B →
      blkStart + i₂.val.val * B ≤ x.val → x.val < blkStart + i₂.val.val * B + B →
      i₁ = i₂ := by
    intro x i₁ i₂ h1a h1b h2a h2b
    by_contra hne
    have hne' : i₁.val.val ≠ i₂.val.val := fun h => hne (Subtype.ext (Fin.ext h))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (i₁.val.val + 1) * B ≤ i₂.val.val * B := Nat.mul_le_mul_right B hlt
      linarith
    · have : (i₂.val.val + 1) * B ≤ i₁.val.val * B := Nat.mul_le_mul_right B hgt
      linarith
  let toSplit (w : Word s) : (Outside → Fin 2) × (Good → Word B) :=
    (fun x => w x.val, fun i => subword w (blkStart + i.val.val * B) B (by
      have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
      linarith))
  let ofSplit (pair : (Outside → Fin 2) × (Good → Word B)) : Word s :=
    fun x =>
      if h : inGood x then
        let i := Classical.choose h
        let hi : blkStart + i.val.val * B ≤ x.val ∧ x.val < blkStart + i.val.val * B + B :=
          Classical.choose_spec h
        pair.2 i ⟨x.val - (blkStart + i.val.val * B), by have := hi.1; have := hi.2; omega⟩
      else
        pair.1 ⟨x, h⟩
  have hleft : Function.LeftInverse ofSplit toSplit := by
    intro w
    funext x
    dsimp only [ofSplit, toSplit]
    split_ifs with h
    · have hi := Classical.choose_spec h
      simp only [subword]
      refine congrArg w (Fin.ext ?_)
      dsimp only
      have h1 := hi.1
      have h2 := hi.2
      omega
    · rfl
  have hright : Function.RightInverse ofSplit toSplit := by
    rintro ⟨w_out, w_good⟩
    apply Prod.ext
    · funext x
      dsimp only [toSplit, ofSplit]
      rw [dif_neg x.2]
    · funext i j
      dsimp only [toSplit, ofSplit, subword]
      let x₀ : Fin s := ⟨blkStart + i.val.val * B + j.val, by
        have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
        linarith [j.isLt]⟩
      have hx_in : inGood x₀ := ⟨i, by dsimp [x₀]; omega, by dsimp [x₀]; omega⟩
      change (if h : inGood x₀ then _ else _) = w_good i j
      rw [dif_pos hx_in]
      have hi' := Classical.choose_spec hx_in
      have heq : Classical.choose hx_in = i :=
        hinGood_uniq x₀ (Classical.choose hx_in) i hi'.1 hi'.2 (by dsimp [x₀]; omega) (by dsimp [x₀]; omega)
      have hj_eq : x₀.val - (blkStart + (Classical.choose hx_in).val.val * B) = j.val := by
        rw [heq]; dsimp [x₀]; omega
      have hfin : (⟨x₀.val - (blkStart + (Classical.choose hx_in).val.val * B), by
          have := hi'.1; have := hi'.2; omega⟩ : Fin B) = j := Fin.ext hj_eq
      rw [hfin, heq]
  let wordEquiv : Word s ≃ (Outside → Fin 2) × (Good → Word B) :=
    ⟨toSplit, ofSplit, hleft, hright⟩
  -- For any `w_out`, define a canonical full word `baseWord w_out` extending `w_out` by zeros on good slots.
  let baseWord (w_out : Outside → Fin 2) : Word s := ofSplit (w_out, fun _ _ => 0)
  have hagree_out : ∀ (w_out : Outside → Fin 2) (w_good : Good → Word B) (x : Fin s),
      ¬ inGood x → ofSplit (w_out, w_good) x = baseWord w_out x := by
    intro w_out w_good x hx
    dsimp only [baseWord, ofSplit]
    rw [dif_neg hx, dif_neg hx]
  -- Evaluate the pairing as a function of `pkts : Fin k → Vec B`
  let evaluate (pkts : Fin k → Vec B) : ℂ :=
    ∑ w : Word s, outerWeight w *
      (∏ j : Fin k, (pkts j).ofLp (subword w (blkStart + j.val * B) B (by
        have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
        linarith))) *
      longPlacementCoord p P q w
  -- Factor `evaluate (Sum.elim good bad ∘ split.symm)` through `packetTransferOp hH p B`!
  have hfactor : ∀ bad : Bad → Vec B,
      ∃ F : MultilinearMap ℂ (fun _ : Good => Module.End ℂ (StateSpace H M)) ℂ,
        ∀ good : Good → Vec B,
          evaluate (Sum.elim good bad ∘ split.symm) =
            F (fun i => packetTransferOp hH p B (good i)) := by
    intro bad
    let cWeight (w_out : Outside → Fin 2) : ℂ :=
      let w0 := baseWord w_out
      outerWeight w0 *
      (∏ b : Bad, (bad b).ofLp (subword w0 (blkStart + b.val.val * B) B (by
        have h1 : (b.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.val.isLt
        linarith))) *
      (∏ r : Fin t, (q r).ofLp (subword w0 (P.start r) (P.len r) (P.end_le r)))
    let F : MultilinearMap ℂ (fun _ : Good => Module.End ℂ (StateSpace H M)) ℂ :=
      ∑ w_out : Outside → Fin 2,
        cWeight w_out • gapMultilinear hH p P blkStart hB hblk (baseWord w_out)
    refine ⟨F, fun good => ?_⟩
    -- Expand `F (fun i => packetTransferOp ... (good i))`
    have hF_eval : F (fun i => packetTransferOp hH p B (good i)) =
        ∑ w_out : Outside → Fin 2, cWeight w_out *
          ∑ w_good : Good → Word B,
            (∏ i : Good, (good i).ofLp (w_good i)) *
            gapMultilinear hH p P blkStart hB hblk (baseWord w_out)
              (fun i => wordOp (stepOp hH p) (w_good i)) := by
      simp only [F, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro w_out _
      congr 1
      have hexp := (gapMultilinear hH p P blkStart hB hblk (baseWord w_out)).map_sum_finset
        (fun i (u : Word B) => (good i).ofLp u • wordOp (stepOp hH p) u)
        (fun _ => (Finset.univ : Finset (Word B)))
      have harg : (fun i : Good => packetTransferOp hH p B (good i)) =
          (fun i : Good => ∑ u ∈ (Finset.univ : Finset (Word B)),
            (good i).ofLp u • wordOp (stepOp hH p) u) := rfl
      rw [harg, hexp]
      have huniv : Fintype.piFinset (fun _ : Good => (Finset.univ : Finset (Word B))) =
          Finset.univ := by
        ext f; simp
      rw [huniv]
      apply Finset.sum_congr rfl
      intro w_good _
      exact (gapMultilinear hH p P blkStart hB hblk (baseWord w_out)).map_smul_univ
        (fun i => (good i).ofLp (w_good i)) (fun i => wordOp (stepOp hH p) (w_good i))
    rw [hF_eval]
    -- Rewrite `evaluate` via `wordEquiv`
    dsimp only [evaluate]
    rw [← Equiv.sum_comp wordEquiv.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w_out _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w_good _
    let w := ofSplit (w_out, w_good)
    change outerWeight w *
        (∏ j : Fin k, ((Sum.elim good bad ∘ split.symm) j).ofLp
          (subword w (blkStart + j.val * B) B _)) *
        longPlacementCoord p P q w = _
    -- Split `∏ j : Fin k` into `Good` and `Bad` via `split`
    have hprod_split :
        (∏ j : Fin k, ((Sum.elim good bad ∘ split.symm) j).ofLp
          (subword w (blkStart + j.val * B) B (by
            have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
            linarith))) =
        (∏ i : Good, (good i).ofLp (w_good i)) *
        (∏ b : Bad, (bad b).ofLp (subword (baseWord w_out) (blkStart + b.val.val * B) B (by
          have h1 : (b.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.val.isLt
          linarith))) := by
      rw [← Equiv.prod_comp split, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        have hsub : subword w (blkStart + (split (Sum.inl i)).val * B) B (by
            have h1 : ((split (Sum.inl i)).val + 1) * B ≤ k * B :=
              Nat.mul_le_mul_right B (split (Sum.inl i)).isLt
            linarith) = w_good i := by
          have h2 := congrFun (congrArg Prod.snd (hright (w_out, w_good))) i
          exact h2
        rw [hsub]
      · apply Finset.prod_congr rfl
        intro b _
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        refine congrArg (bad b).ofLp ?_
        funext j
        simp only [subword]
        apply hagree_out w_out w_good
        rintro ⟨i, hi1, hi2⟩
        have hne : i.val.val ≠ b.val.val := by
          intro heq
          exact b.2 (Fin.ext heq ▸ i.2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (i.val.val + 1) * B ≤ b.val.val * B := Nat.mul_le_mul_right B hlt
          have h2 : (split (Sum.inr b)).val = b.val.val := rfl
          dsimp only at hi1 hi2
          rw [h2] at hi1 hi2
          linarith [j.isLt]
        · have h1 : (b.val.val + 1) * B ≤ i.val.val * B := Nat.mul_le_mul_right B hgt
          have h2 : (split (Sum.inr b)).val = b.val.val := rfl
          dsimp only at hi1 hi2
          rw [h2] at hi1 hi2
          linarith [j.isLt]
    -- Outer weight agrees between `w` and `baseWord w_out`
    have houter_eq : outerWeight w = outerWeight (baseWord w_out) :=
      houter w (baseWord w_out) (fun x hx => hagree_out w_out w_good x (by
        rintro ⟨i, hi1, hi2⟩; exact hx ⟨i.val, i.2, hi1, hi2⟩))
    -- Long factors agree between `w` and `baseWord w_out`
    have hlong_eq : (∏ r : Fin t, (q r).ofLp (subword w (P.start r) (P.len r) (P.end_le r))) =
        ∏ r : Fin t, (q r).ofLp (subword (baseWord w_out) (P.start r) (P.len r) (P.end_le r)) := by
      apply Finset.prod_congr rfl
      intro r _
      refine congrArg (q r).ofLp ?_
      funext j
      simp only [subword]
      apply hagree_out w_out w_good
      rintro ⟨i, hi1, hi2⟩
      exact i.2 (P.start r + j.val) hi1 hi2 ⟨r, by omega, by omega⟩
    -- Short gap product equals `gapMultilinear (baseWord w_out)`!
    have hgap_eq : (∏ g : Fin (t + 1), shortGapVal p P g w) =
        gapMultilinear hH p P blkStart hB hblk (baseWord w_out)
          (fun i => wordOp (stepOp hH p) (w_good i)) := by
      dsimp only [gapMultilinear, MultilinearMap.coe_mk]
      apply Finset.prod_congr rfl
      intro g _
      by_cases hemp : P.gapStart g = P.gapEnd g
      · rw [if_pos hemp]
        dsimp only [shortGapVal]
        exact shortParseSum_zero p (by omega) _
      · rw [if_neg hemp]
        have hlt : P.gapStart g < P.gapEnd g := lt_of_le_of_ne (P.gapStart_le_gapEnd g) hemp
        have hlen_pos : 1 ≤ P.gapEnd g - P.gapStart g := by omega
        -- Replace `baseWord w_out` by `w` inside `intervalOpAux` using `intervalOpAux_congr_word`!
        have hcongr : intervalOpAux hH p blkStart hB isGood
            (fun i => wordOp (stepOp hH p) (w_good i)) (baseWord w_out)
            (P.gapEnd g - P.gapStart g) (P.gapStart g) =
            intervalOpAux hH p blkStart hB isGood
            (fun i => wordOp (stepOp hH p) (w_good i)) w
            (P.gapEnd g - P.gapStart g) (P.gapStart g) := by
          apply intervalOpAux_congr_word hH p blkStart hB isGood _ (baseWord w_out) w
          · intro x hx; exact (hagree_out w_out w_good x hx).symm
          · intro i hi
            -- No good slot straddles `P.gapStart g`!
            have hi_le : blkStart + i.val.val * B + B ≤ s := by
              have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
              linarith
            obtain ⟨g₀, hg₀, _⟩ := P.exists_unique_gap_of_good_interval (by omega) hi_le i.2
            by_cases hlt' : g₀ < g
            · have hsep := P.gapEnd_lt_gapStart_of_lt hlt'; omega
            · have hge : g ≤ g₀ := not_lt.mp hlt'
              by_cases heq : g = g₀
              · subst heq; omega
              · have hsep := P.gapEnd_lt_gapStart_of_lt (lt_of_le_of_ne hge heq)
                have := P.gapStart_le_gapEnd g
                omega
          · intro i hi
            have hi_le : blkStart + i.val.val * B + B ≤ s := by
              have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
              linarith
            obtain ⟨g₀, hg₀, _⟩ := P.exists_unique_gap_of_good_interval (by omega) hi_le i.2
            have hend_eq : P.gapStart g + (P.gapEnd g - P.gapStart g) = P.gapEnd g := by omega
            rw [hend_eq] at hi ⊢
            by_cases hlt' : g₀ < g
            · have hsep := P.gapEnd_lt_gapStart_of_lt hlt'
              have := P.gapStart_le_gapEnd g; omega
            · have hge : g ≤ g₀ := not_lt.mp hlt'
              by_cases heq : g = g₀
              · subst heq; omega
              · have hsep := P.gapEnd_lt_gapStart_of_lt (lt_of_le_of_ne hge heq)
                omega
        rw [hcongr]
        have hwgood_eq : (fun i : Good => wordOp (stepOp hH p) (w_good i)) =
            (fun i : Good => wordOp (stepOp hH p)
              (subword w (blkStart + i.val.val * B) B (by
                have h1 : (i.val.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.val.isLt
                linarith))) := by
          funext i
          congr 1
          exact (congrFun (congrArg Prod.snd (hright (w_out, w_good))) i).symm
        rw [hwgood_eq, intervalOpAux_eq_wordOp hH p blkStart hB isGood hblk w
          (P.gapEnd g - P.gapStart g) (P.gapStart g) (by have := P.gapEnd_le g; omega)]
        -- Now invoke `evalZero_wordOp_stepOp`!
        let m := P.gapEnd g - P.gapStart g - 1
        have hm : m + 1 = P.gapEnd g - P.gapStart g := by omega
        have hcast1 := wordOp_cast (stepOp hH p) hm.symm
          (subword w (P.gapStart g) (P.gapEnd g - P.gapStart g) (by have := P.gapEnd_le g; omega))
        have hcast2 := shortParseSum_cast p hm.symm
          (subword w (P.gapStart g) (P.gapEnd g - P.gapStart g) (by have := P.gapEnd_le g; omega))
        rw [← hcast1, evalZero_wordOp_stepOp hH p hp0, hcast2]
        rfl
    rw [hprod_split, houter_eq, longPlacementCoord, hlong_eq, hgap_eq]
    dsimp only [cWeight]
    ring
  have hmain := fixed_placement_altSum_eq_zero hcardGood split (packetTransferOp hH p B)
    evaluate hfactor packet
  simpa only [evaluate, Units.smul_def, zsmul_eq_mul, Int.cast_inj] using hmain

/-! ### Section 5A: Compositions, Long-Placement Fiber Identity, and 1-Variable Polynomial Extraction -/

/-- All compositions of `s : ℕ` into positive parts (`List ℕ` with `∀ x ∈ L, 1 ≤ x` and `L.sum = s`). -/
def comps : ℕ → List (List ℕ)
  | 0 => [[]]
  | s + 1 =>
    (List.finRange (s + 1)).flatMap fun k =>
      (comps (s - k.val)).map fun rest => (k.val + 1) :: rest
termination_by s => s
decreasing_by omega

lemma mem_comps_iff : ∀ {s : ℕ} {L : List ℕ},
    L ∈ comps s ↔ (∀ x ∈ L, 1 ≤ x) ∧ L.sum = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro L
    cases s with
    | zero =>
      simp only [comps, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => rfl
        | cons x xs =>
          have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
          simp at hsum; omega
    | succ s =>
      simp only [comps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨k, rest, hrest, rfl⟩
        have hih := (ih (s - k.val) (by omega)).mp hrest
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hih.1 x hx'
        · simp only [List.sum_cons, hih.2]; omega
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => simp at hsum
        | cons x xs =>
          have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
          simp only [List.sum_cons] at hsum
          have hk_lt : x - 1 < s + 1 := by omega
          refine ⟨⟨x - 1, hk_lt⟩, xs, ?_, ?_⟩
          · change xs ∈ comps (s - (x - 1))
            rw [ih (s - (x - 1)) (by omega)]
            exact ⟨fun y hy => hpos y (List.mem_cons_of_mem x hy), by omega⟩
          · congr 1; dsimp; omega

/-- Word-coordinate product along a composition `L` starting at position `pos` inside `w : Word s`. -/
def listWordVal (a : (m : ℕ) → Vec m) {s : ℕ} (w : Word s) : ℕ → List ℕ → ℂ
  | _, [] => 1
  | pos, x :: xs =>
    (if h : pos + x ≤ s then (a x).ofLp (subword w pos x h) else 0) *
    listWordVal a w (pos + x) xs

lemma listWordVal_subword (a : (m : ℕ) → Vec m) {s : ℕ} (w : Word s) (a0 len : ℕ)
    (hlen : a0 + len ≤ s) :
    ∀ (pos : ℕ) (L : List ℕ), pos + L.sum ≤ len →
      listWordVal a (subword w a0 len hlen) pos L =
      listWordVal a w (a0 + pos) L
  | _, [], _ => rfl
  | pos, x :: xs, h => by
    simp only [List.sum_cons] at h
    have h1 : pos + x ≤ len := by omega
    have h2 : a0 + pos + x ≤ s := by omega
    simp only [listWordVal, dif_pos h1, dif_pos h2]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg (a x).ofLp (funext fun i => ?_)
      simp only [subword]
      congr 1; ext; dsimp; omega
    · have hih := listWordVal_subword a w a0 len hlen (pos + x) xs (by omega)
      rw [hih, Nat.add_assoc]

lemma listWordVal_append (a : (m : ℕ) → Vec m) {s : ℕ} (w : Word s) :
    ∀ (pos : ℕ) (L₁ L₂ : List ℕ),
      listWordVal a w pos (L₁ ++ L₂) =
      listWordVal a w pos L₁ * listWordVal a w (pos + L₁.sum) L₂
  | pos, [], L₂ => by simp [listWordVal]
  | pos, x :: xs, L₂ => by
    simp only [List.cons_append, listWordVal, List.sum_cons]
    rw [listWordVal_append a w (pos + x) xs L₂, mul_assoc, Nat.add_assoc]

/-- Marked short-factor state `p_w : StateSpace H M` with `p_w 0 = 0` and `p_w b = w_var ^ (code b) • a_H b`. -/
def markedState {H : (n : ℕ) → Submodule ℂ (Vec n)} (M : ℕ)
    (a_H : ∀ m : ℕ, H m) (code : ℕ → ℕ) (w_var : ℂ) : StateSpace H M :=
  fun b => if b.val = 0 then 0 else (w_var ^ code b.val) • a_H b.val

lemma evalZero_markedState {H : (n : ℕ) → Submodule ℂ (Vec n)} (M : ℕ)
    (a_H : ∀ m : ℕ, H m) (code : ℕ → ℕ) (w_var : ℂ) :
    evalZero M (markedState M a_H code w_var) = 0 := by
  simp [evalZero, markedState]
  rfl

/-- Exact expansion of `shortParseSum (markedState ...)` as the marked sum over short compositions! -/
lemma shortParseSum_markedState {H : (n : ℕ) → Submodule ℂ (Vec n)} (M : ℕ)
    (a_H : ∀ m : ℕ, H m) (code : ℕ → ℕ) (w_var : ℂ) :
    ∀ {m : ℕ} (w : Word m),
      shortParseSum (markedState M a_H code w_var) w =
      ∑ L ∈ (comps m).toFinset.filter (fun L => ∀ x ∈ L, x ≤ M),
        w_var ^ (L.map code).sum * listWordVal (fun n => (a_H n : Vec n)) w 0 L := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w
    cases m with
    | zero =>
      simp [shortParseSum, comps, listWordVal, Finset.filter_singleton]
    | succ m =>
      rw [shortParseSum]
      let S := (comps (m + 1)).toFinset.filter (fun L => ∀ x ∈ L, x ≤ M)
      let headVal (L : List ℕ) : Fin (m + 1) :=
        if h : L.head! - 1 < m + 1 then ⟨L.head! - 1, h⟩ else ⟨0, Nat.zero_lt_succ m⟩
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := headVal)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hM : k.val + 1 ≤ M
      · rw [dif_pos hM]
        have hhead : (markedState M a_H code w_var ⟨k.val + 1, Nat.lt_succ_of_le hM⟩ : Vec (k.val + 1)).ofLp
            (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩) =
            w_var ^ code (k.val + 1) * (a_H (k.val + 1) : Vec (k.val + 1)).ofLp
              (subword w 0 (k.val + 1) (by omega)) := by
          simp only [markedState, Nat.succ_ne_zero, ↓reduceIte, SetLike.val_smul, PiLp.smul_apply,
            smul_eq_mul]
          refine congrArg (w_var ^ code (k.val + 1) * ·) ?_
          refine congrArg (a_H (k.val + 1) : Vec (k.val + 1)).ofLp (funext fun i => ?_)
          simp [subword]
        rw [hhead]
        let w_tail : Word (m - k.val) := fun i => w ⟨k.val + 1 + i.val, by omega⟩
        rw [ih (m - k.val) (by omega) w_tail, Finset.mul_sum]
        let S_tail := (comps (m - k.val)).toFinset.filter (fun L => ∀ x ∈ L, x ≤ M)
        refine Finset.sum_bij (fun rest _ => (k.val + 1) :: rest) ?_ ?_ ?_ ?_
        · intro rest hrest
          have hrest_c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hrest).1)
          have hrest_le := (Finset.mem_filter.mp hrest).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_comps_iff.mpr ⟨?_, ?_⟩), ?_⟩, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hrest_c.1 x hx'
          · simp only [List.sum_cons, hrest_c.2]; omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hM
            · exact hrest_le x hx'
          · simp only [headVal, List.head!_cons, Nat.add_sub_cancel, k.isLt, ↓reduceDIte]
        · intro r₁ _ r₂ _ h; exact (List.cons.inj h).2
        · intro L hL
          have hLS := (Finset.mem_filter.mp hL).1
          have hLhead := (Finset.mem_filter.mp hL).2
          have hLc := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hLS).1)
          have hLle := (Finset.mem_filter.mp hLS).2
          cases L with
          | nil => simp at hLc
          | cons x xs =>
            have hx_pos : 1 ≤ x := hLc.1 x (List.mem_cons_self ..)
            have hx_le : x ≤ m + 1 := by simp at hLc; omega
            have hxk : x = k.val + 1 := by
              simp [headVal, hx_le] at hLhead
              have hv : x - 1 = k.val := congrArg Fin.val hLhead
              omega
            subst hxk
            refine ⟨xs, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_comps_iff.mpr ⟨?_, ?_⟩), ?_⟩, rfl⟩
            · intro y hy; exact hLc.1 y (List.mem_cons_of_mem _ hy)
            · simp at hLc; omega
            · intro y hy; exact hLle y (List.mem_cons_of_mem _ hy)
        · intro rest hrest
          have hrest_sum := (mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hrest).1)).2
          simp only [List.map_cons, List.sum_cons, pow_add, listWordVal, Nat.zero_add]
          have htail_eq : listWordVal (fun n => (a_H n : Vec n)) w_tail 0 rest =
              listWordVal (fun n => (a_H n : Vec n)) w (k.val + 1) rest := by
            have hwsub : w_tail = subword w (k.val + 1) (m - k.val) (by omega) := rfl
            rw [hwsub, listWordVal_subword _ w (k.val + 1) (m - k.val) (by omega) 0 rest (by omega)]
          have hk1' : k.val + 1 ≤ m + 1 := k.isLt
          rw [htail_eq, dif_pos hk1']
          ring
      · rw [dif_neg hM, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro L hL
        exfalso
        have hLS := (Finset.mem_filter.mp hL).1
        have hLhead := (Finset.mem_filter.mp hL).2
        have hLc := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hLS).1)
        have hLle := (Finset.mem_filter.mp hLS).2
        cases L with
        | nil => simp at hLc
        | cons x xs =>
          have hx_pos : 1 ≤ x := hLc.1 x (List.mem_cons_self ..)
          have hx_le_m : x ≤ m + 1 := by simp at hLc; omega
          simp [headVal, hx_le_m] at hLhead
          have hv : x - 1 = k.val := congrArg Fin.val hLhead
          have hxM : x ≤ M := hLle x (List.mem_cons_self ..)
          omega

/-- Extract ordered `(start, len)` intervals of all long entries (`M < x`) from a composition `L`. -/
def extractLongs (M : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | pos, x :: xs =>
    if M < x then (pos, x) :: extractLongs M (pos + x) xs
    else extractLongs M (pos + x) xs

lemma extractLongs_shift (M : ℕ) : ∀ (pos δ : ℕ) (L : List ℕ),
    extractLongs M (pos + δ) L = (extractLongs M pos L).map (fun p => (p.1 + δ, p.2))
  | _, _, [] => rfl
  | pos, δ, x :: xs => by
    simp only [extractLongs]
    split_ifs
    · simp only [List.map_cons]
      congr 1
      have : pos + δ + x = pos + x + δ := by omega
      rw [this, extractLongs_shift M (pos + x) δ xs]
    · have : pos + δ + x = pos + x + δ := by omega
      rw [this, extractLongs_shift M (pos + x) δ xs]

lemma extractLongs_append (M : ℕ) : ∀ (pos : ℕ) (L₁ L₂ : List ℕ),
    extractLongs M pos (L₁ ++ L₂) = extractLongs M pos L₁ ++ extractLongs M (pos + L₁.sum) L₂
  | pos, [], L₂ => by simp [extractLongs]
  | pos, x :: xs, L₂ => by
    simp only [List.cons_append, extractLongs, List.sum_cons]
    split_ifs
    · simp only [List.cons_append]
      congr 1
      rw [extractLongs_append M (pos + x) xs L₂, Nat.add_assoc]
    · rw [extractLongs_append M (pos + x) xs L₂, Nat.add_assoc]

lemma extractLongs_eq_nil_iff (M : ℕ) : ∀ (pos : ℕ) (L : List ℕ),
    extractLongs M pos L = [] ↔ ∀ x ∈ L, x ≤ M
  | _, [] => by simp [extractLongs]
  | pos, x :: xs => by
    simp only [extractLongs]
    split_ifs with h
    · constructor
      · intro hnil; simp at hnil
      · intro hall; exfalso; have := hall x (List.mem_cons_self ..); omega
    · rw [extractLongs_eq_nil_iff M (pos + x) xs]
      constructor
      · intro hall y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hall y hy'
      · intro hall y hy; exact hall y (List.mem_cons_of_mem x hy)

/-- Validity predicate for a list of ordered disjoint long intervals `(start, len)` in `[0, s)`. -/
def ValidLongList (s M : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  (∀ r : Fin P.length, M < (P.get r).2 ∧ (P.get r).1 + (P.get r).2 ≤ s) ∧
  (∀ r₁ r₂ : Fin P.length, r₁ < r₂ → (P.get r₁).1 + (P.get r₁).2 ≤ (P.get r₂).1)

lemma validLongList_extractLongs (M : ℕ) : ∀ (pos s : ℕ) (L : List ℕ),
    pos + L.sum ≤ s →
    ValidLongList s M (extractLongs M pos L) ∧
    (∀ r : Fin (extractLongs M pos L).length, pos ≤ ((extractLongs M pos L).get r).1) := by
  intro pos s L
  induction L generalizing pos with
  | nil =>
    intro _
    exact ⟨⟨fun r => r.elim0, fun r₁ => r₁.elim0⟩, fun r => r.elim0⟩
  | cons x xs ih =>
    intro hsum
    simp only [List.sum_cons] at hsum
    obtain ⟨⟨hv1, hv2⟩, hge⟩ := ih (pos + x) (by omega)
    by_cases hM : M < x
    · have hex : extractLongs M pos (x :: xs) = (pos, x) :: extractLongs M (pos + x) xs := by
        simp [extractLongs, hM]
      rw [hex]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro r
        cases r with | mk rv hr =>
        cases rv with
        | zero => simp; omega
        | succ j =>
          have hj : j < (extractLongs M (pos + x) xs).length := by simp at hr; omega
          simpa using hv1 ⟨j, hj⟩
      · intro r₁ r₂ hlt
        cases r₁ with | mk v₁ h₁ =>
        cases r₂ with | mk v₂ h₂ =>
        cases v₁ with
        | zero =>
          cases v₂ with
          | zero => exfalso; exact lt_irrefl _ hlt
          | succ j₂ =>
            have hj2 : j₂ < (extractLongs M (pos + x) xs).length := by simp at h₂; omega
            have := hge ⟨j₂, hj2⟩
            simpa using this
        | succ j₁ =>
          cases v₂ with
          | zero => exfalso; exact Nat.not_lt_zero _ hlt
          | succ j₂ =>
            have hj1 : j₁ < (extractLongs M (pos + x) xs).length := by simp at h₁; omega
            have hj2 : j₂ < (extractLongs M (pos + x) xs).length := by simp at h₂; omega
            have hlt' : (⟨j₁, hj1⟩ : Fin (extractLongs M (pos + x) xs).length) < ⟨j₂, hj2⟩ := by
              change j₁ < j₂; have : j₁ + 1 < j₂ + 1 := hlt; omega
            simpa using hv2 ⟨j₁, hj1⟩ ⟨j₂, hj2⟩ hlt'
      · intro r
        cases r with | mk rv hr =>
        cases rv with
        | zero => simp
        | succ j =>
          have hj : j < (extractLongs M (pos + x) xs).length := by simp at hr; omega
          have := hge ⟨j, hj⟩
          simp only [List.get_eq_getElem, List.getElem_cons_succ] at this ⊢; omega
    · have hex : extractLongs M pos (x :: xs) = extractLongs M (pos + x) xs := by
        simp [extractLongs, hM]
      rw [hex]
      refine ⟨⟨hv1, hv2⟩, fun r => ?_⟩
      have := hge r; omega

/-- Convert a valid list of long intervals into a `LongPlacement s P.length`. -/
def toLongPlacement {s M : ℕ} (P : List (ℕ × ℕ)) (h : ValidLongList s M P) :
    LongPlacement s P.length where
  start r := (P.get r).1
  len r := (P.get r).2
  len_pos r := by have := (h.1 r).1; omega
  end_le r := (h.1 r).2
  disjoint r₁ r₂ hlt := h.2 r₁ r₂ hlt

lemma head_dropWhile_false {α : Type*} (p : α → Bool) :
    ∀ (L : List α) (x : α) (xs : List α), L.dropWhile p = x :: xs → p x = false
  | [], _, _, h => by simp at h
  | y :: ys, x, xs, h => by
    simp only [List.dropWhile_cons] at h
    cases hp : p y
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      have hxy : y = x := (List.cons.inj h).1
      exact hxy ▸ hp
    · simp only [hp, ↓reduceIte] at h
      exact head_dropWhile_false p ys x xs h

/-- **Exact Fiber Identity:** Summing `w_var ^ (L.map code).sum * listWordVal a w 0 L` over all
compositions `L ∈ comps s` with `extractLongs M 0 L = P_list` gives `longPlacementCoord`! -/
theorem sum_fiber_eq_longPlacementCoord {H : (n : ℕ) → Submodule ℂ (Vec n)} (M : ℕ)
    (a_H : ∀ m : ℕ, H m) (code : ℕ → ℕ) (w_var : ℂ) :
    ∀ {s : ℕ} (P_list : List (ℕ × ℕ)) (hP : ValidLongList s M P_list) (w : Word s),
      ∑ L ∈ (comps s).toFinset.filter (fun L => extractLongs M 0 L = P_list),
        w_var ^ (L.map code).sum * listWordVal (fun n => (a_H n : Vec n)) w 0 L =
      longPlacementCoord (markedState M a_H code w_var) (toLongPlacement P_list hP)
        (fun r => (w_var ^ code ((toLongPlacement P_list hP).len r)) •
          (a_H ((toLongPlacement P_list hP).len r) : Vec ((toLongPlacement P_list hP).len r))) w := by
  classical
  suffices hmain : ∀ (n : ℕ) {s : ℕ} (P_list : List (ℕ × ℕ)), P_list.length = n →
      ∀ (hP : ValidLongList s M P_list) (w : Word s),
        ∑ L ∈ (comps s).toFinset.filter (fun L => extractLongs M 0 L = P_list),
          w_var ^ (L.map code).sum * listWordVal (fun n => (a_H n : Vec n)) w 0 L =
        longPlacementCoord (markedState M a_H code w_var) (toLongPlacement P_list hP)
          (fun r => (w_var ^ code ((toLongPlacement P_list hP).len r)) •
            (a_H ((toLongPlacement P_list hP).len r) : Vec ((toLongPlacement P_list hP).len r))) w by
    intro s P_list hP w
    exact hmain P_list.length P_list rfl hP w
  intro n
  induction n with
  | zero =>
    intro s P_list hlen
    cases P_list with
    | cons _ _ => simp at hlen
    | nil =>
    intro hP w
    simp only [longPlacementCoord, List.length_nil, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    have hgap0 : shortGapVal (markedState M a_H code w_var) (toLongPlacement [] hP) 0 w =
        shortParseSum (markedState M a_H code w_var) w := by
      dsimp only [shortGapVal, LongPlacement.gapStart, LongPlacement.gapEnd, toLongPlacement]
      simp only [Fin.val_zero, List.length_nil]
      have hsub : subword w 0 s (by omega) = w := by funext i; simp [subword]
      exact congrArg (shortParseSum (markedState M a_H code w_var)) hsub
    rw [Fin.prod_univ_one, hgap0, shortParseSum_markedState]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L
    simp only [Finset.mem_filter, extractLongs_eq_nil_iff]
  | succ n ih =>
    intro s P_list hlen
    cases P_list with
    | nil => simp at hlen
    | cons hd rest =>
    intro hP w
    rcases hd with ⟨st, ln⟩
    have hrest_len : rest.length = n := by simpa using hlen
    have hln_gt : M < ln := (hP.1 ⟨0, by simp⟩).1
    have hst_end : st + ln ≤ s := (hP.1 ⟨0, by simp⟩).2
    let s' := s - (st + ln)
    let rest' : List (ℕ × ℕ) := rest.map (fun p => (p.1 - (st + ln), p.2))
    have hrest_ge : ∀ r : Fin rest.length, st + ln ≤ (rest.get r).1 := by
      intro r
      have h0 := hP.2 ⟨0, by simp⟩ ⟨r.val + 1, by simp [r.isLt]⟩ (Fin.mk_lt_mk.mpr (by omega))
      simpa using h0
    have hP' : ValidLongList s' M rest' := by
      refine ⟨?_, ?_⟩
      · intro r
        have hr_lt : r.val < rest.length := by simpa [rest'] using r.isLt
        have h1 := hP.1 ⟨r.val + 1, by simp [hr_lt]⟩
        have hge := hrest_ge ⟨r.val, hr_lt⟩
        simp only [rest', List.get_eq_getElem, List.getElem_map, List.getElem_cons_succ] at h1 hge ⊢
        exact ⟨h1.1, by omega⟩
      · intro r₁ r₂ hlt
        have hr1 : r₁.val < rest.length := by simpa [rest'] using r₁.isLt
        have hr2 : r₂.val < rest.length := by simpa [rest'] using r₂.isLt
        have h12 := hP.2 ⟨r₁.val + 1, by simp [hr1]⟩ ⟨r₂.val + 1, by simp [hr2]⟩
          (Fin.mk_lt_mk.mpr (by have : r₁.val < r₂.val := hlt; omega))
        have hge1 := hrest_ge ⟨r₁.val, hr1⟩
        have hge2 := hrest_ge ⟨r₂.val, hr2⟩
        simp only [rest', List.get_eq_getElem, List.getElem_map, List.getElem_cons_succ] at h12 hge1 hge2 ⊢
        omega
    let w_pre : Word st := subword w 0 st (by omega)
    let w_mid : Word ln := subword w st ln hst_end
    let w_suf : Word s' := subword w (st + ln) s' (by omega)
    -- Factor RHS into `gap0 * long0 * (rest' placement on w_suf)`!
    have hRHS :
        longPlacementCoord (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP)
          (fun r => (w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len r)) •
            (a_H ((toLongPlacement ((st, ln) :: rest) hP).len r) : Vec _)) w =
        (w_var ^ code ln * (a_H ln : Vec ln).ofLp w_mid) *
        shortParseSum (markedState M a_H code w_var) w_pre *
        longPlacementCoord (markedState M a_H code w_var) (toLongPlacement rest' hP')
          (fun r => (w_var ^ code ((toLongPlacement rest' hP').len r)) •
            (a_H ((toLongPlacement rest' hP').len r) : Vec _)) w_suf := by
      simp only [longPlacementCoord]
      have hprodL :
          (∏ x : Fin ((st, ln) :: rest).length,
            ((w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len x)) •
              (a_H ((toLongPlacement ((st, ln) :: rest) hP).len x) : Vec _)).ofLp
              (subword w ((toLongPlacement ((st, ln) :: rest) hP).start x)
                ((toLongPlacement ((st, ln) :: rest) hP).len x)
                ((toLongPlacement ((st, ln) :: rest) hP).end_le x))) =
          ((w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len 0)) •
              (a_H ((toLongPlacement ((st, ln) :: rest) hP).len 0) : Vec _)).ofLp
              (subword w ((toLongPlacement ((st, ln) :: rest) hP).start 0)
                ((toLongPlacement ((st, ln) :: rest) hP).len 0)
                ((toLongPlacement ((st, ln) :: rest) hP).end_le 0)) *
          ∏ r : Fin rest.length,
            ((w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len r.succ)) •
              (a_H ((toLongPlacement ((st, ln) :: rest) hP).len r.succ) : Vec _)).ofLp
              (subword w ((toLongPlacement ((st, ln) :: rest) hP).start r.succ)
                ((toLongPlacement ((st, ln) :: rest) hP).len r.succ)
                ((toLongPlacement ((st, ln) :: rest) hP).end_le r.succ)) :=
        Fin.prod_univ_succ (n := rest.length) _
      have hprodG :
          (∏ g : Fin (((st, ln) :: rest).length + 1),
            shortGapVal (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP) g w) =
          shortGapVal (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP) 0 w *
          ∏ g : Fin (rest.length + 1),
            shortGapVal (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP) g.succ w :=
        Fin.prod_univ_succ (n := rest.length + 1) _
      rw [hprodL, hprodG]
      -- Match long factor 0
      have hL0 : ((w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len 0)) •
            (a_H ((toLongPlacement ((st, ln) :: rest) hP).len 0) : Vec _)).ofLp
            (subword w ((toLongPlacement ((st, ln) :: rest) hP).start 0)
              ((toLongPlacement ((st, ln) :: rest) hP).len 0)
              ((toLongPlacement ((st, ln) :: rest) hP).end_le 0)) =
          w_var ^ code ln * (a_H ln : Vec ln).ofLp w_mid := by
        change ((w_var ^ code ln) • (a_H ln : Vec ln)).ofLp w_mid = _
        simp [PiLp.smul_apply, smul_eq_mul]
      -- Match remaining long factors `r.succ` with `rest'` on `w_suf`
      have hLrest :
          (∏ r : Fin rest.length,
            ((w_var ^ code ((toLongPlacement ((st, ln) :: rest) hP).len r.succ)) •
              (a_H ((toLongPlacement ((st, ln) :: rest) hP).len r.succ) : Vec _)).ofLp
              (subword w ((toLongPlacement ((st, ln) :: rest) hP).start r.succ)
                ((toLongPlacement ((st, ln) :: rest) hP).len r.succ)
                ((toLongPlacement ((st, ln) :: rest) hP).end_le r.succ))) =
          ∏ r : Fin rest'.length,
            ((w_var ^ code ((toLongPlacement rest' hP').len r)) •
              (a_H ((toLongPlacement rest' hP').len r) : Vec _)).ofLp
              (subword w_suf ((toLongPlacement rest' hP').start r)
                ((toLongPlacement rest' hP').len r)
                ((toLongPlacement rest' hP').end_le r)) := by
        have hlenEq : rest.length = rest'.length := by simp [rest']
        refine Finset.prod_bij (fun r _ => Fin.cast hlenEq r) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.cast_injective hlenEq h)
          (fun r _ => ⟨Fin.cast hlenEq.symm r, Finset.mem_univ _, by simp⟩) ?_
        intro r _
        have hge : st + ln ≤ rest[r.val].1 := hrest_ge r
        have hlen1 : (toLongPlacement ((st, ln) :: rest) hP).len r.succ = rest[r.val].2 := rfl
        have hlen2 : (toLongPlacement rest' hP').len (Fin.cast hlenEq r) = rest[r.val].2 := by
          simp [toLongPlacement, rest']
        have hst1 : (toLongPlacement ((st, ln) :: rest) hP).start r.succ = rest[r.val].1 := rfl
        have hst2 : (toLongPlacement rest' hP').start (Fin.cast hlenEq r) = rest[r.val].1 - (st + ln) := by
          simp [toLongPlacement, rest']
        change (w_var ^ code rest[r.val].2 • (a_H rest[r.val].2 : Vec rest[r.val].2)).ofLp
            (subword w rest[r.val].1 rest[r.val].2 _) =
          (w_var ^ code ((toLongPlacement rest' hP').len (Fin.cast hlenEq r)) •
            (a_H ((toLongPlacement rest' hP').len (Fin.cast hlenEq r)) : Vec _)).ofLp
            (subword w_suf ((toLongPlacement rest' hP').start (Fin.cast hlenEq r))
              ((toLongPlacement rest' hP').len (Fin.cast hlenEq r)) _)
        have hr_eq : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = st + ln + a₂) (hb : b₁ = b₂)
            (h1 : a₁ + b₁ ≤ s) (h2 : a₂ + b₂ ≤ s'),
            (w_var ^ code b₁ • (a_H b₁ : Vec b₁)).ofLp (subword w a₁ b₁ h1) =
            (w_var ^ code b₂ • (a_H b₂ : Vec b₂)).ofLp (subword w_suf a₂ b₂ h2) := by
          intro a₁ a₂ b₁ b₂ ha hb h1 h2
          subst hb
          simp only [PiLp.smul_apply, smul_eq_mul]
          refine congrArg (w_var ^ code b₁ * ·) (congrArg (a_H b₁ : Vec b₁).ofLp (funext fun i => ?_))
          simp only [subword, w_suf]
          congr 1; ext; dsimp; omega
        exact hr_eq _ _ _ _ (by rw [hst2]; omega) hlen2.symm _ _
      -- Match gap 0 with `shortParseSum w_pre`
      have hG0 : shortGapVal (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP) 0 w =
          shortParseSum (markedState M a_H code w_var) w_pre := by
        dsimp only [shortGapVal, LongPlacement.gapStart, LongPlacement.gapEnd, toLongPlacement]
        simp only [Fin.val_zero, List.length_cons]
        rfl
      -- Match remaining gaps `g.succ` with gaps of `rest'` on `w_suf`
      have hGrest :
          (∏ g : Fin (rest.length + 1),
            shortGapVal (markedState M a_H code w_var) (toLongPlacement ((st, ln) :: rest) hP) g.succ w) =
          ∏ g : Fin (rest'.length + 1),
            shortGapVal (markedState M a_H code w_var) (toLongPlacement rest' hP') g w_suf := by
        have hlenEq : rest.length + 1 = rest'.length + 1 := by simp [rest']
        refine Finset.prod_bij (fun g _ => Fin.cast hlenEq g) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.cast_injective hlenEq h)
          (fun g _ => ⟨Fin.cast hlenEq.symm g, Finset.mem_univ _, by simp⟩) ?_
        intro g _
        let P1 := toLongPlacement ((st, ln) :: rest) hP
        let P2 := toLongPlacement rest' hP'
        let g' : Fin (rest'.length + 1) := Fin.cast hlenEq g
        have hgs : P1.gapStart g.succ = st + ln + P2.gapStart g' := by
          dsimp only [P1, P2, g', LongPlacement.gapStart, toLongPlacement]
          cases g with | mk gv hgv =>
          cases gv with
          | zero => simp
          | succ m =>
            have hm : m < rest.length := by omega
            have hge : st + ln ≤ rest[m].1 := hrest_ge ⟨m, hm⟩
            simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
              Fin.val_cast, List.get_eq_getElem, List.getElem_cons_succ, rest', List.getElem_map]
            omega
        have hge_end : P1.gapEnd g.succ = st + ln + P2.gapEnd g' := by
          dsimp only [P1, P2, g', LongPlacement.gapEnd, toLongPlacement]
          by_cases hgt : g.val < rest.length
          · have hge := hrest_ge ⟨g.val, hgt⟩
            have hgt1 : g.succ.val < ((st, ln) :: rest).length := by simp [hgt]
            have hgt2 : g'.val < rest'.length := by simp [g', rest', hgt]
            rw [dif_pos hgt1, dif_pos hgt2]
            simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, Fin.val_cast,
              rest', List.getElem_map]
            have : st + ln ≤ (rest[g.val]'hgt).1 := hge
            omega
          · have hgt1 : ¬ g.succ.val < ((st, ln) :: rest).length := by simp; omega
            have hgt2 : ¬ g'.val < rest'.length := by simp [g', rest']; omega
            rw [dif_neg hgt1, dif_neg hgt2]
            omega
        have hdiff : P1.gapEnd g.succ - P1.gapStart g.succ = P2.gapEnd g' - P2.gapStart g' := by
          omega
        dsimp only [shortGapVal]
        have hcast := shortParseSum_cast (markedState M a_H code w_var) hdiff
          (subword w (P1.gapStart g.succ) (P1.gapEnd g.succ - P1.gapStart g.succ) (by
            have := P1.gapStart_le_gapEnd g.succ; have := P1.gapEnd_le g.succ; omega))
        rw [← hcast]
        congr 1
        funext i
        simp only [subword, w_suf]
        congr 1; ext
        change P1.gapStart g.succ + i.val = st + ln + (P2.gapStart g' + i.val)
        omega
      rw [hL0, hLrest, hG0, hGrest]
      ring
    rw [hRHS, shortParseSum_markedState, ← ih rest' (by simp [rest', hrest_len]) hP' w_suf]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    let S_pre := (comps st).toFinset.filter (fun L => ∀ x ∈ L, x ≤ M)
    let S_suf := (comps s').toFinset.filter (fun L => extractLongs M 0 L = rest')
    let S_tot := (comps s).toFinset.filter (fun L => extractLongs M 0 L = (st, ln) :: rest)
    symm
    refine Finset.sum_bij (fun p _ => p.1 ++ ln :: p.2) ?_ ?_ ?_ ?_
    · rintro ⟨L_pre, L_suf⟩ hp
      have h1 := (Finset.mem_product.mp hp).1
      have h2 := (Finset.mem_product.mp hp).2
      have h1c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
      have h1le := (Finset.mem_filter.mp h1).2
      have h2c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
      have h2ex := (Finset.mem_filter.mp h2).2
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_comps_iff.mpr ⟨?_, ?_⟩), ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact h1c.1 x hx1
        · rcases List.mem_cons.mp hx2 with rfl | hx3
          · omega
          · exact h2c.1 x hx3
      · simp only [List.sum_append, List.sum_cons, h1c.2, h2c.2]; omega
      · rw [extractLongs_append, (extractLongs_eq_nil_iff M 0 L_pre).mpr h1le, List.nil_append]
        simp only [Nat.zero_add, h1c.2, extractLongs, hln_gt, ↓reduceIte]
        congr 1
        have hsh := extractLongs_shift M 0 (st + ln) L_suf
        simp only [Nat.zero_add] at hsh
        rw [hsh, h2ex]
        simp only [rest', List.map_map]
        refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
        have hge := hrest_ge ⟨i, hi2⟩
        simp only [List.getElem_map, Function.comp_apply]
        exact Prod.ext (by have : st + ln ≤ rest[i].1 := hge; omega) rfl
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have ha1 := (mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).1)).2
      have ha2 := (mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1)).2
      have h1le := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
      have h2le := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
      -- Compare first element `> M` in `a₁ ++ ln :: b₁ = a₂ ++ ln :: b₂`!
      have hlen_eq : a₁.length = a₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hget := congrArg (fun L => L[a₁.length]?) heq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
          have hmem : a₂[a₁.length] ∈ a₂ := List.getElem_mem hlt
          have hle := h2le _ hmem
          have : ln = a₂[a₁.length] := Option.some.inj hget
          omega
        · have hget := congrArg (fun L => L[a₂.length]?) heq
          rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt] at hget
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
          have hmem : a₁[a₂.length] ∈ a₁ := List.getElem_mem hgt
          have hle := h1le _ hmem
          have : a₁[a₂.length] = ln := Option.some.inj hget
          omega
      have ha_eq : a₁ = a₂ := by
        have := congrArg (List.take a₁.length) heq
        rw [List.take_left, hlen_eq, List.take_left] at this
        exact this
      subst ha_eq
      have hb_eq : b₁ = b₂ := (List.cons.inj (List.append_cancel_left heq)).2
      exact Prod.ext rfl hb_eq
    · intro L hL
      have hLc := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hL).1)
      have hLex := (Finset.mem_filter.mp hL).2
      -- Split `L` at its first element `> M` using `List.span`!
      let L_pre := L.takeWhile (fun x => decide (x ≤ M))
      let L_rem := L.dropWhile (fun x => decide (x ≤ M))
      have hsplit : L = L_pre ++ L_rem :=
        (List.takeWhile_append_dropWhile (p := fun y => decide (y ≤ M)) (l := L)).symm
      have hpre_le : ∀ x ∈ L_pre, x ≤ M := by
        intro x hx
        exact of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ≤ M)) (l := L) hx)
      cases hrem_eq : L_rem with
      | nil =>
        exfalso
        rw [hsplit, hrem_eq, List.append_nil] at hLex
        rw [(extractLongs_eq_nil_iff M 0 L_pre).mpr hpre_le] at hLex
        simp at hLex
      | cons x L_suf =>
        have hx_gt : M < x := by
          have hnot := head_dropWhile_false (fun y => decide (y ≤ M)) L x L_suf hrem_eq
          simp at hnot; omega
        rw [hsplit, hrem_eq, extractLongs_append, (extractLongs_eq_nil_iff M 0 L_pre).mpr hpre_le,
          List.nil_append] at hLex
        simp only [Nat.zero_add, extractLongs, hx_gt, ↓reduceIte] at hLex
        have hhd_eq := (List.cons.inj hLex).1
        have htl_eq := (List.cons.inj hLex).2
        have hst_eq : L_pre.sum = st := congrArg Prod.fst hhd_eq
        have hln_eq : x = ln := congrArg Prod.snd hhd_eq
        refine ⟨(L_pre, L_suf), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_comps_iff.mpr ⟨?_, hst_eq⟩), hpre_le⟩
          intro y hy
          exact hLc.1 y (by rw [hsplit]; exact List.mem_append_left _ hy)
        · refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_comps_iff.mpr ⟨?_, ?_⟩), ?_⟩
          · intro y hy
            exact hLc.1 y (by rw [hsplit, hrem_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          · have hsum := hLc.2
            rw [hsplit, hrem_eq, List.sum_append, List.sum_cons, hst_eq, hln_eq] at hsum
            dsimp only
            omega
          · have hsh := extractLongs_shift M 0 (st + ln) L_suf
            simp only [Nat.zero_add] at hsh
            rw [hst_eq, hln_eq] at htl_eq
            have hmap : rest' = (extractLongs M 0 L_suf).map (fun p => (p.1 + (st + ln) - (st + ln), p.2)) := by
              dsimp only [rest']
              rw [← htl_eq, hsh, List.map_map]
              rfl
            rw [hmap]
            refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
            simp only [List.getElem_map]
            exact Prod.ext (by omega) rfl
        · dsimp only; rw [← hln_eq, ← hrem_eq, ← hsplit]
    · rintro ⟨L_pre, L_suf⟩ hp
      have h1c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1)
      have h2c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1)
      dsimp only at h1c h2c
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, pow_add]
      rw [listWordVal_append]
      have hpre_sum : L_pre.sum = st := h1c.2
      have hsuf_sum : L_suf.sum = s' := h2c.2
      simp only [Nat.zero_add, hpre_sum, listWordVal, dif_pos hst_end]
      have hpre_val : listWordVal (fun n => (a_H n : Vec n)) w_pre 0 L_pre =
          listWordVal (fun n => (a_H n : Vec n)) w 0 L_pre := by
        simpa [w_pre] using listWordVal_subword (fun n => (a_H n : Vec n)) w 0 st (by omega) 0 L_pre (by omega)
      have hsuf_val : listWordVal (fun n => (a_H n : Vec n)) w_suf 0 L_suf =
          listWordVal (fun n => (a_H n : Vec n)) w (st + ln) L_suf := by
        simpa [w_suf] using listWordVal_subword (fun n => (a_H n : Vec n)) w (st + ln) s' (by omega) 0 L_suf (by omega)
      have hmid_eq : subword w (0 + L_pre.sum) ln (by omega) = w_mid := by
        funext i; simp only [subword, w_mid]; congr 1; ext; dsimp; omega
      rw [hpre_val, hsuf_val, hmid_eq]
      ring

/-- **1-Variable Polynomial Bucket Vanishing Theorem:**
If every composition `L ∈ comps s` with `(L.map code).sum = E₀` yields a long placement violating
the clipped contamination bound `(1)`, and `ψ : Word s → ℂ` admits an alternating `k`-packet
expansion on every complete block `b₀ : Fin c₀` inside `[φ, φ + c₀ * (k * B))`, then the
`E₀`-bucket sum pairs to **`0`** against `ψ`! -/
theorem bucket_pairing_eq_zero_of_violates {H : (n : ℕ) → Submodule ℂ (Vec n)}
    (hH : ∀ m n, H (m + n) ≤ tprodSpan (H m) (H n))
    {M s B k D2 φ c₀ : ℕ}
    (hB : 1 ≤ B) (hk : 1 ≤ k)
    (hφ : φ < k * B) (hc₀ : φ + c₀ * (k * B) ≤ s) (hrem : s - (φ + c₀ * (k * B)) < k * B)
    (hD2 : (∑ b : Fin (M + 1), Module.finrank ℂ (H b)) ^ 2 ≤ D2)
    (a_H : ∀ m : ℕ, H m) (code : ℕ → ℕ) (E₀ : ℕ)
    (hviol : ∀ (L : List ℕ) (hL : L ∈ comps s), (L.map code).sum = E₀ →
      let P_list := extractLongs M 0 L
      let hP := (validLongList_extractLongs M 0 s L (by rw [(mem_comps_iff.mp hL).2]; omega)).1
      let P := toLongPlacement P_list hP
      let shortSet := (Finset.range s).filter (fun x => ¬ P.isLong x)
      let S_clip := shortSet.card + ∑ r : Fin P_list.length, min (P.len r) (2 * (k * B))
      ¬ ((shortSet.card : ℝ) ≤
        ((D2 : ℝ) / (k : ℝ)) * (S_clip : ℝ) + 2 * (B : ℝ) * (P_list.length : ℝ) + 2 * ((k * B : ℕ) : ℝ)))
    (ψ : Word s → ℂ)
    (hψ_alt : ∀ b₀ : Fin c₀,
      ∃ (outerWeight : Word s → ℂ) (packet : Fin k → Vec B),
        (∀ w₁ w₂ : Word s,
          (∀ x : Fin s,
            (¬ (φ + b₀.val * (k * B) ≤ x.val ∧ x.val < φ + b₀.val * (k * B) + k * B)) →
            w₁ x = w₂ x) →
          outerWeight w₁ = outerWeight w₂) ∧
        (∀ w : Word s,
          ψ w = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * outerWeight w *
            ∏ j : Fin k, (packet (σ j)).ofLp
              (subword w (φ + b₀.val * (k * B) + j.val * B) B (by
                have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
                have h2 : (b₀.val + 1) * (k * B) ≤ c₀ * (k * B) := Nat.mul_le_mul_right (k * B) b₀.isLt
                nlinarith)))) :
    ∑ L ∈ (comps s).toFinset.filter (fun L => (L.map code).sum = E₀),
      (∑ w : Word s, ψ w * listWordVal (fun n => (a_H n : Vec n)) w 0 L) = 0 := by
  classical
  let allComps := (comps s).toFinset
  let placements := allComps.image (extractLongs M 0)
  have hvalidP : ∀ P_list ∈ placements, ValidLongList s M P_list := by
    intro P_list hP
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
    exact (validLongList_extractLongs M 0 s L (by rw [(mem_comps_iff.mp (List.mem_toFinset.mp hL)).2]; omega)).1
  let hasBadBlock (P_list : List (ℕ × ℕ)) : Prop :=
    ∃ (hP : ValidLongList s M P_list) (b₀ : Fin c₀),
      D2 < ((Finset.univ : Finset (Fin k)).filter (fun slot =>
        ∀ y, φ + b₀.val * (k * B) + slot.val * B ≤ y →
             y < φ + b₀.val * (k * B) + slot.val * B + B →
             ¬ (toLongPlacement P_list hP).isLong y)).card
  let goodP := placements.filter (fun P_list => ¬ hasBadBlock P_list)
  let badP := placements.filter hasBadBlock
  let coeffOf (L : List ℕ) : ℂ :=
    ∑ w : Word s, ψ w * listWordVal (fun n => (a_H n : Vec n)) w 0 L
  let fPoly : Polynomial ℂ :=
    ∑ L ∈ allComps, Polynomial.C (coeffOf L) * Polynomial.X ^ (L.map code).sum
  let gPoly : Polynomial ℂ :=
    ∑ P_list ∈ goodP,
      ∑ L ∈ allComps.filter (fun L => extractLongs M 0 L = P_list),
        Polynomial.C (coeffOf L) * Polynomial.X ^ (L.map code).sum
  -- Step 1: `fPoly` and `gPoly` agree at EVERY `w_var : ℂ` (by Section 4 on `badP`!)
  have heval_eq : ∀ w_var : ℂ, fPoly.eval w_var = gPoly.eval w_var := by
    intro w_var
    have hsplit_f : fPoly.eval w_var =
        ∑ P_list ∈ placements,
          ∑ L ∈ allComps.filter (fun L => extractLongs M 0 L = P_list),
            coeffOf L * w_var ^ (L.map code).sum := by
      simp only [fPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Finset.sum_fiberwise_of_maps_to (s := allComps) (t := placements)
        (g := extractLongs M 0) (fun L hL => Finset.mem_image_of_mem _ hL)]
    have hsplit_g : gPoly.eval w_var =
        ∑ P_list ∈ goodP,
          ∑ L ∈ allComps.filter (fun L => extractLongs M 0 L = P_list),
            coeffOf L * w_var ^ (L.map code).sum := by
      simp only [gPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [hsplit_f, hsplit_g]
    have hpart : placements = goodP ∪ badP := by
      ext x; simp only [goodP, badP, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint goodP badP := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    rw [hpart, Finset.sum_union hdisj, add_eq_left]
    apply Finset.sum_eq_zero
    intro P_list hP_bad
    have hP_mem : P_list ∈ placements := (Finset.mem_filter.mp hP_bad).1
    obtain ⟨hP, b₀, hgood_gt⟩ := (Finset.mem_filter.mp hP_bad).2
    have hfiber :
        (∑ L ∈ allComps.filter (fun L => extractLongs M 0 L = P_list),
          coeffOf L * w_var ^ (L.map code).sum) =
        ∑ w : Word s, ψ w *
          longPlacementCoord (markedState M a_H code w_var) (toLongPlacement P_list hP)
            (fun r => (w_var ^ code ((toLongPlacement P_list hP).len r)) •
              (a_H ((toLongPlacement P_list hP).len r) : Vec _)) w := by
      have h1 : ∀ L ∈ allComps.filter (fun L => extractLongs M 0 L = P_list),
          coeffOf L * w_var ^ (L.map code).sum =
          ∑ w : Word s, ψ w *
            (w_var ^ (L.map code).sum * listWordVal (fun n => (a_H n : Vec n)) w 0 L) := by
        intro L _
        simp only [coeffOf, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.mul_sum, sum_fiber_eq_longPlacementCoord M a_H code w_var P_list hP w]
    rw [hfiber]
    obtain ⟨outerWeight, packet, houter, hψ_eq⟩ := hψ_alt b₀
    have hblk : φ + b₀.val * (k * B) + k * B ≤ s := by
      have h2 : (b₀.val + 1) * (k * B) ≤ c₀ * (k * B) := Nat.mul_le_mul_right (k * B) b₀.isLt
      nlinarith
    have hrewrite :
        (∑ w : Word s, ψ w *
          longPlacementCoord (markedState M a_H code w_var) (toLongPlacement P_list hP)
            (fun r => (w_var ^ code ((toLongPlacement P_list hP).len r)) •
              (a_H ((toLongPlacement P_list hP).len r) : Vec _)) w) =
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
          (∑ w : Word s, outerWeight w *
            (∏ j : Fin k, (packet (σ j)).ofLp
              (subword w (φ + b₀.val * (k * B) + j.val * B) B (by
                have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
                linarith))) *
            longPlacementCoord (markedState M a_H code w_var) (toLongPlacement P_list hP)
              (fun r => (w_var ^ code ((toLongPlacement P_list hP).len r)) •
                (a_H ((toLongPlacement P_list hP).len r) : Vec _)) w) := by
      simp_rw [hψ_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _; ring
    rw [hrewrite]
    refine fixed_placement_pairing_eq_zero hH (markedState M a_H code w_var)
      (evalZero_markedState M a_H code w_var) (toLongPlacement P_list hP) _
      (φ + b₀.val * (k * B)) hB hblk outerWeight ?_ (lt_of_le_of_lt hD2 hgood_gt) packet
    intro w₁ w₂ hw
    refine houter w₁ w₂ (fun x hx => hw x ?_)
    rintro ⟨slot, _, h1, h2⟩
    have h3 : (slot.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B slot.isLt
    exact hx ⟨by omega, by nlinarith⟩
  -- Step 2: By `Polynomial.funext`, `fPoly = gPoly`, so `fPoly.coeff E₀ = gPoly.coeff E₀`!
  have hpoly_eq : fPoly = gPoly := Polynomial.funext heval_eq
  have hcoeff_eq : fPoly.coeff E₀ = gPoly.coeff E₀ := congrArg (fun p => p.coeff E₀) hpoly_eq
  -- Step 3: `gPoly.coeff E₀ = 0` by `clipped_contamination_ineq` + `hviol`!
  have hg_zero : gPoly.coeff E₀ = 0 := by
    simp only [gPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro P_list hP_good
    apply Finset.sum_eq_zero
    intro L hL
    have hL_in : L ∈ comps s := List.mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hL_ex : extractLongs M 0 L = P_list := (Finset.mem_filter.mp hL).2
    have hP_valid : ValidLongList s M P_list := hvalidP P_list (Finset.mem_filter.mp hP_good).1
    have hnot_bad : ¬ hasBadBlock P_list := (Finset.mem_filter.mp hP_good).2
    have hne : E₀ ≠ (L.map code).sum := by
      intro heq
      have hgood_all : ∀ b₀ : Fin c₀,
          ((Finset.univ : Finset (Fin k)).filter (fun slot =>
            ∀ y, φ + b₀.val * (k * B) + slot.val * B ≤ y →
                 y < φ + b₀.val * (k * B) + slot.val * B + B →
                 ¬ (toLongPlacement P_list hP_valid).isLong y)).card ≤ D2 := by
        intro b₀
        by_contra hgt
        exact hnot_bad ⟨hP_valid, b₀, by omega⟩
      have hclip := clipped_contamination_ineq hB hk hφ hc₀ hrem (toLongPlacement P_list hP_valid) hgood_all
      have hv := hviol L hL_in heq.symm
      subst hL_ex
      exact hv hclip
    simp [hne]
  -- Step 4: `fPoly.coeff E₀` IS the `E₀`-bucket sum!
  have hf_eq : fPoly.coeff E₀ =
      ∑ L ∈ (comps s).toFinset.filter (fun L => (L.map code).sum = E₀),
        (∑ w : Word s, ψ w * listWordVal (fun n => (a_H n : Vec n)) w 0 L) := by
    simp only [fPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L; simp only [allComps, Finset.mem_filter]; tauto
  rw [← hf_eq, hcoeff_eq, hg_zero]


end Part3A


section Part3B
open Finset.HasAntidiagonal
/-! ## Section 1: Exterior Histogram Cost & Violating Stage Existence -/

/-- A surviving histogram with small clipped and endpoint contributions needs
many factors longer than the cutoff. All counts are cast to reals. -/
theorem long_factor_charge {N t P shortEnds clipped : ℝ}
    (hP : 1 ≤ P)
    (hs : N - t ≤ clipped + 2 * P * t + shortEnds)
    (hc : clipped ≤ N / 4) (he : shortEnds ≤ N / 4) (ht : 0 ≤ t) :
    N ≤ 6 * P * t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) ht]

/-- Summing disjoint length-interval charges gives the harmonic lower bound. -/
theorem harmonic_charge {ι : Type*} (s : Finset ι) (P t width slope : ι → ℝ)
    {N cost : ℝ} (ht : ∀ i ∈ s, 0 ≤ t i) (hw : ∀ i ∈ s, P i ≤ 32 * width i)
    (hs : ∀ i ∈ s, 0 ≤ slope i) (hn : ∀ i ∈ s, N ≤ 6 * P i * t i)
    (hc : ∑ i ∈ s, width i * t i * slope i ≤ cost) :
    N * (∑ i ∈ s, slope i) ≤ 192 * cost := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, 192 * (width i * t i * slope i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hw i hi) (ht i hi)
      have h' : N ≤ 192 * (width i * t i) := by linarith [hn i hi]
      calc
        _ ≤ (192 * (width i * t i)) * slope i :=
          mul_le_mul_of_nonneg_right h' (hs i hi)
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/-- Above any fixed scale, a finite band has arbitrarily large harmonic mass. -/
theorem harmonic_band (J : ℕ) (B : ℝ) :
    ∃ k : ℕ, B < ∑ i ∈ Finset.range k, (1 / ((J + i : ℕ) + 1) : ℝ) := by
  let f : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have h := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (B + ∑ i ∈ Finset.range J, f i)).exists
  obtain ⟨n, hn⟩ := h
  have hmono : ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range (J + n), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => by dsimp [f]; positivity)
  change B + ∑ i ∈ Finset.range J, f i < ∑ i ∈ Finset.range n, f i at hn
  rw [Finset.sum_range_add] at hmono
  refine ⟨n, ?_⟩
  change B < ∑ i ∈ Finset.range n, f (J + i)
  linarith

/-- Exchange the order of summation over factors and scales. A factor pays
the full width of every interval whose upper endpoint it exceeds. -/
theorem disjoint_interval_charges {ι κ : Type*} (scales : Finset ι) (factors : Finset κ)
    (len : κ → ℕ) (cut : ι → ℕ) (price : ι → ℝ) (g : ℕ → ℝ)
    (budget : ∀ x ∈ factors,
      (∑ i ∈ scales, if cut i < len x then price i else 0) ≤ g (len x)) :
    (∑ i ∈ scales, price i * ((factors.filter (fun x => cut i < len x)).card : ℝ)) ≤
      ∑ x ∈ factors, g (len x) := by
  calc
    _ = ∑ i ∈ scales, ∑ x ∈ factors, if cut i < len x then price i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum budget

private lemma list_length_eq_filter_add (L : List ℕ) (M : ℕ) :
    L.length = (L.filter (fun x => x ≤ M)).length + (L.filter (fun x => M < x)).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ≤ M
    · have hnot : ¬ (M < x) := by omega
      simp [hx, hnot, ih]
      omega
    · have hgt : M < x := by omega
      simp [hx, hgt, ih]
      omega

private lemma list_length_le_sum_of_pos (L : List ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x (by simp)
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]
    have := ih hxs
    omega

private lemma finset_filter_card_getElem (L : List ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter fun idx : Fin L.length => (p L[idx] : Prop)).card =
      (L.filter p).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    simp only [List.length_cons] at *
    rw [Fin.sum_univ_succ]
    have h0 : (x :: xs)[(0 : Fin (xs.length + 1))] = x := rfl
    have hs : ∀ i : Fin xs.length, (x :: xs)[i.succ] = xs[i] := fun _ => rfl
    simp only [h0, hs, List.filter_cons]
    have hrest : (∑ i : Fin xs.length, if (p xs[i] : Prop) then 1 else 0) =
        (Finset.univ.filter fun idx : Fin xs.length => (p xs[idx] : Prop)).card :=
      (Finset.card_filter (fun idx : Fin xs.length => (p xs[idx] : Prop)) Finset.univ).symm
    rw [hrest, ih]
    cases hp : p x <;> simp [add_comm]

private lemma finset_sum_getElem_real (L : List ℕ) (f : ℕ → ℝ) :
    (∑ idx : Fin L.length, f L[idx]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 : (x :: xs)[(0 : Fin (xs.length + 1))] = x := rfl
    have hs : ∀ i : Fin xs.length, (x :: xs)[i.succ] = xs[i] := fun _ => rfl
    simp only [h0, hs, List.map_cons, List.sum_cons]
    rw [ih]

private lemma list_map_min_cast (L : List ℕ) (T : ℕ) :
    (((L.map (fun x : ℕ => min x T)).sum : ℕ) : ℝ) = (L.map (fun x : ℕ => (min x T : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_min, ih]

/-- If a list of positive factor lengths has low `g`-cost across a harmonic band `[J₀ + 1, J₀ + k_band]`,
at least one stage `j` violates the clipped + endpoint upper bound. -/
theorem exists_violating_stage_of_low_cost
    (L B k M T D2 : ℕ → ℕ) (g : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (J₀ k_band : ℕ)
    (hJ₀ : 1 ≤ J₀) (hJ₀_sq : 4 * C ≤ (J₀ : ℝ) ^ 2)
    (hband : 192 * C < ∑ i ∈ Finset.range k_band, (1 / ((J₀ + i : ℕ) + 1) : ℝ))
    (hB : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band), 1 ≤ B j)
    (hL_mono : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band), L j ≤ L (J₀ + k_band))
    (hB_le : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band), B j ≤ 32 * (M j - T (j - 1)))
    (hD2 : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band), ((D2 j : ℝ) / (k j : ℝ)) ≤ 1 / ((j : ℝ) ^ 3))
    (hg_trunc : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
      ∀ l : ℕ, (min l (T j) : ℝ) ≤ (j : ℝ) * g (min l (T (J₀ + k_band))))
    (hg_sum : ∀ l : ℕ,
      (∑ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
        if M j < l then ((M j - T (j - 1) : ℕ) : ℝ) / (j : ℝ) else 0) ≤
        g (min l (T (J₀ + k_band))))
    (n : ℕ) (hn : max 1 (8 * L (J₀ + k_band)) ≤ n)
    (L_list : List ℕ) (hL_pos : ∀ x ∈ L_list, 1 ≤ x) (hL_len : L_list.length = n)
    (hcost : (L_list.map (fun x => g (min x (T (J₀ + k_band))))).sum ≤ C * (n : ℝ)) :
    ∃ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
      ¬ (((L_list.filter (fun x => x ≤ M j)).sum : ℝ) ≤
        ((D2 j : ℝ) / (k j : ℝ)) * ((L_list.map (fun x => min x (T j))).sum : ℝ) +
          2 * (B j : ℝ) * ((L_list.filter (fun x => M j < x)).length : ℝ) + 2 * (L j : ℝ)) := by
  by_contra hnot
  push Not at hnot
  let J₁ := J₀ + k_band
  let S := Finset.Icc (J₀ + 1) J₁
  let N : ℝ := (n : ℝ)
  let t : ℕ → ℝ := fun j => ((L_list.filter (fun x => M j < x)).length : ℝ)
  let P : ℕ → ℝ := fun j => (B j : ℝ)
  let width : ℕ → ℝ := fun j => ((M j - T (j - 1) : ℕ) : ℝ)
  let slope : ℕ → ℝ := fun j => 1 / (j : ℝ)
  have hN_pos : 0 < N := by
    have : 1 ≤ n := le_trans (le_max_left 1 (8 * L J₁)) hn
    dsimp [N]
    exact_mod_cast this
  have hcharge : ∀ j ∈ S, N ≤ 6 * P j * t j := by
    intro j hj
    have hstage := hnot j hj
    have hlen_split := list_length_eq_filter_add L_list (M j)
    have hlen_sum : (L_list.filter (fun x => x ≤ M j)).length ≤
        (L_list.filter (fun x => x ≤ M j)).sum := by
      refine list_length_le_sum_of_pos _ fun x hx => ?_
      exact hL_pos x (List.mem_of_mem_filter hx)
    have hN_sub : N - t j ≤ ((L_list.filter (fun x => x ≤ M j)).sum : ℝ) := by
      have h1 : n = (L_list.filter (fun x => x ≤ M j)).length +
          (L_list.filter (fun x => M j < x)).length := by
        rw [← hL_len]; exact hlen_split
      have h1r : N - t j = ((L_list.filter (fun x => x ≤ M j)).length : ℝ) := by
        have hcast : (n : ℝ) = ((L_list.filter (fun x => x ≤ M j)).length : ℝ) + t j := by
          dsimp [t]
          exact_mod_cast h1
        dsimp [N]
        linarith
      rw [h1r]
      exact_mod_cast hlen_sum
    have hs_ineq : N - t j ≤
        ((D2 j : ℝ) / (k j : ℝ)) * ((L_list.map (fun x => min x (T j))).sum : ℝ) +
          2 * P j * t j + 2 * (L j : ℝ) := le_trans hN_sub hstage
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have hj_mem := Finset.mem_Icc.mp hj
      have : 1 ≤ j := by omega
      exact_mod_cast this
    have hclip_sum_eq : (((L_list.map (fun x : ℕ => min x (T j))).sum : ℕ) : ℝ) =
        ∑ idx : Fin L_list.length, (min L_list[idx] (T j) : ℝ) := by
      rw [list_map_min_cast, finset_sum_getElem_real L_list (fun x : ℕ => (min x (T j) : ℝ))]
    have hclip_map_le : ((L_list.map (fun x => min x (T j))).sum : ℝ) ≤
        (j : ℝ) * (L_list.map (fun x => g (min x (T J₁)))).sum := by
      rw [hclip_sum_eq, ← finset_sum_getElem_real L_list (fun x => g (min x (T J₁))), Finset.mul_sum]
      refine Finset.sum_le_sum fun idx _ => ?_
      exact hg_trunc j hj L_list[idx]
    have hclip_sum_nonneg : 0 ≤ ((L_list.map (fun x => min x (T j))).sum : ℝ) :=
      Nat.cast_nonneg _
    have hclip_le : ((D2 j : ℝ) / (k j : ℝ)) * ((L_list.map (fun x => min x (T j))).sum : ℝ) ≤
        N / 4 := by
      have hprod1 : ((D2 j : ℝ) / (k j : ℝ)) * ((L_list.map (fun x => min x (T j))).sum : ℝ) ≤
          (1 / ((j : ℝ) ^ 3)) * ((j : ℝ) * (C * N)) := by
        refine mul_le_mul (hD2 j hj) ?_ hclip_sum_nonneg (by positivity)
        calc
          ((L_list.map (fun x => min x (T j))).sum : ℝ)
              ≤ (j : ℝ) * (L_list.map (fun x => g (min x (T J₁)))).sum := hclip_map_le
          _ ≤ (j : ℝ) * (C * N) := mul_le_mul_of_nonneg_left hcost hj_pos.le
      have hsq_le : (J₀ : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
        have hj_mem := Finset.mem_Icc.mp hj
        have hle : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show J₀ ≤ j by omega)
        have hJ₀_nonneg : (0 : ℝ) ≤ (J₀ : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hj_sq_pos : 0 < (j : ℝ) ^ 2 := sq_pos_of_pos hj_pos
      have hC_div : C / (j : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hj_sq_pos (by positivity)]
        linarith [hJ₀_sq, hsq_le]
      calc
        ((D2 j : ℝ) / (k j : ℝ)) * ((L_list.map (fun x => min x (T j))).sum : ℝ)
            ≤ (1 / ((j : ℝ) ^ 3)) * ((j : ℝ) * (C * N)) := hprod1
        _ = (C / (j : ℝ) ^ 2) * N := by field_simp [hj_pos.ne']
        _ ≤ (1 / 4) * N := mul_le_mul_of_nonneg_right hC_div hN_pos.le
        _ = N / 4 := by ring
    have he_le : 2 * (L j : ℝ) ≤ N / 4 := by
      have h8 : 8 * L j ≤ n := by
        have h1 := hL_mono j hj
        have h2 := le_trans (le_max_right 1 (8 * L J₁)) hn
        omega
      have h8r : 8 * (L j : ℝ) ≤ N := by
        dsimp [N]
        exact_mod_cast h8
      linarith
    have hPj : 1 ≤ P j := by
      dsimp [P]
      exact_mod_cast hB j hj
    exact long_factor_charge hPj hs_ineq hclip_le he_le (Nat.cast_nonneg _)
  have hcost_disjoint : ∑ j ∈ S, width j * t j * slope j ≤ C * N := by
    have hdisj := disjoint_interval_charges S (Finset.univ : Finset (Fin L_list.length))
      (fun idx => L_list[idx]) M (fun j => width j * slope j)
      (fun l => g (min l (T J₁))) (fun idx _ => by
        simpa [width, slope, div_eq_mul_inv] using hg_sum L_list[idx])
    have hlhs : (∑ j ∈ S, width j * slope j *
        ((Finset.univ.filter fun idx : Fin L_list.length => M j < L_list[idx]).card : ℝ)) =
        ∑ j ∈ S, width j * t j * slope j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcard : (Finset.univ.filter fun idx : Fin L_list.length => M j < L_list[idx]).card =
          (L_list.filter (fun x => M j < x)).length := by
        simpa using finset_filter_card_getElem L_list (fun x => decide (M j < x))
      rw [hcard]
      dsimp [t]
      ring
    have hrhs : (∑ idx : Fin L_list.length, g (min L_list[idx] (T J₁))) ≤ C * N := by
      rw [finset_sum_getElem_real L_list (fun x => g (min x (T J₁)))]
      exact hcost
    linarith
  have hharm : N * (∑ j ∈ S, slope j) ≤ 192 * (C * N) :=
    harmonic_charge S P t width slope
      (fun _ _ => Nat.cast_nonneg _)
      (fun j hj => by dsimp [P, width]; exact_mod_cast hB_le j hj)
      (fun j _ => by dsimp [slope]; positivity)
      hcharge
      hcost_disjoint
  have hsum_eq : (∑ j ∈ S, slope j) =
      ∑ i ∈ Finset.range k_band, (1 / ((J₀ + i : ℕ) + 1) : ℝ) := by
    have hS_eq : S = Finset.Ico (J₀ + 1) (J₀ + 1 + k_band) := by
      ext j
      simp only [S, J₁, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hS_eq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [slope]
    congr 2
    push_cast
    ring
  rw [hsum_eq] at hharm
  have hlt := mul_lt_mul_of_pos_left hband hN_pos
  linarith

/-! ## Section 2: Kronecker Base Encoding -/

private lemma nat_base_repr_inj_aux (Base : ℕ) (hB : 2 ≤ Base) :
    ∀ (d : ℕ) (a b : Fin d → ℕ),
      (∀ i, a i < Base ∧ b i < Base) →
      (∑ i : Fin d, a i * Base ^ i.val) = (∑ i : Fin d, b i * Base ^ i.val) →
      a = b
  | 0, _, _, _, _ => funext fun i => i.elim0
  | d + 1, a, b, hab, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hsplit : ∀ f : Fin (d + 1) → ℕ,
        (∑ i : Fin d, f i.succ * Base ^ i.succ.val) =
          Base * ∑ i : Fin d, f i.succ * Base ^ i.val := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.val_succ, pow_succ]
      ring
    rw [hsplit a, hsplit b] at hsum
    have hB_pos : 0 < Base := by omega
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (fun x => x % Base) hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Nat.add_mul_mod_self_left] at hmod
      rw [Nat.mod_eq_of_lt (hab 0).1, Nat.mod_eq_of_lt (hab 0).2] at hmod
      exact hmod
    have htail_sum : (∑ i : Fin d, a i.succ * Base ^ i.val) =
        ∑ i : Fin d, b i.succ * Base ^ i.val := by
      have h1 : Base * ∑ i : Fin d, a i.succ * Base ^ i.val =
          Base * ∑ i : Fin d, b i.succ * Base ^ i.val := by
        rw [h0] at hsum
        exact Nat.add_left_cancel hsum
      exact Nat.mul_left_cancel hB_pos h1
    have htail := nat_base_repr_inj_aux Base hB d (fun i => a i.succ) (fun i => b i.succ)
      (fun i => hab i.succ) htail_sum
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

/-- Base-`Base` representations with digits `< Base` are injective. -/
theorem nat_base_repr_inj {Base d : ℕ} (hB : 2 ≤ Base) (a b : Fin d → ℕ)
    (hab : ∀ i : Fin d, a i < Base ∧ b i < Base)
    (hsum : ∑ i : Fin d, a i * Base ^ i.val = ∑ i : Fin d, b i * Base ^ i.val) :
    a = b :=
  nat_base_repr_inj_aux Base hB d a b hab hsum

/-- 1-variable Kronecker base encoding of a digit vector `digits x : Fin d → ℕ`. -/
def kroneckerCode (Base : ℕ) {d : ℕ} (digits : ℕ → Fin d → ℕ) (x : ℕ) : ℕ :=
  ∑ i : Fin d, digits x i * Base ^ i.val

private lemma list_map_sum_comm {d : ℕ} (L : List ℕ) (f : ℕ → Fin d → ℕ) :
    (L.map (fun x => ∑ i : Fin d, f x i)).sum = ∑ i : Fin d, (L.map (fun x => f x i)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_map_sum_le_length_mul (L : List ℕ) (f : ℕ → ℕ) (bound : ℕ)
    (hbd : ∀ x ∈ L, f x ≤ bound) :
    (L.map f).sum ≤ L.length * bound := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : f x ≤ bound := hbd x (by simp)
    have hxs : ∀ y ∈ xs, f y ≤ bound := fun y hy => hbd y (by simp [hy])
    have h1 := ih hxs
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma list_map_sum_mul (L : List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    (L.map (fun x => f x * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

/-- Injectivity of summed 1-variable Kronecker codes under digit-sum `< Base`. -/
theorem kroneckerCode_sum_inj {Base d bound s : ℕ} {digits : ℕ → Fin d → ℕ}
    {L₁ L₂ : List ℕ} (hB : 2 ≤ Base)
    (h1 : ∀ x ∈ L₁, ∀ i : Fin d, digits x i ≤ bound)
    (h2 : ∀ x ∈ L₂, ∀ i : Fin d, digits x i ≤ bound)
    (hlen1 : L₁.length ≤ s) (hlen2 : L₂.length ≤ s) (hsb : s * bound < Base)
    (heq : (L₁.map (kroneckerCode Base digits)).sum =
      (L₂.map (kroneckerCode Base digits)).sum) :
    ∀ i : Fin d, (L₁.map (fun x => digits x i)).sum = (L₂.map (fun x => digits x i)).sum := by
  let a : Fin d → ℕ := fun i => (L₁.map (fun x => digits x i)).sum
  let b : Fin d → ℕ := fun i => (L₂.map (fun x => digits x i)).sum
  have hsum_eq : ∑ i : Fin d, a i * Base ^ i.val = ∑ i : Fin d, b i * Base ^ i.val := by
    have ha : (L₁.map (kroneckerCode Base digits)).sum = ∑ i : Fin d, a i * Base ^ i.val := by
      have h := list_map_sum_comm L₁ (fun x i => digits x i * Base ^ i.val)
      refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact list_map_sum_mul L₁ (fun x => digits x i) (Base ^ i.val)
    have hb : (L₂.map (kroneckerCode Base digits)).sum = ∑ i : Fin d, b i * Base ^ i.val := by
      have h := list_map_sum_comm L₂ (fun x i => digits x i * Base ^ i.val)
      refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact list_map_sum_mul L₂ (fun x => digits x i) (Base ^ i.val)
    rw [← ha, ← hb, heq]
  have hab : ∀ i : Fin d, a i < Base ∧ b i < Base := fun i => by
    have ha_le : a i ≤ L₁.length * bound :=
      list_map_sum_le_length_mul L₁ (fun x => digits x i) bound (fun x hx => h1 x hx i)
    have hb_le : b i ≤ L₂.length * bound :=
      list_map_sum_le_length_mul L₂ (fun x => digits x i) bound (fun x hx => h2 x hx i)
    have h1b : L₁.length * bound ≤ s * bound := Nat.mul_le_mul_right bound hlen1
    have h2b : L₂.length * bound ≤ s * bound := Nat.mul_le_mul_right bound hlen2
    exact ⟨by omega, by omega⟩
  have hvec : a = b := nat_base_repr_inj hB a b hab hsum_eq
  exact fun i => congrFun hvec i

/-! ## Section 3: Discrete Concavity Product-Loss -/

private lemma concave_step_shift {g : ℕ → ℝ}
    (hg_conc : ∀ a b : ℕ, a ≤ b → g (b + 1) - g b ≤ g (a + 1) - g a)
    {T A : ℕ} (hTA : T ≤ A) :
    ∀ u : ℕ, g (A + u) - g A ≤ g (T + u) - g T
  | 0 => by simp
  | u + 1 => by
    have ih := concave_step_shift hg_conc hTA u
    have hstep := hg_conc (T + u) (A + u) (by omega)
    have h1 : A + (u + 1) = A + u + 1 := by omega
    have h2 : T + (u + 1) = T + u + 1 := by omega
    rw [h1, h2]
    linarith

private lemma concave_range_sum_shift {g : ℕ → ℝ}
    (hg_conc : ∀ a b : ℕ, a ≤ b → g (b + 1) - g b ≤ g (a + 1) - g a)
    {T A : ℕ} (hTA : T ≤ A) (d : ℕ → ℕ) :
    ∀ m : ℕ, g (A + ∑ i ∈ Finset.range m, d i) - g A ≤
      ∑ i ∈ Finset.range m, (g (T + d i) - g T)
  | 0 => by simp
  | m + 1 => by
    have ih := concave_range_sum_shift hg_conc hTA d m
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    let S := ∑ i ∈ Finset.range m, d i
    have hstep := concave_step_shift hg_conc (show T ≤ A + S by omega) (d m)
    have hadd : A + (S + d m) = (A + S) + d m := by omega
    rw [hadd]
    linarith

/-- Discrete concavity product-loss bound under truncation at `T`:
`(∑ i, g (min (l i) T)) - g (n * T) ≤ (∑ i, g (l i)) - g (∑ i, l i)`. -/
theorem concavity_product_loss {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg_mono : Monotone g)
    (hg_conc : ∀ a b : ℕ, a ≤ b → g (b + 1) - g b ≤ g (a + 1) - g a)
    (n T : ℕ) (l : Fin n → ℕ) :
    (∑ i : Fin n, g (min (l i) T)) - g (n * T) ≤
      (∑ i : Fin n, g (l i)) - g (∑ i : Fin n, l i) := by
  rcases n with _ | n
  · simp [hg0]
  · let m := n + 1
    by_cases hsum : (∑ i : Fin m, l i) ≤ m * T
    · have hlhs : g (∑ i : Fin m, l i) ≤ g (m * T) := hg_mono hsum
      have hrhs : ∑ i : Fin m, g (min (l i) T) ≤ ∑ i : Fin m, g (l i) :=
        Finset.sum_le_sum fun i _ => hg_mono (min_le_left _ _)
      linarith
    · let d : ℕ → ℕ := fun i => if h : i < m then l ⟨i, h⟩ - min (l ⟨i, h⟩) T else 0
      have hd_eq : ∀ i : Fin m, g (T + d i) - g T = g (l i) - g (min (l i) T) := fun i => by
        dsimp [d]
        rw [if_pos (show (i : ℕ) < m from i.isLt)]
        by_cases hi : l i ≤ T
        · have hm : min (l i) T = l i := min_eq_left hi
          have hsub : l i - min (l i) T = 0 := by omega
          rw [hsub, hm, add_zero, sub_self, sub_self]
        · have hm : min (l i) T = T := min_eq_right (by omega)
          have hadd : T + (l i - min (l i) T) = l i := by omega
          rw [hadd, hm]
      have hD_clean : ∑ i : Fin m, l i ≤ m * T + ∑ i ∈ Finset.range m, d i := by
        have hx : ∑ i : Fin m, min (l i) T ≤ m * T := by
          have hle : ∑ i : Fin m, min (l i) T ≤ ∑ _ : Fin m, T :=
            Finset.sum_le_sum fun i _ => min_le_right _ _
          simpa using hle
        have hsum_d : (∑ i ∈ Finset.range m, d i) = ∑ i : Fin m, (l i - min (l i) T) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [d]
          rw [if_pos (show (i : ℕ) < m from i.isLt)]
        have htot : (∑ i : Fin m, l i) =
            (∑ i : Fin m, min (l i) T) + ∑ i : Fin m, (l i - min (l i) T) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := min_le_left (l i) T
          omega
        omega
      have hTm : T ≤ m * T := Nat.le_mul_of_pos_left T (Nat.succ_pos n)
      have hconc := concave_range_sum_shift hg_conc hTm d m
      have hg_sum_le : g (∑ i : Fin m, l i) ≤ g (m * T + ∑ i ∈ Finset.range m, d i) :=
        hg_mono hD_clean
      have hsum_eq : (∑ i ∈ Finset.range m, (g (T + d i) - g T)) =
          ∑ i : Fin m, (g (l i) - g (min (l i) T)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => hd_eq i
      rw [hsum_eq, Finset.sum_sub_distrib] at hconc
      linarith

/-! ## Section 4: Analytic Exponential-Decay Finisher -/

/-- `Finset` of `n`-tuples `l : Fin n → ℕ` with `∀ i, 1 ≤ l i` and `∑ i, l i = s`. -/
def tuplesOfSum (n s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 s).filter fun l => ∑ i, l i = s

lemma mem_tuplesOfSum {n s : ℕ} {l : Fin n → ℕ} :
    l ∈ tuplesOfSum n s ↔ (∀ i, 1 ≤ l i) ∧ ∑ i, l i = s := by
  simp only [tuplesOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hsum⟩
    exact ⟨fun i => (h1 i).1, hsum⟩
  · rintro ⟨h1, hsum⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, hsum⟩
    have hle : l i ≤ ∑ j : Fin n, l j :=
      Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private lemma tuplesOfSum_succ_sum (w : ℕ → ℝ) (hw0 : w 0 = 0) (n s : ℕ) :
    (∑ l ∈ tuplesOfSum (n + 1) s, ∏ i : Fin (n + 1), w (l i)) =
      ∑ p ∈ antidiagonal s, (∑ l₀ ∈ tuplesOfSum n p.1, ∏ i : Fin n, w (l₀ i)) * w p.2 := by
  have hfilter : (∑ p ∈ antidiagonal s,
        (∑ l₀ ∈ tuplesOfSum n p.1, ∏ i : Fin n, w (l₀ i)) * w p.2) =
      ∑ p ∈ (antidiagonal s).filter (fun p => 1 ≤ p.2),
        ∑ l₀ ∈ tuplesOfSum n p.1, (∏ i : Fin n, w (l₀ i)) * w p.2 := by
    rw [← Finset.sum_filter_of_ne (p := fun p => 1 ≤ p.2)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
    · intro p _ hne
      by_contra hk
      apply hne
      have hk0 : p.2 = 0 := by omega
      simp [hk0, hw0]
  rw [hfilter, Finset.sum_sigma']
  refine (Finset.sum_bij (fun ⟨p, l₀⟩ _ => Fin.snoc l₀ p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨m, k⟩, l₀⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at hmem
    rcases hmem with ⟨⟨hmk, hk1⟩, hl₀⟩
    rw [mem_tuplesOfSum] at hl₀ ⊢
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa using hk1
      · intro j; simpa using hl₀.1 j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
  · rintro ⟨⟨m₁, k₁⟩, l₁⟩ h₁ ⟨⟨m₂, k₂⟩, l₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at h₁ h₂
    have hk : k₁ = k₂ := by
      have := congrFun heq (Fin.last n)
      simpa using this
    have hl : l₁ = l₂ := funext fun j => by
      have := congrFun heq j.castSucc
      simpa using this
    have hm : m₁ = m₂ := by omega
    subst hk; subst hl; subst hm; rfl
  · intro l hl
    rw [mem_tuplesOfSum] at hl
    let m := ∑ i : Fin n, l i.castSucc
    let k := l (Fin.last n)
    let l₀ : Fin n → ℕ := fun i => l i.castSucc
    refine ⟨⟨(m, k), l₀⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal, mem_tuplesOfSum]
      refine ⟨⟨?_, hl.1 (Fin.last n)⟩, ⟨fun i => hl.1 i.castSucc, rfl⟩⟩
      rw [← hl.2, Fin.sum_univ_castSucc]
    · ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [k, l₀]
  · rintro ⟨⟨m, k⟩, l₀⟩ _
    rw [Fin.prod_univ_castSucc]
    simp

/-- For `w ≥ 0` with `w 0 = 0` and `Summable w`, the total mass over `tuplesOfSum n s` is `(∑' m, w m) ^ n`. -/
theorem tsum_tuplesOfSum_prod (w : ℕ → ℝ) (hw_nonneg : ∀ m, 0 ≤ w m) (hw0 : w 0 = 0)
    (hw_sum : Summable w) :
    ∀ n : ℕ,
      Summable (fun s => ∑ l ∈ tuplesOfSum n s, ∏ i : Fin n, w (l i)) ∧
      (∑' s : ℕ, ∑ l ∈ tuplesOfSum n s, ∏ i : Fin n, w (l i)) = (∑' m : ℕ, w m) ^ n
  | 0 => by
    have h0 : (fun s : ℕ => ∑ l ∈ tuplesOfSum 0 s, ∏ i : Fin 0, w (l i)) =
        fun s => if s = 0 then 1 else 0 := by
      ext s
      rcases s with _ | s
      · simp [tuplesOfSum]
      · have hemp : tuplesOfSum 0 (s + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          rw [mem_tuplesOfSum] at hl
          have hsum : (∑ i : Fin 0, l i) = 0 := by simp
          omega
        simp [hemp]
    rw [h0]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun s hs => ?_), ?_⟩
    · have hs0 : s ≠ 0 := Finset.mem_singleton.not.mp hs
      simp [hs0]
    · rw [tsum_eq_single 0] <;> simp
  | n + 1 => by
    obtain ⟨ih_sum, ih_tsum⟩ := tsum_tuplesOfSum_prod w hw_nonneg hw0 hw_sum n
    let F : ℕ → ℝ := fun s => ∑ l ∈ tuplesOfSum n s, ∏ i : Fin n, w (l i)
    have hF_nonneg : ∀ s, 0 ≤ F s := fun s =>
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hw_nonneg _
    have hconv : (fun s => ∑ l ∈ tuplesOfSum (n + 1) s, ∏ i : Fin (n + 1), w (l i)) =
        fun s => ∑ p ∈ antidiagonal s, F p.1 * w p.2 :=
      funext (tuplesOfSum_succ_sum w hw0 n)
    rw [hconv]
    have hnormF : Summable (fun s => ‖F s‖) := by
      simpa [Real.norm_of_nonneg (hF_nonneg _)] using ih_sum
    have hnormw : Summable (fun m => ‖w m‖) := by
      simpa [Real.norm_of_nonneg (hw_nonneg _)] using hw_sum
    have hmul_sum : Summable (fun p : ℕ × ℕ => F p.1 * w p.2) :=
      ih_sum.mul_of_nonneg hw_sum hF_nonneg hw_nonneg
    refine ⟨summable_sum_mul_antidiagonal_of_summable_mul hmul_sum, ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnormF hnormw, ih_tsum, pow_succ]

/-- **Exponential-Decay Finisher**:
If every power `v n s` is bounded by tuples with high truncated `g`-cost (`C * n < ∑ g(min (l i) T)`),
and `g (n * T) / n → 0`, then for some `n ≥ 1` the `exp (g s)`-weighted sum is summable and `< 1`. -/
theorem tsum_weighted_pow_le_exp_decay
    (g : ℕ → ℝ) (hg0 : g 0 = 0) (hg_mono : Monotone g)
    (hg_conc : ∀ a b : ℕ, a ≤ b → g (b + 1) - g b ≤ g (a + 1) - g a)
    (hg_div : ∀ T : ℕ, Filter.Tendsto (fun n : ℕ => g (n * T) / (n : ℝ)) Filter.atTop (nhds 0))
    (u : ℕ → ℝ) (hu_nonneg : ∀ m, 0 ≤ u m) (hu0 : u 0 = 0)
    (hu_sum : Summable (fun m => Real.exp (g m) * u m))
    (v : ℕ → ℕ → ℝ) (hv_nonneg : ∀ n s, 0 ≤ v n s)
    (hbound : ∀ C : ℝ, 0 < C → ∃ N₀ T : ℕ, ∀ n, N₀ ≤ n → ∀ s : ℕ,
      v n s ≤ ∑ l ∈ (tuplesOfSum n s).filter (fun l => C * (n : ℝ) < ∑ i : Fin n, g (min (l i) T)),
        ∏ i : Fin n, u (l i)) :
    ∃ n : ℕ, 1 ≤ n ∧ Summable (fun s => Real.exp (g s) * v n s) ∧
      (∑' s : ℕ, Real.exp (g s) * v n s) < 1 := by
  let w : ℕ → ℝ := fun m => Real.exp (g m) * u m
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m => mul_nonneg (Real.exp_pos _).le (hu_nonneg m)
  have hw0 : w 0 = 0 := by simp [w, hu0]
  let W : ℝ := ∑' m : ℕ, w m
  have hW_nonneg : 0 ≤ W := tsum_nonneg hw_nonneg
  let C : ℝ := Real.log (W + 1) + 2
  have hC_pos : 0 < C := by
    have hlog_nonneg : 0 ≤ Real.log (W + 1) := Real.log_nonneg (by linarith)
    linarith
  obtain ⟨N₀, T, hNT⟩ := hbound C hC_pos
  have hev : ∀ᶠ n in Filter.atTop, g (n * T) / (n : ℝ) < 1 :=
    (hg_div T).eventually_lt_const zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let n : ℕ := max 1 (max N₀ N₁)
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ N₁) (le_max_right 1 _)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right N₀ N₁) (le_max_right 1 _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiv_lt : g (n * T) / (n : ℝ) < 1 := hN₁ n hnN₁
  have hg_nT_le : g (n * T) ≤ (n : ℝ) := by
    rw [div_lt_one hn_pos] at hdiv_lt
    exact hdiv_lt.le
  let F : ℕ → ℝ := fun s => ∑ l ∈ tuplesOfSum n s, ∏ i : Fin n, w (l i)
  have hpt : ∀ s : ℕ,
      Real.exp (g s) * v n s ≤ Real.exp (-C * (n : ℝ) + g (n * T)) * F s := by
    intro s
    have hv_le := hNT n hnN₀ s
    calc
      Real.exp (g s) * v n s
          ≤ Real.exp (g s) *
              ∑ l ∈ (tuplesOfSum n s).filter (fun l => C * (n : ℝ) < ∑ i : Fin n, g (min (l i) T)),
                ∏ i : Fin n, u (l i) :=
            mul_le_mul_of_nonneg_left hv_le (Real.exp_pos _).le
      _ = ∑ l ∈ (tuplesOfSum n s).filter (fun l => C * (n : ℝ) < ∑ i : Fin n, g (min (l i) T)),
            Real.exp (g s) * ∏ i : Fin n, u (l i) := Finset.mul_sum ..
      _ ≤ ∑ l ∈ (tuplesOfSum n s).filter (fun l => C * (n : ℝ) < ∑ i : Fin n, g (min (l i) T)),
            Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, w (l i) := by
          refine Finset.sum_le_sum fun l hl => ?_
          simp only [Finset.mem_filter, mem_tuplesOfSum] at hl
          have hsum_l : ∑ i : Fin n, l i = s := hl.1.2
          have hbig : C * (n : ℝ) < ∑ i : Fin n, g (min (l i) T) := hl.2
          have hloss := concavity_product_loss hg0 hg_mono hg_conc n T l
          rw [hsum_l] at hloss
          have hexp_arg : g s ≤ (-C * (n : ℝ) + g (n * T)) + ∑ i : Fin n, g (l i) := by linarith
          have hexp_le : Real.exp (g s) ≤
              Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, Real.exp (g (l i)) := by
            calc
              Real.exp (g s) ≤ Real.exp ((-C * (n : ℝ) + g (n * T)) + ∑ i : Fin n, g (l i)) :=
                Real.exp_le_exp.mpr hexp_arg
              _ = Real.exp (-C * (n : ℝ) + g (n * T)) * Real.exp (∑ i : Fin n, g (l i)) :=
                Real.exp_add ..
              _ = Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, Real.exp (g (l i)) := by
                rw [Real.exp_sum]
          calc
            Real.exp (g s) * ∏ i : Fin n, u (l i)
                ≤ (Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, Real.exp (g (l i))) *
                    ∏ i : Fin n, u (l i) :=
                  mul_le_mul_of_nonneg_right hexp_le
                    (Finset.prod_nonneg fun _ _ => hu_nonneg _)
            _ = Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, w (l i) := by
                rw [mul_assoc, ← Finset.prod_mul_distrib]
      _ ≤ ∑ l ∈ tuplesOfSum n s, Real.exp (-C * (n : ℝ) + g (n * T)) * ∏ i : Fin n, w (l i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hw_nonneg _)
      _ = Real.exp (-C * (n : ℝ) + g (n * T)) * F s := (Finset.mul_sum ..).symm
  obtain ⟨hF_sum, hF_tsum⟩ := tsum_tuplesOfSum_prod w hw_nonneg hw0 hu_sum n
  have hprod_sum : Summable (fun s => Real.exp (-C * (n : ℝ) + g (n * T)) * F s) :=
    hF_sum.mul_left _
  have hv_sum : Summable (fun s => Real.exp (g s) * v n s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (Real.exp_pos _).le (hv_nonneg n s))
      hpt hprod_sum
  have htsum_le : (∑' s : ℕ, Real.exp (g s) * v n s) ≤
      Real.exp (-C * (n : ℝ) + g (n * T)) * W ^ n := by
    calc
      (∑' s : ℕ, Real.exp (g s) * v n s)
          ≤ ∑' s : ℕ, Real.exp (-C * (n : ℝ) + g (n * T)) * F s :=
            hv_sum.tsum_le_tsum hpt hprod_sum
      _ = Real.exp (-C * (n : ℝ) + g (n * T)) * ∑' s : ℕ, F s := tsum_mul_left
      _ = Real.exp (-C * (n : ℝ) + g (n * T)) * W ^ n := by rw [hF_tsum]
  have hW_lt : W ^ n ≤ (W + 1) ^ n := pow_le_pow_left₀ hW_nonneg (by linarith) n
  have hW_exp : (W + 1) ^ n = Real.exp ((n : ℝ) * Real.log (W + 1)) := by
    calc
      (W + 1) ^ n = (Real.exp (Real.log (W + 1))) ^ n := by rw [Real.exp_log (by linarith)]
      _ = Real.exp ((n : ℝ) * Real.log (W + 1)) := (Real.exp_nat_mul _ _).symm
  have hfin_lt : Real.exp (-C * (n : ℝ) + g (n * T)) * W ^ n < 1 := by
    calc
      Real.exp (-C * (n : ℝ) + g (n * T)) * W ^ n
          ≤ Real.exp (-C * (n : ℝ) + g (n * T)) * (W + 1) ^ n :=
            mul_le_mul_of_nonneg_left hW_lt (Real.exp_pos _).le
      _ = Real.exp (-C * (n : ℝ) + g (n * T) + (n : ℝ) * Real.log (W + 1)) := by
            rw [hW_exp, ← Real.exp_add]
      _ ≤ Real.exp (-(n : ℝ)) := by
            rw [Real.exp_le_exp]
            dsimp [C]
            linarith [hg_nT_le]
      _ < 1 := by
            rw [Real.exp_lt_one_iff]
            linarith
  exact ⟨n, hn1, hv_sum, lt_of_le_of_lt htsum_le hfin_lt⟩

end Part3B


section Part3C

private lemma ofLp_sum_bridge {ι : Type*} {N : ℕ} (S : Finset ι) (g : ι → Vec N) (w : Word N) :
    (∑ i ∈ S, g i).ofLp w = ∑ i ∈ S, (g i).ofLp w := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma altProd_apply {B : ℕ} (k : ℕ) (u : Fin k → Vec B) (w : Word (k * B)) :
    (altProd k u).ofLp w =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin k, (u (σ i)).ofLp (wordBlockEquiv k B w i) := by
  unfold altProd
  rw [ofLp_sum_bridge]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [tprodFin_apply]

/-- Iterated tensor product of vectors `v i : Vec (l i)` into `Vec (∑ i, l i)` via `Fin.snoc` order. -/
noncomputable def tprodList :
    ∀ {n : ℕ} (l : Fin n → ℕ), (∀ i : Fin n, Vec (l i)) → Vec (∑ i, l i)
  | 0, _, _ => WithLp.toLp 2 (fun _ : Word 0 => (1 : ℂ))
  | n + 1, l, v =>
    vecCast (Fin.sum_univ_castSucc l).symm
      (tprod (tprodList (fun i => l i.castSucc) (fun i => v i.castSucc)) (v (Fin.last n)))

/-! ## Section 2: Bridge 1 — Window-Fiber to Alternating Packet Orthogonality -/


private lemma tprodFin_update_add {L m : ℕ} (u : Fin m → Vec L) (i₀ : Fin m) (a b : Vec L) :
    tprodFin m (Function.update u i₀ (a + b)) =
      tprodFin m (Function.update u i₀ a) + tprodFin m (Function.update u i₀ b) := by
  classical
  ext w
  simp only [tprodFin_apply, PiLp.add_apply]
  have hL : (∏ i ∈ Finset.univ, (Function.update u i₀ (a + b) i).ofLp (wordBlockEquiv m L w i)) =
      (a + b).ofLp (wordBlockEquiv m L w i₀) *
        ∏ i ∈ Finset.univ.erase i₀, (u i).ofLp (wordBlockEquiv m L w i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hA : (∏ i ∈ Finset.univ, (Function.update u i₀ a i).ofLp (wordBlockEquiv m L w i)) =
      a.ofLp (wordBlockEquiv m L w i₀) *
        ∏ i ∈ Finset.univ.erase i₀, (u i).ofLp (wordBlockEquiv m L w i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hB : (∏ i ∈ Finset.univ, (Function.update u i₀ b i).ofLp (wordBlockEquiv m L w i)) =
      b.ofLp (wordBlockEquiv m L w i₀) *
        ∏ i ∈ Finset.univ.erase i₀, (u i).ofLp (wordBlockEquiv m L w i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hL, hA, hB, PiLp.add_apply, add_mul]

private lemma tprodFin_update_smul {L m : ℕ} (u : Fin m → Vec L) (i₀ : Fin m)
    (c : ℂ) (a : Vec L) :
    tprodFin m (Function.update u i₀ (c • a)) = c • tprodFin m (Function.update u i₀ a) := by
  classical
  ext w
  simp only [tprodFin_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    Function.update_self, Function.update_self, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  congr 1; congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

private lemma tprodFin_update_zero {L m : ℕ} (u : Fin m → Vec L) (i₀ : Fin m) :
    tprodFin m (Function.update u i₀ (0 : Vec L)) = 0 := by
  ext w
  simp only [tprodFin_apply, PiLp.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [Function.update_self]
  rfl

private lemma linear_tprodFin_of_extSpace {k B m : ℕ} {F : Submodule ℂ (Vec B)}
    (Φ : Vec (m * (k * B)) → Prop)
    (hzero : Φ 0) (hadd : ∀ x y, Φ x → Φ y → Φ (x + y))
    (hsmul : ∀ (c : ℂ) x, Φ x → Φ (c • x))
    (haltProd : ∀ v : Fin m → Fin k → F,
      Φ (tprodFin m (fun i => altProd k (fun j => (v i j : Vec B))))) :
    ∀ u : Fin m → Vec (k * B), (∀ i, u i ∈ extSpace F k) → Φ (tprodFin m u) := by
  have hind : ∀ r : ℕ, r ≤ m →
      ∀ u : Fin m → Vec (k * B), (∀ i, u i ∈ extSpace F k) →
        (∀ i : Fin m, r ≤ i.1 → ∃ v : Fin k → F, u i = altProd k (fun j => (v j : Vec B))) →
        Φ (tprodFin m u) := by
    intro r
    induction r with
    | zero =>
      intro _ u _ hu
      choose v hv using fun i : Fin m => hu i (Nat.zero_le i.1)
      have hu_eq : u = fun i => altProd k (fun j => (v i j : Vec B)) := funext hv
      rw [hu_eq]
      exact haltProd v
    | succ r ih =>
      intro hr u hu hall
      let i₀ : Fin m := ⟨r, hr⟩
      have hspan : Φ (tprodFin m (Function.update u i₀ (u i₀))) := by
        refine Submodule.span_induction
          (p := fun z _ => Φ (tprodFin m (Function.update u i₀ z))) ?_ ?_ ?_ ?_ (hu i₀)
        · rintro z ⟨v₀, rfl⟩
          refine ih (by omega) (Function.update u i₀ (altProd k (fun j => (v₀ j : Vec B)))) ?_ ?_
          · intro i
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self]; exact Submodule.subset_span ⟨v₀, rfl⟩
            · rw [Function.update_of_ne hi]; exact hu i
          · intro i hi
            by_cases hie : i = i₀
            · subst hie; rw [Function.update_self]; exact ⟨v₀, rfl⟩
            · rw [Function.update_of_ne hie]
              have hlt : r + 1 ≤ i.1 := by
                have hne : i.1 ≠ r := fun heq => hie (Fin.ext heq)
                omega
              exact hall i hlt
        · rw [tprodFin_update_zero]; exact hzero
        · intro x y _ _ hx hy
          rw [tprodFin_update_add]; exact hadd _ _ hx hy
        · intro c x _ hx
          rw [tprodFin_update_smul]; exact hsmul c _ hx
      simpa only [Function.update_eq_self] using hspan
  intro u hu
  exact hind m le_rfl u hu fun i hi => absurd hi (not_le_of_gt i.isLt)

private lemma star_intCast_ℂ (n : ℤ) : starRingEnd ℂ (n : ℂ) = (n : ℂ) := by
  simp

private lemma inner_vec_eq_sum {s : ℕ} (y X : Vec s) :
    inner ℂ y X = ∑ w : Word s, starRingEnd ℂ (y.ofLp w) * X.ofLp w := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [RCLike.inner_apply, mul_comm]

/-- **Bridge 1:** Orthogonality to all aligned alternating `k`-packet test vectors forces
orthogonality to all of `windowFiber (extSpace F k) s`. -/
theorem inner_windowFiber_extSpace_eq_zero {B k s : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k)
    (F : Submodule ℂ (Vec B)) (X : Vec s)
    (halt : ∀ (φ c₀ : ℕ) (_hφ : φ < k * B) (hc₀ : φ + c₀ * (k * B) ≤ s)
      (_hrem : s - (φ + c₀ * (k * B)) < k * B),
      ∀ ψ : Word s → ℂ,
        (∀ b₀ : Fin c₀,
          ∃ (outerWeight : Word s → ℂ) (packet : Fin k → Vec B),
            (∀ w₁ w₂ : Word s,
              (∀ x : Fin s,
                (¬ (φ + b₀.val * (k * B) ≤ x.val ∧ x.val < φ + b₀.val * (k * B) + k * B)) →
                w₁ x = w₂ x) →
              outerWeight w₁ = outerWeight w₂) ∧
            (∀ w : Word s,
              ψ w = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * outerWeight w *
                ∏ j : Fin k, (packet (σ j)).ofLp
                  (subword w (φ + b₀.val * (k * B) + j.val * B) B (by
                    have hb0 : b₀.val + 1 ≤ c₀ := b₀.isLt
                    have hj : j.val + 1 ≤ k := j.isLt
                    have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B hj
                    have h2 : (b₀.val + 1) * (k * B) ≤ c₀ * (k * B) := Nat.mul_le_mul_right _ hb0
                    have h1' : j.val * B + B = (j.val + 1) * B := by ring
                    have h2' : b₀.val * (k * B) + k * B = (b₀.val + 1) * (k * B) := by ring
                    omega)))) →
        ∑ w : Word s, ψ w * X.ofLp w = 0) :
    ∀ y ∈ windowFiber (extSpace F k) s, inner ℂ y X = 0 := by
  intro y hy
  rw [windowFiber] at hy
  refine Submodule.span_induction (p := fun y _ => inner ℂ y X = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨m, a, b, h, fL, fR, x, hx, rfl⟩
    rw [packetSpace] at hx
    refine Submodule.span_induction
      (p := fun z _ => inner ℂ (slice fL fR (vecCast h z)) X = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, rfl⟩
      refine linear_tprodFin_of_extSpace (k := k) (B := B) (m := m) (F := F)
        (fun z => inner ℂ (slice fL fR (vecCast h z)) X = 0) ?_ ?_ ?_ ?_
        (fun i => (u i : Vec (k * B))) (fun i => (u i).2)
      · have hzero : slice fL fR (vecCast h 0) = 0 := by
          ext w; simp [slice, vecCast]
        rw [hzero, inner_zero_left]
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add, slice_add_x, inner_add_left, hz₁, hz₂, add_zero]
      · intro c z hz
        rw [map_smul, slice_smul_x, inner_smul_left, hz, mul_zero]
      · intro v
        let L := k * B
        have hL_pos : 0 < L := Nat.mul_pos hk hB
        let φ_raw := (L - a % L) % L
        have hφ_raw_lt : φ_raw < L := Nat.mod_lt _ hL_pos
        let φ := if s < φ_raw then s else φ_raw
        let c₀ := (s - φ) / L
        have hφ_lt : φ < L := by
          dsimp [φ]; split_ifs with hs <;> omega
        have hc₀_le : φ + c₀ * L ≤ s := by
          dsimp [c₀, φ]
          split_ifs with hs
          · simp
          · have hd := Nat.div_mul_le_self (s - φ_raw) L
            have hle : φ_raw ≤ s := Nat.le_of_not_lt hs
            omega
        have hrem_lt : s - (φ + c₀ * L) < L := by
          dsimp [c₀, φ]
          split_ifs with hs
          · simp [hL_pos]
          · have hle : φ_raw ≤ s := Nat.le_of_not_lt hs
            have hdiv : (s - φ_raw) % L + ((s - φ_raw) / L) * L = s - φ_raw := by
              rw [mul_comm]; exact Nat.mod_add_div (s - φ_raw) L
            have hmod : (s - φ_raw) % L < L := Nat.mod_lt _ hL_pos
            omega
        let uAlt : Fin m → Vec L := fun i => altProd k (fun j => (v i j : Vec B))
        let zVec : Vec s := slice fL fR (vecCast h (tprodFin m uAlt))
        let ψ : Word s → ℂ := fun w => starRingEnd ℂ (zVec.ofLp w)
        rw [inner_vec_eq_sum]
        refine halt φ c₀ hφ_lt hc₀_le hrem_lt ψ fun b₀ => ?_
        have hφ_eq : φ = φ_raw := by
          by_contra hne
          have hs : s < φ_raw := by
            by_contra hge
            exact hne (by dsimp [φ]; rw [if_neg hge])
          have hφ_s : φ = s := by dsimp [φ]; rw [if_pos hs]
          have hc₀_0 : c₀ = 0 := by dsimp [c₀]; rw [hφ_s, Nat.sub_self, Nat.zero_div]
          have hb0 := b₀.isLt
          omega
        have hdiv_q : L ∣ a + φ := by
          rw [hφ_eq]
          dsimp [φ_raw]
          by_cases hmod : a % L = 0
          · have hq : (L - 0) % L = 0 := by simp
            rw [hmod, hq, add_zero]
            exact Nat.dvd_of_mod_eq_zero hmod
          · have hm_lt : a % L < L := Nat.mod_lt a hL_pos
            have hm_pos : 0 < a % L := Nat.pos_of_ne_zero hmod
            have hsub : (L - a % L) % L = L - a % L := Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            refine ⟨a / L + 1, ?_⟩
            have ha_div := Nat.div_add_mod a L
            have hmul_div : L * (a / L + 1) = L * (a / L) + L := by ring
            omega
        let q₀ := (a + φ) / L
        have hq₀_mul : q₀ * L = a + φ := by
          dsimp [q₀]; rw [Nat.div_mul_cancel hdiv_q]
        let idx := q₀ + b₀.val
        have hidx_lt : idx < m := by
          have hb0_le : b₀.val + 1 ≤ c₀ := b₀.isLt
          have hmul : (idx + 1) * L ≤ m * L := by
            calc
              (idx + 1) * L = q₀ * L + (b₀.val + 1) * L := by dsimp [idx]; ring
              _ = a + φ + (b₀.val + 1) * L := by rw [hq₀_mul]
              _ ≤ a + φ + c₀ * L := Nat.add_le_add_left (Nat.mul_le_mul_right L hb0_le) _
              _ ≤ a + s := by omega
              _ ≤ a + s + b := Nat.le_add_right _ _
              _ = m * L := h.symm
          exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hmul hL_pos)
        let i₀ : Fin m := ⟨idx, hidx_lt⟩
        let outerWeight : Word s → ℂ := fun w =>
          starRingEnd ℂ (∑ vL : Word a, ∑ vR : Word b, fL.ofLp vL *
            (∏ i ∈ Finset.univ.erase i₀,
              (uAlt i).ofLp (wordBlockEquiv m L
                (fun t => appendWord (appendWord vL w) vR (Fin.cast h t)) i)) * fR.ofLp vR)
        let packet : Fin k → Vec B := fun j =>
          WithLp.toLp 2 (fun r : Word B => starRingEnd ℂ ((v i₀ j : Vec B).ofLp r))
        refine ⟨outerWeight, packet, ?_, ?_⟩
        · intro w₁ w₂ hw
          dsimp [outerWeight]
          refine congrArg (starRingEnd ℂ) (Finset.sum_congr rfl fun vL _ =>
            Finset.sum_congr rfl fun vR _ => congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
              (Finset.prod_congr rfl fun i hi => ?_)) rfl)
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          refine congrArg (uAlt i).ofLp (funext fun p => ?_)
          dsimp [wordBlockEquiv]
          have hidx_val : (finProdFinEquiv (i, p)).1 = i.1 * L + p.1 := by
            simp [finProdFinEquiv]; ring
          have hcast_val : (Fin.cast h (finProdFinEquiv (i, p))).1 = i.1 * L + p.1 := by
            rw [Fin.val_cast, hidx_val]
          have hp_lt : p.1 < L := p.isLt
          have hnot_in : ¬ (a + φ + b₀.val * L ≤ i.1 * L + p.1 ∧
              i.1 * L + p.1 < a + φ + b₀.val * L + L) := by
            have hidx_mul : i₀.1 * L = a + φ + b₀.val * L := by
              change idx * L = a + φ + b₀.val * L
              dsimp [idx]; rw [add_mul, hq₀_mul]
            rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
            · have : (i.1 + 1) * L ≤ i₀.1 * L := Nat.mul_le_mul_right L hlt
              have hexp : i.1 * L + L = (i.1 + 1) * L := by ring
              omega
            · have : (i₀.1 + 1) * L ≤ i.1 * L := Nat.mul_le_mul_right L hgt
              have hexp : i₀.1 * L + L = (i₀.1 + 1) * L := by ring
              omega
          have hL_eq : L = k * B := rfl
          by_cases h1 : (Fin.cast h (finProdFinEquiv (i, p))).1 < a + s
          · by_cases h2 : (Fin.cast h (finProdFinEquiv (i, p))).1 < a
            · rw [appendWord_eq_dite, dif_pos h1, appendWord_eq_dite, dif_pos h2,
                appendWord_eq_dite, dif_pos h1, appendWord_eq_dite, dif_pos h2]
            · rw [appendWord_eq_dite, dif_pos h1, appendWord_eq_dite, dif_neg h2,
                appendWord_eq_dite, dif_pos h1, appendWord_eq_dite, dif_neg h2]
              let xPos : Fin s := ⟨(finProdFinEquiv (i, p)).1 - a, by omega⟩
              have hxPos_out : ¬ (φ + b₀.val * (k * B) ≤ xPos.val ∧
                  xPos.val < φ + b₀.val * (k * B) + k * B) := by
                change ¬ (φ + b₀.val * (k * B) ≤ (finProdFinEquiv (i, p)).1 - a ∧
                  (finProdFinEquiv (i, p)).1 - a < φ + b₀.val * (k * B) + k * B)
                rw [← hL_eq]
                omega
              exact hw xPos hxPos_out
          · rw [appendWord_eq_dite, dif_neg h1, appendWord_eq_dite, dif_neg h1]
        · intro w
          have hblk_bound : φ + b₀.val * L + L ≤ s := by
            have hb0_le : b₀.val + 1 ≤ c₀ := b₀.isLt
            have h2 : (b₀.val + 1) * L ≤ c₀ * L := Nat.mul_le_mul_right L hb0_le
            have h2' : b₀.val * L + L = (b₀.val + 1) * L := by ring
            omega
          have hblk_word : ∀ (vL : Word a) (vR : Word b),
              wordBlockEquiv m L (fun t => appendWord (appendWord vL w) vR (Fin.cast h t)) i₀ =
              subword w (φ + b₀.val * L) L hblk_bound := by
            intro vL vR
            funext p
            dsimp [wordBlockEquiv, subword]
            have hval : (finProdFinEquiv (i₀, p)).1 = a + (φ + b₀.val * L + p.1) := by
              simp [finProdFinEquiv]
              change p.1 + L * idx = a + (φ + b₀.val * L + p.1)
              dsimp [idx]; linarith [hq₀_mul]
            have hval_cast : (Fin.cast h (finProdFinEquiv (i₀, p))).1 =
                a + (φ + b₀.val * L + p.1) := by
              rw [Fin.val_cast, hval]
            have hp_lt : p.1 < L := p.isLt
            have h1 : (Fin.cast h (finProdFinEquiv (i₀, p))).1 < a + s := by omega
            have h2 : ¬ (Fin.cast h (finProdFinEquiv (i₀, p))).1 < a := by omega
            rw [appendWord_eq_dite, dif_pos h1, appendWord_eq_dite, dif_neg h2]
            congr 1; exact Fin.ext (by simp only [hval_cast]; omega)
          have hfactor_z : zVec.ofLp w =
              (uAlt i₀).ofLp (subword w (φ + b₀.val * L) L hblk_bound) *
              (∑ vL : Word a, ∑ vR : Word b, fL.ofLp vL *
                (∏ i ∈ Finset.univ.erase i₀,
                  (uAlt i).ofLp (wordBlockEquiv m L
                    (fun t => appendWord (appendWord vL w) vR (Fin.cast h t)) i)) * fR.ofLp vR) := by
            dsimp [zVec]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun vL _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun vR _ => ?_
            rw [vecCast_apply_ofLp, tprodFin_apply,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hblk_word vL vR]
            ring
          dsimp [ψ]
          rw [hfactor_z, map_mul]
          change starRingEnd ℂ ((uAlt i₀).ofLp _) * outerWeight w = _
          dsimp [uAlt]
          rw [altProd_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_mul, star_intCast_ℂ, map_prod]
          have hprod_eq : (∏ j : Fin k, starRingEnd ℂ ((v i₀ (σ j) : Vec B).ofLp
              (wordBlockEquiv k B (subword w (φ + b₀.val * L) L hblk_bound) j))) =
              ∏ j : Fin k, (packet (σ j)).ofLp
                (subword w (φ + b₀.val * L + j.val * B) B (by
                  have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
                  have h1' : j.val * B + B = (j.val + 1) * B := by ring
                  have hL_eq : L = k * B := rfl
                  omega)) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            dsimp [packet]
            refine congrArg (starRingEnd ℂ) (congrArg (v i₀ (σ j) : Vec B).ofLp (funext fun r => ?_))
            dsimp [wordBlockEquiv, subword]
            congr 1; ext; simp [finProdFinEquiv]; ring
          rw [hprod_eq]
          ring
    · have hzero : slice fL fR (vecCast h 0) = 0 := by
        ext w; simp [slice, vecCast]
      rw [hzero, inner_zero_left]
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [map_add, slice_add_x, inner_add_left, hx₁, hx₂, add_zero]
    · intro c x _ hx'
      rw [map_smul, slice_smul_x, inner_smul_left, hx', mul_zero]
  · rw [inner_zero_left]
  · intro y₁ y₂ _ _ hy₁ hy₂
    rw [inner_add_left, hy₁, hy₂, add_zero]
  · intro c y _ hy'
    rw [inner_smul_left, hy', mul_zero]

/-- Large-window specialization (`2 * (k * B) ≤ s`) where every aligned block count satisfies
`1 ≤ c₀`, so `∀ b₀ : Fin c₀` is non-vacuous. -/
theorem inner_windowFiber_extSpace_eq_zero_large {B k s : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k)
    (hs : 2 * (k * B) ≤ s) (F : Submodule ℂ (Vec B)) (X : Vec s)
    (halt : ∀ (φ c₀ : ℕ) (_hφ : φ < k * B) (_hc₀1 : 1 ≤ c₀) (hc₀ : φ + c₀ * (k * B) ≤ s)
      (_hrem : s - (φ + c₀ * (k * B)) < k * B),
      ∀ ψ : Word s → ℂ,
        (∀ b₀ : Fin c₀,
          ∃ (outerWeight : Word s → ℂ) (packet : Fin k → Vec B),
            (∀ w₁ w₂ : Word s,
              (∀ x : Fin s,
                (¬ (φ + b₀.val * (k * B) ≤ x.val ∧ x.val < φ + b₀.val * (k * B) + k * B)) →
                w₁ x = w₂ x) →
              outerWeight w₁ = outerWeight w₂) ∧
            (∀ w : Word s,
              ψ w = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * outerWeight w *
                ∏ j : Fin k, (packet (σ j)).ofLp
                  (subword w (φ + b₀.val * (k * B) + j.val * B) B (by
                    have hb0 : b₀.val + 1 ≤ c₀ := b₀.isLt
                    have hj : j.val + 1 ≤ k := j.isLt
                    have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B hj
                    have h2 : (b₀.val + 1) * (k * B) ≤ c₀ * (k * B) := Nat.mul_le_mul_right _ hb0
                    have h1' : j.val * B + B = (j.val + 1) * B := by ring
                    have h2' : b₀.val * (k * B) + k * B = (b₀.val + 1) * (k * B) := by ring
                    omega)))) →
        ∑ w : Word s, ψ w * X.ofLp w = 0) :
    ∀ y ∈ windowFiber (extSpace F k) s, inner ℂ y X = 0 := by
  refine inner_windowFiber_extSpace_eq_zero hB hk F X ?_
  intro φ c₀ hφ hc₀ hrem ψ hψ
  have hc₀_pos : 1 ≤ c₀ := by
    by_contra h0
    have hc₀_0 : c₀ = 0 := by omega
    subst hc₀_0
    simp only [Nat.zero_mul, Nat.add_zero] at hrem
    omega
  exact halt φ c₀ hφ hc₀_pos hc₀ hrem ψ hψ

/-! ## Section 3: Bridge 2 — Placement Statistics for `extractLongs` -/

private lemma extractLongs_length (M : ℕ) : ∀ (pos : ℕ) (L : List ℕ),
    (extractLongs M pos L).length = (L.filter (fun x => decide (M < x))).length
  | _, [] => rfl
  | pos, x :: xs => by
    by_cases hM : M < x
    · simp [extractLongs, hM, extractLongs_length M (pos + x) xs]
    · simp [extractLongs, hM, extractLongs_length M (pos + x) xs]

private lemma toLongPlacement_isLong_iff {s M : ℕ} (P₁ P₂ : List (ℕ × ℕ))
    (h₁ : ValidLongList s M P₁) (h₂ : ValidLongList s M P₂) (a : ℕ × ℕ)
    (heq : P₁ = a :: P₂) (x : ℕ) :
    (toLongPlacement P₁ h₁).isLong x ↔ (a.1 ≤ x ∧ x < a.1 + a.2) ∨ (toLongPlacement P₂ h₂).isLong x := by
  subst heq
  constructor
  · rintro ⟨⟨r, hr⟩, hx1, hx2⟩
    cases r with
    | zero => exact Or.inl ⟨hx1, hx2⟩
    | succ j =>
      have hj : j < P₂.length := by simp at hr; omega
      exact Or.inr ⟨⟨j, hj⟩, hx1, hx2⟩
  · rintro (⟨hx1, hx2⟩ | ⟨⟨j, hj⟩, hx1, hx2⟩)
    · exact ⟨⟨0, by simp⟩, hx1, hx2⟩
    · exact ⟨⟨j + 1, by simp; omega⟩, hx1, hx2⟩

private lemma filter_not_isLong_interval (s M : ℕ) :
    ∀ (pos : ℕ) (L : List ℕ) (hsum : pos + L.sum ≤ s),
      ((Finset.Ico pos (pos + L.sum)).filter
        (fun x => ¬ (toLongPlacement (extractLongs M pos L)
          (validLongList_extractLongs M pos s L hsum).1).isLong x)).card =
      (L.filter (fun x => decide (x ≤ M))).sum := by
  intro pos L
  induction L generalizing pos with
  | nil =>
    intro hsum
    simp
  | cons x xs ih =>
    intro hsum
    simp only [List.sum_cons] at hsum
    have hsplit : Finset.Ico pos (pos + (x + xs.sum)) =
        Finset.Ico pos (pos + x) ∪ Finset.Ico (pos + x) (pos + x + xs.sum) := by
      rw [← Nat.add_assoc pos x xs.sum]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right pos x)
        (Nat.le_add_right (pos + x) xs.sum)).symm
    have hdisj : Disjoint (Finset.Ico pos (pos + x)) (Finset.Ico (pos + x) (pos + x + xs.sum)) :=
      Finset.Ico_disjoint_Ico_consecutive pos (pos + x) (pos + x + xs.sum)
    let hP_all := validLongList_extractLongs M pos s (x :: xs) (by simpa [List.sum_cons] using hsum)
    let hP_xs := validLongList_extractLongs M (pos + x) s xs (by omega)
    let P_all := toLongPlacement (extractLongs M pos (x :: xs)) hP_all.1
    let P_xs := toLongPlacement (extractLongs M (pos + x) xs) hP_xs.1
    have hcard_union : ((Finset.Ico pos (pos + (x + xs.sum))).filter (fun y => ¬ P_all.isLong y)).card =
        ((Finset.Ico pos (pos + x)).filter (fun y => ¬ P_all.isLong y)).card +
        ((Finset.Ico (pos + x) (pos + x + xs.sum)).filter (fun y => ¬ P_all.isLong y)).card := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hdisj
    rw [List.sum_cons] at *
    change ((Finset.Ico pos (pos + (x + xs.sum))).filter (fun y => ¬ P_all.isLong y)).card = _
    rw [hcard_union]
    have hih := ih (pos + x) (by omega)
    by_cases hxM : M < x
    · have hex : extractLongs M pos (x :: xs) = (pos, x) :: extractLongs M (pos + x) xs := by
        simp [extractLongs, hxM]
      have hfst : (Finset.Ico pos (pos + x)).filter (fun y => ¬ P_all.isLong y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy hnot
        rw [Finset.mem_Ico] at hy
        apply hnot
        exact (toLongPlacement_isLong_iff _ _ hP_all.1 hP_xs.1 (pos, x) hex y).mpr (Or.inl hy)
      have hsnd : (Finset.Ico (pos + x) (pos + x + xs.sum)).filter (fun y => ¬ P_all.isLong y) =
          (Finset.Ico (pos + x) ((pos + x) + xs.sum)).filter (fun y => ¬ P_xs.isLong y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨hy, hnot⟩
          refine ⟨⟨hy.1, by omega⟩, fun hyx => hnot ?_⟩
          exact (toLongPlacement_isLong_iff _ _ hP_all.1 hP_xs.1 (pos, x) hex y).mpr (Or.inr hyx)
        · rintro ⟨hy, hnot⟩
          refine ⟨⟨hy.1, by omega⟩, fun hya => ?_⟩
          rcases (toLongPlacement_isLong_iff _ _ hP_all.1 hP_xs.1 (pos, x) hex y).mp hya with
            ⟨_, hlt⟩ | hyx
          · omega
          · exact hnot hyx
      rw [hfst, Finset.card_empty, zero_add, hsnd, hih]
      simp [hxM]
    · have hex : extractLongs M pos (x :: xs) = extractLongs M (pos + x) xs := by
        simp [extractLongs, hxM]
      have hisLong_iff : ∀ y, P_all.isLong y ↔ P_xs.isLong y := fun y => by
        constructor
        · rintro ⟨r, hr1, hr2⟩
          refine ⟨Fin.cast (congrArg List.length hex) r, ?_, ?_⟩
          · simpa [P_all, P_xs, toLongPlacement, hex] using hr1
          · simpa [P_all, P_xs, toLongPlacement, hex] using hr2
        · rintro ⟨r, hr1, hr2⟩
          refine ⟨Fin.cast (congrArg List.length hex).symm r, ?_, ?_⟩
          · simpa [P_all, P_xs, toLongPlacement, hex] using hr1
          · simpa [P_all, P_xs, toLongPlacement, hex] using hr2
      have hfst : (Finset.Ico pos (pos + x)).filter (fun y => ¬ P_all.isLong y) =
          Finset.Ico pos (pos + x) := by
        rw [Finset.filter_eq_self]
        intro y hy hya
        rw [Finset.mem_Ico] at hy
        obtain ⟨r, hr1, _⟩ := (hisLong_iff y).mp hya
        have hr_ge : pos + x ≤ ((extractLongs M (pos + x) xs).get r).1 := hP_xs.2 r
        change ((extractLongs M (pos + x) xs).get r).1 ≤ y at hr1
        omega
      have hsnd : (Finset.Ico (pos + x) (pos + x + xs.sum)).filter (fun y => ¬ P_all.isLong y) =
          (Finset.Ico (pos + x) ((pos + x) + xs.sum)).filter (fun y => ¬ P_xs.isLong y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ico, hisLong_iff]
      rw [hfst, Nat.card_Ico, show pos + x - pos = x by omega, hsnd, hih, List.filter_cons]
      have hxle : decide (x ≤ M) = true := decide_eq_true (by omega)
      simp [hxle, List.sum_cons]

private lemma sum_min_extractLongs (M C : ℕ) : ∀ (pos : ℕ) (L : List ℕ),
    (∑ r : Fin (extractLongs M pos L).length, min ((extractLongs M pos L).get r).2 C) =
      ((L.filter (fun x => decide (M < x))).map (fun x => min x C)).sum
  | _, [] => by simp [extractLongs]
  | pos, x :: xs => by
    by_cases hM : M < x
    · have hex : extractLongs M pos (x :: xs) = (pos, x) :: extractLongs M (pos + x) xs := by
        simp [extractLongs, hM]
      have hlen : (extractLongs M pos (x :: xs)).length =
          (extractLongs M (pos + x) xs).length + 1 := by simp [hex]
      have hfilt : ((x :: xs).filter (fun y => decide (M < y))) =
          x :: xs.filter (fun y => decide (M < y)) := by
        simp [hM]
      rw [hfilt, List.map_cons, List.sum_cons]
      have hsum_cast : (∑ r : Fin (extractLongs M pos (x :: xs)).length,
            min ((extractLongs M pos (x :: xs)).get r).2 C) =
          ∑ r : Fin ((extractLongs M (pos + x) xs).length + 1),
            min (((pos, x) :: extractLongs M (pos + x) xs).get r).2 C := by
        refine (Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_)
        simp [hex]
      rw [hsum_cast, Fin.sum_univ_succ]
      congr 1
      exact sum_min_extractLongs M C (pos + x) xs
    · have hex : extractLongs M pos (x :: xs) = extractLongs M (pos + x) xs := by
        simp [extractLongs, hM]
      have hfilt : ((x :: xs).filter (fun y => decide (M < y))) =
          xs.filter (fun y => decide (M < y)) := by
        simp [hM]
      rw [hfilt]
      have hsum_cast : (∑ r : Fin (extractLongs M pos (x :: xs)).length,
            min ((extractLongs M pos (x :: xs)).get r).2 C) =
          ∑ r : Fin (extractLongs M (pos + x) xs).length,
            min ((extractLongs M (pos + x) xs).get r).2 C := by
        refine (Fintype.sum_equiv (finCongr (congrArg List.length hex)) _ _ fun r => ?_)
        simp [hex]
      rw [hsum_cast]
      exact sum_min_extractLongs M C (pos + x) xs

private lemma sum_filter_le_add_sum_filter_gt (M C : ℕ) (hMC : M ≤ C) : ∀ (L : List ℕ),
    (L.filter (fun x => decide (x ≤ M))).sum +
      ((L.filter (fun x => decide (M < x))).map (fun x => min x C)).sum =
    (L.map (fun x => min x C)).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have ih := sum_filter_le_add_sum_filter_gt M C hMC xs
    by_cases hM : x ≤ M
    · have h1 : decide (x ≤ M) = true := decide_eq_true hM
      have h2 : decide (M < x) = false := decide_eq_false (by omega)
      have hmin : min x C = x := min_eq_left (hM.trans hMC)
      simp [h1, h2, hmin]
      omega
    · have h1 : decide (x ≤ M) = false := decide_eq_false hM
      have h2 : decide (M < x) = true := decide_eq_true (by omega)
      simp [h1, h2]
      omega

/-- **Bridge 2:** Exact placement cardinality and clipped-length identities for `extractLongs M 0 L`. -/
theorem extractLongs_stats_eq (s M L_blk : ℕ) (hML : M ≤ 2 * L_blk) (L : List ℕ)
    (hLsum : L.sum = s) :
    let P_list := extractLongs M 0 L
    let hP := (validLongList_extractLongs M 0 s L (by omega)).1
    let P := toLongPlacement P_list hP
    P_list.length = (L.filter (fun x => decide (M < x))).length ∧
      ((Finset.range s).filter (fun x => ¬ P.isLong x)).card =
        (L.filter (fun x => decide (x ≤ M))).sum ∧
      ((Finset.range s).filter (fun x => ¬ P.isLong x)).card +
        ∑ r : Fin P_list.length, min (P.len r) (2 * L_blk) =
      (L.map (fun x => min x (2 * L_blk))).sum := by
  dsimp only
  have h1 : (extractLongs M 0 L).length = (L.filter (fun x => decide (M < x))).length :=
    extractLongs_length M 0 L
  have h2 : ((Finset.range s).filter (fun x =>
        ¬ (toLongPlacement (extractLongs M 0 L)
            (validLongList_extractLongs M 0 s L (by omega)).1).isLong x)).card =
      (L.filter (fun x => decide (x ≤ M))).sum := by
    have hIco := filter_not_isLong_interval s M 0 L (by omega)
    simpa [hLsum, Nat.Ico_zero_eq_range] using hIco
  have h3_sum : ∑ r : Fin (extractLongs M 0 L).length,
      min ((toLongPlacement (extractLongs M 0 L)
        (validLongList_extractLongs M 0 s L (by omega)).1).len r) (2 * L_blk) =
      ((L.filter (fun x => decide (M < x))).map (fun x => min x (2 * L_blk))).sum :=
    sum_min_extractLongs M (2 * L_blk) 0 L
  refine ⟨h1, h2, ?_⟩
  rw [h2, h3_sum]
  exact sum_filter_le_add_sum_filter_gt M (2 * L_blk) hML L

/-! ## Section 4: Bridge 3 — Tuple Expansion vs Composition Word Evaluation -/

/-- **Bridge 3A:** Coordinate-wise equality between `tprodList` (in `Fin.snoc` order)
and `listWordVal` (in head-to-tail `List.ofFn` order). -/
theorem tprodList_ofLp_eq_listWordVal (a : (m : ℕ) → Vec m) :
    ∀ (n s : ℕ) (l : Fin n → ℕ) (hl : ∑ i, l i = s) (w : Word s),
      (vecCast hl (tprodList l (fun i => a (l i)))).ofLp w = listWordVal a w 0 (List.ofFn l)
  | 0, s, l, hl, w => by
    have hs : s = 0 := by simpa using hl.symm
    subst hs
    rw [vecCast_apply_ofLp, tprodList, List.ofFn_zero, listWordVal]
  | n + 1, s, l, hl, w => by
    let l₁ : Fin n → ℕ := fun i => l i.castSucc
    let s₁ := ∑ i : Fin n, l₁ i
    have hs₁ : s₁ + l (Fin.last n) = s := (Fin.sum_univ_castSucc l).symm.trans hl
    have hcast : ∀ (v : Vec (s₁ + l (Fin.last n))),
        vecCast hl (vecCast (Fin.sum_univ_castSucc l).symm v) = vecCast hs₁ v := fun v => by
      ext w₀
      rw [vecCast_apply_ofLp, vecCast_apply_ofLp, vecCast_apply_ofLp]
      exact congrArg v.ofLp (funext fun k => congrArg w₀ (Fin.ext rfl))
    rw [tprodList, hcast, vecCast_apply_ofLp, tprod_apply]
    have h0s₁ : 0 + s₁ ≤ s := by omega
    have hw_split : (splitWord (fun i => w (Fin.cast hs₁ i))).1 = subword w 0 s₁ h0s₁ := by
      funext i; simp only [splitWord, subword]; congr 1; exact Fin.ext (by simp)
    have hw_last : (splitWord (fun i => w (Fin.cast hs₁ i))).2 =
        subword w s₁ (l (Fin.last n)) (by omega) := by
      funext j
      dsimp only [splitWord, subword]
      exact congrArg w (Fin.ext (by simp))
    rw [hw_split, hw_last]
    have hih : (tprodList l₁ (fun i => a (l₁ i))).ofLp (subword w 0 s₁ h0s₁) =
        listWordVal a (subword w 0 s₁ h0s₁) 0 (List.ofFn l₁) := by
      have h0 := tprodList_ofLp_eq_listWordVal a n s₁ l₁ rfl (subword w 0 s₁ h0s₁)
      simpa [vecCast_rfl] using h0
    have hsum_fn : (List.ofFn l₁).sum = s₁ := by rw [List.sum_ofFn]
    have hsub := listWordVal_subword a w 0 s₁ h0s₁ 0 (List.ofFn l₁) (by rw [hsum_fn]; omega)
    rw [Nat.zero_add] at hsub
    change (tprodList l₁ fun i => a (l₁ i)).ofLp (subword w 0 s₁ h0s₁) *
        (a (l (Fin.last n))).ofLp (subword w s₁ (l (Fin.last n)) _) =
      listWordVal a w 0 (List.ofFn l)
    rw [hih, hsub, List.ofFn_succ', List.concat_eq_append, listWordVal_append, hsum_fn, Nat.zero_add]
    congr 1
    simp [listWordVal, dif_pos (by omega : s₁ + l (Fin.last n) ≤ s)]

/-- **Bridge 3B:** Filtered sum over `tuplesOfSum n s` agrees coordinate-wise with the
length-`n` filtered sum over `(comps s).toFinset` (using `Finset.attach` for clean subtype proofs). -/
theorem sum_tuplesOfSum_ofLp_eq_sum_comps (a : (m : ℕ) → Vec m) (n s : ℕ)
    (Q : List ℕ → Prop) [DecidablePred Q] (w : Word s) :
    (∑ l ∈ ((tuplesOfSum n s).filter (fun l => Q (List.ofFn l))).attach,
        vecCast (mem_tuplesOfSum.mp (Finset.mem_filter.mp l.2).1).2
          (tprodList l.1 (fun i => a (l.1 i)))).ofLp w =
      ∑ L ∈ (comps s).toFinset.filter (fun L => L.length = n ∧ Q L),
        listWordVal a w 0 L := by
  rw [ofLp_sum_bridge]
  let f : {l // l ∈ (tuplesOfSum n s).filter (fun l => Q (List.ofFn l))} → List ℕ :=
    fun l => List.ofFn l.1
  refine Finset.sum_bij (fun l _ => f l) ?_ ?_ ?_ ?_
  · intro l _
    have hl := Finset.mem_filter.mp l.2
    have hm := mem_tuplesOfSum.mp hl.1
    rw [Finset.mem_filter, List.mem_toFinset, mem_comps_iff]
    refine ⟨⟨fun x hx => ?_, ?_⟩, List.length_ofFn, hl.2⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hm.1 i
    · rw [List.sum_ofFn]; exact hm.2
  · intro l₁ _ l₂ _ h
    exact Subtype.ext (List.ofFn_injective h)
  · intro L hL
    rw [Finset.mem_filter, List.mem_toFinset, mem_comps_iff] at hL
    rcases hL with ⟨⟨hpos, hsum⟩, hlen, hQ⟩
    let l : Fin n → ℕ := fun i => L.get ⟨i.1, by omega⟩
    have hofFn : List.ofFn l = L := by
      refine List.ext_get (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [l]
    have hl_mem : l ∈ (tuplesOfSum n s).filter (fun l => Q (List.ofFn l)) := by
      rw [Finset.mem_filter, mem_tuplesOfSum]
      refine ⟨⟨fun i => hpos _ (List.get_mem _ _), ?_⟩, by rw [hofFn]; exact hQ⟩
      have : ∑ i : Fin n, l i = (List.ofFn l).sum := (List.sum_ofFn).symm
      rw [this, hofFn, hsum]
    exact ⟨⟨l, hl_mem⟩, Finset.mem_attach _ _, hofFn⟩
  · intro l _
    exact tprodList_ofLp_eq_listWordVal a n s l.1
      (mem_tuplesOfSum.mp (Finset.mem_filter.mp l.2).1).2 w


end Part3C

/-!
## Final Assembly: End-to-End Depth-0 Disproof of the Dales-Zelazko Conjecture

Fuses the growing exterior hierarchy (`H_fiber`, `stageData`, `gWeight`), the weighted
Banach algebra (`WeightedAlg dzData`), the explicit shift/concatenation realization +
exterior alternation + 1-variable Kronecker polynomial extraction, Astra's harmonic
histogram cost engine, and the window-fiber / tuple bridges into `OMA.disproof`.
-/

section FinalDisproof

open Filter
open scoped Topology

/-- Concrete `GradedHilbertData` (`Type 0`) built from the stabilized exterior window fibers
`H_fiber` and the concave piecewise-linear weight `gWeight`. -/
noncomputable def dzData : GradedHilbertData where
  H := H_fiber
  H_zero := H_fiber_zero_eq_top
  H_ne_bot := H_fiber_ne_bot
  H_mul := H_fiber_add_le_tprodSpan
  g := gWeight
  g_zero := gWeight_zero
  g_nonneg := gWeight_nonneg
  g_mono := gWeight_mono
  g_subadd := gWeight_subadd

lemma castVec_eq_vecCast {a b : ℕ} (h : a = b) (x : Vec a) :
    castVec h x = vecCast h x := by
  subst h; rfl

lemma weighted_tprodList_eq_tprodList :
    ∀ {n : ℕ} (l : Fin n → ℕ) (v : ∀ i : Fin n, Vec (l i)),
      WeightedAlg.tprodList (D := dzData) l v = tprodList l v
  | 0, l, v => by
    ext w
    rfl
  | n + 1, l, v => by
    rw [WeightedAlg.tprodList, tprodList, castVec_eq_vecCast]
    congr 2
    exact weighted_tprodList_eq_tprodList (fun i => l i.castSucc) (fun i => v i.castSucc)

lemma gWeight_step_antitone (a b : ℕ) (hab : a ≤ b) :
    gWeight (b + 1) - gWeight b ≤ gWeight (a + 1) - gWeight a := by
  simp only [gWeight, Finset.sum_range_succ, add_sub_cancel_left]
  exact stepSlope_antitone hab

lemma gWeight_mul_div_tendsto_zero (T : ℕ) :
    Tendsto (fun n : ℕ => gWeight (n * T) / (n : ℝ)) atTop (𝓝 0) := by
  by_cases hT : T = 0
  · subst hT
    simp only [mul_zero, gWeight_zero, zero_div]
    exact tendsto_const_nhds
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    have hcomp : Tendsto (fun n : ℕ => gWeight (n * T) / ((n * T : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine gWeight_div_tendsto_zero.comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hT_pos)⟩
    have hmul : Tendsto (fun n : ℕ => (T : ℝ) * (gWeight (n * T) / ((n * T : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (T : ℝ)
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
    have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    push_cast
    field_simp [hTr]

lemma gWeight_telescope_sum (J₀ k_band l : ℕ) :
    (∑ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
      if (stageData j).M < l then
        (((stageData j).M - (stageData (j - 1)).T : ℕ) : ℝ) / (j : ℝ)
      else 0) ≤
      gWeight (min l (stageData (J₀ + k_band)).T) := by
  have hstep : ∀ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
      (if (stageData j).M < l then
        (((stageData j).M - (stageData (j - 1)).T : ℕ) : ℝ) / (j : ℝ)
      else 0) ≤
      gWeight (min l (stageData j).T) - gWeight (min l (stageData (j - 1)).T) := by
    intro j hj
    have hj_pos : 0 < j := by
      have := (Finset.mem_Icc.mp hj).1; omega
    have hsb := stageData_stage_bounds j hj_pos
    split_ifs with hMl
    · have hcharge : (((stageData j).M - (stageData (j - 1)).T : ℕ) : ℝ) / (j : ℝ) =
          gWeight (stageData j).M - gWeight (stageData (j - 1)).T := by
        cases j with
        | zero => omega
        | succ j' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hlo : (stageData j').T ≤ (stageData (j' + 1)).M := by simpa using hsb.1
          exact (gWeight_interval_charge (j := j') le_rfl hlo hsb.2.1).symm
      rw [hcharge]
      have hmin1 : (stageData j).M ≤ min l (stageData j).T := le_min (by omega) hsb.2.1
      have hmin0 : min l (stageData (j - 1)).T = (stageData (j - 1)).T :=
        min_eq_right (by omega)
      rw [hmin0]
      exact sub_le_sub_right (gWeight_mono hmin1) _
    · exact sub_nonneg.mpr (gWeight_mono (min_le_min_left l
        (stageData_T_strictMono.monotone (by omega))))
  calc
    (∑ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
        if (stageData j).M < l then
          (((stageData j).M - (stageData (j - 1)).T : ℕ) : ℝ) / (j : ℝ)
        else 0)
        ≤ ∑ j ∈ Finset.Icc (J₀ + 1) (J₀ + k_band),
            (gWeight (min l (stageData j).T) - gWeight (min l (stageData (j - 1)).T)) :=
          Finset.sum_le_sum hstep
    _ = ∑ i ∈ Finset.range k_band,
          (gWeight (min l (stageData (J₀ + i + 1)).T) - gWeight (min l (stageData (J₀ + i)).T)) := by
          refine Finset.sum_bij (fun j _ => j - (J₀ + 1)) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Icc] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro i hi
            rw [Finset.mem_range] at hi
            refine ⟨J₀ + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            rw [Finset.mem_Icc] at hj
            have h1 : J₀ + (j - (J₀ + 1)) + 1 = j := by omega
            have h2 : J₀ + (j - (J₀ + 1)) = j - 1 := by omega
            rw [h1, h2]
    _ = gWeight (min l (stageData (J₀ + k_band)).T) - gWeight (min l (stageData J₀).T) := by
          simpa [Nat.add_assoc] using
            (Finset.sum_range_sub (fun i => gWeight (min l (stageData (J₀ + i)).T)) k_band)
    _ ≤ gWeight (min l (stageData (J₀ + k_band)).T) :=
          sub_le_self _ (gWeight_nonneg _)

/-- Orthogonal projection onto `H_fiber s` vanishes whenever `X` is orthogonal to every `y ∈ H_fiber s`. -/
lemma orthogonalProjection_eq_zero_of_inner_zero (s : ℕ) (X : Vec s)
    (horth : ∀ y ∈ H_fiber s, ⟪y, X⟫_ℂ = 0) :
    (H_fiber s).orthogonalProjectionOnto X = 0 := by
  have hmem : X ∈ (H_fiber s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    exact horth
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem

/-- **Main Algebraic Cancellation Lemma for `dzData`:**
For any `a ∈ augIdeal dzData` and any `C > 0`, there exist `N₀, T : ℕ` such that for every
`n ≥ N₀` and every degree `s : ℕ`, the orthogonal projection onto `H_fiber s` of the sum over
all low-cost `n`-tuples (`∑ i, gWeight (min (l i) T) ≤ C * n`) vanishes identically! -/
theorem dzData_low_cost_proj_zero (a : WeightedAlg dzData) (_ha : a ∈ WeightedAlg.augIdeal dzData)
    (C : ℝ) (hC : 0 < C) :
    ∃ N₀ T : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ,
      ∑ l ∈ (WeightedAlg.tuplesOfSum n s).filter
          (fun l => ∑ i : Fin n, gWeight (min (l i) T) ≤ C * (n : ℝ)),
        WeightedAlg.projAt dzData s
          (WeightedAlg.tprodList (D := dzData) l (fun i => (a.coeff (l i) : Vec (l i)))) = 0 := by
  classical
  -- Choose harmonic band `[J₀ + 1, J₀ + k_band]`
  let J₀ : ℕ := max 1 (Nat.ceil (4 * C) + 1)
  have hJ₀ : 1 ≤ J₀ := le_max_left _ _
  have hJ₀_sq : 4 * C ≤ (J₀ : ℝ) ^ 2 := by
    have h1 : 4 * C ≤ (J₀ : ℝ) := by
      have hceil : 4 * C ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C) ≤ J₀ := le_trans (Nat.le_succ _) (le_max_right _ _)
      have hleR : (Nat.ceil (4 * C) : ℝ) ≤ (J₀ : ℝ) := Nat.cast_le.mpr hle
      linarith
    have h1J : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
    nlinarith
  obtain ⟨k_band, hband⟩ := harmonic_band J₀ (192 * C)
  let J₁ : ℕ := J₀ + k_band
  let T : ℕ := (stageData J₁).T
  let N₀ : ℕ := max 1 (8 * (stageData J₁).L)
  refine ⟨N₀, T, fun n hn s => ?_⟩
  -- Clear rational denominators of `gWeight` on `[0, T]` using `gWeight_rational`.
  let qRat : ℕ → ℚ := fun x => Classical.choose (gWeight_rational x)
  have hqRat : ∀ x : ℕ, gWeight x = ((qRat x : ℚ) : ℝ) :=
    fun x => Classical.choose_spec (gWeight_rational x)
  have hqRat_nonneg : ∀ x : ℕ, 0 ≤ qRat x := by
    intro x
    have h0 : (0 : ℝ) ≤ ((qRat x : ℚ) : ℝ) := hqRat x ▸ gWeight_nonneg x
    exact_mod_cast h0
  let denom : ℕ := ∏ x ∈ Finset.range (T + 1), (qRat x).den
  have hdenom_pos : 0 < denom :=
    Finset.prod_pos fun x _ => (qRat x).pos
  let gNum (x : ℕ) : ℕ := (qRat (min x T)).num.toNat * (denom / (qRat (min x T)).den)
  have hgNum_eq : ∀ x : ℕ, ((gNum x : ℕ) : ℝ) = (denom : ℝ) * gWeight (min x T) := by
    intro x
    let y := min x T
    have hy_mem : y ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right x T))
    have hdvd : (qRat y).den ∣ denom := Finset.dvd_prod_of_mem (fun z => (qRat z).den) hy_mem
    have hnum_nonneg : 0 ≤ (qRat y).num := Rat.num_nonneg.mpr (hqRat_nonneg y)
    have hden_ne : ((qRat y).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qRat y).den_nz
    have hq_cast : ((qRat y : ℚ) : ℝ) = ((qRat y).num : ℝ) / ((qRat y).den : ℝ) := Rat.cast_def (qRat y)
    have htoNat : (((qRat y).num.toNat : ℕ) : ℝ) = ((qRat y).num : ℝ) := by
      have h1 : ((qRat y).num.toNat : ℤ) = (qRat y).num := Int.toNat_of_nonneg hnum_nonneg
      exact_mod_cast h1
    have hdiv_cast : (((denom / (qRat y).den : ℕ) : ℝ)) = (denom : ℝ) / ((qRat y).den : ℝ) := by
      have hmul : (denom / (qRat y).den) * (qRat y).den = denom := Nat.div_mul_cancel hdvd
      have hmulR : ((denom / (qRat y).den : ℕ) : ℝ) * ((qRat y).den : ℝ) = (denom : ℝ) := by
        exact_mod_cast hmul
      exact eq_div_of_mul_eq hden_ne hmulR
    dsimp only [gNum]
    rw [hqRat y, hq_cast, Nat.cast_mul, htoNat, hdiv_cast]
    ring
  -- Build the `2 + 3 * k_band` Kronecker digits encoding `(length, gNum, (n_j^>, L_short_j, S_j))`.
  let gBound : ℕ := (Finset.range (T + 1)).sup gNum
  let dNum : ℕ := 2 + 3 * k_band
  let digits (x : ℕ) (i : Fin dNum) : ℕ :=
    if i.val = 0 then 1
    else if i.val = 1 then gNum x
    else
      let r := (i.val - 2) / 3
      let rem := (i.val - 2) % 3
      let j := J₀ + 1 + r
      if rem = 0 then (if (stageData j).M < x then 1 else 0)
      else if rem = 1 then (if x ≤ (stageData j).M then x else 0)
      else min x (stageData j).T
  let bound : ℕ := max 1 (max gBound T)
  let Base : ℕ := max 2 (s * bound + 1)
  have hBase_ge2 : 2 ≤ Base := le_max_left _ _
  have hbound_lt : s * bound < Base := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hdigits_le : ∀ x : ℕ, ∀ i : Fin dNum, digits x i ≤ bound := by
    intro x i
    dsimp only [digits]
    split_ifs with h0 h1 hr0 hr1 hlt hle
    · exact le_max_left _ _
    · have hmem : min x T ∈ Finset.range (T + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right x T))
      have hle_sup : gNum (min x T) ≤ gBound := Finset.le_sup (f := gNum) hmem
      have hgx : gNum x = gNum (min x T) := by simp [gNum]
      rw [hgx]
      exact le_trans hle_sup (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_left _ _
    · exact Nat.zero_le _
    · have hr_lt : (i.val - 2) / 3 < k_band := by omega
      have hj_le : J₀ + 1 + (i.val - 2) / 3 ≤ J₁ := by omega
      have hM_le_T : (stageData (J₀ + 1 + (i.val - 2) / 3)).M ≤ T :=
        le_trans (stageData_stage_bounds _ (by omega)).2.1
          (stageData_T_strictMono.monotone hj_le)
      exact le_trans (le_trans hle hM_le_T) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact Nat.zero_le _
    · have hr_lt : (i.val - 2) / 3 < k_band := by omega
      have hj_le : J₀ + 1 + (i.val - 2) / 3 ≤ J₁ := by omega
      have hTj_le : (stageData (J₀ + 1 + (i.val - 2) / 3)).T ≤ T :=
        stageData_T_strictMono.monotone hj_le
      exact le_trans (le_trans (min_le_right _ _) hTj_le) (le_trans (le_max_right _ _) (le_max_right _ _))
  let code : ℕ → ℕ := kroneckerCode Base digits
  -- Reduce the sum of `projAt` to projecting ONE vector `X_low : Vec s` onto `H_fiber s`!
  let Q : List ℕ → Prop := fun L => (L.map (fun x => gWeight (min x T))).sum ≤ C * (n : ℝ)
  let lowTuples := (tuplesOfSum n s).filter (fun l => Q (List.ofFn l))
  have htuples_eq :
      (WeightedAlg.tuplesOfSum n s).filter
        (fun l => ∑ i : Fin n, gWeight (min (l i) T) ≤ C * (n : ℝ)) = lowTuples := by
    ext l
    simp only [Finset.mem_filter, WeightedAlg.mem_tuplesOfSum, mem_tuplesOfSum, lowTuples, Q,
      List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [htuples_eq]
  let aVec : (m : ℕ) → Vec m := fun m => (a.coeff m : Vec m)
  let X_low : Vec s :=
    ∑ l ∈ lowTuples.attach,
      vecCast (mem_tuplesOfSum.mp (Finset.mem_filter.mp l.2).1).2
        (tprodList l.1 (fun i => aVec (l.1 i)))
  have hsum_proj :
      (∑ l ∈ lowTuples,
        WeightedAlg.projAt dzData s
          (WeightedAlg.tprodList (D := dzData) l (fun i => aVec (l i)))) =
      (H_fiber s).orthogonalProjectionOnto X_low := by
    rw [← Finset.sum_attach lowTuples, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hsum_l : ∑ i : Fin n, l.1 i = s := (mem_tuplesOfSum.mp (Finset.mem_filter.mp l.2).1).2
    rw [WeightedAlg.projAt_of_eq hsum_l, weighted_tprodList_eq_tprodList, castVec_eq_vecCast]
    rfl
  rw [hsum_proj]
  apply orthogonalProjection_eq_zero_of_inner_zero
  -- Partition `lowComps` into Kronecker code buckets `E₀`, and show EVERY bucket is orthogonal to `H_fiber s`!
  let lowComps := (comps s).toFinset.filter (fun L => L.length = n ∧ Q L)
  let buckets := lowComps.image (fun L => (L.map code).sum)
  let vecOfComps (S : Finset (List ℕ)) : Vec s :=
    WithLp.toLp 2 (fun w : Word s => ∑ L ∈ S, listWordVal aVec w 0 L)
  have hX_eq : X_low = vecOfComps lowComps := by
    ext w
    dsimp only [X_low, vecOfComps, lowTuples, lowComps]
    rw [WithLp.ofLp_toLp]
    exact sum_tuplesOfSum_ofLp_eq_sum_comps aVec n s Q w
  have hlen_le_sum : ∀ M_list : List ℕ, (∀ x ∈ M_list, 1 ≤ x) → M_list.length ≤ M_list.sum := by
    intro M_list
    induction M_list with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hpos
      simp only [List.length_cons, List.sum_cons]
      have hx := hpos x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
      omega
  have hlen_le_s : ∀ M_list : List ℕ, M_list ∈ comps s → M_list.length ≤ s := by
    intro M_list hM_list
    have hc := mem_comps_iff.mp hM_list
    exact (hlen_le_sum M_list hc.1).trans (le_of_eq hc.2)
  have hX_decomp : X_low = ∑ E₀ ∈ buckets,
      vecOfComps ((comps s).toFinset.filter (fun L => (L.map code).sum = E₀)) := by
    rw [hX_eq]
    ext w
    rw [ofLp_sum_bridge]
    dsimp only [vecOfComps]
    rw [← Finset.sum_fiberwise_of_maps_to (s := lowComps) (t := buckets)
      (g := fun L => (L.map code).sum) (fun L hL => Finset.mem_image_of_mem _ hL)]
    apply Finset.sum_congr rfl
    intro E₀ hE₀
    -- Show that ANY `L ∈ comps s` with `(L.map code).sum = E₀` automatically satisfies `L.length = n ∧ Q L`!
    obtain ⟨L₀, hL₀, hL₀_eq⟩ := Finset.mem_image.mp hE₀
    have hL₀_c := mem_comps_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hL₀).1)
    have hL₀_len : L₀.length = n := (Finset.mem_filter.mp hL₀).2.1
    have hL₀_Q : Q L₀ := (Finset.mem_filter.mp hL₀).2.2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L
    simp only [Finset.mem_filter, lowComps]
    constructor
    · rintro ⟨⟨hLc, _, _⟩, hcode⟩; exact ⟨hLc, hcode⟩
    · rintro ⟨hLc, hcode⟩
      have hL_in : L ∈ comps s := List.mem_toFinset.mp hLc
      have hL0_in : L₀ ∈ comps s := List.mem_toFinset.mp (Finset.mem_filter.mp hL₀).1
      have hdig := kroneckerCode_sum_inj hBase_ge2
        (fun x _ i => hdigits_le x i) (fun x _ i => hdigits_le x i)
        (hlen_le_s L hL_in) (hlen_le_s L₀ hL0_in) hbound_lt
        (hcode.trans hL₀_eq.symm)
      have hlen_eq : L.length = n := by
        have h0 := hdig ⟨0, by omega⟩
        simp only [digits, ↓reduceIte, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h0
        omega
      have hQ_eq : Q L := by
        have h1 := hdig ⟨1, by omega⟩
        simp only [digits, Nat.one_ne_zero, ↓reduceIte] at h1
        have hsum_cast : ∀ M_list : List ℕ,
            (((M_list.map gNum).sum : ℕ) : ℝ) =
            (denom : ℝ) * (M_list.map (fun x => gWeight (min x T))).sum := by
          intro M_list
          induction M_list with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, hgNum_eq x]
            ring
        have hEqR : (denom : ℝ) * (L.map (fun x => gWeight (min x T))).sum =
            (denom : ℝ) * (L₀.map (fun x => gWeight (min x T))).sum := by
          rw [← hsum_cast L, ← hsum_cast L₀, h1]
        have hden_ne : (denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenom_pos)
        have hcost_eq := mul_left_cancel₀ hden_ne hEqR
        dsimp only [Q] at hL₀_Q ⊢
        rw [hcost_eq]; exact hL₀_Q
      exact ⟨⟨hLc, hlen_eq, hQ_eq⟩, hcode⟩
  -- Now prove each bucket `E₀ ∈ buckets` is orthogonal to `H_fiber s`!
  intro y hy
  rw [hX_decomp, inner_sum]
  apply Finset.sum_eq_zero
  intro E₀ hE₀
  obtain ⟨L₀, hL₀, hL₀_eq⟩ := Finset.mem_image.mp hE₀
  have hL₀_in : L₀ ∈ comps s := List.mem_toFinset.mp (Finset.mem_filter.mp hL₀).1
  have hL₀_c := mem_comps_iff.mp hL₀_in
  have hL₀_len : L₀.length = n := (Finset.mem_filter.mp hL₀).2.1
  have hL₀_Q : Q L₀ := (Finset.mem_filter.mp hL₀).2.2
  -- Get a violating stage `j ∈ Icc (J₀ + 1) J₁` for `L₀` using Part 3B!
  have hviol_L₀ := exists_violating_stage_of_low_cost
    (fun j => (stageData j).L) (fun j => (stageData j).B) (fun j => (stageData j).k)
    (fun j => (stageData j).M) (fun j => (stageData j).T) (fun j => (stageData j).D ^ 2)
    gWeight C hC J₀ k_band hJ₀ hJ₀_sq hband
    (fun j hj => (stageData_stage_bounds j (by rw [Finset.mem_Icc] at hj; omega)).2.2.1)
    (fun j hj => by
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := by omega
      have hJ1 : 1 ≤ J₀ + k_band := by omega
      cases j with
      | zero => omega
      | succ j' =>
        have hTj : (stageData (j' + 1)).T = 2 * (stageData (j' + 1)).L := (stageData_succ_bounds j').2.2.2.1
        cases hJ1_eq : J₀ + k_band with
        | zero => omega
        | succ J₁' =>
          have hTJ : (stageData (J₁' + 1)).T = 2 * (stageData (J₁' + 1)).L := (stageData_succ_bounds J₁').2.2.2.1
          have hmono := stageData_T_strictMono.monotone (show j' + 1 ≤ J₁' + 1 by omega)
          omega)
    (fun j hj => (stageData_stage_bounds j (by rw [Finset.mem_Icc] at hj; omega)).2.2.2)
    (fun j hj => by
      rw [Finset.mem_Icc] at hj
      cases j with
      | zero => omega
      | succ j' =>
        have hbound := (stageData_succ_bounds j').2.2.2.2
        have hk_pos : (0 : ℝ) < ((stageData (j' + 1)).k : ℝ) := by
          have := (stageData (j' + 1)).two_le_k; positivity
        have hj_pos : (0 : ℝ) < (((j' + 1 : ℕ) : ℝ) ^ 3) := by positivity
        rw [div_le_div_iff₀ hk_pos hj_pos, one_mul]
        have hnat : ((j' + 1) ^ 3 : ℕ) * (stageData (j' + 1)).D ^ 2 ≤ (stageData (j' + 1)).k := hbound
        have hR : (((j' + 1 : ℕ) : ℝ) ^ 3) * (((stageData (j' + 1)).D ^ 2 : ℕ) : ℝ) ≤
            ((stageData (j' + 1)).k : ℝ) := by exact_mod_cast hnat
        linarith)
    (fun j hj l => by
      rw [Finset.mem_Icc] at hj
      cases j with
      | zero => omega
      | succ j' =>
        have hTj_le : (stageData (j' + 1)).T ≤ (stageData (J₀ + k_band)).T :=
          stageData_T_strictMono.monotone hj.2
        have hmin_eq : min (min l (stageData (J₀ + k_band)).T) (stageData (j' + 1)).T =
            min l (stageData (j' + 1)).T := by
          rw [min_assoc, min_eq_right hTj_le]
        have hdiv := gWeight_ge_div_stage j' (min l (stageData (J₀ + k_band)).T)
        rw [hmin_eq] at hdiv
        have hj_pos : (0 : ℝ) < ((j' : ℝ) + 1) := by positivity
        have hmul := (div_le_iff₀ hj_pos).mp hdiv
        simpa only [Nat.cast_min, Nat.cast_add, Nat.cast_one, mul_comm] using hmul)
    (fun l => gWeight_telescope_sum J₀ k_band l)
    n hn L₀ hL₀_c.1 hL₀_len hL₀_Q
  obtain ⟨j, hj_mem, hviol_j⟩ := hviol_L₀
  have hj_icc := Finset.mem_Icc.mp hj_mem
  have hj_pos : 1 ≤ j := by omega
  -- Write `j = j' + 1` so `(stageData j).E = extSpace F k`!
  cases hj_eq : j with
  | zero => omega
  | succ j' =>
    subst hj_eq
    have hy_win : y ∈ windowFiber (stageData (j' + 1)).E s := H_fiber_le_windowFiber (j' + 1) s hy
    -- By definition of `stageData (j' + 1) = nextStage j' (stageData j')`:
    let F_stage := packetSpace (stageData j').E (8 * stageMult j' (stageData j'))
    have hE_eq : (stageData (j' + 1)).E = extSpace F_stage (stageData (j' + 1)).k := rfl
    have hB_pos : 1 ≤ (stageData (j' + 1)).B := (stageData (j' + 1)).B_pos
    have hk_pos : 1 ≤ (stageData (j' + 1)).k := by have := (stageData (j' + 1)).two_le_k; omega
    have hL_eq : (stageData (j' + 1)).L = (stageData (j' + 1)).k * (stageData (j' + 1)).B :=
      (stageData_succ_bounds j').2.2.1
    have hT_eq : (stageData (j' + 1)).T = 2 * (stageData (j' + 1)).L :=
      (stageData_succ_bounds j').2.2.2.1
    have hML_le : (stageData (j' + 1)).M ≤ 2 * (stageData (j' + 1)).L := by
      have := (stageData_stage_bounds (j' + 1) (by omega)).2.1; omega
    -- Apply `inner_windowFiber_extSpace_eq_zero` (Bridge 1 from Part 3C)!
    refine inner_windowFiber_extSpace_eq_zero (B := (stageData (j' + 1)).B)
      (k := (stageData (j' + 1)).k) (s := s) hB_pos hk_pos F_stage
      (vecOfComps ((comps s).toFinset.filter (fun L => (L.map code).sum = E₀))) ?_ y (hE_eq ▸ hy_win)
    intro φ c₀ hφ hc₀ hrem ψ hψ_alt
    -- Convert `∑ w, ψ w * (vecOfComps ...).ofLp w` into `∑ L, ∑ w, ψ w * listWordVal aVec w 0 L`!
    have hswap : (∑ w : Word s, ψ w *
          (vecOfComps ((comps s).toFinset.filter (fun L => (L.map code).sum = E₀))).ofLp w) =
        ∑ L ∈ (comps s).toFinset.filter (fun L => (L.map code).sum = E₀),
          ∑ w : Word s, ψ w * listWordVal aVec w 0 L := by
      simp only [vecOfComps, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    -- Apply `bucket_pairing_eq_zero_of_violates` (Section 5A of Part 3A)!
    have hD2_le : (∑ b : Fin ((stageData (j' + 1)).M + 1), Module.finrank ℂ (H_fiber b)) ^ 2 ≤
        (stageData (j' + 1)).D ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      rw [Fin.sum_univ_eq_sum_range (fun l => Module.finrank ℂ (H_fiber l))]
      exact sum_finrank_H_fiber_le_D j'
    refine bucket_pairing_eq_zero_of_violates H_fiber_add_le_tprodSpan
      (M := (stageData (j' + 1)).M) (s := s) (B := (stageData (j' + 1)).B)
      (k := (stageData (j' + 1)).k) (D2 := (stageData (j' + 1)).D ^ 2)
      (φ := φ) (c₀ := c₀) hB_pos hk_pos hφ hc₀ hrem hD2_le a.coeff code E₀ ?_ ψ hψ_alt
    -- Show EVERY `L ∈ comps s` with `(L.map code).sum = E₀` violates `(1)` at stage `j' + 1`!
    intro L hL hcode
    have hdig := kroneckerCode_sum_inj hBase_ge2
      (fun x _ i => hdigits_le x i) (fun x _ i => hdigits_le x i)
      (hlen_le_s L hL) (hlen_le_s L₀ hL₀_in) hbound_lt
      (hcode.trans hL₀_eq.symm)
    let r : ℕ := (j' + 1) - (J₀ + 1)
    have hr_lt : r < k_band := by omega
    have hj_r : J₀ + 1 + r = j' + 1 := by omega
    -- Extract equality of `n_long`, `L_short`, and `S_clip` between `L` and `L₀` from digits `2 + 3*r + {0,1,2}`!
    have hn_long_eq : (L.filter (fun x => decide ((stageData (j' + 1)).M < x))).length =
        (L₀.filter (fun x => decide ((stageData (j' + 1)).M < x))).length := by
      have h0 := hdig ⟨2 + 3 * r, by omega⟩
      have hfilt : ∀ M_list : List ℕ,
          (M_list.map (fun x => digits x ⟨2 + 3 * r, by omega⟩)).sum =
          (M_list.filter (fun x => decide ((stageData (j' + 1)).M < x))).length := by
        intro M_list
        induction M_list with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
          have hd : digits x ⟨2 + 3 * r, by omega⟩ =
              if (stageData (j' + 1)).M < x then 1 else 0 := by
            dsimp only [digits]
            have hne0 : 2 + 3 * r ≠ 0 := by omega
            have hne1 : 2 + 3 * r ≠ 1 := by omega
            have hdiv : (2 + 3 * r - 2) / 3 = r := by omega
            have hmod : (2 + 3 * r - 2) % 3 = 0 := by omega
            simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, hj_r]
          rw [hd]
          by_cases hlt : (stageData (j' + 1)).M < x
          · simp [hlt]; omega
          · simp [hlt]
      rw [← hfilt L, ← hfilt L₀, h0]
    have hL_short_eq : (L.filter (fun x => decide (x ≤ (stageData (j' + 1)).M))).sum =
        (L₀.filter (fun x => decide (x ≤ (stageData (j' + 1)).M))).sum := by
      have h1 := hdig ⟨2 + 3 * r + 1, by omega⟩
      have hfilt : ∀ M_list : List ℕ,
          (M_list.map (fun x => digits x ⟨2 + 3 * r + 1, by omega⟩)).sum =
          (M_list.filter (fun x => decide (x ≤ (stageData (j' + 1)).M))).sum := by
        intro M_list
        induction M_list with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
          have hd : digits x ⟨2 + 3 * r + 1, by omega⟩ =
              if x ≤ (stageData (j' + 1)).M then x else 0 := by
            dsimp only [digits]
            have hne0 : 2 + 3 * r + 1 ≠ 0 := by omega
            have hne1 : 2 + 3 * r + 1 ≠ 1 := by omega
            have hdiv : (2 + 3 * r + 1 - 2) / 3 = r := by omega
            have hmod : (2 + 3 * r + 1 - 2) % 3 = 1 := by omega
            simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, Nat.one_ne_zero, hj_r]
          rw [hd]
          by_cases hle : x ≤ (stageData (j' + 1)).M
          · simp [hle]
          · simp [hle]
      rw [← hfilt L, ← hfilt L₀, h1]
    have hS_clip_eq : (L.map (fun x => min x (stageData (j' + 1)).T)).sum =
        (L₀.map (fun x => min x (stageData (j' + 1)).T)).sum := by
      have h2 := hdig ⟨2 + 3 * r + 2, by omega⟩
      have hfilt : ∀ M_list : List ℕ,
          (M_list.map (fun x => digits x ⟨2 + 3 * r + 2, by omega⟩)).sum =
          (M_list.map (fun x => min x (stageData (j' + 1)).T)).sum := by
        intro M_list
        congr 1
        refine List.map_congr_left fun x _ => ?_
        dsimp only [digits]
        have hne0 : 2 + 3 * r + 2 ≠ 0 := by omega
        have hne1 : 2 + 3 * r + 2 ≠ 1 := by omega
        have hdiv : (2 + 3 * r + 2 - 2) / 3 = r := by omega
        have hmod : (2 + 3 * r + 2 - 2) % 3 = 2 := by omega
        simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, hj_r]
        norm_num
      rw [← hfilt L, ← hfilt L₀, h2]
    -- Translate `extractLongs_stats_eq` (Bridge 2 from Part 3C) into `hviol_j`!
    have hstats := extractLongs_stats_eq s (stageData (j' + 1)).M (stageData (j' + 1)).L hML_le L
      (mem_comps_iff.mp hL).2
    dsimp only
    rw [← hL_eq]
    rw [hstats.2.2, hstats.2.1, hstats.1, ← hT_eq, hn_long_eq, hL_short_eq, hS_clip_eq]
    exact hviol_j

/-- **Eventual Power Norm `< 1` on `augIdeal dzData`:**
Combines `pow_coeff_eq_sum_tuples`, `dzData_low_cost_proj_zero`, and `tsum_weighted_pow_le_exp_decay`. -/
theorem dzData_exists_pow_norm_lt_one (a : WeightedAlg dzData) (ha : a ∈ WeightedAlg.augIdeal dzData) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖a ^ n‖ < 1 := by
  classical
  have ha0 : a.coeff 0 = 0 := WeightedAlg.mem_augIdeal_iff.mp ha
  let u : ℕ → ℝ := fun m => ‖((a.coeff m : dzData.H m) : Vec m)‖
  let v : ℕ → ℕ → ℝ := fun n s => ‖(((a ^ n).coeff s : dzData.H s) : Vec s)‖
  have hu_nonneg : ∀ m, 0 ≤ u m := fun _ => norm_nonneg _
  have hu0 : u 0 = 0 := by simp [u, ha0]
  have hu_summable : Summable (fun m => Real.exp (gWeight m) * u m) := a.summable_norm
  have hv_nonneg : ∀ n s, 0 ≤ v n s := fun _ _ => norm_nonneg _
  have hdecay : ∀ C : ℝ, 0 < C → ∃ N₀ T : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ,
      v n s ≤ ∑ l ∈ (tuplesOfSum n s).filter
          (fun l => C * (n : ℝ) < ∑ i : Fin n, gWeight (min (l i) T)),
        ∏ i : Fin n, u (l i) := by
    intro C hC
    obtain ⟨N₀, T, hvan⟩ := dzData_low_cost_proj_zero a ha C hC
    refine ⟨max 1 N₀, T, fun n hn s => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
    have hpow := WeightedAlg.pow_coeff_eq_sum_tuples ha hn1 s
    have hlow := hvan n hn0 s
    -- Split `WeightedAlg.tuplesOfSum n s` into low-cost (`≤ C * n`, sum = 0) and high-cost (`> C * n`)!
    let S_all := WeightedAlg.tuplesOfSum n s
    let S_low := S_all.filter (fun l => ∑ i : Fin n, gWeight (min (l i) T) ≤ C * (n : ℝ))
    let S_hi := S_all.filter (fun l => C * (n : ℝ) < ∑ i : Fin n, gWeight (min (l i) T))
    have hsplit : S_all = S_low ∪ S_hi := by
      ext l
      simp only [S_low, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hl
        rcases le_or_gt (∑ i : Fin n, gWeight (min (l i) T)) (C * (n : ℝ)) with hle | hgt
        · exact Or.inl ⟨hl, hle⟩
        · exact Or.inr ⟨hl, hgt⟩
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
    have hdisj : Disjoint S_low S_hi := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      linarith
    have hcoeff_hi : (a ^ n).coeff s =
        ∑ l ∈ S_hi, WeightedAlg.projAt dzData s
          (WeightedAlg.tprodList (D := dzData) l (fun i => (a.coeff (l i) : Vec (l i)))) := by
      change (a ^ n).coeff s = ∑ l ∈ S_all, _ at hpow
      rw [hpow, hsplit, Finset.sum_union hdisj, hlow, zero_add]
    have hShi_eq : S_hi = (tuplesOfSum n s).filter
        (fun l => C * (n : ℝ) < ∑ i : Fin n, gWeight (min (l i) T)) := by
      ext l; simp [S_hi, S_all, WeightedAlg.mem_tuplesOfSum, mem_tuplesOfSum]
    calc
      v n s = ‖(((a ^ n).coeff s : dzData.H s) : Vec s)‖ := rfl
      _ = ‖∑ l ∈ S_hi, ((WeightedAlg.projAt dzData s
            (WeightedAlg.tprodList (D := dzData) l (fun i => (a.coeff (l i) : Vec (l i)))) :
            dzData.H s) : Vec s)‖ := by
          rw [hcoeff_hi, Submodule.coe_sum]
      _ ≤ ∑ l ∈ S_hi, ‖((WeightedAlg.projAt dzData s
            (WeightedAlg.tprodList (D := dzData) l (fun i => (a.coeff (l i) : Vec (l i)))) :
            dzData.H s) : Vec s)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ S_hi, ‖WeightedAlg.tprodList (D := dzData) l (fun i => (a.coeff (l i) : Vec (l i)))‖ :=
          Finset.sum_le_sum fun l _ => WeightedAlg.norm_projAt_le dzData s _
      _ = ∑ l ∈ S_hi, ∏ i : Fin n, u (l i) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          exact WeightedAlg.norm_tprodList l (fun i => (a.coeff (l i) : Vec (l i)))
      _ = ∑ l ∈ (tuplesOfSum n s).filter
            (fun l => C * (n : ℝ) < ∑ i : Fin n, gWeight (min (l i) T)),
          ∏ i : Fin n, u (l i) := by rw [hShi_eq]
  obtain ⟨n, hn1, _, hlt⟩ := tsum_weighted_pow_le_exp_decay gWeight gWeight_zero
    gWeight_mono gWeight_step_antitone gWeight_mul_div_tendsto_zero u hu_nonneg hu0 hu_summable
    v hv_nonneg hdecay
  exact ⟨n, hn1, hlt⟩

end FinalDisproof

end

end DalesZelazko.Counterexample

/-- **Depth-0 Disproof of the Dales-Zelazko Conjecture (Joint OpenAI Astra + Gemini 4 Neon):**
The weighted graded Hilbert Banach algebra `WeightedAlg dzData : Type` is an infinite-dimensional
unital complex Banach algebra in which every maximal proper left ideal is algebraically finitely
generated (its unique maximal left ideal is the 2-generated augmentation ideal `augIdeal dzData`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_dales_zelazko_conjecture.main) :=
  DalesZelazko.Counterexample.WeightedAlg.disproof_of_pow_lt_one
    DalesZelazko.Counterexample.dzData
    DalesZelazko.Counterexample.dzData_exists_pow_norm_lt_one
