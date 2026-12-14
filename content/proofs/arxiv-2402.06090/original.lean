import OMAStatements.S_arxiv_2402_06090

-- Problem: Homaloidal Polynomials and Gaussian Models of Maximum Likelihood Degree One
-- Upstream: formal-conjectures statements/arxiv-2402.06090.lean:0 (declaration OMA.S_arxiv_2402_06090.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Proves Cox-Misra-Semnani Conjecture 2.17 (treePolynomialHomaloidal G <-> chordal G):
--   (<=) Weighted Kirchhoff Matrix-Tree Theorem + Dirac simplicial elimination + Kron reduction.
--   (=>) Explicit smooth twin preimages on cycles C_m (m >= 4) + Large-M apex lifting via real IFT.

section DefsSection

open scoped BigOperators Matrix Classical

namespace OMA_2402

abbrev ChartField {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :=
  FractionRing (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ)

noncomputable def edgeCoordinate {n : ℕ} {G : SimpleGraph (Fin n)}
    (base e : G.edgeSet) : ChartField base := by
  classical
  exact if h : e = base then 1 else
    algebraMap (MvPolynomial {a : G.edgeSet // a ≠ base} ℂ) (ChartField base)
      (MvPolynomial.X ⟨e, h⟩)

noncomputable def treeGradient {n : ℕ} {G : SimpleGraph (Fin n)}
    (base e : G.edgeSet) : ChartField base := by
  classical
  exact ∑ T ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun T => T ≤ G ∧ T.IsTree ∧ e.val ∈ T.edgeSet),
    ∏ a ∈ (Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet ∧ a ≠ e),
      edgeCoordinate base a

def treePolynomialHomaloidal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ base : G.edgeSet, treeGradient base base ≠ 0 ∧
    IntermediateField.adjoin ℂ
      (Set.range fun e : G.edgeSet => treeGradient base e / treeGradient base base) = ⊤

def chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, ∀ v : Fin (k + 4) ↪ Fin n,
    (∀ i : Fin (k + 4), G.Adj (v i) (v (i + 1))) →
      ∃ i j : Fin (k + 4), G.Adj (v i) (v j) ∧ i + 1 ≠ j ∧ j + 1 ≠ i

theorem target_bridge
    (h : ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
      (treePolynomialHomaloidal G ↔ chordal G)) :
    type_of% @OMA.S_arxiv_2402_06090.main :=
  h

def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, ∀ v : Fin (k + 4) ↪ V,
    (∀ i : Fin (k + 4), G.Adj (v i) (v (i + 1))) →
      ∃ i j : Fin (k + 4), G.Adj (v i) (v j) ∧ i + 1 ≠ j ∧ j + 1 ≠ i

lemma chordal_iff_isChordal {n : ℕ} (G : SimpleGraph (Fin n)) :
    chordal G ↔ IsChordal G := Iff.rfl

def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w

def cycleGraph (k : ℕ) : SimpleGraph (Fin (k + 4)) where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by
    rcases h with h | h
    · have h1 : (1 : Fin (k + 4)) = 0 := by simpa using congrArg (fun x => x - i) h
      have h2 : (1 : ℕ) % (k + 4) = 0 % (k + 4) := congrArg Fin.val h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
      omega
    · have h1 : (1 : Fin (k + 4)) = 0 := by simpa using congrArg (fun x => x - i) h
      have h2 : (1 : ℕ) % (k + 4) = 0 % (k + 4) := congrArg Fin.val h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
      omega⟩

noncomputable def treePoly {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) : R := by
  classical
  exact ∑ T ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun T => T ≤ G ∧ T.IsTree),
    ∏ e ∈ (Finset.univ : Finset G.edgeSet).filter (fun e => e.val ∈ T.edgeSet), w e

noncomputable def treeGrad {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (e : G.edgeSet) : R := by
  classical
  exact ∑ T ∈ (Finset.univ : Finset (SimpleGraph V)).filter
      (fun T => T ≤ G ∧ T.IsTree ∧ e.val ∈ T.edgeSet),
    ∏ a ∈ (Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet ∧ a ≠ e), w a

lemma treeGradient_eq_treeGrad {n : ℕ} {G : SimpleGraph (Fin n)} (base e : G.edgeSet) :
    treeGradient base e = treeGrad G (edgeCoordinate base) e := by
  classical
  unfold treeGradient treeGrad
  refine Finset.sum_congr ?_ fun T _ => Finset.prod_congr ?_ fun _ _ => rfl
  · ext T; simp
  · ext a; simp

noncomputable def edgeWeight {V R : Type*} [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (u v : V) : R :=
  if h : G.Adj u v then w ⟨s(u, v), h⟩ else 0

lemma edgeWeight_symm {V R : Type*} [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (u v : V) :
    edgeWeight G w u v = edgeWeight G w v u := by
  unfold edgeWeight
  by_cases h : G.Adj u v
  · have h' : G.Adj v u := h.symm
    simp only [dif_pos h, dif_pos h']
    congr 1; apply Subtype.ext; exact Sym2.eq_swap
  · have h' : ¬ G.Adj v u := fun hba => h hba.symm
    simp [dif_neg h, dif_neg h']

lemma edgeWeight_self {V R : Type*} [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (u : V) :
    edgeWeight G w u u = 0 := by
  simp [edgeWeight]

noncomputable def laplacian {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) : Matrix V V R :=
  Matrix.of fun u v =>
    if u = v then ∑ z : V, edgeWeight G w u z else -edgeWeight G w u v

lemma laplacian_symm {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) :
    (laplacian G w)ᵀ = laplacian G w := by
  ext u v
  simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', edgeWeight_symm]

noncomputable def reducedLaplacian {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → R) :
    Matrix {u : V // u ≠ k} {u : V // u ≠ k} R :=
  (laplacian G w).submatrix Subtype.val Subtype.val

lemma reducedLaplacian_symm {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → R) :
    (reducedLaplacian G k w)ᵀ = reducedLaplacian G k w := by
  ext u v
  simpa [reducedLaplacian] using congrFun (congrFun (laplacian_symm G w) u.1) v.1

noncomputable def invExt {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u v : V) : F :=
  if hu : u ≠ k then
    if hv : v ≠ k then (reducedLaplacian G k w)⁻¹ ⟨u, hu⟩ ⟨v, hv⟩ else 0
  else 0

noncomputable def effRes {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u v : V) : F :=
  invExt G k w u u + invExt G k w v v - invExt G k w u v - invExt G k w v u

lemma effRes_symm {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u v : V) :
    effRes G k w u v = effRes G k w v u := by
  unfold effRes; ring

lemma effRes_self {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u : V) :
    effRes G k w u u = 0 := by
  unfold effRes; ring

noncomputable def edgeEffRes {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (e : G.edgeSet) : F :=
  Sym2.lift ⟨effRes G k w, effRes_symm G k w⟩ e.1

lemma edgeEffRes_mk {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) {u v : V} (h : G.Adj u v) :
    edgeEffRes G k w ⟨s(u, v), h⟩ = effRes G k w u v :=
  rfl

structure LocalRealEval (F : Type*) [Field F] where
  D : Subring F
  φ : D →+* ℝ
  inv_mem : ∀ {x : D}, φ x ≠ 0 → (x : F)⁻¹ ∈ D

def IsPosReal {F : Type*} [Field F] (E : LocalRealEval F) (x : F) : Prop :=
  ∃ hx : x ∈ E.D, 0 < E.φ ⟨x, hx⟩

noncomputable def psiMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : G.edgeSet → ℝ) : G.edgeSet → ℝ :=
  fun e => treeGrad G x e / treePoly G x

def HasTwoSmoothPreimages {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ x₁ x₂ : G.edgeSet → ℝ,
    x₁ ≠ x₂ ∧
    treePoly G x₁ ≠ 0 ∧
    treePoly G x₂ ≠ 0 ∧
    psiMap G x₁ = psiMap G x₂ ∧
    Function.Injective (fderiv ℝ (psiMap G) x₁) ∧
    Function.Injective (fderiv ℝ (psiMap G) x₂)

end OMA_2402

end DefsSection

section Mod1Section

open scoped BigOperators Matrix Classical
open Equiv Finset SimpleGraph OMA_2402

namespace OMA_2402.Mod1

/-! ### Part 1: Weighted Cauchy-Binet and Kirchhoff Matrix-Tree Theorem -/

private lemma det_tri {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → ℕ) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [(show M.BlockTriangular b from
    fun i j hlt => h i j (fun e => by subst e; exact lt_irrefl _ hlt) hlt.le).det]
  trans ∏ k ∈ univ.image b, ∏ i ∈ univ.filter (b · = k), M i i
  · refine prod_congr rfl fun k _ => ?_
    have hd : M.toSquareBlock b k = Matrix.diagonal (fun i : {x // b x = k} => M i.1 i.1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.toSquareBlock_def]
      · simp [Matrix.toSquareBlock_def, hij,
          h i.1 j.1 (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])]
    rw [hd, Matrix.det_diagonal]
    exact (prod_subtype (univ.filter (b · = k)) (by simp) (fun x => M x x)).symm
  · exact prod_fiberwise_of_maps_to (fun _ _ => mem_image_of_mem b (mem_univ _)) _

private noncomputable def injEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : ∀ s : {s : Finset β // s.card = Fintype.card α}, α ≃ s.1) :
    ({s : Finset β // s.card = Fintype.card α} × Perm α) ≃
      {p : α → β // Function.Injective p} where
  toFun := fun ⟨s, τ⟩ =>
    ⟨fun i => (e s (τ i)).1, Subtype.val_injective.comp ((e s).injective.comp τ.injective)⟩
  invFun := fun ⟨p, hp⟩ =>
    let s : {s : Finset β // s.card = Fintype.card α} :=
      ⟨univ.image p, by rw [card_image_of_injective _ hp, card_univ]⟩
    let f : α → s.1 := fun i => ⟨p i, mem_image_of_mem p (mem_univ i)⟩
    (s, (ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨fun _ _ h => hp (congrArg Subtype.val h), by rw [Fintype.card_coe, s.2]⟩)).trans
        (e s).symm)
  left_inv := fun ⟨s, τ⟩ => by
    have hi : univ.image (fun i => (e s (τ i)).1) = s.1 := by
      ext b; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, h⟩ => h ▸ (e s (τ i)).2, fun hb => ⟨τ.symm ((e s).symm ⟨b, hb⟩), by simp⟩⟩
    have hs : (⟨univ.image (fun i => (e s (τ i)).1), by rw [hi, s.2]⟩ :
        {s : Finset β // s.card = Fintype.card α}) = s :=
      Subtype.ext hi
    refine Prod.ext hs ?_; ext i; apply (e s).injective; apply Subtype.ext
    exact (show ∀ (s₁ s₂ : {s : Finset β // s.card = Fintype.card α}) (_ : s₁ = s₂) (x : s₁.1),
      (e s₂ ((e s₁).symm x)).1 = x.1 by rintro s₁ _ rfl x; simp) _ s hs _
  right_inv := fun ⟨_, _⟩ => by ext i; simp

private lemma cauchy_binet_weighted {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R]
    (A : Matrix α β R) (w : β → R)
    (e : ∀ s : {s : Finset β // s.card = Fintype.card α}, α ≃ s.1) :
    (A * Matrix.diagonal w * Aᵀ).det =
      ∑ s : {s : Finset β // s.card = Fintype.card α},
        (∏ b ∈ s.1, w b) * (A.submatrix id (fun j => (e s j).1)).det ^ 2 := by
  let f : (α → β) → R := fun p =>
    (∏ i, w (p i)) * ∑ σ : Perm α, (Perm.sign σ : R) * ∏ i, (A (σ i) (p i) * A i (p i))
  have h0 : ∀ p, ¬ Function.Injective p → f p = 0 := fun p hp => by
    obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
      unfold Function.Injective at hp; push Not at hp; exact hp
    have hs0 : (∑ σ : Perm α, (Perm.sign σ : R) * ∏ x, (A (σ x) (p x) * A x (p x))) = 0 :=
      sum_involution (fun σ _ => σ * swap i j) (fun σ _ => by
        have hp' : (∏ x, A (σ x) (p x)) = ∏ x, A ((σ * swap i j) x) (p x) :=
          Fintype.prod_equiv (swap i j) _ _ (by simp [apply_swap_eq_self hpij])
        simp [hp', Perm.sign_swap hij, prod_mul_distrib])
        (fun _ _ _ => (not_congr mul_swap_eq_iff).mpr hij)
        (fun _ _ => mem_univ _) (fun σ _ => mul_swap_involutive i j σ)
    simp [f, hs0]
  have h1 : (A * Matrix.diagonal w * Aᵀ).det = ∑ p, f p := by
    have hentry : ∀ i j, (A * Matrix.diagonal w * Aᵀ) i j =
        ∑ b : β, w b * (A i b * A j b) := fun i j => by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      refine sum_congr rfl fun b _ => by ring
    simp only [Matrix.det_apply', hentry, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [f, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_mul_distrib]
    ring
  rw [h1, ← sum_subset (filter_subset (fun p : α → β => Function.Injective p) univ)
      (fun p _ hp => h0 p (by simpa using hp)),
    sum_subtype (p := Function.Injective) (univ.filter _) (by simp) f,
    ← sum_comp (injEquiv e), Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  let M : Matrix α α R := A.submatrix id (fun j => (e s j).1)
  have hwprod : ∀ τ : Perm α, (∏ i : α, w (e s (τ i)).1) = ∏ b ∈ s.1, w b := fun τ => by
    have hcomp : (∏ i : α, w (e s (τ i)).1) = ∏ b : s.1, w b.1 :=
      Fintype.prod_equiv (τ.trans (e s)) _ _ (fun _ => rfl)
    rw [hcomp, prod_coe_sort]
  simp only [f, injEquiv, coe_fn_mk, hwprod]
  rw [← mul_sum]
  congr 1
  trans Mᵀ.det * M.det
  · trans ∑ τ : Perm α, ∑ σ : Perm α,
        ((Perm.sign τ : R) * ∏ i, M i (τ i)) * ((Perm.sign σ : R) * ∏ i, M (σ i) i)
    · refine sum_congr rfl fun τ _ => Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
      have hp : (∏ j, M (σ j) (τ j)) = ∏ j, M ((σ * τ⁻¹) j) j := by
        rw [← prod_comp (τ⁻¹ : α ≃ α)]; simp
      have hs : (Perm.sign τ : R) * (Perm.sign (σ * τ⁻¹) : R) = (Perm.sign σ : R) := by
        rw [mul_comm, ← Int.cast_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
      simp only [Equiv.coe_mulRight, prod_mul_distrib]
      change (Perm.sign σ : R) * ((∏ x, M (σ x) (τ x)) * ∏ x, M x (τ x)) = _
      rw [hp, ← hs]; ring
    · simp only [Matrix.det_apply', Matrix.transpose_apply]; rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  · rw [Matrix.det_transpose, sq]

private lemma card_ne {α : Type*} [Fintype α] [DecidableEq α] (r : α) :
    Fintype.card {u : α // u ≠ r} + 1 = Fintype.card α := by
  have h := Fintype.card_subtype_compl (· = r)
  simp only [Fintype.card_subtype_eq] at h
  have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨r⟩
  change Fintype.card {u : α // ¬ u = r} + 1 = Fintype.card α; omega

private def subG {W F : Type*} (src dst : F → W) (S : Finset F) : SimpleGraph W :=
  fromRel (fun u v => ∃ e ∈ S, src e = u ∧ dst e = v)

private def incM {W F : Type*} [DecidableEq W] (r : W) (src dst : F → W) :
    Matrix {w : W // w ≠ r} F ℤ :=
  fun u e => (if src e = u.1 then 1 else 0) - (if dst e = u.1 then 1 else 0)

private lemma det_inc_sq_of_rk {W F : Type*} [Fintype W] [DecidableEq W]
    (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e) (rk : W → ℕ)
    (e : {w : W // w ≠ r} → F)
    (hs : ∀ v, (src (e v) = v.1 ∧ rk (dst (e v)) < rk v.1) ∨
      (dst (e v) = v.1 ∧ rk (src (e v)) < rk v.1)) :
    ((incM r src dst).submatrix id e).det ^ 2 = 1 := by
  let M := (incM r src dst).submatrix id e
  have htri : M.det = ∏ v, M v v := det_tri M (fun v => rk v.1) fun u v huv hle => by
    simp only [M, Matrix.submatrix_apply, id_eq, incM]
    rcases hs v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [show src (e v) ≠ u.1 from fun h => huv (Subtype.ext (h.symm.trans h1)),
            show dst (e v) ≠ u.1 from fun h => by rw [h] at h2; omega]
    · simp [show dst (e v) ≠ u.1 from fun h => huv (Subtype.ext (h.symm.trans h1)),
            show src (e v) ≠ u.1 from fun h => by rw [h] at h2; omega]
  change M.det ^ 2 = 1; rw [htri, ← prod_pow]; refine prod_eq_one fun v _ => ?_
  simp only [M, Matrix.submatrix_apply, id_eq, incM]; have hlp := hloop (e v)
  rcases hs v with ⟨h1, _⟩ | ⟨h1, _⟩
  · simp [h1, show dst (e v) ≠ v.1 by rw [← h1]; exact hlp.symm]
  · simp [h1, show src (e v) ≠ v.1 by rw [← h1]; exact hlp]

private lemma det_nc {W F : Type*} [Fintype W] [DecidableEq W] (r : W) (src dst : F → W)
    (hloop : ∀ e, src e ≠ dst e)
    (S : Finset F) (e : {w : W // w ≠ r} ≃ S) (hnc : ¬ (subG src dst S).Connected) :
    ((incM r src dst).submatrix id (fun j => (e j).1)).det = 0 := by
  have : Nonempty W := ⟨r⟩
  let M := (incM r src dst).submatrix id (fun j => (e j).1)
  let R := (subG src dst S).Reachable r
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ R u₀ := by
    by_contra h; push Not at h; exact hnc ⟨fun u v => (h u).symm.trans (h v)⟩
  let x : {w : W // w ≠ r} → ℤ := fun u => if ¬ R u.1 then 1 else 0
  have hxM : x ᵥ* M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq, incM, x]
    let f := (e j).1
    have ha : (subG src dst S).Adj (src f) (dst f) := by
      rw [subG, fromRel_adj]; exact ⟨hloop f, Or.inl ⟨f, (e j).2, rfl, rfl⟩⟩
    have hi : R (src f) ↔ R (dst f) :=
      ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
    have ht : ∀ w : W,
        (∑ u : {w // w ≠ r}, (if ¬ R u.1 then (1 : ℤ) else 0) * (if w = u.1 then 1 else 0)) =
          if ¬ R w then 1 else 0 := fun w => by
      by_cases hw : w = r
      · subst hw; rw [sum_eq_zero (fun u _ => by simp [u.2.symm])]; simp [R]
      · rw [sum_eq_single ⟨w, hw⟩]
        · simp
        · intro u _ hu; simp [show w ≠ u.1 from fun h => hu (Subtype.ext h.symm)]
        · intro h; exact absurd (mem_univ _) h
    simp_rw [mul_sub]; rw [sum_sub_distrib, ht (src f), ht (dst f)]; simp [hi]
  have h0 : x ᵥ* (M * M.adjugate) = 0 := by rw [← Matrix.vecMul_vecMul, hxM, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h0
  simpa [x, hu₀] using congr_fun h0 ⟨u₀, fun h => hu₀ (by rw [h])⟩

private lemma unique_par {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    (r u p₁ p₂ : W)
    (ha₁ : T.Adj u p₁) (hl₁ : T.dist r p₁ < T.dist r u)
    (ha₂ : T.Adj u p₂) (hl₂ : T.dist r p₂ < T.dist r u) : p₁ = p₂ := by
  obtain ⟨q₁, hq₁, len₁⟩ := hT.connected.exists_path_of_dist p₁ r
  obtain ⟨q₂, hq₂, len₂⟩ := hT.connected.exists_path_of_dist p₂ r
  have hns : ∀ {p} (q : T.Walk p r), q.length = T.dist p r →
      T.dist r p < T.dist r u → u ∉ q.support := fun q hl hlt hm => by
    have d1 := T.dist_le (q.dropUntil u hm)
    have d2 := q.length_dropUntil_le_length hm
    rw [SimpleGraph.dist_comm] at d1 hl; omega
  have hp₁ : (Walk.cons ha₁ q₁).IsPath := hq₁.cons (hns q₁ len₁ hl₁)
  have hp₂ : (Walk.cons ha₂ q₂).IsPath := hq₂.cons (hns q₂ len₂ hl₂)
  simpa using congrArg Walk.snd ((hT.existsUnique_path u r).unique hp₁ hp₂)

private lemma det_tr {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (hsim : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂)
    (S : Finset F) (e : {w : W // w ≠ r} ≃ S) (hT : (subG src dst S).IsTree) :
    ((incM r src dst).submatrix id (fun j => (e j).1)).det ^ 2 = 1 := by
  let T := subG src dst S; change T.IsTree at hT
  have ha : ∀ f : S, T.Adj (src f.1) (dst f.1) := fun f => by
    show (subG src dst S).Adj _ _
    rw [subG, fromRel_adj]; exact ⟨hloop f.1, Or.inl ⟨f.1, f.2, rfl, rfl⟩⟩
  let ch : S → {w : W // w ≠ r} := fun f =>
    if h : T.dist r (src f.1) < T.dist r (dst f.1) then
      ⟨dst f.1, fun e => by rw [e, SimpleGraph.dist_self] at h; omega⟩
    else
      ⟨src f.1, fun e => by
        have := hT.dist_ne_of_adj r (ha f); rw [e, SimpleGraph.dist_self] at h this; omega⟩
  let par : S → W := fun f => if T.dist r (src f.1) < T.dist r (dst f.1) then src f.1 else dst f.1
  have hsp : ∀ f : S, s(src f.1, dst f.1) = s(par f, (ch f).1) ∧
      T.Adj (ch f).1 (par f) ∧ T.dist r (par f) < T.dist r (ch f).1 := fun f => by
    by_cases h : T.dist r (src f.1) < T.dist r (dst f.1)
    · exact ⟨by simp [par, ch, h], by simp [par, ch, h, (ha f).symm], by simp [par, ch, h]⟩
    · have := hT.dist_ne_of_adj r (ha f)
      exact ⟨by simp [par, ch, h, Sym2.eq_swap], by simp [par, ch, h, ha f],
        by simp [par, ch, h]; omega⟩
  have hci : Function.Injective ch := fun f₁ f₂ heq => by
    have hv : (ch f₁).1 = (ch f₂).1 := congrArg Subtype.val heq
    have ⟨s1, a1, d1⟩ := hsp f₁; have ⟨s2, a2, d2⟩ := hsp f₂
    exact Subtype.ext (hsim f₁.1 f₂.1
      (by rw [s1, s2, unique_par hT r _ _ _ a1 d1 (hv ▸ a2) (hv ▸ d2), hv]))
  let et : {w : W // w ≠ r} ≃ S :=
    (ofBijective ch ((Fintype.bijective_iff_injective_and_card ch).2
      ⟨hci, (Fintype.card_congr e).symm⟩)).symm
  have hsq : ((incM r src dst).submatrix id (fun v => (et v).1)).det ^ 2 = 1 :=
    det_inc_sq_of_rk r src dst hloop (T.dist r) (fun v => (et v).1) fun v => by
      have hv : (ch (et v)).1 = v.1 :=
        congrArg Subtype.val ((ofBijective ch _).apply_symm_apply v)
      have ⟨hs, _, hd⟩ := hsp (et v); rw [hv] at hs hd
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inr ⟨h2, h1 ▸ hd⟩, Or.inl ⟨h1, h2 ▸ hd⟩]
  rw [show (incM r src dst).submatrix id (fun j => (e j).1) =
      ((incM r src dst).submatrix id (fun v => (et v).1)).submatrix id (e.trans et.symm)
        from by ext u j; simp,
    ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  rcases Int.units_eq_one_or (Perm.sign (e.trans et.symm)) with h | h <;> simp [h, hsq]

private lemma card_es {W F : Type*} (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (hsim : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂) (S : Finset F) :
    Nat.card (subG src dst S).edgeSet = S.card := by
  let g : S → (subG src dst S).edgeSet := fun f =>
    ⟨s(src f.1, dst f.1), by
      rw [mem_edgeSet, subG, fromRel_adj]; exact ⟨hloop f.1, Or.inl ⟨f.1, f.2, rfl, rfl⟩⟩⟩
  have hbij : Function.Bijective g :=
    ⟨fun _ _ h => Subtype.ext (hsim _ _ (congrArg Subtype.val h)), by
      rintro ⟨e, he⟩; induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet, subG, fromRel_adj] at he
        rcases he.2 with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        exacts [⟨⟨f, hf⟩, rfl⟩, ⟨⟨f, hf⟩, Subtype.ext Sym2.eq_swap⟩]⟩
  rw [← Nat.card_congr (ofBijective g hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

private noncomputable def edgeSrc {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.1

private noncomputable def edgeDst {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.2

private lemma edge_mk_src_dst {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    s(edgeSrc e, edgeDst e) = e.1 :=
  e.1.out_eq

private lemma edge_adj_src_dst {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj (edgeSrc e) (edgeDst e) := by
  have h : e.1 ∈ G.edgeSet := e.2
  rw [← edge_mk_src_dst e] at h
  exact h

private lemma edge_src_ne_dst {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    edgeSrc e ≠ edgeDst e :=
  G.ne_of_adj (edge_adj_src_dst e)

private lemma edge_sim {V : Type*} {G : SimpleGraph V} (e₁ e₂ : G.edgeSet)
    (h : s(edgeSrc e₁, edgeDst e₁) = s(edgeSrc e₂, edgeDst e₂)) : e₁ = e₂ := by
  apply Subtype.ext
  rw [← edge_mk_src_dst e₁, ← edge_mk_src_dst e₂, h]

private noncomputable def incMR {V R : Type*} [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (k : V) : Matrix {u : V // u ≠ k} G.edgeSet R :=
  (incM k (edgeSrc (G := G)) (edgeDst (G := G))).map (Int.cast : ℤ → R)

private lemma incMR_apply {V R : Type*} [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (k : V) (u : {u : V // u ≠ k}) (e : G.edgeSet) :
    incMR (R := R) G k u e =
      (if edgeSrc e = u.1 then (1 : R) else 0) - (if edgeDst e = u.1 then (1 : R) else 0) := by
  simp only [incMR, Matrix.map_apply, incM, Int.cast_sub]
  split_ifs <;> simp

private lemma reducedLaplacian_eq_incMR_mul_diag_mul_transpose
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → R) :
    reducedLaplacian G k w =
      incMR (R := R) G k * Matrix.diagonal w * (incMR (R := R) G k)ᵀ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [reducedLaplacian, Matrix.submatrix_apply, laplacian, Matrix.of_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hterm : ∀ e : G.edgeSet,
        incMR (R := R) G k u e * w e * incMR (R := R) G k u e =
          if u.1 ∈ e.1 then w e else 0 := fun e => by
      have hne : edgeSrc e ≠ edgeDst e := edge_src_ne_dst e
      have hmem : u.1 ∈ e.1 ↔ edgeSrc e = u.1 ∨ edgeDst e = u.1 := by
        rw [← edge_mk_src_dst e, Sym2.mem_iff]; tauto
      rw [incMR_apply]
      simp only [hmem]
      by_cases h1 : edgeSrc e = u.1
      · have h2 : edgeDst e ≠ u.1 := fun h => hne (h1.trans h.symm)
        simp [h1, h2]
      · by_cases h2 : edgeDst e = u.1
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hterm]
    have hL : (∑ z : V, edgeWeight G w u.1 z) =
        ∑ z : {z : V // G.Adj u.1 z}, w ⟨s(u.1, z.1), z.2⟩ := by
      rw [show (∑ z : V, edgeWeight G w u.1 z) =
          ∑ z ∈ univ.filter (G.Adj u.1), edgeWeight G w u.1 z by
        rw [sum_filter]
        refine sum_congr rfl fun z _ => ?_
        unfold edgeWeight; split_ifs <;> rfl]
      rw [sum_subtype (p := G.Adj u.1) (univ.filter (G.Adj u.1)) (by simp)]
      refine sum_congr rfl fun z _ => ?_
      simp [edgeWeight, z.2]
    have hR : (∑ e : G.edgeSet, if u.1 ∈ e.1 then w e else 0) =
        ∑ e : {e : G.edgeSet // u.1 ∈ e.1}, w e.1 := by
      rw [← sum_filter,
        sum_subtype (p := fun e : G.edgeSet => u.1 ∈ e.1) (univ.filter _) (by simp)]
    rw [hL, hR]
    let f : {z : V // G.Adj u.1 z} → {e : G.edgeSet // u.1 ∈ e.1} := fun z =>
      ⟨⟨s(u.1, z.1), z.2⟩, Sym2.mem_mk_left u.1 z.1⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
        have hs : s(u.1, z₁) = s(u.1, z₂) := congrArg (fun x => x.1.1) heq
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1 (G.ne_of_adj hz₂)
      · rintro ⟨e, he⟩
        have hmem : u.1 ∈ s(edgeSrc e, edgeDst e) := by rwa [edge_mk_src_dst e]
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · refine ⟨⟨edgeDst e, h1 ▸ edge_adj_src_dst e⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          dsimp [f]; rw [h1, edge_mk_src_dst e]
        · refine ⟨⟨edgeSrc e, h2 ▸ (edge_adj_src_dst e).symm⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          dsimp [f]; rw [h2, Sym2.eq_swap, edge_mk_src_dst e]
    exact Fintype.sum_equiv (ofBijective f hbij) _ _ (fun _ => rfl)
  · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    simp only [huv', ↓reduceIte]
    have hterm : ∀ e : G.edgeSet,
        incMR (R := R) G k u e * w e * incMR (R := R) G k v e =
          if e.1 = s(u.1, v.1) then -w e else 0 := fun e => by
      have hne : edgeSrc e ≠ edgeDst e := edge_src_ne_dst e
      have heq : e.1 = s(u.1, v.1) ↔
          (edgeSrc e = u.1 ∧ edgeDst e = v.1) ∨ (edgeSrc e = v.1 ∧ edgeDst e = u.1) := by
        rw [← edge_mk_src_dst e, Sym2.eq_iff]
      rw [incMR_apply, incMR_apply]
      simp only [heq]
      by_cases hsu : edgeSrc e = u.1
      · have hdu : edgeDst e ≠ u.1 := fun h => hne (hsu.trans h.symm)
        by_cases hdv : edgeDst e = v.1
        · simp [hsu, hdv, huv', huv'.symm]
        · simp [hsu, hdu, hdv, huv']
      · by_cases hdu : edgeDst e = u.1
        · by_cases hsv : edgeSrc e = v.1
          · simp [hdu, hsv, huv', huv'.symm]
          · simp [hsu, hdu, hsv, huv']
        · simp [hsu, hdu]
    simp_rw [hterm]
    by_cases hadj : G.Adj u.1 v.1
    · rw [sum_eq_single (⟨s(u.1, v.1), hadj⟩ : G.edgeSet)]
      · simp [edgeWeight, hadj]
      · intro e _ he
        have : e.1 ≠ s(u.1, v.1) := fun h => he (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · rw [sum_eq_zero]
      · simp [edgeWeight, hadj]
      · intro e _
        have : e.1 ≠ s(u.1, v.1) := fun h => hadj (by simpa [h] using e.2)
        simp [this]

theorem kirchhoff_matrix_tree {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → R) :
    treePoly G w = (reducedLaplacian G k w).det := by
  rw [reducedLaplacian_eq_incMR_mul_diag_mul_transpose]
  have hcV := card_ne k
  set m := Fintype.card {u : V // u ≠ k}
  let eOf : ∀ s : {s : Finset G.edgeSet // s.card = m}, {u : V // u ≠ k} ≃ s.1 :=
    fun s => Classical.choice (Fintype.card_eq.mp (by rw [Fintype.card_coe, s.2]))
  rw [cauchy_binet_weighted (incMR (R := R) G k) w eOf]
  let H := subG (edgeSrc (G := G)) (edgeDst (G := G))
  have hdet_sq : ∀ s : {s : Finset G.edgeSet // s.card = m},
      ((incMR (R := R) G k).submatrix id (fun j => (eOf s j).1)).det ^ 2 =
        if (H s.1).IsTree then (1 : R) else 0 := fun s => by
    have hmap : (incMR (R := R) G k).submatrix id (fun j => (eOf s j).1) =
        (Int.castRingHom R).mapMatrix
          ((incM k (edgeSrc (G := G)) (edgeDst (G := G))).submatrix id (fun j => (eOf s j).1)) := by
      ext u j; simp [incMR]
    rw [hmap, ← RingHom.map_det, ← map_pow]
    have hZ : ((incM k (edgeSrc (G := G)) (edgeDst (G := G))).submatrix id
        (fun j => (eOf s j).1)).det ^ 2 = if (H s.1).IsTree then (1 : ℤ) else 0 := by
      by_cases hc : (H s.1).Connected
      · have hT : (H s.1).IsTree := by
          rw [isTree_iff_connected_and_card, card_es _ _ edge_src_ne_dst edge_sim, s.2,
            Nat.card_eq_fintype_card]
          exact ⟨hc, hcV⟩
        simp [hT, det_tr k _ _ edge_src_ne_dst edge_sim s.1 (eOf s) hT]
      · simp [show ¬ (H s.1).IsTree from fun h => hc h.connected,
          det_nc k _ _ edge_src_ne_dst s.1 (eOf s) hc]
    rw [hZ]
    split_ifs <;> simp
  have hsum_eq :
      (∑ s : {s : Finset G.edgeSet // s.card = m},
        (∏ e ∈ s.1, w e) * ((incMR (R := R) G k).submatrix id (fun j => (eOf s j).1)).det ^ 2) =
      ∑ s : {s : {s : Finset G.edgeSet // s.card = m} // (H s.1).IsTree},
        ∏ e ∈ s.1.1, w e := by
    have h1 : ∀ s : {s : Finset G.edgeSet // s.card = m},
        (∏ e ∈ s.1, w e) * ((incMR (R := R) G k).submatrix id (fun j => (eOf s j).1)).det ^ 2 =
          if (H s.1).IsTree then ∏ e ∈ s.1, w e else 0 := fun s => by
      rw [hdet_sq s]; split_ifs <;> simp
    simp_rw [h1]
    rw [← sum_filter,
      sum_subtype (p := fun s : {s : Finset G.edgeSet // s.card = m} => (H s.1).IsTree)
        (univ.filter _) (by simp)]
  rw [hsum_eq]
  have hmem_H : ∀ (s : Finset G.edgeSet) (e : G.edgeSet),
      e ∈ s ↔ (H s).Adj (edgeSrc e) (edgeDst e) := fun s e => by
    show e ∈ s ↔ (subG edgeSrc edgeDst s).Adj _ _
    rw [subG, fromRel_adj]
    refine ⟨fun he => ⟨edge_src_ne_dst e, Or.inl ⟨e, he, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩
    · exact edge_sim f e (by rw [h1, h2]) ▸ hf
    · exact edge_sim f e (by rw [h1, h2, Sym2.eq_swap]) ▸ hf
  have hle_G : ∀ s : Finset G.edgeSet, H s ≤ G := fun s u v hadj => by
    show G.Adj u v
    dsimp only [H] at hadj
    rw [subG, fromRel_adj] at hadj
    rcases hadj.2 with ⟨e, _, rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩
    · exact edge_adj_src_dst e
    · exact (edge_adj_src_dst e).symm
  let toT : {s : {s : Finset G.edgeSet // s.card = m} // (H s.1).IsTree} →
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := fun s =>
    ⟨H s.1.1, ⟨hle_G s.1.1, s.2⟩⟩
  have hbij : Function.Bijective toT := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s₁, _⟩, _⟩ ⟨⟨s₂, _⟩, _⟩ heq
      have hG : H s₁ = H s₂ := congrArg Subtype.val heq
      apply Subtype.ext; apply Subtype.ext; ext e
      rw [hmem_H s₁ e, hmem_H s₂ e, hG]
    · rintro ⟨T, hle, hTt⟩
      let s : Finset G.edgeSet := univ.filter (fun e => T.Adj (edgeSrc e) (edgeDst e))
      have hsub : H s = T := by
        ext u v
        show (subG edgeSrc edgeDst s).Adj u v ↔ T.Adj u v
        rw [subG, fromRel_adj]
        constructor
        · rintro ⟨_, ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩
          · exact (mem_filter.mp he).2
          · exact (mem_filter.mp he).2.symm
        · intro hTuv
          have hGuv : G.Adj u v := hle hTuv
          let e : G.edgeSet := ⟨s(u, v), hGuv⟩
          refine ⟨G.ne_of_adj hGuv, ?_⟩
          have hmk : s(edgeSrc e, edgeDst e) = s(u, v) := edge_mk_src_dst e
          rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨e, mem_filter.mpr ⟨mem_univ _, by rw [h1, h2]; exact hTuv⟩, h1, h2⟩
          · exact Or.inr ⟨e, mem_filter.mpr ⟨mem_univ _, by rw [h1, h2]; exact hTuv.symm⟩, h1, h2⟩
      have hsc : s.card = m := by
        have h1 := (isTree_iff_connected_and_card.mp hTt).2
        rw [← hsub, card_es _ _ edge_src_ne_dst edge_sim, Nat.card_eq_fintype_card, ← hcV] at h1
        omega
      exact ⟨⟨⟨s, hsc⟩, hsub.symm ▸ hTt⟩, Subtype.ext hsub⟩
  have hpoly : treePoly G w =
      ∑ T ∈ (univ : Finset (SimpleGraph V)).filter (fun T => T ≤ G ∧ T.IsTree),
        ∏ e ∈ (univ : Finset G.edgeSet).filter (fun e => e.val ∈ T.edgeSet), w e := by
    unfold treePoly
    refine sum_congr (by ext T; simp) fun T _ => prod_congr (by ext e; simp) fun _ _ => rfl
  rw [hpoly, sum_subtype (p := fun T : SimpleGraph V => T ≤ G ∧ T.IsTree) (univ.filter _) (by simp)]
  symm
  refine Fintype.sum_equiv (ofBijective toT hbij) _ _ fun s => ?_
  refine prod_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, mem_univ, true_and, toT]
  rw [hmem_H s.1.1 e, ← edge_mk_src_dst e, mem_edgeSet]
  rfl

/-! ### Part 2: Tree Gradient and Effective Resistance via Matrix Determinant Lemma -/

private lemma dotProduct_indicator_invExt {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (y z : V) :
    dotProduct (fun x : {x : V // x ≠ k} => if x.1 = y then (1 : F) else 0)
      ((reducedLaplacian G k w)⁻¹.mulVec
        (fun t : {t : V // t ≠ k} => if t.1 = z then (1 : F) else 0)) =
      invExt G k w y z := by
  simp only [dotProduct, Matrix.mulVec]
  by_cases hy : y ≠ k
  · rw [sum_eq_single (⟨y, hy⟩ : {x : V // x ≠ k})]
    · simp only [↓reduceIte, one_mul]
      by_cases hz : z ≠ k
      · rw [sum_eq_single (⟨z, hz⟩ : {t : V // t ≠ k})]
        · simp only [↓reduceIte, mul_one, invExt, dif_pos hy, dif_pos hz]
          convert rfl
        · intro t _ ht
          have : t.1 ≠ z := fun h => ht (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      · rw [sum_eq_zero]
        · simp [invExt, hy, hz]
        · intro t _
          have : t.1 ≠ z := fun h => hz (h ▸ t.2)
          simp [this]
    · intro x _ hx
      have : x.1 ≠ y := fun h => hx (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_zero]
    · simp [invExt, hy]
    · intro x _
      have : x.1 ≠ y := fun h => hy (h ▸ x.2)
      simp [this]

private lemma effRes_eq_dotProduct_inv {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u v : V) :
    let b : {x : V // x ≠ k} → F :=
      fun x => (if x.1 = u then 1 else 0) - (if x.1 = v then 1 else 0)
    effRes G k w u v = dotProduct b ((reducedLaplacian G k w)⁻¹.mulVec b) := by
  intro b
  let δu : {x : V // x ≠ k} → F := fun x => if x.1 = u then 1 else 0
  let δv : {x : V // x ≠ k} → F := fun x => if x.1 = v then 1 else 0
  have hb : b = δu - δv := rfl
  rw [hb, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_indicator_invExt, dotProduct_indicator_invExt,
    dotProduct_indicator_invExt, dotProduct_indicator_invExt]
  unfold effRes
  ring

private lemma treePoly_update_sub {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (e : G.edgeSet) :
    treePoly G (Function.update w e (w e + 1)) - treePoly G w = treeGrad G w e := by
  have hpoly : ∀ w₀ : G.edgeSet → R, treePoly G w₀ =
      ∑ T ∈ (univ : Finset (SimpleGraph V)).filter (fun T => T ≤ G ∧ T.IsTree),
        ∏ a ∈ (univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet), w₀ a := fun w₀ => by
    unfold treePoly
    refine sum_congr (by ext T; simp) fun T _ => prod_congr (by ext a; simp) fun _ _ => rfl
  have hgrad : treeGrad G w e =
      ∑ T ∈ (univ : Finset (SimpleGraph V)).filter (fun T => T ≤ G ∧ T.IsTree ∧ e.val ∈ T.edgeSet),
        ∏ a ∈ (univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet ∧ a ≠ e), w a := by
    unfold treeGrad
    refine sum_congr (by ext T; simp) fun T _ => prod_congr (by ext a; simp) fun _ _ => rfl
  rw [hpoly, hpoly, hgrad, ← sum_sub_distrib]
  have hterm : ∀ T : SimpleGraph V,
      (∏ a ∈ univ.filter (fun a : G.edgeSet => a.val ∈ T.edgeSet),
          Function.update w e (w e + 1) a) -
        (∏ a ∈ univ.filter (fun a : G.edgeSet => a.val ∈ T.edgeSet), w a) =
        if e.val ∈ T.edgeSet then
          ∏ a ∈ univ.filter (fun a : G.edgeSet => a.val ∈ T.edgeSet ∧ a ≠ e), w a
        else 0 := fun T => by
    let s : Finset G.edgeSet := univ.filter (fun a : G.edgeSet => a.val ∈ T.edgeSet)
    by_cases he : e.val ∈ T.edgeSet
    · have hes : e ∈ s := mem_filter.mpr ⟨mem_univ _, he⟩
      have herase : s.erase e =
          univ.filter (fun a : G.edgeSet => a.val ∈ T.edgeSet ∧ a ≠ e) := by
        ext a; simp only [s, mem_erase, mem_filter, mem_univ, true_and]; tauto
      have hp1 : (∏ a ∈ s, Function.update w e (w e + 1) a) =
          (w e + 1) * ∏ a ∈ s.erase e, w a := by
        rw [← mul_prod_erase s _ hes, Function.update_self]
        congr 1
        refine prod_congr rfl fun a ha => ?_
        exact Function.update_of_ne (mem_erase.mp ha).1 _ _
      have hp2 : (∏ a ∈ s, w a) = w e * ∏ a ∈ s.erase e, w a :=
        (mul_prod_erase s w hes).symm
      rw [if_pos he, ← herase]
      change (∏ a ∈ s, Function.update w e (w e + 1) a) - (∏ a ∈ s, w a) = _
      rw [hp1, hp2]
      ring
    · rw [if_neg he]
      have hpeq : (∏ a ∈ s, Function.update w e (w e + 1) a) = ∏ a ∈ s, w a := by
        refine prod_congr rfl fun a ha => ?_
        have hne : a ≠ e := fun h => he (h ▸ (mem_filter.mp ha).2)
        exact Function.update_of_ne hne _ _
      exact sub_eq_zero.mpr hpeq
  have hsum := sum_congr rfl (fun T (_ : T ∈ univ.filter (fun T : SimpleGraph V =>
      T ≤ G ∧ T.IsTree)) => hterm T)
  rw [hsum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter, mem_univ, true_and, and_assoc]

private lemma det_add_rankOne {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (M : Matrix ι ι F) (hdet : M.det ≠ 0) (b : ι → F) :
    let U : Matrix ι (Fin 1) F := Matrix.of (fun x _ => b x)
    let V : Matrix (Fin 1) ι F := Matrix.of (fun _ y => b y)
    (M + U * V).det = M.det * (1 + dotProduct b (M⁻¹.mulVec b)) := by
  intro U V
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hfac : M + U * V = M * (1 + (M⁻¹ * U) * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hu, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  congr 1

theorem treeGrad_eq_det_mul_edgeEffRes {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (e : G.edgeSet)
    (hdet : (reducedLaplacian G k w).det ≠ 0) :
    treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e := by
  rcases e with ⟨e1, he1⟩
  induction e1 using Sym2.ind with
  | _ u v =>
    let e : G.edgeSet := ⟨s(u, v), he1⟩
    let w' : G.edgeSet → F := Function.update w e (w e + 1)
    let b : {x : V // x ≠ k} → F :=
      fun x => (if x.1 = u then 1 else 0) - (if x.1 = v then 1 else 0)
    let U : Matrix {x : V // x ≠ k} (Fin 1) F := Matrix.of (fun x _ => b x)
    let Vmat : Matrix (Fin 1) {x : V // x ≠ k} F := Matrix.of (fun _ y => b y)
    have hM' : reducedLaplacian G k w' = reducedLaplacian G k w + U * Vmat := by
      rw [reducedLaplacian_eq_incMR_mul_diag_mul_transpose,
        reducedLaplacian_eq_incMR_mul_diag_mul_transpose]
      ext x y
      simp only [Matrix.add_apply]
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, Vmat, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
      have hdiff : ∀ a : G.edgeSet,
          incMR (R := F) G k x a * w' a * incMR (R := F) G k y a =
            incMR (R := F) G k x a * w a * incMR (R := F) G k y a +
              if a = e then incMR (R := F) G k x e * incMR (R := F) G k y e else 0 := fun a => by
        by_cases ha : a = e
        · subst ha; simp only [w', Function.update_self, ↓reduceIte]; ring
        · simp only [w', Function.update_of_ne ha, ha, ↓reduceIte, add_zero]
      simp_rw [hdiff]
      rw [sum_add_distrib, sum_ite_eq' univ e]
      simp only [mem_univ, ↓reduceIte]
      congr 1
      have hmk : s(edgeSrc e, edgeDst e) = s(u, v) := edge_mk_src_dst e
      rw [incMR_apply, incMR_apply]
      rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, b]
        have hxu : (u = x.1) ↔ (x.1 = u) := eq_comm
        have hxv : (v = x.1) ↔ (x.1 = v) := eq_comm
        have hyu : (u = y.1) ↔ (y.1 = u) := eq_comm
        have hyv : (v = y.1) ↔ (y.1 = v) := eq_comm
        simp only [hxu, hxv, hyu, hyv]
      · simp only [h1, h2, b]
        have hxu : (u = x.1) ↔ (x.1 = u) := eq_comm
        have hxv : (v = x.1) ↔ (x.1 = v) := eq_comm
        have hyu : (u = y.1) ↔ (y.1 = u) := eq_comm
        have hyv : (v = y.1) ↔ (y.1 = v) := eq_comm
        simp only [hxu, hxv, hyu, hyv]
        ring
    have hgrad : treeGrad G w e = (reducedLaplacian G k w').det - (reducedLaplacian G k w).det := by
      rw [← kirchhoff_matrix_tree G k w', ← kirchhoff_matrix_tree G k w, treePoly_update_sub]
    rw [hgrad, hM', det_add_rankOne (reducedLaplacian G k w) hdet b,
      edgeEffRes_mk G k w he1, effRes_eq_dotProduct_inv G k w u v]
    ring

/-! ### Part 3: Real Positive Definiteness and Invertibility of Principal Submatrices -/

theorem reducedLaplacian_posDef_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (k : V) (w : G.edgeSet → ℝ)
    (hw : ∀ e, 0 < w e) (v : {u : V // u ≠ k} → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((reducedLaplacian G k w).mulVec v) := by
  let vExt : V → ℝ := fun u => if h : u ≠ k then v ⟨u, h⟩ else 0
  have hquad : dotProduct v ((reducedLaplacian G k w).mulVec v) =
      ∑ e : G.edgeSet, w e * (vExt (edgeSrc e) - vExt (edgeDst e)) ^ 2 := by
    rw [reducedLaplacian_eq_incMR_mul_diag_mul_transpose]
    have hAt : ∀ e : G.edgeSet,
        ((incMR (R := ℝ) G k)ᵀ.mulVec v) e = vExt (edgeSrc e) - vExt (edgeDst e) := fun e => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incMR_apply]
      simp_rw [sub_mul]
      rw [sum_sub_distrib]
      have hterm : ∀ z : V,
          (∑ u : {u : V // u ≠ k}, (if z = u.1 then (1 : ℝ) else 0) * v u) = vExt z := fun z => by
        by_cases hz : z ≠ k
        · rw [sum_eq_single (⟨z, hz⟩ : {u : V // u ≠ k})]
          · simp [vExt, hz]
          · intro u _ hu
            have : z ≠ u.1 := fun h => hu (Subtype.ext h.symm)
            simp [this]
          · intro h; exact absurd (mem_univ _) h
        · rw [sum_eq_zero]
          · simp [vExt, hz]
          · intro u _
            have : z ≠ u.1 := fun h => hz (h ▸ u.2)
            simp [this]
      rw [hterm (edgeSrc e), hterm (edgeDst e)]
    have hvm : v ᵥ* incMR (R := ℝ) G k = (incMR (R := ℝ) G k)ᵀ *ᵥ v := by
      ext e; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hvm, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, hAt]
    refine sum_congr rfl fun e _ => by ring
  rw [hquad]
  have hnonneg : ∀ e ∈ (univ : Finset G.edgeSet),
      0 ≤ w e * (vExt (edgeSrc e) - vExt (edgeDst e)) ^ 2 := fun e _ =>
    mul_nonneg (hw e).le (sq_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ e : G.edgeSet, w e * (vExt (edgeSrc e) - vExt (edgeDst e)) ^ 2 :=
    sum_nonneg hnonneg
  rcases lt_or_eq_of_le hsum_nonneg with hpos | hzero
  · exact hpos
  · exfalso
    have heach : ∀ e : G.edgeSet, w e * (vExt (edgeSrc e) - vExt (edgeDst e)) ^ 2 = 0 := fun e =>
      (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm e (mem_univ e)
    have hadj_eq : ∀ {a b : V}, G.Adj a b → vExt a = vExt b := fun {a b} hab => by
      let e : G.edgeSet := ⟨s(a, b), hab⟩
      have h0 : (vExt (edgeSrc e) - vExt (edgeDst e)) ^ 2 = 0 :=
        (mul_eq_zero.mp (heach e)).resolve_left (hw e).ne'
      have hsd : vExt (edgeSrc e) = vExt (edgeDst e) := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hmk : s(edgeSrc e, edgeDst e) = s(a, b) := edge_mk_src_dst e
      rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hsd
      · rw [← h1, ← h2]; exact hsd.symm
    have hwalk_eq : ∀ {a b : V}, G.Walk a b → vExt a = vExt b := fun p => by
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hadj_eq hab).trans ih
    apply hv
    funext u
    obtain ⟨p⟩ := hG u.1 k
    have hu0 : vExt u.1 = vExt k := hwalk_eq p
    simpa [vExt, u.2] using hu0

theorem posDef_symm_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hsym : Mᵀ = M)
    (hpd : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v)) :
    M.det ≠ 0 := by
  have _ := hsym
  intro hdet
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  have hpos := hpd v hv
  rw [hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem posDef_symm_inv_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hsym : Mᵀ = M)
    (hpd : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v)) :
    (M⁻¹)ᵀ = M⁻¹ ∧ ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M⁻¹.mulVec v) := by
  have hdet : M.det ≠ 0 := posDef_symm_det_ne_zero M hsym hpd
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨by rw [Matrix.transpose_nonsing_inv, hsym], fun v hv => ?_⟩
  let u : ι → ℝ := M⁻¹.mulVec v
  have hMu : M.mulVec u = v := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  have hu0 : u ≠ 0 := fun h => hv (by rw [← hMu, h, Matrix.mulVec_zero])
  have hdot : dotProduct v (M⁻¹.mulVec v) = dotProduct u (M.mulVec u) := by
    change dotProduct v u = dotProduct u (M.mulVec u)
    rw [← hMu, dotProduct_comm]
  rw [hdot]
  exact hpd u hu0

private lemma posDef_symm_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hsym : Mᵀ = M)
    (hpd : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v))
    (P : ι → Prop) :
    (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val)ᵀ =
      M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val ∧
    ∀ v : {x // P x} → ℝ, v ≠ 0 →
      0 < dotProduct v ((M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val).mulVec v) := by
  refine ⟨by rw [Matrix.transpose_submatrix, hsym], fun v hv => ?_⟩
  let vExt : ι → ℝ := fun i => if h : P i then v ⟨i, h⟩ else 0
  have hvExt : vExt ≠ 0 := by
    intro h0
    apply hv
    funext x
    have hx := congr_fun h0 x.1
    simpa [vExt, x.2] using hx
  have hdot : dotProduct v
      ((M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val).mulVec v) =
      dotProduct vExt (M.mulVec vExt) := by
    have hinner : ∀ i : ι,
        (M.mulVec vExt) i = ∑ j : {x // P x}, M i j.1 * v j := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      rw [show (∑ j : ι, M i j * vExt j) =
          ∑ j ∈ univ.filter P, M i j * vExt j by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : P j <;> simp [vExt, hj]]
      rw [sum_subtype (p := P) (univ.filter P) (by simp)]
      refine sum_congr rfl fun j _ => by simp [vExt, j.2]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    symm
    rw [show (∑ i : ι, vExt i * ∑ j : ι, M i j * vExt j) =
        ∑ i ∈ univ.filter P, vExt i * ∑ j : ι, M i j * vExt j by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : P i <;> simp [vExt, hi]]
    rw [sum_subtype (p := P) (univ.filter P) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    simp only [vExt, i.2, ↓reduceDIte]
    congr 1
    exact hinner i.1
  rw [hdot]
  exact hpd vExt hvExt

private lemma real_posDef_inv_submatrix_general {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.Connected) (k : V) (w : H.edgeSet → ℝ) (hw : ∀ e, 0 < w e)
    (P : {u : V // u ≠ k} → Prop) :
    (reducedLaplacian H k w).det ≠ 0 ∧
    (((reducedLaplacian H k w)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0 := by
  have hsym := reducedLaplacian_symm H k w
  have hpd := reducedLaplacian_posDef_real H hH k w hw
  have hinv := posDef_symm_inv_posDef _ hsym hpd
  have hsub := posDef_symm_submatrix _ hinv.1 hinv.2 P
  exact ⟨posDef_symm_det_ne_zero _ hsym hpd, posDef_symm_det_ne_zero _ hsub.1 hsub.2⟩

theorem real_posDef_inv_submatrix {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.Connected) (k : V) (P : {u : V // u ≠ k} → Prop) :
    (reducedLaplacian H k (fun _ => (1 : ℝ))).det ≠ 0 ∧
    (((reducedLaplacian H k (fun _ => (1 : ℝ)))⁻¹).submatrix
      (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0 :=
  real_posDef_inv_submatrix_general H hH k (fun _ => 1) (fun _ => one_pos) P

/-! ### Part 4: LocalRealEval Specialization and ChartField Instantiation -/

private noncomputable def chartEvalC {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :
    MvPolynomial {e : G.edgeSet // e ≠ base} ℂ →+* ℂ :=
  MvPolynomial.eval (fun _ => (1 : ℂ))

private def ChartHasRealVal {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    (z : ChartField base) (r : ℝ) : Prop :=
  ∃ p q : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ,
    chartEvalC base q ≠ 0 ∧
    chartEvalC base p = (r : ℂ) * chartEvalC base q ∧
    z = algebraMap _ (ChartField base) p / algebraMap _ (ChartField base) q

private lemma chartHasRealVal_unique {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {z : ChartField base} {r₁ r₂ : ℝ}
    (h₁ : ChartHasRealVal base z r₁) (h₂ : ChartHasRealVal base z r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨p₁, q₁, hq₁, hp₁, hz₁⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, hp₂, hz₂⟩
  have hq₁0 : q₁ ≠ 0 := fun h => hq₁ (by rw [h, map_zero])
  have hq₂0 : q₂ ≠ 0 := fun h => hq₂ (by rw [h, map_zero])
  have hinj := IsFractionRing.injective
    (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base)
  have haq₁ : algebraMap (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base) q₁ ≠ 0 :=
    fun h => hq₁0 (hinj (h.trans (map_zero _).symm))
  have haq₂ : algebraMap (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base) q₂ ≠ 0 :=
    fun h => hq₂0 (hinj (h.trans (map_zero _).symm))
  have hfrac : algebraMap _ (ChartField base) p₁ / algebraMap _ (ChartField base) q₁ =
      algebraMap _ (ChartField base) p₂ / algebraMap _ (ChartField base) q₂ :=
    hz₁.symm.trans hz₂
  have hcross : algebraMap _ (ChartField base) (p₁ * q₂) =
      algebraMap _ (ChartField base) (p₂ * q₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff haq₁ haq₂).mp hfrac
  have hpq : p₁ * q₂ = p₂ * q₁ := hinj hcross
  have heval : chartEvalC base p₁ * chartEvalC base q₂ =
      chartEvalC base p₂ * chartEvalC base q₁ := by
    simpa only [map_mul] using congrArg (chartEvalC base) hpq
  rw [hp₁, hp₂] at heval
  have hq12 : chartEvalC base q₁ * chartEvalC base q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
  have hC : (r₁ : ℂ) = (r₂ : ℂ) := by
    apply mul_right_cancel₀ hq12
    linear_combination heval
  exact Complex.ofReal_injective hC

private lemma chartHasRealVal_one {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :
    ChartHasRealVal base 1 1 :=
  ⟨1, 1, by simp [chartEvalC], by simp [chartEvalC], by simp⟩

private lemma chartHasRealVal_zero {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :
    ChartHasRealVal base 0 0 :=
  ⟨0, 1, by simp [chartEvalC], by simp [chartEvalC], by simp⟩

private lemma chartHasRealVal_add {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {z₁ z₂ : ChartField base} {r₁ r₂ : ℝ}
    (h₁ : ChartHasRealVal base z₁ r₁) (h₂ : ChartHasRealVal base z₂ r₂) :
    ChartHasRealVal base (z₁ + z₂) (r₁ + r₂) := by
  rcases h₁ with ⟨p₁, q₁, hq₁, hp₁, hz₁⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, hp₂, hz₂⟩
  have hinj := IsFractionRing.injective
    (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base)
  have haq₁ : algebraMap (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base) q₁ ≠ 0 :=
    fun h => hq₁ (by rw [hinj (h.trans (map_zero _).symm), map_zero])
  have haq₂ : algebraMap (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (ChartField base) q₂ ≠ 0 :=
    fun h => hq₂ (by rw [hinj (h.trans (map_zero _).symm), map_zero])
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_, ?_⟩
  · simp only [map_add, map_mul, hp₁, hp₂, Complex.ofReal_add]
    ring
  · rw [hz₁, hz₂, div_add_div _ _ haq₁ haq₂, map_add, map_mul, map_mul, map_mul]
    ring

private lemma chartHasRealVal_mul {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {z₁ z₂ : ChartField base} {r₁ r₂ : ℝ}
    (h₁ : ChartHasRealVal base z₁ r₁) (h₂ : ChartHasRealVal base z₂ r₂) :
    ChartHasRealVal base (z₁ * z₂) (r₁ * r₂) := by
  rcases h₁ with ⟨p₁, q₁, hq₁, hp₁, hz₁⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, hp₂, hz₂⟩
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_, ?_⟩
  · simp only [map_mul, hp₁, hp₂, Complex.ofReal_mul]
    ring
  · rw [hz₁, hz₂, div_mul_div_comm, map_mul, map_mul]

private lemma chartHasRealVal_neg {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {z : ChartField base} {r : ℝ}
    (h : ChartHasRealVal base z r) :
    ChartHasRealVal base (-z) (-r) := by
  rcases h with ⟨p, q, hq, hp, hz⟩
  refine ⟨-p, q, hq, ?_, ?_⟩
  · simp only [map_neg, hp, Complex.ofReal_neg, neg_mul]
  · rw [hz, map_neg, ← neg_div]

private lemma chartHasRealVal_inv {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {z : ChartField base} {r : ℝ}
    (h : ChartHasRealVal base z r) (hr : r ≠ 0) :
    ChartHasRealVal base z⁻¹ r⁻¹ := by
  rcases h with ⟨p, q, hq, hp, hz⟩
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hp0 : chartEvalC base p ≠ 0 := by rw [hp]; exact mul_ne_zero hrC hq
  refine ⟨q, p, hp0, ?_, ?_⟩
  · rw [hp, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
  · rw [hz, inv_div]

private noncomputable def chartSubring {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :
    Subring (ChartField base) where
  carrier := {z | ∃ r : ℝ, ChartHasRealVal base z r}
  one_mem' := ⟨1, chartHasRealVal_one base⟩
  zero_mem' := ⟨0, chartHasRealVal_zero base⟩
  mul_mem' := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₁ * r₂, chartHasRealVal_mul base h₁ h₂⟩
  add_mem' := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₁ + r₂, chartHasRealVal_add base h₁ h₂⟩
  neg_mem' := fun ⟨r, h⟩ => ⟨-r, chartHasRealVal_neg base h⟩

noncomputable def chartLocalRealEval {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :
    LocalRealEval (ChartField base) where
  D := chartSubring base
  φ :=
    { toFun := fun x => Classical.choose x.2
      map_one' := chartHasRealVal_unique base (Classical.choose_spec (1 : chartSubring base).2)
        (chartHasRealVal_one base)
      map_zero' := chartHasRealVal_unique base (Classical.choose_spec (0 : chartSubring base).2)
        (chartHasRealVal_zero base)
      map_mul' := fun x y => chartHasRealVal_unique base
        (Classical.choose_spec (x * y).2)
        (chartHasRealVal_mul base (Classical.choose_spec x.2) (Classical.choose_spec y.2))
      map_add' := fun x y => chartHasRealVal_unique base
        (Classical.choose_spec (x + y).2)
        (chartHasRealVal_add base (Classical.choose_spec x.2) (Classical.choose_spec y.2)) }
  inv_mem := fun {x} hx =>
    ⟨(Classical.choose x.2)⁻¹, chartHasRealVal_inv base (Classical.choose_spec x.2) hx⟩

theorem edgeCoordinate_isPosReal {n : ℕ} {G : SimpleGraph (Fin n)} (base e : G.edgeSet) :
    IsPosReal (chartLocalRealEval base) (edgeCoordinate base e) := by
  have hval : ChartHasRealVal base (edgeCoordinate base e) 1 := by
    unfold edgeCoordinate
    by_cases h : e = base
    · simp only [dif_pos h]; exact chartHasRealVal_one base
    · simp only [dif_neg h]
      refine ⟨MvPolynomial.X ⟨e, h⟩, 1, by simp [chartEvalC], by simp [chartEvalC], by simp⟩
  refine ⟨⟨1, hval⟩, ?_⟩
  have hphi : (chartLocalRealEval base).φ ⟨edgeCoordinate base e, ⟨1, hval⟩⟩ = 1 :=
    chartHasRealVal_unique base
      (Classical.choose_spec (⟨edgeCoordinate base e, ⟨1, hval⟩⟩ : chartSubring base).2) hval
  rw [hphi]
  exact one_pos

private lemma localRealEval_ne_zero_of_phi_ne_zero {F : Type*} [Field F]
    (E : LocalRealEval F) {x : E.D} (hx : E.φ x ≠ 0) : (x : F) ≠ 0 := by
  intro h0
  have hx0 : x = 0 := Subtype.ext h0
  exact hx (by rw [hx0, map_zero])

private lemma localRealEval_phi_inv {F : Type*} [Field F]
    (E : LocalRealEval F) {x : E.D} (hx : E.φ x ≠ 0) :
    E.φ ⟨(x : F)⁻¹, E.inv_mem hx⟩ = (E.φ x)⁻¹ := by
  have hxF : (x : F) ≠ 0 := localRealEval_ne_zero_of_phi_ne_zero E hx
  have hmul : x * ⟨(x : F)⁻¹, E.inv_mem hx⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ hxF)
  have hphi : E.φ x * E.φ ⟨(x : F)⁻¹, E.inv_mem hx⟩ = 1 := by
    rw [← map_mul, hmul, map_one]
  exact eq_inv_of_mul_eq_one_right hphi

private lemma reducedLaplacian_map {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CommRing S] (f : R →+* S)
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → R) :
    f.mapMatrix (reducedLaplacian G k w) = reducedLaplacian G k (fun e => f (w e)) := by
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, reducedLaplacian,
    Matrix.submatrix_apply, laplacian, Matrix.of_apply]
  have hedge : ∀ a b : V, f (edgeWeight G w a b) = edgeWeight G (fun e => f (w e)) a b := fun a b => by
    unfold edgeWeight
    split_ifs <;> simp
  by_cases huv : u.1 = v.1
  · simp [huv, map_sum, hedge]
  · simp [huv, hedge]

private lemma localRealEval_inv_lift {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (E : LocalRealEval F) (M : Matrix ι ι E.D) (hdetR : (E.φ.mapMatrix M).det ≠ 0) :
    ∃ N : Matrix ι ι E.D,
      E.D.subtype.mapMatrix N = (E.D.subtype.mapMatrix M)⁻¹ ∧
      E.φ.mapMatrix N = (E.φ.mapMatrix M)⁻¹ := by
  have hphi_det : E.φ M.det ≠ 0 := by rwa [RingHom.map_det]
  let dInv : E.D := ⟨(M.det : F)⁻¹, E.inv_mem hphi_det⟩
  let N : Matrix ι ι E.D := dInv • M.adjugate
  refine ⟨N, ?_, ?_⟩
  · ext i j
    have hdetF : (E.D.subtype.mapMatrix M).det = (M.det : F) :=
      (RingHom.map_det E.D.subtype M).symm
    have hadjF : (E.D.subtype.mapMatrix M).adjugate = E.D.subtype.mapMatrix M.adjugate :=
      (RingHom.map_adjugate E.D.subtype M).symm
    rw [Matrix.inv_def, hdetF, hadjF]
    simp only [N, dInv, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, MulMemClass.coe_mul, Subring.coe_subtype, Ring.inverse_eq_inv']
  · ext i j
    have hdetR' : (E.φ.mapMatrix M).det = E.φ M.det := (RingHom.map_det E.φ M).symm
    have hadjR : (E.φ.mapMatrix M).adjugate = E.φ.mapMatrix M.adjugate :=
      (RingHom.map_adjugate E.φ M).symm
    rw [Matrix.inv_def, hdetR', hadjR]
    simp only [N, dInv, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, Ring.inverse_eq_inv', localRealEval_phi_inv E hphi_det]

theorem isPosReal_reducedLaplacian_det_ne_zero {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (E : LocalRealEval F) (G : SimpleGraph V) (hG : G.Connected) (k : V) (w : G.edgeSet → F)
    (hw : ∀ e, IsPosReal E (w e)) :
    (reducedLaplacian G k w).det ≠ 0 := by
  let wD : G.edgeSet → E.D := fun e => ⟨w e, (hw e).1⟩
  let wR : G.edgeSet → ℝ := fun e => E.φ (wD e)
  have hwR : ∀ e, 0 < wR e := fun e => (hw e).2
  have hdetR : (reducedLaplacian G k wR).det ≠ 0 :=
    (real_posDef_inv_submatrix_general G hG k wR hwR (fun _ => True)).1
  have hmapR : E.φ.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k wR :=
    reducedLaplacian_map E.φ G k wD
  have hmapF : E.D.subtype.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k w :=
    reducedLaplacian_map E.D.subtype G k wD
  have hphi_det : E.φ (reducedLaplacian G k wD).det ≠ 0 := by
    rw [RingHom.map_det, hmapR]; exact hdetR
  rw [← hmapF, ← RingHom.map_det]
  exact localRealEval_ne_zero_of_phi_ne_zero E hphi_det

theorem isPosReal_inv_submatrix_det_ne_zero {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (E : LocalRealEval F) (G : SimpleGraph V) (hG : G.Connected) (k : V) (w : G.edgeSet → F)
    (hw : ∀ e, IsPosReal E (w e)) (P : {u : V // u ≠ k} → Prop) :
    (((reducedLaplacian G k w)⁻¹).submatrix
      (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0 := by
  let wD : G.edgeSet → E.D := fun e => ⟨w e, (hw e).1⟩
  let wR : G.edgeSet → ℝ := fun e => E.φ (wD e)
  have hwR : ∀ e, 0 < wR e := fun e => (hw e).2
  have hR := real_posDef_inv_submatrix_general G hG k wR hwR P
  have hmapR : E.φ.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k wR :=
    reducedLaplacian_map E.φ G k wD
  have hmapF : E.D.subtype.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k w :=
    reducedLaplacian_map E.D.subtype G k wD
  obtain ⟨N, hNF, hNR⟩ := localRealEval_inv_lift E (reducedLaplacian G k wD)
    (by rw [hmapR]; exact hR.1)
  let S : Matrix {x // P x} {x // P x} E.D :=
    N.submatrix (Subtype.val : {x // P x} → _) Subtype.val
  have hSR : E.φ.mapMatrix S =
      ((reducedLaplacian G k wR)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val := by
    ext i j
    have hij := congrFun (congrFun hNR i.1) j.1
    simpa only [S, hmapR, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using hij
  have hSF : E.D.subtype.mapMatrix S =
      ((reducedLaplacian G k w)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val := by
    ext i j
    have hij := congrFun (congrFun hNF i.1) j.1
    simpa only [S, hmapF, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using hij
  have hphi_det : E.φ S.det ≠ 0 := by
    rw [RingHom.map_det, hSR]; exact hR.2
  rw [← hSF, ← RingHom.map_det]
  exact localRealEval_ne_zero_of_phi_ne_zero E hphi_det

theorem isPosReal_effRes_ne_zero {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (E : LocalRealEval F) (G : SimpleGraph V) (hG : G.Connected) (k : V) (w : G.edgeSet → F)
    (hw : ∀ e, IsPosReal E (w e)) {u v : V} (huv : u ≠ v) :
    effRes G k w u v ≠ 0 := by
  let wD : G.edgeSet → E.D := fun e => ⟨w e, (hw e).1⟩
  let wR : G.edgeSet → ℝ := fun e => E.φ (wD e)
  have hwR : ∀ e, 0 < wR e := fun e => (hw e).2
  have hsymR := reducedLaplacian_symm G k wR
  have hpdR := reducedLaplacian_posDef_real G hG k wR hwR
  have hdetR : (reducedLaplacian G k wR).det ≠ 0 := posDef_symm_det_ne_zero _ hsymR hpdR
  have hinvR := posDef_symm_inv_posDef _ hsymR hpdR
  have hmapR : E.φ.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k wR :=
    reducedLaplacian_map E.φ G k wD
  have hmapF : E.D.subtype.mapMatrix (reducedLaplacian G k wD) = reducedLaplacian G k w :=
    reducedLaplacian_map E.D.subtype G k wD
  obtain ⟨N, hNF, hNR⟩ := localRealEval_inv_lift E (reducedLaplacian G k wD)
    (by rw [hmapR]; exact hdetR)
  let invExtD : V → V → E.D := fun a b =>
    if ha : a ≠ k then if hb : b ≠ k then N ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hinvExtF : ∀ a b : V, (invExtD a b : F) = invExt G k w a b := fun a b => by
    unfold invExt
    dsimp only [invExtD]
    by_cases ha : a ≠ k
    · by_cases hb : b ≠ k
      · simp only [dif_pos ha, dif_pos hb]
        have hab := congrFun (congrFun hNF ⟨a, ha⟩) ⟨b, hb⟩
        simp only [hmapF, RingHom.mapMatrix_apply, Matrix.map_apply, Subring.coe_subtype] at hab
        rw [hab]
        convert rfl
      · simp [ha, hb]
    · simp [ha]
  have hinvExtR : ∀ a b : V, E.φ (invExtD a b) = invExt G k wR a b := fun a b => by
    unfold invExt
    dsimp only [invExtD]
    by_cases ha : a ≠ k
    · by_cases hb : b ≠ k
      · simp only [dif_pos ha, dif_pos hb]
        have hab := congrFun (congrFun hNR ⟨a, ha⟩) ⟨b, hb⟩
        simp only [hmapR, RingHom.mapMatrix_apply, Matrix.map_apply] at hab
        rw [hab]
        convert rfl
        rfl
      · simp [ha, hb]
    · simp [ha]
  let effResD : E.D := invExtD u u + invExtD v v - invExtD u v - invExtD v u
  have heffF : (effResD : F) = effRes G k w u v := by
    change E.D.subtype effResD = effRes G k w u v
    simp only [effResD, effRes, map_sub, map_add, Subring.coe_subtype, hinvExtF]
  have heffR : E.φ effResD = effRes G k wR u v := by
    simp only [effResD, effRes, map_sub, map_add, hinvExtR]
  let b : {x : V // x ≠ k} → ℝ :=
    fun x => (if x.1 = u then 1 else 0) - (if x.1 = v then 1 else 0)
  have hb0 : b ≠ 0 := by
    intro h0
    by_cases hu : u ≠ k
    · have h := congr_fun h0 ⟨u, hu⟩
      simp [b, huv] at h
    · push Not at hu
      have hv : v ≠ k := fun h => huv (hu.trans h.symm)
      have h := congr_fun h0 ⟨v, hv⟩
      simp [b, huv.symm] at h
  have hposR : 0 < effRes G k wR u v := by
    rw [effRes_eq_dotProduct_inv G k wR u v]
    exact hinvR.2 b hb0
  rw [← heffF]
  exact localRealEval_ne_zero_of_phi_ne_zero E (by rw [heffR]; exact hposR.ne')

end OMA_2402.Mod1

end Mod1Section

section Mod2Section

open scoped BigOperators Matrix Classical
open OMA_2402

namespace OMA_2402.Mod2

/-! ### Section 0: Utilities on `LocalRealEval`, `IsPosReal`, and matrices over subfields -/

section Utils

lemma isPosReal_ne_zero {F : Type*} [Field F] {E : LocalRealEval F} {x : F}
    (hx : IsPosReal E x) : x ≠ 0 := by
  rcases hx with ⟨hxD, hpos⟩
  intro h0
  subst h0
  have hsub : (⟨(0 : F), hxD⟩ : E.D) = 0 := Subtype.ext rfl
  rw [hsub, map_zero] at hpos
  exact lt_irrefl 0 hpos

lemma isPosReal_add {F : Type*} [Field F] {E : LocalRealEval F} {x y : F}
    (hx : IsPosReal E x) (hy : IsPosReal E y) : IsPosReal E (x + y) := by
  rcases hx with ⟨hxD, hxp⟩
  rcases hy with ⟨hyD, hyp⟩
  refine ⟨E.D.add_mem hxD hyD, ?_⟩
  have hsub : (⟨x + y, E.D.add_mem hxD hyD⟩ : E.D) = ⟨x, hxD⟩ + ⟨y, hyD⟩ := Subtype.ext rfl
  rw [hsub, map_add]
  exact add_pos hxp hyp

lemma isPosReal_mul {F : Type*} [Field F] {E : LocalRealEval F} {x y : F}
    (hx : IsPosReal E x) (hy : IsPosReal E y) : IsPosReal E (x * y) := by
  rcases hx with ⟨hxD, hxp⟩
  rcases hy with ⟨hyD, hyp⟩
  refine ⟨E.D.mul_mem hxD hyD, ?_⟩
  have hsub : (⟨x * y, E.D.mul_mem hxD hyD⟩ : E.D) = ⟨x, hxD⟩ * ⟨y, hyD⟩ := Subtype.ext rfl
  rw [hsub, map_mul]
  exact mul_pos hxp hyp

lemma isPosReal_inv {F : Type*} [Field F] {E : LocalRealEval F} {x : F}
    (hx : IsPosReal E x) : IsPosReal E x⁻¹ := by
  have hx0 : x ≠ 0 := isPosReal_ne_zero hx
  rcases hx with ⟨hxD, hxp⟩
  have hinvD : x⁻¹ ∈ E.D := E.inv_mem (ne_of_gt hxp)
  refine ⟨hinvD, ?_⟩
  have hmul : (⟨x, hxD⟩ : E.D) * ⟨x⁻¹, hinvD⟩ = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ hx0
  have hφmul : E.φ ⟨x, hxD⟩ * E.φ ⟨x⁻¹, hinvD⟩ = 1 := by
    rw [← map_mul, hmul, map_one]
  nlinarith

lemma isPosReal_div {F : Type*} [Field F] {E : LocalRealEval F} {x y : F}
    (hx : IsPosReal E x) (hy : IsPosReal E y) : IsPosReal E (x / y) := by
  rw [div_eq_mul_inv]
  exact isPosReal_mul hx (isPosReal_inv hy)

lemma isPosReal_sum {ι F : Type*} [Field F] {E : LocalRealEval F}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → F} (hf : ∀ i ∈ s, IsPosReal E (f i)) :
    IsPosReal E (∑ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact isPosReal_add (hf a (Finset.mem_cons_self a t))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

lemma two_ne_zero_of_localRealEval {F : Type*} [Field F] (E : LocalRealEval F) :
    (2 : F) ≠ 0 := by
  intro h2
  have h1 : (⟨(1 : F) + 1, E.D.add_mem E.D.one_mem E.D.one_mem⟩ : E.D) = 0 := by
    apply Subtype.ext
    simpa [one_add_one_eq_two] using h2
  have hφ : E.φ ⟨(1 : F) + 1, E.D.add_mem E.D.one_mem E.D.one_mem⟩ = 0 := by
    rw [h1, map_zero]
  have hφ2 : E.φ ⟨(1 : F) + 1, E.D.add_mem E.D.one_mem E.D.one_mem⟩ = 2 := by
    have hadd : (⟨(1 : F) + 1, E.D.add_mem E.D.one_mem E.D.one_mem⟩ : E.D) = 1 + 1 :=
      Subtype.ext rfl
    rw [hadd, map_add, map_one]
    norm_num
  linarith

lemma inv_mem_subfield {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (K : Subfield F) (A : Matrix ι ι F) (hA : ∀ i j, A i j ∈ K) (hdet : A.det ≠ 0) :
    ∀ i j, A⁻¹ i j ∈ K := by
  let AK : Matrix ι ι K := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hmap : AK.map K.subtype = A := by
    ext i j
    rfl
  have hdetK : AK.det ≠ 0 := by
    intro h0
    apply hdet
    have hmd := K.subtype.map_det AK
    simp only [RingHom.mapMatrix_apply, hmap, h0, map_zero] at hmd
    exact hmd.symm
  have hAK_mul : AK * AK⁻¹ = 1 := Matrix.mul_nonsing_inv AK (isUnit_iff_ne_zero.mpr hdetK)
  have hA_mul : A * (AK⁻¹.map K.subtype) = 1 := by
    rw [← hmap, ← Matrix.map_mul, hAK_mul, Matrix.map_one K.subtype (map_zero _) (map_one _)]
  have hA_inv : A⁻¹ = AK⁻¹.map K.subtype := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (AK⁻¹.map K.subtype)) := by rw [hA_mul]
      _ = (A⁻¹ * A) * (AK⁻¹.map K.subtype) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (AK⁻¹.map K.subtype) := by
          rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)]
      _ = AK⁻¹.map K.subtype := Matrix.one_mul _
  intro i j
  rw [hA_inv]
  exact (AK⁻¹ i j).2

lemma inv_smul_mem_subfield {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (K : Subfield F) {c : F} (hc : c ≠ 0) (B : Matrix ι ι F)
    (hB : ∀ i j, c⁻¹ * B i j ∈ K) (hdet : B.det ≠ 0) :
    ∀ i j, c * B⁻¹ i j ∈ K := by
  let A : Matrix ι ι F := c⁻¹ • B
  have hA : ∀ i j, A i j ∈ K := fun i j => hB i j
  have hAdet : A.det ≠ 0 := by
    simp only [A, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) hdet
  have hAmul : A * (c • B⁻¹) = 1 := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet)
  have hAinv : A⁻¹ = c • B⁻¹ := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (c • B⁻¹)) := by rw [hAmul]
      _ = (A⁻¹ * A) * (c • B⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (c • B⁻¹) := by rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)]
      _ = c • B⁻¹ := Matrix.one_mul _
  intro i j
  have := inv_mem_subfield K A hA hAdet i j
  rw [hAinv] at this
  exact this

end Utils

/-! ### Section 1: Polymorphic Dirac's Theorem -/

section Dirac

lemma isChordal_induce {V : Type*} {G : SimpleGraph V} (hC : IsChordal G) (P : Set V) :
    IsChordal (G.induce P) := by
  intro k v hv
  let v' : Fin (k + 4) ↪ V := v.trans (Function.Embedding.subtype P)
  have hv' : ∀ i : Fin (k + 4), G.Adj (v' i) (v' (i + 1)) := fun i => hv i
  rcases hC k v' hv' with ⟨i, j, hadj, hij, hji⟩
  exact ⟨i, j, hadj, hij, hji⟩

def IsSep {V : Type*} (G : SimpleGraph V) (a b : V) (S : Finset V) : Prop :=
  ∃ (ha : a ∉ S) (hb : b ∉ S),
    ¬ (G.induce {x : V | x ∉ S}).Reachable ⟨a, ha⟩ ⟨b, hb⟩

private lemma exists_adj_of_walk_leave {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {a z : V} (ha : a ∉ S) :
    let Ca : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩}
    ∀ {x y : {t : V // t ∉ S.erase z}}
      (_p : (G.induce {t : V | t ∉ S.erase z}).Walk x y),
      x.1 ∈ Ca → y.1 ∉ Ca → ∃ t ∈ Ca, G.Adj t z := by
  intro Ca x y p
  induction p with
  | nil =>
    intro hx hy
    exact absurd hx hy
  | @cons x x' y h q ih =>
    intro hx hy
    by_cases hx' : x'.1 ∈ Ca
    · exact ih hx' hy
    · by_cases hxz : x'.1 = z
      · have h' : G.Adj x.1 x'.1 := h
        rw [hxz] at h'
        exact ⟨x.1, hx, h'⟩
      · exfalso
        have hx'S : x'.1 ∉ S := fun hmem => x'.2 (Finset.mem_erase.mpr ⟨hxz, hmem⟩)
        rcases hx with ⟨hxS, hreach⟩
        have hstep : (G.induce {t : V | t ∉ S}).Adj ⟨x.1, hxS⟩ ⟨x'.1, hx'S⟩ := h
        exact hx' ⟨hx'S, hreach.trans hstep.reachable⟩

private structure AdjPath {V : Type*} (G : SimpleGraph V) (C : Set V) (u w : V) where
  verts : List V
  ne_nil : verts ≠ []
  mem_C : ∀ x ∈ verts, x ∈ C
  adj_step : ∀ (i : ℕ) (hi : i + 1 < verts.length), G.Adj verts[i] verts[i + 1]
  adj_head : G.Adj u (verts[0]'(List.length_pos_iff.mpr ne_nil))
  adj_last : G.Adj w (verts[verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr ne_nil) Nat.zero_lt_one))

private lemma exists_adjPath_of_reachable {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {a u w u₀ w₀ : V} (ha : a ∉ S)
    (hu₀S : u₀ ∉ S) (hw₀S : w₀ ∉ S)
    (hru : (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨u₀, hu₀S⟩)
    (hrw : (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨w₀, hw₀S⟩)
    (hadju : G.Adj u u₀) (hadjw : G.Adj w w₀) :
    Nonempty (AdjPath G {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩} u w) := by
  have hreach : (G.induce {y : V | y ∉ S}).Reachable ⟨u₀, hu₀S⟩ ⟨w₀, hw₀S⟩ :=
    hru.symm.trans hrw
  rcases hreach with ⟨p⟩
  have hne : p.support.map Subtype.val ≠ [] := by
    intro h
    exact p.support_ne_nil (List.map_eq_nil_iff.mp h)
  have hpos : 0 < (p.support.map Subtype.val).length := List.length_pos_iff.mpr hne
  refine ⟨⟨p.support.map Subtype.val, hne, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyr : (G.induce {t : V | t ∉ S}).Reachable ⟨u₀, hu₀S⟩ y :=
      (p.takeUntil y hy).reachable
    exact ⟨y.2, hru.trans hyr⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hch := List.isChain_iff_getElem.mp p.isChain_adj_support
    exact hch i hi
  · have hhead : (p.support.map Subtype.val)[0]'hpos = u₀ := by
      rw [List.getElem_map]
      have h0 : p.support[0]'(List.length_pos_iff.mpr p.support_ne_nil) =
          p.support.head p.support_ne_nil := (List.head_eq_getElem_zero p.support_ne_nil).symm
      rw [h0, SimpleGraph.Walk.head_support]
    rw [hhead]
    exact hadju
  · have hlast : (p.support.map Subtype.val)[(p.support.map Subtype.val).length - 1]'(
        Nat.sub_lt hpos Nat.zero_lt_one) = w₀ := by
      rw [List.getElem_map]
      have hl : p.support[(p.support.map Subtype.val).length - 1]'(by
          rw [List.length_map]
          exact Nat.sub_lt (List.length_pos_iff.mpr p.support_ne_nil) Nat.zero_lt_one) =
          p.support.getLast p.support_ne_nil := by
        simp only [List.length_map]
        exact (List.getLast_eq_getElem p.support_ne_nil).symm
      rw [hl, SimpleGraph.Walk.getLast_support]
    rw [hlast]
    exact hadjw

private lemma min_adjPath_no_head_chord {V : Type*} {G : SimpleGraph V} {C : Set V} {u w : V}
    (L : AdjPath G C u w)
    (hmin : ∀ L' : AdjPath G C u w, L.verts.length ≤ L'.verts.length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < L.verts.length) :
    ¬ G.Adj u L.verts[i] := by
  intro hadj
  have hne : L.verts.drop i ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]
    omega
  let L' : AdjPath G C u w := {
    verts := L.verts.drop i
    ne_nil := hne
    mem_C := fun x hx => L.mem_C x (List.mem_of_mem_drop hx)
    adj_step := fun j hj => by
      simp only [List.length_drop] at hj
      simp only [List.getElem_drop]
      have h1 : i + (j + 1) = (i + j) + 1 := by omega
      simpa only [h1] using L.adj_step (i + j) (by omega)
    adj_head := by
      simp only [List.getElem_drop, Nat.add_zero]
      exact hadj
    adj_last := by
      simp only [List.getElem_drop, List.length_drop]
      have h1 : i + (L.verts.length - i - 1) = L.verts.length - 1 := by omega
      simpa only [h1] using L.adj_last
  }
  have hle := hmin L'
  simp only [L', List.length_drop] at hle
  omega

private lemma min_adjPath_no_last_chord {V : Type*} {G : SimpleGraph V} {C : Set V} {u w : V}
    (L : AdjPath G C u w)
    (hmin : ∀ L' : AdjPath G C u w, L.verts.length ≤ L'.verts.length)
    {i : ℕ} (hi : i + 1 < L.verts.length) :
    ¬ G.Adj w L.verts[i] := by
  intro hadj
  have hne : L.verts.take (i + 1) ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]
    omega
  let L' : AdjPath G C u w := {
    verts := L.verts.take (i + 1)
    ne_nil := hne
    mem_C := fun x hx => L.mem_C x (List.mem_of_mem_take hx)
    adj_step := fun j hj => by
      simp only [List.length_take] at hj
      simp only [List.getElem_take]
      exact L.adj_step j (by omega)
    adj_head := by
      simp only [List.getElem_take]
      exact L.adj_head
    adj_last := by
      simp only [List.getElem_take, List.length_take]
      have h1 : min (i + 1) L.verts.length - 1 = i := by omega
      simpa only [h1] using hadj
  }
  have hle := hmin L'
  simp only [L', List.length_take] at hle
  omega

private lemma min_adjPath_nodup {V : Type*} {G : SimpleGraph V} {C : Set V} {u w : V}
    (L : AdjPath G C u w)
    (hmin : ∀ L' : AdjPath G C u w, L.verts.length ≤ L'.verts.length)
    {i j : ℕ} (hij : i < j) (hj : j < L.verts.length) :
    L.verts[i] ≠ L.verts[j] := by
  intro heq
  let vs := L.verts.take i ++ L.verts.drop j
  have hlen_take : (L.verts.take i).length = i := by
    rw [List.length_take]; omega
  have hlen : vs.length = i + (L.verts.length - j) := by
    simp only [vs, List.length_append, hlen_take, List.length_drop]
  have hne : vs ≠ [] := by
    rw [← List.length_pos_iff, hlen]
    omega
  let L' : AdjPath G C u w := {
    verts := vs
    ne_nil := hne
    mem_C := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact L.mem_C x (List.mem_of_mem_take hx)
      · exact L.mem_C x (List.mem_of_mem_drop hx)
    adj_step := fun t ht => by
      by_cases ht1 : t + 1 < i
      · have hlt1 : t < (L.verts.take i).length := by omega
        have hlt2 : t + 1 < (L.verts.take i).length := by omega
        simp only [vs, List.getElem_append_left hlt1, List.getElem_append_left hlt2,
          List.getElem_take]
        exact L.adj_step t (by omega)
      · by_cases ht2 : t < i
        · have ht_eq : t + 1 = i := by omega
          have hlt1 : t < (L.verts.take i).length := by omega
          have hle2 : (L.verts.take i).length ≤ t + 1 := by omega
          simp only [vs, List.getElem_append_left hlt1, List.getElem_append_right hle2,
            List.getElem_take, List.getElem_drop, hlen_take]
          have hidx : j + (t + 1 - i) = j := by omega
          simp only [hidx]
          rw [← heq]
          simpa only [ht_eq] using L.adj_step t (by omega)
        · have hle1 : (L.verts.take i).length ≤ t := by omega
          have hle2 : (L.verts.take i).length ≤ t + 1 := by omega
          simp only [vs, List.getElem_append_right hle1, List.getElem_append_right hle2,
            List.getElem_drop, hlen_take]
          have hidx : j + (t + 1 - i) = (j + (t - i)) + 1 := by omega
          simpa only [hidx] using L.adj_step (j + (t - i)) (by omega)
    adj_head := by
      by_cases hi0 : i = 0
      · have hle : (L.verts.take i).length ≤ 0 := by omega
        have hget : vs[0]'(List.length_pos_iff.mpr hne) = L.verts[j] := by
          change (L.verts.take i ++ L.verts.drop j)[0] = L.verts[j]
          rw [List.getElem_append_right hle, List.getElem_drop]
          congr 1
          omega
        rw [hget, ← heq]
        simpa only [hi0] using L.adj_head
      · have hlt : 0 < (L.verts.take i).length := by omega
        simp only [vs, List.getElem_append_left hlt, List.getElem_take]
        exact L.adj_head
    adj_last := by
      have hle : (L.verts.take i).length ≤ vs.length - 1 := by omega
      have hget : vs[vs.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) =
          L.verts[L.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr L.ne_nil) Nat.zero_lt_one) := by
        change (L.verts.take i ++ L.verts.drop j)[vs.length - 1] = _
        rw [List.getElem_append_right hle, List.getElem_drop]
        congr 1
        omega
      rw [hget]
      exact L.adj_last
  }
  have hle := hmin L'
  change L.verts.length ≤ vs.length at hle
  omega

private lemma min_adjPath_no_internal_chord {V : Type*} {G : SimpleGraph V} {C : Set V} {u w : V}
    (L : AdjPath G C u w)
    (hmin : ∀ L' : AdjPath G C u w, L.verts.length ≤ L'.verts.length)
    {i j : ℕ} (hij : i + 1 < j) (hj : j < L.verts.length) :
    ¬ G.Adj L.verts[i] L.verts[j] := by
  intro hadj
  let vs := L.verts.take (i + 1) ++ L.verts.drop j
  have hlen_take : (L.verts.take (i + 1)).length = i + 1 := by
    rw [List.length_take]; omega
  have hlen : vs.length = (i + 1) + (L.verts.length - j) := by
    simp only [vs, List.length_append, hlen_take, List.length_drop]
  have hne : vs ≠ [] := by
    rw [← List.length_pos_iff, hlen]
    omega
  let L' : AdjPath G C u w := {
    verts := vs
    ne_nil := hne
    mem_C := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact L.mem_C x (List.mem_of_mem_take hx)
      · exact L.mem_C x (List.mem_of_mem_drop hx)
    adj_step := fun t ht => by
      by_cases ht1 : t < i
      · have hlt1 : t < (L.verts.take (i + 1)).length := by omega
        have hlt2 : t + 1 < (L.verts.take (i + 1)).length := by omega
        simp only [vs, List.getElem_append_left hlt1, List.getElem_append_left hlt2,
          List.getElem_take]
        exact L.adj_step t (by omega)
      · by_cases ht2 : t = i
        · have hlt1 : t < (L.verts.take (i + 1)).length := by omega
          have hle2 : (L.verts.take (i + 1)).length ≤ t + 1 := by omega
          have hget1 : vs[t]'(by omega) = L.verts[i] := by
            change (L.verts.take (i + 1) ++ L.verts.drop j)[t] = L.verts[i]
            rw [List.getElem_append_left hlt1, List.getElem_take]
            congr 1
          have hget2 : vs[t + 1]'ht = L.verts[j] := by
            change (L.verts.take (i + 1) ++ L.verts.drop j)[t + 1] = L.verts[j]
            rw [List.getElem_append_right hle2, List.getElem_drop]
            congr 1
            omega
          rw [hget1, hget2]
          exact hadj
        · have hle1 : (L.verts.take (i + 1)).length ≤ t := by omega
          have hle2 : (L.verts.take (i + 1)).length ≤ t + 1 := by omega
          simp only [vs, List.getElem_append_right hle1, List.getElem_append_right hle2,
            List.getElem_drop, hlen_take]
          have hidx : j + (t + 1 - (i + 1)) = (j + (t - (i + 1))) + 1 := by omega
          simpa only [hidx] using L.adj_step (j + (t - (i + 1))) (by omega)
    adj_head := by
      have hlt : 0 < (L.verts.take (i + 1)).length := by omega
      simp only [vs, List.getElem_append_left hlt, List.getElem_take]
      exact L.adj_head
    adj_last := by
      have hle : (L.verts.take (i + 1)).length ≤ vs.length - 1 := by omega
      have hget : vs[vs.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) =
          L.verts[L.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr L.ne_nil) Nat.zero_lt_one) := by
        change (L.verts.take (i + 1) ++ L.verts.drop j)[vs.length - 1] = _
        rw [List.getElem_append_right hle, List.getElem_drop]
        congr 1
        omega
      rw [hget]
      exact L.adj_last
  }
  have hle := hmin L'
  change L.verts.length ≤ vs.length at hle
  omega

private lemma exists_min_adjPath {V : Type*} {G : SimpleGraph V} {C : Set V} {u w : V}
    (hne : Nonempty (AdjPath G C u w)) :
    ∃ L : AdjPath G C u w, ∀ L' : AdjPath G C u w, L.verts.length ≤ L'.verts.length := by
  have hex : ∃ n : ℕ, ∃ L : AdjPath G C u w, L.verts.length = n := by
    rcases hne with ⟨L⟩
    exact ⟨L.verts.length, L, rfl⟩
  rcases Nat.find_spec hex with ⟨L, hL⟩
  refine ⟨L, fun L' => ?_⟩
  rw [hL]
  exact Nat.find_min' hex ⟨L', rfl⟩

private lemma fin_add_one_val {m : ℕ} (i : Fin (m + 4)) :
    (i + 1).val = if i.val + 1 < m + 4 then i.val + 1 else 0 := by
  have h1 : ((1 : Fin (m + 4)) : ℕ) = 1 := by
    change 1 % (m + 4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  change (i.val + ((1 : Fin (m + 4)) : ℕ)) % (m + 4) = _
  rw [h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : i.val + 1 = m + 4 := by omega
    rw [heq, Nat.mod_self]

theorem minimal_sep_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hC : IsChordal G) {a b : V} {S : Finset V}
    (hS : IsSep G a b S)
    (hmin : ∀ T : Finset V, IsSep G a b T → S.card ≤ T.card) :
    ∀ u ∈ S, ∀ w ∈ S, u ≠ w → G.Adj u w := by
  rcases hS with ⟨ha, hb, hsep⟩
  intro u huS w hwS huw
  by_contra hnadj
  let Ca : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩}
  let Cb : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨b, hb⟩ ⟨x, hx⟩}
  have haCa : a ∈ Ca := ⟨ha, SimpleGraph.Reachable.refl _⟩
  have hbCb : b ∈ Cb := ⟨hb, SimpleGraph.Reachable.refl _⟩
  have hdisj_ab : ∀ x, x ∈ Ca → x ∈ Cb → False := by
    intro x ⟨hx1, hr1⟩ ⟨hx2, hr2⟩
    exact hsep (hr1.trans hr2.symm)
  have hno_edge_ab : ∀ x y, x ∈ Ca → y ∈ Cb → ¬ G.Adj x y := by
    intro x y ⟨hxS, hrx⟩ ⟨hyS, hry⟩ hadj
    have hstep : (G.induce {t : V | t ∉ S}).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact hsep ((hrx.trans hstep.reachable).trans hry.symm)
  have hdisj_aS : ∀ x, x ∈ Ca → x ∉ S := fun x ⟨hxS, _⟩ => hxS
  have hdisj_bS : ∀ x, x ∈ Cb → x ∉ S := fun x ⟨hxS, _⟩ => hxS
  have hex_nbr : ∀ z ∈ S, (∃ t ∈ Ca, G.Adj z t) ∧ (∃ t ∈ Cb, G.Adj z t) := by
    intro z hzS
    have hnotsep : ¬ IsSep G a b (S.erase z) := by
      intro hsep'
      have hle := hmin (S.erase z) hsep'
      have hlt : (S.erase z).card < S.card := Finset.card_erase_lt_of_mem hzS
      omega
    have ha' : a ∉ S.erase z := fun h => ha (Finset.mem_of_mem_erase h)
    have hb' : b ∉ S.erase z := fun h => hb (Finset.mem_of_mem_erase h)
    have hreach : (G.induce {t : V | t ∉ S.erase z}).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
      by_contra hnr
      exact hnotsep ⟨ha', hb', hnr⟩
    rcases hreach with ⟨p⟩
    have h1 := exists_adj_of_walk_leave ha p haCa (fun h => hdisj_ab b h hbCb)
    have h2 := exists_adj_of_walk_leave hb p.reverse hbCb (fun h => hdisj_ab a haCa h)
    rcases h1 with ⟨ta, hta, hadja⟩
    rcases h2 with ⟨tb, htb, hadjb⟩
    exact ⟨⟨ta, hta, hadja.symm⟩, ⟨tb, htb, hadjb.symm⟩⟩
  rcases hex_nbr u huS with ⟨⟨ua, ⟨huaS, hrua⟩, hadj_ua⟩, ⟨ub, ⟨hubS, hrub⟩, hadj_ub⟩⟩
  rcases hex_nbr w hwS with ⟨⟨wa, ⟨hwaS, hrwa⟩, hadj_wa⟩, ⟨wb, ⟨hwbS, hrwb⟩, hadj_wb⟩⟩
  rcases exists_min_adjPath (exists_adjPath_of_reachable ha huaS hwaS hrua hrwa hadj_ua hadj_wa) with
    ⟨La, hLa_min⟩
  rcases exists_min_adjPath (exists_adjPath_of_reachable hb hubS hwbS hrub hrwb hadj_ub hadj_wb) with
    ⟨Lb, hLb_min⟩
  let p := La.verts.length
  let q := Lb.verts.length
  have hp : 1 ≤ p := List.length_pos_iff.mpr La.ne_nil
  have hq : 1 ≤ q := List.length_pos_iff.mpr Lb.ne_nil
  let k := p + q - 2
  have hk : k + 4 = p + q + 2 := by omega
  let vfun : Fin (k + 4) → V := fun i =>
    if h0 : i.val = 0 then u
    else if h1 : i.val ≤ p then La.verts[i.val - 1]'(by omega)
    else if h2 : i.val = p + 1 then w
    else Lb.verts[p + q + 1 - i.val]'(by omega)
  have hv0 : ∀ i : Fin (k + 4), i.val = 0 → vfun i = u := fun i h => by
    simp only [vfun, dif_pos h]
  have hv1 : ∀ i : Fin (k + 4), (h0 : 1 ≤ i.val) → (h1 : i.val ≤ p) →
      vfun i = La.verts[i.val - 1]'(by omega) := fun i h0 h1 => by
    have h0' : i.val ≠ 0 := by omega
    simp only [vfun, dif_neg h0', dif_pos h1]
  have hv2 : ∀ i : Fin (k + 4), i.val = p + 1 → vfun i = w := fun i h2 => by
    have h0' : i.val ≠ 0 := by omega
    have h1' : ¬ i.val ≤ p := by omega
    simp only [vfun, dif_neg h0', dif_neg h1', dif_pos h2]
  have hv3 : ∀ i : Fin (k + 4), (h3 : p + 2 ≤ i.val) →
      vfun i = Lb.verts[p + q + 1 - i.val]'(by omega) := fun i h3 => by
    have h0' : i.val ≠ 0 := by omega
    have h1' : ¬ i.val ≤ p := by omega
    have h2' : i.val ≠ p + 1 := by omega
    simp only [vfun, dif_neg h0', dif_neg h1', dif_neg h2']
  have hv_inj : Function.Injective vfun := by
    have haux : ∀ x y : Fin (k + 4), x.val < y.val → vfun x ≠ vfun y := by
      intro x y hxy hveq
      by_cases hx0 : x.val = 0
      · rw [hv0 x hx0] at hveq
        by_cases hy1 : y.val ≤ p
        · rw [hv1 y (by omega) hy1] at hveq
          exact hdisj_aS _ (La.mem_C _ (List.getElem_mem _)) (hveq ▸ huS)
        · by_cases hy2 : y.val = p + 1
          · rw [hv2 y hy2] at hveq
            exact huw hveq
          · rw [hv3 y (by omega)] at hveq
            exact hdisj_bS _ (Lb.mem_C _ (List.getElem_mem _)) (hveq ▸ huS)
      · by_cases hx1 : x.val ≤ p
        · rw [hv1 x (by omega) hx1] at hveq
          by_cases hy1 : y.val ≤ p
          · rw [hv1 y (by omega) hy1] at hveq
            exact min_adjPath_nodup La hLa_min (by omega) (by omega) hveq
          · by_cases hy2 : y.val = p + 1
            · rw [hv2 y hy2] at hveq
              exact hdisj_aS _ (La.mem_C _ (List.getElem_mem _)) (hveq.symm ▸ hwS)
            · rw [hv3 y (by omega)] at hveq
              exact hdisj_ab _ (La.mem_C _ (List.getElem_mem _))
                (hveq ▸ Lb.mem_C _ (List.getElem_mem _))
        · by_cases hx2 : x.val = p + 1
          · rw [hv2 x hx2, hv3 y (by omega)] at hveq
            exact hdisj_bS _ (Lb.mem_C _ (List.getElem_mem _)) (hveq ▸ hwS)
          · rw [hv3 x (by omega), hv3 y (by omega)] at hveq
            exact min_adjPath_nodup Lb hLb_min (by omega) (by omega) hveq.symm
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (haux i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (haux j i hgt)
  let v : Fin (k + 4) ↪ V := ⟨vfun, hv_inj⟩
  have hcyc : ∀ i : Fin (k + 4), G.Adj (v i) (v (i + 1)) := by
    intro i
    change G.Adj (vfun i) (vfun (i + 1))
    have hval := fin_add_one_val i
    by_cases hi0 : i.val = 0
    · have h1 : (i + 1).val = 1 := by rw [hval]; split_ifs <;> omega
      rw [hv0 i hi0, hv1 (i + 1) (by omega) (by omega)]
      have hidx : (i + 1).val - 1 = 0 := by omega
      simpa only [hidx] using La.adj_head
    · by_cases hip : i.val < p
      · have h1 : (i + 1).val = i.val + 1 := by rw [hval]; split_ifs <;> omega
        rw [hv1 i (by omega) (by omega), hv1 (i + 1) (by omega) (by omega)]
        have hidx : (i + 1).val - 1 = (i.val - 1) + 1 := by omega
        simpa only [hidx] using La.adj_step (i.val - 1) (by omega)
      · by_cases hipeq : i.val = p
        · have h1 : (i + 1).val = p + 1 := by rw [hval]; split_ifs <;> omega
          rw [hv1 i (by omega) (by omega), hv2 (i + 1) h1]
          have hidx : i.val - 1 = p - 1 := by omega
          simpa only [hidx] using La.adj_last.symm
        · by_cases hip1 : i.val = p + 1
          · have h1 : (i + 1).val = p + 2 := by rw [hval]; split_ifs <;> omega
            rw [hv2 i hip1, hv3 (i + 1) (by omega)]
            have hidx : p + q + 1 - (i + 1).val = q - 1 := by omega
            simpa only [hidx] using Lb.adj_last
          · by_cases hilast : i.val + 1 < k + 4
            · have h1 : (i + 1).val = i.val + 1 := by rw [hval, if_pos hilast]
              rw [hv3 i (by omega), hv3 (i + 1) (by omega)]
              have hidx : p + q + 1 - i.val = (p + q + 1 - (i + 1).val) + 1 := by omega
              simpa only [hidx] using (Lb.adj_step (p + q + 1 - (i + 1).val) (by omega)).symm
            · have hi_eq : i.val = p + q + 1 := by omega
              have h1 : (i + 1).val = 0 := by rw [hval, if_neg hilast]
              rw [hv3 i (by omega), hv0 (i + 1) h1]
              have hidx : p + q + 1 - i.val = 0 := by omega
              simpa only [hidx] using Lb.adj_head.symm
  rcases hC k v hcyc with ⟨i, j, hadj, hij, hji⟩
  have hno_chord : ∀ x y : Fin (k + 4), x.val < y.val → G.Adj (vfun x) (vfun y) →
      x + 1 = y ∨ y + 1 = x := by
    intro x y hxy hadjxy
    have hconsec : y.val = x.val + 1 → x + 1 = y := by
      intro h
      apply Fin.ext
      rw [fin_add_one_val, if_pos (by omega), h]
    have hwrap : x.val = 0 → y.val = p + q + 1 → y + 1 = x := by
      intro hx0 hyend
      apply Fin.ext
      rw [fin_add_one_val, if_neg (by omega), hx0]
    by_cases hx0 : x.val = 0
    · rw [hv0 x hx0] at hadjxy
      by_cases hy1 : y.val ≤ p
      · rw [hv1 y (by omega) hy1] at hadjxy
        by_cases hy1eq : y.val = 1
        · exact Or.inl (hconsec (by omega))
        · exact absurd hadjxy (min_adjPath_no_head_chord La hLa_min (by omega) (by omega))
      · by_cases hy2 : y.val = p + 1
        · rw [hv2 y hy2] at hadjxy
          exact absurd hadjxy hnadj
        · rw [hv3 y (by omega)] at hadjxy
          by_cases hyend : y.val = p + q + 1
          · exact Or.inr (hwrap hx0 hyend)
          · exact absurd hadjxy (min_adjPath_no_head_chord Lb hLb_min (by omega) (by omega))
    · by_cases hx1 : x.val ≤ p
      · rw [hv1 x (by omega) hx1] at hadjxy
        by_cases hy1 : y.val ≤ p
        · rw [hv1 y (by omega) hy1] at hadjxy
          by_cases hyeq : y.val = x.val + 1
          · exact Or.inl (hconsec hyeq)
          · exact absurd hadjxy (min_adjPath_no_internal_chord La hLa_min (by omega) (by omega))
        · by_cases hy2 : y.val = p + 1
          · rw [hv2 y hy2] at hadjxy
            by_cases hxend : x.val = p
            · exact Or.inl (hconsec (by omega))
            · exact absurd hadjxy.symm (min_adjPath_no_last_chord La hLa_min (by omega))
          · rw [hv3 y (by omega)] at hadjxy
            exact absurd hadjxy (hno_edge_ab _ _ (La.mem_C _ (List.getElem_mem _))
              (Lb.mem_C _ (List.getElem_mem _)))
      · by_cases hx2 : x.val = p + 1
        · rw [hv2 x hx2, hv3 y (by omega)] at hadjxy
          by_cases hyfirst : y.val = p + 2
          · exact Or.inl (hconsec (by omega))
          · exact absurd hadjxy (min_adjPath_no_last_chord Lb hLb_min (by omega))
        · rw [hv3 x (by omega), hv3 y (by omega)] at hadjxy
          by_cases hyeq : y.val = x.val + 1
          · exact Or.inl (hconsec hyeq)
          · exact absurd hadjxy.symm (min_adjPath_no_internal_chord Lb hLb_min (by omega) (by omega))
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · rcases hno_chord i j hlt hadj with h | h
    · exact hij h
    · exact hji h
  · exact G.ne_of_adj hadj (congrArg v (Fin.ext heq))
  · rcases hno_chord j i hgt hadj.symm with h | h
    · exact hji h
    · exact hij h

private lemma dirac_side_simplicial {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {S : Finset V} (ha : a ∉ S)
    (hSclique : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → G.Adj u w)
    (hIH : (∀ x y : {z : V // z ∈ {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩} ∪ (S : Set V)},
        x ≠ y → (G.induce _).Adj x y) ∨
      ∃ v₁ v₂ : {z : V // z ∈ {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩} ∪ (S : Set V)},
        v₁ ≠ v₂ ∧ ¬ (G.induce _).Adj v₁ v₂ ∧
        IsSimplicial (G.induce _) v₁ ∧ IsSimplicial (G.induce _) v₂) :
    ∃ v : V, (∃ hv : v ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨v, hv⟩) ∧
      IsSimplicial G v := by
  let Ca : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩}
  let A : Set V := Ca ∪ (S : Set V)
  have hnbr_A : ∀ x ∈ Ca, ∀ z : V, G.Adj x z → z ∈ A := by
    intro x ⟨hxS, hrx⟩ z hadj
    by_cases hzS : z ∈ S
    · exact Or.inr hzS
    · have hstep : (G.induce {y : V | y ∉ S}).Adj ⟨x, hxS⟩ ⟨z, hzS⟩ := hadj
      exact Or.inl ⟨hzS, hrx.trans hstep.reachable⟩
  have hlift : ∀ x : A, x.1 ∈ Ca → IsSimplicial (G.induce A) x → IsSimplicial G x.1 := by
    intro x hxCa hsimp u w hxu hxw huw
    have huA : u ∈ A := hnbr_A x.1 hxCa u hxu
    have hwA : w ∈ A := hnbr_A x.1 hxCa w hxw
    exact hsimp ⟨u, huA⟩ ⟨w, hwA⟩ hxu hxw (fun h => huw (congrArg Subtype.val h))
  rcases hIH with hcomp | ⟨v₁, v₂, hne, hnadj, hs₁, hs₂⟩
  · have haCa : a ∈ Ca := ⟨ha, SimpleGraph.Reachable.refl _⟩
    refine ⟨a, haCa, hlift ⟨a, Or.inl haCa⟩ haCa ?_⟩
    intro u w _ _ huw
    exact hcomp u w huw
  · by_cases hv₁S : v₁.1 ∈ S
    · by_cases hv₂S : v₂.1 ∈ S
      · exfalso
        exact hnadj (hSclique v₁.1 hv₁S v₂.1 hv₂S (fun h => hne (Subtype.ext h)))
      · have hv₂Ca : v₂.1 ∈ Ca := v₂.2.resolve_right hv₂S
        exact ⟨v₂.1, hv₂Ca, hlift v₂ hv₂Ca hs₂⟩
    · have hv₁Ca : v₁.1 ∈ Ca := v₁.2.resolve_right hv₁S
      exact ⟨v₁.1, hv₁Ca, hlift v₁ hv₁Ca hs₁⟩

private lemma dirac_two_simplicial_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → IsChordal G →
      (∀ u v : V, u ≠ v → G.Adj u v) ∨
        ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ¬ G.Adj v₁ v₂ ∧ IsSimplicial G v₁ ∧ IsSimplicial G v₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hC
    by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
    · exact Or.inl hcomp
    · right
      push Not at hcomp
      rcases hcomp with ⟨a, b, hab, hnadj⟩
      let Seps : Finset (Finset V) := Finset.univ.filter (fun S => IsSep G a b S)
      have hSeps_ne : Seps.Nonempty := by
        let S₀ : Finset V := (Finset.univ.erase a).erase b
        refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have ha0 : a ∉ S₀ := by simp [S₀]
        have hb0 : b ∉ S₀ := by simp [S₀]
        refine ⟨ha0, hb0, ?_⟩
        rintro ⟨p⟩
        cases p with
        | nil => exact hab rfl
        | @cons _ y _ h _ =>
          have hy : y.1 = a ∨ y.1 = b := by
            have hy' : y.1 ∉ S₀ := y.2
            simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true,
              not_and, not_not] at hy'
            by_cases hyb : y.1 = b
            · exact Or.inr hyb
            · exact Or.inl (hy' hyb)
          rcases hy with hya | hyb
          · have h' : G.Adj a y.1 := h
            rw [hya] at h'
            exact G.ne_of_adj h' rfl
          · have h' : G.Adj a y.1 := h
            rw [hyb] at h'
            exact hnadj h'
      rcases Finset.exists_min_image Seps Finset.card hSeps_ne with ⟨S, hSmem, hSmin⟩
      have hSsep : IsSep G a b S := (Finset.mem_filter.mp hSmem).2
      have hSmin' : ∀ T : Finset V, IsSep G a b T → S.card ≤ T.card := fun T hT =>
        hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
      have hSclique : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → G.Adj u w :=
        minimal_sep_isClique hC hSsep hSmin'
      rcases hSsep with ⟨ha, hb, hsep⟩
      let Ca : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨a, ha⟩ ⟨x, hx⟩}
      let Cb : Set V := {x | ∃ hx : x ∉ S, (G.induce {y : V | y ∉ S}).Reachable ⟨b, hb⟩ ⟨x, hx⟩}
      let A : Set V := Ca ∪ (S : Set V)
      let B : Set V := Cb ∪ (S : Set V)
      have hbA : b ∉ A := by
        rintro (⟨hb', hr⟩ | hbS)
        · exact hsep hr
        · exact hb hbS
      have haB : a ∉ B := by
        rintro (⟨ha', hr⟩ | haS)
        · exact hsep hr.symm
        · exact ha haS
      have hcardA : Fintype.card A < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt hbA
      have hcardB : Fintype.card B < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt haB
      have hIHa := ih (Fintype.card A) hcardA (G.induce A) rfl (isChordal_induce hC A)
      have hIHb := ih (Fintype.card B) hcardB (G.induce B) rfl (isChordal_induce hC B)
      rcases dirac_side_simplicial ha hSclique hIHa with ⟨v₁, ⟨hv₁S, hrv₁⟩, hs₁⟩
      rcases dirac_side_simplicial hb hSclique hIHb with ⟨v₂, ⟨hv₂S, hrv₂⟩, hs₂⟩
      refine ⟨v₁, v₂, ?_, ?_, hs₁, hs₂⟩
      · intro heq
        subst heq
        exact hsep (hrv₁.trans hrv₂.symm)
      · intro hadj
        have hstep : (G.induce {y : V | y ∉ S}).Adj ⟨v₁, hv₁S⟩ ⟨v₂, hv₂S⟩ := hadj
        exact hsep ((hrv₁.trans hstep.reachable).trans hrv₂.symm)

theorem dirac_two_simplicial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hC : IsChordal G) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
      ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ¬ G.Adj v₁ v₂ ∧ IsSimplicial G v₁ ∧ IsSimplicial G v₂ :=
  dirac_two_simplicial_aux (Fintype.card V) G rfl hC

theorem exists_simplicial_of_isChordal {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (hC : IsChordal G) :
    ∃ v : V, IsSimplicial G v := by
  rcases dirac_two_simplicial G hC with hcomp | ⟨v₁, _, _, _, hs₁, _⟩
  · exact ⟨Classical.arbitrary V, fun u w _ _ huw => hcomp u w huw⟩
  · exact ⟨v₁, hs₁⟩

lemma exists_adj_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ∃ k : V, G.Adj v k := by
  have h1 : 1 < Fintype.card V := by omega
  rcases Fintype.exists_ne_of_one_lt_card h1 v with ⟨u, huv⟩
  rcases hG v u with ⟨p⟩
  cases p with
  | nil => exact absurd rfl huv
  | cons h _ => exact ⟨_, h⟩

private lemma reachable_induce_ne_of_walk {V : Type*} {G : SimpleGraph V}
    (v : V) (hv : IsSimplicial G v) :
    ∀ (k : ℕ) {a b : V} (p : G.Walk a b), p.length = k → (ha : a ≠ v) → (hb : b ≠ v) →
      (G.induce {u : V | u ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b p hp ha hb
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ c _ h q =>
      by_cases hc : c = v
      · cases hc
        cases q with
        | nil => exact absurd rfl hb
        | @cons _ d _ h' r =>
          have hd : d ≠ v := h'.ne.symm
          have hr := ih r.length (by simp [SimpleGraph.Walk.length_cons] at hp; omega) r rfl hd hb
          by_cases had : a = d
          · subst had
            exact hr
          · have hadj : G.Adj a d := hv a d h.symm h' had
            have hstep : (G.induce {u : V | u ≠ v}).Adj ⟨a, ha⟩ ⟨d, hd⟩ := hadj
            exact hstep.reachable.trans hr
      · have hstep : (G.induce {u : V | u ≠ v}).Adj ⟨a, ha⟩ ⟨c, hc⟩ := h
        exact hstep.reachable.trans
          (ih q.length (by simp [SimpleGraph.Walk.length_cons] at hp; omega) q rfl hc hb)

lemma connected_induce_ne_of_isSimplicial {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {v : V} (hv : IsSimplicial G v) :
    (G.induce {u : V | u ≠ v}).Connected := by
  have h1 : 1 < Fintype.card V := by omega
  rcases Fintype.exists_ne_of_one_lt_card h1 v with ⟨u₀, hu₀⟩
  exact @SimpleGraph.Connected.mk _ _
    (fun x y => by rcases hG x.1 y.1 with ⟨p⟩; exact reachable_induce_ne_of_walk v hv p.length p rfl x.2 y.2)
    ⟨⟨u₀, hu₀⟩⟩

end Dirac

/-! ### Section 2: Root Independence of Effective Resistance -/

section RootIndep

lemma laplacian_row_sum {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (u : V) :
    ∑ v : V, laplacian G w u v = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : laplacian G w u u = ∑ z : V, edgeWeight G w u z := by
    simp [laplacian]
  have hoff : ∑ v ∈ Finset.univ.erase u, laplacian G w u v =
      ∑ v ∈ Finset.univ.erase u, -edgeWeight G w u v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    simp [laplacian, huv]
  rw [hdiag, hoff, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), edgeWeight_self, zero_add,
    Finset.sum_neg_distrib, add_neg_cancel]

lemma laplacian_col_sum {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (v : V) :
    ∑ u : V, laplacian G w u v = 0 := by
  have h : ∀ u : V, laplacian G w u v = laplacian G w v u := fun u =>
    congrFun (congrFun (laplacian_symm G w) v) u
  simp_rw [h]
  exact laplacian_row_sum G w v

lemma sum_laplacian_mulVec {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : G.edgeSet → R) (y : V → R) :
    ∑ u : V, (laplacian G w *ᵥ y) u = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_mul, laplacian_col_sum, zero_mul]

lemma invExt_eq_inv {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) {u v : V} (hu : u ≠ k) (hv : v ≠ k) :
    invExt G k w u v = (reducedLaplacian G k w)⁻¹ ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold invExt
  rw [dif_pos hu, dif_pos hv]
  congr!

lemma invExt_eq_zero_left {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (v : V) :
    invExt G k w k v = 0 := by
  simp [invExt]

lemma invExt_eq_zero_right {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : V) (w : G.edgeSet → F) (u : V) :
    invExt G k w u k = 0 := by
  unfold invExt
  by_cases hu : u ≠ k <;> simp [hu]

lemma invExt_symm {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (r : V) (w : G.edgeSet → F) (u v : V) :
    invExt G r w u v = invExt G r w v u := by
  unfold invExt
  by_cases hu : u ≠ r
  · by_cases hv : v ≠ r
    · simp only [dif_pos hu, dif_pos hv]
      have hsym : ((reducedLaplacian G r w)⁻¹)ᵀ = (reducedLaplacian G r w)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, reducedLaplacian_symm]
      exact (congrFun (congrFun hsym ⟨u, hu⟩) ⟨v, hv⟩).symm
    · simp [dif_pos hu, dif_neg hv]
  · simp [dif_neg hu]

private lemma laplacian_mulVec_invExt {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (r : V) (w : G.edgeSet → F)
    (hdet : (reducedLaplacian G r w).det ≠ 0)
    (x : V → F) (hx : ∑ z : V, x z = 0) :
    laplacian G w *ᵥ (fun i => ∑ z : V, invExt G r w i z * x z) = x := by
  let y : V → F := fun i => ∑ z : V, invExt G r w i z * x z
  have hmul : reducedLaplacian G r w * (reducedLaplacian G r w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hne : ∀ i : V, i ≠ r → (laplacian G w *ᵥ y) i = x i := by
    intro i hi
    simp only [Matrix.mulVec, dotProduct, y, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ z : V, ∑ j : V, laplacian G w i j * (invExt G r w j z * x z) =
        if z = i then x z else 0 := by
      intro z
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      by_cases hz : z = r
      · rw [hz, if_neg hi.symm]
        simp [invExt_eq_zero_right]
      · have hsum : ∑ j : V, laplacian G w i j * invExt G r w j z =
            ∑ j : {u : V // u ≠ r},
              reducedLaplacian G r w ⟨i, hi⟩ j * (reducedLaplacian G r w)⁻¹ j ⟨z, hz⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          rw [invExt_eq_zero_left, mul_zero, zero_add]
          refine Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) ?_
          intro j hj
          have hjr : j ≠ r := Finset.ne_of_mem_erase hj
          rw [invExt_eq_inv G r w hjr hz]
          rfl
        rw [hsum]
        have hentry := congrFun (congrFun hmul ⟨i, hi⟩) ⟨z, hz⟩
        simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
        rw [hentry]
        by_cases hzi : z = i
        · have heq' : (⟨i, hi⟩ : {u : V // u ≠ r}) = ⟨z, hz⟩ := Subtype.ext hzi.symm
          simp [heq', hzi]
        · have hne' : (⟨i, hi⟩ : {u : V // u ≠ r}) ≠ ⟨z, hz⟩ := fun h =>
            hzi (congrArg Subtype.val h).symm
          simp [hzi, hne']
    simp_rw [hterm]
    simp
  ext i
  by_cases hi : i = r
  · rw [hi]
    have hsum1 : ∑ u : V, (laplacian G w *ᵥ y) u = 0 := sum_laplacian_mulVec G w y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum1 hx
    have heq : ∑ u ∈ Finset.univ.erase r, (laplacian G w *ᵥ y) u =
        ∑ u ∈ Finset.univ.erase r, x u :=
      Finset.sum_congr rfl fun u hu => hne u (Finset.ne_of_mem_erase hu)
    rw [heq] at hsum1
    have : (laplacian G w *ᵥ y) r + ∑ u ∈ Finset.univ.erase r, x u =
        x r + ∑ u ∈ Finset.univ.erase r, x u := by rw [hsum1, hx]
    exact add_right_cancel this
  · exact hne i hi

private lemma laplacian_mulVec_eq_zero_const {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (r : V) (w : G.edgeSet → F)
    (hdet : (reducedLaplacian G r w).det ≠ 0)
    (d : V → F) (hd : laplacian G w *ᵥ d = 0) :
    ∀ i : V, d i = d r := by
  let d' : {u : V // u ≠ r} → F := fun u => d u.1 - d r
  have hMd' : reducedLaplacian G r w *ᵥ d' = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, d']
    have hsum : ∑ j : {u : V // u ≠ r}, reducedLaplacian G r w i j * (d j.1 - d r) =
        ∑ j : V, laplacian G w i.1 j * (d j - d r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), sub_self, mul_zero, zero_add]
      symm
      refine Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) ?_
      intro j _
      rfl
    rw [hsum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, laplacian_row_sum, zero_mul, sub_zero]
    exact congrFun hd i.1
  have hd'0 : d' = 0 := by
    calc d' = (1 : Matrix _ _ F) *ᵥ d' := (Matrix.one_mulVec d').symm
      _ = ((reducedLaplacian G r w)⁻¹ * reducedLaplacian G r w) *ᵥ d' := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = (reducedLaplacian G r w)⁻¹ *ᵥ (reducedLaplacian G r w *ᵥ d') :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMd', Matrix.mulVec_zero]
  intro i
  by_cases hi : i = r
  · rw [hi]
  · have := congrFun hd'0 ⟨i, hi⟩
    exact sub_eq_zero.mp this

theorem effRes_root_indep {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (w : G.edgeSet → F) {r₁ r₂ : V}
    (hd₁ : (reducedLaplacian G r₁ w).det ≠ 0)
    (hd₂ : (reducedLaplacian G r₂ w).det ≠ 0)
    (u v : V) :
    effRes G r₁ w u v = effRes G r₂ w u v := by
  let x : V → F := fun z => (if z = u then 1 else 0) - (if z = v then 1 else 0)
  have hx : ∑ z : V, x z = 0 := by
    simp [x, Finset.sum_sub_distrib]
  let y₁ : V → F := fun i => ∑ z : V, invExt G r₁ w i z * x z
  let y₂ : V → F := fun i => ∑ z : V, invExt G r₂ w i z * x z
  have hxy : ∀ r : V, dotProduct x (fun i => ∑ z : V, invExt G r w i z * x z) =
      effRes G r w u v := by
    intro r
    have hy : ∀ i : V, ∑ z : V, invExt G r w i z * x z =
        invExt G r w i u - invExt G r w i v := by
      intro i
      simp only [x, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [dotProduct, hy, x, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, effRes]
    ring
  have hLy1 : laplacian G w *ᵥ y₁ = x := laplacian_mulVec_invExt G r₁ w hd₁ x hx
  have hLy2 : laplacian G w *ᵥ y₂ = x := laplacian_mulVec_invExt G r₂ w hd₂ x hx
  have hdiff : laplacian G w *ᵥ (y₁ - y₂) = 0 := by
    rw [Matrix.mulVec_sub, hLy1, hLy2, sub_self]
  have hconst : ∀ i : V, (y₁ - y₂) i = (y₁ - y₂) r₁ :=
    laplacian_mulVec_eq_zero_const G r₁ w hd₁ (y₁ - y₂) hdiff
  have hdot : dotProduct x (y₁ - y₂) = 0 := by
    simp only [dotProduct]
    calc ∑ i : V, x i * (y₁ - y₂) i
        = ∑ i : V, x i * (y₁ - y₂) r₁ := Finset.sum_congr rfl fun i _ => by rw [hconst i]
      _ = (∑ i : V, x i) * (y₁ - y₂) r₁ := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hx, zero_mul]
  have hsub : effRes G r₁ w u v - effRes G r₂ w u v = 0 := by
    rw [← hxy r₁, ← hxy r₂, ← dotProduct_sub, hdot]
  exact sub_eq_zero.mp hsub

lemma edgeEffRes_root_indep {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) (w : G.edgeSet → F) {r₁ r₂ : V}
    (hd₁ : (reducedLaplacian G r₁ w).det ≠ 0)
    (hd₂ : (reducedLaplacian G r₂ w).det ≠ 0)
    (e : G.edgeSet) :
    edgeEffRes G r₁ w e = edgeEffRes G r₂ w e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    exact effRes_root_indep G w hd₁ hd₂ u v

end RootIndep

/-! ### Section 3: Row-`v` Extraction & Kron Reduction -/

section Kron

private lemma chordal_scaled_weights_mem_aux
    {F : Type} [Field F]
    (E : LocalRealEval F) (K : Subfield F) (c : F) (hc : c ≠ 0)
    (hPosDet : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.Connected → ∀ (k : W) (w : H.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → (reducedLaplacian H k w).det ≠ 0)
    (hPosSub : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.Connected → ∀ (k : W) (w : H.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → ∀ (P : {u : W // u ≠ k} → Prop),
      (((reducedLaplacian H k w)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0) :
    ∀ n : ℕ, 2 ≤ n → ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → IsChordal G →
      ∀ (r : V) (w : G.edgeSet → F), (∀ e, IsPosReal E (w e)) →
      (∀ e : G.edgeSet, c⁻¹ * edgeEffRes G r w e ∈ K) →
      ∀ e : G.edgeSet, c * w e ∈ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ G hcard hG hC r w hw hmem
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_localRealEval E
    by_cases hcard2 : n = 2
    · -- Base case: |V| = 2
      intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := he
        have huv : u ≠ v := hadj.ne
        have hdet_r : (reducedLaplacian G r w).det ≠ 0 := hPosDet G hG r w hw
        have hdet_u : (reducedLaplacian G u w).det ≠ 0 := hPosDet G hG u w hw
        have hmem_u : c⁻¹ * effRes G u w u v ∈ K := by
          have := hmem ⟨s(u, v), he⟩
          rwa [edgeEffRes_root_indep G w hdet_r hdet_u ⟨s(u, v), he⟩] at this
        have hall : ∀ z : V, z = u ∨ z = v := by
          have hpair : ({u, v} : Finset V).card = Fintype.card V := by
            rw [Finset.card_pair huv, hcard, hcard2]
          have huniv : ({u, v} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ hpair
          intro z
          have hz : z ∈ ({u, v} : Finset V) := by rw [huniv]; exact Finset.mem_univ z
          simpa using hz
        have huniq : ∀ x : {z : V // z ≠ u}, x = ⟨v, huv.symm⟩ := by
          intro x
          apply Subtype.ext
          exact (hall x.1).resolve_left x.2
        have hLvv : reducedLaplacian G u w ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ = w ⟨s(u, v), he⟩ := by
          simp only [reducedLaplacian, Matrix.submatrix_apply, laplacian, Matrix.of_apply,
            ↓reduceIte]
          have huniv : (Finset.univ : Finset V) = {u, v} :=
            (Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard, hcard2])).symm
          rw [huniv, Finset.sum_pair huv, edgeWeight_self, add_zero, edgeWeight_symm]
          simp [edgeWeight, hadj]
        have hmul1 : reducedLaplacian G u w ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ *
            (reducedLaplacian G u w)⁻¹ ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ = 1 := by
          have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (reducedLaplacian G u w)
            (isUnit_iff_ne_zero.mpr hdet_u)) ⟨v, huv.symm⟩) ⟨v, huv.symm⟩
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hm
          have hsum_single : ∑ x : {z : V // z ≠ u},
              reducedLaplacian G u w ⟨v, huv.symm⟩ x *
                (reducedLaplacian G u w)⁻¹ x ⟨v, huv.symm⟩ =
              reducedLaplacian G u w ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ *
                (reducedLaplacian G u w)⁻¹ ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ := by
            rw [Finset.sum_eq_single ⟨v, huv.symm⟩]
            · intro x _ hx; exact absurd (huniq x) hx
            · intro h; exact absurd (Finset.mem_univ _) h
          rwa [hsum_single] at hm
        have hinv_vv : (reducedLaplacian G u w)⁻¹ ⟨v, huv.symm⟩ ⟨v, huv.symm⟩ =
            (w ⟨s(u, v), he⟩)⁻¹ := by
          rw [hLvv] at hmul1
          exact eq_inv_of_mul_eq_one_right hmul1
        have heff : effRes G u w u v = (w ⟨s(u, v), he⟩)⁻¹ := by
          rw [effRes, invExt_eq_zero_left, invExt_eq_zero_left, invExt_eq_zero_right,
            invExt_eq_inv G u w huv.symm huv.symm, hinv_vv]
          ring
        rw [heff] at hmem_u
        have hinv_mem : (c⁻¹ * (w ⟨s(u, v), he⟩)⁻¹)⁻¹ ∈ K := K.inv_mem hmem_u
        have heq : (c⁻¹ * (w ⟨s(u, v), he⟩)⁻¹)⁻¹ = c * w ⟨s(u, v), he⟩ := by
          rw [mul_inv, inv_inv, inv_inv, mul_comm]
        rwa [heq] at hinv_mem
    · -- Inductive step: 3 ≤ n
      have hcardV2 : 2 ≤ Fintype.card V := by omega
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rcases @exists_simplicial_of_isChordal V _ _ hneV G hC with ⟨v, hv⟩
      rcases exists_adj_of_connected hG hcardV2 v with ⟨k, hvk⟩
      have hdet_r : (reducedLaplacian G r w).det ≠ 0 := hPosDet G hG r w hw
      have hdet_k : (reducedLaplacian G k w).det ≠ 0 := hPosDet G hG k w hw
      have hmem_k : ∀ e : G.edgeSet, c⁻¹ * edgeEffRes G k w e ∈ K := by
        intro e
        have := hmem e
        rwa [edgeEffRes_root_indep G w hdet_r hdet_k e] at this
      let M := reducedLaplacian G k w
      let Smat := M⁻¹
      have hMS : M * Smat = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_k)
      have hSsym : ∀ a b : {u : V // u ≠ k}, Smat a b = Smat b a := fun a b => by
        have h1 := invExt_symm G k w a.1 b.1
        rw [invExt_eq_inv G k w a.2 b.2, invExt_eq_inv G k w b.2 a.2] at h1
        exact h1
      -- Define Q' = {v} ∪ (N(v) \ {k}) inside {u // u ≠ k}
      let Q' : {u : V // u ≠ k} → Prop := fun u => u.1 = v ∨ G.Adj v u.1
      let v' : {u : V // u ≠ k} := ⟨v, hvk.ne⟩
      have hv'Q : Q' v' := Or.inl rfl
      let SQ : Matrix {x : {u : V // u ≠ k} // Q' x} {x : {u : V // u ≠ k} // Q' x} F :=
        Smat.submatrix Subtype.val Subtype.val
      -- Step 1: c⁻¹ * SQ x y ∈ K for all x, y ∈ Q'
      have hS_formula : ∀ a b : {u : V // u ≠ k},
          Smat a b = (2 : F)⁻¹ * (effRes G k w a.1 k + effRes G k w b.1 k - effRes G k w a.1 b.1) := by
        intro a b
        have ha : effRes G k w a.1 k = Smat a a := by
          rw [effRes, invExt_eq_inv G k w a.2 a.2, invExt_eq_zero_left,
            invExt_eq_zero_right, invExt_eq_zero_left]
          ring
        have hb : effRes G k w b.1 k = Smat b b := by
          rw [effRes, invExt_eq_inv G k w b.2 b.2, invExt_eq_zero_left,
            invExt_eq_zero_right, invExt_eq_zero_left]
          ring
        have hab : effRes G k w a.1 b.1 = Smat a a + Smat b b - Smat a b - Smat b a := by
          rw [effRes, invExt_eq_inv G k w a.2 a.2, invExt_eq_inv G k w b.2 b.2,
            invExt_eq_inv G k w a.2 b.2, invExt_eq_inv G k w b.2 a.2]
        rw [ha, hb, hab, hSsym b a]
        field_simp [h2]
        ring
      have hQ_adj_k : ∀ x : {x : {u : V // u ≠ k} // Q' x}, G.Adj x.1.1 k := by
        intro x
        rcases x.2 with hxv | hxv
        · rw [hxv]; exact hvk
        · exact hv x.1.1 k hxv hvk x.1.2
      have hQ_eff_mem : ∀ x y : {x : {u : V // u ≠ k} // Q' x},
          c⁻¹ * effRes G k w x.1.1 y.1.1 ∈ K := by
        intro x y
        by_cases hxy : x.1.1 = y.1.1
        · rw [hxy, effRes_self, mul_zero]; exact K.zero_mem
        · have hadj : G.Adj x.1.1 y.1.1 := by
            rcases x.2 with hxv | hxv
            · rcases y.2 with hyv | hyv
              · exact absurd (hxv.trans hyv.symm) hxy
              · rw [hxv]; exact hyv
            · rcases y.2 with hyv | hyv
              · rw [hyv]; exact hxv.symm
              · exact hv x.1.1 y.1.1 hxv hyv hxy
          exact hmem_k ⟨s(x.1.1, y.1.1), hadj⟩
      have hSQ_mem : ∀ x y : {x : {u : V // u ≠ k} // Q' x}, c⁻¹ * SQ x y ∈ K := by
        intro x y
        change c⁻¹ * Smat x.1 y.1 ∈ K
        rw [hS_formula x.1 y.1]
        have hrew : c⁻¹ * ((2 : F)⁻¹ *
            (effRes G k w x.1.1 k + effRes G k w y.1.1 k - effRes G k w x.1.1 y.1.1)) =
            (2 : F)⁻¹ * (c⁻¹ * effRes G k w x.1.1 k + c⁻¹ * effRes G k w y.1.1 k -
              c⁻¹ * effRes G k w x.1.1 y.1.1) := by ring
        rw [hrew]
        have h2inv : (2 : F)⁻¹ ∈ K := by
          have h2K : (2 : F) ∈ K := by
            rw [← one_add_one_eq_two]
            exact K.add_mem K.one_mem K.one_mem
          exact K.inv_mem h2K
        have hxK : c⁻¹ * effRes G k w x.1.1 k ∈ K := hmem_k ⟨s(x.1.1, k), hQ_adj_k x⟩
        have hyK : c⁻¹ * effRes G k w y.1.1 k ∈ K := hmem_k ⟨s(y.1.1, k), hQ_adj_k y⟩
        exact K.mul_mem h2inv (K.sub_mem (K.add_mem hxK hyK) (hQ_eff_mem x y))
      -- Step 2: Invert SQ inside K
      have hSQ_det : SQ.det ≠ 0 := by convert hPosSub G hG k w hw Q'
      have hSQ_inv_mem : ∀ x y : {x : {u : V // u ≠ k} // Q' x}, c * SQ⁻¹ x y ∈ K :=
        inv_smul_mem_subfield K hc SQ hSQ_mem hSQ_det
      -- Step 3: 3-line row-v extraction
      have hMv_zero : ∀ z : {u : V // u ≠ k}, ¬ Q' z → M v' z = 0 := by
        intro z hz
        have hzv : v ≠ z.1 := fun h => hz (Or.inl h.symm)
        have hna : ¬ G.Adj v z.1 := fun h => hz (Or.inr h)
        simp [M, reducedLaplacian, laplacian, v', hzv, edgeWeight, hna]
      let row_v : {x : {u : V // u ≠ k} // Q' x} → F := fun x => M v' x.1
      have hrow_mul : row_v ᵥ* SQ = fun y => if (⟨v', hv'Q⟩ : {x // Q' x}) = y then 1 else 0 := by
        ext y
        simp only [Matrix.vecMul, dotProduct, row_v, SQ, Matrix.submatrix_apply]
        have hsum : ∑ x : {x : {u : V // u ≠ k} // Q' x}, M v' x.1 * Smat x.1 y.1 =
            ∑ z : {u : V // u ≠ k}, M v' z * Smat z y.1 := by
          rw [← Finset.sum_subtype (Finset.univ.filter Q') (by simp) (fun z => M v' z * Smat z y.1)]
          exact Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => by
            have hnz : ¬ Q' z := by simpa using hz
            rw [hMv_zero z hnz, zero_mul]
        rw [hsum]
        have hentry := congrFun (congrFun hMS v') y.1
        simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
        rw [hentry]
        by_cases hvy : v' = y.1
        · have heq : (⟨v', hv'Q⟩ : {x // Q' x}) = y := Subtype.ext hvy
          rw [if_pos hvy, if_pos heq]
        · have hne : (⟨v', hv'Q⟩ : {x // Q' x}) ≠ y := fun h => hvy (congrArg Subtype.val h)
          rw [if_neg hvy, if_neg hne]
      have hrow_eq : ∀ z : {x : {u : V // u ≠ k} // Q' x}, M v' z.1 = SQ⁻¹ ⟨v', hv'Q⟩ z := by
        intro z
        have h1 : (row_v ᵥ* SQ) ᵥ* SQ⁻¹ = row_v := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv SQ (isUnit_iff_ne_zero.mpr hSQ_det),
            Matrix.vecMul_one]
        have h2 := congrFun h1 z
        rw [hrow_mul] at h2
        simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h2
        exact h2.symm
      -- Extract c * d_v ∈ K and c * edgeWeight G w v u ∈ K for all u
      let dv : F := laplacian G w v v
      have hdv_pos : IsPosReal E dv := by
        have hsum : dv = ∑ z ∈ Finset.univ.filter (G.Adj v), edgeWeight G w v z := by
          simp only [dv, laplacian, Matrix.of_apply, ↓reduceIte]
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => by
            have hna : ¬ G.Adj v z := by simpa using hz
            simp [edgeWeight, hna]
        rw [hsum]
        refine isPosReal_sum ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk⟩⟩ fun z hz => ?_
        have hadj : G.Adj v z := (Finset.mem_filter.mp hz).2
        simpa [edgeWeight, hadj] using hw ⟨s(v, z), hadj⟩
      have hdv_ne : dv ≠ 0 := isPosReal_ne_zero hdv_pos
      have hcdv_mem : c * dv ∈ K := by
        have := hSQ_inv_mem ⟨v', hv'Q⟩ ⟨v', hv'Q⟩
        rw [← hrow_eq ⟨v', hv'Q⟩] at this
        exact this
      have hinc_ne_k : ∀ u : V, u ≠ k → c * edgeWeight G w v u ∈ K := by
        intro u huk
        by_cases huv : G.Adj v u
        · let u' : {x : V // x ≠ k} := ⟨u, huk⟩
          have hu'Q : Q' u' := Or.inr huv
          have hmem_neg := hSQ_inv_mem ⟨v', hv'Q⟩ ⟨u', hu'Q⟩
          rw [← hrow_eq ⟨u', hu'Q⟩] at hmem_neg
          have hMvu : M v' u' = -edgeWeight G w v u := by
            simp [M, reducedLaplacian, laplacian, huv.ne, v', u']
          rw [hMvu, mul_neg] at hmem_neg
          simpa using K.neg_mem hmem_neg
        · simp [edgeWeight, huv, K.zero_mem]
      have hinc : ∀ u : V, c * edgeWeight G w v u ∈ K := by
        intro u
        by_cases huk : u = k
        · rw [huk]
          have hdv_eq : dv = edgeWeight G w v k + ∑ z ∈ Finset.univ.erase k, edgeWeight G w v z := by
            simp only [dv, laplacian, Matrix.of_apply, ↓reduceIte]
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
          have hcw : c * edgeWeight G w v k =
              c * dv - ∑ z ∈ Finset.univ.erase k, c * edgeWeight G w v z := by
            rw [hdv_eq, mul_add, Finset.mul_sum, add_sub_cancel_right]
          rw [hcw]
          exact K.sub_mem hcdv_mem (K.sum_mem fun z hz => hinc_ne_k z (Finset.ne_of_mem_erase hz))
        · exact hinc_ne_k u huk
      -- Step 4: Kron reduction on V' = {u : V // u ≠ v}
      let V' := {u : V // u ≠ v}
      let G' : SimpleGraph V' := G.induce {u : V | u ≠ v}
      have hcardV' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h1, hcard]
      have hG'_conn : G'.Connected := connected_induce_ne_of_isSimplicial hG hcardV2 hv
      have hG'_chord : IsChordal G' := isChordal_induce hC {u : V | u ≠ v}
      let k' : V' := ⟨k, hvk.ne.symm⟩
      let kronW : V' → V' → F := fun u₁ u₂ =>
        edgeWeight G w u₁.1 u₂.1 + edgeWeight G w v u₁.1 * edgeWeight G w v u₂.1 / dv
      have hkronW_symm : ∀ u₁ u₂ : V', kronW u₁ u₂ = kronW u₂ u₁ := fun u₁ u₂ => by
        simp only [kronW]
        rw [edgeWeight_symm G w u₁.1 u₂.1, mul_comm (edgeWeight G w v u₁.1)]
      let w' : G'.edgeSet → F := fun e => Sym2.lift ⟨kronW, hkronW_symm⟩ e.1
      have hw'_pos : ∀ e : G'.edgeSet, IsPosReal E (w' e) := by
        intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u₁ u₂ =>
          have hadj12 : G.Adj u₁.1 u₂.1 := he
          change IsPosReal E (edgeWeight G w u₁.1 u₂.1 +
            edgeWeight G w v u₁.1 * edgeWeight G w v u₂.1 / dv)
          have h1 : IsPosReal E (edgeWeight G w u₁.1 u₂.1) := by
            simpa [edgeWeight, hadj12] using hw ⟨s(u₁.1, u₂.1), hadj12⟩
          by_cases hvu₁ : G.Adj v u₁.1
          · by_cases hvu₂ : G.Adj v u₂.1
            · have ha1 : IsPosReal E (edgeWeight G w v u₁.1) := by
                simpa [edgeWeight, hvu₁] using hw ⟨s(v, u₁.1), hvu₁⟩
              have ha2 : IsPosReal E (edgeWeight G w v u₂.1) := by
                simpa [edgeWeight, hvu₂] using hw ⟨s(v, u₂.1), hvu₂⟩
              exact isPosReal_add h1 (isPosReal_div (isPosReal_mul ha1 ha2) hdv_pos)
            · have h0 : edgeWeight G w v u₂.1 = 0 := by simp [edgeWeight, hvu₂]
              rw [h0, mul_zero, zero_div, add_zero]
              exact h1
          · have h0 : edgeWeight G w v u₁.1 = 0 := by simp [edgeWeight, hvu₁]
            rw [h0, zero_mul, zero_div, add_zero]
            exact h1
      have hedgeWeight' : ∀ u₁ u₂ : V', u₁ ≠ u₂ →
          edgeWeight G' w' u₁ u₂ = kronW u₁ u₂ := by
        intro u₁ u₂ hne
        by_cases hadj : G'.Adj u₁ u₂
        · simp [edgeWeight, hadj, w']
        · have hna : ¬ G.Adj u₁.1 u₂.1 := hadj
          have hne' : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
          have hnotboth : ¬ G.Adj v u₁.1 ∨ ¬ G.Adj v u₂.1 := by
            by_contra hboth
            push Not at hboth
            exact hna (hv u₁.1 u₂.1 hboth.1 hboth.2 hne')
          simp only [edgeWeight, hadj, ↓reduceDIte, kronW, hna]
          rcases hnotboth with h1 | h2
          · simp [h1]
          · simp [h2]
      have hschur : ∀ u₁ u₂ : V',
          laplacian G' w' u₁ u₂ =
            laplacian G w u₁.1 u₂.1 - laplacian G w u₁.1 v * laplacian G w v u₂.1 / dv := by
        intro u₁ u₂
        by_cases h12 : u₁ = u₂
        · subst h12
          simp only [laplacian, Matrix.of_apply, ↓reduceIte, u₁.2, u₁.2.symm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁), edgeWeight_self, zero_add]
          have hsum_eq : ∑ z ∈ Finset.univ.erase u₁, edgeWeight G' w' u₁ z =
              ∑ z ∈ Finset.univ.erase u₁,
                (edgeWeight G w u₁.1 z.1 + edgeWeight G w v u₁.1 * edgeWeight G w v z.1 / dv) :=
            Finset.sum_congr rfl fun z hz => hedgeWeight' u₁ z (Finset.ne_of_mem_erase hz).symm
          rw [hsum_eq, Finset.sum_add_distrib]
          have hsum1 : ∑ z ∈ Finset.univ.erase u₁, edgeWeight G w u₁.1 z.1 =
              (∑ z : V, edgeWeight G w u₁.1 z) - edgeWeight G w v u₁.1 := by
            have hfull : ∑ z : V, edgeWeight G w u₁.1 z =
                edgeWeight G w u₁.1 v + ∑ z : V', edgeWeight G w u₁.1 z.1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
              congr 1
              refine Finset.sum_bij (fun z hz => ⟨z, Finset.ne_of_mem_erase hz⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ => rfl)
            have herase : ∑ z : V', edgeWeight G w u₁.1 z.1 =
                ∑ z ∈ Finset.univ.erase u₁, edgeWeight G w u₁.1 z.1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁), edgeWeight_self, zero_add]
            rw [hfull, herase, edgeWeight_symm G w u₁.1 v, add_sub_cancel_left]
          have hsum2 : ∑ z ∈ Finset.univ.erase u₁,
              edgeWeight G w v u₁.1 * edgeWeight G w v z.1 / dv =
              edgeWeight G w v u₁.1 * (dv - edgeWeight G w v u₁.1) / dv := by
            have hdv_split : dv = edgeWeight G w v u₁.1 +
                ∑ z ∈ Finset.univ.erase u₁, edgeWeight G w v z.1 := by
              have hfull : dv = ∑ z : V', edgeWeight G w v z.1 := by
                simp only [dv, laplacian, Matrix.of_apply, ↓reduceIte]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), edgeWeight_self, zero_add]
                refine Finset.sum_bij (fun z hz => ⟨z, Finset.ne_of_mem_erase hz⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                  (fun _ _ => rfl)
              rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ u₁)]
            have hpull : ∑ z ∈ Finset.univ.erase u₁,
                edgeWeight G w v u₁.1 * edgeWeight G w v z.1 / dv =
                edgeWeight G w v u₁.1 * (∑ z ∈ Finset.univ.erase u₁, edgeWeight G w v z.1) / dv := by
              simp_rw [mul_div_assoc]
              rw [← Finset.mul_sum, ← Finset.sum_div]
            rw [hpull, hdv_split, add_sub_cancel_left]
          rw [hsum1, hsum2, edgeWeight_symm G w u₁.1 v]
          field_simp [hdv_ne]
          ring
        · have h12' : u₁.1 ≠ u₂.1 := fun h => h12 (Subtype.ext h)
          simp only [laplacian, Matrix.of_apply, h12, h12', u₁.2, u₂.2.symm, ↓reduceIte]
          rw [hedgeWeight' u₁ u₂ h12]
          simp only [kronW, edgeWeight_symm G w u₁.1 v]
          ring
      -- Verify M' * S' = 1
      let I' := {u : V' // u ≠ k'}
      let ι : I' → {u : V // u ≠ k} := fun u => ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩
      let M' := reducedLaplacian G' k' w'
      let S' : Matrix I' I' F := Matrix.of fun a b => Smat (ι a) (ι b)
      have hM'S' : M' * S' = 1 := by
        ext a b
        simp only [Matrix.mul_apply, M', reducedLaplacian, Matrix.submatrix_apply, S',
          Matrix.of_apply]
        have hsum_split : ∀ (f : {u : V // u ≠ k} → F),
            ∑ z : I', f (ι z) = (∑ x : {u : V // u ≠ k}, f x) - f v' := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v'), add_sub_cancel_left]
          refine Finset.sum_bij
            (fun z _ => ι z)
            (fun z _ => Finset.mem_erase.mpr ⟨fun h => z.1.2 (congrArg Subtype.val h),
              Finset.mem_univ _⟩)
            (fun z₁ _ z₂ _ h => by
              have h' : z₁.1.1 = z₂.1.1 := congrArg (Subtype.val : {u : V // u ≠ k} → V) h
              exact Subtype.ext (Subtype.ext h'))
            (fun x hx => by
              have hxv : x.1 ≠ v := fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)
              exact ⟨⟨⟨x.1, hxv⟩, fun h => x.2 (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have h1 : ∑ z : I', laplacian G' w' a.1 z.1 * Smat (ι z) (ι b) =
            (∑ z : I', M (ι a) (ι z) * Smat (ι z) (ι b)) -
              (M (ι a) v' / dv) * (∑ z : I', M v' (ι z) * Smat (ι z) (ι b)) := by
          have hterm : ∀ z : I', laplacian G' w' a.1 z.1 * Smat (ι z) (ι b) =
              M (ι a) (ι z) * Smat (ι z) (ι b) -
                (M (ι a) v' / dv) * (M v' (ι z) * Smat (ι z) (ι b)) := by
            intro z
            rw [hschur a.1 z.1]
            change (M (ι a) (ι z) - M (ι a) v' * M v' (ι z) / dv) * Smat (ι z) (ι b) = _
            ring
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1]
        have hS1 : ∑ z : I', M (ι a) (ι z) * Smat (ι z) (ι b) =
            (if ι a = ι b then 1 else 0) - M (ι a) v' * Smat v' (ι b) := by
          rw [hsum_split (fun x => M (ι a) x * Smat x (ι b))]
          have hentry := congrFun (congrFun hMS (ι a)) (ι b)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
          rw [hentry]
        have hS2 : ∑ z : I', M v' (ι z) * Smat (ι z) (ι b) = - (dv * Smat v' (ι b)) := by
          rw [hsum_split (fun x => M v' x * Smat x (ι b))]
          have hentry := congrFun (congrFun hMS v') (ι b)
          have hvb : v' ≠ ι b := fun h => b.1.2 (congrArg Subtype.val h).symm
          simp only [Matrix.mul_apply, Matrix.one_apply, hvb, ↓reduceIte] at hentry
          rw [hentry, zero_sub]
          rfl
        rw [hS1, hS2]
        have hab_iff : ι a = ι b ↔ a = b := by
          constructor
          · intro h
            have h' : a.1.1 = b.1.1 := congrArg (Subtype.val : {u : V // u ≠ k} → V) h
            exact Subtype.ext (Subtype.ext h')
          · intro h; rw [h]
        simp only [hab_iff, Matrix.one_apply]
        field_simp [hdv_ne]
        ring
      have hdet_M' : M'.det ≠ 0 := hPosDet G' hG'_conn k' w' hw'_pos
      have hM'inv : M'⁻¹ = S' := by
        calc M'⁻¹ = M'⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = M'⁻¹ * (M' * S') := by rw [hM'S']
          _ = (M'⁻¹ * M') * S' := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * S' := by rw [Matrix.nonsing_inv_mul M' (isUnit_iff_ne_zero.mpr hdet_M')]
          _ = S' := Matrix.one_mul _
      have hinvExt' : ∀ u₁ u₂ : V', invExt G' k' w' u₁ u₂ = invExt G k w u₁.1 u₂.1 := by
        intro u₁ u₂
        have h1 : (u₁ ≠ k') ↔ (u₁.1 ≠ k) :=
          ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
        have h2 : (u₂ ≠ k') ↔ (u₂.1 ≠ k) :=
          ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
        by_cases hu₁ : u₁ ≠ k'
        · by_cases hu₂ : u₂ ≠ k'
          · rw [invExt_eq_inv G' k' w' hu₁ hu₂, invExt_eq_inv G k w (h1.mp hu₁) (h2.mp hu₂)]
            exact congrFun (congrFun hM'inv ⟨u₁, hu₁⟩) ⟨u₂, hu₂⟩
          · push Not at hu₂
            rw [hu₂, invExt_eq_zero_right, show k'.1 = k from rfl, invExt_eq_zero_right]
        · push Not at hu₁
          rw [hu₁, invExt_eq_zero_left, show k'.1 = k from rfl, invExt_eq_zero_left]
      have hmem' : ∀ e' : G'.edgeSet, c⁻¹ * edgeEffRes G' k' w' e' ∈ K := by
        intro e'
        rcases e' with ⟨e', he'⟩
        induction e' using Sym2.ind with
        | _ u₁ u₂ =>
          have heff : effRes G' k' w' u₁ u₂ = effRes G k w u₁.1 u₂.1 := by
            simp only [effRes, hinvExt']
          change c⁻¹ * effRes G' k' w' u₁ u₂ ∈ K
          rw [heff]
          exact hmem_k ⟨s(u₁.1, u₂.1), he'⟩
      -- Apply IH to G'
      have hIH : ∀ e' : G'.edgeSet, c * w' e' ∈ K :=
        ih (n - 1) (by omega) (by omega) G' hcardV' hG'_conn hG'_chord k' w' hw'_pos hmem'
      -- Recover c * w e ∈ K for every e ∈ G.edgeSet
      intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u₁ u₂ =>
        have hadj12 : G.Adj u₁ u₂ := he
        by_cases hu₁ : u₁ = v
        · subst hu₁
          have := hinc u₂
          simpa [edgeWeight, hadj12] using this
        · by_cases hu₂ : u₂ = v
          · subst hu₂
            have := hinc u₁
            rw [edgeWeight_symm] at this
            simpa [edgeWeight, hadj12] using this
          · let u₁' : V' := ⟨u₁, hu₁⟩
            let u₂' : V' := ⟨u₂, hu₂⟩
            have hcw' : c * w' ⟨s(u₁', u₂'), hadj12⟩ ∈ K := hIH ⟨s(u₁', u₂'), hadj12⟩
            have hw'val : w' ⟨s(u₁', u₂'), hadj12⟩ =
                w ⟨s(u₁, u₂), he⟩ + edgeWeight G w v u₁ * edgeWeight G w v u₂ / dv := by
              change edgeWeight G w u₁ u₂ + edgeWeight G w v u₁ * edgeWeight G w v u₂ / dv = _
              congr 1
              simp [edgeWeight, hadj12]
            rw [hw'val, mul_add] at hcw'
            have hcorr_eq : c * (edgeWeight G w v u₁ * edgeWeight G w v u₂ / dv) =
                (c * edgeWeight G w v u₁) * (c * edgeWeight G w v u₂) / (c * dv) := by
              field_simp [hc, hdv_ne]
            have hcorr_mem : c * (edgeWeight G w v u₁ * edgeWeight G w v u₂ / dv) ∈ K := by
              rw [hcorr_eq]
              exact K.div_mem (K.mul_mem (hinc u₁) (hinc u₂)) hcdv_mem
            have hsub := K.sub_mem hcw' hcorr_mem
            rwa [add_sub_cancel_right] at hsub

theorem chordal_scaled_weights_mem
    {F : Type} [Field F]
    (E : LocalRealEval F) (K : Subfield F) (c : F) (hc : c ≠ 0)
    (hPosDet : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.Connected → ∀ (k : W) (w : H.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → (reducedLaplacian H k w).det ≠ 0)
    (hPosSub : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.Connected → ∀ (k : W) (w : H.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → ∀ (P : {u : W // u ≠ k} → Prop),
      (((reducedLaplacian H k w)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    (hG : G.Connected) (hC : IsChordal G)
    (r : V) (w : G.edgeSet → F) (hw : ∀ e, IsPosReal E (w e))
    (hmem : ∀ e : G.edgeSet, c⁻¹ * edgeEffRes G r w e ∈ K) :
    ∀ e : G.edgeSet, c * w e ∈ K :=
  chordal_scaled_weights_mem_aux E K c hc hPosDet hPosSub
    (Fintype.card V) hcard G rfl hG hC r w hw hmem

end Kron

/-! ### Section 4: Main Public Theorem `chordal_implies_homaloidal` -/

theorem chordal_implies_homaloidal
    (hKirchhoff : ∀ {W R : Type} [Fintype W] [DecidableEq W] [CommRing R]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → R),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Field F]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → F) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (hChartEval : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet), LocalRealEval (ChartField base))
    (hEdgePos : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (base e : G.edgeSet),
      IsPosReal (hChartEval base) (edgeCoordinate base e))
    (hPosDet : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Field F]
      (E : LocalRealEval F) (G : SimpleGraph W), G.Connected → ∀ (k : W) (w : G.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → (reducedLaplacian G k w).det ≠ 0)
    (hPosSub : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Field F]
      (E : LocalRealEval F) (G : SimpleGraph W), G.Connected → ∀ (k : W) (w : G.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → ∀ (P : {u : W // u ≠ k} → Prop),
      (((reducedLaplacian G k w)⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    (hPosEff : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Field F]
      (E : LocalRealEval F) (G : SimpleGraph W), G.Connected → ∀ (k : W) (w : G.edgeSet → F),
      (∀ e, IsPosReal E (w e)) → ∀ {u v : W}, u ≠ v → effRes G k w u v ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : chordal G) :
    treePolynomialHomaloidal G := by
  let _ := @hKirchhoff
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let v₀ : Fin n := ⟨0, by omega⟩
  rcases exists_adj_of_connected hG hcard v₀ with ⟨v₁, h01⟩
  let base : G.edgeSet := ⟨s(v₀, v₁), h01⟩
  let E : LocalRealEval (ChartField base) := hChartEval base
  let w : G.edgeSet → ChartField base := edgeCoordinate base
  have hw : ∀ e, IsPosReal E (w e) := hEdgePos base
  have hdet : (reducedLaplacian G v₀ w).det ≠ 0 := hPosDet E G hG v₀ w hw
  let c : ChartField base := edgeEffRes G v₀ w base
  have hc : c ≠ 0 := hPosEff E G hG v₀ w hw h01.ne
  have hgrad : ∀ e : G.edgeSet, treeGradient base e =
      (reducedLaplacian G v₀ w).det * edgeEffRes G v₀ w e := fun e => by
    rw [treeGradient_eq_treeGrad]
    exact hTreeGrad G v₀ w e hdet
  refine ⟨base, ?_, ?_⟩
  · rw [hgrad base]
    exact mul_ne_zero hdet hc
  · let L : IntermediateField ℂ (ChartField base) :=
      IntermediateField.adjoin ℂ
        (Set.range fun e : G.edgeSet => treeGradient base e / treeGradient base base)
    have hmem : ∀ e : G.edgeSet, c⁻¹ * edgeEffRes G v₀ w e ∈ L.toSubfield := by
      intro e
      have hgen : treeGradient base e / treeGradient base base ∈ L :=
        IntermediateField.subset_adjoin ℂ _ ⟨e, rfl⟩
      have hratio : treeGradient base e / treeGradient base base = c⁻¹ * edgeEffRes G v₀ w e := by
        rw [hgrad e, hgrad base]
        change ((reducedLaplacian G v₀ w).det * edgeEffRes G v₀ w e) /
          ((reducedLaplacian G v₀ w).det * c) = c⁻¹ * edgeEffRes G v₀ w e
        field_simp [hdet, hc]
      rwa [hratio] at hgen
    have hscaled : ∀ e : G.edgeSet, c * w e ∈ L.toSubfield :=
      chordal_scaled_weights_mem E L.toSubfield c hc
        (fun H hH k w' hw' => hPosDet E H hH k w' hw')
        (fun H hH k w' hw' P => hPosSub E H hH k w' hw' P)
        G hcard hG ((chordal_iff_isChordal G).mp hC) v₀ w hw hmem
    have hc_mem : c ∈ L.toSubfield := by
      have hbase : w base = 1 := by simp [w, edgeCoordinate]
      simpa [hbase] using hscaled base
    have hw_mem : ∀ e : G.edgeSet, w e ∈ L := by
      intro e
      have hdiv : (c * w e) / c ∈ L.toSubfield := L.toSubfield.div_mem (hscaled e) hc_mem
      have heq : (c * w e) / c = w e := by field_simp [hc]
      rw [heq] at hdiv
      exact hdiv
    -- Every polynomial in MvPolynomial {e : G.edgeSet // e ≠ base} ℂ maps into L
    let A := MvPolynomial {e : G.edgeSet // e ≠ base} ℂ
    have hpoly : ∀ p : A, algebraMap A (ChartField base) p ∈ L := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have hcomp : algebraMap A (ChartField base) (MvPolynomial.C a) =
            algebraMap ℂ (ChartField base) a :=
          (IsScalarTower.algebraMap_apply ℂ A (ChartField base) a).symm
        rw [hcomp]
        exact L.algebraMap_mem a
      | add p q hp hq =>
        rw [map_add]
        exact L.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        have hX : algebraMap A (ChartField base) (MvPolynomial.X i) = w i.1 := by
          simp only [w, edgeCoordinate, dif_neg i.2]
          rfl
        rw [hX]
        exact L.mul_mem hp (hw_mem i.1)
    rw [eq_top_iff]
    intro x _
    rcases IsFractionRing.div_surjective (A := A) x with ⟨p, q, _, rfl⟩
    exact L.div_mem (hpoly p) (hpoly q)

end OMA_2402.Mod2

end Mod2Section

section Mod3Section

open scoped BigOperators Matrix Classical
open OMA_2402

namespace OMA_2402.Mod3

/-! ### Shared helpers for `treePoly`, `treeGrad`, and `psiMap` -/

private lemma map_treePoly {V R S : Type*} [Fintype V] [CommRing R] [CommRing S]
    (G : SimpleGraph V) (φ : R →+* S) (w : G.edgeSet → R) :
    φ (treePoly G w) = treePoly G (fun e => φ (w e)) := by
  classical
  unfold treePoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_prod]

private lemma map_treeGrad {V R S : Type*} [Fintype V] [CommRing R] [CommRing S]
    (G : SimpleGraph V) (φ : R →+* S) (w : G.edgeSet → R) (e : G.edgeSet) :
    φ (treeGrad G w e) = treeGrad G (fun a => φ (w a)) e := by
  classical
  unfold treeGrad
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_prod]

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : WithTop ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_treePoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (treePoly G : (G.edgeSet → ℝ) → ℝ) := by
  classical
  unfold treePoly
  refine ContDiff.sum fun T _ => contDiff_finset_prod _ _ fun e _ => ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet => ℝ) e).contDiff

private lemma contDiff_treeGrad {V : Type*} [Fintype V] (G : SimpleGraph V) (e : G.edgeSet) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : G.edgeSet → ℝ => treeGrad G x e) := by
  classical
  unfold treeGrad
  refine ContDiff.sum fun T _ => contDiff_finset_prod _ _ fun a _ => ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet => ℝ) a).contDiff

private lemma contDiffAt_psiMap {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x : G.edgeSet → ℝ} (hx : treePoly G x ≠ 0) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (psiMap G) x := by
  refine contDiffAt_pi.mpr fun e => ?_
  exact (contDiff_treeGrad G e).contDiffAt.div (contDiff_treePoly G).contDiffAt hx

private lemma continuousAt_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Nonzero Multivariate Polynomials on Real Open Sets -/

private lemma mvPolynomial_fin_ne_zero_on_real_open :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      ∀ (U : Set (Fin n → ℝ)), IsOpen U → U.Nonempty →
        ∃ x ∈ U, MvPolynomial.eval (fun i => (x i : ℂ)) P ≠ 0
  | 0, P, hP, U, _, ⟨x, hx⟩ => by
    refine ⟨x, hx, ?_⟩
    have hPeq : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
      simp
    have hc : MvPolynomial.coeff 0 P ≠ 0 := by
      intro hc0
      apply hP
      rw [hPeq, hc0, map_zero]
    rw [hPeq, MvPolynomial.eval_C]
    exact hc
  | n + 1, P, hP, U, hU, ⟨x₀, hx₀⟩ => by
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q ≠ 0 := by
      intro hQ0
      apply hP
      exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simp [Q, hQ0])
    have hd_exists : ∃ d : ℕ, Q.coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hQ
      exact Polynomial.ext fun d => by simp [hall d]
    obtain ⟨d, hd⟩ := hd_exists
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let V : Set (Fin n → ℝ) := Metric.ball (fun j : Fin n => x₀ j.succ) ε
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hV_ne : V.Nonempty := ⟨fun j => x₀ j.succ, Metric.mem_ball_self hε⟩
    obtain ⟨y, hyV, hy_ne⟩ :=
      mvPolynomial_fin_ne_zero_on_real_open n (Q.coeff d) hd V hV_open hV_ne
    let q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval (fun j => (y j : ℂ))) Q
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hy_ne
      have hcd : q.coeff d = 0 := by simp [hq0]
      rwa [Polynomial.coeff_map] at hcd
    have hroots_fin : {t : ℝ | Polynomial.eval (t : ℂ) q = 0}.Finite := by
      refine ((q.roots.toFinset.finite_toSet).preimage
        (Complex.ofReal_injective.injOn)).subset ?_
      intro t ht
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
      exact ht
    have hIoo_inf : (Set.Ioo (x₀ 0 - ε) (x₀ 0 + ε)).Infinite :=
      Set.Ioo_infinite (by linarith)
    obtain ⟨t, htIoo, ht_ne⟩ := (hIoo_inf.sdiff hroots_fin).nonempty
    refine ⟨Fin.cons t y, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Real.dist_eq, abs_lt]
        exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
      · intro j
        simp only [Fin.cons_succ]
        exact (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hyV) j
    · have hcons : (fun i : Fin (n + 1) => ((Fin.cons t y : Fin (n + 1) → ℝ) i : ℂ)) =
          Fin.cons (t : ℂ) (fun j => (y j : ℂ)) := by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
      exact ht_ne

theorem mvPolynomial_ne_zero_on_real_open {σ : Type} [Fintype σ]
    (P : MvPolynomial σ ℂ) (hP : P ≠ 0) (U : Set (σ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval (fun i => (x i : ℂ)) P ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    exact (MvPolynomial.renameEquiv ℂ e).injective (by simpa [P'] using h0)
  let f : (Fin (Fintype.card σ) → ℝ) → (σ → ℝ) := fun y s => y (e s)
  have hf_cont : Continuous f := continuous_pi fun s => continuous_apply (e s)
  let U' : Set (Fin (Fintype.card σ) → ℝ) := f ⁻¹' U
  have hU'_open : IsOpen U' := hU.preimage hf_cont
  obtain ⟨x₀, hx₀⟩ := hne
  have hU'_ne : U'.Nonempty := by
    refine ⟨fun i => x₀ (e.symm i), ?_⟩
    show f (fun i => x₀ (e.symm i)) ∈ U
    have : f (fun i => x₀ (e.symm i)) = x₀ := by
      ext s
      simp [f]
    rwa [this]
  obtain ⟨y, hyU', hy_ne⟩ :=
    mvPolynomial_fin_ne_zero_on_real_open (Fintype.card σ) P' hP' U' hU'_open hU'_ne
  refine ⟨f y, hyU', ?_⟩
  have heval : MvPolynomial.eval (fun i => (y i : ℂ)) P' =
      MvPolynomial.eval (fun s => (f y s : ℂ)) P := by
    simp only [P', MvPolynomial.eval_rename, Function.comp_def, f]
  rwa [← heval]

theorem mvPolynomial_real_ne_zero_on_open {σ : Type} [Fintype σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) (U : Set (σ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval x P ≠ 0 := by
  let Pℂ : MvPolynomial σ ℂ := MvPolynomial.map Complex.ofRealHom P
  have hPℂ : Pℂ ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (by simpa [Pℂ] using h0)
  obtain ⟨x, hxU, hx_ne⟩ := mvPolynomial_ne_zero_on_real_open Pℂ hPℂ U hU hne
  refine ⟨x, hxU, ?_⟩
  intro h0
  apply hx_ne
  have heval : MvPolynomial.eval (fun i => (x i : ℂ)) Pℂ =
      Complex.ofRealHom (MvPolynomial.eval x P) := by
    rw [show Pℂ = MvPolynomial.map Complex.ofRealHom P from rfl, MvPolynomial.eval_map]
    exact (MvPolynomial.hom_eval₂ P (RingHom.id ℝ) Complex.ofRealHom x).symm
  rw [heval, h0, map_zero]

/-! ### Section 2: Explicit Real Smooth Twin Preimages for Every Cycle -/

private def cycleEdge (k : ℕ) (i : Fin (k + 4)) : (cycleGraph k).edgeSet :=
  ⟨s(i, i + 1), Or.inl rfl⟩

private lemma cycleEdge_injective (k : ℕ) : Function.Injective (cycleEdge k) := by
  intro i j hij
  have hs : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hadd : j + 1 + 1 = j := by rw [← h1, h2]
    have h' : (1 : Fin (k + 4)) + 1 = 0 := by
      have h := congrArg (fun x => x - j) hadd
      simpa [add_assoc] using h
    have h1val : (1 : Fin (k + 4)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hval : ((1 : Fin (k + 4)) + 1).val = 0 := by
      rw [h']; rfl
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hval
    omega

private lemma cycleEdge_surjective (k : ℕ) : Function.Surjective (cycleEdge k) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rcases he with huv | hvu
    · refine ⟨u, Subtype.ext ?_⟩
      simp [cycleEdge, huv]
    · refine ⟨v, Subtype.ext ?_⟩
      simp [cycleEdge, hvu, Sym2.eq_swap]

private noncomputable def cycleEdgeEquiv (k : ℕ) : Fin (k + 4) ≃ (cycleGraph k).edgeSet :=
  Equiv.ofBijective (cycleEdge k) ⟨cycleEdge_injective k, cycleEdge_surjective k⟩

private def cycleDelEdge (k : ℕ) (j : Fin (k + 4)) : SimpleGraph (Fin (k + 4)) :=
  (cycleGraph k).deleteEdges {(cycleEdge k j).val}

private lemma cycleDelEdge_le (k : ℕ) (j : Fin (k + 4)) :
    cycleDelEdge k j ≤ cycleGraph k :=
  SimpleGraph.deleteEdges_le _

private lemma mem_edgeSet_cycleDelEdge (k : ℕ) (j i : Fin (k + 4)) :
    (cycleEdge k i).val ∈ (cycleDelEdge k j).edgeSet ↔ i ≠ j := by
  simp only [cycleDelEdge, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hne⟩ rfl
    exact hne rfl
  · intro hne
    refine ⟨(cycleEdge k i).2, fun h => hne ?_⟩
    exact cycleEdge_injective k (Subtype.ext h)

private lemma cycleDelEdge_connected (k : ℕ) (j : Fin (k + 4)) :
    (cycleDelEdge k j).Connected := by
  have hreach_step : ∀ t : ℕ, (ht : t < k + 4) →
      (cycleDelEdge k j).Reachable (j + 1) (j + 1 + ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : (⟨0, ht⟩ : Fin (k + 4)) = 0 := rfl
      rw [h0, add_zero]
    | succ t ih =>
      intro ht
      have ht' : t < k + 4 := by omega
      have hprev := ih ht'
      let u : Fin (k + 4) := j + 1 + ⟨t, ht'⟩
      have h1val : (1 : Fin (k + 4)).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      have hstep_fin : (⟨t, ht'⟩ : Fin (k + 4)) + 1 = ⟨t + 1, ht⟩ := by
        apply Fin.ext
        rw [Fin.val_add, h1val]
        exact Nat.mod_eq_of_lt ht
      have hu_succ : u + 1 = j + 1 + ⟨t + 1, ht⟩ := by
        dsimp only [u]
        rw [add_assoc, hstep_fin]
      have hu_ne_j : u ≠ j := by
        intro huj
        have hsum : (1 : Fin (k + 4)) + ⟨t, ht'⟩ = 0 := by
          have := congrArg (fun x => x - j) huj
          simpa [u, add_assoc] using this
        have hval : ((1 : Fin (k + 4)) + ⟨t, ht'⟩).val = 0 := by
          rw [hsum]; rfl
        rw [Fin.val_add, h1val] at hval
        dsimp only at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hadj : (cycleDelEdge k j).Adj u (u + 1) := by
        simp only [cycleDelEdge, SimpleGraph.deleteEdges_adj]
        refine ⟨Or.inl rfl, ?_⟩
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        exact hu_ne_j (cycleEdge_injective k (Subtype.ext hmem))
      rw [← hu_succ]
      exact hprev.trans hadj.reachable
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach_any : ∀ v : Fin (k + 4), (cycleDelEdge k j).Reachable (j + 1) v := by
    intro v
    have hlt : (v - (j + 1)).val < k + 4 := (v - (j + 1)).isLt
    have heq : j + 1 + ⟨(v - (j + 1)).val, hlt⟩ = v := by
      simp
    simpa [heq] using hreach_step (v - (j + 1)).val hlt
  exact (hreach_any a).symm.trans (hreach_any b)

private lemma cycleDelEdge_isTree (k : ℕ) (j : Fin (k + 4)) :
    (cycleDelEdge k j).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨cycleDelEdge_connected k j, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card (cycleDelEdge k j).edgeSet =
      Fintype.card {i : Fin (k + 4) // i ≠ j} := by
    refine (Fintype.card_of_bijective (f := fun i : {i : Fin (k + 4) // i ≠ j} =>
      (⟨(cycleEdge k i.1).val, (mem_edgeSet_cycleDelEdge k j i.1).mpr i.2⟩ :
        (cycleDelEdge k j).edgeSet)) ?_).symm
    constructor
    · intro a b hab
      have hval : (cycleEdge k a.1).val = (cycleEdge k b.1).val :=
        congrArg (fun z : (cycleDelEdge k j).edgeSet => z.1) hab
      exact Subtype.ext (cycleEdge_injective k (Subtype.ext hval))
    · rintro ⟨e, he⟩
      have heC : e ∈ (cycleGraph k).edgeSet := SimpleGraph.edgeSet_mono (cycleDelEdge_le k j) he
      obtain ⟨i, hi⟩ := cycleEdge_surjective k ⟨e, heC⟩
      have hie : (cycleEdge k i).val = e := congrArg Subtype.val hi
      have hij : i ≠ j := (mem_edgeSet_cycleDelEdge k j i).mp (hie.symm ▸ he)
      exact ⟨⟨i, hij⟩, Subtype.ext hie⟩
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  omega

private lemma cycleDelEdge_injective (k : ℕ) : Function.Injective (cycleDelEdge k) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 : (cycleEdge k j₁).val ∉ (cycleDelEdge k j₁).edgeSet := by
    rw [mem_edgeSet_cycleDelEdge]; exact not_not.mpr rfl
  have h2 : (cycleEdge k j₁).val ∈ (cycleDelEdge k j₂).edgeSet := by
    rw [mem_edgeSet_cycleDelEdge]; exact hne
  rw [h] at h1
  exact h1 h2

private lemma cycle_tree_eq_delEdge (k : ℕ) {T : SimpleGraph (Fin (k + 4))}
    (hle : T ≤ cycleGraph k) (hT : T.IsTree) :
    ∃ j : Fin (k + 4), T = cycleDelEdge k j := by
  classical
  have hTcard : T.edgeFinset.card + 1 = k + 4 := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hCcard : (cycleGraph k).edgeFinset.card = k + 4 := by
    rw [SimpleGraph.edgeFinset_card]
    simpa [Fintype.card_fin] using Fintype.card_congr (cycleEdgeEquiv k).symm
  have hsub : T.edgeFinset ⊆ (cycleGraph k).edgeFinset :=
    SimpleGraph.edgeFinset_mono hle
  have hdiff : ((cycleGraph k).edgeFinset \ T.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hCcard]
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
  have he_mem : e ∈ (cycleGraph k).edgeFinset \ T.edgeFinset := by
    rw [he]; exact Finset.mem_singleton_self e
  have heC : e ∈ (cycleGraph k).edgeSet :=
    SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he_mem).1
  obtain ⟨j, hj⟩ := cycleEdge_surjective k ⟨e, heC⟩
  have hje : (cycleEdge k j).val = e := congrArg Subtype.val hj
  refine ⟨j, SimpleGraph.edgeSet_inj.mp ?_⟩
  ext a
  simp only [cycleDelEdge, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
    Set.mem_singleton_iff, hje]
  constructor
  · intro ha
    refine ⟨SimpleGraph.edgeSet_mono hle ha, fun hae => ?_⟩
    subst hae
    exact (Finset.mem_sdiff.mp he_mem).2 (SimpleGraph.mem_edgeFinset.mpr ha)
  · rintro ⟨haC, hne⟩
    by_contra haT
    have ha_diff : a ∈ (cycleGraph k).edgeFinset \ T.edgeFinset :=
      Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr haC,
        fun h => haT (SimpleGraph.mem_edgeFinset.mp h)⟩
    rw [he, Finset.mem_singleton] at ha_diff
    exact hne ha_diff

private lemma cycle_treePoly_eq (k : ℕ) (x : (cycleGraph k).edgeSet → ℝ)
    (hx : ∀ i, x (cycleEdge k i) ≠ 0) :
    treePoly (cycleGraph k) x =
      (∏ i : Fin (k + 4), x (cycleEdge k i)) * (∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹) := by
  classical
  unfold treePoly
  trans (∑ T ∈ Finset.univ.image (cycleDelEdge k),
      ∏ e ∈ (Finset.univ : Finset (cycleGraph k).edgeSet).filter (fun e => e.val ∈ T.edgeSet),
        x e)
  · refine Finset.sum_congr ?_ fun T _ => Finset.prod_congr (by ext e; simp) fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hle, hT⟩
      obtain ⟨j, rfl⟩ := cycle_tree_eq_delEdge k hle hT
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨cycleDelEdge_le k j, cycleDelEdge_isTree k j⟩
  rw [Finset.sum_image (fun _ _ _ _ h => cycleDelEdge_injective k h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : ∏ e ∈ (Finset.univ : Finset (cycleGraph k).edgeSet).filter
      (fun e => e.val ∈ (cycleDelEdge k j).edgeSet), x e =
      ∏ i ∈ Finset.univ.erase j, x (cycleEdge k i) := by
    refine Finset.prod_bij (fun e _ => (cycleEdgeEquiv k).symm e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      have heq : cycleEdge k ((cycleEdgeEquiv k).symm e) = e :=
        (cycleEdgeEquiv k).apply_symm_apply e
      exact (mem_edgeSet_cycleDelEdge k j _).mp (heq.symm ▸ he)
    · intro a _ b _ hab
      exact (cycleEdgeEquiv k).symm.injective hab
    · intro i hi
      refine ⟨cycleEdge k i, ?_, (cycleEdgeEquiv k).symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_edgeSet_cycleDelEdge k j i).mpr (Finset.mem_erase.mp hi).1
    · intro e _
      have heq : cycleEdge k ((cycleEdgeEquiv k).symm e) = e :=
        (cycleEdgeEquiv k).apply_symm_apply e
      rw [heq]
  rw [hprod]
  have hmul : (∏ i ∈ Finset.univ.erase j, x (cycleEdge k i)) * x (cycleEdge k j) =
      ∏ i : Fin (k + 4), x (cycleEdge k i) :=
    Finset.prod_erase_mul Finset.univ (fun i => x (cycleEdge k i)) (Finset.mem_univ j)
  rw [← hmul, mul_assoc, mul_inv_cancel₀ (hx j), mul_one]

private lemma cycle_treeGrad_eq (k : ℕ) (x : (cycleGraph k).edgeSet → ℝ)
    (hx : ∀ i, x (cycleEdge k i) ≠ 0) (i : Fin (k + 4)) :
    treeGrad (cycleGraph k) x (cycleEdge k i) =
      (∏ l : Fin (k + 4), x (cycleEdge k l)) * (x (cycleEdge k i))⁻¹ *
        ((∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹) - (x (cycleEdge k i))⁻¹) := by
  classical
  unfold treeGrad
  trans (∑ T ∈ (Finset.univ.erase i).image (cycleDelEdge k),
      ∏ a ∈ (Finset.univ : Finset (cycleGraph k).edgeSet).filter
        (fun a => a.val ∈ T.edgeSet ∧ a ≠ cycleEdge k i), x a)
  · refine Finset.sum_congr ?_ fun T _ => Finset.prod_congr (by ext a; simp) fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      and_true]
    constructor
    · rintro ⟨hle, hT, hiT⟩
      obtain ⟨j, rfl⟩ := cycle_tree_eq_delEdge k hle hT
      have hij : i ≠ j := (mem_edgeSet_cycleDelEdge k j i).mp hiT
      exact ⟨j, hij.symm, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨cycleDelEdge_le k j, cycleDelEdge_isTree k j,
        (mem_edgeSet_cycleDelEdge k j i).mpr hji.symm⟩
  rw [Finset.sum_image (fun _ _ _ _ h => cycleDelEdge_injective k h)]
  have hsub : (∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹) - (x (cycleEdge k i))⁻¹ =
      ∑ j ∈ Finset.univ.erase i, (x (cycleEdge k j))⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (x (cycleEdge k j))⁻¹) (Finset.mem_univ i)]
    ring
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hprod : ∏ a ∈ (Finset.univ : Finset (cycleGraph k).edgeSet).filter
      (fun a => a.val ∈ (cycleDelEdge k j).edgeSet ∧ a ≠ cycleEdge k i), x a =
      ∏ l ∈ (Finset.univ.erase j).erase i, x (cycleEdge k l) := by
    refine Finset.prod_bij (fun a _ => (cycleEdgeEquiv k).symm a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have haeq : cycleEdge k ((cycleEdgeEquiv k).symm a) = a :=
        (cycleEdgeEquiv k).apply_symm_apply a
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => ha.2 (by rw [← haeq, h]),
        (mem_edgeSet_cycleDelEdge k j _).mp (haeq.symm ▸ ha.1), Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact (cycleEdgeEquiv k).symm.injective hab
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      refine ⟨cycleEdge k l, ?_, (cycleEdgeEquiv k).symm_apply_apply l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(mem_edgeSet_cycleDelEdge k j l).mpr hl.2.1,
        fun h => hl.1 (cycleEdge_injective k h)⟩
    · intro a _
      have haeq : cycleEdge k ((cycleEdgeEquiv k).symm a) = a :=
        (cycleEdgeEquiv k).apply_symm_apply a
      rw [haeq]
  rw [hprod]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
  have hmul1 : (∏ l ∈ (Finset.univ.erase j).erase i, x (cycleEdge k l)) * x (cycleEdge k i) =
      ∏ l ∈ Finset.univ.erase j, x (cycleEdge k l) :=
    Finset.prod_erase_mul (Finset.univ.erase j) (fun l => x (cycleEdge k l)) hi_mem
  have hmul2 : (∏ l ∈ Finset.univ.erase j, x (cycleEdge k l)) * x (cycleEdge k j) =
      ∏ l : Fin (k + 4), x (cycleEdge k l) :=
    Finset.prod_erase_mul Finset.univ (fun l => x (cycleEdge k l)) (Finset.mem_univ j)
  rw [← hmul2, ← hmul1]
  have hxi : x (cycleEdge k i) ≠ 0 := hx i
  have hxj : x (cycleEdge k j) ≠ 0 := hx j
  field_simp [hxi, hxj]

private lemma cycle_psiMap_eq (k : ℕ) (x : (cycleGraph k).edgeSet → ℝ)
    (hx : ∀ i, x (cycleEdge k i) ≠ 0) (hS : ∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹ ≠ 0)
    (i : Fin (k + 4)) :
    psiMap (cycleGraph k) x (cycleEdge k i) =
      (x (cycleEdge k i))⁻¹ - ((x (cycleEdge k i))⁻¹) ^ 2 /
        (∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹) := by
  unfold psiMap
  rw [cycle_treeGrad_eq k x hx i, cycle_treePoly_eq k x hx]
  have hP : (∏ l : Fin (k + 4), x (cycleEdge k l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => hx l
  have hxi : x (cycleEdge k i) ≠ 0 := hx i
  field_simp [hP, hS, hxi]

private noncomputable def cycleReducedMap (m : ℕ) (r : Fin m → ℝ) : Fin m → ℝ :=
  fun i => r i - (r i) ^ 2 / (∑ j : Fin m, r j)

private lemma hasFDerivAt_cycleReducedMap {m : ℕ} (r : Fin m → ℝ)
    (hS : ∑ j : Fin m, r j ≠ 0) :
    HasFDerivAt (cycleReducedMap m)
      (ContinuousLinearMap.pi fun i =>
        (1 - 2 * r i / (∑ j : Fin m, r j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
        ((r i / (∑ j : Fin m, r j)) ^ 2) •
          (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)) r := by
  let S : ℝ := ∑ j : Fin m, r j
  refine hasFDerivAt_pi.mpr fun i => ?_
  have hi : HasFDerivAt (fun u : Fin m → ℝ => u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt
  have hsq : HasFDerivAt (fun u : Fin m → ℝ => (u i) ^ 2)
      ((2 * r i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) r := by
    have hmul := hi.mul hi
    have hfn : (fun u : Fin m → ℝ => (u i) ^ 2) = (fun u : Fin m → ℝ => u i * u i) := by
      ext u; ring
    have hder : ((2 * r i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) =
        r i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
        r i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i := by
      ext v; simp; ring
    rw [hfn, hder]
    exact hmul
  have hsum : HasFDerivAt (fun u : Fin m → ℝ => ∑ j : Fin m, u j)
      (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) r :=
    HasFDerivAt.fun_sum fun j _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt
  have hinv : HasFDerivAt (fun u : Fin m → ℝ => (∑ j : Fin m, u j)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp
        (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)) r :=
    (hasFDerivAt_inv hS).comp r hsum
  have hquot := hsq.mul hinv
  have hsub := hi.sub hquot
  have hfn : (fun u : Fin m → ℝ => cycleReducedMap m u i) =
      (fun u : Fin m → ℝ => u i - (u i) ^ 2 * (∑ j : Fin m, u j)⁻¹) := by
    ext u; simp [cycleReducedMap, div_eq_mul_inv]
  have hder : (1 - 2 * r i / S) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
      ((r i / S) ^ 2) •
        (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i -
        ((r i) ^ 2 • ((ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp
          (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)) +
          S⁻¹ • ((2 * r i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hS' : S ≠ 0 := hS
    field_simp [hS']
    ring
  rw [hfn, hder]
  exact hsub

private lemma cycleReducedMap_deriv_injective {m : ℕ} (r : Fin m → ℝ)
    (hd : ∀ i : Fin m, 1 - 2 * r i / (∑ j : Fin m, r j) ≠ 0)
    (hfac : 1 + ∑ i : Fin m, (r i / (∑ j : Fin m, r j)) ^ 2 /
      (1 - 2 * r i / (∑ j : Fin m, r j)) ≠ 0) :
    Function.Injective (ContinuousLinearMap.pi fun i =>
      (1 - 2 * r i / (∑ j : Fin m, r j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
      ((r i / (∑ j : Fin m, r j)) ^ 2) •
        (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)) := by
  let S : ℝ := ∑ j : Fin m, r j
  let d : Fin m → ℝ := fun i => 1 - 2 * r i / S
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i =>
    d i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
    ((r i / S) ^ 2) •
      (∑ j : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)
  change Function.Injective L
  rw [injective_iff_map_eq_zero]
  intro v hv
  let c : ℝ := ∑ j : Fin m, v j
  have hv_i : ∀ i : Fin m, v i = -c * ((r i / S) ^ 2 / d i) := by
    intro i
    have h0 : L v i = 0 := congrFun hv i
    simp only [L, ContinuousLinearMap.pi_apply, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, sum_apply,
      smul_eq_mul] at h0
    have hdi : d i ≠ 0 := hd i
    have h1 : d i * v i = -((r i / S) ^ 2 * c) := by
      change d i * v i + (r i / S) ^ 2 * c = 0 at h0
      linarith
    calc v i = (d i * v i) / d i := by field_simp [hdi]
      _ = -((r i / S) ^ 2 * c) / d i := by rw [h1]
      _ = -c * ((r i / S) ^ 2 / d i) := by ring
  have hc0 : c = 0 := by
    have hsum : c = ∑ i : Fin m, (-c * ((r i / S) ^ 2 / d i)) := by
      calc c = ∑ i : Fin m, v i := rfl
        _ = ∑ i : Fin m, (-c * ((r i / S) ^ 2 / d i)) := Finset.sum_congr rfl fun i _ => hv_i i
    rw [← Finset.mul_sum] at hsum
    have hmul0 : c * (1 + ∑ i : Fin m, (r i / S) ^ 2 / d i) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hfac
  ext i
  rw [hv_i i, hc0]
  simp

private noncomputable def cycleEdgeCLE (k : ℕ) :
    ((cycleGraph k).edgeSet → ℝ) ≃L[ℝ] (Fin (k + 4) → ℝ) where
  toFun x i := x (cycleEdge k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u e := u ((cycleEdgeEquiv k).symm e)
  left_inv x := by
    ext e
    show x (cycleEdge k ((cycleEdgeEquiv k).symm e)) = x e
    congr 1
    exact (cycleEdgeEquiv k).apply_symm_apply e
  right_inv u := by
    ext i
    show u ((cycleEdgeEquiv k).symm (cycleEdge k i)) = u i
    congr 1
    exact (cycleEdgeEquiv k).symm_apply_apply i
  continuous_toFun := continuous_pi fun i => continuous_apply (cycleEdge k i)
  continuous_invFun := continuous_pi fun e => continuous_apply ((cycleEdgeEquiv k).symm e)

private lemma cycle_fderiv_injective_of_r (k : ℕ) (r : Fin (k + 4) → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hS : ∑ j : Fin (k + 4), r j ≠ 0)
    (hd : ∀ i, 1 - 2 * r i / (∑ j : Fin (k + 4), r j) ≠ 0)
    (hfac : 1 + ∑ i : Fin (k + 4), (r i / (∑ j : Fin (k + 4), r j)) ^ 2 /
      (1 - 2 * r i / (∑ j : Fin (k + 4), r j)) ≠ 0) :
    let x := (cycleEdgeCLE k).symm (fun i => (r i)⁻¹)
    treePoly (cycleGraph k) x ≠ 0 ∧
      (∀ i, psiMap (cycleGraph k) x (cycleEdge k i) = cycleReducedMap (k + 4) r i) ∧
      Function.Injective (fderiv ℝ (psiMap (cycleGraph k)) x) := by
  intro x
  have hx_edge : ∀ i, x (cycleEdge k i) = (r i)⁻¹ := fun i => by
    change ((cycleEdgeCLE k) x) i = (r i)⁻¹
    simp [x]
  have hx_ne : ∀ i, x (cycleEdge k i) ≠ 0 := fun i => by
    rw [hx_edge i]; exact inv_ne_zero (hr i)
  have hinv_x : ∀ i, (x (cycleEdge k i))⁻¹ = r i := fun i => by
    rw [hx_edge i, inv_inv]
  have hS_x : ∑ j : Fin (k + 4), (x (cycleEdge k j))⁻¹ ≠ 0 := by
    simpa [hinv_x] using hS
  have hpoly : treePoly (cycleGraph k) x ≠ 0 := by
    rw [cycle_treePoly_eq k x hx_ne]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx_ne i) hS_x
  have hpsi : ∀ i, psiMap (cycleGraph k) x (cycleEdge k i) = cycleReducedMap (k + 4) r i := by
    intro i
    rw [cycle_psiMap_eq k x hx_ne hS_x i]
    simp [hinv_x, cycleReducedMap]
  refine ⟨hpoly, hpsi, ?_⟩
  let Φ := cycleEdgeCLE k
  let invMap : (Fin (k + 4) → ℝ) → (Fin (k + 4) → ℝ) := fun u i => (u i)⁻¹
  have hev_ne : ∀ᶠ y in nhds x, ∀ i, y (cycleEdge k i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply (cycleEdge k i)).continuousAt.eventually_ne (hx_ne i)
  have hev_S : ∀ᶠ y in nhds x, ∑ j : Fin (k + 4), (y (cycleEdge k j))⁻¹ ≠ 0 := by
    have hcont : ContinuousAt (fun y : (cycleGraph k).edgeSet → ℝ =>
        ∑ j : Fin (k + 4), (y (cycleEdge k j))⁻¹) x :=
      continuousAt_finset_sum' Finset.univ
        (fun j (y : (cycleGraph k).edgeSet → ℝ) => (y (cycleEdge k j))⁻¹) fun j _ =>
        ((continuous_apply (cycleEdge k j)).continuousAt).inv₀ (hx_ne j)
    exact hcont.eventually_ne hS_x
  have hev_eq : psiMap (cycleGraph k) =ᶠ[nhds x]
      (Φ.symm ∘ cycleReducedMap (k + 4) ∘ invMap ∘ Φ) := by
    filter_upwards [hev_ne, hev_S] with y hy_ne hy_S
    apply Φ.injective
    ext i
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    change psiMap (cycleGraph k) y (cycleEdge k i) = cycleReducedMap (k + 4) (invMap (Φ y)) i
    rw [cycle_psiMap_eq k y hy_ne hy_S i]
    rfl
  let u₀ : Fin (k + 4) → ℝ := Φ x
  have hu₀_ne : ∀ i, u₀ i ≠ 0 := fun i => hx_ne i
  have hinv_u₀ : invMap u₀ = r := by
    ext i; exact hinv_x i
  let L_inv : (Fin (k + 4) → ℝ) →L[ℝ] (Fin (k + 4) → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (-(u₀ i ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) i
  have hL_inv : HasFDerivAt invMap L_inv u₀ := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have h1 := (hasFDerivAt_inv (hu₀_ne i)).comp u₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) i).hasFDerivAt
    have hder : (-(u₀ i ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) i =
        (ContinuousLinearMap.toSpanSingleton ℝ (-(u₀ i ^ 2)⁻¹)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) i) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [hder]
    exact h1
  have hL_inv_inj : Function.Injective L_inv := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    have h0 : L_inv v i = 0 := congrFun hv i
    simp only [L_inv, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] at h0
    have hc : -(u₀ i ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hu₀_ne i)))
    exact (mul_eq_zero.mp h0).resolve_left hc
  let L_f : (Fin (k + 4) → ℝ) →L[ℝ] (Fin (k + 4) → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (1 - 2 * r i / (∑ j : Fin (k + 4), r j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) i +
      ((r i / (∑ j : Fin (k + 4), r j)) ^ 2) •
        (∑ j : Fin (k + 4), ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 4) => ℝ) j)
  have hL_f : HasFDerivAt (cycleReducedMap (k + 4)) L_f (invMap u₀) := by
    rw [hinv_u₀]
    exact hasFDerivAt_cycleReducedMap r hS
  have hL_f_inj : Function.Injective L_f :=
    cycleReducedMap_deriv_injective r hd hfac
  have hcomp : HasFDerivAt (Φ.symm ∘ cycleReducedMap (k + 4) ∘ invMap ∘ Φ)
      (Φ.symm.toContinuousLinearMap.comp
        (L_f.comp (L_inv.comp Φ.toContinuousLinearMap))) x :=
    Φ.symm.hasFDerivAt.comp x (hL_f.comp x (hL_inv.comp x Φ.hasFDerivAt))
  have hpsi_deriv : HasFDerivAt (psiMap (cycleGraph k))
      (Φ.symm.toContinuousLinearMap.comp
        (L_f.comp (L_inv.comp Φ.toContinuousLinearMap))) x :=
    hcomp.congr_of_eventuallyEq hev_eq
  rw [hpsi_deriv.fderiv]
  exact Φ.symm.injective.comp (hL_f_inj.comp (hL_inv_inj.comp Φ.injective))

theorem cycle_hasTwoSmoothPreimages (k : ℕ) : HasTwoSmoothPreimages (cycleGraph k) := by
  cases k with
  | zero =>
    let r₁ : Fin 4 → ℝ := ![1, 1, 2, 2]
    let r₂ : Fin 4 → ℝ := ![-5 / 9, -5 / 9, 4 / 9, 4 / 9]
    have hr₁_ne : ∀ i : Fin 4, r₁ i ≠ 0 := by intro i; fin_cases i <;> norm_num [r₁]
    have hr₂_ne : ∀ i : Fin 4, r₂ i ≠ 0 := by intro i; fin_cases i <;> norm_num [r₂]
    have hS₁ : ∑ j : Fin 4, r₁ j = 6 := by simp [Fin.sum_univ_four, r₁]; norm_num
    have hS₂ : ∑ j : Fin 4, r₂ j = -2 / 9 := by simp [Fin.sum_univ_four, r₂]; norm_num
    have hS₁_ne : ∑ j : Fin 4, r₁ j ≠ 0 := by rw [hS₁]; norm_num
    have hS₂_ne : ∑ j : Fin 4, r₂ j ≠ 0 := by rw [hS₂]; norm_num
    have hd₁ : ∀ i : Fin 4, 1 - 2 * r₁ i / (∑ j : Fin 4, r₁ j) ≠ 0 := by
      intro i; rw [hS₁]; fin_cases i <;> norm_num [r₁]
    have hd₂ : ∀ i : Fin 4, 1 - 2 * r₂ i / (∑ j : Fin 4, r₂ j) ≠ 0 := by
      intro i; rw [hS₂]; fin_cases i <;> norm_num [r₂]
    have hfac₁ : 1 + ∑ i : Fin 4, (r₁ i / (∑ j : Fin 4, r₁ j)) ^ 2 /
        (1 - 2 * r₁ i / (∑ j : Fin 4, r₁ j)) ≠ 0 := by
      rw [hS₁]; simp [Fin.sum_univ_four, r₁]; norm_num
    have hfac₂ : 1 + ∑ i : Fin 4, (r₂ i / (∑ j : Fin 4, r₂ j)) ^ 2 /
        (1 - 2 * r₂ i / (∑ j : Fin 4, r₂ j)) ≠ 0 := by
      rw [hS₂]; simp [Fin.sum_univ_four, r₂]; norm_num
    obtain ⟨hp₁, hpsi₁, hinj₁⟩ := cycle_fderiv_injective_of_r 0 r₁ hr₁_ne hS₁_ne hd₁ hfac₁
    obtain ⟨hp₂, hpsi₂, hinj₂⟩ := cycle_fderiv_injective_of_r 0 r₂ hr₂_ne hS₂_ne hd₂ hfac₂
    refine ⟨(cycleEdgeCLE 0).symm (fun i => (r₁ i)⁻¹),
      (cycleEdgeCLE 0).symm (fun i => (r₂ i)⁻¹), ?_, hp₁, hp₂, ?_, hinj₁, hinj₂⟩
    · intro heq
      have h0 : (r₁ 0)⁻¹ = (r₂ 0)⁻¹ := congrFun ((cycleEdgeCLE 0).symm.injective heq) 0
      norm_num [r₁, r₂] at h0
    · apply (cycleEdgeCLE 0).injective
      ext i
      change psiMap (cycleGraph 0) _ (cycleEdge 0 i) = psiMap (cycleGraph 0) _ (cycleEdge 0 i)
      rw [hpsi₁ i, hpsi₂ i]
      simp only [cycleReducedMap, hS₁, hS₂]
      fin_cases i <;> norm_num [r₁, r₂]
  | succ k' =>
    let k := k' + 1
    let M : ℝ := ((k + 4 : ℕ) : ℝ)
    have hM5 : (5 : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast (show (5 : ℕ) ≤ k + 4 by omega)
    have hM0 : M ≠ 0 := by linarith
    have hM1 : M - 1 ≠ 0 := by linarith
    have hM2 : M - 2 ≠ 0 := by linarith
    have hM3 : M - 3 ≠ 0 := by linarith
    have hM4 : M - 4 ≠ 0 := by linarith
    let r₁ : Fin (k + 4) → ℝ := fun _ => M / (M - 1)
    let r₂ : Fin (k + 4) → ℝ := fun i => if i.val < 2 then -(M - 4) else (M - 4) / (M - 3)
    have hr₁_ne : ∀ i : Fin (k + 4), r₁ i ≠ 0 := fun _ => div_ne_zero hM0 hM1
    have hr₂_ne : ∀ i : Fin (k + 4), r₂ i ≠ 0 := by
      intro i
      dsimp only [r₂]
      split_ifs
      · exact neg_ne_zero.mpr hM4
      · exact div_ne_zero hM4 hM3
    have hS₁ : ∑ j : Fin (k + 4), r₁ j = M ^ 2 / (M - 1) := by
      simp only [r₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change M * (M / (M - 1)) = M ^ 2 / (M - 1)
      field_simp [hM1]
    have hcard_lt2 : ((Finset.univ : Finset (Fin (k + 4))).filter (fun i => i.val < 2)).card = 2 := by
      have hset : (Finset.univ : Finset (Fin (k + 4))).filter (fun i => i.val < 2) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_pair]
      intro h
      have := congrArg Fin.val h
      simp at this
    have hcard_ge2 : ((Finset.univ : Finset (Fin (k + 4))).filter (fun i => ¬ i.val < 2)).card =
        k + 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 4))))
        (p := fun i => i.val < 2)
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt2] at htot
      omega
    have hsum_split : ∀ (a b : ℝ),
        ∑ i : Fin (k + 4), (if i.val < 2 then a else b) = 2 * a + (M - 2) * b := by
      intro a b
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt2, hcard_ge2,
        nsmul_eq_mul, nsmul_eq_mul]
      have hk2 : ((k + 2 : ℕ) : ℝ) = M - 2 := by
        dsimp only [M]; push_cast; ring
      rw [hk2]
      norm_num
    have hS₂ : ∑ j : Fin (k + 4), r₂ j = -(M - 4) ^ 2 / (M - 3) := by
      dsimp only [r₂]
      rw [hsum_split]
      field_simp [hM3]
      ring
    have hS₁_ne : ∑ j : Fin (k + 4), r₁ j ≠ 0 := by
      rw [hS₁]; exact div_ne_zero (pow_ne_zero 2 hM0) hM1
    have hS₂_ne : ∑ j : Fin (k + 4), r₂ j ≠ 0 := by
      rw [hS₂]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hM4)) hM3
    have hd₁_eq : ∀ i : Fin (k + 4), 1 - 2 * r₁ i / (∑ j : Fin (k + 4), r₁ j) = (M - 2) / M := by
      intro i; rw [hS₁]; dsimp only [r₁]; field_simp [hM0, hM1]
    have hd₁ : ∀ i : Fin (k + 4), 1 - 2 * r₁ i / (∑ j : Fin (k + 4), r₁ j) ≠ 0 := fun i => by
      rw [hd₁_eq i]; exact div_ne_zero hM2 hM0
    have hd₂_eq : ∀ i : Fin (k + 4), 1 - 2 * r₂ i / (∑ j : Fin (k + 4), r₂ j) =
        if i.val < 2 then -(M - 2) / (M - 4) else (M - 2) / (M - 4) := by
      intro i
      rw [hS₂]
      dsimp only [r₂]
      split_ifs
      · field_simp [hM3, hM4]; ring
      · field_simp [hM3, hM4]; ring
    have hd₂ : ∀ i : Fin (k + 4), 1 - 2 * r₂ i / (∑ j : Fin (k + 4), r₂ j) ≠ 0 := by
      intro i
      rw [hd₂_eq i]
      split_ifs
      · exact div_ne_zero (neg_ne_zero.mpr hM2) hM4
      · exact div_ne_zero hM2 hM4
    have hfac₁ : 1 + ∑ i : Fin (k + 4), (r₁ i / (∑ j : Fin (k + 4), r₁ j)) ^ 2 /
        (1 - 2 * r₁ i / (∑ j : Fin (k + 4), r₁ j)) ≠ 0 := by
      have hterm : ∀ i : Fin (k + 4), (r₁ i / (∑ j : Fin (k + 4), r₁ j)) ^ 2 /
          (1 - 2 * r₁ i / (∑ j : Fin (k + 4), r₁ j)) = 1 / (M * (M - 2)) := by
        intro i
        rw [hd₁_eq i, hS₁]
        dsimp only [r₁]
        field_simp [hM0, hM1, hM2]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hval : 1 + M * (1 / (M * (M - 2))) = (M - 1) / (M - 2) := by
        field_simp [hM0, hM2]; ring
      change 1 + M * (1 / (M * (M - 2))) ≠ 0
      rw [hval]
      exact div_ne_zero hM1 hM2
    have hfac₂ : 1 + ∑ i : Fin (k + 4), (r₂ i / (∑ j : Fin (k + 4), r₂ j)) ^ 2 /
        (1 - 2 * r₂ i / (∑ j : Fin (k + 4), r₂ j)) ≠ 0 := by
      have hterm : ∀ i : Fin (k + 4), (r₂ i / (∑ j : Fin (k + 4), r₂ j)) ^ 2 /
          (1 - 2 * r₂ i / (∑ j : Fin (k + 4), r₂ j)) =
          if i.val < 2 then -(M - 3) ^ 2 / ((M - 4) * (M - 2))
          else 1 / ((M - 4) * (M - 2)) := by
        intro i
        rw [hd₂_eq i, hS₂]
        dsimp only [r₂]
        split_ifs
        · field_simp [hM2, hM3, hM4]
        · field_simp [hM2, hM3, hM4]
      simp_rw [hterm]
      rw [hsum_split]
      have hval : 1 + (2 * (-(M - 3) ^ 2 / ((M - 4) * (M - 2))) +
          (M - 2) * (1 / ((M - 4) * (M - 2)))) = -(M - 3) / (M - 2) := by
        field_simp [hM2, hM4]; ring
      rw [hval]
      exact div_ne_zero (neg_ne_zero.mpr hM3) hM2
    obtain ⟨hp₁, hpsi₁, hinj₁⟩ := cycle_fderiv_injective_of_r k r₁ hr₁_ne hS₁_ne hd₁ hfac₁
    obtain ⟨hp₂, hpsi₂, hinj₂⟩ := cycle_fderiv_injective_of_r k r₂ hr₂_ne hS₂_ne hd₂ hfac₂
    refine ⟨(cycleEdgeCLE k).symm (fun i => (r₁ i)⁻¹),
      (cycleEdgeCLE k).symm (fun i => (r₂ i)⁻¹), ?_, hp₁, hp₂, ?_, hinj₁, hinj₂⟩
    · intro heq
      have h0 : (r₁ ⟨0, by omega⟩)⁻¹ = (r₂ ⟨0, by omega⟩)⁻¹ :=
        congrFun ((cycleEdgeCLE k).symm.injective heq) ⟨0, by omega⟩
      have h0' : r₁ ⟨0, by omega⟩ = r₂ ⟨0, by omega⟩ := inv_injective h0
      simp only [r₁, r₂, show (0 : ℕ) < 2 by omega, ↓reduceIte] at h0'
      have hpos : 0 < M / (M - 1) := div_pos (by linarith) (by linarith)
      have hneg : -(M - 4) < 0 := by linarith
      linarith
    · apply (cycleEdgeCLE k).injective
      ext i
      change psiMap (cycleGraph k) _ (cycleEdge k i) = psiMap (cycleGraph k) _ (cycleEdge k i)
      rw [hpsi₁ i, hpsi₂ i]
      have hf₁ : cycleReducedMap (k + 4) r₁ i = 1 := by
        simp only [cycleReducedMap, hS₁, r₁]
        field_simp [hM0, hM1]
      have hf₂ : cycleReducedMap (k + 4) r₂ i = 1 := by
        simp only [cycleReducedMap, hS₂]
        dsimp only [r₂]
        split_ifs
        · field_simp [hM3, hM4]; ring
        · field_simp [hM3, hM4]; ring
      rw [hf₁, hf₂]

/-! ### Section 3: Twin Smooth Preimages Contradict `treePolynomialHomaloidal` -/

private lemma treePoly_smul {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (x : G.edgeSet → ℝ) :
    treePoly G (c • x) = c ^ (n - 1) * treePoly G x := by
  classical
  unfold treePoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hcard : ∀ (p : G.edgeSet → Prop) [DecidablePred p],
      (∀ e, p e ↔ e.val ∈ T.edgeSet) →
      ((Finset.univ : Finset G.edgeSet).filter p).card = n - 1 := by
    intro p _ hp
    have hTcard : T.edgeFinset.card + 1 = n := by
      simpa [Fintype.card_fin] using hT.2.card_edgeFinset
    have hbij : ((Finset.univ : Finset G.edgeSet).filter p).card = T.edgeFinset.card := by
      refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact SimpleGraph.mem_edgeFinset.mpr ((hp e).mp he)
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro e he
        have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
        refine ⟨⟨e, SimpleGraph.edgeSet_mono hT.1 heT⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hp _).mpr heT
    omega
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  congr 2
  exact @hcard _ _ fun _ => Iff.rfl

private lemma treeGrad_smul {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (x : G.edgeSet → ℝ)
    (e : G.edgeSet) :
    treeGrad G (c • x) e = c ^ (n - 2) * treeGrad G x e := by
  classical
  unfold treeGrad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hcard : ∀ (p : G.edgeSet → Prop) (inst : DecidablePred p),
      (∀ a, p a ↔ a.val ∈ T.edgeSet ∧ a ≠ e) →
      (@Finset.filter _ p inst Finset.univ).card = n - 2 := by
    intro p inst hp
    have hTcard : T.edgeFinset.card + 1 = n := by
      simpa [Fintype.card_fin] using hT.2.1.card_edgeFinset
    have herase : @Finset.filter _ p inst Finset.univ =
        ((Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet)).erase e := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hp a, and_comm]
    have hmem : e ∈ (Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet) := by
      simp [hT.2.2]
    have hbij : ((Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet)).card =
        T.edgeFinset.card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact SimpleGraph.mem_edgeFinset.mpr ha
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro a ha
        have haT : a ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp ha
        refine ⟨⟨a, SimpleGraph.edgeSet_mono hT.1 haT⟩, ?_, rfl⟩
        simp [haT]
    rw [herase, Finset.card_erase_of_mem hmem, hbij]
    omega
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  congr 2
  exact hcard _ _ fun _ => Iff.rfl

private lemma psiMap_smul {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    {c : ℝ} (hc : c ≠ 0) (x : G.edgeSet → ℝ) :
    psiMap G (c • x) = c⁻¹ • psiMap G x := by
  ext e
  simp only [psiMap, Pi.smul_apply, smul_eq_mul, treeGrad_smul, treePoly_smul]
  have hexp : n - 1 = (n - 2) + 1 := by omega
  rw [hexp, pow_succ]
  have hcp : c ^ (n - 2) ≠ 0 := pow_ne_zero _ hc
  field_simp [hc, hcp]

private noncomputable def edgeCoordPoly {n : ℕ} {G : SimpleGraph (Fin n)}
    (base a : G.edgeSet) : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ :=
  if h : a = base then 1 else MvPolynomial.X ⟨a, h⟩

private noncomputable def gPoly {n : ℕ} {G : SimpleGraph (Fin n)}
    (base a : G.edgeSet) : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ :=
  treeGrad G (edgeCoordPoly base) a

private noncomputable def clearDenom {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    (D : ℕ) (R : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) :
    MvPolynomial {e : G.edgeSet // e ≠ base} ℂ :=
  ∑ d ∈ R.support,
    MvPolynomial.C (R.coeff d) *
      (gPoly base base) ^ (D - d.sum (fun _ k => k)) *
      ∏ a : {e : G.edgeSet // e ≠ base}, (gPoly base a.1) ^ (d a)

private lemma algHom_clearDenom {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet)
    {F : Type*} [Field F] [Algebra ℂ F]
    (φ : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ →ₐ[ℂ] F)
    (g : G.edgeSet → F) (hg : ∀ a, φ (gPoly base a) = g a) (hg₀ : g base ≠ 0)
    (D : ℕ) (R : MvPolynomial {e : G.edgeSet // e ≠ base} ℂ) (hD : R.totalDegree ≤ D) :
    φ (clearDenom base D R) =
      (g base) ^ D * MvPolynomial.aeval (fun a : {e : G.edgeSet // e ≠ base} => g a.1 / g base) R := by
  let E' := {e : G.edgeSet // e ≠ base}
  have hRsum : MvPolynomial.aeval (fun a : E' => g a.1 / g base) R =
      ∑ d ∈ R.support, algebraMap ℂ F (R.coeff d) *
        ∏ a : E', (g a.1 / g base) ^ (d a) := by
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial]
    congr 1
    exact Finsupp.prod_fintype _ _ (fun a => pow_zero _)
  rw [hRsum, Finset.mul_sum]
  unfold clearDenom
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d.sum (fun _ k => k) ≤ D := (MvPolynomial.le_totalDegree hd).trans hD
  have hsum_eq : d.sum (fun _ k => k) = ∑ a : E', d a :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_pow, hg base, map_prod]
  simp_rw [map_pow, hg]
  have hpow_split : (g base) ^ D = (g base) ^ (D - d.sum (fun _ k => k)) *
      (g base) ^ (∑ a : E', d a) := by
    rw [← pow_add, ← hsum_eq, Nat.sub_add_cancel hd_le]
  rw [hpow_split, ← Finset.prod_pow_eq_pow_sum]
  have hprod_cancel : (∏ a : E', (g base) ^ (d a)) * ∏ a : E', (g a.1 / g base) ^ (d a) =
      ∏ a : E', (g a.1) ^ (d a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_pow, mul_div_cancel₀ _ hg₀]
  calc algebraMap ℂ F (R.coeff d) * (g base) ^ (D - d.sum (fun _ k => k)) *
        ∏ a : E', (g a.1) ^ (d a)
      = algebraMap ℂ F (R.coeff d) * (g base) ^ (D - d.sum (fun _ k => k)) *
        ((∏ a : E', (g base) ^ (d a)) * ∏ a : E', (g a.1 / g base) ^ (d a)) := by
          rw [hprod_cancel]
    _ = (g base) ^ (D - d.sum (fun _ k => k)) * (∏ a : E', (g base) ^ (d a)) *
        (algebraMap ℂ F (R.coeff d) * ∏ a : E', (g a.1 / g base) ^ (d a)) := by ring

private lemma exists_coord_ne_zero_of_isOpen {ι : Type} [Fintype ι]
    (U : Set (ι → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) (i : ι) :
    ∃ x ∈ U, x i ≠ 0 := by
  obtain ⟨x, hxU, hxne⟩ :=
    mvPolynomial_real_ne_zero_on_open (MvPolynomial.X i) (MvPolynomial.X_ne_zero i) U hU hne
  exact ⟨x, hxU, by simpa using hxne⟩

theorem hasTwoSmoothPreimages_not_homaloidal {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hTwo : HasTwoSmoothPreimages G) :
    ¬ treePolynomialHomaloidal G := by
  let _ := hG
  rintro ⟨base, hg0, hadj⟩
  let E := G.edgeSet → ℝ
  let E' := {e : G.edgeSet // e ≠ base}
  let r : G.edgeSet → ChartField base := fun e => treeGradient base e / treeGradient base base
  let r' : E' → ChartField base := fun e => r e.1
  let K₀ : IntermediateField ℂ (ChartField base) :=
    { carrier := {z | ∃ P Q : MvPolynomial E' ℂ,
        MvPolynomial.aeval r' Q ≠ 0 ∧ z * MvPolynomial.aeval r' Q = MvPolynomial.aeval r' P}
      mul_mem' := by
        rintro z₁ z₂ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
        · rw [map_mul, map_mul]
          linear_combination z₁ * MvPolynomial.aeval r' Q₁ * h₂ +
            MvPolynomial.aeval r' P₂ * h₁
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
        · rw [map_add, map_mul, map_mul, map_mul]
          linear_combination MvPolynomial.aeval r' Q₂ * h₁ + MvPolynomial.aeval r' Q₁ * h₂
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro z ⟨P, Q, hQ, hz⟩
        by_cases h0 : z = 0
        · subst h0; exact ⟨0, 1, by simp, by simp⟩
        · have hP : MvPolynomial.aeval r' P ≠ 0 := by
            rw [← hz]; exact mul_ne_zero h0 hQ
          refine ⟨Q, P, hP, ?_⟩
          rw [← hz, ← mul_assoc, inv_mul_cancel₀ h0, one_mul] }
  have hK₀_top : ∀ z : ChartField base, z ∈ K₀ := by
    have hle : IntermediateField.adjoin ℂ (Set.range r) ≤ K₀ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      by_cases he : e = base
      · rw [he]
        have : r base = 1 := div_self hg0
        rw [this]
        exact K₀.one_mem
      · refine ⟨MvPolynomial.X ⟨e, he⟩, 1, by simp, ?_⟩
        simp [r']
    rw [hadj] at hle
    intro z
    exact hle trivial
  obtain ⟨x₁, x₂, hxne, hp₁, hp₂, hpsi_eq, hinj₁, hinj₂⟩ := hTwo
  have hcd₁ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (psiMap G) x₁ := contDiffAt_psiMap G hp₁
  have hcd₂ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (psiMap G) x₂ := contDiffAt_psiMap G hp₂
  have hsurj₁ : Function.Surjective (fderiv ℝ (psiMap G) x₁) :=
    LinearMap.injective_iff_surjective.mp hinj₁
  have hsurj₂ : Function.Surjective (fderiv ℝ (psiMap G) x₂) :=
    LinearMap.injective_iff_surjective.mp hinj₂
  let cle₁ : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (psiMap G) x₁).toLinearMap
      ⟨hinj₁, hsurj₁⟩).toContinuousLinearEquivOfContinuous (fderiv ℝ (psiMap G) x₁).continuous
  let cle₂ : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (psiMap G) x₂).toLinearMap
      ⟨hinj₂, hsurj₂⟩).toContinuousLinearEquivOfContinuous (fderiv ℝ (psiMap G) x₂).continuous
  have hcle₁ : (cle₁ : E →L[ℝ] E) = fderiv ℝ (psiMap G) x₁ := by ext v; rfl
  have hcle₂ : (cle₂ : E →L[ℝ] E) = fderiv ℝ (psiMap G) x₂ := by ext v; rfl
  have hfderiv₁ : HasFDerivAt (psiMap G) (cle₁ : E →L[ℝ] E) x₁ := by
    rw [hcle₁]
    exact (hcd₁.differentiableAt (by simp)).hasFDerivAt
  have hfderiv₂ : HasFDerivAt (psiMap G) (cle₂ : E →L[ℝ] E) x₂ := by
    rw [hcle₂]
    exact (hcd₂.differentiableAt (by simp)).hasFDerivAt
  let h₁ : OpenPartialHomeomorph E E :=
    hcd₁.toOpenPartialHomeomorph (psiMap G) hfderiv₁ (by simp)
  let h₂ : OpenPartialHomeomorph E E :=
    hcd₂.toOpenPartialHomeomorph (psiMap G) hfderiv₂ (by simp)
  have hx₁_src : x₁ ∈ h₁.source := hcd₁.mem_toOpenPartialHomeomorph_source hfderiv₁ (by simp)
  have hx₂_src : x₂ ∈ h₂.source := hcd₂.mem_toOpenPartialHomeomorph_source hfderiv₂ (by simp)
  obtain ⟨V₁, V₂, hV₁, hV₂, hx₁V₁, hx₂V₂, hdisj⟩ := t2_separation hxne
  have hpoly_open : IsOpen {x : E | treePoly G x ≠ 0} :=
    isOpen_ne.preimage (contDiff_treePoly G).continuous
  let U₁ : Set E := h₁.source ∩ V₁ ∩ {x : E | treePoly G x ≠ 0}
  let U₂ : Set E := h₂.source ∩ V₂ ∩ {x : E | treePoly G x ≠ 0}
  have hU₁_open : IsOpen U₁ := (h₁.open_source.inter hV₁).inter hpoly_open
  have hU₂_open : IsOpen U₂ := (h₂.open_source.inter hV₂).inter hpoly_open
  have hU₁_sub : U₁ ⊆ h₁.source := fun _ hx => hx.1.1
  have hU₂_sub : U₂ ⊆ h₂.source := fun _ hx => hx.1.1
  have hx₁U₁ : x₁ ∈ U₁ := ⟨⟨hx₁_src, hx₁V₁⟩, hp₁⟩
  have hx₂U₂ : x₂ ∈ U₂ := ⟨⟨hx₂_src, hx₂V₂⟩, hp₂⟩
  let W : Set E := (h₁ '' U₁) ∩ (h₂ '' U₂)
  have hW_open : IsOpen W :=
    (h₁.isOpen_image_of_subset_source hU₁_open hU₁_sub).inter
      (h₂.isOpen_image_of_subset_source hU₂_open hU₂_sub)
  have hy₀W : psiMap G x₁ ∈ W := by
    refine ⟨⟨x₁, hx₁U₁, rfl⟩, ⟨x₂, hx₂U₂, ?_⟩⟩
    exact hpsi_eq.symm
  have hW_tgt₁ : W ⊆ h₁.target := fun y hy => by
    rcases hy.1 with ⟨x, hxU, rfl⟩
    exact h₁.map_source (hU₁_sub hxU)
  have hW_tgt₂ : W ⊆ h₂.target := fun y hy => by
    rcases hy.2 with ⟨x, hxU, rfl⟩
    exact h₂.map_source (hU₂_sub hxU)
  have hW_memU₁ : ∀ y ∈ W, h₁.symm y ∈ U₁ := fun y hy => by
    rcases hy.1 with ⟨x, hxU, rfl⟩
    rwa [h₁.left_inv (hU₁_sub hxU)]
  have hW_memU₂ : ∀ y ∈ W, h₂.symm y ∈ U₂ := fun y hy => by
    rcases hy.2 with ⟨x, hxU, rfl⟩
    rwa [h₂.left_inv (hU₂_sub hxU)]
  have hW_ne : ∀ y ∈ W, h₁.symm y ≠ h₂.symm y := fun y hy hEq => by
    have h1 := (hW_memU₁ y hy).1.2
    have h2 := (hW_memU₂ y hy).1.2
    rw [hEq] at h1
    exact Set.disjoint_left.mp hdisj h1 h2
  -- Shrink W to W₁ where y base ≠ 0
  let W₁ : Set E := W ∩ {y : E | y base ≠ 0}
  have hW₁_open : IsOpen W₁ := hW_open.inter (isOpen_ne.preimage (continuous_apply base))
  have hW₁_ne : W₁.Nonempty := by
    obtain ⟨y, hyW, hyb⟩ := exists_coord_ne_zero_of_isOpen W hW_open ⟨psiMap G x₁, hy₀W⟩ base
    exact ⟨y, hyW, hyb⟩
  have hW₁_sub : W₁ ⊆ W := Set.inter_subset_left
  -- Shrink W₁ to W₂ where h₁.symm y base ≠ 0
  let S₁ : Set E := (h₁.symm '' W₁) ∩ {x : E | x base ≠ 0}
  have hS₁_img_open : IsOpen (h₁.symm '' W₁) :=
    h₁.symm.isOpen_image_of_subset_source hW₁_open (hW₁_sub.trans hW_tgt₁)
  have hS₁_open : IsOpen S₁ := hS₁_img_open.inter (isOpen_ne.preimage (continuous_apply base))
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨x, hx, hxb⟩ := exists_coord_ne_zero_of_isOpen (h₁.symm '' W₁) hS₁_img_open
      (hW₁_ne.image _) base
    exact ⟨x, hx, hxb⟩
  have hS₁_sub : S₁ ⊆ h₁.source := fun x hx => by
    rcases hx.1 with ⟨y, hy, rfl⟩
    exact h₁.map_target (hW_tgt₁ (hW₁_sub hy))
  let W₂ : Set E := h₁ '' S₁
  have hW₂_open : IsOpen W₂ := h₁.isOpen_image_of_subset_source hS₁_open hS₁_sub
  have hW₂_ne : W₂.Nonempty := hS₁_ne.image _
  have hW₂_sub : W₂ ⊆ W₁ := fun y hy => by
    rcases hy with ⟨x, ⟨⟨y', hy', rfl⟩, _⟩, rfl⟩
    rwa [h₁.right_inv (hW_tgt₁ (hW₁_sub hy'))]
  have hW₂_base₁ : ∀ y ∈ W₂, h₁.symm y base ≠ 0 := fun y hy => by
    rcases hy with ⟨x, hxS₁, rfl⟩
    rw [h₁.left_inv (hS₁_sub hxS₁)]
    exact hxS₁.2
  -- Shrink W₂ to W₃ where h₂.symm y base ≠ 0
  let S₂ : Set E := (h₂.symm '' W₂) ∩ {x : E | x base ≠ 0}
  have hS₂_img_open : IsOpen (h₂.symm '' W₂) :=
    h₂.symm.isOpen_image_of_subset_source hW₂_open ((hW₂_sub.trans hW₁_sub).trans hW_tgt₂)
  have hS₂_open : IsOpen S₂ := hS₂_img_open.inter (isOpen_ne.preimage (continuous_apply base))
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨x, hx, hxb⟩ := exists_coord_ne_zero_of_isOpen (h₂.symm '' W₂) hS₂_img_open
      (hW₂_ne.image _) base
    exact ⟨x, hx, hxb⟩
  have hS₂_sub : S₂ ⊆ h₂.source := fun x hx => by
    rcases hx.1 with ⟨y, hy, rfl⟩
    exact h₂.map_target (hW_tgt₂ (hW₁_sub (hW₂_sub hy)))
  let W₃ : Set E := h₂ '' S₂
  have hW₃_open : IsOpen W₃ := h₂.isOpen_image_of_subset_source hS₂_open hS₂_sub
  have hW₃_ne : W₃.Nonempty := hS₂_ne.image _
  have hW₃_sub₂ : W₃ ⊆ W₂ := fun y hy => by
    rcases hy with ⟨x, ⟨⟨y', hy', rfl⟩, _⟩, rfl⟩
    rwa [h₂.right_inv (hW_tgt₂ (hW₁_sub (hW₂_sub hy')))]
  have hW₃_subW : W₃ ⊆ W := hW₃_sub₂.trans (hW₂_sub.trans hW₁_sub)
  have hW₃_base : ∀ y ∈ W₃, y base ≠ 0 := fun y hy => (hW₂_sub (hW₃_sub₂ hy)).2
  have hW₃_base₁ : ∀ y ∈ W₃, h₁.symm y base ≠ 0 := fun y hy => hW₂_base₁ y (hW₃_sub₂ hy)
  have hW₃_base₂ : ∀ y ∈ W₃, h₂.symm y base ≠ 0 := fun y hy => by
    rcases hy with ⟨x, hxS₂, rfl⟩
    rw [h₂.left_inv (hS₂_sub hxS₂)]
    exact hxS₂.2
  -- Normalized sections nx₁, nx₂
  let nx₁ : E → E := fun y => (h₁.symm y base)⁻¹ • h₁.symm y
  let nx₂ : E → E := fun y => (h₂.symm y base)⁻¹ • h₂.symm y
  obtain ⟨y₁, hy₁W₃⟩ := hW₃_ne
  have hnx_ne : nx₁ y₁ ≠ nx₂ y₁ := by
    intro hEq
    let c₁ := h₁.symm y₁ base
    let c₂ := h₂.symm y₁ base
    have hc₁ : c₁ ≠ 0 := hW₃_base₁ y₁ hy₁W₃
    have hc₂ : c₂ ≠ 0 := hW₃_base₂ y₁ hy₁W₃
    have hscale : h₂.symm y₁ = (c₂ * c₁⁻¹) • h₁.symm y₁ := by
      have h' : c₂ • (c₁⁻¹ • h₁.symm y₁) = c₂ • (c₂⁻¹ • h₂.symm y₁) := congrArg (c₂ • ·) hEq
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hc₂, one_smul] at h'
      exact h'.symm
    have hc_ne : c₂ * c₁⁻¹ ≠ 0 := mul_ne_zero hc₂ (inv_ne_zero hc₁)
    have hpsi_y₁ : psiMap G (h₁.symm y₁) = y₁ := h₁.right_inv (hW_tgt₁ (hW₃_subW hy₁W₃))
    have hpsi_y₂ : psiMap G (h₂.symm y₁) = y₁ := h₂.right_inv (hW_tgt₂ (hW₃_subW hy₁W₃))
    have hy₁_eq : y₁ = (c₂ * c₁⁻¹)⁻¹ • y₁ := by
      calc y₁ = psiMap G (h₂.symm y₁) := hpsi_y₂.symm
        _ = psiMap G ((c₂ * c₁⁻¹) • h₁.symm y₁) := by rw [hscale]
        _ = (c₂ * c₁⁻¹)⁻¹ • psiMap G (h₁.symm y₁) := psiMap_smul hn G hc_ne _
        _ = (c₂ * c₁⁻¹)⁻¹ • y₁ := by rw [hpsi_y₁]
    have hbase_eq : y₁ base = (c₂ * c₁⁻¹)⁻¹ * y₁ base := congrFun hy₁_eq base
    have hinv_one : (c₂ * c₁⁻¹)⁻¹ = 1 :=
      mul_right_cancel₀ (hW₃_base y₁ hy₁W₃) (by linarith)
    have hc_one : c₂ * c₁⁻¹ = 1 := inv_injective (by simpa using hinv_one)
    rw [hc_one, one_smul] at hscale
    exact hW_ne y₁ (hW₃_subW hy₁W₃) hscale.symm
  have hex_e : ∃ e : G.edgeSet, nx₁ y₁ e ≠ nx₂ y₁ e := by
    by_contra hall
    push Not at hall
    exact hnx_ne (funext hall)
  obtain ⟨e_diff, he_diff⟩ := hex_e
  have he_ne_base : e_diff ≠ base := by
    intro hEq
    rw [hEq] at he_diff
    apply he_diff
    change (h₁.symm y₁ base)⁻¹ * h₁.symm y₁ base = (h₂.symm y₁ base)⁻¹ * h₂.symm y₁ base
    rw [inv_mul_cancel₀ (hW₃_base₁ y₁ hy₁W₃), inv_mul_cancel₀ (hW₃_base₂ y₁ hy₁W₃)]
  let e₀ : E' := ⟨e_diff, he_ne_base⟩
  have hcont₁ : ContinuousAt (fun y => nx₁ y e₀.1) y₁ := by
    have hsym : ContinuousAt h₁.symm y₁ :=
      h₁.continuousOn_symm.continuousAt (h₁.open_target.mem_nhds (hW_tgt₁ (hW₃_subW hy₁W₃)))
    exact (((continuous_apply base).continuousAt.comp hsym).inv₀ (hW₃_base₁ y₁ hy₁W₃)).mul
      ((continuous_apply e₀.1).continuousAt.comp hsym)
  have hcont₂ : ContinuousAt (fun y => nx₂ y e₀.1) y₁ := by
    have hsym : ContinuousAt h₂.symm y₁ :=
      h₂.continuousOn_symm.continuousAt (h₂.open_target.mem_nhds (hW_tgt₂ (hW₃_subW hy₁W₃)))
    exact (((continuous_apply base).continuousAt.comp hsym).inv₀ (hW₃_base₂ y₁ hy₁W₃)).mul
      ((continuous_apply e₀.1).continuousAt.comp hsym)
  have hev_diff : ∀ᶠ y in nhds y₁, nx₁ y e₀.1 ≠ nx₂ y e₀.1 := by
    filter_upwards [(hcont₁.sub hcont₂).eventually_ne (sub_ne_zero.mpr he_diff)] with y hy
    exact sub_ne_zero.mp hy
  have hnhds : W₃ ∩ {y : E | nx₁ y e₀.1 ≠ nx₂ y e₀.1} ∈ nhds y₁ :=
    Filter.inter_mem (hW₃_open.mem_nhds hy₁W₃) hev_diff
  obtain ⟨W₄, hW₄_sub, hW₄_open, hy₁W₄⟩ := mem_nhds_iff.mp hnhds
  -- Rational expression for X e₀ from K₀ = ⊤
  obtain ⟨P, Q, hQ_aeval_ne, hPQ⟩ :=
    hK₀_top (algebraMap (MvPolynomial E' ℂ) (ChartField base) (MvPolynomial.X e₀))
  have hQ_ne : Q ≠ 0 := fun h0 => hQ_aeval_ne (by simp [h0])
  let D : ℕ := max P.totalDegree Q.totalDegree
  have halg_gPoly : ∀ a : G.edgeSet,
      (IsScalarTower.toAlgHom ℂ (MvPolynomial E' ℂ) (ChartField base)) (gPoly base a) =
        treeGradient base a := by
    intro a
    rw [treeGradient_eq_treeGrad base a]
    change algebraMap (MvPolynomial E' ℂ) (ChartField base) (treeGrad G (edgeCoordPoly base) a) = _
    rw [map_treeGrad]
    congr 1
    ext b
    by_cases hb : b = base
    · simp [edgeCoordPoly, edgeCoordinate, hb]
    · simp only [edgeCoordPoly, edgeCoordinate, dif_neg hb]; rfl
  have hclearP := algHom_clearDenom base
    (IsScalarTower.toAlgHom ℂ (MvPolynomial E' ℂ) (ChartField base))
    (treeGradient base) halg_gPoly hg0 D P (le_max_left _ _)
  have hclearQ := algHom_clearDenom base
    (IsScalarTower.toAlgHom ℂ (MvPolynomial E' ℂ) (ChartField base))
    (treeGradient base) halg_gPoly hg0 D Q (le_max_right _ _)
  have hpoly_id : MvPolynomial.X e₀ * clearDenom base D Q = clearDenom base D P := by
    apply IsFractionRing.injective (MvPolynomial E' ℂ) (ChartField base)
    rw [map_mul]
    change algebraMap _ _ (MvPolynomial.X e₀) *
        (IsScalarTower.toAlgHom ℂ (MvPolynomial E' ℂ) (ChartField base)) (clearDenom base D Q) =
      (IsScalarTower.toAlgHom ℂ (MvPolynomial E' ℂ) (ChartField base)) (clearDenom base D P)
    rw [hclearP, hclearQ]
    change algebraMap _ _ (MvPolynomial.X e₀) * ((treeGradient base base) ^ D * MvPolynomial.aeval r' Q) =
      (treeGradient base base) ^ D * MvPolynomial.aeval r' P
    linear_combination (treeGradient base base) ^ D * hPQ
  -- Slice U_ratio inside W₄
  let slice : (E' → ℝ) → E := fun u e =>
    if h : e = base then y₁ base else y₁ base * u ⟨e, h⟩
  have hslice_cont : Continuous slice := by
    refine continuous_pi fun e => ?_
    by_cases h : e = base
    · simp only [slice, dif_pos h]; exact continuous_const
    · simp only [slice, dif_neg h]
      exact continuous_const.mul (continuous_apply (⟨e, h⟩ : E'))
  let U_ratio : Set (E' → ℝ) := slice ⁻¹' W₄
  have hU_ratio_open : IsOpen U_ratio := hW₄_open.preimage hslice_cont
  have hU_ratio_ne : U_ratio.Nonempty := by
    refine ⟨fun a => y₁ a.1 / y₁ base, ?_⟩
    show slice (fun a => y₁ a.1 / y₁ base) ∈ W₄
    have hslice_eq : slice (fun a => y₁ a.1 / y₁ base) = y₁ := by
      ext e
      by_cases h : e = base
      · subst h; simp [slice]
      · simp only [slice, dif_neg h]
        exact mul_div_cancel₀ (y₁ e) (hW₃_base y₁ hy₁W₃)
    rwa [hslice_eq]
  obtain ⟨u_star, hu_star_mem, hQ_eval_ne⟩ :=
    mvPolynomial_ne_zero_on_real_open Q hQ_ne U_ratio hU_ratio_open hU_ratio_ne
  let y_star : E := slice u_star
  have hy_star_W₄ : y_star ∈ W₄ := hu_star_mem
  have hy_star_W₃ : y_star ∈ W₃ := (hW₄_sub hy_star_W₄).1
  have hy_star_base : y_star base ≠ 0 := hW₃_base y_star hy_star_W₃
  have hy_star_ratio : ∀ a : E', y_star a.1 / y_star base = u_star a := by
    intro a
    have h1 : y_star base = y₁ base := by simp [y_star, slice]
    have h2 : y_star a.1 = y₁ base * u_star a := by simp [y_star, slice, a.2]
    rw [h2, h1, mul_div_cancel_left₀ _ (hW₃_base y₁ hy₁W₃)]
  -- Evaluate the polynomial identity at nx₁ y_star and nx₂ y_star
  have heval_side : ∀ (z : E) (hz_base : z base = 1) (hz_poly : treePoly G z ≠ 0)
      (c : ℝ) (hc : c ≠ 0) (hz_psi : psiMap G z = c • y_star),
      (z e₀.1 : ℂ) = MvPolynomial.eval (fun a => (u_star a : ℂ)) P /
        MvPolynomial.eval (fun a => (u_star a : ℂ)) Q := by
    intro z hz_base hz_poly c hc hz_psi
    have hgrad_eq : ∀ e : G.edgeSet, treeGrad G z e = c * y_star e * treePoly G z := by
      intro e
      have h1 : treeGrad G z e / treePoly G z = c * y_star e := congrFun hz_psi e
      calc treeGrad G z e = (treeGrad G z e / treePoly G z) * treePoly G z :=
            (div_mul_cancel₀ _ hz_poly).symm
        _ = c * y_star e * treePoly G z := by rw [h1]
    let gC : G.edgeSet → ℂ := fun a => Complex.ofReal (treeGrad G z a)
    have hgrad_base_ne : gC base ≠ 0 := by
      dsimp only [gC]
      rw [hgrad_eq base]
      exact_mod_cast mul_ne_zero (mul_ne_zero hc hy_star_base) hz_poly
    have hgrad_ratio : ∀ a : E', gC a.1 / gC base = (u_star a : ℂ) := by
      intro a
      dsimp only [gC]
      rw [hgrad_eq a.1, hgrad_eq base]
      have hreal : (c * y_star a.1 * treePoly G z) / (c * y_star base * treePoly G z) =
          u_star a := by
        rw [← hy_star_ratio a]
        field_simp [hc, hy_star_base, hz_poly]
      exact_mod_cast hreal
    let φ : MvPolynomial E' ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun a : E' => (z a.1 : ℂ))
    have hφ_gPoly : ∀ a : G.edgeSet, φ (gPoly base a) = gC a := by
      intro a
      change (φ : MvPolynomial E' ℂ →+* ℂ) (treeGrad G (edgeCoordPoly base) a) =
        Complex.ofRealHom (treeGrad G z a)
      rw [map_treeGrad, map_treeGrad]
      congr 1
      ext b
      by_cases hb : b = base
      · rw [hb]
        simp [edgeCoordPoly, hz_base]
      · simp [φ, edgeCoordPoly, hb]
    have hφP := algHom_clearDenom base φ gC hφ_gPoly hgrad_base_ne D P (le_max_left _ _)
    have hφQ := algHom_clearDenom base φ gC hφ_gPoly hgrad_base_ne D Q (le_max_right _ _)
    have hφ_id := congrArg φ hpoly_id
    rw [map_mul, hφP, hφQ] at hφ_id
    have hφX : φ (MvPolynomial.X e₀) = (z e₀.1 : ℂ) := by simp [φ]
    rw [hφX] at hφ_id
    have hfun_eq : (fun a : E' => gC a.1 / gC base) = (fun a : E' => (u_star a : ℂ)) :=
      funext hgrad_ratio
    rw [hfun_eq] at hφ_id
    simp only [MvPolynomial.aeval_eq_eval] at hφ_id
    have hden_ne : gC base ^ D * MvPolynomial.eval (fun a => (u_star a : ℂ)) Q ≠ 0 :=
      mul_ne_zero (pow_ne_zero D hgrad_base_ne) hQ_eval_ne
    have hpow_ne : gC base ^ D ≠ 0 := pow_ne_zero D hgrad_base_ne
    calc (z e₀.1 : ℂ)
        = ((z e₀.1 : ℂ) * (gC base ^ D * MvPolynomial.eval (fun a => (u_star a : ℂ)) Q)) /
          (gC base ^ D * MvPolynomial.eval (fun a => (u_star a : ℂ)) Q) :=
            (mul_div_cancel_right₀ _ hden_ne).symm
      _ = (gC base ^ D * MvPolynomial.eval (fun a => (u_star a : ℂ)) P) /
          (gC base ^ D * MvPolynomial.eval (fun a => (u_star a : ℂ)) Q) := by
            rw [hφ_id]
      _ = MvPolynomial.eval (fun a => (u_star a : ℂ)) P /
          MvPolynomial.eval (fun a => (u_star a : ℂ)) Q :=
            mul_div_mul_left _ _ hpow_ne
  have hpsi₁_star : psiMap G (h₁.symm y_star) = y_star :=
    h₁.right_inv (hW_tgt₁ (hW₃_subW hy_star_W₃))
  have hpsi₂_star : psiMap G (h₂.symm y_star) = y_star :=
    h₂.right_inv (hW_tgt₂ (hW₃_subW hy_star_W₃))
  have h1 := heval_side (nx₁ y_star)
    (by
      change (h₁.symm y_star base)⁻¹ * h₁.symm y_star base = 1
      exact inv_mul_cancel₀ (hW₃_base₁ y_star hy_star_W₃))
    (by
      rw [show nx₁ y_star = (h₁.symm y_star base)⁻¹ • h₁.symm y_star from rfl, treePoly_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hW₃_base₁ y_star hy_star_W₃)))
        (hW_memU₁ y_star (hW₃_subW hy_star_W₃)).2)
    (h₁.symm y_star base) (hW₃_base₁ y_star hy_star_W₃)
    (by
      rw [show nx₁ y_star = (h₁.symm y_star base)⁻¹ • h₁.symm y_star from rfl,
        psiMap_smul hn G (inv_ne_zero (hW₃_base₁ y_star hy_star_W₃)), inv_inv, hpsi₁_star])
  have h2 := heval_side (nx₂ y_star)
    (by
      change (h₂.symm y_star base)⁻¹ * h₂.symm y_star base = 1
      exact inv_mul_cancel₀ (hW₃_base₂ y_star hy_star_W₃))
    (by
      rw [show nx₂ y_star = (h₂.symm y_star base)⁻¹ • h₂.symm y_star from rfl, treePoly_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hW₃_base₂ y_star hy_star_W₃)))
        (hW_memU₂ y_star (hW₃_subW hy_star_W₃)).2)
    (h₂.symm y_star base) (hW₃_base₂ y_star hy_star_W₃)
    (by
      rw [show nx₂ y_star = (h₂.symm y_star base)⁻¹ • h₂.symm y_star from rfl,
        psiMap_smul hn G (inv_ne_zero (hW₃_base₂ y_star hy_star_W₃)), inv_inv, hpsi₂_star])
  have hEq : nx₁ y_star e₀.1 = nx₂ y_star e₀.1 :=
    Complex.ofReal_injective (h1.trans h2.symm)
  exact (hW₄_sub hy_star_W₄).2 hEq

/-! ### Section 4: Bottom-Up Graph Induction from Induced Cycle to `G` -/

private lemma hasTwoSmoothPreimages_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (h : HasTwoSmoothPreimages G₁) : HasTwoSmoothPreimages G₂ := by
  classical
  let eE : G₁.edgeSet ≃ G₂.edgeSet := e.mapEdgeSet
  let Φ : (G₁.edgeSet → ℝ) ≃L[ℝ] (G₂.edgeSet → ℝ) :=
    { toFun := fun x a => x (eE.symm a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y a => y (eE a)
      left_inv := fun x => by ext a; simp
      right_inv := fun y => by ext a; simp
      continuous_toFun := continuous_pi fun a => continuous_apply (eE.symm a)
      continuous_invFun := continuous_pi fun a => continuous_apply (eE a) }
  let mapG : SimpleGraph V₁ ≃ SimpleGraph V₂ :=
    { toFun := fun T => SimpleGraph.comap e.symm T
      invFun := fun T => SimpleGraph.comap e T
      left_inv := fun T => by ext u v; simp
      right_inv := fun T => by ext u v; simp }
  have hmapG_iso : ∀ T : SimpleGraph V₁, T ≃g mapG T := fun T =>
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} => by simp [mapG] }
  have hmapG_le : ∀ T : SimpleGraph V₁, T ≤ G₁ ↔ mapG T ≤ G₂ := by
    intro T
    constructor
    · intro hle u v huv
      exact (e.symm.map_rel_iff).mp (hle huv)
    · intro hle u v huv
      have h1 : (mapG T).Adj (e u) (e v) := by simpa [mapG] using huv
      exact (e.map_rel_iff).mp (hle h1)
  have hmapG_edge : ∀ (T : SimpleGraph V₁) (a : G₁.edgeSet),
      a.val ∈ T.edgeSet ↔ (eE a).val ∈ (mapG T).edgeSet := by
    intro T a
    rcases a with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp [mapG, eE, SimpleGraph.Iso.mapEdgeSet]
  have hpoly : ∀ x : G₁.edgeSet → ℝ, treePoly G₂ (Φ x) = treePoly G₁ x := by
    intro x
    unfold treePoly
    refine Finset.sum_bij (fun T _ => mapG.symm T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have heq : mapG (mapG.symm T) = T := mapG.apply_symm_apply T
      refine ⟨(hmapG_le _).mpr (heq.symm ▸ hT.1),
        (hmapG_iso (mapG.symm T)).isTree_iff.mpr (heq.symm ▸ hT.2)⟩
    · intro T₁ _ T₂ _ hEq
      exact mapG.symm.injective hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨mapG T, ?_, mapG.symm_apply_apply T⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hmapG_le T).mp hT.1, (hmapG_iso T).isTree_iff.mp hT.2⟩
    · intro T _
      refine Finset.prod_bij (fun a _ => eE.symm a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have ha1 := (hmapG_edge (mapG.symm T) (eE.symm a)).mpr
        rw [eE.apply_symm_apply, mapG.apply_symm_apply] at ha1
        exact ha1 ha
      · intro a _ b _ hEq
        exact eE.symm.injective hEq
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨eE a, ?_, eE.symm_apply_apply a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha1 := (hmapG_edge (mapG.symm T) a).mp ha
        rwa [mapG.apply_symm_apply] at ha1
      · intro a _
        rfl
  have hgrad : ∀ (x : G₁.edgeSet → ℝ) (a : G₂.edgeSet),
      treeGrad G₂ (Φ x) a = treeGrad G₁ x (eE.symm a) := by
    intro x a
    unfold treeGrad
    refine Finset.sum_bij (fun T _ => mapG.symm T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have heq : mapG (mapG.symm T) = T := mapG.apply_symm_apply T
      have ha1 := (hmapG_edge (mapG.symm T) (eE.symm a)).mpr
      rw [eE.apply_symm_apply, heq] at ha1
      exact ⟨(hmapG_le _).mpr (heq.symm ▸ hT.1),
        (hmapG_iso (mapG.symm T)).isTree_iff.mpr (heq.symm ▸ hT.2.1), ha1 hT.2.2⟩
    · intro T₁ _ T₂ _ hEq
      exact mapG.symm.injective hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨mapG T, ?_, mapG.symm_apply_apply T⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha1 := (hmapG_edge T (eE.symm a)).mp hT.2.2
      rw [eE.apply_symm_apply] at ha1
      exact ⟨(hmapG_le T).mp hT.1, (hmapG_iso T).isTree_iff.mp hT.2.1, ha1⟩
    · intro T _
      refine Finset.prod_bij (fun b _ => eE.symm b) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hb1 := (hmapG_edge (mapG.symm T) (eE.symm b)).mpr
        rw [eE.apply_symm_apply, mapG.apply_symm_apply] at hb1
        exact ⟨hb1 hb.1, fun h => hb.2 (eE.symm.injective h)⟩
      · intro b₁ _ b₂ _ hEq
        exact eE.symm.injective hEq
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨eE b, ?_, eE.symm_apply_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hb1 := (hmapG_edge (mapG.symm T) b).mp hb.1
        rw [mapG.apply_symm_apply] at hb1
        exact ⟨hb1, fun h => hb.2 (by rw [← h, eE.symm_apply_apply])⟩
      · intro b _
        rfl
  have hpsi : ∀ y : G₂.edgeSet → ℝ, psiMap G₂ y = Φ (psiMap G₁ (Φ.symm y)) := by
    intro y
    ext a
    simp only [psiMap]
    change treeGrad G₂ y a / treePoly G₂ y =
      treeGrad G₁ (Φ.symm y) (eE.symm a) / treePoly G₁ (Φ.symm y)
    have hy : y = Φ (Φ.symm y) := (Φ.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [hgrad, hpoly]
  obtain ⟨x₁, x₂, hne, hp₁, hp₂, hpsi_eq, hinj₁, hinj₂⟩ := h
  refine ⟨Φ x₁, Φ x₂, fun hEq => hne (Φ.injective hEq),
    by rwa [hpoly], by rwa [hpoly], ?_, ?_, ?_⟩
  · rw [hpsi, hpsi, Φ.symm_apply_apply, Φ.symm_apply_apply, hpsi_eq]
  · have hdiff : HasFDerivAt (psiMap G₁) (fderiv ℝ (psiMap G₁) x₁) (Φ.symm (Φ x₁)) := by
      rw [Φ.symm_apply_apply]
      exact ((contDiffAt_psiMap G₁ hp₁).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => Φ (psiMap G₁ (Φ.symm y)))
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ (psiMap G₁) x₁).comp Φ.symm.toContinuousLinearMap)) (Φ x₁) := by
      have h1 : HasFDerivAt (fun y => psiMap G₁ (Φ.symm y))
          ((fderiv ℝ (psiMap G₁) x₁).comp Φ.symm.toContinuousLinearMap) (Φ x₁) :=
        hdiff.comp (Φ x₁) Φ.symm.hasFDerivAt
      exact Φ.hasFDerivAt.comp (Φ x₁) h1
    have hpsi2 : HasFDerivAt (psiMap G₂)
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ (psiMap G₁) x₁).comp Φ.symm.toContinuousLinearMap)) (Φ x₁) := by
      simpa [funext hpsi] using hcomp
    rw [hpsi2.fderiv]
    exact Φ.injective.comp (hinj₁.comp Φ.symm.injective)
  · have hdiff : HasFDerivAt (psiMap G₁) (fderiv ℝ (psiMap G₁) x₂) (Φ.symm (Φ x₂)) := by
      rw [Φ.symm_apply_apply]
      exact ((contDiffAt_psiMap G₁ hp₂).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => Φ (psiMap G₁ (Φ.symm y)))
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ (psiMap G₁) x₂).comp Φ.symm.toContinuousLinearMap)) (Φ x₂) := by
      have h1 : HasFDerivAt (fun y => psiMap G₁ (Φ.symm y))
          ((fderiv ℝ (psiMap G₁) x₂).comp Φ.symm.toContinuousLinearMap) (Φ x₂) :=
        hdiff.comp (Φ x₂) Φ.symm.hasFDerivAt
      exact Φ.hasFDerivAt.comp (Φ x₂) h1
    have hpsi2 : HasFDerivAt (psiMap G₂)
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ (psiMap G₁) x₂).comp Φ.symm.toContinuousLinearMap)) (Φ x₂) := by
      simpa [funext hpsi] using hcomp
    rw [hpsi2.fderiv]
    exact Φ.injective.comp (hinj₂.comp Φ.symm.injective)

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V}
    (S : Set V) {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hw
  | @cons u u' w hadj q ih =>
    by_cases hu' : u' ∈ S
    · exact ih hu' hw
    · exact ⟨u, hu, u', hu', hadj⟩

private lemma cycleGraph_connected (k : ℕ) : (cycleGraph k).Connected :=
  (cycleDelEdge_connected k 0).mono (cycleDelEdge_le k 0)

theorem not_chordal_hasTwoSmoothPreimages
    (hLift : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), G.Connected → ∀ (v : V),
      (G.induce {u : V | u ≠ v}).Connected →
      2 ≤ Fintype.card {u : V | u ≠ v} →
      HasTwoSmoothPreimages (G.induce {u : V | u ≠ v}) → HasTwoSmoothPreimages G)
    {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hNC : ¬ chordal G) :
    HasTwoSmoothPreimages G := by
  let _ := hn
  unfold chordal at hNC
  push Not at hNC
  obtain ⟨k, v, hv_adj, hv_no_chord⟩ := hNC
  have hv_iff : ∀ i j : Fin (k + 4), (cycleGraph k).Adj i j ↔ G.Adj (v i) (v j) := by
    intro i j
    constructor
    · rintro (rfl | rfl)
      · exact hv_adj i
      · exact (hv_adj j).symm
    · intro h
      by_cases h1 : i + 1 = j
      · exact Or.inl h1
      · exact Or.inr (hv_no_chord i j h h1)
  let S₀ : Finset (Fin n) := Finset.univ.image v
  let e₀ : cycleGraph k ≃g G.induce (S₀ : Set (Fin n)) :=
    { toFun := fun i => ⟨v i, by simp [S₀]⟩
      invFun := fun x =>
        (Finset.mem_image.mp (Finset.mem_coe.mp x.2)).choose
      left_inv := fun i => by
        apply v.injective
        exact (Finset.mem_image.mp (Finset.mem_coe.mp (⟨v i, by simp [S₀]⟩ : (S₀ : Set (Fin n))).2)).choose_spec.2
      right_inv := fun x => by
        apply Subtype.ext
        exact (Finset.mem_image.mp (Finset.mem_coe.mp x.2)).choose_spec.2
      map_rel_iff' := fun {i j} => by
        exact (hv_iff i j).symm }
  have hS₀_two : HasTwoSmoothPreimages (G.induce (S₀ : Set (Fin n))) :=
    hasTwoSmoothPreimages_of_iso e₀ (cycle_hasTwoSmoothPreimages k)
  have hS₀_conn : (G.induce (S₀ : Set (Fin n))).Connected :=
    e₀.connected_iff.mp (cycleGraph_connected k)
  have hS₀_card : 2 ≤ S₀.card := by
    have : S₀.card = k + 4 := by
      rw [Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
    omega
  have hind : ∀ (m : ℕ) (S : Finset (Fin n)),
      n - S.card = m →
      2 ≤ S.card →
      (G.induce (S : Set (Fin n))).Connected →
      HasTwoSmoothPreimages (G.induce (S : Set (Fin n))) →
      HasTwoSmoothPreimages G := by
    intro m
    induction m with
    | zero =>
      intro S hm _ _ hSTwo
      have hcard_le : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hS_univ : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_fin]
        omega
      let eUniv : G.induce (S : Set (Fin n)) ≃g G :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, by simp [hS_univ]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact hasTwoSmoothPreimages_of_iso eUniv hSTwo
    | succ m ih =>
      intro S hm hScard hSconn hSTwo
      have hS_lt : S.card < n := by omega
      have hex_notMem : ∃ w : Fin n, w ∉ S := by
        by_contra hall
        push Not at hall
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hS_lt
        omega
      obtain ⟨w, hw⟩ := hex_notMem
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hS_ne
      obtain ⟨p⟩ := hG u₀ w
      obtain ⟨a, haS, b, hbS, hab⟩ :=
        exists_adj_mem_notMem_of_walk (S : Set (Fin n)) p hu₀ hw
      let S' : Finset (Fin n) := insert b S
      let H' := G.induce (S' : Set (Fin n))
      have haS' : a ∈ (S' : Set (Fin n)) := Finset.mem_insert_of_mem haS
      have hbS' : b ∈ (S' : Set (Fin n)) := Finset.mem_insert_self b S
      let v_b : (S' : Set (Fin n)) := ⟨b, hbS'⟩
      have hH'_conn : H'.Connected := by
        have hreach_a : ∀ x : (S' : Set (Fin n)), H'.Reachable ⟨a, haS'⟩ x := by
          intro x
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxb | hxS
          · have : x = v_b := Subtype.ext hxb
            rw [this]
            exact SimpleGraph.Adj.reachable hab
          · let hsub : G.induce (S : Set (Fin n)) →g H' :=
              { toFun := fun y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
                map_rel' := fun h => h }
            obtain ⟨q⟩ := hSconn ⟨a, haS⟩ ⟨x.1, hxS⟩
            have hq : H'.Walk ⟨a, haS'⟩ x := by
              have hq0 := q.map hsub
              have hdst : hsub ⟨x.1, hxS⟩ = x := Subtype.ext rfl
              simpa [hsub, hdst] using hq0
            exact ⟨hq⟩
        exact SimpleGraph.Connected.mk fun x y => (hreach_a x).symm.trans (hreach_a y)
      let iso : G.induce (S : Set (Fin n)) ≃g H'.induce {u : (S' : Set (Fin n)) | u ≠ v_b} :=
        { toFun := fun x =>
            ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
              fun h => hbS (by
                have hval : x.1 = b := congrArg Subtype.val h
                exact hval ▸ x.2)⟩
          invFun := fun y =>
            ⟨y.1.1, (Finset.mem_insert.mp (Finset.mem_coe.mp y.1.2)).resolve_left
              (fun h => y.2 (Subtype.ext h))⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun y => Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      have hHsub_conn : (H'.induce {u : (S' : Set (Fin n)) | u ≠ v_b}).Connected :=
        iso.connected_iff.mp hSconn
      have hcard_sub : 2 ≤ Fintype.card {u : (S' : Set (Fin n)) | u ≠ v_b} := by
        have hEq1 : Fintype.card {u : (S' : Set (Fin n)) | u ≠ v_b} =
            Fintype.card (S : Set (Fin n)) :=
          Fintype.card_congr iso.toEquiv.symm
        have hEq2 : Fintype.card (S : Set (Fin n)) = S.card := by
          rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe),
            Fintype.card_coe]
        rw [hEq1, hEq2]
        exact hScard
      have hTwo_sub : HasTwoSmoothPreimages (H'.induce {u : (S' : Set (Fin n)) | u ≠ v_b}) :=
        hasTwoSmoothPreimages_of_iso iso hSTwo
      have hS'_two : HasTwoSmoothPreimages H' :=
        hLift H' hH'_conn v_b hHsub_conn hcard_sub hTwo_sub
      have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hbS
      exact ih S' (by omega) (by omega) hH'_conn hS'_two
  exact hind (n - S₀.card) S₀ rfl hS₀_card hS₀_conn hS₀_two

end OMA_2402.Mod3

end Mod3Section

section Mod4Section

open scoped BigOperators Matrix Classical Topology
open OMA_2402

namespace OMA_2402.Mod4

section SmoothHelpers

lemma contDiffAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 1 (f i) x) :
    ContDiffAt ℝ 1 (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using contDiffAt_const (c := (1 : ℝ))
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ 1 (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 1 (fun y => ∏ i ∈ s, f i y) x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul : ContDiffAt ℝ 1 (fun y => f a y * ∏ i ∈ s, f i y) x := hfa.mul hfs
    simpa [Finset.prod_insert ha] using hmul

lemma contDiffAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (A : E → Matrix ι ι ℝ) (x : E)
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) :
    ContDiffAt ℝ 1 (fun y => (A y).det) x := by
  have heq : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A y (σ i) i := by
    ext y
    rw [Matrix.det_apply']
  rw [heq]
  refine ContDiffAt.sum fun σ _ => ?_
  refine contDiffAt_const.mul ?_
  exact contDiffAt_finset_prod Finset.univ (fun i y => A y (σ i) i) x fun i _ => hA (σ i) i

lemma contDiffAt_matrix_adjugate {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (A : E → Matrix ι ι ℝ) (x : E)
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) (i j : ι) :
    ContDiffAt ℝ 1 (fun y => (A y).adjugate i j) x := by
  have heq : (fun y => (A y).adjugate i j) =
      fun y => ((A y).updateRow j (Pi.single i 1)).det := by
    ext y
    exact Matrix.adjugate_apply (A y) i j
  rw [heq]
  refine contDiffAt_matrix_det (fun y => (A y).updateRow j (Pi.single i 1)) x fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have hconst : (fun y : E => (A y).updateRow r (Pi.single i (1 : ℝ)) r c) =
        fun _ : E => (Pi.single i (1 : ℝ) : ι → ℝ) c := by
      ext y
      simp [Matrix.updateRow_self]
    rw [hconst]
    exact contDiffAt_const
  · have hne : (fun y : E => (A y).updateRow j (Pi.single i (1 : ℝ)) r c) =
        fun y : E => A y r c := by
      ext y
      simp [Matrix.updateRow_ne hr]
    rw [hne]
    exact hA r c

lemma contDiffAt_matrix_inv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (A : E → Matrix ι ι ℝ) (x : E)
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x)
    (hdet : (A x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ 1 (fun y => (A y)⁻¹ i j) x := by
  have heq : (fun y => (A y)⁻¹ i j) =
      fun y => (A y).det⁻¹ * (A y).adjugate i j := by
    ext y
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_matrix_det A x hA).inv hdet).mul (contDiffAt_matrix_adjugate A x hA i j)

lemma contDiffAt_treePoly {W : Type*} [Fintype W] (K : SimpleGraph W) (x : K.edgeSet → ℝ) :
    ContDiffAt ℝ 1 (treePoly K) x := by
  unfold treePoly
  refine ContDiffAt.sum fun T _ => ?_
  refine contDiffAt_finset_prod _ (fun e y => y e) x fun e _ => ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K.edgeSet => ℝ) e).contDiff.contDiffAt

lemma contDiffAt_treeGrad {W : Type*} [Fintype W] (K : SimpleGraph W)
    (e : K.edgeSet) (x : K.edgeSet → ℝ) :
    ContDiffAt ℝ 1 (fun y => treeGrad K y e) x := by
  unfold treeGrad
  refine ContDiffAt.sum fun T _ => ?_
  refine contDiffAt_finset_prod _ (fun a y => y a) x fun a _ => ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K.edgeSet => ℝ) a).contDiff.contDiffAt

lemma contDiffAt_psiMap {W : Type*} [Fintype W] (K : SimpleGraph W)
    (x : K.edgeSet → ℝ) (hx : treePoly K x ≠ 0) :
    ContDiffAt ℝ 1 (psiMap K) x := by
  refine contDiffAt_pi.2 fun e => ?_
  exact (contDiffAt_treeGrad K e x).div (contDiffAt_treePoly K x) hx

lemma exists_localInverse_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (f : E → F) (a : E)
    (hf : ContDiffAt ℝ 1 f a)
    (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ (e : OpenPartialHomeomorph E F) (W : Set F),
      (e : E → F) = f ∧
      f a ∈ W ∧
      IsOpen W ∧
      W ⊆ e.target ∧
      e.symm (f a) = a ∧
      ∀ y ∈ W,
        e.symm y ∈ e.source ∧
        f (e.symm y) = y ∧
        DifferentiableAt ℝ f (e.symm y) ∧
        Function.Injective (fderiv ℝ f (e.symm y)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsurj : Function.Surjective (fderiv ℝ f a) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let f' : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hf'_eq : (f' : E →L[ℝ] F) = fderiv ℝ f a := by
    ext x
    rfl
  have hf' : HasFDerivAt f (f' : E →L[ℝ] F) a := by
    rw [hf'_eq]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have h1inf : (1 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  let e : OpenPartialHomeomorph E F := hf.toOpenPartialHomeomorph f hf' h10
  have hcoe : (e : E → F) = f := rfl
  have hsymm_eq : e.symm = hf.localInverse hf' h10 := rfl
  have hsymm_fa : e.symm (f a) = a := hf.localInverse_apply_image hf' h10
  have hsymm_cd : ContDiffAt ℝ 1 e.symm (f a) := by
    rw [hsymm_eq]
    exact hf.to_localInverse hf' h10
  have hsymm_ev : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ 1 e.symm y := hsymm_cd.eventually h1inf
  have hf_ev : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 f x := hf.eventually h1inf
  have hsymm_cont : ContinuousAt e.symm (f a) :=
    (hf.hasStrictFDerivAt' hf' h10).localInverse_continuousAt
  have hf_symm_ev : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ 1 f (e.symm y) := by
    have htd : Filter.Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
      simpa [hsymm_fa] using hsymm_cont.tendsto
    exact htd.eventually hf_ev
  have htgt_nhds : e.target ∈ 𝓝 (f a) :=
    e.open_target.mem_nhds (hf.image_mem_toOpenPartialHomeomorph_target hf' h10)
  have hall : ∀ᶠ y in 𝓝 (f a),
      y ∈ e.target ∧ ContDiffAt ℝ 1 e.symm y ∧ ContDiffAt ℝ 1 f (e.symm y) :=
    (Filter.eventually_iff.2 htgt_nhds).and (hsymm_ev.and hf_symm_ev)
  rcases mem_nhds_iff.mp hall with ⟨W, hWsub, hWopen, hfaW⟩
  refine ⟨e, W, hcoe, hfaW, hWopen, fun y hy => (hWsub hy).1, hsymm_fa, ?_⟩
  intro y hy
  rcases hWsub hy with ⟨hytgt, hcd_symm, hcd_f⟩
  have hsrc : e.symm y ∈ e.source := e.map_target hytgt
  have hright : f (e.symm y) = y := e.right_inv hytgt
  have hdiff_symm : DifferentiableAt ℝ e.symm y := hcd_symm.differentiableAt h10
  have hdiff_f : DifferentiableAt ℝ f (e.symm y) := hcd_f.differentiableAt h10
  have hcomp_ev : (f ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [hWopen.mem_nhds hy] with z hz
    exact e.right_inv (hWsub hz).1
  have hcomp_deriv :
      HasFDerivAt (f ∘ e.symm)
        ((fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y)) y := by
    have hf_d : HasFDerivAt f (fderiv ℝ f (e.symm y)) (e.symm y) := hdiff_f.hasFDerivAt
    have hg_d : HasFDerivAt e.symm (fderiv ℝ e.symm y) y := hdiff_symm.hasFDerivAt
    exact hf_d.comp y hg_d
  have hid_deriv : HasFDerivAt (f ∘ e.symm) (ContinuousLinearMap.id ℝ F) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq hcomp_ev
  have hcomp_eq :
      (fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ F :=
    hcomp_deriv.unique hid_deriv
  have hsurj_y : Function.Surjective (fderiv ℝ f (e.symm y)) := by
    intro w
    refine ⟨fderiv ℝ e.symm y w, ?_⟩
    have := congrArg (fun L : F →L[ℝ] F => L w) hcomp_eq
    simpa using this
  have hinj_y : Function.Injective (fderiv ℝ f (e.symm y)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj_y
  exact ⟨hsrc, hright, hdiff_f, hinj_y⟩

lemma hasFDerivAt_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : Bᵀ = B) (p₀ : ι → ℝ) :
    HasFDerivAt (fun p : ι → ℝ => dotProduct p (B *ᵥ p))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun δp => 2 * dotProduct p₀ (B *ᵥ δp)
           map_add' := fun x y => by
             simp [Matrix.mulVec_add, dotProduct_add, mul_add]
           map_smul' := fun c x => by
             rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
             ring } : (ι → ℝ) →ₗ[ℝ] ℝ)) p₀ := by
  have heq : (fun p : ι → ℝ => dotProduct p (B *ᵥ p)) =
      fun p => ∑ i : ι, ∑ j : ι, p i * (B i j * p j) := by
    ext p
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]
  have hterm : ∀ i j : ι,
      HasFDerivAt (fun p : ι → ℝ => p i * (B i j * p j))
        (p₀ i • (B i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) +
          (B i j * p₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p₀ := by
    intro i j
    have hi : HasFDerivAt (fun p : ι → ℝ => p i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
    have hj : HasFDerivAt (fun p : ι → ℝ => B i j * p j)
        (B i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) p₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt).const_mul (B i j)
    exact hi.fun_mul hj
  have hsum : HasFDerivAt (fun p : ι → ℝ => ∑ i : ι, ∑ j : ι, p i * (B i j * p j))
      (∑ i : ι, ∑ j : ι,
        (p₀ i • (B i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) +
          (B i j * p₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) p₀ := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact HasFDerivAt.fun_sum fun j _ => hterm i j
  have hL :
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun δp => 2 * dotProduct p₀ (B *ᵥ δp)
           map_add' := fun x y => by
             simp [Matrix.mulVec_add, dotProduct_add, mul_add]
           map_smul' := fun c x => by
             rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
             ring } : (ι → ℝ) →ₗ[ℝ] ℝ)) =
      ∑ i : ι, ∑ j : ι,
        (p₀ i • (B i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) +
          (B i j * p₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) := by
    ext δp
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have hsplit :
        (∑ i : ι, ∑ j : ι, (p₀ i * (B i j * δp j) + B i j * p₀ j * δp i)) =
        (∑ i : ι, ∑ j : ι, p₀ i * (B i j * δp j)) +
        (∑ i : ι, ∑ j : ι, B i j * p₀ j * δp i) := by
      simp [Finset.sum_add_distrib]
    rw [hsplit]
    have hfirst : (∑ i : ι, ∑ j : ι, p₀ i * (B i j * δp j)) = dotProduct p₀ (B *ᵥ δp) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsecond : (∑ i : ι, ∑ j : ι, B i j * p₀ j * δp i) = dotProduct p₀ (B *ᵥ δp) := by
      rw [Finset.sum_comm]
      have hsymm : ∀ j i : ι, B i j = B j i := fun j i => by
        have := congrFun (congrFun hB j) i
        simpa [Matrix.transpose_apply] using this
      calc
        (∑ j : ι, ∑ i : ι, B i j * p₀ j * δp i)
            = ∑ j : ι, ∑ i : ι, p₀ j * (B j i * δp i) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hsymm j i]
              ring
        _ = dotProduct p₀ (B *ᵥ δp) := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hfirst, hsecond]
    ring
  rw [hL]
  exact hsum

end SmoothHelpers

section GraphSetup

variable {V : Type}

abbrev VH (v : V) := ({u : V | u ≠ v} : Set V)
abbrev indGraph (G : SimpleGraph V) (v : V) : SimpleGraph (VH v) := G.induce {u : V | u ≠ v}
abbrev VH' (v : V) (k : VH v) := {u : VH v // u ≠ k}
abbrev Nbr (G : SimpleGraph V) (v : V) := {u : VH v // G.Adj v u.1}
abbrev Nbr' (G : SimpleGraph V) (v : V) (k : VH v) := {u : VH' v k // G.Adj v u.1.1}

abbrev LiftZ (G : SimpleGraph V) (v : V) (k : VH v) :=
  ((indGraph G v).edgeSet → ℝ) × (Nbr' G v k → ℝ) × ℝ
abbrev LiftX (G : SimpleGraph V) (v : V) (k : VH v) :=
  ℝ × LiftZ G v k
abbrev LiftY (G : SimpleGraph V) (v : V) :=
  ℝ × ((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ)

lemma exists_neighbor_of_connected [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (v : V)
    (hcard : 2 ≤ Fintype.card {u : V | u ≠ v}) :
    ∃ k : VH v, G.Adj v k.1 := by
  have hpos : 0 < Fintype.card {u : V | u ≠ v} := by omega
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨p⟩ := hG v u₀.1
  generalize hw : u₀.1 = w at p
  cases p with
  | nil => exact False.elim (u₀.2 hw)
  | @cons _ z _ hadj _ =>
    exact ⟨⟨z, hadj.ne'⟩, hadj⟩

noncomputable def edgeEquivSymmFun (G : SimpleGraph V) (v : V) :
    (indGraph G v).edgeSet ⊕ Nbr G v → G.edgeSet
  | Sum.inl e =>
    ⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeSet, indGraph] using he⟩
  | Sum.inr u => ⟨s(v, u.1.1), u.2⟩

lemma edgeEquivSymmFun_bijective (G : SimpleGraph V) (v : V) :
    Function.Bijective (edgeEquivSymmFun G v) := by
  constructor
  · intro x y hxy
    cases x with
    | inl e₁ =>
      cases y with
      | inl e₂ =>
        congr 1
        apply Subtype.ext
        have hmap : e₁.1.map Subtype.val = e₂.1.map Subtype.val := congrArg Subtype.val hxy
        exact Sym2.map.injective Subtype.val_injective hmap
      | inr u =>
        exfalso
        have hmap : e₁.1.map Subtype.val = s(v, u.1.1) := congrArg Subtype.val hxy
        have hv : v ∈ e₁.1.map Subtype.val := by
          rw [hmap]
          exact Sym2.mem_mk_left v u.1.1
        rcases Sym2.mem_map.mp hv with ⟨a, _, ha⟩
        exact a.2 ha
    | inr u₁ =>
      cases y with
      | inl e₂ =>
        exfalso
        have hmap : s(v, u₁.1.1) = e₂.1.map Subtype.val := congrArg Subtype.val hxy
        have hv : v ∈ e₂.1.map Subtype.val := by
          rw [← hmap]
          exact Sym2.mem_mk_left v u₁.1.1
        rcases Sym2.mem_map.mp hv with ⟨a, _, ha⟩
        exact a.2 ha
      | inr u₂ =>
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        have hpair : s(v, u₁.1.1) = s(v, u₂.1.1) := congrArg Subtype.val hxy
        rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (u₂.1.2 h.symm)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      by_cases ha : a = v
      · subst ha
        refine ⟨Sum.inr ⟨⟨b, hab.ne'⟩, hab⟩, ?_⟩
        rfl
      · by_cases hb : b = v
        · subst hb
          refine ⟨Sum.inr ⟨⟨a, hab.ne⟩, hab.symm⟩, ?_⟩
          apply Subtype.ext
          exact Sym2.eq_swap
        · refine ⟨Sum.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, ?_⟩
          rfl

noncomputable def edgeEquiv (G : SimpleGraph V) (v : V) :
    G.edgeSet ≃ (indGraph G v).edgeSet ⊕ Nbr G v :=
  (Equiv.ofBijective (edgeEquivSymmFun G v) (edgeEquivSymmFun_bijective G v)).symm

lemma edgeEquiv_symm_inl (G : SimpleGraph V) (v : V) (e : (indGraph G v).edgeSet) :
    (edgeEquiv G v).symm (Sum.inl e) = edgeEquivSymmFun G v (Sum.inl e) := rfl

lemma edgeEquiv_symm_inr (G : SimpleGraph V) (v : V) (u : Nbr G v) :
    (edgeEquiv G v).symm (Sum.inr u) = ⟨s(v, u.1.1), u.2⟩ := rfl

noncomputable def edgeSplitCLE [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.edgeSet → ℝ) ≃L[ℝ] ((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ) :=
  ({ toFun := fun w =>
      (fun e => w ((edgeEquiv G v).symm (Sum.inl e)),
       fun u => w ((edgeEquiv G v).symm (Sum.inr u)))
     invFun := fun p e => Sum.elim p.1 p.2 (edgeEquiv G v e)
     left_inv := fun w => by
       ext e
       cases h : edgeEquiv G v e with
       | inl e' =>
         have he : e = (edgeEquiv G v).symm (Sum.inl e') := by
           rw [← h, Equiv.symm_apply_apply]
         simp [he]
       | inr u =>
         have he : e = (edgeEquiv G v).symm (Sum.inr u) := by
           rw [← h, Equiv.symm_apply_apply]
         simp [he]
     right_inv := fun p => by
       ext x <;> simp
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    (G.edgeSet → ℝ) ≃ₗ[ℝ] ((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ)).toContinuousLinearEquiv

noncomputable def vertEquivSymmFun (v : V) (k : VH v) :
    VH' v k ⊕ Unit → {u : V // u ≠ k.1}
  | Sum.inl u => ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩
  | Sum.inr () => ⟨v, k.2.symm⟩

lemma vertEquivSymmFun_bijective (v : V) (k : VH v) :
    Function.Bijective (vertEquivSymmFun v k) := by
  constructor
  · intro x y hxy
    cases x with
    | inl u₁ =>
      cases y with
      | inl u₂ =>
        dsimp only [vertEquivSymmFun] at hxy
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (Subtype.val : {u : V // u ≠ k.1} → V) hxy
      | inr u =>
        cases u
        dsimp only [vertEquivSymmFun] at hxy
        exact False.elim (u₁.1.2 (congrArg (Subtype.val : {u : V // u ≠ k.1} → V) hxy))
    | inr u =>
      cases u
      cases y with
      | inl u₂ =>
        dsimp only [vertEquivSymmFun] at hxy
        exact False.elim (u₂.1.2 (congrArg (Subtype.val : {u : V // u ≠ k.1} → V) hxy).symm)
      | inr u' =>
        cases u'
        rfl
  · rintro ⟨w, hw⟩
    by_cases hwv : w = v
    · subst hwv
      exact ⟨Sum.inr (), rfl⟩
    · have hne : (⟨w, hwv⟩ : VH v) ≠ k := fun h => hw (congrArg Subtype.val h)
      exact ⟨Sum.inl ⟨⟨w, hwv⟩, hne⟩, rfl⟩

noncomputable def vertEquiv (v : V) (k : VH v) :
    {u : V // u ≠ k.1} ≃ VH' v k ⊕ Unit :=
  (Equiv.ofBijective (vertEquivSymmFun v k) (vertEquivSymmFun_bijective v k)).symm

@[simp]
lemma vertEquiv_symm_inl (v : V) (k : VH v) (u : VH' v k) :
    ((vertEquiv v k).symm (Sum.inl u)).1 = u.1.1 := rfl

@[simp]
lemma vertEquiv_symm_inr (v : V) (k : VH v) :
    ((vertEquiv v k).symm (Sum.inr ())).1 = v := rfl

lemma vertEquiv_inl (v : V) (k : VH v) (u : VH' v k) (hu : u.1.1 ≠ k.1) :
    vertEquiv v k ⟨u.1.1, hu⟩ = Sum.inl u := by
  apply (vertEquiv v k).symm.injective
  simp [vertEquiv, vertEquivSymmFun]

lemma vertEquiv_inr (v : V) (k : VH v) (hv : v ≠ k.1) :
    vertEquiv v k ⟨v, hv⟩ = Sum.inr () := by
  apply (vertEquiv v k).symm.injective
  simp [vertEquiv, vertEquivSymmFun]

noncomputable def nbrEquiv (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1) :
    Nbr G v ≃ Nbr' G v k ⊕ Unit where
  toFun u := if h : u.1 = k then Sum.inr () else Sum.inl ⟨⟨u.1, h⟩, u.2⟩
  invFun
    | Sum.inl u => ⟨u.1.1, u.2⟩
    | Sum.inr () => ⟨k, hk⟩
  left_inv u := by
    by_cases h : u.1 = k
    · simp only [dif_pos h]
      apply Subtype.ext
      exact h.symm
    · simp [dif_neg h]
  right_inv x := by
    cases x with
    | inl u =>
      simp [u.1.2]
    | inr u =>
      cases u
      simp

lemma card_nbr_eq [Fintype V] (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1) :
    Fintype.card (Nbr G v) = Fintype.card (Nbr' G v k) + 1 := by
  simpa using Fintype.card_congr (nbrEquiv G v k hk)

lemma finrank_liftZ_eq [Fintype V] (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1) :
    Module.finrank ℝ (LiftZ G v k) =
      Module.finrank ℝ (((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ)) := by
  simp [LiftZ, Module.finrank_prod, card_nbr_eq G v k hk]

lemma finrank_liftX_eq_liftY [Fintype V] (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1) :
    Module.finrank ℝ (LiftX G v k) = Module.finrank ℝ (LiftY G v) := by
  simp [LiftX, LiftY, LiftZ, Module.finrank_prod, card_nbr_eq G v k hk]

end GraphSetup

section Step2PolyPerturb

variable {W : Type} [Fintype W]

noncomputable def adjSubDetPoly (H : SimpleGraph W) (k : W) (P : {u : W // u ≠ k} → Prop) :
    MvPolynomial H.edgeSet ℝ :=
  (((reducedLaplacian H k (fun e => MvPolynomial.X e)).adjugate).submatrix
    (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det

lemma mapMatrix_eval_reducedLaplacian (H : SimpleGraph W) (k : W) (x : H.edgeSet → ℝ) :
    (MvPolynomial.eval x).mapMatrix
      (reducedLaplacian H k (fun e => MvPolynomial.X e)) =
      reducedLaplacian H k x := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, reducedLaplacian,
    Matrix.submatrix_apply, laplacian, Matrix.of_apply]
  by_cases h : a.1 = b.1
  · simp only [if_pos h, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold edgeWeight
    by_cases hadj : H.Adj a.1 z
    · simp [dif_pos hadj]
    · simp [dif_neg hadj]
  · simp only [if_neg h, map_neg]
    congr 1
    unfold edgeWeight
    by_cases hadj : H.Adj a.1 b.1
    · simp [dif_pos hadj]
    · simp [dif_neg hadj]

lemma eval_adjSubDetPoly (H : SimpleGraph W) (k : W) (P : {u : W // u ≠ k} → Prop)
    (x : H.edgeSet → ℝ) :
    MvPolynomial.eval x (adjSubDetPoly H k P) =
      (((reducedLaplacian H k x).adjugate).submatrix
        (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det := by
  unfold adjSubDetPoly
  rw [RingHom.map_det]
  congr 1
  have hsub :
      (MvPolynomial.eval x).mapMatrix
        (((reducedLaplacian H k (fun e => MvPolynomial.X e)).adjugate).submatrix
          (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})) =
      (((MvPolynomial.eval x).mapMatrix
        (reducedLaplacian H k (fun e => MvPolynomial.X e)).adjugate).submatrix
          (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})) := by
    ext i j
    rfl
  rw [hsub, RingHom.map_adjugate, mapMatrix_eval_reducedLaplacian]

lemma adjSubDet_eq_det_pow_mul_invSubDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Prop} (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ((M.adjugate).submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // P x} → ι)).det =
      M.det ^ Fintype.card {x // P x} *
        ((M⁻¹).submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // P x} → ι)).det := by
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hM]
  rw [hadj]
  have hsub : (M.det • M⁻¹).submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // P x} → ι) =
      M.det • ((M⁻¹).submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // P x} → ι)) := by
    ext i j
    rfl
  rw [hsub, Matrix.det_smul]

lemma adjSubDetPoly_ne_zero
    (hPosDefSub : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected →
      ∀ (k : W) (P : {u : W // u ≠ k} → Prop),
      (reducedLaplacian H k (fun _ => (1 : ℝ))).det ≠ 0 ∧
      (((reducedLaplacian H k (fun _ => (1 : ℝ)))⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    (H : SimpleGraph W) (hH : H.Connected) (k : W) (P : {u : W // u ≠ k} → Prop) :
    adjSubDetPoly H k P ≠ 0 := by
  intro hzero
  have heval0 : MvPolynomial.eval (fun _ => (1 : ℝ)) (adjSubDetPoly H k P) = 0 := by
    simp [hzero]
  rw [eval_adjSubDetPoly] at heval0
  obtain ⟨hdet, hsub⟩ := hPosDefSub H hH k P
  rw [adjSubDet_eq_det_pow_mul_invSubDet _ hdet] at heval0
  exact mul_ne_zero (pow_ne_zero _ hdet) hsub heval0

lemma continuous_eval_adjSubDetPoly (H : SimpleGraph W) (k : W) (P : {u : W // u ≠ k} → Prop) :
    Continuous (fun x : H.edgeSet → ℝ => MvPolynomial.eval x (adjSubDetPoly H k P)) := by
  have heq : (fun x : H.edgeSet → ℝ => MvPolynomial.eval x (adjSubDetPoly H k P)) =
      fun x => (((reducedLaplacian H k x).adjugate).submatrix
        (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det := by
    ext x
    exact eval_adjSubDetPoly H k P x
  rw [heq]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hL : ∀ i j : {u : W // u ≠ k},
      ContDiffAt ℝ 1 (fun y : H.edgeSet → ℝ => reducedLaplacian H k y i j) x := by
    intro i j
    simp only [reducedLaplacian, Matrix.submatrix_apply, laplacian, Matrix.of_apply]
    by_cases h : i.1 = j.1
    · simp only [if_pos h]
      refine ContDiffAt.sum fun z _ => ?_
      unfold edgeWeight
      by_cases hadj : H.Adj i.1 z
      · simp only [dif_pos hadj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H.edgeSet => ℝ) ⟨s(i.1, z), hadj⟩).contDiff.contDiffAt
      · simp only [dif_neg hadj]
        exact contDiffAt_const
    · simp only [if_neg h]
      unfold edgeWeight
      by_cases hadj : H.Adj i.1 j.1
      · simp only [dif_pos hadj]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H.edgeSet => ℝ) ⟨s(i.1, j.1), hadj⟩).contDiff.contDiffAt).neg
      · simp only [dif_neg hadj]
        exact contDiffAt_const
  have hadj : ∀ i j : {u // P u},
      ContDiffAt ℝ 1 (fun y : H.edgeSet → ℝ =>
        ((reducedLaplacian H k y).adjugate).submatrix
          (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k}) i j) x :=
    fun i j => contDiffAt_matrix_adjugate (fun y => reducedLaplacian H k y) x hL i.1 j.1
  exact (contDiffAt_matrix_det _ x hadj).continuousAt

lemma exists_good_twin_points
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hPosDefSub : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected →
      ∀ (k : W) (P : {u : W // u ≠ k} → Prop),
      (reducedLaplacian H k (fun _ => (1 : ℝ))).det ≠ 0 ∧
      (((reducedLaplacian H k (fun _ => (1 : ℝ)))⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    (hPolyOpen : ∀ {σ : Type} [Fintype σ] (P : MvPolynomial σ ℝ), P ≠ 0 →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty → ∃ x ∈ U, MvPolynomial.eval x P ≠ 0)
    (H : SimpleGraph W) (hH : H.Connected) (k : W) (P : {u : W // u ≠ k} → Prop)
    (hTwo : HasTwoSmoothPreimages H) :
    ∃ (x₁ x₂ y : H.edgeSet → ℝ),
      x₁ ≠ x₂ ∧
      psiMap H x₁ = y ∧
      psiMap H x₂ = y ∧
      (reducedLaplacian H k x₁).det ≠ 0 ∧
      (reducedLaplacian H k x₂).det ≠ 0 ∧
      Function.Injective (fderiv ℝ (psiMap H) x₁) ∧
      Function.Injective (fderiv ℝ (psiMap H) x₂) ∧
      (((reducedLaplacian H k x₁)⁻¹).submatrix
        (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det ≠ 0 ∧
      (((reducedLaplacian H k x₂)⁻¹).submatrix
        (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det ≠ 0 := by
  rcases hTwo with ⟨a₁, a₂, hne, htp₁, htp₂, hpsi, hinj₁, hinj₂⟩
  let y₀ := psiMap H a₁
  have hpsi₂ : psiMap H a₂ = y₀ := hpsi.symm
  obtain ⟨e₁, W₁, _, hy₀W₁, hW₁open, hW₁tgt, he₁_symm, he₁_props⟩ :=
    exists_localInverse_open rfl (psiMap H) a₁ (contDiffAt_psiMap H a₁ htp₁) hinj₁
  obtain ⟨e₂, W₂, _, hy₀W₂, hW₂open, hW₂tgt, he₂_symm, he₂_props⟩ :=
    exists_localInverse_open rfl (psiMap H) a₂ (contDiffAt_psiMap H a₂ htp₂) hinj₂
  rw [hpsi₂] at hy₀W₂ he₂_symm
  obtain ⟨U₁, U₂, hU₁open, hU₂open, ha₁U₁, ha₂U₂, hdisj⟩ := t2_separation hne
  have htp_cont : Continuous (treePoly H) :=
    continuous_iff_continuousAt.2 fun x => (contDiffAt_treePoly H x).continuousAt
  have hTopen : IsOpen {x : H.edgeSet → ℝ | treePoly H x ≠ 0} :=
    isOpen_ne_fun htp_cont continuous_const
  have hW₁_cont : ContinuousAt e₁.symm y₀ := e₁.continuousAt_symm (hW₁tgt hy₀W₁)
  have hW₂_cont : ContinuousAt e₂.symm y₀ := e₂.continuousAt_symm (hW₂tgt hy₀W₂)
  have hnhds₁ : ∀ᶠ y in 𝓝 y₀, e₁.symm y ∈ U₁ ∩ {x | treePoly H x ≠ 0} := by
    have hmem : U₁ ∩ {x | treePoly H x ≠ 0} ∈ 𝓝 (e₁.symm y₀) := by
      rw [he₁_symm]
      exact (hU₁open.inter hTopen).mem_nhds ⟨ha₁U₁, htp₁⟩
    exact hW₁_cont.tendsto.eventually hmem
  have hnhds₂ : ∀ᶠ y in 𝓝 y₀, e₂.symm y ∈ U₂ ∩ {x | treePoly H x ≠ 0} := by
    have hmem : U₂ ∩ {x | treePoly H x ≠ 0} ∈ 𝓝 (e₂.symm y₀) := by
      rw [he₂_symm]
      exact (hU₂open.inter hTopen).mem_nhds ⟨ha₂U₂, htp₂⟩
    exact hW₂_cont.tendsto.eventually hmem
  have hnhdsW : ∀ᶠ y in 𝓝 y₀,
      y ∈ W₁ ∩ W₂ ∧ e₁.symm y ∈ U₁ ∩ {x | treePoly H x ≠ 0} ∧
      e₂.symm y ∈ U₂ ∩ {x | treePoly H x ≠ 0} :=
    (Filter.eventually_iff.2 ((hW₁open.inter hW₂open).mem_nhds ⟨hy₀W₁, hy₀W₂⟩)).and
      (hnhds₁.and hnhds₂)
  rcases mem_nhds_iff.mp hnhdsW with ⟨U, hUsub, hUopen, hy₀U⟩
  have hQne : adjSubDetPoly H k P ≠ 0 := adjSubDetPoly_ne_zero hPosDefSub H hH k P
  have hIm₁_open : IsOpen (e₁.symm '' U) :=
    e₁.isOpen_image_symm_of_subset_target hUopen fun y hy => hW₁tgt (hUsub hy).1.1
  have hIm₁_nonempty : (e₁.symm '' U).Nonempty := ⟨e₁.symm y₀, y₀, hy₀U, rfl⟩
  obtain ⟨x₁', ⟨y₁, hy₁U, rfl⟩, hx₁'Q⟩ := hPolyOpen (adjSubDetPoly H k P) hQne _ hIm₁_open hIm₁_nonempty
  have hQ_cont : Continuous (fun x : H.edgeSet → ℝ => MvPolynomial.eval x (adjSubDetPoly H k P)) :=
    continuous_eval_adjSubDetPoly H k P
  have hQ_comp_cont : ContinuousAt (fun y => MvPolynomial.eval (e₁.symm y) (adjSubDetPoly H k P)) y₁ :=
    (hQ_cont.continuousAt).comp (e₁.continuousAt_symm (hW₁tgt (hUsub hy₁U).1.1))
  have hnhdsU' : ∀ᶠ y in 𝓝 y₁, y ∈ U ∧ MvPolynomial.eval (e₁.symm y) (adjSubDetPoly H k P) ≠ 0 :=
    (Filter.eventually_iff.2 (hUopen.mem_nhds hy₁U)).and
      (hQ_comp_cont.eventually (isOpen_ne.mem_nhds hx₁'Q))
  rcases mem_nhds_iff.mp hnhdsU' with ⟨U', hU'sub, hU'open, hy₁U'⟩
  have hIm₂_open : IsOpen (e₂.symm '' U') :=
    e₂.isOpen_image_symm_of_subset_target hU'open fun y hy => hW₂tgt (hUsub (hU'sub hy).1).1.2
  have hIm₂_nonempty : (e₂.symm '' U').Nonempty := ⟨e₂.symm y₁, y₁, hy₁U', rfl⟩
  obtain ⟨x₂, ⟨y, hyU', rfl⟩, hx₂Q⟩ := hPolyOpen (adjSubDetPoly H k P) hQne _ hIm₂_open hIm₂_nonempty
  have hyU : y ∈ U := (hU'sub hyU').1
  have hx₁Q : MvPolynomial.eval (e₁.symm y) (adjSubDetPoly H k P) ≠ 0 := (hU'sub hyU').2
  have hyW₁ : y ∈ W₁ := (hUsub hyU).1.1
  have hyW₂ : y ∈ W₂ := (hUsub hyU).1.2
  have hx₁U₁ : e₁.symm y ∈ U₁ := (hUsub hyU).2.1.1
  have hx₁tp : treePoly H (e₁.symm y) ≠ 0 := (hUsub hyU).2.1.2
  have hx₂U₂ : e₂.symm y ∈ U₂ := (hUsub hyU).2.2.1
  have hx₂tp : treePoly H (e₂.symm y) ≠ 0 := (hUsub hyU).2.2.2
  have hdet₁ : (reducedLaplacian H k (e₁.symm y)).det ≠ 0 := by
    rw [← hKirchhoff H k (e₁.symm y)]
    exact hx₁tp
  have hdet₂ : (reducedLaplacian H k (e₂.symm y)).det ≠ 0 := by
    rw [← hKirchhoff H k (e₂.symm y)]
    exact hx₂tp
  have hsub₁ : (((reducedLaplacian H k (e₁.symm y))⁻¹).submatrix
      (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det ≠ 0 := by
    rw [eval_adjSubDetPoly, adjSubDet_eq_det_pow_mul_invSubDet _ hdet₁] at hx₁Q
    exact right_ne_zero_of_mul hx₁Q
  have hsub₂ : (((reducedLaplacian H k (e₂.symm y))⁻¹).submatrix
      (Subtype.val : {u // P u} → {u : W // u ≠ k}) (Subtype.val : {u // P u} → {u : W // u ≠ k})).det ≠ 0 := by
    rw [eval_adjSubDetPoly, adjSubDet_eq_det_pow_mul_invSubDet _ hdet₂] at hx₂Q
    exact right_ne_zero_of_mul hx₂Q
  refine ⟨e₁.symm y, e₂.symm y, y, ?_, (he₁_props y hyW₁).2.1, (he₂_props y hyW₂).2.1,
    hdet₁, hdet₂, (he₁_props y hyW₁).2.2.2, (he₂_props y hyW₂).2.2.2, hsub₁, hsub₂⟩
  intro heq
  exact Set.disjoint_left.mp hdisj hx₁U₁ (heq ▸ hx₂U₂)

end Step2PolyPerturb

section Step3LiftMap

variable {V : Type} [Fintype V]

noncomputable def pExt (G : SimpleGraph V) (v : V) (k : VH v) (p_free : Nbr' G v k → ℝ) : VH' v k → ℝ :=
  fun u => if h : G.Adj v u.1.1 then p_free ⟨u, h⟩ else 0

noncomputable def pK (G : SimpleGraph V) (v : V) (k : VH v) (p_free : Nbr' G v k → ℝ) : ℝ :=
  1 - ∑ u : Nbr' G v k, p_free u

noncomputable def alpha (ε lam : ℝ) : ℝ := ε / (1 + ε * lam)

noncomputable def Phi (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) : G.edgeSet → ℝ :=
  fun e =>
    match edgeEquiv G v e with
    | Sum.inl eH => z.1 eH
    | Sum.inr u =>
      if hu : u.1 = k then alpha ε z.2.2 * pK G v k z.2.1
      else alpha ε z.2.2 * z.2.1 ⟨⟨u.1, hu⟩, u.2⟩

noncomputable def Smat (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) : Matrix (VH' v k) (VH' v k) ℝ :=
  reducedLaplacian (indGraph G v) k z.1 +
    alpha ε z.2.2 •
      (Matrix.diagonal (pExt G v k z.2.1) -
        Matrix.vecMulVec (pExt G v k z.2.1) (pExt G v k z.2.1))

noncomputable def sigmaExt (v : V) (k : VH v)
    (Sinv : Matrix (VH' v k) (VH' v k) ℝ) (a b : VH v) : ℝ :=
  if ha : a ≠ k then
    if hb : b ≠ k then Sinv ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

noncomputable def sigmaEffRes (v : V) (k : VH v)
    (Sinv : Matrix (VH' v k) (VH' v k) ℝ) (a b : VH v) : ℝ :=
  sigmaExt v k Sinv a a + sigmaExt v k Sinv b b -
    sigmaExt v k Sinv a b - sigmaExt v k Sinv b a

noncomputable def edgeSigmaEffRes (G : SimpleGraph V) (v : V) (k : VH v)
    (Sinv : Matrix (VH' v k) (VH' v k) ℝ) (e : (indGraph G v).edgeSet) : ℝ :=
  Sym2.lift ⟨sigmaEffRes v k Sinv, fun a b => by unfold sigmaEffRes; ring⟩ e.1

noncomputable def F (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) : ((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ) :=
  let Sinv := (Smat G v k ε z)⁻¹
  let p' := pExt G v k z.2.1
  (fun e => edgeSigmaEffRes G v k Sinv e,
   fun u =>
     if hu : u.1 = k then
       z.2.2 + dotProduct p' (Sinv *ᵥ p')
     else
       z.2.2 + dotProduct p' (Sinv *ᵥ p') +
         Sinv ⟨u.1, hu⟩ ⟨u.1, hu⟩ - 2 * (Sinv *ᵥ p') ⟨u.1, hu⟩)

noncomputable def Fhat (G : SimpleGraph V) (v : V) (k : VH v)
    (q : LiftX G v k) : LiftY G v :=
  (q.1, F G v k q.1 q.2)

lemma sum_pExt_eq (G : SimpleGraph V) (v : V) (k : VH v) (p_free : Nbr' G v k → ℝ) :
    ∑ u : VH' v k, pExt G v k p_free u = ∑ u : Nbr' G v k, p_free u := by
  classical
  have h1 : ∑ u : VH' v k, pExt G v k p_free u =
      ∑ u ∈ Finset.univ.filter (fun u : VH' v k => G.Adj v u.1.1), pExt G v k p_free u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold pExt
    split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_univ _
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro b _
    exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro u hu
    simp [pExt, (Finset.mem_filter.mp hu).2]

lemma mulVec_pExt_eq (G : SimpleGraph V) (v : V) (k : VH v)
    (M : Matrix (VH' v k) (VH' v k) ℝ) (p_free : Nbr' G v k → ℝ) (u : VH' v k) :
    (M *ᵥ pExt G v k p_free) u = ∑ r : Nbr' G v k, M u r.1 * p_free r := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  have h1 : ∑ r : VH' v k, M u r * pExt G v k p_free r =
      ∑ r ∈ Finset.univ.filter (fun r : VH' v k => G.Adj v r.1.1),
        M u r * pExt G v k p_free r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold pExt
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro r₁ _ r₂ _ h
    exact congrArg Subtype.val h
  · intro b _
    exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro r hr
    simp [pExt, (Finset.mem_filter.mp hr).2]

lemma mulVec_pExt_submatrix (G : SimpleGraph V) (v : V) (k : VH v)
    (M : Matrix (VH' v k) (VH' v k) ℝ) (p_free : Nbr' G v k → ℝ) (u : Nbr' G v k) :
    (M *ᵥ pExt G v k p_free) u.1 =
      ((M.submatrix (Subtype.val : Nbr' G v k → VH' v k) Subtype.val) *ᵥ p_free) u := by
  rw [mulVec_pExt_eq]
  rfl

lemma dotProduct_pExt_mulVec_eq (G : SimpleGraph V) (v : V) (k : VH v)
    (M : Matrix (VH' v k) (VH' v k) ℝ) (p_free : Nbr' G v k → ℝ) :
    dotProduct (pExt G v k p_free) (M *ᵥ pExt G v k p_free) =
      dotProduct p_free ((M.submatrix (Subtype.val : Nbr' G v k → VH' v k) Subtype.val) *ᵥ p_free) := by
  classical
  simp only [dotProduct]
  have h1 : ∑ u : VH' v k, pExt G v k p_free u * (M *ᵥ pExt G v k p_free) u =
      ∑ u ∈ Finset.univ.filter (fun u : VH' v k => G.Adj v u.1.1),
        pExt G v k p_free u * (M *ᵥ pExt G v k p_free) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold pExt
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_univ _
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro b _
    exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro u hu
    have hadj : G.Adj v u.1.1 := (Finset.mem_filter.mp hu).2
    simp only [pExt, dif_pos hadj]
    rw [mulVec_pExt_submatrix G v k M p_free ⟨u, hadj⟩]

lemma Smat_symm (G : SimpleGraph V) (v : V) (k : VH v) (ε : ℝ) (z : LiftZ G v k) :
    (Smat G v k ε z)ᵀ = Smat G v k ε z := by
  unfold Smat
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hM : reducedLaplacian (indGraph G v) k z.1 j i =
      reducedLaplacian (indGraph G v) k z.1 i j := by
    have := congrFun (congrFun (reducedLaplacian_symm (indGraph G v) k z.1) i) j
    simpa [Matrix.transpose_apply] using this
  rw [hM]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

lemma Phi_inl (G : SimpleGraph V) (v : V) (k : VH v) (ε : ℝ) (z : LiftZ G v k)
    (e : (indGraph G v).edgeSet) :
    Phi G v k ε z ((edgeEquiv G v).symm (Sum.inl e)) = z.1 e := by
  simp [Phi]

lemma Phi_inr_k (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k) :
    Phi G v k ε z ((edgeEquiv G v).symm (Sum.inr ⟨k, hk⟩)) =
      alpha ε z.2.2 * pK G v k z.2.1 := by
  simp [Phi]

lemma Phi_inr_ne (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) (u : Nbr' G v k) :
    Phi G v k ε z ((edgeEquiv G v).symm (Sum.inr ⟨u.1.1, u.2⟩)) =
      alpha ε z.2.2 * z.2.1 u := by
  simp [Phi, u.1.2]

lemma edgeWeight_Phi_ind (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) (a b : VH v) :
    edgeWeight G (Phi G v k ε z) a.1 b.1 = edgeWeight (indGraph G v) z.1 a b := by
  unfold edgeWeight
  by_cases h : G.Adj a.1 b.1
  · have hH : (indGraph G v).Adj a b := h
    simp only [dif_pos h, dif_pos hH]
    have he : (⟨s(a.1, b.1), h⟩ : G.edgeSet) =
        (edgeEquiv G v).symm (Sum.inl ⟨s(a, b), hH⟩) := rfl
    rw [he, Phi_inl]
  · have hH : ¬ (indGraph G v).Adj a b := h
    simp [dif_neg h, dif_neg hH]

lemma edgeWeight_Phi_v_u (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) (u : VH' v k) :
    edgeWeight G (Phi G v k ε z) v u.1.1 = alpha ε z.2.2 * pExt G v k z.2.1 u := by
  unfold edgeWeight pExt
  by_cases h : G.Adj v u.1.1
  · simp only [dif_pos h]
    have he : (⟨s(v, u.1.1), h⟩ : G.edgeSet) =
        (edgeEquiv G v).symm (Sum.inr ⟨u.1, h⟩) := rfl
    rw [he]
    exact Phi_inr_ne G v k ε z ⟨u, h⟩
  · simp [dif_neg h]

lemma edgeWeight_Phi_u_v (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) (u : VH' v k) :
    edgeWeight G (Phi G v k ε z) u.1.1 v = alpha ε z.2.2 * pExt G v k z.2.1 u := by
  rw [edgeWeight_symm]
  exact edgeWeight_Phi_v_u G v k ε z u

lemma edgeWeight_Phi_v_k (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k) :
    edgeWeight G (Phi G v k ε z) v k.1 = alpha ε z.2.2 * pK G v k z.2.1 := by
  unfold edgeWeight
  simp only [dif_pos hk]
  have he : (⟨s(v, k.1), hk⟩ : G.edgeSet) = (edgeEquiv G v).symm (Sum.inr ⟨k, hk⟩) := rfl
  rw [he]
  exact Phi_inr_k G v k hk ε z

lemma sum_V_split_v (v : V) (f : V → ℝ) :
    ∑ x : V, f x = f v + ∑ u : VH v, f u.1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  congr 1
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h
    exact congrArg Subtype.val h
  · intro u _
    exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩
  · intro x _; rfl

lemma sum_VH_split_k (v : V) (k : VH v) (f : VH v → ℝ) :
    ∑ u : VH v, f u = f k + ∑ u : VH' v k, f u.1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h
    exact congrArg Subtype.val h
  · intro u _
    exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩
  · intro x _; rfl

lemma reducedLaplacian_Phi_block (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k) :
    (reducedLaplacian G k.1 (Phi G v k ε z)).submatrix (vertEquiv v k).symm (vertEquiv v k).symm =
      Matrix.fromBlocks
        (reducedLaplacian (indGraph G v) k z.1 + alpha ε z.2.2 • Matrix.diagonal (pExt G v k z.2.1))
        (Matrix.of fun u _ => -(alpha ε z.2.2 * pExt G v k z.2.1 u))
        (Matrix.of fun _ u => -(alpha ε z.2.2 * pExt G v k z.2.1 u))
        (Matrix.of fun _ _ => alpha ε z.2.2) := by
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl w =>
      simp only [Matrix.submatrix_apply, vertEquiv_symm_inl, reducedLaplacian,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, laplacian, Matrix.of_apply]
      by_cases huw : u = w
      · subst huw
        simp only [ite_true]
        rw [sum_V_split_v v, edgeWeight_Phi_u_v G v k ε z u]
        have hsum : ∑ t : VH v, edgeWeight G (Phi G v k ε z) u.1.1 t.1 =
            ∑ t : VH v, edgeWeight (indGraph G v) z.1 u.1 t :=
          Finset.sum_congr rfl fun t _ => edgeWeight_Phi_ind G v k ε z u.1 t
        rw [hsum]
        ring
      · have hne1 : u.1.1 ≠ w.1.1 := fun h => huw (Subtype.ext (Subtype.ext h))
        have hne2 : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
        simp only [if_neg hne1, if_neg hne2, if_neg huw, mul_zero, add_zero]
        rw [edgeWeight_Phi_ind G v k ε z u.1 w.1]
    | inr u₀ =>
      cases u₀
      simp only [Matrix.submatrix_apply, vertEquiv_symm_inl, vertEquiv_symm_inr,
        reducedLaplacian, Matrix.fromBlocks_apply₁₂, laplacian, Matrix.of_apply]
      rw [if_neg u.1.2, edgeWeight_Phi_u_v G v k ε z u]
  | inr u₀ =>
    cases u₀
    cases y with
    | inl w =>
      simp only [Matrix.submatrix_apply, vertEquiv_symm_inl, vertEquiv_symm_inr,
        reducedLaplacian, Matrix.fromBlocks_apply₂₁, laplacian, Matrix.of_apply]
      rw [if_neg w.1.2.symm, edgeWeight_Phi_v_u G v k ε z w]
    | inr u₁ =>
      cases u₁
      simp only [Matrix.submatrix_apply, vertEquiv_symm_inr, reducedLaplacian,
        Matrix.fromBlocks_apply₂₂, laplacian, Matrix.of_apply, ite_true]
      rw [sum_V_split_v v, edgeWeight_self, zero_add, sum_VH_split_k v k]
      rw [edgeWeight_Phi_v_k G v k hk ε z]
      have hsum : ∑ u : VH' v k, edgeWeight G (Phi G v k ε z) v u.1.1 =
          alpha ε z.2.2 * ∑ u : VH' v k, pExt G v k z.2.1 u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => edgeWeight_Phi_v_u G v k ε z u
      rw [hsum, sum_pExt_eq G v k z.2.1]
      unfold pK
      ring

noncomputable def blockInv (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) : Matrix (VH' v k ⊕ Unit) (VH' v k ⊕ Unit) ℝ :=
  let Sinv := (Smat G v k ε z)⁻¹
  let p' := pExt G v k z.2.1
  Matrix.fromBlocks
    Sinv
    (Matrix.of fun u _ => (Sinv *ᵥ p') u)
    (Matrix.of fun _ u => (Sinv *ᵥ p') u)
    (Matrix.of fun _ _ => ε⁻¹ + z.2.2 + dotProduct p' (Sinv *ᵥ p'))

lemma reducedLaplacian_Phi_mul_blockInv (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k)
    (hε : ε ≠ 0) (hden : 1 + ε * z.2.2 ≠ 0) (hSdet : (Smat G v k ε z).det ≠ 0) :
    (reducedLaplacian G k.1 (Phi G v k ε z)).submatrix (vertEquiv v k).symm (vertEquiv v k).symm *
      blockInv G v k ε z = 1 := by
  let S := Smat G v k ε z
  let Sinv := S⁻¹
  let p := pExt G v k z.2.1
  let a := alpha ε z.2.2
  have hSinv_mul : S * Sinv = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  have hSinv_symm : Sinvᵀ = Sinv := by
    change (S⁻¹)ᵀ = S⁻¹
    rw [Matrix.transpose_nonsing_inv, Smat_symm]
  have ha_inv : a * (ε⁻¹ + z.2.2) = 1 := by
    change (ε / (1 + ε * z.2.2)) * (ε⁻¹ + z.2.2) = 1
    field_simp [hε, hden]
  have hL11 : reducedLaplacian (indGraph G v) k z.1 + a • Matrix.diagonal p =
      S + a • Matrix.vecMulVec p p := by
    ext i j
    simp [S, Smat, a, p]
    ring
  have hvec_mul : ∀ u w : VH' v k,
      (Matrix.vecMulVec p p * Sinv) u w = p u * (Sinv *ᵥ p) w := by
    intro u w
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsym : Sinv r w = Sinv w r := by
      have := congrFun (congrFun hSinv_symm w) r
      simpa [Matrix.transpose_apply] using this
    rw [hsym]
    ring
  rw [reducedLaplacian_Phi_block G v k hk ε z]
  unfold blockInv
  rw [Matrix.fromBlocks_multiply]
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl w =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply, Sum.inl.injEq]
      rw [hL11, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
        hSinv_mul, hvec_mul u w]
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, smul_eq_mul,
        Matrix.one_apply]
      ring
    | inr u₀ =>
      cases u₀
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.one_apply, reduceCtorEq,
        ite_false]
      rw [hL11]
      have hterm1 :
          ((S + a • Matrix.vecMulVec p p) * Matrix.of (fun r (_ : Unit) => (Sinv *ᵥ p) r)) u () =
            p u + a * p u * dotProduct p (Sinv *ᵥ p) := by
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ r : VH' v k, S u r * (Sinv *ᵥ p) r = p u := by
          have := congrFun (Matrix.mulVec_mulVec p S Sinv) u
          rw [hSinv_mul, Matrix.one_mulVec] at this
          simpa [Matrix.mulVec, dotProduct] using this
        have h2 : ∑ r : VH' v k, a * (p u * p r) * (Sinv *ᵥ p) r =
            a * p u * dotProduct p (Sinv *ᵥ p) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h1, h2]
      rw [hterm1]
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique]
      have hcalc : p u + a * p u * dotProduct p (Sinv *ᵥ p) +
          -(a * p u) * (ε⁻¹ + z.2.2 + dotProduct p (Sinv *ᵥ p)) =
          p u * (1 - a * (ε⁻¹ + z.2.2)) := by ring
      rw [hcalc, ha_inv]
      ring
  | inr u₀ =>
    cases u₀
    cases y with
    | inl w =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.one_apply, reduceCtorEq,
        ite_false, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique]
      have hsum : ∑ r : VH' v k, -(a * p r) * Sinv r w = -(a * (Sinv *ᵥ p) w) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsym : Sinv r w = Sinv w r := by
          have := congrFun (congrFun hSinv_symm w) r
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
        ring
      rw [hsum]
      ring
    | inr u₁ =>
      cases u₁
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply, ite_true,
        Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique]
      have hsum : ∑ r : VH' v k, -(a * p r) * (Sinv *ᵥ p) r =
          -(a * dotProduct p (Sinv *ᵥ p)) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum]
      have hcalc : -(a * dotProduct p (Sinv *ᵥ p)) +
          a * (ε⁻¹ + z.2.2 + dotProduct p (Sinv *ᵥ p)) = a * (ε⁻¹ + z.2.2) := by ring
      rw [hcalc, ha_inv]

lemma reducedLaplacian_Phi_det_ne_zero_and_inv
    (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k)
    (hε : ε ≠ 0) (hden : 1 + ε * z.2.2 ≠ 0) (hSdet : (Smat G v k ε z).det ≠ 0) :
    (reducedLaplacian G k.1 (Phi G v k ε z)).det ≠ 0 ∧
    (reducedLaplacian G k.1 (Phi G v k ε z))⁻¹ =
      (blockInv G v k ε z).submatrix (vertEquiv v k) (vertEquiv v k) := by
  have hmul_blk := reducedLaplacian_Phi_mul_blockInv G v k hk ε z hε hden hSdet
  have hmul : reducedLaplacian G k.1 (Phi G v k ε z) *
      (blockInv G v k ε z).submatrix (vertEquiv v k) (vertEquiv v k) = 1 := by
    ext i j
    have h1 := congrFun (congrFun hmul_blk (vertEquiv v k i)) (vertEquiv v k j)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq] at h1 ⊢
    rw [← h1]
    refine Fintype.sum_equiv (vertEquiv v k) _ _ fun r => ?_
    simp
  have hdet : (reducedLaplacian G k.1 (Phi G v k ε z)).det ≠ 0 := by
    intro h0
    have h1 : (reducedLaplacian G k.1 (Phi G v k ε z) *
        (blockInv G v k ε z).submatrix (vertEquiv v k) (vertEquiv v k)).det = 1 := by
      rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨hdet, Matrix.inv_eq_right_inv hmul⟩

lemma edgeSplitCLE_psiMap_Phi
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε : ℝ) (z : LiftZ G v k)
    (hε : ε ≠ 0) (hden : 1 + ε * z.2.2 ≠ 0) (hSdet : (Smat G v k ε z).det ≠ 0) :
    edgeSplitCLE G v (psiMap G (Phi G v k ε z)) =
      F G v k ε z + (0, fun _ => ε⁻¹) := by
  obtain ⟨hdet, hinv⟩ := reducedLaplacian_Phi_det_ne_zero_and_inv G v k hk ε z hε hden hSdet
  have hpsi_eq : ∀ e : G.edgeSet,
      psiMap G (Phi G v k ε z) e = edgeEffRes G k.1 (Phi G v k ε z) e := by
    intro e
    unfold psiMap
    rw [hKirchhoff G k.1 (Phi G v k ε z), hTreeGrad G k.1 (Phi G v k ε z) e hdet]
    field_simp [hdet]
  have hinvExt_VH : ∀ a b : VH v,
      invExt G k.1 (Phi G v k ε z) a.1 b.1 = sigmaExt v k (Smat G v k ε z)⁻¹ a b := by
    intro a b
    unfold invExt sigmaExt
    by_cases ha : a = k
    · subst ha
      simp
    · have ha' : a.1 ≠ k.1 := fun h => ha (Subtype.ext h)
      by_cases hb : b = k
      · subst hb
        simp [ha, ha']
      · have hb' : b.1 ≠ k.1 := fun h => hb (Subtype.ext h)
        simp only [dif_pos ha, dif_pos hb, dif_pos ha', dif_pos hb']
        have hEntry := congrFun (congrFun hinv ⟨a.1, ha'⟩) ⟨b.1, hb'⟩
        rw [hEntry]
        simp only [Matrix.submatrix_apply, vertEquiv_inl v k ⟨a, ha⟩ ha',
          vertEquiv_inl v k ⟨b, hb⟩ hb']
        rfl
  have hinvExt_vv :
      invExt G k.1 (Phi G v k ε z) v v =
        ε⁻¹ + z.2.2 + dotProduct (pExt G v k z.2.1) ((Smat G v k ε z)⁻¹ *ᵥ pExt G v k z.2.1) := by
    unfold invExt
    simp only [dif_pos k.2.symm]
    have hEntry := congrFun (congrFun hinv ⟨v, k.2.symm⟩) ⟨v, k.2.symm⟩
    rw [hEntry]
    simp only [Matrix.submatrix_apply, vertEquiv_inr v k k.2.symm]
    rfl
  have hinvExt_vu : ∀ u : VH' v k,
      invExt G k.1 (Phi G v k ε z) v u.1.1 =
        ((Smat G v k ε z)⁻¹ *ᵥ pExt G v k z.2.1) u := by
    intro u
    have hu' : u.1.1 ≠ k.1 := fun h => u.2 (Subtype.ext h)
    unfold invExt
    simp only [dif_pos k.2.symm, dif_pos hu']
    have hEntry := congrFun (congrFun hinv ⟨v, k.2.symm⟩) ⟨u.1.1, hu'⟩
    rw [hEntry]
    simp only [Matrix.submatrix_apply, vertEquiv_inr v k k.2.symm,
      vertEquiv_inl v k u hu']
    rfl
  have hinvExt_uv : ∀ u : VH' v k,
      invExt G k.1 (Phi G v k ε z) u.1.1 v =
        ((Smat G v k ε z)⁻¹ *ᵥ pExt G v k z.2.1) u := by
    intro u
    have hu' : u.1.1 ≠ k.1 := fun h => u.2 (Subtype.ext h)
    unfold invExt
    simp only [dif_pos hu', dif_pos k.2.symm]
    have hEntry := congrFun (congrFun hinv ⟨u.1.1, hu'⟩) ⟨v, k.2.symm⟩
    rw [hEntry]
    simp only [Matrix.submatrix_apply, vertEquiv_inl v k u hu',
      vertEquiv_inr v k k.2.symm]
    rfl
  ext x
  · change psiMap G (Phi G v k ε z) ((edgeEquiv G v).symm (Sum.inl x)) =
      (F G v k ε z).1 x + 0
    rw [add_zero, hpsi_eq]
    rcases x with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change effRes G k.1 (Phi G v k ε z) a.1 b.1 = sigmaEffRes v k (Smat G v k ε z)⁻¹ a b
      unfold effRes sigmaEffRes
      rw [hinvExt_VH a a, hinvExt_VH b b, hinvExt_VH a b, hinvExt_VH b a]
  · change psiMap G (Phi G v k ε z) ((edgeEquiv G v).symm (Sum.inr x)) =
      (F G v k ε z).2 x + ε⁻¹
    rw [hpsi_eq]
    change effRes G k.1 (Phi G v k ε z) v x.1.1 = (F G v k ε z).2 x + ε⁻¹
    unfold effRes F
    dsimp only
    by_cases hxk : x.1 = k
    · simp only [dif_pos hxk]
      have hxk1 : x.1.1 = k.1 := congrArg Subtype.val hxk
      rw [hxk1, hinvExt_vv]
      have h0 : invExt G k.1 (Phi G v k ε z) k.1 k.1 = 0 ∧
          invExt G k.1 (Phi G v k ε z) v k.1 = 0 ∧
          invExt G k.1 (Phi G v k ε z) k.1 v = 0 := by
        simp [invExt]
      rw [h0.1, h0.2.1, h0.2.2]
      ring
    · simp only [dif_neg hxk]
      have hxx : invExt G k.1 (Phi G v k ε z) x.1.1 x.1.1 =
          (Smat G v k ε z)⁻¹ ⟨x.1, hxk⟩ ⟨x.1, hxk⟩ := by
        rw [hinvExt_VH x.1 x.1]
        simp [sigmaExt, hxk]
      rw [hinvExt_vv, hxx, hinvExt_vu ⟨x.1, hxk⟩, hinvExt_uv ⟨x.1, hxk⟩]
      ring

lemma contDiffAt_alpha {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hden : 1 + f x * g x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => alpha (f y) (g y)) x := by
  unfold alpha
  exact hf.div (contDiffAt_const.add (hf.mul hg)) hden

lemma contDiffAt_Smat_entry (G : SimpleGraph V) (v : V) (k : VH v)
    (q : LiftX G v k) (hden : 1 + q.1 * q.2.2.2 ≠ 0) (i j : VH' v k) :
    ContDiffAt ℝ 1 (fun p : LiftX G v k => Smat G v k p.1 p.2 i j) q := by
  have hε : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.1) q := contDiffAt_fst
  have hxH : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.2.1) q :=
    contDiffAt_fst.comp q contDiffAt_snd
  have hp : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.2.2.1) q :=
    (contDiffAt_fst.comp (q.2) contDiffAt_snd).comp q contDiffAt_snd
  have hlam : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.2.2.2) q :=
    (contDiffAt_snd.comp (q.2) contDiffAt_snd).comp q contDiffAt_snd
  have halpha : ContDiffAt ℝ 1 (fun p : LiftX G v k => alpha p.1 p.2.2.2) q :=
    contDiffAt_alpha _ _ q hε hlam hden
  have hpExt : ∀ u : VH' v k,
      ContDiffAt ℝ 1 (fun p : LiftX G v k => pExt G v k p.2.2.1 u) q := by
    intro u
    unfold pExt
    by_cases hadj : G.Adj v u.1.1
    · simp only [dif_pos hadj]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨u, hadj⟩).contDiff.contDiffAt).comp q hp
    · simp only [dif_neg hadj]
      exact contDiffAt_const
  have hL : ContDiffAt ℝ 1 (fun p : LiftX G v k =>
      reducedLaplacian (indGraph G v) k p.2.1 i j) q := by
    simp only [reducedLaplacian, Matrix.submatrix_apply, laplacian, Matrix.of_apply]
    by_cases h : i.1 = j.1
    · simp only [if_pos h]
      refine ContDiffAt.sum fun z _ => ?_
      unfold edgeWeight
      by_cases hadj : (indGraph G v).Adj i.1 z
      · simp only [dif_pos hadj]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨s(i.1, z), hadj⟩).contDiff.contDiffAt).comp q hxH
      · simp only [dif_neg hadj]
        exact contDiffAt_const
    · simp only [if_neg h]
      unfold edgeWeight
      by_cases hadj : (indGraph G v).Adj i.1 j.1
      · simp only [dif_pos hadj]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨s(i.1, j.1), hadj⟩).contDiff.contDiffAt).comp q hxH).neg
      · simp only [dif_neg hadj]
        exact contDiffAt_const
  have hdiag : ContDiffAt ℝ 1 (fun p : LiftX G v k =>
      Matrix.diagonal (pExt G v k p.2.2.1) i j) q := by
    by_cases h : i = j
    · subst h
      simpa [Matrix.diagonal_apply] using hpExt i
    · have h0 : (fun p : LiftX G v k => Matrix.diagonal (pExt G v k p.2.2.1) i j) =
          fun _ => 0 := by
        ext p
        simp [h]
      rw [h0]
      exact contDiffAt_const
  have hvmv : ContDiffAt ℝ 1 (fun p : LiftX G v k =>
      Matrix.vecMulVec (pExt G v k p.2.2.1) (pExt G v k p.2.2.1) i j) q := by
    simpa [Matrix.vecMulVec_apply] using (hpExt i).mul (hpExt j)
  simpa [Smat] using hL.add (halpha.mul (hdiag.sub hvmv))

lemma contDiffAt_Fhat (G : SimpleGraph V) (v : V) (k : VH v)
    (q : LiftX G v k) (hden : 1 + q.1 * q.2.2.2 ≠ 0) (hSdet : (Smat G v k q.1 q.2).det ≠ 0) :
    ContDiffAt ℝ 1 (Fhat G v k) q := by
  have hSinv : ∀ i j : VH' v k,
      ContDiffAt ℝ 1 (fun p : LiftX G v k => (Smat G v k p.1 p.2)⁻¹ i j) q :=
    @contDiffAt_matrix_inv (LiftX G v k) (VH' v k) _ _ _ _ (fun p => Smat G v k p.1 p.2) q
      (contDiffAt_Smat_entry G v k q hden) hSdet
  have hp : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.2.2.1) q :=
    (contDiffAt_fst.comp (q.2) contDiffAt_snd).comp q contDiffAt_snd
  have hlam : ContDiffAt ℝ 1 (fun p : LiftX G v k => p.2.2.2) q :=
    (contDiffAt_snd.comp (q.2) contDiffAt_snd).comp q contDiffAt_snd
  have hpExt : ∀ u : VH' v k,
      ContDiffAt ℝ 1 (fun p : LiftX G v k => pExt G v k p.2.2.1 u) q := by
    intro u
    unfold pExt
    by_cases hadj : G.Adj v u.1.1
    · simp only [dif_pos hadj]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨u, hadj⟩).contDiff.contDiffAt).comp q hp
    · simp only [dif_neg hadj]
      exact contDiffAt_const
  have hmulVec : ∀ u : VH' v k,
      ContDiffAt ℝ 1 (fun p : LiftX G v k =>
        ((Smat G v k p.1 p.2)⁻¹ *ᵥ pExt G v k p.2.2.1) u) q := by
    intro u
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun r _ => (hSinv u r).mul (hpExt r)
  have hdot : ContDiffAt ℝ 1 (fun p : LiftX G v k =>
      dotProduct (pExt G v k p.2.2.1) ((Smat G v k p.1 p.2)⁻¹ *ᵥ pExt G v k p.2.2.1)) q := by
    simp only [dotProduct]
    exact ContDiffAt.sum fun r _ => (hpExt r).mul (hmulVec r)
  have hsig : ∀ a b : VH v,
      ContDiffAt ℝ 1 (fun p : LiftX G v k => sigmaExt v k (Smat G v k p.1 p.2)⁻¹ a b) q := by
    intro a b
    unfold sigmaExt
    by_cases ha : a ≠ k
    · by_cases hb : b ≠ k
      · simp only [dif_pos ha, dif_pos hb]
        exact hSinv ⟨a, ha⟩ ⟨b, hb⟩
      · simp only [dif_pos ha, dif_neg hb]
        exact contDiffAt_const
    · simp only [dif_neg ha]
      exact contDiffAt_const
  refine contDiffAt_fst.prodMk ?_
  refine (contDiffAt_pi.2 fun e => ?_).prodMk (contDiffAt_pi.2 fun u => ?_)
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change ContDiffAt ℝ 1 (fun p : LiftX G v k =>
        sigmaEffRes v k (Smat G v k p.1 p.2)⁻¹ a b) q
      unfold sigmaEffRes
      exact (((hsig a a).add (hsig b b)).sub (hsig a b)).sub (hsig b a)
  · by_cases hu : u.1 = k
    · simp only [dif_pos hu]
      exact hlam.add hdot
    · simp only [dif_neg hu]
      exact ((hlam.add hdot).add (hSinv ⟨u.1, hu⟩ ⟨u.1, hu⟩)).sub
        (contDiffAt_const.mul (hmulVec ⟨u.1, hu⟩))

lemma differentiableAt_Phi_slice (G : SimpleGraph V) (v : V) (k : VH v)
    (ε : ℝ) (z : LiftZ G v k) (hden : 1 + ε * z.2.2 ≠ 0) :
    DifferentiableAt ℝ (Phi G v k ε) z := by
  have hcd : ContDiffAt ℝ 1 (Phi G v k ε) z := by
    refine contDiffAt_pi.2 fun e => ?_
    unfold Phi
    cases edgeEquiv G v e with
    | inl eH =>
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) eH).contDiff.contDiffAt).comp z contDiffAt_fst
    | inr u =>
      have halpha : ContDiffAt ℝ 1 (fun w : LiftZ G v k => alpha ε w.2.2) z :=
        contDiffAt_alpha _ _ z contDiffAt_const (contDiffAt_snd.comp z contDiffAt_snd) hden
      by_cases hu : u.1 = k
      · simp only [dif_pos hu]
        have hpK : ContDiffAt ℝ 1 (fun w : LiftZ G v k => pK G v k w.2.1) z := by
          unfold pK
          refine contDiffAt_const.sub (ContDiffAt.sum fun r _ => ?_)
          exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) r).contDiff.contDiffAt).comp z
            (contDiffAt_fst.comp z contDiffAt_snd)
        exact halpha.mul hpK
      · simp only [dif_neg hu]
        have hpu : ContDiffAt ℝ 1 (fun w : LiftZ G v k => w.2.1 ⟨⟨u.1, hu⟩, u.2⟩) z :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨⟨u.1, hu⟩, u.2⟩).contDiff.contDiffAt).comp z
            (contDiffAt_fst.comp z contDiffAt_snd)
        exact halpha.mul hpu
  exact hcd.differentiableAt (by simp)

lemma Smat_zero (G : SimpleGraph V) (v : V) (k : VH v) (z : LiftZ G v k) :
    Smat G v k 0 z = reducedLaplacian (indGraph G v) k z.1 := by
  simp [Smat, alpha]

lemma F_zero_fst_eq_psiMap
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (G : SimpleGraph V) (v : V) (k : VH v) (z : LiftZ G v k)
    (hdet : (reducedLaplacian (indGraph G v) k z.1).det ≠ 0) :
    (F G v k 0 z).1 = psiMap (indGraph G v) z.1 := by
  ext e
  unfold F psiMap
  dsimp only
  rw [Smat_zero, hKirchhoff (indGraph G v) k z.1, hTreeGrad (indGraph G v) k z.1 e hdet]
  have hdiv : ((reducedLaplacian (indGraph G v) k z.1).det *
      edgeEffRes (indGraph G v) k z.1 e) / (reducedLaplacian (indGraph G v) k z.1).det =
      edgeEffRes (indGraph G v) k z.1 e := by
    field_simp [hdet]
  rw [hdiv]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    change sigmaEffRes v k (reducedLaplacian (indGraph G v) k z.1)⁻¹ a b =
      effRes (indGraph G v) k z.1 a b
    have hse : ∀ u w : VH v,
        sigmaExt v k (reducedLaplacian (indGraph G v) k z.1)⁻¹ u w =
          invExt (indGraph G v) k z.1 u w := by
      intro u w
      unfold sigmaExt invExt
      by_cases hu : u ≠ k <;> by_cases hw : w ≠ k
      · simp only [dif_pos hu, dif_pos hw]
        convert rfl
        rfl
      · simp only [dif_pos hu, dif_neg hw]
      · simp only [dif_neg hu]
      · simp only [dif_neg hu]
    unfold sigmaEffRes effRes
    rw [hse a a, hse b b, hse a b, hse b a]

lemma F_zero_at_liftPt_and_injective
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (xH : (indGraph G v).edgeSet → ℝ)
    (hdet : (reducedLaplacian (indGraph G v) k xH).det ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (psiMap (indGraph G v)) xH))
    (hsubdet : (((reducedLaplacian (indGraph G v) k xH)⁻¹).submatrix
      (Subtype.val : Nbr' G v k → VH' v k) (Subtype.val : Nbr' G v k → VH' v k)).det ≠ 0) :
    ∃ z : LiftZ G v k,
      z.1 = xH ∧
      F G v k 0 z = (psiMap (indGraph G v) xH, 0) ∧
      Function.Injective (fderiv ℝ (Fhat G v k) (0, z)) := by
  let Sig := (reducedLaplacian (indGraph G v) k xH)⁻¹
  let B := Sig.submatrix (Subtype.val : Nbr' G v k → VH' v k) (Subtype.val : Nbr' G v k → VH' v k)
  let p_free : Nbr' G v k → ℝ := (1 / 2 : ℝ) • (B⁻¹ *ᵥ fun u : Nbr' G v k => Sig u.1 u.1)
  let lam : ℝ := -dotProduct p_free (B *ᵥ p_free)
  let z : LiftZ G v k := (xH, p_free, lam)
  have hBmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hsubdet)
  have hBmul_left : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hsubdet)
  have hSigSymm : Sigᵀ = Sig := by
    change ((reducedLaplacian (indGraph G v) k xH)⁻¹)ᵀ = (reducedLaplacian (indGraph G v) k xH)⁻¹
    rw [Matrix.transpose_nonsing_inv, reducedLaplacian_symm]
  have hBsymm : Bᵀ = B := by
    ext i j
    have := congrFun (congrFun hSigSymm i.1) j.1
    simpa [B, Matrix.transpose_apply] using this
  have hBp : B *ᵥ p_free = (1 / 2 : ℝ) • (fun u : Nbr' G v k => Sig u.1 u.1) := by
    dsimp only [p_free]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBmul, Matrix.one_mulVec]
  have hF0 : F G v k 0 z = (psiMap (indGraph G v) xH, 0) := by
    apply Prod.ext
    · exact F_zero_fst_eq_psiMap hKirchhoff hTreeGrad G v k z hdet
    · ext u
      unfold F
      dsimp only [z]
      rw [Smat_zero, dotProduct_pExt_mulVec_eq G v k Sig p_free]
      by_cases hu : u.1 = k
      · simp only [dif_pos hu, Pi.zero_apply]
        dsimp only [lam, B, Sig]
        ring
      · simp only [dif_neg hu, Pi.zero_apply]
        let u' : Nbr' G v k := ⟨⟨u.1, hu⟩, u.2⟩
        have hmv : (Sig *ᵥ pExt G v k p_free) u'.1 = (B *ᵥ p_free) u' :=
          mulVec_pExt_submatrix G v k Sig p_free u'
        have hBp_u : (B *ᵥ p_free) u' = (1 / 2 : ℝ) * Sig u'.1 u'.1 := by
          simpa using congrFun hBp u'
        change lam + dotProduct p_free (B *ᵥ p_free) + Sig u'.1 u'.1 -
            2 * (Sig *ᵥ pExt G v k p_free) u'.1 = 0
        rw [hmv, hBp_u]
        dsimp only [lam]
        ring
  refine ⟨z, rfl, hF0, ?_⟩
  have hcd_Fhat : ContDiffAt ℝ 1 (Fhat G v k) (0, z) := by
    refine contDiffAt_Fhat G v k (0, z) (by simp) ?_
    simpa [Smat_zero] using hdet
  have hdiff_Fhat : DifferentiableAt ℝ (Fhat G v k) (0, z) :=
    hcd_Fhat.differentiableAt (by simp)
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases w with ⟨δε, δxH, δp, δlam⟩
  have hδε : δε = 0 := by
    have hfst : HasFDerivAt (Prod.fst ∘ Fhat G v k)
        ((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ (Fhat G v k) (0, z))) (0, z) :=
      (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp (0, z) hdiff_Fhat.hasFDerivAt
    have hfst' : HasFDerivAt (Prod.fst ∘ Fhat G v k)
        (ContinuousLinearMap.fst ℝ ℝ (LiftZ G v k)) (0, z) :=
      (ContinuousLinearMap.fst ℝ ℝ (LiftZ G v k)).hasFDerivAt
    have heq := congrArg (fun L : LiftX G v k →L[ℝ] ℝ => L (δε, δxH, δp, δlam))
      (hfst.unique hfst')
    simpa [hw] using heq.symm
  subst hδε
  let i₀ : LiftZ G v k → LiftX G v k := fun w' => (0, w')
  have hi₀_deriv : HasFDerivAt i₀ (ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k)) z :=
    (ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k)).hasFDerivAt
  have hF0_deriv : HasFDerivAt (F G v k 0)
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((fderiv ℝ (Fhat G v k) (0, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k)))) z := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp (0, z) hdiff_Fhat.hasFDerivAt
    exact h1.comp z hi₀_deriv
  have hF0_zero : fderiv ℝ (F G v k 0) z (δxH, δp, δlam) = 0 := by
    rw [hF0_deriv.fderiv]
    change ((fderiv ℝ (Fhat G v k) (0, z)) (0, δxH, δp, δlam)).2 = 0
    rw [hw]
    rfl
  have hδxH : δxH = 0 := by
    have hdet_cont : ContinuousAt (fun w' : LiftZ G v k =>
        (reducedLaplacian (indGraph G v) k w'.1).det) z := by
      have hcd_S : ContDiffAt ℝ 1 (fun p : LiftX G v k => (Smat G v k p.1 p.2).det) (0, z) :=
        @contDiffAt_matrix_det (LiftX G v k) (VH' v k) _ _ _ _ (fun p => Smat G v k p.1 p.2) (0, z)
          (contDiffAt_Smat_entry G v k (0, z) (by simp))
      have hcomp := (hcd_S.continuousAt).comp (hi₀_deriv.continuousAt)
      have heq_det : ((fun p : LiftX G v k => (Smat G v k p.1 p.2).det) ∘ i₀) =
          fun w' : LiftZ G v k => (reducedLaplacian (indGraph G v) k w'.1).det := by
        ext w'
        simp [i₀, Smat_zero]
      rwa [heq_det] at hcomp
    have hev : (fun w' : LiftZ G v k => (F G v k 0 w').1) =ᶠ[𝓝 z]
        (fun w' : LiftZ G v k => psiMap (indGraph G v) w'.1) := by
      filter_upwards [hdet_cont.eventually (isOpen_ne.mem_nhds hdet)] with w' hw'
      exact F_zero_fst_eq_psiMap hKirchhoff hTreeGrad G v k w' hw'
    have htp_xH : treePoly (indGraph G v) xH ≠ 0 := by
      rw [hKirchhoff (indGraph G v) k xH]
      exact hdet
    have hdiff_psi : DifferentiableAt ℝ (psiMap (indGraph G v)) xH :=
      (contDiffAt_psiMap (indGraph G v) xH htp_xH).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun w' : LiftZ G v k => (F G v k 0 w').1)
        ((ContinuousLinearMap.fst ℝ ((indGraph G v).edgeSet → ℝ) (Nbr G v → ℝ)).comp
          (fderiv ℝ (F G v k 0) z)) z :=
      (ContinuousLinearMap.fst ℝ ((indGraph G v).edgeSet → ℝ) (Nbr G v → ℝ)).hasFDerivAt.comp z
        hF0_deriv.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun w' : LiftZ G v k => (F G v k 0 w').1)
        ((fderiv ℝ (psiMap (indGraph G v)) xH).comp
          (ContinuousLinearMap.fst ℝ ((indGraph G v).edgeSet → ℝ) _)) z := by
      have hcomp := hdiff_psi.hasFDerivAt.comp z
        (ContinuousLinearMap.fst ℝ ((indGraph G v).edgeSet → ℝ) ((Nbr' G v k → ℝ) × ℝ)).hasFDerivAt
      exact hcomp.congr_of_eventuallyEq hev
    have heq := congrArg (fun L : LiftZ G v k →L[ℝ] ((indGraph G v).edgeSet → ℝ) =>
        L (δxH, δp, δlam)) (h1.unique h2)
    have hpsi0 : fderiv ℝ (psiMap (indGraph G v)) xH δxH = 0 := by
      have : (fderiv ℝ (F G v k 0) z (δxH, δp, δlam)).1 = 0 := by rw [hF0_zero]; rfl
      simpa [this] using heq.symm
    exact hinj (by simpa using hpsi0)
  subst hδxH
  let j₀ : (Nbr' G v k → ℝ) × ℝ → LiftZ G v k := fun pl => (xH, pl.1, pl.2)
  have hj₀_deriv : HasFDerivAt j₀
      (ContinuousLinearMap.inr ℝ ((indGraph G v).edgeSet → ℝ) ((Nbr' G v k → ℝ) × ℝ))
      (p_free, lam) := by
    have hconst : HasFDerivAt (fun _ : (Nbr' G v k → ℝ) × ℝ => xH)
        (0 : ((Nbr' G v k → ℝ) × ℝ) →L[ℝ] ((indGraph G v).edgeSet → ℝ)) (p_free, lam) :=
      hasFDerivAt_const xH (p_free, lam)
    have hprod := hconst.prodMk (hasFDerivAt_id (p_free, lam))
    have heqL : (0 : ((Nbr' G v k → ℝ) × ℝ) →L[ℝ] ((indGraph G v).edgeSet → ℝ)).prod
        (ContinuousLinearMap.id ℝ ((Nbr' G v k → ℝ) × ℝ)) =
        ContinuousLinearMap.inr ℝ ((indGraph G v).edgeSet → ℝ) ((Nbr' G v k → ℝ) × ℝ) := by
      ext x <;> rfl
    rwa [heqL] at hprod
  let g : (Nbr' G v k → ℝ) × ℝ → (Nbr G v → ℝ) := fun pl => (F G v k 0 (j₀ pl)).2
  have hg_deriv : HasFDerivAt g
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((fderiv ℝ (F G v k 0) z).comp
          (ContinuousLinearMap.inr ℝ ((indGraph G v).edgeSet → ℝ) ((Nbr' G v k → ℝ) × ℝ))))
      (p_free, lam) := by
    have h1 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp z hF0_deriv.differentiableAt.hasFDerivAt
    exact h1.comp (p_free, lam) hj₀_deriv
  have hg_zero : fderiv ℝ g (p_free, lam) (δp, δlam) = 0 := by
    rw [hg_deriv.fderiv]
    change (fderiv ℝ (F G v k 0) z (0, δp, δlam)).2 = 0
    rw [hF0_zero]
    rfl
  let quadLin : (Nbr' G v k → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v' => 2 * dotProduct p_free (B *ᵥ v')
         map_add' := fun a b => by simp [Matrix.mulVec_add, dotProduct_add, mul_add]
         map_smul' := fun c a => by
           rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
           ring } : (Nbr' G v k → ℝ) →ₗ[ℝ] ℝ)
  have hquad_d : HasFDerivAt (fun pl : (Nbr' G v k → ℝ) × ℝ => dotProduct pl.1 (B *ᵥ pl.1))
      (quadLin.comp (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ)) (p_free, lam) := by
    have hq := hasFDerivAt_quadForm B hBsymm p_free
    have hfst := (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ).hasFDerivAt (x := (p_free, lam))
    have hcomp := hq.comp (p_free, lam) hfst
    exact hcomp
  have hlam_d : HasFDerivAt (fun pl : (Nbr' G v k → ℝ) × ℝ => pl.2)
      (ContinuousLinearMap.snd ℝ (Nbr' G v k → ℝ) ℝ) (p_free, lam) :=
    (ContinuousLinearMap.snd ℝ (Nbr' G v k → ℝ) ℝ).hasFDerivAt
  have hk_eq : δlam + 2 * dotProduct p_free (B *ᵥ δp) = 0 := by
    let kN : Nbr G v := ⟨k, hk⟩
    have hg_k_fn : (fun pl => g pl kN) = fun pl => pl.2 + dotProduct pl.1 (B *ᵥ pl.1) := by
      ext pl
      simp only [g, j₀, F, kN, dif_pos rfl]
      rw [Smat_zero, dotProduct_pExt_mulVec_eq G v k Sig pl.1]
    have h1 : HasFDerivAt (fun pl => g pl kN)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) kN).comp
          (fderiv ℝ g (p_free, lam))) (p_free, lam) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) kN).hasFDerivAt.comp
        (p_free, lam) hg_deriv.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun pl => g pl kN)
        ((ContinuousLinearMap.snd ℝ (Nbr' G v k → ℝ) ℝ) +
          (quadLin.comp (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ))) (p_free, lam) := by
      rw [hg_k_fn]
      exact hlam_d.add hquad_d
    have heq := congrArg (fun L : (Nbr' G v k → ℝ) × ℝ →L[ℝ] ℝ => L (δp, δlam)) (h1.unique h2)
    have h0 : (fderiv ℝ g (p_free, lam) (δp, δlam)) kN = 0 := by rw [hg_zero]; rfl
    simpa [h0, quadLin] using heq.symm
  have hBp_zero : B *ᵥ δp = 0 := by
    ext u
    let uN : Nbr G v := ⟨u.1.1, u.2⟩
    have hu_ne : uN.1 ≠ k := u.1.2
    let linB : (Nbr' G v k → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun v' => (B *ᵥ v') u
           map_add' := fun a b => by simp [Matrix.mulVec_add]
           map_smul' := fun c a => by simp [Matrix.mulVec_smul] } : (Nbr' G v k → ℝ) →ₗ[ℝ] ℝ)
    have hg_u_fn : (fun pl => g pl uN) =
        fun pl => pl.2 + dotProduct pl.1 (B *ᵥ pl.1) + Sig u.1 u.1 - 2 * linB pl.1 := by
      ext pl
      simp only [g, j₀, F, uN, dif_neg hu_ne, linB, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Smat_zero, dotProduct_pExt_mulVec_eq G v k Sig pl.1]
      have hmv : (Sig *ᵥ pExt G v k pl.1) u.1 = (B *ᵥ pl.1) u :=
        mulVec_pExt_submatrix G v k Sig pl.1 u
      change pl.2 + dotProduct pl.1 (B *ᵥ pl.1) + Sig u.1 u.1 -
          2 * (Sig *ᵥ pExt G v k pl.1) u.1 =
        pl.2 + dotProduct pl.1 (B *ᵥ pl.1) + Sig u.1 u.1 - 2 * (B *ᵥ pl.1) u
      rw [hmv]
    have h1 : HasFDerivAt (fun pl => g pl uN)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) uN).comp
          (fderiv ℝ g (p_free, lam))) (p_free, lam) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) uN).hasFDerivAt.comp
        (p_free, lam) hg_deriv.differentiableAt.hasFDerivAt
    have hlinB_d : HasFDerivAt (fun pl : (Nbr' G v k → ℝ) × ℝ => 2 * linB pl.1)
        ((2 : ℝ) • (linB.comp (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ))) (p_free, lam) :=
      (linB.hasFDerivAt.comp (p_free, lam)
        (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ).hasFDerivAt).const_mul (2 : ℝ)
    have h2 : HasFDerivAt (fun pl => g pl uN)
        (((ContinuousLinearMap.snd ℝ (Nbr' G v k → ℝ) ℝ) +
          (quadLin.comp (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ)) + 0) -
          (2 : ℝ) • (linB.comp (ContinuousLinearMap.fst ℝ (Nbr' G v k → ℝ) ℝ))) (p_free, lam) := by
      rw [hg_u_fn]
      exact ((hlam_d.add hquad_d).add (hasFDerivAt_const (Sig u.1 u.1) (p_free, lam))).sub hlinB_d
    have heq := congrArg (fun L : (Nbr' G v k → ℝ) × ℝ →L[ℝ] ℝ => L (δp, δlam)) (h1.unique h2)
    have h0 : (fderiv ℝ g (p_free, lam) (δp, δlam)) uN = 0 := by rw [hg_zero]; rfl
    have hu_eq : δlam + 2 * dotProduct p_free (B *ᵥ δp) - 2 * (B *ᵥ δp) u = 0 := by
      simpa [h0, quadLin, linB] using heq.symm
    simp only [Pi.zero_apply]
    linarith only [hk_eq, hu_eq]
  have hδp : δp = 0 := by
    have := congrArg (fun w' => B⁻¹ *ᵥ w') hBp_zero
    rw [Matrix.mulVec_mulVec, hBmul_left, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hδlam : δlam = 0 := by
    rw [hδp, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero] at hk_eq
    exact hk_eq
  simp [hδp, hδlam]

end Step3LiftMap

section MainTheorem

private lemma injective_fderiv_psiMap_of_lift
    {V : Type} [Fintype V]
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (G : SimpleGraph V) (v : V) (k : VH v) (hk : G.Adj v k.1)
    (ε₀ : ℝ) (hε₀ : ε₀ ≠ 0) (q : LiftX G v k)
    (hq1 : q.1 = ε₀)
    (hden : 1 + ε₀ * q.2.2.2 ≠ 0)
    (hSdet : (Smat G v k ε₀ q.2).det ≠ 0)
    (hdiffFhat : DifferentiableAt ℝ (Fhat G v k) q)
    (hinjFhat : Function.Injective (fderiv ℝ (Fhat G v k) q))
    (htpG : treePoly G (Phi G v k ε₀ q.2) ≠ 0) :
    Function.Injective (fderiv ℝ (psiMap G) (Phi G v k ε₀ q.2)) := by
  let z := q.2
  have hq_pair : q = (ε₀, z) := Prod.ext hq1 rfl
  rw [hq_pair] at hdiffFhat hinjFhat
  let iε : LiftZ G v k → LiftX G v k := fun w' => (ε₀, w')
  have hiε_d : HasFDerivAt iε (ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k)) z := by
    have hc : HasFDerivAt (fun _ : LiftZ G v k => ε₀) (0 : LiftZ G v k →L[ℝ] ℝ) z :=
      hasFDerivAt_const ε₀ z
    have hprod := hc.prodMk (hasFDerivAt_id z)
    have heqL : (0 : LiftZ G v k →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (LiftZ G v k)) =
        ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k) := by
      ext x <;> rfl
    rwa [heqL] at hprod
  have hFε_d : HasFDerivAt (F G v k ε₀)
      ((ContinuousLinearMap.snd ℝ ℝ (((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ))).comp
        ((fderiv ℝ (Fhat G v k) (ε₀, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (LiftZ G v k)))) z :=
    ((ContinuousLinearMap.snd ℝ ℝ (((indGraph G v).edgeSet → ℝ) × (Nbr G v → ℝ))).hasFDerivAt.comp
      (ε₀, z) hdiffFhat.hasFDerivAt).comp z hiε_d
  have hFε_inj : Function.Injective (fderiv ℝ (F G v k ε₀) z) := by
    rw [injective_iff_map_eq_zero]
    intro δz hδz
    rw [hFε_d.fderiv] at hδz
    have hfst_d : HasFDerivAt (Prod.fst ∘ Fhat G v k)
        ((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ (Fhat G v k) (ε₀, z))) (ε₀, z) :=
      (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp (ε₀, z) hdiffFhat.hasFDerivAt
    have hfst_d' : HasFDerivAt (Prod.fst ∘ Fhat G v k)
        (ContinuousLinearMap.fst ℝ ℝ (LiftZ G v k)) (ε₀, z) :=
      (ContinuousLinearMap.fst ℝ ℝ (LiftZ G v k)).hasFDerivAt
    have h1 : (fderiv ℝ (Fhat G v k) (ε₀, z) (0, δz)).1 = 0 := by
      have := congrArg (fun L : LiftX G v k →L[ℝ] ℝ => L (0, δz)) (hfst_d.unique hfst_d')
      simpa using this
    have h2 : (fderiv ℝ (Fhat G v k) (ε₀, z) (0, δz)).2 = 0 := hδz
    have h0 : fderiv ℝ (Fhat G v k) (ε₀, z) (0, δz) = 0 := Prod.ext h1 h2
    have hpair : ((0 : ℝ), δz) = (0, 0) :=
      hinjFhat (h0.trans (map_zero (fderiv ℝ (Fhat G v k) (ε₀, z))).symm)
    exact congrArg Prod.snd hpair
  have hFε_surj : Function.Surjective (fderiv ℝ (F G v k ε₀) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_liftZ_eq G v k hk)).mp hFε_inj
  have hden_cont_z : ContinuousAt (fun w' : LiftZ G v k => 1 + ε₀ * w'.2.2) z :=
    (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_snd))).continuousAt
  have hSdet_cont_z : ContinuousAt (fun w' : LiftZ G v k => (Smat G v k ε₀ w').det) z := by
    have hcd_S : ContDiffAt ℝ 1 (fun p : LiftX G v k => (Smat G v k p.1 p.2).det) (ε₀, z) :=
      @contDiffAt_matrix_det (LiftX G v k) (VH' v k) _ _ _ _ (fun p => Smat G v k p.1 p.2) (ε₀, z)
        (contDiffAt_Smat_entry G v k (ε₀, z) hden)
    exact (hcd_S.continuousAt).comp hiε_d.continuousAt
  have hev : (fun w' : LiftZ G v k => edgeSplitCLE G v (psiMap G (Phi G v k ε₀ w'))) =ᶠ[𝓝 z]
      (fun w' : LiftZ G v k => F G v k ε₀ w' + (0, fun _ => ε₀⁻¹)) := by
    filter_upwards
      [hden_cont_z.eventually (isOpen_ne.mem_nhds hden),
       hSdet_cont_z.eventually (isOpen_ne.mem_nhds hSdet)] with w' hw'den hw'det
    exact edgeSplitCLE_psiMap_Phi hKirchhoff hTreeGrad G v k hk ε₀ w' hε₀ hw'den hw'det
  have hdiff_Phi : DifferentiableAt ℝ (Phi G v k ε₀) z :=
    differentiableAt_Phi_slice G v k ε₀ z hden
  have hdiff_psiG : DifferentiableAt ℝ (psiMap G) (Phi G v k ε₀ z) :=
    (contDiffAt_psiMap G (Phi G v k ε₀ z) htpG).differentiableAt (by simp)
  have hLHS : HasFDerivAt
      (fun w' : LiftZ G v k => edgeSplitCLE G v (psiMap G (Phi G v k ε₀ w')))
      (((edgeSplitCLE G v).toContinuousLinearMap.comp (fderiv ℝ (psiMap G) (Phi G v k ε₀ z))).comp
        (fderiv ℝ (Phi G v k ε₀) z)) z :=
    ((edgeSplitCLE G v).toContinuousLinearMap.hasFDerivAt.comp (Phi G v k ε₀ z)
      hdiff_psiG.hasFDerivAt).comp z hdiff_Phi.hasFDerivAt
  have hRHS : HasFDerivAt
      (fun w' : LiftZ G v k => edgeSplitCLE G v (psiMap G (Phi G v k ε₀ w')))
      (fderiv ℝ (F G v k ε₀) z) z := by
    have hadd : HasFDerivAt
        (fun w' : LiftZ G v k => F G v k ε₀ w' + (0, fun _ => ε₀⁻¹))
        (fderiv ℝ (F G v k ε₀) z + 0) z :=
      hFε_d.differentiableAt.hasFDerivAt.add (hasFDerivAt_const _ z)
    simpa using hadd.congr_of_eventuallyEq hev
  have hcomp_eq :
      ((edgeSplitCLE G v).toContinuousLinearMap.comp (fderiv ℝ (psiMap G) (Phi G v k ε₀ z))).comp
        (fderiv ℝ (Phi G v k ε₀) z) = fderiv ℝ (F G v k ε₀) z :=
    hLHS.unique hRHS
  have hsurj_comp : Function.Surjective
      ((edgeSplitCLE G v).toContinuousLinearMap.comp (fderiv ℝ (psiMap G) (Phi G v k ε₀ z))) := by
    intro b
    obtain ⟨a, ha⟩ := hFε_surj b
    refine ⟨fderiv ℝ (Phi G v k ε₀) z a, ?_⟩
    have := congrArg (fun L : LiftZ G v k →L[ℝ] _ => L a) hcomp_eq
    simpa [ha] using this
  have hsurj_psi : Function.Surjective (fderiv ℝ (psiMap G) (Phi G v k ε₀ z)) := by
    intro w
    obtain ⟨a, ha⟩ := hsurj_comp (edgeSplitCLE G v w)
    exact ⟨a, (edgeSplitCLE G v).injective ha⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj_psi

private theorem apex_lift_aux
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (hPosDefSub : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected →
      ∀ (k : W) (P : {u : W // u ≠ k} → Prop),
      (reducedLaplacian H k (fun _ => (1 : ℝ))).det ≠ 0 ∧
      (((reducedLaplacian H k (fun _ => (1 : ℝ)))⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    (hPolyOpen : ∀ {σ : Type} [Fintype σ] (P : MvPolynomial σ ℝ), P ≠ 0 →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty → ∃ x ∈ U, MvPolynomial.eval x P ≠ 0)
    {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (v : V)
    (hH : (G.induce {u : V | u ≠ v}).Connected)
    (hcard : 2 ≤ Fintype.card {u : V | u ≠ v})
    (hTwo : HasTwoSmoothPreimages (G.induce {u : V | u ≠ v})) :
    HasTwoSmoothPreimages G := by
  obtain ⟨k, hk⟩ := exists_neighbor_of_connected G hG v hcard
  obtain ⟨x₁, x₂, y, hxne, hpsi₁, hpsi₂, hdet₁_raw, hdet₂_raw, hinj₁, hinj₂, hsub₁_raw, hsub₂_raw⟩ :=
    exists_good_twin_points hKirchhoff hPosDefSub hPolyOpen (indGraph G v) hH k
      (fun u : VH' v k => G.Adj v u.1.1) hTwo
  have hdet₁ : (reducedLaplacian (indGraph G v) k x₁).det ≠ 0 := by convert hdet₁_raw
  have hdet₂ : (reducedLaplacian (indGraph G v) k x₂).det ≠ 0 := by convert hdet₂_raw
  have hsub₁ : (((reducedLaplacian (indGraph G v) k x₁)⁻¹).submatrix
      (Subtype.val : Nbr' G v k → VH' v k) (Subtype.val : Nbr' G v k → VH' v k)).det ≠ 0 := by
    convert hsub₁_raw
  have hsub₂ : (((reducedLaplacian (indGraph G v) k x₂)⁻¹).submatrix
      (Subtype.val : Nbr' G v k → VH' v k) (Subtype.val : Nbr' G v k → VH' v k)).det ≠ 0 := by
    convert hsub₂_raw
  obtain ⟨z₁, hz₁_fst, hF₀₁, hDinj₁⟩ :=
    F_zero_at_liftPt_and_injective hKirchhoff hTreeGrad G v k hk x₁ hdet₁ hinj₁ hsub₁
  obtain ⟨z₂, hz₂_fst, hF₀₂, hDinj₂⟩ :=
    F_zero_at_liftPt_and_injective hKirchhoff hTreeGrad G v k hk x₂ hdet₂ hinj₂ hsub₂
  have hFhat₁ : Fhat G v k (0, z₁) = (0, y, 0) := by
    unfold Fhat
    rw [hF₀₁, hpsi₁]
  have hFhat₂ : Fhat G v k (0, z₂) = (0, y, 0) := by
    unfold Fhat
    rw [hF₀₂, hpsi₂]
  have hSdet₁ : (Smat G v k 0 z₁).det ≠ 0 := by
    rw [Smat_zero, hz₁_fst]
    exact hdet₁
  have hSdet₂ : (Smat G v k 0 z₂).det ≠ 0 := by
    rw [Smat_zero, hz₂_fst]
    exact hdet₂
  have hcd₁ : ContDiffAt ℝ 1 (Fhat G v k) (0, z₁) :=
    contDiffAt_Fhat G v k (0, z₁) (by simp) hSdet₁
  have hcd₂ : ContDiffAt ℝ 1 (Fhat G v k) (0, z₂) :=
    contDiffAt_Fhat G v k (0, z₂) (by simp) hSdet₂
  have hdimXY : Module.finrank ℝ (LiftX G v k) = Module.finrank ℝ (LiftY G v) :=
    finrank_liftX_eq_liftY G v k hk
  obtain ⟨e₁, Ω₁, _, hw₁, hΩ₁open, hΩ₁tgt, he₁_symm, he₁_props⟩ :=
    exists_localInverse_open hdimXY (Fhat G v k) (0, z₁) hcd₁ hDinj₁
  obtain ⟨e₂, Ω₂, _, hw₂, hΩ₂open, hΩ₂tgt, he₂_symm, he₂_props⟩ :=
    exists_localInverse_open hdimXY (Fhat G v k) (0, z₂) hcd₂ hDinj₂
  rw [hFhat₁] at hw₁ he₁_symm
  rw [hFhat₂] at hw₂ he₂_symm
  obtain ⟨U₁, U₂, hU₁open, hU₂open, hx₁U₁, hx₂U₂, hdisj⟩ := t2_separation hxne
  have hcont_e₁ : ContinuousAt e₁.symm (0, y, 0) := e₁.continuousAt_symm (hΩ₁tgt hw₁)
  have hcont_e₂ : ContinuousAt e₂.symm (0, y, 0) := e₂.continuousAt_symm (hΩ₂tgt hw₂)
  have hden_cont : Continuous (fun q : LiftX G v k => 1 + q.1 * q.2.2.2) :=
    continuous_const.add (continuous_fst.mul ((continuous_snd.comp continuous_snd).comp continuous_snd))
  have hSdet_cont₁ : ContinuousAt (fun q : LiftX G v k => (Smat G v k q.1 q.2).det) (0, z₁) :=
    (@contDiffAt_matrix_det (LiftX G v k) (VH' v k) _ _ _ _ (fun q => Smat G v k q.1 q.2) (0, z₁)
      (contDiffAt_Smat_entry G v k (0, z₁) (by simp))).continuousAt
  have hSdet_cont₂ : ContinuousAt (fun q : LiftX G v k => (Smat G v k q.1 q.2).det) (0, z₂) :=
    (@contDiffAt_matrix_det (LiftX G v k) (VH' v k) _ _ _ _ (fun q => Smat G v k q.1 q.2) (0, z₂)
      (contDiffAt_Smat_entry G v k (0, z₂) (by simp))).continuousAt
  have hGood₁ : ∀ᶠ q in 𝓝 (0, z₁),
      q.2.1 ∈ U₁ ∧ 1 + q.1 * q.2.2.2 ≠ 0 ∧ (Smat G v k q.1 q.2).det ≠ 0 := by
    have h1 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₁), q.2.1 ∈ U₁ :=
      ((continuous_fst.comp continuous_snd).continuousAt.eventually
        (hU₁open.mem_nhds (by simpa [hz₁_fst] using hx₁U₁)))
    have h2 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₁), 1 + q.1 * q.2.2.2 ≠ 0 :=
      hden_cont.continuousAt.eventually (isOpen_ne.mem_nhds (by simp))
    have h3 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₁), (Smat G v k q.1 q.2).det ≠ 0 :=
      hSdet_cont₁.eventually (isOpen_ne.mem_nhds hSdet₁)
    exact h1.and (h2.and h3)
  have hGood₂ : ∀ᶠ q in 𝓝 (0, z₂),
      q.2.1 ∈ U₂ ∧ 1 + q.1 * q.2.2.2 ≠ 0 ∧ (Smat G v k q.1 q.2).det ≠ 0 := by
    have h1 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₂), q.2.1 ∈ U₂ :=
      ((continuous_fst.comp continuous_snd).continuousAt.eventually
        (hU₂open.mem_nhds (by simpa [hz₂_fst] using hx₂U₂)))
    have h2 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₂), 1 + q.1 * q.2.2.2 ≠ 0 :=
      hden_cont.continuousAt.eventually (isOpen_ne.mem_nhds (by simp))
    have h3 : ∀ᶠ q : LiftX G v k in 𝓝 (0, z₂), (Smat G v k q.1 q.2).det ≠ 0 :=
      hSdet_cont₂.eventually (isOpen_ne.mem_nhds hSdet₂)
    exact h1.and (h2.and h3)
  have htd₁ : Filter.Tendsto e₁.symm (𝓝 (0, y, 0)) (𝓝 (0, z₁)) := by
    simpa [he₁_symm] using hcont_e₁.tendsto
  have htd₂ : Filter.Tendsto e₂.symm (𝓝 (0, y, 0)) (𝓝 (0, z₂)) := by
    simpa [he₂_symm] using hcont_e₂.tendsto
  have hΩ_nhds : ∀ᶠ w in 𝓝 (0, y, 0),
      w ∈ Ω₁ ∩ Ω₂ ∧
      ((e₁.symm w).2.1 ∈ U₁ ∧ 1 + (e₁.symm w).1 * (e₁.symm w).2.2.2 ≠ 0 ∧
        (Smat G v k (e₁.symm w).1 (e₁.symm w).2).det ≠ 0) ∧
      ((e₂.symm w).2.1 ∈ U₂ ∧ 1 + (e₂.symm w).1 * (e₂.symm w).2.2.2 ≠ 0 ∧
        (Smat G v k (e₂.symm w).1 (e₂.symm w).2).det ≠ 0) :=
    (Filter.eventually_iff.2 ((hΩ₁open.inter hΩ₂open).mem_nhds ⟨hw₁, hw₂⟩)).and
      ((htd₁.eventually hGood₁).and (htd₂.eventually hGood₂))
  rcases mem_nhds_iff.mp hΩ_nhds with ⟨Ω, hΩsub, hΩopen, hwΩ⟩
  have hline_open : IsOpen {t : ℝ | (t, y, (0 : Nbr G v → ℝ)) ∈ Ω} :=
    hΩopen.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hline_open 0 hwΩ
  let ε₀ : ℝ := r / 2
  have hε₀ : ε₀ ≠ 0 := by positivity
  have hε₀_mem : (ε₀, y, (0 : Nbr G v → ℝ)) ∈ Ω := by
    apply hrball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hrpos)]
    linarith
  let w₀ : LiftY G v := (ε₀, y, 0)
  let q₁ : LiftX G v k := e₁.symm w₀
  let q₂ : LiftX G v k := e₂.symm w₀
  rcases hΩsub hε₀_mem with ⟨⟨hw₀Ω₁, hw₀Ω₂⟩, ⟨hq₁U₁, hq₁den, hq₁det⟩, ⟨hq₂U₂, hq₂den, hq₂det⟩⟩
  have hq₁_eq : Fhat G v k q₁ = w₀ := (he₁_props w₀ hw₀Ω₁).2.1
  have hq₂_eq : Fhat G v k q₂ = w₀ := (he₂_props w₀ hw₀Ω₂).2.1
  have hq₁_fst : q₁.1 = ε₀ := congrArg Prod.fst hq₁_eq
  have hq₂_fst : q₂.1 = ε₀ := congrArg Prod.fst hq₂_eq
  have hq₁_snd : F G v k ε₀ q₁.2 = (y, 0) := by
    have := congrArg Prod.snd hq₁_eq
    simpa [Fhat, hq₁_fst] using this
  have hq₂_snd : F G v k ε₀ q₂.2 = (y, 0) := by
    have := congrArg Prod.snd hq₂_eq
    simpa [Fhat, hq₂_fst] using this
  rw [hq₁_fst] at hq₁den hq₁det
  rw [hq₂_fst] at hq₂den hq₂det
  let xG₁ : G.edgeSet → ℝ := Phi G v k ε₀ q₁.2
  let xG₂ : G.edgeSet → ℝ := Phi G v k ε₀ q₂.2
  have htreeG₁ : treePoly G xG₁ ≠ 0 := by
    rw [hKirchhoff G k.1 xG₁]
    exact (reducedLaplacian_Phi_det_ne_zero_and_inv G v k hk ε₀ q₁.2 hε₀ hq₁den hq₁det).1
  have htreeG₂ : treePoly G xG₂ ≠ 0 := by
    rw [hKirchhoff G k.1 xG₂]
    exact (reducedLaplacian_Phi_det_ne_zero_and_inv G v k hk ε₀ q₂.2 hε₀ hq₂den hq₂det).1
  have hxG_ne : xG₁ ≠ xG₂ := by
    intro heq
    have hq_eq : q₁.2.1 = q₂.2.1 := by
      ext e
      have h := congrFun heq ((edgeEquiv G v).symm (Sum.inl e))
      simpa [xG₁, xG₂, Phi_inl] using h
    exact Set.disjoint_left.mp hdisj hq₁U₁ (hq_eq ▸ hq₂U₂)
  have hpsiG_eq : psiMap G xG₁ = psiMap G xG₂ := by
    apply (edgeSplitCLE G v).injective
    rw [edgeSplitCLE_psiMap_Phi hKirchhoff hTreeGrad G v k hk ε₀ q₁.2 hε₀ hq₁den hq₁det,
      edgeSplitCLE_psiMap_Phi hKirchhoff hTreeGrad G v k hk ε₀ q₂.2 hε₀ hq₂den hq₂det,
      hq₁_snd, hq₂_snd]
  have hinjG₁ : Function.Injective (fderiv ℝ (psiMap G) xG₁) :=
    injective_fderiv_psiMap_of_lift hKirchhoff hTreeGrad G v k hk ε₀ hε₀ q₁
      hq₁_fst hq₁den hq₁det (he₁_props w₀ hw₀Ω₁).2.2.1 (he₁_props w₀ hw₀Ω₁).2.2.2 htreeG₁
  have hinjG₂ : Function.Injective (fderiv ℝ (psiMap G) xG₂) :=
    injective_fderiv_psiMap_of_lift hKirchhoff hTreeGrad G v k hk ε₀ hε₀ q₂
      hq₂_fst hq₂den hq₂det (he₂_props w₀ hw₀Ω₂).2.2.1 (he₂_props w₀ hw₀Ω₂).2.2.2 htreeG₂
  exact ⟨xG₁, xG₂, hxG_ne, htreeG₁, htreeG₂, hpsiG_eq, hinjG₁, hinjG₂⟩

theorem apex_lift_hasTwoSmoothPreimages
    (hKirchhoff : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ),
      treePoly G w = (reducedLaplacian G k w).det)
    (hTreeGrad : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (k : W) (w : G.edgeSet → ℝ) (e : G.edgeSet),
      (reducedLaplacian G k w).det ≠ 0 → treeGrad G w e = (reducedLaplacian G k w).det * edgeEffRes G k w e)
    (hPosDefSub : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected →
      ∀ (k : W) (P : {u : W // u ≠ k} → Prop),
      (reducedLaplacian H k (fun _ => (1 : ℝ))).det ≠ 0 ∧
      (((reducedLaplacian H k (fun _ => (1 : ℝ)))⁻¹).submatrix (Subtype.val : {x // P x} → _) Subtype.val).det ≠ 0)
    (hPolyOpen : ∀ {σ : Type} [Fintype σ] (P : MvPolynomial σ ℝ), P ≠ 0 →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty → ∃ x ∈ U, MvPolynomial.eval x P ≠ 0)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (v : V)
    (hH : (G.induce {u : V | u ≠ v}).Connected)
    (hcard : 2 ≤ Fintype.card {u : V | u ≠ v})
    (hTwo : HasTwoSmoothPreimages (G.induce {u : V | u ≠ v})) :
    HasTwoSmoothPreimages G :=
  apex_lift_aux hKirchhoff hTreeGrad hPosDefSub hPolyOpen G hG v hH
    (by convert hcard) (by convert hTwo)

end MainTheorem

end OMA_2402.Mod4

end Mod4Section

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_06090.main := by
  refine OMA_2402.target_bridge (fun n hn G hG => ?_)
  constructor
  · intro hHom
    by_contra hNC
    have hLift := fun {V : Type} [Fintype V] [DecidableEq V]
        (G' : SimpleGraph V) (hG' : G'.Connected) (v : V)
        (hH : (G'.induce {u : V | u ≠ v}).Connected)
        (hcard : 2 ≤ Fintype.card {u : V | u ≠ v})
        (hTwo : OMA_2402.HasTwoSmoothPreimages (G'.induce {u : V | u ≠ v})) =>
      OMA_2402.Mod4.apex_lift_hasTwoSmoothPreimages
        (fun G'' k w => OMA_2402.Mod1.kirchhoff_matrix_tree G'' k w)
        (fun G'' k w e hdet => OMA_2402.Mod1.treeGrad_eq_det_mul_edgeEffRes G'' k w e hdet)
        (fun H hH' k P => OMA_2402.Mod1.real_posDef_inv_submatrix H hH' k P)
        (fun P hP U hU hne => OMA_2402.Mod3.mvPolynomial_real_ne_zero_on_open P hP U hU hne)
        G' hG' v hH hcard hTwo
    have hTwo := OMA_2402.Mod3.not_chordal_hasTwoSmoothPreimages hLift hn G hG hNC
    exact OMA_2402.Mod3.hasTwoSmoothPreimages_not_homaloidal hn G hG hTwo hHom
  · intro hC
    exact OMA_2402.Mod2.chordal_implies_homaloidal
      (fun G'' k w => OMA_2402.Mod1.kirchhoff_matrix_tree G'' k w)
      (fun G'' k w e hdet => OMA_2402.Mod1.treeGrad_eq_det_mul_edgeEffRes G'' k w e hdet)
      (fun base => OMA_2402.Mod1.chartLocalRealEval base)
      (fun base e => OMA_2402.Mod1.edgeCoordinate_isPosReal base e)
      (fun E G'' hG'' k w hw => OMA_2402.Mod1.isPosReal_reducedLaplacian_det_ne_zero E G'' hG'' k w hw)
      (fun E G'' hG'' k w hw P => OMA_2402.Mod1.isPosReal_inv_submatrix_det_ne_zero E G'' hG'' k w hw P)
      OMA_2402.Mod1.isPosReal_effRes_ne_zero
      hn G hG hC
