import Mathlib.Algebra.Colimit.Module
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of a Projective Limit of Locally Finite Oriented Graphs

Source: https://mathoverflow.net/questions/88900

Let `X = lim_{← k ∈ ℕ} X_k` be the projective limit of an inverse system of locally finite
oriented graphs `X_k`. Does it always hold that
`H_c^1(X, ℂ) ≃ lim_{→ k ∈ ℕ} H_c^1(X_k, ℂ)` (or similarly for ordinary cellular cohomology
`H^1(X, ℂ) = H^1(|X|, ℂ)`)?

The answer is **no** under both definitions of cohomology: taking `X_k` to be the finite
oriented cycle of length `2^(k+2)` with the natural 2-to-1 covering maps `X_{k+1} → X_k`,
every `X_k` is a finite, connected, simple, 2-regular oriented graph, and the projective
limit `X` is a simple, 2-regular (hence locally finite) oriented graph whose vertices and
edges are indexed by the 2-adic integers. The direct limit of `H_c^1(X_k, ℂ) = H^1(X_k, ℂ)`
is 1-dimensional (`≃ₗ[ℂ] ℂ`), whereas `H_c^1(X, ℂ)` has dimension at least 2 (in fact
uncountable) and `H^1(X, ℂ) = 0`.
-/

namespace OMA.S_mo_88900

/-- An oriented graph (quiver) with vertex type `V`, edge type `E`, and source/target maps. -/
structure OrientedGraph where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- A locally finite oriented graph: every vertex has finitely many outgoing and incoming edges. -/
def OrientedGraph.IsLocallyFinite (G : OrientedGraph) : Prop :=
  ∀ v : G.V, Finite {e : G.E // G.src e = v} ∧ Finite {e : G.E // G.tgt e = v}

/-- A morphism of oriented graphs preserving source and target endpoints. -/
structure OrientedGraph.Hom (G H : OrientedGraph) where
  toV : G.V → H.V
  toE : G.E → H.E
  map_src : ∀ e, toV (G.src e) = H.src (toE e)
  map_tgt : ∀ e, toV (G.tgt e) = H.tgt (toE e)

/-- The identity morphism on an oriented graph. -/
def OrientedGraph.Hom.id (G : OrientedGraph) : G.Hom G where
  toV := _root_.id
  toE := _root_.id
  map_src _ := rfl
  map_tgt _ := rfl

/-- Composition of morphisms of oriented graphs. -/
def OrientedGraph.Hom.comp {G H K : OrientedGraph} (ψ : H.Hom K) (φ : G.Hom H) : G.Hom K where
  toV := ψ.toV ∘ φ.toV
  toE := ψ.toE ∘ φ.toE
  map_src e := by simp only [Function.comp_apply, φ.map_src, ψ.map_src]
  map_tgt e := by simp only [Function.comp_apply, φ.map_tgt, ψ.map_tgt]

/-- An inverse system of oriented graphs indexed by `ℕ`. -/
structure InverseSystem where
  obj : ℕ → OrientedGraph
  map : ∀ i j, i ≤ j → (obj j).Hom (obj i)
  map_id : ∀ i, map i i le_rfl = OrientedGraph.Hom.id (obj i)
  map_comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
    map i k (le_trans hij hjk) = (map i j hij).comp (map j k hjk)

/-- The projective limit of an inverse system of oriented graphs. -/
def InverseSystem.projLimit (S : InverseSystem) : OrientedGraph where
  V := {v : ∀ k, (S.obj k).V // ∀ i j (h : i ≤ j), (S.map i j h).toV (v j) = v i}
  E := {e : ∀ k, (S.obj k).E // ∀ i j (h : i ≤ j), (S.map i j h).toE (e j) = e i}
  src e := ⟨fun k => (S.obj k).src (e.1 k), fun i j h => by rw [(S.map i j h).map_src, e.2 i j h]⟩
  tgt e := ⟨fun k => (S.obj k).tgt (e.1 k), fun i j h => by rw [(S.map i j h).map_tgt, e.2 i j h]⟩

/-- The compactly supported coboundary map `C_c^0(G, ℂ) →ₗ[ℂ] C_c^1(G, ℂ)` of a locally finite
oriented graph `G`. -/
noncomputable def coboundaryC (G : OrientedGraph) (hG : G.IsLocallyFinite) :
    (G.V →₀ ℂ) →ₗ[ℂ] (G.E →₀ ℂ) where
  toFun f := Finsupp.ofSupportFinite (fun e => f (G.tgt e) - f (G.src e)) <| by
    have hunion : (⋃ v ∈ (f.support : Set G.V),
        ({e : G.E | G.tgt e = v} ∪ {e : G.E | G.src e = v})).Finite :=
      f.support.finite_toSet.biUnion fun v _ =>
        (Set.finite_coe_iff.mp (hG v).2).union (Set.finite_coe_iff.mp (hG v).1)
    refine hunion.subset fun e he => ?_
    simp only [Function.mem_support, ne_eq, sub_eq_zero] at he
    by_cases ht : f (G.tgt e) = 0
    · have hs : f (G.src e) ≠ 0 := by intro h; exact he (ht.trans h.symm)
      exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hs) (Or.inr rfl)
    · exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr ht) (Or.inl rfl)
  map_add' f₁ f₂ := by
    ext e
    change (f₁ (G.tgt e) + f₂ (G.tgt e)) - (f₁ (G.src e) + f₂ (G.src e)) =
      (f₁ (G.tgt e) - f₁ (G.src e)) + (f₂ (G.tgt e) - f₂ (G.src e))
    exact add_sub_add_comm _ _ _ _
  map_smul' c f := by
    ext e
    change c * f (G.tgt e) - c * f (G.src e) = c * (f (G.tgt e) - f (G.src e))
    exact (mul_sub _ _ _).symm

/-- First cohomology with compact support `H_c^1(G, ℂ)` of a locally finite oriented graph `G`. -/
abbrev Hc1 (G : OrientedGraph) (hG : G.IsLocallyFinite) : Type :=
  (G.E →₀ ℂ) ⧸ LinearMap.range (coboundaryC G hG)

/-- Pullback on compactly supported 1-cohomology along a morphism from a finite graph. -/
noncomputable def pullbackHc1 {G H : OrientedGraph} [Finite G.V] [Finite G.E]
    (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite) (φ : G.Hom H) :
    Hc1 H hH →ₗ[ℂ] Hc1 G hG :=
  Submodule.mapQ (LinearMap.range (coboundaryC H hH)) (LinearMap.range (coboundaryC G hG))
    { toFun := fun g => Finsupp.ofSupportFinite (fun e => g (φ.toE e)) (Set.toFinite _)
      map_add' := fun g₁ g₂ => by ext e; rfl
      map_smul' := fun c g => by ext e; rfl }
    (by
      rintro g ⟨f, rfl⟩
      refine ⟨Finsupp.ofSupportFinite (fun v => f (φ.toV v)) (Set.toFinite _), ?_⟩
      ext e
      change f (φ.toV (G.tgt e)) - f (φ.toV (G.src e)) = f (H.tgt (φ.toE e)) - f (H.src (φ.toE e))
      rw [φ.map_tgt, φ.map_src])

/-- The ordinary cellular coboundary map `C^0(G, ℂ) →ₗ[ℂ] C^1(G, ℂ)` of an oriented graph `G`. -/
def coboundary (G : OrientedGraph) : (G.V → ℂ) →ₗ[ℂ] (G.E → ℂ) where
  toFun f e := f (G.tgt e) - f (G.src e)
  map_add' f₁ f₂ := by
    ext e
    exact add_sub_add_comm _ _ _ _
  map_smul' c f := by
    ext e
    exact (mul_sub _ _ _).symm

/-- Ordinary first cellular cohomology `H^1(G, ℂ) ≅ H^1(|G|, ℂ)` of an oriented graph `G`. -/
abbrev H1 (G : OrientedGraph) : Type :=
  (G.E → ℂ) ⧸ LinearMap.range (coboundary G)

/-- Pullback on ordinary 1-cohomology along any morphism of oriented graphs. -/
noncomputable def pullbackH1 {G H : OrientedGraph} (φ : G.Hom H) : H1 H →ₗ[ℂ] H1 G :=
  Submodule.mapQ (LinearMap.range (coboundary H)) (LinearMap.range (coboundary G))
    { toFun := fun g e => g (φ.toE e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro g ⟨f, rfl⟩
      refine ⟨fun v => f (φ.toV v), ?_⟩
      ext e
      change f (φ.toV (G.tgt e)) - f (φ.toV (G.src e)) = f (H.tgt (φ.toE e)) - f (H.src (φ.toE e))
      rw [φ.map_tgt, φ.map_src])

/-- There exists an inverse system `S` of finite (hence locally finite) oriented graphs whose
projective limit `X = S.projLimit` is locally finite, yet neither `H_c^1(X, ℂ)` nor
`H^1(X, ℂ)` is isomorphic as a `ℂ`-vector space to the corresponding direct limit over `k ∈ ℕ`. -/
theorem main :
    ∃ (S : InverseSystem) (hfinV : ∀ k, Finite (S.obj k).V) (hfinE : ∀ k, Finite (S.obj k).E)
      (hloc : ∀ k, (S.obj k).IsLocallyFinite) (hX : S.projLimit.IsLocallyFinite),
      IsEmpty (Hc1 S.projLimit hX ≃ₗ[ℂ]
        Module.DirectLimit (fun k => Hc1 (S.obj k) (hloc k))
          (fun i j hij =>
            letI := hfinV j
            letI := hfinE j
            pullbackHc1 (hloc j) (hloc i) (S.map i j hij))) ∧
      IsEmpty (H1 S.projLimit ≃ₗ[ℂ]
        Module.DirectLimit (fun k => H1 (S.obj k))
          (fun i j hij => pullbackH1 (S.map i j hij))) := by
  sorry

end OMA.S_mo_88900
