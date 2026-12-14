import Mathlib

/-!
# normal subgroup scheme of a group scheme

Source: https://mathoverflow.net/questions/120967
Credit: @bufoproover

Let \(k\) be a field, \(G\) a finite connected group scheme over \(k\), and
\(H\) a subgroup scheme of \(G\). For each \(k\)-scheme \(T\), take the
smallest normal subgroup of \(G(T)\) containing \(H(T)\). These groups form
a presheaf under restriction. Let \(N\) be its fppf sheafification. Is \(N\)
representable?

Here \(T\) ranges over all schemes over \(\operatorname{Spec} k\). Finiteness
means that the structure morphism of \(G\) is finite, and connectedness
refers to its underlying topological space. A subgroup scheme is given by
a group scheme homomorphism that is a closed immersion, and \(H(T)\) is
identified with its image in \(G(T)\). The group schemes are encoded by
group-valued presheaves whose underlying presheaves are identified with
their Yoneda presheaves. Sheafification is taken on the big fppf site over
\(\operatorname{Spec} k\). Representability means that the underlying
presheaf of \(N\) is naturally isomorphic to the functor of points of a
\(k\)-scheme. The statement asserts the affirmative answer.
-/

namespace OMA.S_mo_120967

open AlgebraicGeometry CategoryTheory

noncomputable def pointwiseNormalClosure.{w} {C : Type*} [Category C]
    {H G : Cᵒᵖ ⥤ GrpCat.{w}} (ι : H ⟶ G) :
    Subfunctor (G ⋙ forget GrpCat.{w}) where
  obj U := ↑(Subgroup.normalClosure (Set.range fun x : H.obj U => ι.app U x))
  map {U V} f := by
    let N := Subgroup.normalClosure (Set.range fun y : H.obj V => ι.app V y)
    let r := (G.map f).hom
    change Subgroup.normalClosure (Set.range fun x : H.obj U => ι.app U x) ≤ N.comap r
    have hN : N.Normal := by
      dsimp only [N]
      infer_instance
    letI : (N.comap r).Normal := by
      constructor
      intro n hn g
      change r n ∈ N at hn
      change r (g * n * g⁻¹) ∈ N
      simpa only [map_mul, map_inv] using hN.conj_mem (r n) hn (r g)
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    change G.map f (ι.app U x) ∈ N
    have he : G.map f (ι.app U x) = ι.app V (H.map f x) := by
      have h := congrArg (fun p : H.obj U ⟶ G.obj V => p x) (ι.naturality f)
      change ι.app V (H.map f x) = G.map f (ι.app U x) at h
      exact h.symm
    rw [he]
    exact Subgroup.subset_normalClosure
      (show ι.app V (H.map f x) ∈ Set.range (fun y : H.obj V => ι.app V y) from
        ⟨H.map f x, rfl⟩)

theorem main : ∀ (k : Type*) [Field k]
    (G H : Over (Spec (CommRingCat.of k))) (i : H ⟶ G)
    (_ : AlgebraicGeometry.IsFinite G.hom) (_ : ConnectedSpace (↥G.left))
    (_ : IsClosedImmersion i.left)
    (FG FH : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat)
    (eG : yoneda.obj G ≅ (FG ⋙ forget _))
    (eH : yoneda.obj H ≅ (FH ⋙ forget _))
    (ι : FH ⟶ FG)
    (_ : yoneda.map i ≫ eG.hom = eH.hom ≫ Functor.whiskerRight ι (forget _)),
    (Subfunctor.sheafify (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
      (pointwiseNormalClosure ι)).toFunctor.IsRepresentable := by
  sorry

end OMA.S_mo_120967
