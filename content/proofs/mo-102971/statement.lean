import Mathlib

/-!
# Compatible resolutions of singularities

Brett Parker, https://mathoverflow.net/questions/102971

Given finite-dimensional complex representations U and V of a finite group, form the
universal evaluation zero locus in the degree-at-most-d equivariant polynomial space
times U. Remove every irreducible component fixed pointwise by some nonidentity element.
Can the resulting varieties be resolved compatibly in all sufficiently large degrees?

The question uses algebraic varieties and polynomial coefficient spaces, interpreted here
in the finite-dimensional setting and written in linear coordinates. The evaluation map
has source P_{G,d} × U. The equations in all polynomial coefficient coordinates
impose equivariance and zero evaluation there. The word variety gives this zero locus
its reduced structure, using the ideal of polynomials vanishing on its complex points.
Equivariance makes
the action on coefficients trivial. The phrase `minus all irreducible components` gives
set difference, including the intersection of a deleted component with a surviving one.
The pointwise stabilizer tests whether the action on a component is effective.

A resolution in `Each X_d has a resolution` is a proper morphism with smooth source
that is an isomorphism over a dense open whose preimage is dense. Its individual
existence in each degree is the premise supplied by that sentence. The inclusions in
`choose these resolutions compatibly` are immersions commuting with the degree
inclusions, expressed by equality after mapping into the ambient coefficient space.
Those degree inclusions keep the input vector and append zero coefficients.

Not stated here: the free-away-from-zero special case and the suggested construction
by lifting blowups along coefficient truncation. The theorem gives the general
compatibility question without specifying a construction.

Controls used exact integer evaluations with every input and coefficient in the range
from −2 to 2. For the trivial group in degrees 0 and 1, 125 cases compared the two zero
loci after the change of coordinates and checked the zero-coefficient inclusion. For
C₂ acting by sign on one input coordinate and the target in degrees 1 and 2, 625 cases
compared the open complements after deleting the fixed component and checked the
zero-coefficient inclusion. For C₂ acting by sign on both input coordinates and the
target in degrees 2 and 3, 390625 cases compared evaluations before and after the
polynomial change of coefficients. All three controls also checked the inverse change.
-/

namespace OMA.S_mo_102971

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

abbrev Representation (G : Type) [Group G] (n : ℕ) :=
  G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))

abbrev Exponent (n d : ℕ) :=
  {e : Fin n → Fin (d + 1) // (∑ i, (e i).val) ≤ d}

abbrev Coordinate (n m d : ℕ) := (Fin m × Exponent n d) ⊕ Fin n

abbrev AmbientRing (n m d : ℕ) := MvPolynomial (Coordinate n m d) ℂ

noncomputable abbrev Ambient (n m d : ℕ) : Scheme := Spec (CommRingCat.of (AmbientRing n m d))

noncomputable def evalPolynomial {n m d : ℕ} (c : Coordinate n m d → ℂ)
    (u : Fin n → ℂ) (j : Fin m) : ℂ :=
  ∑ e : Exponent n d, c (.inl (j, e)) * ∏ i, u i ^ (e.val i).val

def IsEvaluationZero {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m)
    (d : ℕ) (c : Coordinate n m d → ℂ) : Prop :=
  (∀ g u, evalPolynomial c (ρ g u) = τ g (evalPolynomial c u)) ∧
    evalPolynomial c (fun i => c (.inr i)) = 0

noncomputable def evaluationIdeal {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m)
    (d : ℕ) : Ideal (AmbientRing n m d) :=
  ⨅ c : {c : Coordinate n m d → ℂ // IsEvaluationZero ρ τ d c},
    RingHom.ker (MvPolynomial.eval c.val)

abbrev EvaluationRing {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m) (d : ℕ) :=
  AmbientRing n m d ⧸ evaluationIdeal ρ τ d

noncomputable def fixedEquations {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m) (d : ℕ) (g : G) :
    Set (EvaluationRing ρ τ d) :=
  Set.range fun i : Fin n =>
    Ideal.Quotient.mk (evaluationIdeal ρ τ d)
      ((∑ j : Fin n, MvPolynomial.C (ρ g (Pi.single j 1) i) *
        MvPolynomial.X (.inr j)) - MvPolynomial.X (.inr i))

noncomputable def effectiveOpen {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m) (d : ℕ) :
    (Spec (CommRingCat.of (EvaluationRing ρ τ d))).Opens := by
  let ineffective : Set (Set (PrimeSpectrum (EvaluationRing ρ τ d))) :=
    {C ∈ irreducibleComponents (PrimeSpectrum (EvaluationRing ρ τ d)) |
      ∃ g : G, g ≠ 1 ∧ C ⊆ PrimeSpectrum.zeroLocus (fixedEquations ρ τ d g)}
  have closed : IsClosed (⋃₀ ineffective) := by
    rw [Set.sUnion_eq_biUnion]
    have finite : ineffective.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun _ hC => hC.1)
    exact finite.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  exact ⟨(⋃₀ ineffective)ᶜ, closed.isOpen_compl⟩

noncomputable def intoAmbient {G : Type} [Group G] {n m : ℕ}
    (ρ : Representation G n)
    (τ : Representation G m) (d : ℕ) :
    (effectiveOpen ρ τ d).toScheme ⟶ Ambient n m d :=
  (effectiveOpen ρ τ d).ι ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (evaluationIdeal ρ τ d)))

noncomputable def degreeInclusion (n m d : ℕ) : Ambient n m d ⟶ Ambient n m (d + 1) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
    (R := ℂ) (S₁ := AmbientRing n m d) (fun
      | .inr i => MvPolynomial.X (.inr i)
      | .inl (j, e) =>
        if h : (∑ i, (e.val i).val) ≤ d then
          MvPolynomial.X (.inl (j, ⟨fun i => ⟨(e.val i).val, by
            apply Nat.lt_succ_of_le
            exact (Finset.single_le_sum (f := fun k => (e.val k).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h⟩, h⟩))
        else 0)).toRingHom)

noncomputable def ambientStructure (n m d : ℕ) : Ambient n m d ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (AmbientRing n m d)))

structure Resolution {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ)) where
  space : Scheme
  map : space ⟶ X
  proper : IsProper map
  smooth : Smooth (map ≫ s)
  birational : ∃ W : X.Opens, Dense (W : Set X) ∧
    Dense ((map ⁻¹ᵁ W : space.Opens) : Set space) ∧ IsIso (morphismRestrict map W)

theorem main :
    ∀ {G : Type} [Group G] [Finite G] (n m : ℕ)
      (ρ : Representation G n)
      (τ : Representation G m),
      (∀ d, Nonempty (Resolution (intoAmbient ρ τ d ≫ ambientStructure n m d))) →
      ∃ D : ℕ,
        ∃ R : ∀ d : ℕ, D ≤ d → Resolution (intoAmbient ρ τ d ≫ ambientStructure n m d),
          ∀ (d : ℕ) (hd : D ≤ d),
            ∃ i : (R d hd).space ⟶ (R (d + 1) (Nat.le_succ_of_le hd)).space,
              IsImmersion i ∧
                i ≫ (R (d + 1) (Nat.le_succ_of_le hd)).map ≫ intoAmbient ρ τ (d + 1) =
                  (R d hd).map ≫ intoAmbient ρ τ d ≫ degreeInclusion n m d := by
  sorry

end OMA.S_mo_102971
