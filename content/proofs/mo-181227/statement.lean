import Mathlib

namespace OMA.S_mo_181227

universe u

/-- A profinite group is free on a finite basis if every map from that basis
to a profinite group extends uniquely to a continuous homomorphism. -/
def IsFiniteRankFreeProfinite (F : ProfiniteGrp.{u}) : Prop :=
  ∃ (r : ℕ) (basis : Fin r → F),
    ∀ (K : ProfiniteGrp.{u}) (f : Fin r → K),
      ∃! lift : F →ₜ* K, ∀ i, lift (basis i) = f i

/-- A pro-p group is a profinite group whose open normal quotients are p-groups. -/
def IsProP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) → IsPGroup p (G ⧸ U)

/-- All but finitely many entries lie in each open neighborhood of the identity. -/
def CofinitelyTendsToOne {ι G : Type u} [One G] [TopologicalSpace G] (f : ι → G) : Prop :=
  ∀ U : Set G, IsOpen U → 1 ∈ U → {i | f i ∉ U}.Finite

/-- The universal property of a free basis in the category of pro-p groups. -/
def IsFreeProP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  IsProP p G ∧
    ∃ (ι : Type u) (basis : ι → G), CofinitelyTendsToOne basis ∧
      ∀ (K : ProfiniteGrp.{u}), IsProP p K →
        ∀ f : ι → K, CofinitelyTendsToOne f →
          ∃! lift : G →ₜ* K, ∀ i, lift (basis i) = f i

/-- Continuous crossed homomorphisms into an additive group with discrete topology. -/
def Cocycles {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
    (action : G →* Multiplicative (AddAut A)) : AddSubgroup (G → A) where
  carrier := {c | IsLocallyConstant c ∧ ∀ x y, c (x * y) = c x + (action x).toAdd (c y)}
  zero_mem' := ⟨IsLocallyConstant.zero, by simp⟩
  add_mem' := by
    intro a b ha hb
    change IsLocallyConstant a ∧ _ at ha
    change IsLocallyConstant b ∧ _ at hb
    refine ⟨ha.1.add hb.1, ?_⟩
    intro x y
    change a (x * y) + b (x * y) = (a x + b x) + (action x).toAdd (a y + b y)
    rw [ha.2, hb.2, map_add]
    abel
  neg_mem' := by
    intro a ha
    change IsLocallyConstant a ∧ _ at ha
    refine ⟨ha.1.neg, ?_⟩
    intro x y
    change -a (x * y) = -a x + (action x).toAdd (-a y)
    rw [ha.2, map_neg, neg_add]

/-- The map taking a coefficient to its continuous principal crossed homomorphism. -/
def coboundary {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
    (action : G →* Multiplicative (AddAut A))
    (hAction : ∀ a : A, IsLocallyConstant (fun g => (action g).toAdd a)) :
    A →+ Cocycles action where
  toFun a := ⟨fun g => (action g).toAdd a - a, by
    refine ⟨(hAction a).sub (IsLocallyConstant.const a), ?_⟩
    intro x y
    change (action (x * y)).toAdd a - a =
      ((action x).toAdd a - a) + (action x).toAdd ((action y).toAdd a - a)
    rw [map_mul, map_sub]
    change (action x).toAdd ((action y).toAdd a) - a =
      ((action x).toAdd a - a) + ((action x).toAdd ((action y).toAdd a) - (action x).toAdd a)
    abel⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    change (action g).toAdd 0 - 0 = 0
    simp
  map_add' a b := by
    apply Subtype.ext
    funext g
    change (action g).toAdd (a + b) - (a + b) = ((action g).toAdd a - a) + ((action g).toAdd b - b)
    rw [map_add]
    abel

/-- First continuous cohomology of a discrete module. -/
def FirstCohomology {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
    (action : G →* Multiplicative (AddAut A))
    (hAction : ∀ a : A, IsLocallyConstant (fun g => (action g).toAdd a)) :=
  Cocycles action ⧸ (coboundary action hAction).range

/--
Pablo, Finite Cohomology and free groups.
https://mathoverflow.net/questions/181227

Let F be a finitely generated nonabelian free profinite group, L an open normal subgroup
of index prime to p, N an infinite-index closed normal subgroup of F contained in L,
and H an infinite-index closed subgroup of F containing N, with p prime. If L/N is pro-p and some
nonzero finite elementary abelian p-group with a discrete H-module structure has finite
first continuous cohomology, must L/N be free pro-p?

Pablo explicitly requires both indices to be infinite in comments 454492 and 454496.
The coefficient dimension is positive, as indicated by the question singling out the
one-dimensional trivial module. The zero module would make the cohomology condition
automatic. The phrase discrete H-module uses locally constant orbit maps, and first
cohomology uses continuous crossed homomorphisms modulo principal ones. Freeness is
expressed by the continuous universal property. For the pro-p conclusion, the basis
converges to the identity along the cofinite filter. L/N carries the quotient topology
of the subgroup L with its induced topology.

Not stated here: the one-dimensional trivial-action case with vanishing first
cohomology, since it specializes the general question.

Controls: enumerated homomorphisms from S₃ to C₃ and found only the trivial
one. For k = 1, 2, 3, enumerated homomorphisms from C_(3^k) × C₃ to C₉
and compared their reductions modulo 3 with projection onto the C₃ factor.
None lifted the projection, as expected from the order-three element in
the second factor.
-/
theorem main :
    ∀ (F : ProfiniteGrp.{u}) (_ : IsFiniteRankFreeProfinite F)
      (_ : ∃ x y : F, x * y ≠ y * x)
      (p : ℕ) (_ : p.Prime) (L N H : Subgroup F) [L.Normal] [N.Normal],
      IsOpen (L : Set F) → L.index.Coprime p →
      IsClosed (N : Set F) → Infinite (F ⧸ N) →
      IsClosed (H : Set F) → Infinite (F ⧸ H) →
      N ≤ L → N ≤ H →
      IsProP p (L ⧸ N.subgroupOf L) →
      (∃ m : ℕ, 0 < m ∧
        ∃ (action : H →* Multiplicative (AddAut (Fin m → ZMod p)))
          (hAction : ∀ a, IsLocallyConstant (fun g => (action g).toAdd a)),
          Finite (FirstCohomology action hAction)) →
      IsFreeProP p (L ⧸ N.subgroupOf L) := by
  sorry

end OMA.S_mo_181227
