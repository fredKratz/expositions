import Mathlib

/-!
# The modular semiperfect group-ring criterion

Source: https://arxiv.org/abs/2507.21316
Credit: @marcusbuffett

Conjecture 9 specialised to p = 2 and the dicyclic group of order 12.
The group is the semidirect product of C₃ by C₄, with the generator of C₄
acting by inversion.

Proposition 7(2) identifies semiperfectness of the localized group ring
with lifting every idempotent across reduction modulo 2. The lifting
predicate clears an odd common denominator k from an idempotent a/k.

The 2-regular elements are 1, r, and r². The two class coordinates (u,v)
are the dimensions of the fixed and nontrivial summands of the action
of r. The Brauer character values on these elements are u+v, u-v/2,
and u-v/2. Thus equality of the coordinates is equality of classes in
the modular Grothendieck group. The integral lattices give the positive
decomposition image. Every rational representation has such a lattice,
obtained by summing the group translates of a full integral lattice.
The Cartan image consists of the classes of finite-dimensional projectives.
-/

namespace OMA.S_arxiv_2507_21316

noncomputable section

structure G where
  fst : Fin 3
  snd : Fin 4
  deriving DecidableEq

instance : Fintype G :=
  .ofEquiv (Fin 3 × Fin 4) ⟨fun x => ⟨x.1,x.2⟩, fun x => (x.1,x.2), by intro; rfl, by intro; rfl⟩

def mul (x y : G) : G :=
  ⟨(if x.snd.val % 2 = 0 then x.fst + y.fst else x.fst - y.fst), x.snd + y.snd⟩

def inv (x : G) : G := ⟨(if x.snd.val % 2 = 0 then -x.fst else x.fst), -x.snd⟩

instance : Group G where
  one := ⟨0, 0⟩
  mul := mul
  inv := inv
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def r : G := ⟨1, 0⟩
def s : G := ⟨0, 1⟩

abbrev F := ZMod 2
abbrev A := MonoidAlgebra F G

def red : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod 2))

def species {V : Type} [AddCommGroup V] [Module F V] (T : Module.End F V) : ℕ × ℕ :=
  (Module.finrank F ↥(T - 1).ker, Module.finrank F ↥(T - 1).range)

def integralClass {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℤ) : ℕ × ℕ :=
  species (Matrix.toLin' ((ρ r).map (Int.castRingHom F)))

def positiveImage : AddSubmonoid (ℕ × ℕ) :=
  AddSubmonoid.closure {c | ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℤ), integralClass ρ = c}

def projectiveClassCondition : Prop :=
  ∀ (n : ℕ) (ρ : Representation F G (Fin n → F)),
    Module.Projective A ρ.asModule → species (ρ r) ∈ positiveImage

def allIdempotentsLift : Prop :=
  ∀ y : A, y * y = y →
    ∃ (a : MonoidAlgebra ℤ G) (k : ℤ), (k : F) = 1 ∧ a*a = k • a ∧ red a = y

theorem main : allIdempotentsLift ↔ projectiveClassCondition := by sorry

end

end OMA.S_arxiv_2507_21316
