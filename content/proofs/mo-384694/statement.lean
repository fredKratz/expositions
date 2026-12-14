import Mathlib

/-!
# The centralizer and normalizer of products of (SU(n) × SU(p) × …) in U(m)

Source: https://mathoverflow.net/questions/384694
Credit: @bufoproover

The source asks for the centralizer and normalizer in U(16) of the image of
(SU(3) × SU(2) × SU(2) × U(1))/ℤ₆ under the 16-dimensional half-spin
representation of Spin(10), and asks whether there are additional finite
symmetries beyond the circle factors.

Let A range over SU(3), B and D over the two copies of SU(2), and z over
the complex unit circle. For the intended half-spin embedding, the blocks
are z(A ⊗ B), z⁻³B, z⁻¹(conj(A) ⊗ D), and z³D, in that order. Here ⊗
is the Kronecker product, conj is entrywise complex conjugation, and the
circle weights are integer powers. The source omits the conjugation on
the second color triplet. Without it the kernel has order two, not six.
With it the kernel consists of (z⁻⁴I₃, z³I₂, z⁻³I₂, z) for z⁶ = 1.
Thus H is specified directly as the matrix image of the intended quotient.

The row and column indices of the four blocks are Fin 3 × Fin 2, Fin 2,
Fin 3 × Fin 2, and Fin 2, with Fin n indexed from 0 through n − 1.
The first two blocks form one half and the last two form the other.
The proposed answer identifies the subgroups inside U(16): the centralizer
is the group T of independent unit-circle scalars on the four blocks.
The normalizer consists exactly of ht and htP for h in H and t in T,
where P swaps the two halves, preserving the indices within each half.
-/

namespace OMA.S_mo_384694

abbrev Six := Fin 3 × Fin 2
abbrev Half := Six ⊕ Fin 2
abbrev Index := Half ⊕ Half

abbrev U16 := ↥(Matrix.unitaryGroup Index ℂ)

abbrev SU (n : ℕ) :=
  {g : Matrix.unitaryGroup (Fin n) ℂ // Matrix.det g.val = 1}

def blockDiagFour
    (M₁ : Matrix Six Six ℂ) (M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (M₃ : Matrix Six Six ℂ) (M₄ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Index Index ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks M₁ 0 0 M₂) 0 0
    (Matrix.fromBlocks M₃ 0 0 M₄)

noncomputable def blockMatrix (A : SU 3) (B D : SU 2) (z : Circle) :
    Matrix Index Index ℂ :=
  blockDiagFour
    ((z : ℂ) • Matrix.kroneckerMap (· * ·) A.val.val B.val.val)
    (((z ^ (-3 : ℤ) : Circle) : ℂ) • B.val.val)
    (((z ^ (-1 : ℤ) : Circle) : ℂ) •
      Matrix.kroneckerMap (· * ·) (A.val.val.map star) D.val.val)
    (((z ^ (3 : ℤ) : Circle) : ℂ) • D.val.val)

def H : Set U16 :=
  {g | ∃ (A : SU 3) (B D : SU 2) (z : Circle),
    g.val = blockMatrix A B D z}

def T : Set U16 :=
  {g | ∃ a b c d : Circle,
    g.val = blockDiagFour ((a : ℂ) • 1) ((b : ℂ) • 1)
      ((c : ℂ) • 1) ((d : ℂ) • 1)}

def swapBlocks : Matrix Index Index ℂ :=
  Matrix.fromBlocks (0 : Matrix Half Half ℂ) 1 1 0

theorem main :
    (Subgroup.centralizer H : Set U16) = T ∧
    (Subgroup.normalizer H : Set U16) =
      {g | ∃ h : U16, h ∈ H ∧ ∃ t : U16, t ∈ T ∧
        (g = h * t ∨ g.val = (h * t).val * swapBlocks)} := by
  sorry

end OMA.S_mo_384694
