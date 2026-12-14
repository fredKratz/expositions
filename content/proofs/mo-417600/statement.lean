import Mathlib.Tactic

-- MathOverflow 417600, Nandakumar R, main question on general pentagons.
namespace OMA.S_mo_417600

-- The marked point is (0,t/4) in the unshifted pentagon. The unit
-- vector (u,v) points along the stem. The shape is mirror symmetric.
structure Pose where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ
  unit : u ^ 2 + v ^ 2 = 1

noncomputable def Pose.ax (a : Pose) (X Y : ℝ) : ℝ :=
  a.u * (X - a.x) + a.v * (Y - a.y)

noncomputable def Pose.tr (a : Pose) (X Y : ℝ) : ℝ :=
  a.u * (Y - a.y) - a.v * (X - a.x)

-- Open polygon with vertices (-8,0), (8,0), (t,t), (0,8), (-t,t)
-- before shifting the marked point to the origin. Its area is 16t.
def pent (t x y : ℝ) : Prop :=
  0 < y + t / 4 ∧
    ((8 - t) * (y + t / 4) + t * |x| < 8 * t ∨
     (8 - t) * |x| + t * (y + t / 4) < 8 * t)

def covers (P : ℝ → ℝ → Prop) (a : Pose) (X Y : ℝ) : Prop :=
  P (a.tr X Y) (a.ax X Y)

def fits {I : Type} (P : ℝ → ℝ → Prop) (n : ℕ) (f : I → Pose) : Prop :=
  (∀ i X Y, covers P (f i) X Y → 0 ≤ X ∧ X < n ∧ 0 ≤ Y ∧ Y < n) ∧
  (∀ i j, i ≠ j → ∀ X Y, covers P (f i) X Y → ¬ covers P (f j) X Y)

-- Density tested in arbitrarily large squares, using interior-disjoint
-- congruent copies. The supremum of these rates is the packing density.
def rate (P : ℝ → ℝ → Prop) (area d : ℝ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∃ (I : Type) (_ : Fintype I) (f : I → Pose),
    fits P n f ∧ d * (n : ℝ) ^ 2 ≤ (Fintype.card I : ℝ) * area

-- A bound on the number of copies and vanishing optimal density.
-- The last clause excludes a minimizing bounded positive-area polygon.
theorem main :
    (∀ t : ℝ, 0 < t → t < 1 →
      (∀ (I : Type) [Fintype I] (f : I → Pose) (n : ℕ),
        fits (pent t) n f → Fintype.card I ≤ 2 * n ^ 2) ∧
      rate (pent t) (16 * t) (t / 64) ∧
      (∀ d : ℝ, rate (pent t) (16 * t) d → d ≤ 32 * t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ d : ℝ, rate (pent t) (16 * t) d → d < ε) ∧
    (∀ (P : ℝ → ℝ → Prop) (area : ℝ), 0 < area →
      (∃ B : ℕ, ∀ x y, P x y → |x| < B ∧ |y| < B) →
      ∃ d : ℝ, 0 < d ∧ rate P area d) := by sorry

end OMA.S_mo_417600
