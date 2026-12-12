import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant and the Hochschild differential with dual coefficients

Source: https://mathoverflow.net/questions/256099

The author specifies the dual of the algebra as the coefficient bimodule.
An associative unital product cannot make the determinant a coboundary.
Without associativity the displayed bilinear product and cochain work in
every dimension at least two. In dimension one the determinant is a nonzero
Hochschild degree-zero cochain. The differential formula vanishes on
singletons, so even its extension to scalar-valued nullary maps has zero image.
-/

namespace OMA.S_mo_256099

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Cochain (n k : ℕ) := MultilinearMap ℂ (fun _ : Fin k => Vec n) ℂ

def IsAssociative {V : Type} (m : V → V → V) : Prop := ∀ a b c, m (m a b) c = m a (m b c)

/-- The alternating sum of the adjacent-product faces. -/
def bar {V : Type} (mul : V → V → V) (f : List V → ℂ) : List V → ℂ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => f (mul a b :: xs) - bar mul (fun ys => f (a :: ys)) (b :: xs)

/-- The last face, which uses the product of the final input with the first. -/
def cyclic {V : Type} (mul : V → V → V) (f : List V → ℂ) : List V → ℂ
  | [] => 0
  | a :: xs => match xs.getLast? with
    | none => 0
    | some z => (-1) ^ xs.length * f (mul z a :: xs.dropLast)

/-- The dual-coefficient differential after evaluation in the first input. -/
def differential {V : Type} (mul : V → V → V) (f : List V → ℂ) (xs : List V) : ℂ :=
  bar mul f xs + cyclic mul f xs

def liftCochain {n k : ℕ} (f : Cochain n k) (xs : List (Vec n)) : ℂ :=
  f (fun i => xs[i.val]?.getD 0)

def Bilinear {n : ℕ} (mul : Vec n → Vec n → Vec n) : Prop :=
  (∀ a b c, mul (a + b) c = mul a c + mul b c) ∧
  (∀ a b c, mul a (b + c) = mul a b + mul a c) ∧
  (∀ (s : ℂ) a b, mul (s • a) b = s • mul a b) ∧
  (∀ (s : ℂ) a b, mul a (s • b) = s • mul a b)

/-- Only the leading coordinate of the first input and the remaining
coordinates of the second input contribute to this product. -/
def product {k : ℕ} (a b : Vec (k + 1)) : Vec (k + 1) :=
  Fin.cons 0 (fun j => a 0 * b j.succ)

/-- The proposed primitive is the determinant after deleting the first column. -/
noncomputable def primitive (k : ℕ) : Cochain (k + 1) k :=
  (Matrix.detRowAlternating : (Fin k → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ).toMultilinearMap.compLinearMap
    (fun _ => { toFun := fun a j => a j.succ
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl })

theorem main :
    (∀ k : ℕ, 2 ≤ k → ∀ (mul : Vec (k + 1) → Vec (k + 1) → Vec (k + 1))
      (e : Vec (k + 1)), Bilinear mul → IsAssociative mul →
      (∀ x, mul e x = x) → (∀ x, mul x e = x) →
      ¬ ∃ f : Cochain (k + 1) k, ∀ x : Fin (k + 1) → Vec (k + 1),
        differential mul (liftCochain f) (List.ofFn x) = Matrix.det x) ∧
    (∀ k : ℕ, 1 ≤ k → Bilinear (product (k := k)) ∧ ¬ IsAssociative (product (k := k)) ∧
      ∀ x : Fin (k + 1) → Vec (k + 1),
        differential product (liftCochain (primitive k)) (List.ofFn x) = Matrix.det x) ∧
    (∀ mul : Vec 1 → Vec 1 → Vec 1,
      ¬ ∃ f : Cochain 1 0, ∀ x : Fin 1 → Vec 1,
        differential mul (liftCochain f) (List.ofFn x) = Matrix.det x) := by
  sorry

end OMA.S_mo_256099
