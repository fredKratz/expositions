import Mathlib

namespace OMA.S_arxiv_2608_10616

structure ValuedMosaic (Γ : Type) [LinearOrder Γ] where
  carrier : Type
  zero : carrier
  neg : carrier → carrier
  addRel : carrier → carrier → carrier → Prop
  invol : Function.Involutive neg
  zero_add : ∀ a c, addRel zero a c ↔ c = a
  comm : ∀ a b c, addRel a b c ↔ addRel b a c
  rev : ∀ a b c, addRel a b c ↔ addRel c (neg b) a
  val : carrier → WithTop Γ
  atTop : ∀ a, val a = ⊤ ↔ a = zero
  val_neg : ∀ a, val (neg a) = val a
  bound : ∀ a b c, addRel a b c → min (val a) (val b) ≤ val c
  unequal : ∀ a b c, addRel a b c → val a ≠ val b → val c = min (val a) (val b)

structure LaxHom {Γ : Type} [LinearOrder Γ] (A B : ValuedMosaic Γ) where
  map : A.carrier → B.carrier
  unit : map A.zero = B.zero
  respects : ∀ a b c, A.addRel a b c → B.addRel (map a) (map b) (map c)
  increasing : ∀ a, A.val a ≤ B.val (map a)

def HasLaxCoequalizers (Γ : Type) [LinearOrder Γ] : Prop :=
  ∀ (A B : ValuedMosaic Γ) (f g : LaxHom A B),
    ∃ (Q : ValuedMosaic Γ) (q : LaxHom B Q),
      (∀ a, q.map (f.map a) = q.map (g.map a)) ∧
      ∀ (T : ValuedMosaic Γ) (h : LaxHom B T),
        (∀ a, h.map (f.map a) = h.map (g.map a)) →
        ∃! u : LaxHom Q T, ∀ b, u.map (q.map b) = h.map b

theorem main : ∀ (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Nontrivial Γ], HasLaxCoequalizers Γ := by sorry

end OMA.S_arxiv_2608_10616
