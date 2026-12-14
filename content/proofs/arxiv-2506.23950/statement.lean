import Mathlib

/-!
Dimca and Sticlaru, Question 5.6(2), https://arxiv.org/abs/2506.23950.
There are `k` coordinates in projective space of dimension `k - 1`.
The presentation is by `k` homogeneous Jacobian syzygies with one
homogeneous relation having a linear (possibly zero) coefficient.
Minimality means all coefficients of every relation have zero constant term,
the graded minimal-generation criterion. Omitting two generators selects
`k - 2` generators. Tameness means their span is free on them and saturated
in the Jacobian syzygy module. This is equivalent to exactness of (1.4):
over the fraction field the determinant map has their span as its kernel.
-/

open scoped BigOperators
open MvPolynomial

namespace OMA.S_arxiv_2506_23950

variable {k : ℕ}
abbrev R (k : ℕ) := MvPolynomial (Fin k) ℂ

noncomputable def combo {a b : ℕ} (g : Fin a → Fin b → R k) (c : Fin a → R k) :
    Fin b → R k := fun t => ∑ l, c l * g l t

def supported {a : ℕ} (i j : Fin a) (c : Fin a → R k) : Prop := c i = 0 ∧ c j = 0

def homogeneous {a b : ℕ} (g : Fin a → Fin b → R k) (d : Fin a → ℕ) : Prop :=
  ∀ i t, (g i t).IsHomogeneous (d i)

def minimal {a b : ℕ} (g : Fin a → Fin b → R k) : Prop :=
  ∀ c, combo g c = 0 → ∀ i, constantCoeff (c i) = 0

def syzygy (f : R k) (v : Fin k → R k) : Prop :=
  (∑ i, v i * pderiv i f) = 0

def presents (f : R k) (g : Fin k → Fin k → R k) : Prop :=
  ∀ v, syzygy f v ↔ ∃ c, combo g c = v

def oneRelation {a b : ℕ} (g : Fin a → Fin b → R k) (r : Fin a → R k) : Prop :=
  ∀ c, combo g c = 0 ↔ ∃ s : R k, c = fun i => s * r i

def tame {a b : ℕ} (g : Fin a → Fin b → R k) (i j : Fin a) : Prop :=
  (∀ c, supported i j c → combo g c = 0 → c = 0) ∧
  (∀ c : Fin a → R k, ∀ w : R k, w ≠ 0 →
    (∃ u, supported i j u ∧ combo g u = w • combo g c) →
    ∃ v, supported i j v ∧ combo g v = combo g c)

theorem main : ∀ {k : ℕ} (hk : 2 ≤ k) (f : R k)
    (_hfhom : ∃ degree : ℕ, 0 < degree ∧ f.IsHomogeneous degree)
    (_hred : Squarefree f)
    (g : Fin k → Fin k → R k) (d : Fin k → ℕ)
    (r : Fin k → R k) (e : ℕ)
    (hg : homogeneous g d) (_hpos : ∀ i, 0 < d i) (hm : minimal g) (hf : presents f g)
    (hr : r ≠ 0) (hrel : oneRelation g r)
    (_hd : ∀ i, r i ≠ 0 → d i ≤ e ∧ (r i).IsHomogeneous (e - d i))
    (_linear : ∃ i, (r i).IsHomogeneous 1),
    ∃ g' : Fin k → Fin k → R k, homogeneous g' d ∧ minimal g' ∧
      presents f g' ∧ ∃ i j, i ≠ j ∧ tame g' i j := by
  sorry

end OMA.S_arxiv_2506_23950
