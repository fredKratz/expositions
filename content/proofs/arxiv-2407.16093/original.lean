import OMAStatements.S_arxiv_2407_16093
import Mathlib

-- Disproof of arxiv-2407.16093 (Polettini, Harunari, Dal Cengio, Lecomte: the 3^n-vectors of
-- deletion-constriction through n reversible edges span an (n + 1)-dimensional space).
--
-- Counterexample: the complete digraph K4 on Fin 4 with every rate equal to 1, pinning the
-- three edges (0,1), (1,2), (2,0) of a triangle (n = 3). Deleting the triangle leaves the star
-- centred at 3, so the graph stays irreducible. The four spanning-tree vectors satisfy
-- tau_0 + tau_1 + tau_2 = 3 tau_3, so they are linearly dependent and span a space of
-- dimension at most 3, not 4. The kernel counts the rooted trees with each pin status by
-- running through all 256 parent maps, coded through finFunctionFinEquiv.

namespace OMA.Disproof_arxiv_2407_16093

open OMA.S_arxiv_2407_16093

/-- Unit rates on the complete digraph on `Fin 4`. -/
noncomputable def r4 : Fin 4 → Fin 4 → ℝ := fun a b => if a = b then 0 else 1

/-- The pinned triangle `(0,1), (1,2), (2,0)`. -/
def pin3 : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 0)]

/-- Computable form of the rooted-tree condition on `Fin 4` with all off-diagonal rates
positive. -/
abbrev Q (x : Fin 4) (p : Fin 4 → Fin 4) : Prop :=
  p x = x ∧ (∀ v, v ≠ x → p v ≠ v) ∧ ∀ v, p (p (p v)) = x

/-- Parent maps on `Fin 4`, coded by `Fin (4 ^ 4)`. -/
abbrev dec (k : Fin (4 ^ 4)) : Fin 4 → Fin 4 := finFunctionFinEquiv.symm k

/-- Status assignments, coded by `Fin (3 ^ 3)`. -/
abbrev decc (j : Fin (3 ^ 3)) : Fin 3 → Fin 3 := finFunctionFinEquiv.symm j

theorem all_maps {Φ : (Fin 4 → Fin 4) → Prop} (h : ∀ k, Φ (dec k)) (p : Fin 4 → Fin 4) :
    Φ p := by
  simpa [dec] using h (finFunctionFinEquiv p)

theorem all_codes {Φ : (Fin 3 → Fin 3) → Prop} (h : ∀ j, Φ (decc j)) (c : Fin 3 → Fin 3) :
    Φ c := by
  simpa [decc] using h (finFunctionFinEquiv c)

set_option maxRecDepth 100000 in
/-- On `Fin 4`, a vertex that reaches the fixed root in four steps reaches it in three. -/
theorem four_to_three_coded : ∀ (k : Fin (4 ^ 4)) (x u : Fin 4),
    dec k x = x → dec k (dec k (dec k (dec k u))) = x → dec k (dec k (dec k u)) = x := by
  decide +kernel

theorem four_to_three (p : Fin 4 → Fin 4) (x u : Fin 4) (hx : p x = x)
    (h : p (p (p (p u))) = x) : p (p (p u)) = x :=
  all_maps (Φ := fun p => p x = x → p (p (p (p u))) = x → p (p (p u)) = x)
    (fun k => four_to_three_coded k x u) p hx h

theorem reach (p : Fin 4 → Fin 4) (x : Fin 4) (hx : p x = x) :
    ∀ (k : ℕ) (v : Fin 4), p^[k] v = x → p (p (p v)) = x := by
  intro k
  induction k with
  | zero =>
    intro v h
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    simp [hx]
  | succ k ih =>
    intro v h
    rw [Function.iterate_succ_apply] at h
    exact four_to_three p x v hx (ih (p v) h)

theorem tree_iff (x : Fin 4) (p : Fin 4 → Fin 4) : IsRootedTree r4 x p ↔ Q x p := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v hv => (h2 v hv).1, fun v => ?_⟩
    obtain ⟨k, hk⟩ := h3 v
    exact reach p x h1 k v hk
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v hv => ⟨h2 v hv, ?_⟩, fun v => ⟨3, by simpa using h3 v⟩⟩
    have : ¬ v = p v := fun h => h2 v hv h.symm
    simp [r4, this]

theorem tau_eq (x : Fin 4) (c : Fin 3 → Fin 3) :
    tauVec r4 pin3 x c =
      ((Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q x (dec k) ∧ ∀ i, pinStatus x (dec k) (pin3 i) = c i)).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  rw [Equiv.sum_comp finFunctionFinEquiv.symm
    (fun p => if Q x p ∧ ∀ i, pinStatus x p (pin3 i) = c i then (1 : ℝ) else 0)]
  unfold tauVec
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hq : Q x p ∧ ∀ i, pinStatus x p (pin3 i) = c i
  · have ht : IsRootedTree r4 x p ∧ ∀ i, pinStatus x p (pin3 i) = c i :=
      ⟨(tree_iff x p).2 hq.1, hq.2⟩
    rw [if_pos ht, if_pos hq]
    refine Finset.prod_eq_one (fun v hv => ?_)
    have hvx : v ≠ x := Finset.ne_of_mem_erase hv
    have : ¬ v = p v := fun h => hq.1.2.1 v hvx h.symm
    simp [r4, this]
  · have ht : ¬ (IsRootedTree r4 x p ∧ ∀ i, pinStatus x p (pin3 i) = c i) :=
      fun h => hq ⟨(tree_iff x p).1 h.1, h.2⟩
    rw [if_neg ht, if_neg hq]

set_option maxRecDepth 100000 in
/-- The kernel tree counts: for every status assignment, the counts at the roots `0, 1, 2`
add up to three times the count at the root `3`. -/
theorem counts : ∀ j : Fin (3 ^ 3),
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 0 (dec k) ∧ ∀ i, pinStatus 0 (dec k) (pin3 i) = decc j i)).card +
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 1 (dec k) ∧ ∀ i, pinStatus 1 (dec k) (pin3 i) = decc j i)).card +
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 2 (dec k) ∧ ∀ i, pinStatus 2 (dec k) (pin3 i) = decc j i)).card =
    3 * (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 3 (dec k) ∧ ∀ i, pinStatus 3 (dec k) (pin3 i) = decc j i)).card := by
  decide +kernel

theorem relation (c : Fin 3 → Fin 3) :
    tauVec r4 pin3 0 c + tauVec r4 pin3 1 c + tauVec r4 pin3 2 c = 3 * tauVec r4 pin3 3 c := by
  rw [tau_eq, tau_eq, tau_eq, tau_eq]
  have h := all_codes (Φ := fun c =>
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 0 (dec k) ∧ ∀ i, pinStatus 0 (dec k) (pin3 i) = c i)).card +
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 1 (dec k) ∧ ∀ i, pinStatus 1 (dec k) (pin3 i) = c i)).card +
    (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 2 (dec k) ∧ ∀ i, pinStatus 2 (dec k) (pin3 i) = c i)).card =
    3 * (Finset.univ.filter (fun k : Fin (4 ^ 4) =>
        Q 3 (dec k) ∧ ∀ i, pinStatus 3 (dec k) (pin3 i) = c i)).card) counts c
  exact_mod_cast h

theorem nonneg : ∀ a b, 0 ≤ r4 a b := by
  intro a b
  unfold r4
  split_ifs <;> norm_num

theorem irred : ∀ x y, Relation.ReflTransGen (fun a b => 0 < r4 a b) x y := by
  intro x y
  by_cases h : x = y
  · subst h
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [r4, h])

theorem pins_ok : ∀ i, (pin3 i).1 ≠ (pin3 i).2 ∧ 0 < r4 (pin3 i).1 (pin3 i).2 ∧
    0 < r4 (pin3 i).2 (pin3 i).1 := by
  intro i
  fin_cases i <;> simp [pin3, r4]

theorem pins_inj : Function.Injective (fun i => Sym2.mk (pin3 i)) := by
  have h : ∀ i j : Fin 3, Sym2.mk (pin3 i) = Sym2.mk (pin3 j) → i = j := by decide
  exact fun i j hij => h i j hij

theorem off_pin_to3 : ∀ x : Fin 4, x ≠ 3 → ∀ i, Sym2.mk (x, 3) ≠ Sym2.mk (pin3 i) := by
  decide

theorem off_pin_from3 : ∀ y : Fin 4, y ≠ 3 → ∀ i, Sym2.mk (3, y) ≠ Sym2.mk (pin3 i) := by
  decide

theorem irred_del : ∀ x y, Relation.ReflTransGen
    (fun a b => 0 < r4 a b ∧ ∀ i, Sym2.mk (a, b) ≠ Sym2.mk (pin3 i)) x y := by
  intro x y
  have hx : Relation.ReflTransGen
      (fun a b => 0 < r4 a b ∧ ∀ i, Sym2.mk (a, b) ≠ Sym2.mk (pin3 i)) x 3 := by
    by_cases h : x = 3
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by simp [r4, h], off_pin_to3 x h⟩
  have hy : Relation.ReflTransGen
      (fun a b => 0 < r4 a b ∧ ∀ i, Sym2.mk (a, b) ≠ Sym2.mk (pin3 i)) 3 y := by
    by_cases h : y = 3
    · subst h
      exact Relation.ReflTransGen.refl
    · have h' : ¬ (3 : Fin 4) = y := fun e => h e.symm
      exact Relation.ReflTransGen.single ⟨by simp [r4, h'], off_pin_from3 y h⟩
  exact hx.trans hy

end OMA.Disproof_arxiv_2407_16093

open OMA.Disproof_arxiv_2407_16093 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_16093.main) := by
  intro h
  have hfr := h 4 3 r4 pin3 (by norm_num) nonneg irred pins_ok pins_inj irred_del
  have hli : LinearIndependent ℝ (OMA.S_arxiv_2407_16093.tauVec r4 pin3) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hfr]
    simp
  have hz := Fintype.linearIndependent_iff.mp hli ![1, 1, 1, -3] (by
    funext c
    have := relation c
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith)
  have := hz 0
  simp at this
