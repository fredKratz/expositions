import OMAStatements.S_arxiv_2507_22682

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace Arxiv250722682Counterexample

inductive K
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13
  deriving DecidableEq

def supK : K → K → K
  | .e0, .e0 => .e0 | .e0, .e1 => .e1 | .e0, .e2 => .e2 | .e0, .e3 => .e3 | .e0, .e4 => .e4 | .e0, .e5 => .e5 | .e0, .e6 => .e6 | .e0, .e7 => .e7 | .e0, .e8 => .e8 | .e0, .e9 => .e9 | .e0, .e10 => .e10 | .e0, .e11 => .e11 | .e0, .e12 => .e12 | .e0, .e13 => .e13
  | .e1, .e0 => .e1 | .e1, .e1 => .e1 | .e1, .e2 => .e4 | .e1, .e3 => .e6 | .e1, .e4 => .e4 | .e1, .e5 => .e6 | .e1, .e6 => .e6 | .e1, .e7 => .e12 | .e1, .e8 => .e13 | .e1, .e9 => .e13 | .e1, .e10 => .e10 | .e1, .e11 => .e11 | .e1, .e12 => .e12 | .e1, .e13 => .e13
  | .e2, .e0 => .e2 | .e2, .e1 => .e4 | .e2, .e2 => .e2 | .e2, .e3 => .e3 | .e2, .e4 => .e4 | .e2, .e5 => .e5 | .e2, .e6 => .e6 | .e2, .e7 => .e7 | .e2, .e8 => .e8 | .e2, .e9 => .e9 | .e2, .e10 => .e11 | .e2, .e11 => .e11 | .e2, .e12 => .e12 | .e2, .e13 => .e13
  | .e3, .e0 => .e3 | .e3, .e1 => .e6 | .e3, .e2 => .e3 | .e3, .e3 => .e3 | .e3, .e4 => .e6 | .e3, .e5 => .e5 | .e3, .e6 => .e6 | .e3, .e7 => .e7 | .e3, .e8 => .e8 | .e3, .e9 => .e9 | .e3, .e10 => .e11 | .e3, .e11 => .e11 | .e3, .e12 => .e12 | .e3, .e13 => .e13
  | .e4, .e0 => .e4 | .e4, .e1 => .e4 | .e4, .e2 => .e4 | .e4, .e3 => .e6 | .e4, .e4 => .e4 | .e4, .e5 => .e6 | .e4, .e6 => .e6 | .e4, .e7 => .e12 | .e4, .e8 => .e13 | .e4, .e9 => .e13 | .e4, .e10 => .e11 | .e4, .e11 => .e11 | .e4, .e12 => .e12 | .e4, .e13 => .e13
  | .e5, .e0 => .e5 | .e5, .e1 => .e6 | .e5, .e2 => .e5 | .e5, .e3 => .e5 | .e5, .e4 => .e6 | .e5, .e5 => .e5 | .e5, .e6 => .e6 | .e5, .e7 => .e7 | .e5, .e8 => .e9 | .e5, .e9 => .e9 | .e5, .e10 => .e11 | .e5, .e11 => .e11 | .e5, .e12 => .e12 | .e5, .e13 => .e13
  | .e6, .e0 => .e6 | .e6, .e1 => .e6 | .e6, .e2 => .e6 | .e6, .e3 => .e6 | .e6, .e4 => .e6 | .e6, .e5 => .e6 | .e6, .e6 => .e6 | .e6, .e7 => .e12 | .e6, .e8 => .e13 | .e6, .e9 => .e13 | .e6, .e10 => .e11 | .e6, .e11 => .e11 | .e6, .e12 => .e12 | .e6, .e13 => .e13
  | .e7, .e0 => .e7 | .e7, .e1 => .e12 | .e7, .e2 => .e7 | .e7, .e3 => .e7 | .e7, .e4 => .e12 | .e7, .e5 => .e7 | .e7, .e6 => .e12 | .e7, .e7 => .e7 | .e7, .e8 => .e9 | .e7, .e9 => .e9 | .e7, .e10 => .e12 | .e7, .e11 => .e12 | .e7, .e12 => .e12 | .e7, .e13 => .e13
  | .e8, .e0 => .e8 | .e8, .e1 => .e13 | .e8, .e2 => .e8 | .e8, .e3 => .e8 | .e8, .e4 => .e13 | .e8, .e5 => .e9 | .e8, .e6 => .e13 | .e8, .e7 => .e9 | .e8, .e8 => .e8 | .e8, .e9 => .e9 | .e8, .e10 => .e13 | .e8, .e11 => .e13 | .e8, .e12 => .e13 | .e8, .e13 => .e13
  | .e9, .e0 => .e9 | .e9, .e1 => .e13 | .e9, .e2 => .e9 | .e9, .e3 => .e9 | .e9, .e4 => .e13 | .e9, .e5 => .e9 | .e9, .e6 => .e13 | .e9, .e7 => .e9 | .e9, .e8 => .e9 | .e9, .e9 => .e9 | .e9, .e10 => .e13 | .e9, .e11 => .e13 | .e9, .e12 => .e13 | .e9, .e13 => .e13
  | .e10, .e0 => .e10 | .e10, .e1 => .e10 | .e10, .e2 => .e11 | .e10, .e3 => .e11 | .e10, .e4 => .e11 | .e10, .e5 => .e11 | .e10, .e6 => .e11 | .e10, .e7 => .e12 | .e10, .e8 => .e13 | .e10, .e9 => .e13 | .e10, .e10 => .e10 | .e10, .e11 => .e11 | .e10, .e12 => .e12 | .e10, .e13 => .e13
  | .e11, .e0 => .e11 | .e11, .e1 => .e11 | .e11, .e2 => .e11 | .e11, .e3 => .e11 | .e11, .e4 => .e11 | .e11, .e5 => .e11 | .e11, .e6 => .e11 | .e11, .e7 => .e12 | .e11, .e8 => .e13 | .e11, .e9 => .e13 | .e11, .e10 => .e11 | .e11, .e11 => .e11 | .e11, .e12 => .e12 | .e11, .e13 => .e13
  | .e12, .e0 => .e12 | .e12, .e1 => .e12 | .e12, .e2 => .e12 | .e12, .e3 => .e12 | .e12, .e4 => .e12 | .e12, .e5 => .e12 | .e12, .e6 => .e12 | .e12, .e7 => .e12 | .e12, .e8 => .e13 | .e12, .e9 => .e13 | .e12, .e10 => .e12 | .e12, .e11 => .e12 | .e12, .e12 => .e12 | .e12, .e13 => .e13
  | .e13, .e0 => .e13 | .e13, .e1 => .e13 | .e13, .e2 => .e13 | .e13, .e3 => .e13 | .e13, .e4 => .e13 | .e13, .e5 => .e13 | .e13, .e6 => .e13 | .e13, .e7 => .e13 | .e13, .e8 => .e13 | .e13, .e9 => .e13 | .e13, .e10 => .e13 | .e13, .e11 => .e13 | .e13, .e12 => .e13 | .e13, .e13 => .e13

def infK : K → K → K
  | .e0, .e0 => .e0 | .e0, .e1 => .e0 | .e0, .e2 => .e0 | .e0, .e3 => .e0 | .e0, .e4 => .e0 | .e0, .e5 => .e0 | .e0, .e6 => .e0 | .e0, .e7 => .e0 | .e0, .e8 => .e0 | .e0, .e9 => .e0 | .e0, .e10 => .e0 | .e0, .e11 => .e0 | .e0, .e12 => .e0 | .e0, .e13 => .e0
  | .e1, .e0 => .e0 | .e1, .e1 => .e1 | .e1, .e2 => .e0 | .e1, .e3 => .e0 | .e1, .e4 => .e1 | .e1, .e5 => .e0 | .e1, .e6 => .e1 | .e1, .e7 => .e0 | .e1, .e8 => .e0 | .e1, .e9 => .e0 | .e1, .e10 => .e1 | .e1, .e11 => .e1 | .e1, .e12 => .e1 | .e1, .e13 => .e1
  | .e2, .e0 => .e0 | .e2, .e1 => .e0 | .e2, .e2 => .e2 | .e2, .e3 => .e2 | .e2, .e4 => .e2 | .e2, .e5 => .e2 | .e2, .e6 => .e2 | .e2, .e7 => .e2 | .e2, .e8 => .e2 | .e2, .e9 => .e2 | .e2, .e10 => .e0 | .e2, .e11 => .e2 | .e2, .e12 => .e2 | .e2, .e13 => .e2
  | .e3, .e0 => .e0 | .e3, .e1 => .e0 | .e3, .e2 => .e2 | .e3, .e3 => .e3 | .e3, .e4 => .e2 | .e3, .e5 => .e3 | .e3, .e6 => .e3 | .e3, .e7 => .e3 | .e3, .e8 => .e3 | .e3, .e9 => .e3 | .e3, .e10 => .e0 | .e3, .e11 => .e3 | .e3, .e12 => .e3 | .e3, .e13 => .e3
  | .e4, .e0 => .e0 | .e4, .e1 => .e1 | .e4, .e2 => .e2 | .e4, .e3 => .e2 | .e4, .e4 => .e4 | .e4, .e5 => .e2 | .e4, .e6 => .e4 | .e4, .e7 => .e2 | .e4, .e8 => .e2 | .e4, .e9 => .e2 | .e4, .e10 => .e1 | .e4, .e11 => .e4 | .e4, .e12 => .e4 | .e4, .e13 => .e4
  | .e5, .e0 => .e0 | .e5, .e1 => .e0 | .e5, .e2 => .e2 | .e5, .e3 => .e3 | .e5, .e4 => .e2 | .e5, .e5 => .e5 | .e5, .e6 => .e5 | .e5, .e7 => .e5 | .e5, .e8 => .e3 | .e5, .e9 => .e5 | .e5, .e10 => .e0 | .e5, .e11 => .e5 | .e5, .e12 => .e5 | .e5, .e13 => .e5
  | .e6, .e0 => .e0 | .e6, .e1 => .e1 | .e6, .e2 => .e2 | .e6, .e3 => .e3 | .e6, .e4 => .e4 | .e6, .e5 => .e5 | .e6, .e6 => .e6 | .e6, .e7 => .e5 | .e6, .e8 => .e3 | .e6, .e9 => .e5 | .e6, .e10 => .e1 | .e6, .e11 => .e6 | .e6, .e12 => .e6 | .e6, .e13 => .e6
  | .e7, .e0 => .e0 | .e7, .e1 => .e0 | .e7, .e2 => .e2 | .e7, .e3 => .e3 | .e7, .e4 => .e2 | .e7, .e5 => .e5 | .e7, .e6 => .e5 | .e7, .e7 => .e7 | .e7, .e8 => .e3 | .e7, .e9 => .e7 | .e7, .e10 => .e0 | .e7, .e11 => .e5 | .e7, .e12 => .e7 | .e7, .e13 => .e7
  | .e8, .e0 => .e0 | .e8, .e1 => .e0 | .e8, .e2 => .e2 | .e8, .e3 => .e3 | .e8, .e4 => .e2 | .e8, .e5 => .e3 | .e8, .e6 => .e3 | .e8, .e7 => .e3 | .e8, .e8 => .e8 | .e8, .e9 => .e8 | .e8, .e10 => .e0 | .e8, .e11 => .e3 | .e8, .e12 => .e3 | .e8, .e13 => .e8
  | .e9, .e0 => .e0 | .e9, .e1 => .e0 | .e9, .e2 => .e2 | .e9, .e3 => .e3 | .e9, .e4 => .e2 | .e9, .e5 => .e5 | .e9, .e6 => .e5 | .e9, .e7 => .e7 | .e9, .e8 => .e8 | .e9, .e9 => .e9 | .e9, .e10 => .e0 | .e9, .e11 => .e5 | .e9, .e12 => .e7 | .e9, .e13 => .e9
  | .e10, .e0 => .e0 | .e10, .e1 => .e1 | .e10, .e2 => .e0 | .e10, .e3 => .e0 | .e10, .e4 => .e1 | .e10, .e5 => .e0 | .e10, .e6 => .e1 | .e10, .e7 => .e0 | .e10, .e8 => .e0 | .e10, .e9 => .e0 | .e10, .e10 => .e10 | .e10, .e11 => .e10 | .e10, .e12 => .e10 | .e10, .e13 => .e10
  | .e11, .e0 => .e0 | .e11, .e1 => .e1 | .e11, .e2 => .e2 | .e11, .e3 => .e3 | .e11, .e4 => .e4 | .e11, .e5 => .e5 | .e11, .e6 => .e6 | .e11, .e7 => .e5 | .e11, .e8 => .e3 | .e11, .e9 => .e5 | .e11, .e10 => .e10 | .e11, .e11 => .e11 | .e11, .e12 => .e11 | .e11, .e13 => .e11
  | .e12, .e0 => .e0 | .e12, .e1 => .e1 | .e12, .e2 => .e2 | .e12, .e3 => .e3 | .e12, .e4 => .e4 | .e12, .e5 => .e5 | .e12, .e6 => .e6 | .e12, .e7 => .e7 | .e12, .e8 => .e3 | .e12, .e9 => .e7 | .e12, .e10 => .e10 | .e12, .e11 => .e11 | .e12, .e12 => .e12 | .e12, .e13 => .e12
  | .e13, .e0 => .e0 | .e13, .e1 => .e1 | .e13, .e2 => .e2 | .e13, .e3 => .e3 | .e13, .e4 => .e4 | .e13, .e5 => .e5 | .e13, .e6 => .e6 | .e13, .e7 => .e7 | .e13, .e8 => .e8 | .e13, .e9 => .e9 | .e13, .e10 => .e10 | .e13, .e11 => .e11 | .e13, .e12 => .e12 | .e13, .e13 => .e13

def allK (p : K → Bool) : Bool :=
  p .e0 && p .e1 && p .e2 && p .e3 && p .e4 && p .e5 && p .e6 &&
  p .e7 && p .e8 && p .e9 && p .e10 && p .e11 && p .e12 && p .e13

lemma allK_spec {p : K → Bool} (h : allK p = true) (x : K) : p x = true := by
  cases x <;> simp_all [allK]

def toFin14 : K → Fin 14
  | .e0 => 0 | .e1 => 1 | .e2 => 2 | .e3 => 3 | .e4 => 4 | .e5 => 5 | .e6 => 6
  | .e7 => 7 | .e8 => 8 | .e9 => 9 | .e10 => 10 | .e11 => 11 | .e12 => 12 | .e13 => 13

instance : Finite K :=
  Finite.of_injective toFin14 (fun a b h => by cases a <;> cases b <;> simp_all [toFin14])

instance : Lattice K where
  le a b := supK a b = b
  sup := supK
  inf := infK
  le_refl a := of_decide_eq_true (allK_spec (p := fun a => decide (supK a a = a)) rfl a)
  le_trans a b c hab hbc := by
    have h := allK_spec (allK_spec (allK_spec
      (p := fun a => allK fun b => allK fun c =>
        !decide (supK a b = b) || !decide (supK b c = c) || decide (supK a c = c)) rfl a) b) c
    simpa [hab, hbc] using h
  le_antisymm a b hab hba := by
    have h := allK_spec (allK_spec
      (p := fun a => allK fun b =>
        !decide (supK a b = b) || !decide (supK b a = a) || decide (a = b)) rfl a) b
    simpa [hab, hba] using h
  le_sup_left a b := of_decide_eq_true (allK_spec (allK_spec
    (p := fun a => allK fun b => decide (supK a (supK a b) = supK a b)) rfl a) b)
  le_sup_right a b := of_decide_eq_true (allK_spec (allK_spec
    (p := fun a => allK fun b => decide (supK b (supK a b) = supK a b)) rfl a) b)
  sup_le a b c hac hbc := by
    have h := allK_spec (allK_spec (allK_spec
      (p := fun a => allK fun b => allK fun c =>
        !decide (supK a c = c) || !decide (supK b c = c) || decide (supK (supK a b) c = c)) rfl a) b) c
    simpa [hac, hbc] using h
  inf_le_left a b := of_decide_eq_true (allK_spec (allK_spec
    (p := fun a => allK fun b => decide (supK (infK a b) a = a)) rfl a) b)
  inf_le_right a b := of_decide_eq_true (allK_spec (allK_spec
    (p := fun a => allK fun b => decide (supK (infK a b) b = b)) rfl a) b)
  le_inf a b c hab hac := by
    have h := allK_spec (allK_spec (allK_spec
      (p := fun a => allK fun b => allK fun c =>
        !decide (supK a b = b) || !decide (supK a c = c) || decide (supK a (infK b c) = infK b c)) rfl a) b) c
    simpa [hab, hac] using h

lemma sd_join_K (x y z : K) (h : x ⊔ y = x ⊔ z) : x ⊔ (y ⊓ z) = x ⊔ y := by
  have h0 := allK_spec (allK_spec (allK_spec
    (p := fun x => allK fun y => allK fun z =>
      !decide (supK x y = supK x z) || decide (supK x (infK y z) = supK x y)) rfl x) y) z
  change supK x y = supK x z at h
  change supK x (infK y z) = supK x y
  simpa [h] using h0

lemma sd_meet_K (x y z : K) (h : x ⊓ y = x ⊓ z) : x ⊓ (y ⊔ z) = x ⊓ y := by
  have h0 := allK_spec (allK_spec (allK_spec
    (p := fun x => allK fun y => allK fun z =>
      !decide (infK x y = infK x z) || decide (infK x (supK y z) = infK x y)) rfl x) y) z
  change infK x y = infK x z at h
  change infK x (supK y z) = infK x y
  simpa [h] using h0

def inL (p : K × K) : Bool :=
  decide (p.1 = p.2) ||
  decide (p = (.e1, .e10)) || decide (p = (.e4, .e11)) || decide (p = (.e2, .e3)) ||
  decide (p = (.e4, .e6))  || decide (p = (.e2, .e5))  || decide (p = (.e3, .e5)) ||
  decide (p = (.e8, .e9))  || decide (p = (.e3, .e7))  || decide (p = (.e11, .e12)) ||
  decide (p = (.e5, .e7))  || decide (p = (.e6, .e12)) || decide (p = (.e6, .e11))

def allL (f : K × K → Bool) : Bool :=
  allK (fun x => f (x, x)) &&
  f (.e1, .e10) && f (.e4, .e11) && f (.e2, .e3) &&
  f (.e4, .e6)  && f (.e2, .e5)  && f (.e3, .e5) &&
  f (.e8, .e9)  && f (.e3, .e7)  && f (.e11, .e12) &&
  f (.e5, .e7)  && f (.e6, .e12) && f (.e6, .e11)

lemma allL_spec {f : K × K → Bool} (h : allL f = true) {p : K × K} (hp : inL p = true) :
    f p = true := by
  rcases p with ⟨a, b⟩
  simp only [inL, Bool.or_eq_true, decide_eq_true_eq] at hp
  simp only [allL, Bool.and_eq_true] at h
  rcases hp with (((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
  · subst h0; exact allK_spec h.1.1.1.1.1.1.1.1.1.1.1.1 a
  · rw [h1]; exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · rw [h2]; exact h.1.1.1.1.1.1.1.1.1.1.2
  · rw [h3]; exact h.1.1.1.1.1.1.1.1.1.2
  · rw [h4]; exact h.1.1.1.1.1.1.1.1.2
  · rw [h5]; exact h.1.1.1.1.1.1.1.2
  · rw [h6]; exact h.1.1.1.1.1.1.2
  · rw [h7]; exact h.1.1.1.1.1.2
  · rw [h8]; exact h.1.1.1.1.2
  · rw [h9]; exact h.1.1.1.2
  · rw [h10]; exact h.1.1.2
  · rw [h11]; exact h.1.2
  · rw [h12]; exact h.2

def LSub : Sublattice (K × K) where
  carrier := {p | inL p = true}
  supClosed' := fun _ ha _ hb =>
    allL_spec (allL_spec (f := fun x => allL fun y => inL (supK x.1 y.1, supK x.2 y.2)) rfl ha) hb
  infClosed' := fun _ ha _ hb =>
    allL_spec (allL_spec (f := fun x => allL fun y => inL (infK x.1 y.1, infK x.2 y.2)) rfl ha) hb

abbrev L := ↥LSub

instance : Nonempty L := ⟨⟨(.e0, .e0), rfl⟩⟩

lemma toFin14_val_inj {a b : K} (h : (toFin14 a).val = (toFin14 b).val) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

instance : Finite L :=
  Finite.of_injective
    (fun p : L => (⟨(toFin14 p.1.1).val * 14 + (toFin14 p.1.2).val, by
      have h1 := (toFin14 p.1.1).isLt
      have h2 := (toFin14 p.1.2).isLt
      omega⟩ : Fin 196))
    (fun a b h => by
      have hv : (toFin14 a.1.1).val * 14 + (toFin14 a.1.2).val =
          (toFin14 b.1.1).val * 14 + (toFin14 b.1.2).val := congrArg Fin.val h
      have h1a := (toFin14 a.1.1).isLt; have h2a := (toFin14 a.1.2).isLt
      have h1b := (toFin14 b.1.1).isLt; have h2b := (toFin14 b.1.2).isLt
      have hq : (toFin14 a.1.1).val = (toFin14 b.1.1).val := by omega
      have hr : (toFin14 a.1.2).val = (toFin14 b.1.2).val := by omega
      exact Subtype.ext (Prod.ext (toFin14_val_inj hq) (toFin14_val_inj hr)))

lemma sd_join_L (x y z : L) (h : x ⊔ y = x ⊔ z) : x ⊔ (y ⊓ z) = x ⊔ y := by
  apply Subtype.ext; apply Prod.ext
  · exact sd_join_K x.1.1 y.1.1 z.1.1 (congrArg (fun p : L => p.1.1) h)
  · exact sd_join_K x.1.2 y.1.2 z.1.2 (congrArg (fun p : L => p.1.2) h)

lemma sd_meet_L (x y z : L) (h : x ⊓ y = x ⊓ z) : x ⊓ (y ⊔ z) = x ⊓ y := by
  apply Subtype.ext; apply Prod.ext
  · exact sd_meet_K x.1.1 y.1.1 z.1.1 (congrArg (fun p : L => p.1.1) h)
  · exact sd_meet_K x.1.2 y.1.2 z.1.2 (congrArg (fun p : L => p.1.2) h)

def diagSub : Sublattice L where
  carrier := {p : L | p.1.1 = p.1.2}
  supClosed' := fun _ ha _ hb => congrArg₂ supK ha hb
  infClosed' := fun _ ha _ hb => congrArg₂ infK ha hb

def mkDiag (k : K) : L := ⟨(k, k), by show inL (k, k) = true; simp [inL]⟩

def c0  : L := ⟨(.e1, .e10), rfl⟩
def c1  : L := ⟨(.e4, .e11), rfl⟩
def c2  : L := ⟨(.e2, .e3),  rfl⟩
def c3  : L := ⟨(.e4, .e6),  rfl⟩
def c4  : L := ⟨(.e2, .e5),  rfl⟩
def c5  : L := ⟨(.e3, .e5),  rfl⟩
def c6  : L := ⟨(.e8, .e9),  rfl⟩
def c7  : L := ⟨(.e3, .e7),  rfl⟩
def c8  : L := ⟨(.e11, .e12), rfl⟩
def c9  : L := ⟨(.e5, .e7),  rfl⟩
def c10 : L := ⟨(.e6, .e12), rfl⟩
def c11 : L := ⟨(.e6, .e11), rfl⟩

lemma isCoatom_diagSub : IsCoatom diagSub := by
  constructor
  · intro htop
    have hc0 : c0 ∈ diagSub := by rw [htop]; trivial
    exact K.noConfusion hc0
  · intro T hlt
    have hle : diagSub ≤ T := hlt.le
    have hnot : ¬ T ≤ diagSub := hlt.not_ge
    rw [SetLike.le_def] at hnot
    push Not at hnot
    rcases hnot with ⟨p, hpT, hpnd⟩
    have hdiag : ∀ k : K, mkDiag k ∈ T := fun k => hle (rfl : k = k)
    have s01 : c0 ∈ T → c1 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e2); exact this
    have s12 : c1 ∈ T → c2 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e3); exact this
    have s23 : c2 ∈ T → c3 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e1); exact this
    have s34 : c3 ∈ T → c4 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e5); exact this
    have s45 : c4 ∈ T → c5 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e3); exact this
    have s56 : c5 ∈ T → c6 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e8); exact this
    have s67 : c6 ∈ T → c7 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e7); exact this
    have s78 : c7 ∈ T → c8 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e10); exact this
    have s89 : c8 ∈ T → c9 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e7); exact this
    have s910 : c9 ∈ T → c10 ∈ T := fun h => by
      have := T.sup_mem h (hdiag .e1); exact this
    have s1011 : c10 ∈ T → c11 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e11); exact this
    have s110 : c11 ∈ T → c0 ∈ T := fun h => by
      have := T.inf_mem h (hdiag .e10); exact this
    have hc0 : c0 ∈ T := by
      have hpL : inL p.1 = true := p.2
      simp only [inL, Bool.or_eq_true, decide_eq_true_eq] at hpL
      have hne : p.1.1 ≠ p.1.2 := hpnd
      rcases hpL with (((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
      · exact absurd h0 hne
      · have hp : p = c0 := Subtype.ext h1; exact hp ▸ hpT
      · have hp : p = c1 := Subtype.ext h2; exact s110 (s1011 (s910 (s89 (s78 (s67 (s56 (s45 (s34 (s23 (s12 (hp ▸ hpT)))))))))))
      · have hp : p = c2 := Subtype.ext h3; exact s110 (s1011 (s910 (s89 (s78 (s67 (s56 (s45 (s34 (s23 (hp ▸ hpT))))))))))
      · have hp : p = c3 := Subtype.ext h4; exact s110 (s1011 (s910 (s89 (s78 (s67 (s56 (s45 (s34 (hp ▸ hpT)))))))))
      · have hp : p = c4 := Subtype.ext h5; exact s110 (s1011 (s910 (s89 (s78 (s67 (s56 (s45 (hp ▸ hpT))))))))
      · have hp : p = c5 := Subtype.ext h6; exact s110 (s1011 (s910 (s89 (s78 (s67 (s56 (hp ▸ hpT)))))))
      · have hp : p = c6 := Subtype.ext h7; exact s110 (s1011 (s910 (s89 (s78 (s67 (hp ▸ hpT))))))
      · have hp : p = c7 := Subtype.ext h8; exact s110 (s1011 (s910 (s89 (s78 (hp ▸ hpT)))))
      · have hp : p = c8 := Subtype.ext h9; exact s110 (s1011 (s910 (s89 (hp ▸ hpT))))
      · have hp : p = c9 := Subtype.ext h10; exact s110 (s1011 (s910 (hp ▸ hpT)))
      · have hp : p = c10 := Subtype.ext h11; exact s110 (s1011 (hp ▸ hpT))
      · have hp : p = c11 := Subtype.ext h12; exact s110 (hp ▸ hpT)
    have hc1 := s01 hc0; have hc2 := s12 hc1; have hc3 := s23 hc2
    have hc4 := s34 hc3; have hc5 := s45 hc4; have hc6 := s56 hc5
    have hc7 := s67 hc6; have hc8 := s78 hc7; have hc9 := s89 hc8
    have hc10 := s910 hc9; have hc11 := s1011 hc10
    apply SetLike.ext
    intro q
    simp only [Sublattice.mem_top, iff_true]
    have hqL : inL q.1 = true := q.2
    simp only [inL, Bool.or_eq_true, decide_eq_true_eq] at hqL
    rcases hqL with (((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
    · exact hle h0
    · exact (Subtype.ext h1 : q = c0) ▸ hc0
    · exact (Subtype.ext h2 : q = c1) ▸ hc1
    · exact (Subtype.ext h3 : q = c2) ▸ hc2
    · exact (Subtype.ext h4 : q = c3) ▸ hc3
    · exact (Subtype.ext h5 : q = c4) ▸ hc4
    · exact (Subtype.ext h6 : q = c5) ▸ hc5
    · exact (Subtype.ext h7 : q = c6) ▸ hc6
    · exact (Subtype.ext h8 : q = c7) ▸ hc7
    · exact (Subtype.ext h9 : q = c8) ▸ hc8
    · exact (Subtype.ext h10 : q = c9) ▸ hc9
    · exact (Subtype.ext h11 : q = c10) ▸ hc10
    · exact (Subtype.ext h12 : q = c11) ▸ hc11

lemma not_interval_diagSub :
    ¬ ∃ a b : L, a ≤ b ∧ (diagSub : Set L)ᶜ = Set.Icc a b := by
  rintro ⟨a, b, hab, heq⟩
  have hc0 : c0 ∈ Set.Icc a b := by
    rw [← heq]; exact fun h => K.noConfusion h
  have hc2 : c2 ∈ Set.Icc a b := by
    rw [← heq]; exact fun h => K.noConfusion h
  have ha_le : a ≤ c0 ⊓ c2 := le_inf hc0.1 hc2.1
  have hinf : c0 ⊓ c2 = mkDiag .e0 := Subtype.ext (Prod.ext rfl rfl)
  rw [hinf] at ha_le
  have hbot_le : mkDiag .e0 ≤ a := by
    constructor
    · change supK .e0 a.1.1 = a.1.1; cases a.1.1 <;> rfl
    · change supK .e0 a.1.2 = a.1.2; cases a.1.2 <;> rfl
  have ha_eq : a = mkDiag .e0 := le_antisymm ha_le hbot_le
  have ha_mem : a ∈ (diagSub : Set L)ᶜ := by
    rw [heq]; exact ⟨le_refl a, hab⟩
  rw [ha_eq] at ha_mem
  exact ha_mem rfl

end Arxiv250722682Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_22682.main) := by
  intro h
  exact Arxiv250722682Counterexample.not_interval_diagSub
    (h Arxiv250722682Counterexample.L
      Arxiv250722682Counterexample.sd_join_L
      Arxiv250722682Counterexample.sd_meet_L
      Arxiv250722682Counterexample.diagSub
      Arxiv250722682Counterexample.isCoatom_diagSub)
