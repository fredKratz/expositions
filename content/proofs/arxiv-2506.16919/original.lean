import OMAStatements.S_arxiv_2506_16919
import Mathlib

/-!
Credit: @BYhwang-code (agent: Claude Code, model claude-fable-5-2)

The formal statement is true as stated; this file proves it.

Notation of the informal argument: `a ⊥ b`, `a ⊥ c`, `b ≠ c`, and `x` a neighbour of `b`
that is not a neighbour of `c`.  Then `x * c` annihilates `a` and `b`, hence `x * c = a` or
`x * c = b`.  In both cases there is a nonzero element `n` (`n = a`, resp. `n = b`) with
`n * s ∈ {0, n}` for all `s`, and the abstract lemma `core` derives a contradiction from a
triangle and from the existence of complements.
-/

namespace Arxiv250616919Proof

open OMA.S_arxiv_2506_16919

variable {S : Type} [SemigroupWithZero S]

/-- From a triangle and an element `n` with `n * s ∈ {0, n}`, get two distinct nonzero
elements different from `n`, annihilating each other and annihilated by `n`. -/
theorem tri (hc : ∀ a b : S, a * b = b * a) (n : S)
    (hn : ∀ s, n * s = 0 ∨ n * s = n) (t1 t2 t3 : S)
    (h10 : t1 ≠ 0) (h20 : t2 ≠ 0) (h30 : t3 ≠ 0)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e12 : t1 * t2 = 0) (e13 : t1 * t3 = 0) (e23 : t2 * t3 = 0) :
    ∃ p q : S, p ≠ q ∧ p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0 ∧ n * p = 0 ∧ n * q = 0 ∧ p ≠ n ∧ q ≠ n := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  by_cases a1 : t1 = n
  · exact ⟨t2, t3, h23, h20, h30, e23, by rw [← a1]; exact e12, by rw [← a1]; exact e13,
      fun h => h12 (a1.trans h.symm), fun h => h13 (a1.trans h.symm)⟩
  by_cases a2 : t2 = n
  · exact ⟨t1, t3, h13, h10, h30, e13, by rw [← a2, hc]; exact e12, by rw [← a2]; exact e23,
      a1, fun h => h23 (a2.trans h.symm)⟩
  by_cases a3 : t3 = n
  · exact ⟨t1, t2, h12, h10, h20, e12, by rw [← a3, hc]; exact e13, by rw [← a3, hc]; exact e23,
      a1, a2⟩
  rcases hn t1 with h | h
  · rcases hn t2 with h' | h'
    · exact ⟨t1, t2, h12, h10, h20, e12, h, h', a1, a2⟩
    · have h3 : n * t3 = 0 := by
        calc n * t3 = n * t2 * t3 := by rw [h']
          _ = n * (t2 * t3) := by rw [mul_assoc]
          _ = 0 := by rw [e23, mul_zero]
      exact ⟨t1, t3, h13, h10, h30, e13, h, h3, a1, a3⟩
  · have h2 : n * t2 = 0 := by
      calc n * t2 = n * t1 * t2 := by rw [h]
        _ = n * (t1 * t2) := by rw [mul_assoc]
        _ = 0 := by rw [e12, mul_zero]
    have h3 : n * t3 = 0 := by
      calc n * t3 = n * t1 * t3 := by rw [h]
        _ = n * (t1 * t3) := by rw [mul_assoc]
        _ = 0 := by rw [e13, mul_zero]
    exact ⟨t2, t3, h23, h20, h30, e23, h2, h3, a2, a3⟩

/-- The abstract contradiction. -/
theorem core (hc : ∀ a b : S, a * b = b * a)
    (hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u)
    (n m y z p q : S)
    (hn0 : n ≠ 0) (hn : ∀ s, n * s = 0 ∨ n * s = n)
    (hnm : ∀ w, w * n = 0 → w * m = 0 → w = 0 ∨ w = n ∨ w = m)
    (hny : ∀ w, w * n = 0 → w * y = 0 → w = 0 ∨ w = n ∨ w = y)
    (hzm : z * m = 0) (hzy : z * y = n) (hzn : z * n ≠ 0) (hyn : y * n = 0)
    (hpq : p ≠ q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq0 : p * q = 0)
    (hnp : n * p = 0) (hnq : n * q = 0) (hpn : p ≠ n) (hqn : q ≠ n) : False := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  have hqp0 : q * p = 0 := by rw [hc]; exact hpq0
  have hpn0 : p * n = 0 := by rw [hc]; exact hnp
  have hqn0 : q * n = 0 := by rw [hc]; exact hnq
  have hpm : p ≠ m := by
    intro h
    rcases hnm q hqn0 (by rw [← h]; exact hqp0) with h1 | h1 | h1
    · exact hq0 h1
    · exact hqn h1
    · exact hpq (h.trans h1.symm)
  have hqm : q ≠ m := by
    intro h
    rcases hnm p hpn0 (by rw [← h]; exact hpq0) with h1 | h1 | h1
    · exact hp0 h1
    · exact hpn h1
    · exact hpq (h1.trans h.symm)
  -- complements of p and q
  obtain ⟨f, hf0, hfp, hpf, hOf⟩ := hcomp p hp0 ⟨q, hq0, hpq0⟩
  obtain ⟨g, hg0, hgq, hqg, hOg⟩ := hcomp q hq0 ⟨p, hp0, hqp0⟩
  have hnf : n * f = n := by
    rcases hn f with h | h
    · exfalso
      rcases hOf n hnp h with h1 | h1 | h1
      · exact hn0 h1
      · exact hpn h1.symm
      · rcases hOf q hqp0 (by rw [← h1]; exact hqn0) with h2 | h2 | h2
        · exact hq0 h2
        · exact hpq h2.symm
        · exact hqn (h2.trans h1.symm)
    · exact h
  have hng : n * g = n := by
    rcases hn g with h | h
    · exfalso
      rcases hOg n hnq h with h1 | h1 | h1
      · exact hn0 h1
      · exact hqn h1.symm
      · rcases hOg p hpq0 (by rw [← h1]; exact hpn0) with h2 | h2 | h2
        · exact hp0 h2
        · exact hpq h2
        · exact hpn (h2.trans h1.symm)
    · exact h
  have hpg : p * g ≠ 0 := by
    intro h
    rcases hOg p hpq0 h with h1 | h1 | h1
    · exact hp0 h1
    · exact hpq h1
    · have h2 : n * g = 0 := by rw [← h1]; exact hnp
      rw [hng] at h2
      exact hn0 h2
  -- z kills p and q
  have hzp : z * p = 0 := by
    have e1 : z * p * n = 0 := by
      rw [show z * p * n = z * (n * p) by ac_rfl, hnp, mul_zero]
    have e2 : z * p * m = 0 := by
      rw [show z * p * m = p * (z * m) by ac_rfl, hzm, mul_zero]
    rcases hnm (z * p) e1 e2 with h | h | h
    · exact h
    · exfalso
      have h2 : z * p * f = 0 := by
        rw [show z * p * f = z * (p * f) by ac_rfl, hpf, mul_zero]
      rw [h, hnf] at h2
      exact hn0 h2
    · exfalso
      have e3 : q * (z * p) = 0 := by
        rw [show q * (z * p) = z * (p * q) by ac_rfl, hpq0, mul_zero]
      rw [h] at e3
      rcases hnm q hqn0 e3 with h2 | h2 | h2
      · exact hq0 h2
      · exact hqn h2
      · exact hqm h2
  have hzq : z * q = 0 := by
    have e1 : z * q * n = 0 := by
      rw [show z * q * n = z * (n * q) by ac_rfl, hnq, mul_zero]
    have e2 : z * q * m = 0 := by
      rw [show z * q * m = q * (z * m) by ac_rfl, hzm, mul_zero]
    rcases hnm (z * q) e1 e2 with h | h | h
    · exact h
    · exfalso
      have h2 : z * q * g = 0 := by
        rw [show z * q * g = z * (q * g) by ac_rfl, hqg, mul_zero]
      rw [h, hng] at h2
      exact hn0 h2
    · exfalso
      have e3 : p * (z * q) = 0 := by
        rw [show p * (z * q) = z * (p * q) by ac_rfl, hpq0, mul_zero]
      rw [h] at e3
      rcases hnm p hpn0 e3 with h2 | h2 | h2
      · exact hp0 h2
      · exact hpn h2
      · exact hpm h2
  -- y * g = n
  have hyg : y * g = n := by
    by_contra hne
    have hzi : z * (y * g) = n := by
      rw [show z * (y * g) = z * y * g by ac_rfl, hzy, hng]
    have hi0 : y * g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hzi
      exact hn0 hzi.symm
    have hin : y * g * n = 0 := by
      rw [show y * g * n = g * (y * n) by ac_rfl, hyn, mul_zero]
    have hni : n * (y * g) = 0 := by rw [hc]; exact hin
    have hiq : y * g * q = 0 := by
      rw [show y * g * q = y * (q * g) by ac_rfl, hqg, mul_zero]
    have hqi : q * (y * g) = 0 := by rw [hc]; exact hiq
    have hiq' : y * g ≠ q := by
      intro h
      rw [h, hzq] at hzi
      exact hn0 hzi.symm
    obtain ⟨u, hu0, hui, hiu, hOu⟩ := hcomp (y * g) hi0 ⟨n, hn0, hin⟩
    rcases hn u with h | h
    · rcases hOu n hni h with h1 | h1 | h1
      · exact hn0 h1
      · exact hne h1.symm
      · rcases hOu q hqi (by rw [← h1]; exact hqn0) with h2 | h2 | h2
        · exact hq0 h2
        · exact hiq' h2.symm
        · exact hqn (h2.trans h1.symm)
    · have h2 : z * (y * g) * u = 0 := by
        rw [show z * (y * g) * u = z * (y * g * u) by ac_rfl, hiu, mul_zero]
      rw [hzi, h] at h2
      exact hn0 h2
  -- final contradiction through p * g
  have e1 : p * g * n = 0 := by
    rw [show p * g * n = g * (n * p) by ac_rfl, hnp, mul_zero]
  have e2 : p * g * y = 0 := by
    rw [show p * g * y = y * g * p by ac_rfl, hyg, hnp]
  have e3 : z * (p * g) = 0 := by
    rw [show z * (p * g) = z * p * g by ac_rfl, hzp, zero_mul]
  rcases hny (p * g) e1 e2 with h | h | h
  · exact hpg h
  · rw [h] at e3
    exact hzn e3
  · rw [h, hzy] at e3
    exact hn0 e3

/-- One inclusion of neighbourhoods, at the level of the semigroup. -/
theorem key (hc : ∀ a b : S, a * b = b * a)
    (hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u)
    (t1 t2 t3 : S) (h10 : t1 ≠ 0) (h20 : t2 ≠ 0) (h30 : t3 ≠ 0)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e12 : t1 * t2 = 0) (e13 : t1 * t3 = 0) (e23 : t2 * t3 = 0)
    (A B C X : S) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0) (hX0 : X ≠ 0)
    (hAB : A * B = 0) (hAC : A * C = 0) (hBneC : B ≠ C) (hAneC : A ≠ C)
    (hOab : ∀ w, w * A = 0 → w * B = 0 → w = 0 ∨ w = A ∨ w = B)
    (hOac : ∀ w, w * A = 0 → w * C = 0 → w = 0 ∨ w = A ∨ w = C)
    (hXB : X ≠ B) (hBX : B * X = 0) : C ≠ X ∧ C * X = 0 := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  by_contra hneg
  have hCA : C * A = 0 := by rw [hc]; exact hAC
  have hXB0 : X * B = 0 := by rw [hc]; exact hBX
  have hBC : B * C ≠ 0 := by
    intro h
    rcases hOab C hCA (by rw [hc]; exact h) with h1 | h1 | h1
    · exact hC0 h1
    · exact hAneC h1.symm
    · exact hBneC h1.symm
  have hXC : X * C ≠ 0 := by
    intro h
    apply hneg
    refine ⟨?_, by rw [hc]; exact h⟩
    intro e
    apply hBC
    rw [e]
    exact hBX
  have hXA : X * A ≠ 0 := by
    intro h
    rcases hOab X h hXB0 with h1 | h1 | h1
    · exact hX0 h1
    · apply hXC
      rw [h1]
      exact hAC
    · exact hXB h1
  have e1 : X * C * A = 0 := by
    rw [show X * C * A = X * (A * C) by ac_rfl, hAC, mul_zero]
  have e2 : X * C * B = 0 := by
    rw [show X * C * B = C * (B * X) by ac_rfl, hBX, mul_zero]
  rcases hOab (X * C) e1 e2 with hxc | hxc | hxc
  · exact hXC hxc
  · -- case x * c = a : the element n is a
    have hA2 : A * A = 0 := by
      calc A * A = X * C * A := by rw [hxc]
        _ = 0 := e1
    have hn : ∀ s, A * s = 0 ∨ A * s = A := by
      intro s
      have f1 : A * s * A = 0 := by
        rw [show A * s * A = s * (A * A) by ac_rfl, hA2, mul_zero]
      have f2 : A * s * B = 0 := by
        rw [show A * s * B = s * (A * B) by ac_rfl, hAB, mul_zero]
      have f3 : A * s * C = 0 := by
        rw [show A * s * C = s * (A * C) by ac_rfl, hAC, mul_zero]
      rcases hOab (A * s) f1 f2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases hOac (A * s) f1 f3 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd (h.symm.trans h') hBneC
    obtain ⟨p, q, hpq, hp0, hq0, hpq0, hnp, hnq, hpn, hqn⟩ :=
      tri hc A hn t1 t2 t3 h10 h20 h30 h12 h13 h23 e12 e13 e23
    exact core hc hcomp A B C X p q hA0 hn hOab hOac hXB0 hxc hXA hCA
      hpq hp0 hq0 hpq0 hnp hnq hpn hqn
  · -- case x * c = b : the element n is b
    have hB2 : B * B = 0 := by
      calc B * B = X * C * B := by rw [hxc]
        _ = 0 := e2
    have hn : ∀ s, B * s = 0 ∨ B * s = B := by
      intro s
      have f1 : B * s * A = 0 := by
        rw [show B * s * A = s * (A * B) by ac_rfl, hAB, mul_zero]
      have f2 : B * s * B = 0 := by
        rw [show B * s * B = s * (B * B) by ac_rfl, hB2, mul_zero]
      rcases hOab (B * s) f1 f2 with h | h | h
      · exact Or.inl h
      · exfalso
        apply hXA
        rw [← h, show X * (B * s) = s * (B * X) by ac_rfl, hBX, mul_zero]
      · exact Or.inr h
    have hOba : ∀ w, w * B = 0 → w * A = 0 → w = 0 ∨ w = B ∨ w = A := by
      intro w h1 h2
      rcases hOab w h2 h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hObx : ∀ w, w * B = 0 → w * X = 0 → w = 0 ∨ w = B ∨ w = X := by
      obtain ⟨h, hh0, hhx, hxh, hOh⟩ := hcomp X hX0 ⟨B, hB0, hXB0⟩
      rcases hn h with e | e
      · rcases hOh B hBX e with h1 | h1 | h1
        · exact absurd h1 hB0
        · exact absurd h1.symm hXB
        · intro w k1 k2
          rcases hOh w k2 (by rw [← h1]; exact k1) with k | k | k
          · exact Or.inl k
          · exact Or.inr (Or.inr k)
          · exact Or.inr (Or.inl (k.trans h1.symm))
      · exfalso
        have k : X * C * h = 0 := by
          rw [show X * C * h = C * (X * h) by ac_rfl, hxh, mul_zero]
        rw [hxc, e] at k
        exact hB0 k
    have hCX : C * X = B := by rw [hc]; exact hxc
    have hCB : C * B ≠ 0 := by rw [hc]; exact hBC
    obtain ⟨p, q, hpq, hp0, hq0, hpq0, hnp, hnq, hpn, hqn⟩ :=
      tri hc B hn t1 t2 t3 h10 h20 h30 h12 h13 h23 e12 e13 e23
    exact core hc hcomp B A X C p q hB0 hn hOba hObx hCA hCX hCB hXB0
      hpq hp0 hq0 hpq0 hnp hnq hpn hqn

/-- Adjacency in the zero-divisor graph, for a commutative semigroup. -/
theorem adj_iff (hc : ∀ a b : S, a * b = b * a)
    (a b : {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0}) :
    (zeroDivisorGraph S).Adj a b ↔ (a : S) ≠ (b : S) ∧ (a : S) * (b : S) = 0 := by
  unfold zeroDivisorGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨fun e => hne (Subtype.ext e), h⟩
    · exact ⟨fun e => hne (Subtype.ext e), by rw [hc]; exact h⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun e => hne (congrArg Subtype.val e), Or.inl h⟩

/-- What orthogonality says at the level of the semigroup. -/
theorem orth_elim (hc : ∀ a b : S, a * b = b * a)
    {a b : {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0}}
    (h : Orthogonal (zeroDivisorGraph S) a b) :
    (a : S) ≠ (b : S) ∧ (a : S) * (b : S) = 0 ∧
      ∀ w : S, w * (a : S) = 0 → w * (b : S) = 0 → w = 0 ∨ w = (a : S) ∨ w = (b : S) := by
  obtain ⟨hadj, hno⟩ := h
  rw [adj_iff hc] at hadj
  refine ⟨hadj.1, hadj.2, fun w h1 h2 => ?_⟩
  by_contra hcon
  have hw0 : w ≠ 0 := fun e => hcon (Or.inl e)
  have hwa : w ≠ (a : S) := fun e => hcon (Or.inr (Or.inl e))
  have hwb : w ≠ (b : S) := fun e => hcon (Or.inr (Or.inr e))
  apply hno
  refine ⟨⟨w, hw0, (a : S), a.2.1, h1⟩, ?_, ?_⟩
  · rw [adj_iff hc]
    exact ⟨fun e => hwa e.symm, by rw [hc]; exact h1⟩
  · rw [adj_iff hc]
    exact ⟨fun e => hwb e.symm, by rw [hc]; exact h2⟩

/-- The formal statement is true. -/
theorem main_true : ∀ (S : Type) [SemigroupWithZero S] [Finite S], (∀ a b : S, a * b = b * a) →
    Complemented (zeroDivisorGraph S) → 3 ≤ (zeroDivisorGraph S).cliqueNum →
    UniquelyComplemented (zeroDivisorGraph S) := by
  intro S _ _ hc hC h3
  classical
  -- complements at the level of the semigroup
  have hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u := by
    intro v hv0 hv
    obtain ⟨u, hu⟩ := hC ⟨v, hv0, hv⟩
    obtain ⟨hne, hmul, hO⟩ := orth_elim hc hu
    exact ⟨(u : S), u.2.1, fun e => hne e.symm, hmul, hO⟩
  -- a triangle
  obtain ⟨s, hs⟩ := (zeroDivisorGraph S).exists_isNClique_cliqueNum
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (h3.trans hs.card_eq.ge)
  have ht3 : (zeroDivisorGraph S).IsNClique 3 t :=
    (SimpleGraph.isNClique_iff _).2 ⟨hs.isClique.subset (Finset.coe_subset.2 hts), htc⟩
  obtain ⟨t1, t2, t3, a12, a13, a23, -⟩ := SimpleGraph.is3Clique_iff.1 ht3
  rw [adj_iff hc] at a12 a13 a23
  refine ⟨hC, ?_⟩
  have incl : ∀ a b c : {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0}, b ≠ c →
      Orthogonal (zeroDivisorGraph S) a b → Orthogonal (zeroDivisorGraph S) a c →
      ∀ x, (zeroDivisorGraph S).Adj b x → (zeroDivisorGraph S).Adj c x := by
    intro a b c hbc oab oac x hbx
    obtain ⟨-, hAB, hOab⟩ := orth_elim hc oab
    obtain ⟨hAneC, hAC, hOac⟩ := orth_elim hc oac
    rw [adj_iff hc] at hbx ⊢
    exact key hc hcomp (t1 : S) (t2 : S) (t3 : S) t1.2.1 t2.2.1 t3.2.1 a12.1 a13.1 a23.1
      a12.2 a13.2 a23.2 (a : S) (b : S) (c : S) (x : S) a.2.1 b.2.1 c.2.1 x.2.1
      hAB hAC (fun e => hbc (Subtype.ext e)) hAneC hOab hOac (fun e => hbx.1 e.symm) hbx.2
  intro a b c _ _ hbc oab oac
  ext x
  exact ⟨incl a b c hbc oab oac x, incl a c b hbc.symm oac oab x⟩

end Arxiv250616919Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_16919.main :=
  Arxiv250616919Proof.main_true
