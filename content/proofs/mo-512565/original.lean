/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Orion (upstream commit ddac9c9d7cf77bd402f833377e220c1a02c1900b).
Proof from @shubhamphal (PR #186173, commit d8fd71189362a3f455064fb9f5e40fd4d6619317).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d8fd71189362a3f455064fb9f5e40fd4d6619317/proofs/mo-512565.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_512565
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Mathoverflow512565

open Filter

/-- A group `G` satisfies a set of group laws `laws` if every word in `laws` evaluates to `1`
under every assignment of its variables in `G`. -/
def Satisfies (laws : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ laws, ∀ values : ℕ → G, FreeGroup.lift values w = 1

/-- A group `G` is universal up to size `n` in the variety defined by `laws` if `G` satisfies
`laws` and embeds every finite group satisfying `laws` of cardinality at most `n`. -/
def UniversalUpTo (laws : Set (FreeGroup ℕ)) (n : ℕ) (G : Type) [Group G] : Prop :=
  Satisfies laws G ∧
    ∀ (H : Type) [Group H] [Finite H], Satisfies laws H → Nat.card H ≤ n →
      ∃ f : H →* G, Function.Injective f

/-- The set of cardinalities of finite groups that are universal up to size `n` in the variety
defined by `laws`. -/
def admissibleSizes (laws : Set (FreeGroup ℕ)) (n : ℕ) : Set ℕ :=
  {k | ∃ (G : Type) (group : Group G),
    Finite G ∧ Nat.card G = k ∧ @UniversalUpTo laws n G group}

/-! ### Section 1: The four-element ring `F4` and co-induced exterior groups `Om m` -/

private structure F4 where
  a : ZMod 2
  b : ZMod 2

private lemma F4.ext {x y : F4} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h]
    _ = 0 := zero_mul x

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private instance : CommRing F4 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := x
  sub x y := ⟨x.a + y.a, x.b + y.b⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  mul x y := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
  add_assoc _ _ _ := F4.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := F4.ext (zero_add _) (zero_add _)
  add_zero _ := F4.ext (add_zero _) (add_zero _)
  add_comm _ _ := F4.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := F4.ext (zmod2_add_self _) (zmod2_add_self _)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := F4.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := F4.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := F4.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := F4.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' k x := F4.ext ((SubNegMonoid.zsmul_neg' k x.a).trans (zmod2_neg _))
    ((SubNegMonoid.zsmul_neg' k x.b).trans (zmod2_neg _))
  natCast_zero := F4.ext Nat.cast_zero rfl
  natCast_succ _ := F4.ext (Nat.cast_succ _) (add_zero 0).symm
  intCast_ofNat _ := F4.ext (Int.cast_natCast _) rfl
  intCast_negSucc n := F4.ext ((Int.cast_negSucc n).trans (zmod2_neg _)) rfl
  mul_assoc x y z := F4.ext
    (by change (x.a * y.a + x.b * y.b) * z.a + (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.a + y.b * z.b) + x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
    (by change (x.a * y.a + x.b * y.b) * z.b + (x.a * y.b + x.b * y.a + x.b * y.b) * z.a +
          (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.b + y.b * z.a + y.b * z.b) + x.b * (y.a * z.a + y.b * z.b) +
          x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  one_mul x := F4.ext (by change 1 * x.a + 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a + 0 * x.b = x.b; ring)
  mul_one x := F4.ext (by change x.a * 1 + x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 + x.b * 0 = x.b; ring)
  zero_mul x := F4.ext (by change 0 * x.a + 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a + 0 * x.b = 0; ring)
  mul_zero x := F4.ext (by change x.a * 0 + x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 + x.b * 0 = 0; ring)
  left_distrib x y z := F4.ext
    (by change x.a * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.a + x.b * y.b) + (x.a * z.a + x.b * z.b); ring)
    (by change x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.b + x.b * y.a + x.b * y.b) + (x.a * z.b + x.b * z.a + x.b * z.b); ring)
  right_distrib x y z := F4.ext
    (by change (x.a + y.a) * z.a + (x.b + y.b) * z.b =
          (x.a * z.a + x.b * z.b) + (y.a * z.a + y.b * z.b); ring)
    (by change (x.a + y.a) * z.b + (x.b + y.b) * z.a + (x.b + y.b) * z.b =
          (x.a * z.b + x.b * z.a + x.b * z.b) + (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  mul_comm x y := F4.ext
    (by change x.a * y.a + x.b * y.b = y.a * x.a + y.b * x.b; ring)
    (by change x.a * y.b + x.b * y.a + x.b * y.b = y.a * x.b + y.b * x.a + y.b * x.b; ring)

private lemma f4_add_self (x : F4) : x + x = 0 :=
  F4.ext (by change x.a + x.a = 0; exact zmod2_add_self x.a)
    (by change x.b + x.b = 0; exact zmod2_add_self x.b)

private def f4Equiv : F4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) f4Equiv.symm

private lemma card_f4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr f4Equiv, Fintype.card_prod, ZMod.card]

private def f4OmPow (s : ZMod 3) : F4 :=
  if s.val = 0 then ⟨1, 0⟩ else if s.val = 1 then ⟨0, 1⟩ else ⟨1, 1⟩

private lemma f4OmPow_zero : f4OmPow 0 = 1 := rfl

private lemma f4OmPow_add (s t : ZMod 3) : f4OmPow (s + t) = f4OmPow s * f4OmPow t := by
  have hf0 : f4OmPow 0 = ⟨1, 0⟩ := rfl
  have hf1 : f4OmPow 1 = ⟨0, 1⟩ := rfl
  have hf2 : f4OmPow 2 = ⟨1, 1⟩ := rfl
  have hmul : ∀ a1 b1 a2 b2 : ZMod 2,
      (⟨a1, b1⟩ : F4) * ⟨a2, b2⟩ = ⟨a1 * a2 + b1 * b2, a1 * b2 + b1 * a2 + b1 * b2⟩ :=
    fun _ _ _ _ => rfl
  have hcheck : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hcheck s with rfl | rfl | rfl <;> rcases hcheck t with rfl | rfl | rfl <;>
    (try rw [show (0 : ZMod 3) + 0 = 0 from rfl]) <;>
    (try rw [show (0 : ZMod 3) + 1 = 1 from rfl]) <;>
    (try rw [show (0 : ZMod 3) + 2 = 2 from rfl]) <;>
    (try rw [show (1 : ZMod 3) + 0 = 1 from rfl]) <;>
    (try rw [show (1 : ZMod 3) + 1 = 2 from rfl]) <;>
    (try rw [show (1 : ZMod 3) + 2 = 0 from rfl]) <;>
    (try rw [show (2 : ZMod 3) + 0 = 2 from rfl]) <;>
    (try rw [show (2 : ZMod 3) + 1 = 0 from rfl]) <;>
    (try rw [show (2 : ZMod 3) + 2 = 1 from rfl]) <;>
    simp only [hf0, hf1, hf2, hmul] <;>
    exact F4.ext rfl rfl

private lemma f4_witness_ne_zero : (1 + f4OmPow (-1)) * (1 + f4OmPow (-1)) ≠ 0 := by
  have h2 : f4OmPow (-1) = ⟨1, 1⟩ := by
    have : (-1 : ZMod 3).val = 2 := rfl
    simp [f4OmPow, this]
  have h1 : (1 : F4) + ⟨1, 1⟩ = ⟨0, 1⟩ :=
    F4.ext (by change (1 : ZMod 2) + 1 = 0; exact zmod2_add_self 1)
      (by change (0 : ZMod 2) + 1 = 1; exact zero_add 1)
  have hm : (⟨0, 1⟩ : F4) * ⟨0, 1⟩ = ⟨1, 1⟩ :=
    F4.ext (by change (0 : ZMod 2) * 0 + 1 * 1 = 1; norm_num)
      (by change (0 : ZMod 2) * 1 + 1 * 0 + 1 * 1 = 1; norm_num)
  rw [h2, h1, hm]
  intro h
  exact one_ne_zero (congr_arg F4.b h)

private abbrev Evens (m : ℕ) : Type := {U : Finset (Fin (2 * m)) // Even U.card}

private abbrev Pairs (m : ℕ) : Type := {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}

private noncomputable def evensComp {m : ℕ} (U : Evens m) : Evens m :=
  ⟨U.1ᶜ, by
    have hsum : U.1.card + U.1ᶜ.card = 2 * m := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    rcases U.2 with ⟨c, hc⟩
    refine ⟨m - c, ?_⟩
    omega⟩

private lemma evensComp_evensComp {m : ℕ} (U : Evens m) : evensComp (evensComp U) = U := by
  apply Subtype.ext
  exact compl_compl U.1

private lemma evensComp_card_lt_iff {m : ℕ} (hm : Odd m) (U : Evens m) :
    (evensComp U).1.card < m ↔ ¬ U.1.card < m := by
  have hsum : U.1.card + (evensComp U).1.card = 2 * m := by
    change U.1.card + U.1ᶜ.card = 2 * m
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases hm with ⟨a, ha⟩
  rcases U.2 with ⟨b, hb⟩
  omega

private def finsetMask {k : ℕ} (U : Finset (Fin k)) : ℕ :=
  ∑ i ∈ U, 2 ^ i.1

private lemma sum_two_pow_lt {k : ℕ} (U : Finset (Fin k)) (n : ℕ)
    (h : ∀ i ∈ U, i.1 < n) : ∑ i ∈ U, 2 ^ i.1 < 2 ^ n := by
  have hsub : U.image Fin.val ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (h i hi)
  have himg : ∑ i ∈ U, 2 ^ i.1 = ∑ x ∈ U.image Fin.val, 2 ^ x := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Fin.ext hij
  rw [himg]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) ?_
  clear hsub himg h
  induction n with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

private lemma finsetMask_injective {k : ℕ} : Function.Injective (@finsetMask k) := by
  classical
  intro U V hUV
  by_contra hne
  have hsd : (symmDiff U V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  let top := (symmDiff U V).max' hsd
  have htop : top ∈ symmDiff U V := Finset.max'_mem _ hsd
  have heq_above : ∀ j : Fin k, top < j → (j ∈ U ↔ j ∈ V) := by
    intro j hj
    by_contra hiff
    have hjm : j ∈ symmDiff U V := by
      rw [Finset.mem_symmDiff]
      tauto
    exact not_lt_of_ge (Finset.le_max' _ j hjm) hj
  have hsplit : ∀ W : Finset (Fin k),
      finsetMask W = (∑ j ∈ W with j < top, 2 ^ j.1) +
        (if top ∈ W then 2 ^ top.1 else 0) + (∑ j ∈ W with top < j, 2 ^ j.1) := by
    intro W
    unfold finsetMask
    have h1 : (∑ j ∈ W, 2 ^ j.1) =
        (∑ j ∈ W with j ≤ top, 2 ^ j.1) + (∑ j ∈ W with ¬ j ≤ top, 2 ^ j.1) :=
      (Finset.sum_filter_add_sum_filter_not W (fun j => j ≤ top) _).symm
    have h2 : (∑ j ∈ W with j ≤ top, 2 ^ j.1) =
        (∑ j ∈ W with j < top, 2 ^ j.1) + (if top ∈ W then 2 ^ top.1 else 0) := by
      have h3 := (Finset.sum_filter_add_sum_filter_not
        ({j ∈ W | j ≤ top}) (fun j => j < top) (fun j => 2 ^ j.1)).symm
      rw [Finset.filter_filter, Finset.filter_filter] at h3
      have hl : ({j ∈ W | j ≤ top ∧ j < top}) = ({j ∈ W | j < top}) := by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1, h.2.2⟩,
          fun h => ⟨h.1, le_of_lt h.2, h.2⟩⟩
      have hr : (∑ j ∈ W with j ≤ top ∧ ¬ j < top, 2 ^ j.1) =
          if top ∈ W then 2 ^ top.1 else 0 := by
        split_ifs with ht
        · have hs : ({j ∈ W | j ≤ top ∧ ¬ j < top}) = {top} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => le_antisymm h.2.1 (not_lt.mp h.2.2),
              fun h => h.symm ▸ ⟨ht, le_rfl, lt_irrefl _⟩⟩
          rw [hs, Finset.sum_singleton]
        · have hs : ({j ∈ W | j ≤ top ∧ ¬ j < top}) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hjW, hle, hnl⟩
            exact ht (le_antisymm hle (not_lt.mp hnl) ▸ hjW)
          rw [hs, Finset.sum_empty]
      rw [hl, hr] at h3
      exact h3
    have h4 : ({j ∈ W | ¬ j ≤ top}) = ({j ∈ W | top < j}) := by
      ext j; simp only [Finset.mem_filter, not_le]
    rw [h1, h2, h4]
  have habove : ({j ∈ U | top < j}) = ({j ∈ V | top < j}) := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(heq_above j h.2).mp h.1, h.2⟩,
      fun h => ⟨(heq_above j h.2).mpr h.1, h.2⟩⟩
  have hltU : (∑ j ∈ U with j < top, 2 ^ j.1) < 2 ^ top.1 :=
    sum_two_pow_lt _ top.1 (fun j hj => (Finset.mem_filter.mp hj).2)
  have hltV : (∑ j ∈ V with j < top, 2 ^ j.1) < 2 ^ top.1 :=
    sum_two_pow_lt _ top.1 (fun j hj => (Finset.mem_filter.mp hj).2)
  rw [hsplit U, hsplit V, habove] at hUV
  rcases Finset.mem_symmDiff.mp htop with ⟨htU, htV⟩ | ⟨htV, htU⟩ <;>
    simp only [htU, htV, ↓reduceIte] at hUV <;> omega

private noncomputable def betaForm {m : ℕ} (f1 f2 : Evens m → F4) : F4 :=
  ∑ U : Evens m, if U.1.card < m then f1 U * f2 (evensComp U) else 0

private lemma betaForm_add_left {m : ℕ} (f1 f2 g : Evens m → F4) :
    betaForm (f1 + f2) g = betaForm f1 g + betaForm f2 g := by
  unfold betaForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs
  · exact add_mul (f1 U) (f2 U) (g (evensComp U))
  · exact (zero_add 0).symm

private lemma betaForm_add_right {m : ℕ} (f g1 g2 : Evens m → F4) :
    betaForm f (g1 + g2) = betaForm f g1 + betaForm f g2 := by
  unfold betaForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs
  · exact mul_add (f U) (g1 (evensComp U)) (g2 (evensComp U))
  · exact (zero_add 0).symm

private lemma betaForm_zero_left {m : ℕ} (g : Evens m → F4) : betaForm 0 g = 0 := by
  unfold betaForm; simp

private lemma betaForm_zero_right {m : ℕ} (f : Evens m → F4) : betaForm f 0 = 0 := by
  unfold betaForm; simp

private lemma betaForm_symm {m : ℕ} (hm : Odd m) (f1 f2 : Evens m → F4) :
    betaForm f1 f2 + betaForm f2 f1 = ∑ U : Evens m, f1 U * f2 (evensComp U) := by
  have hswap : betaForm f2 f1 =
      ∑ U : Evens m, if ¬ U.1.card < m then f1 U * f2 (evensComp U) else 0 := by
    unfold betaForm
    refine Fintype.sum_equiv
      { toFun := evensComp, invFun := evensComp,
        left_inv := evensComp_evensComp, right_inv := evensComp_evensComp }
      _ _ fun U => ?_
    change (if U.1.card < m then f2 U * f1 (evensComp U) else 0) =
      if ¬ (evensComp U).1.card < m then f1 (evensComp U) * f2 (evensComp (evensComp U)) else 0
    rw [evensComp_evensComp]
    by_cases hlt : U.1.card < m
    · have h2 : ¬ (evensComp U).1.card < m := (evensComp_card_lt_iff hm U).not.mpr (not_not.mpr hlt)
      simp only [hlt, h2, not_false_eq_true, ↓reduceIte, mul_comm]
    · have h2 : (evensComp U).1.card < m := (evensComp_card_lt_iff hm U).mpr hlt
      simp only [hlt, h2, not_true_eq_false, ↓reduceIte]
  rw [hswap]
  unfold betaForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h : U.1.card < m <;> simp [h]

private structure Mm (m : ℕ) where
  f : Evens m → F4
  z : F4

private lemma Mm.ext {m : ℕ} {x y : Mm m} (hf : x.f = y.f) (hz : x.z = y.z) : x = y := by
  cases x; cases y; cases hf; cases hz; rfl

private lemma evens_f_add_self {m : ℕ} (f : Evens m → F4) : f + f = 0 := by
  funext U; exact f4_add_self (f U)

private noncomputable instance (m : ℕ) : Group (Mm m) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.f + y.f, x.z + y.z + betaForm x.f y.f⟩
  inv x := ⟨x.f, x.z + betaForm x.f x.f⟩
  mul_assoc x y w := Mm.ext (add_assoc x.f y.f w.f) (by
    change (x.z + y.z + betaForm x.f y.f) + w.z + betaForm (x.f + y.f) w.f =
      x.z + (y.z + w.z + betaForm y.f w.f) + betaForm x.f (y.f + w.f)
    rw [betaForm_add_left, betaForm_add_right]; ring)
  one_mul x := Mm.ext (zero_add x.f) (by
    change 0 + x.z + betaForm 0 x.f = x.z
    rw [betaForm_zero_left, zero_add, add_zero])
  mul_one x := Mm.ext (add_zero x.f) (by
    change x.z + 0 + betaForm x.f 0 = x.z
    rw [betaForm_zero_right, add_zero, add_zero])
  inv_mul_cancel x := Mm.ext (evens_f_add_self x.f) (by
    change (x.z + betaForm x.f x.f) + x.z + betaForm x.f x.f = 0
    have : (x.z + betaForm x.f x.f) + x.z + betaForm x.f x.f =
        (x.z + x.z) + (betaForm x.f x.f + betaForm x.f x.f) := by ring
    rw [this, f4_add_self, f4_add_self, add_zero])

private lemma mm_one_f {m : ℕ} : (1 : Mm m).f = 0 := rfl
private lemma mm_one_z {m : ℕ} : (1 : Mm m).z = 0 := rfl
private lemma mm_mul_f {m : ℕ} (x y : Mm m) : (x * y).f = x.f + y.f := rfl
private lemma mm_mul_z {m : ℕ} (x y : Mm m) : (x * y).z = x.z + y.z + betaForm x.f y.f := rfl
private lemma mm_inv_f {m : ℕ} (x : Mm m) : x⁻¹.f = x.f := rfl
private lemma mm_inv_z {m : ℕ} (x : Mm m) : x⁻¹.z = x.z + betaForm x.f x.f := rfl

private lemma mm_comm_eq {m : ℕ} (hm : Odd m) (x y : Mm m) :
    x⁻¹ * y⁻¹ * x * y = ⟨0, ∑ U : Evens m, x.f U * y.f (evensComp U)⟩ := by
  refine Mm.ext ?_ ?_
  · change x.f + y.f + x.f + y.f = 0
    have : x.f + y.f + x.f + y.f = (x.f + x.f) + (y.f + y.f) := by abel
    rw [this, evens_f_add_self, evens_f_add_self, add_zero]
  · simp only [mm_mul_z, mm_mul_f, mm_inv_z, mm_inv_f, betaForm_add_left]
    have hlin :
        x.z + betaForm x.f x.f + (y.z + betaForm y.f y.f) + betaForm x.f y.f + x.z +
          (betaForm x.f x.f + betaForm y.f x.f) + y.z +
          (betaForm x.f y.f + betaForm y.f y.f + betaForm x.f y.f) =
        (x.z + x.z) + (y.z + y.z) + (betaForm x.f x.f + betaForm x.f x.f) +
          (betaForm y.f y.f + betaForm y.f y.f) + (betaForm x.f y.f + betaForm x.f y.f) +
          (betaForm x.f y.f + betaForm y.f x.f) := by ring
    rw [hlin, f4_add_self x.z, f4_add_self y.z, f4_add_self (betaForm x.f x.f),
      f4_add_self (betaForm y.f y.f), f4_add_self (betaForm x.f y.f),
      betaForm_symm hm x.f y.f]
    simp

private lemma mm_central_of_f_zero {m : ℕ} (x y : Mm m) (hx : x.f = 0) :
    y * x = x * y := by
  refine Mm.ext (add_comm y.f x.f) ?_
  simp only [mm_mul_z, hx, betaForm_zero_left, betaForm_zero_right, add_zero]
  exact add_comm y.z x.z

private lemma mm_pow_four {m : ℕ} (x : Mm m) : x ^ 4 = 1 := by
  have hsq : x * x = ⟨0, betaForm x.f x.f⟩ := by
    refine Mm.ext (evens_f_add_self x.f) ?_
    change x.z + x.z + betaForm x.f x.f = betaForm x.f x.f
    rw [f4_add_self, zero_add]
  have h4 : x ^ 4 = (x * x) * (x * x) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [h4, hsq]
  refine Mm.ext (zero_add 0) ?_
  change betaForm x.f x.f + betaForm x.f x.f + betaForm 0 0 = 0
  rw [f4_add_self, betaForm_zero_left, add_zero]

private def mmEquiv (m : ℕ) : Mm m ≃ (Evens m → F4) × F4 where
  toFun x := (x.f, x.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (m : ℕ) : Fintype (Mm m) :=
  Fintype.ofEquiv _ (mmEquiv m).symm

private lemma card_mm (m : ℕ) :
    Fintype.card (Mm m) = 2 ^ (2 * Fintype.card (Evens m) + 2) := by
  rw [Fintype.card_congr (mmEquiv m), Fintype.card_prod, Fintype.card_fun, card_f4]
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_mul, ← pow_add]

private def pairSet {m : ℕ} (p : Pairs m) : Finset (Fin (2 * m)) := {p.1.1, p.1.2}

private lemma card_pairSet {m : ℕ} (p : Pairs m) : (pairSet p).card = 2 :=
  Finset.card_pair (ne_of_lt p.2)

private lemma even_sdiff_pairSet {m : ℕ} (V : Evens m) (p : Pairs m)
    (hp : pairSet p ⊆ V.1) : Even (V.1 \ pairSet p).card := by
  have hc : (V.1 \ pairSet p).card = V.1.card - 2 := by
    rw [Finset.card_sdiff_of_subset hp, card_pairSet]
  have hle : 2 ≤ V.1.card := by
    have := Finset.card_le_card hp
    rwa [card_pairSet] at this
  rcases V.2 with ⟨a, ha⟩
  refine ⟨a - 1, ?_⟩
  omega

private lemma even_union_pairSet_compl {m : ℕ} (U : Evens m) (p : Pairs m)
    (hd : Disjoint U.1 (pairSet p)) : Even (U.1 ∪ pairSet p)ᶜ.card := by
  have h1 : (U.1 ∪ pairSet p).card = U.1.card + 2 := by
    rw [Finset.card_union_of_disjoint hd, card_pairSet]
  have h2 : (U.1 ∪ pairSet p).card + (U.1 ∪ pairSet p)ᶜ.card = 2 * m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases U.2 with ⟨a, ha⟩
  refine ⟨m - a - 1, ?_⟩
  omega

private noncomputable def dPair {m : ℕ} (p : Pairs m) (f : Evens m → F4) : Evens m → F4 :=
  fun V => if h : pairSet p ⊆ V.1 then f ⟨V.1 \ pairSet p, even_sdiff_pairSet V p h⟩ else 0

private lemma dPair_add {m : ℕ} (p : Pairs m) (f1 f2 : Evens m → F4) :
    dPair p (f1 + f2) = dPair p f1 + dPair p f2 := by
  funext V; unfold dPair; simp only [Pi.add_apply]; split_ifs <;> [rfl; exact (add_zero 0).symm]

private lemma dPair_dPair_self {m : ℕ} (p : Pairs m) (f : Evens m → F4) :
    dPair p (dPair p f) = 0 := by
  funext V
  unfold dPair
  split_ifs with h1 h2
  · exfalso
    have hm1 : p.1.1 ∈ pairSet p := Finset.mem_insert_self _ _
    exact (Finset.mem_sdiff.mp (h2 hm1)).2 hm1
  · rfl
  · rfl

private lemma dPair_comm {m : ℕ} (p1 p2 : Pairs m) (f : Evens m → F4) :
    dPair p1 (dPair p2 f) = dPair p2 (dPair p1 f) := by
  funext V
  by_cases hdisj : Disjoint (pairSet p1) (pairSet p2)
  · unfold dPair
    by_cases h1 : pairSet p1 ⊆ V.1 <;> by_cases h2 : pairSet p2 ⊆ V.1
    · have h21 : pairSet p2 ⊆ V.1 \ pairSet p1 :=
        Finset.subset_sdiff.mpr ⟨h2, hdisj.symm⟩
      have h12 : pairSet p1 ⊆ V.1 \ pairSet p2 :=
        Finset.subset_sdiff.mpr ⟨h1, hdisj⟩
      simp only [h1, h2, h21, h12, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact sdiff_sdiff_comm
    · have h21 : ¬ pairSet p2 ⊆ V.1 \ pairSet p1 := fun h =>
        h2 (h.trans Finset.sdiff_subset)
      simp [h1, h2, h21]
    · have h12 : ¬ pairSet p1 ⊆ V.1 \ pairSet p2 := fun h =>
        h1 (h.trans Finset.sdiff_subset)
      simp [h1, h2, h12]
    · simp [h1, h2]
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨i, hi1, hi2⟩
    unfold dPair
    have h21 : ∀ h1 : pairSet p1 ⊆ V.1, ¬ pairSet p2 ⊆ V.1 \ pairSet p1 :=
      fun _ h => (Finset.mem_sdiff.mp (h hi2)).2 hi1
    have h12 : ∀ h2 : pairSet p2 ⊆ V.1, ¬ pairSet p1 ⊆ V.1 \ pairSet p2 :=
      fun _ h => (Finset.mem_sdiff.mp (h hi1)).2 hi2
    by_cases h1 : pairSet p1 ⊆ V.1 <;> by_cases h2 : pairSet p2 ⊆ V.1 <;>
      simp [h1, h2, h21, h12]

private noncomputable def gammaPair {m : ℕ} (p : Pairs m) (f : Evens m → F4) : F4 :=
  ∑ U : Evens m,
    if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m ∧
        finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ then
      f U * f ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩
    else 0

private lemma sum_pair_involution_f4 {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (τ : (x : α) → P x → α) (key : α → ℕ)
    (hkey : Function.Injective key)
    (hP : ∀ x (hx : P x), P (τ x hx))
    (hinv : ∀ x (hx : P x), τ (τ x hx) (hP x hx) = x)
    (hne : ∀ x (hx : P x), τ x hx ≠ x)
    (g1 g2 : α → F4) :
    (∑ x : α, if h : P x then
        if key x < key (τ x h) then g1 x * g2 (τ x h) + g2 x * g1 (τ x h) else 0
      else 0) =
      ∑ x : α, if h : P x then g1 x * g2 (τ x h) else 0 := by
  have hpart :
      (∑ x : α, if h : P x then g1 x * g2 (τ x h) else 0) =
        (∑ x : α, if h : P x then
          (if key x < key (τ x h) then g1 x * g2 (τ x h) else 0) else 0) +
        (∑ x : α, if h : P x then
          (if key (τ x h) < key x then g1 x * g2 (τ x h) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x
    · have hkn : key x ≠ key (τ x hx) := fun he => hne x hx (hkey he.symm)
      rcases lt_or_gt_of_ne hkn with hlt | hgt
      · have hnl : ¬ key (τ x hx) < key x := not_lt_of_gt hlt
        simp only [hx, hlt, hnl, ↓reduceDIte, ↓reduceIte, add_zero]
      · have hnl : ¬ key x < key (τ x hx) := not_lt_of_gt hgt
        simp only [hx, hgt, hnl, ↓reduceDIte, ↓reduceIte, zero_add]
    · simp only [hx, ↓reduceDIte, add_zero]
  have hflip :
      (∑ x : α, if h : P x then
          (if key (τ x h) < key x then g1 x * g2 (τ x h) else 0) else 0) =
        (∑ x : α, if h : P x then
          (if key x < key (τ x h) then g2 x * g1 (τ x h) else 0) else 0) := by
    let e : α ≃ α :=
      { toFun := fun x => if hx : P x then τ x hx else x
        invFun := fun x => if hx : P x then τ x hx else x
        left_inv := fun x => by
          by_cases hx : P x
          · simp only [hx, ↓reduceDIte, hP x hx, hinv x hx]
          · simp [hx]
        right_inv := fun x => by
          by_cases hx : P x
          · simp only [hx, ↓reduceDIte, hP x hx, hinv x hx]
          · simp [hx] }
    refine Fintype.sum_equiv e _ _ fun x => ?_
    by_cases hx : P x
    · have hex : e x = τ x hx := dif_pos hx
      have hPx : P (e x) := hex.symm ▸ hP x hx
      have hτx : τ (e x) hPx = x := by
        have : ∀ y (hy : P y), y = τ x hx → τ y hy = x := by
          rintro _ _ rfl; exact hinv x hx
        exact this (e x) hPx hex
      rw [dif_pos hx, dif_pos hPx, hτx]
      have hke : key (e x) = key (τ x hx) := congr_arg key hex
      rw [hke, hex]
      split_ifs <;> [exact mul_comm _ _; rfl]
    · have hPx : ¬ P (e x) := by simp [e, hx]
      rw [dif_neg hx, dif_neg hPx]
  rw [hpart, hflip, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> [rfl; exact (add_zero 0).symm; exact (add_zero 0).symm]

private lemma mid_partner_props {m : ℕ} (hm3 : 3 ≤ m) (p : Pairs m) (U : Evens m)
    (hd : Disjoint U.1 (pairSet p)) (hc : U.1.card + 1 = m) :
    Disjoint (U.1 ∪ pairSet p)ᶜ (pairSet p) ∧
      (U.1 ∪ pairSet p)ᶜ.card + 1 = m ∧
      ((U.1 ∪ pairSet p)ᶜ ∪ pairSet p)ᶜ = U.1 ∧
      (U.1 ∪ pairSet p)ᶜ ≠ U.1 := by
  have hd' : Disjoint (U.1 ∪ pairSet p)ᶜ (pairSet p) :=
    Finset.disjoint_left.mpr fun _ hi hp' =>
      (Finset.mem_compl.mp hi) (Finset.subset_union_right hp')
  have hcu : (U.1 ∪ pairSet p).card = U.1.card + 2 := by
    rw [Finset.card_union_of_disjoint hd, card_pairSet]
  have hsum : (U.1 ∪ pairSet p).card + (U.1 ∪ pairSet p)ᶜ.card = 2 * m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hc' : (U.1 ∪ pairSet p)ᶜ.card + 1 = m := by omega
  have hinv : ((U.1 ∪ pairSet p)ᶜ ∪ pairSet p)ᶜ = U.1 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union]
    have hni : i ∈ U.1 → i ∉ pairSet p := fun hi => Finset.disjoint_left.mp hd hi
    tauto
  have hne : (U.1 ∪ pairSet p)ᶜ ≠ U.1 := by
    intro heq
    have hpos : 0 < U.1.card := by omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    have hic : i ∈ (U.1 ∪ pairSet p)ᶜ := heq.symm ▸ hi
    exact (Finset.mem_compl.mp hic) (Finset.mem_union_left _ hi)
  exact ⟨hd', hc', hinv, hne⟩

private lemma gammaPair_add {m : ℕ} (hm3 : 3 ≤ m) (p : Pairs m) (f1 f2 : Evens m → F4) :
    gammaPair p (f1 + f2) = gammaPair p f1 + gammaPair p f2 +
      ∑ U : Evens m, if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m then
        f1 U * f2 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ else 0 := by
  classical
  have hexp : gammaPair p (f1 + f2) = gammaPair p f1 + gammaPair p f2 +
      ∑ U : Evens m,
        if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m then
          if finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ then
            f1 U * f2 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ +
              f2 U * f1 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩
          else 0
        else 0 := by
    unfold gammaPair
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h1 : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m <;>
      by_cases h2 : finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ
    · have ha : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m ∧
          finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ := ⟨h1.1, h1.2, h2⟩
      rw [dif_pos ha, dif_pos ha, dif_pos ha, dif_pos h1, if_pos h2]
      simp only [Pi.add_apply]; ring
    · have hna : ¬ (Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m ∧
          finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ) := fun h => h2 h.2.2
      rw [dif_neg hna, dif_neg hna, dif_neg hna, dif_pos h1, if_neg h2, add_zero, add_zero]
    · have hna : ¬ (Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m ∧
          finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [dif_neg hna, dif_neg hna, dif_neg hna, dif_neg h1, add_zero, add_zero]
    · have hna : ¬ (Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m ∧
          finsetMask U.1 < finsetMask (U.1 ∪ pairSet p)ᶜ) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [dif_neg hna, dif_neg hna, dif_neg hna, dif_neg h1, add_zero, add_zero]
  rw [hexp]
  congr 1
  exact sum_pair_involution_f4
    (fun U : Evens m => Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m)
    (fun U h => ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩)
    (fun U => finsetMask U.1)
    (fun U V h => Subtype.ext (finsetMask_injective h))
    (fun U h => ⟨(mid_partner_props hm3 p U h.1 h.2).1,
      (mid_partner_props hm3 p U h.1 h.2).2.1⟩)
    (fun U h => Subtype.ext (mid_partner_props hm3 p U h.1 h.2).2.2.1)
    (fun U h he => (mid_partner_props hm3 p U h.1 h.2).2.2.2 (congr_arg Subtype.val he))
    f1 f2

private lemma betaForm_dPair_sum {m : ℕ} (hm : Odd m) (p : Pairs m) (f1 f2 : Evens m → F4) :
    betaForm (f1 + dPair p f1) (f2 + dPair p f2) = betaForm f1 f2 +
      ∑ U : Evens m, if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m then
        f1 U * f2 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ else 0 := by
  classical
  rw [betaForm_add_left, betaForm_add_right, betaForm_add_right]
  have hdd : betaForm (dPair p f1) (dPair p f2) = 0 := by
    unfold betaForm dPair
    refine Finset.sum_eq_zero fun V _ => ?_
    split_ifs with hlt h1 h2
    · exfalso
      have hm1 : p.1.1 ∈ pairSet p := Finset.mem_insert_self _ _
      exact (Finset.mem_compl.mp (h2 hm1)) (h1 hm1)
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
    · rfl
  have h12 : betaForm (dPair p f1) f2 =
      ∑ U : Evens m, if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 2 < m then
        f1 U * f2 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ else 0 := by
    unfold betaForm dPair
    let e : Evens m ≃ Evens m :=
      { toFun := fun V =>
          if h : pairSet p ⊆ V.1 then ⟨V.1 \ pairSet p, even_sdiff_pairSet V p h⟩
          else if hd : Disjoint V.1 (pairSet p) then
            ⟨V.1 ∪ pairSet p, by
              rw [Finset.card_union_of_disjoint hd, card_pairSet]
              exact V.2.add even_two⟩
          else V
        invFun := fun U =>
          if hd : Disjoint U.1 (pairSet p) then
            ⟨U.1 ∪ pairSet p, by
              rw [Finset.card_union_of_disjoint hd, card_pairSet]
              exact U.2.add even_two⟩
          else if h : pairSet p ⊆ U.1 then ⟨U.1 \ pairSet p, even_sdiff_pairSet U p h⟩
          else U
        left_inv := fun V => by
          have hp0 : p.1.1 ∈ pairSet p := Finset.mem_insert_self _ _
          by_cases hs : pairSet p ⊆ V.1
          · have hd' : Disjoint (V.1 \ pairSet p) (pairSet p) := Finset.sdiff_disjoint
            simp only [hs, ↓reduceDIte, hd']
            exact Subtype.ext (Finset.sdiff_union_of_subset hs)
          · by_cases hd : Disjoint V.1 (pairSet p)
            · have hs' : pairSet p ⊆ V.1 ∪ pairSet p := Finset.subset_union_right
              have hnd' : ¬ Disjoint (V.1 ∪ pairSet p) (pairSet p) := fun h =>
                Finset.disjoint_left.mp h (hs' hp0) hp0
              simp only [hs, hd, ↓reduceDIte, hnd', hs']
              exact Subtype.ext (Finset.union_sdiff_cancel_right hd)
            · simp [hs, hd]
        right_inv := fun U => by
          have hp0 : p.1.1 ∈ pairSet p := Finset.mem_insert_self _ _
          by_cases hd : Disjoint U.1 (pairSet p)
          · have hs' : pairSet p ⊆ U.1 ∪ pairSet p := Finset.subset_union_right
            simp only [hd, ↓reduceDIte, hs']
            exact Subtype.ext (Finset.union_sdiff_cancel_right hd)
          · by_cases hs : pairSet p ⊆ U.1
            · have hd' : Disjoint (U.1 \ pairSet p) (pairSet p) := Finset.sdiff_disjoint
              have hns' : ¬ pairSet p ⊆ U.1 \ pairSet p := fun h =>
                Finset.disjoint_left.mp hd' (h hp0) hp0
              simp only [hd, hs, ↓reduceDIte, hns', hd']
              exact Subtype.ext (Finset.sdiff_union_of_subset hs)
            · simp [hd, hs] }
    refine Fintype.sum_equiv e _ _ fun V => ?_
    by_cases hs : pairSet p ⊆ V.1
    · have hd' : Disjoint (V.1 \ pairSet p) (pairSet p) := Finset.sdiff_disjoint
      have heV : e V = ⟨V.1 \ pairSet p, even_sdiff_pairSet V p hs⟩ := dif_pos hs
      have hcard : (V.1 \ pairSet p).card + 2 = V.1.card := by
        rw [Finset.card_sdiff_of_subset hs, card_pairSet]
        have hc := Finset.card_le_card hs
        rw [card_pairSet] at hc; omega
      have hunion : (V.1 \ pairSet p) ∪ pairSet p = V.1 := Finset.sdiff_union_of_subset hs
      simp only [hs, heV, hd', hcard, true_and, ↓reduceDIte]
      split_ifs
      · congr 2; exact Subtype.ext (congr_arg compl hunion.symm)
      · rfl
    · have hnd' : ¬ Disjoint (e V).1 (pairSet p) := by
        have hp0 : p.1.1 ∈ pairSet p := Finset.mem_insert_self _ _
        by_cases hd : Disjoint V.1 (pairSet p)
        · simp only [e, Equiv.coe_fn_mk, hs, hd, ↓reduceDIte]
          exact fun h => Finset.disjoint_left.mp h (Finset.subset_union_right hp0) hp0
        · simp [e, hs, hd]
      simp [hs, hnd']
  have h21 : betaForm f1 (dPair p f2) =
      ∑ U : Evens m, if h : Disjoint U.1 (pairSet p) ∧ U.1.card < m then
        f1 U * f2 ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ else 0 := by
    unfold betaForm dPair
    refine Finset.sum_congr rfl fun U _ => ?_
    have hiff : pairSet p ⊆ U.1ᶜ ↔ Disjoint U.1 (pairSet p) :=
      Finset.subset_compl_iff_disjoint_left
    have hset : U.1ᶜ \ pairSet p = (U.1 ∪ pairSet p)ᶜ := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, not_or]
    by_cases hlt : U.1.card < m <;> by_cases hd : Disjoint U.1 (pairSet p)
    · have hs : pairSet p ⊆ (evensComp U).1 := hiff.mpr hd
      simp only [hlt, hd, hs, and_self, ↓reduceIte, ↓reduceDIte]
      congr 2; exact Subtype.ext hset
    · have hns : ¬ pairSet p ⊆ (evensComp U).1 := fun h => hd (hiff.mp h)
      simp [hlt, hd, hns]
    · simp [hlt, hd]
    · simp [hlt, hd]
  rw [hdd, add_zero, h12, h21, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hd : Disjoint U.1 (pairSet p)
  · rcases hm with ⟨a, ha⟩
    rcases U.2 with ⟨b, hb⟩
    by_cases hlt2 : U.1.card + 2 < m
    · have hlt1 : U.1.card < m := by omega
      have hne1 : ¬ U.1.card + 1 = m := by omega
      simp only [hd, hlt2, hlt1, hne1, and_self, and_false, ↓reduceDIte]
      exact f4_add_self _
    · by_cases hlt1 : U.1.card < m
      · have heq1 : U.1.card + 1 = m := by omega
        simp [hd, hlt2, hlt1, heq1]
      · have hne1 : ¬ U.1.card + 1 = m := by omega
        simp [hd, hlt2, hlt1, hne1]
  · simp [hd]

private lemma gammaPair_add_dPair_self {m : ℕ} (hm3 : 3 ≤ m) (p : Pairs m)
    (f : Evens m → F4) : gammaPair p (f + dPair p f) = gammaPair p f := by
  rw [gammaPair_add hm3]
  have hg0 : gammaPair p (dPair p f) = 0 := by
    unfold gammaPair
    refine Finset.sum_eq_zero fun U _ => ?_
    split_ifs with h
    · have hns : ¬ pairSet p ⊆ U.1 := fun hs =>
        Finset.disjoint_left.mp h.1 (hs (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _)
      have hz : dPair p f U = 0 := dif_neg hns
      rw [hz, zero_mul]
    · rfl
  have hc0 : (∑ U : Evens m, if h : Disjoint U.1 (pairSet p) ∧ U.1.card + 1 = m then
      f U * dPair p f ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun U _ => ?_
    split_ifs with h
    · have hns : ¬ pairSet p ⊆ (U.1 ∪ pairSet p)ᶜ := fun hs =>
        (Finset.mem_compl.mp (hs (Finset.mem_insert_self _ _)))
          (Finset.subset_union_right (Finset.mem_insert_self _ _))
      have hz : dPair p f ⟨(U.1 ∪ pairSet p)ᶜ, even_union_pairSet_compl U p h.1⟩ = 0 :=
        dif_neg hns
      rw [hz, mul_zero]
    · rfl
  rw [hg0, hc0, add_zero, add_zero]

private lemma even_union_two_pairs_compl {m : ℕ} (S : Evens m) (p1 p2 : Pairs m)
    (hd : Disjoint S.1 (pairSet p1 ∪ pairSet p2))
    (hp : Disjoint (pairSet p1) (pairSet p2)) :
    Even (S.1 ∪ (pairSet p1 ∪ pairSet p2))ᶜ.card := by
  have hc12 : (pairSet p1 ∪ pairSet p2).card = 4 := by
    rw [Finset.card_union_of_disjoint hp, card_pairSet, card_pairSet]
  have hcu : (S.1 ∪ (pairSet p1 ∪ pairSet p2)).card = S.1.card + 4 := by
    rw [Finset.card_union_of_disjoint hd, hc12]
  have hsum : (S.1 ∪ (pairSet p1 ∪ pairSet p2)).card +
      (S.1 ∪ (pairSet p1 ∪ pairSet p2))ᶜ.card = 2 * m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases S.2 with ⟨a, ha⟩
  refine ⟨m - a - 2, ?_⟩
  omega

private lemma gammaPair_add_dPair_other {m : ℕ} (hm3 : 3 ≤ m) (p1 p2 : Pairs m)
    (f : Evens m → F4) :
    gammaPair p1 (f + dPair p2 f) + gammaPair p1 f =
      if hp : Disjoint (pairSet p1) (pairSet p2) then
        ∑ S : Evens m,
          if h : Disjoint S.1 (pairSet p1 ∪ pairSet p2) ∧ S.1.card + 3 = m then
            f S * f ⟨(S.1 ∪ (pairSet p1 ∪ pairSet p2))ᶜ,
              even_union_two_pairs_compl S p1 p2 h.1 hp⟩
          else 0
      else 0 := by
  classical
  have hdiff : gammaPair p1 (f + dPair p2 f) + gammaPair p1 f =
      gammaPair p1 (dPair p2 f) +
        ∑ U : Evens m, if h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m then
          dPair p2 f U * f ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩ else 0 := by
    rw [gammaPair_add hm3]
    have hswap :
        (∑ U : Evens m, if h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m then
            f U * dPair p2 f ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩ else 0) =
          (∑ U : Evens m, if h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m then
            dPair p2 f U * f ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩ else 0) := by
      let e : Evens m ≃ Evens m :=
        { toFun := fun U =>
            if h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m then
              ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩
            else U
          invFun := fun U =>
            if h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m then
              ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩
            else U
          left_inv := fun U => by
            dsimp only
            by_cases h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m
            · have mp := mid_partner_props hm3 p1 U h.1 h.2
              have h' : Disjoint (U.1 ∪ pairSet p1)ᶜ (pairSet p1) ∧
                  (U.1 ∪ pairSet p1)ᶜ.card + 1 = m := ⟨mp.1, mp.2.1⟩
              rw [dif_pos h, dif_pos h']
              exact Subtype.ext mp.2.2.1
            · rw [dif_neg h, dif_neg h]
          right_inv := fun U => by
            dsimp only
            by_cases h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m
            · have mp := mid_partner_props hm3 p1 U h.1 h.2
              have h' : Disjoint (U.1 ∪ pairSet p1)ᶜ (pairSet p1) ∧
                  (U.1 ∪ pairSet p1)ᶜ.card + 1 = m := ⟨mp.1, mp.2.1⟩
              rw [dif_pos h, dif_pos h']
              exact Subtype.ext mp.2.2.1
            · rw [dif_neg h, dif_neg h] }
      refine Fintype.sum_equiv e _ _ fun U => ?_
      by_cases h : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m
      · have mp := mid_partner_props hm3 p1 U h.1 h.2
        have heU : e U = ⟨(U.1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl U p1 h.1⟩ := dif_pos h
        have h' : Disjoint (e U).1 (pairSet p1) ∧ (e U).1.card + 1 = m := by
          rw [heU]; exact ⟨mp.1, mp.2.1⟩
        rw [dif_pos h, dif_pos h', mul_comm]
        have hback : (⟨((e U).1 ∪ pairSet p1)ᶜ, even_union_pairSet_compl (e U) p1 h'.1⟩ :
            Evens m) = U := Subtype.ext (by
          change ((e U).1 ∪ pairSet p1)ᶜ = U.1; rw [heU]; exact mp.2.2.1)
        rw [hback, heU]
      · have h' : ¬ (Disjoint (e U).1 (pairSet p1) ∧ (e U).1.card + 1 = m) := by simp [e, h]
        rw [dif_neg h, dif_neg h']
    rw [hswap]
    have hcancel : ∀ a b c : F4, a + b + c + a = b + c := fun a b c => by
      calc a + b + c + a = (a + a) + (b + c) := by ring
        _ = b + c := by rw [f4_add_self, zero_add]
    exact hcancel _ _ _
  rw [hdiff]
  have hgd0 : gammaPair p1 (dPair p2 f) = 0 := by
    unfold gammaPair dPair
    refine Finset.sum_eq_zero fun U _ => ?_
    split_ifs with h hs1 hs2
    · exfalso
      have hi : p2.1.1 ∈ pairSet p2 := Finset.mem_insert_self _ _
      exact (Finset.mem_compl.mp (hs2 hi)) (Finset.mem_union_left _ (hs1 hi))
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
    · rfl
  rw [hgd0, zero_add]
  split_ifs with hp
  · unfold dPair
    have hp20 : p2.1.1 ∈ pairSet p2 := Finset.mem_insert_self _ _
    let e : Evens m ≃ Evens m :=
      { toFun := fun U =>
          if h : pairSet p2 ⊆ U.1 then ⟨U.1 \ pairSet p2, even_sdiff_pairSet U p2 h⟩
          else if hd : Disjoint U.1 (pairSet p2) then
            ⟨U.1 ∪ pairSet p2, by
              rw [Finset.card_union_of_disjoint hd, card_pairSet]
              exact U.2.add even_two⟩
          else U
        invFun := fun S =>
          if hd : Disjoint S.1 (pairSet p2) then
            ⟨S.1 ∪ pairSet p2, by
              rw [Finset.card_union_of_disjoint hd, card_pairSet]
              exact S.2.add even_two⟩
          else if h : pairSet p2 ⊆ S.1 then ⟨S.1 \ pairSet p2, even_sdiff_pairSet S p2 h⟩
          else S
        left_inv := fun U => by
          by_cases hs : pairSet p2 ⊆ U.1
          · have hd' : Disjoint (U.1 \ pairSet p2) (pairSet p2) := Finset.sdiff_disjoint
            simp only [hs, ↓reduceDIte, hd']
            exact Subtype.ext (Finset.sdiff_union_of_subset hs)
          · by_cases hd : Disjoint U.1 (pairSet p2)
            · have hs' : pairSet p2 ⊆ U.1 ∪ pairSet p2 := Finset.subset_union_right
              have hnd' : ¬ Disjoint (U.1 ∪ pairSet p2) (pairSet p2) := fun h =>
                Finset.disjoint_left.mp h (hs' hp20) hp20
              simp only [hs, hd, ↓reduceDIte, hnd', hs']
              exact Subtype.ext (Finset.union_sdiff_cancel_right hd)
            · simp [hs, hd]
        right_inv := fun S => by
          by_cases hd : Disjoint S.1 (pairSet p2)
          · have hs' : pairSet p2 ⊆ S.1 ∪ pairSet p2 := Finset.subset_union_right
            simp only [hd, ↓reduceDIte, hs']
            exact Subtype.ext (Finset.union_sdiff_cancel_right hd)
          · by_cases hs : pairSet p2 ⊆ S.1
            · have hd' : Disjoint (S.1 \ pairSet p2) (pairSet p2) := Finset.sdiff_disjoint
              have hns' : ¬ pairSet p2 ⊆ S.1 \ pairSet p2 := fun h =>
                Finset.disjoint_left.mp hd' (h hp20) hp20
              simp only [hd, hs, ↓reduceDIte, hns', hd']
              exact Subtype.ext (Finset.sdiff_union_of_subset hs)
            · simp [hd, hs] }
    refine Fintype.sum_equiv e _ _ fun U => ?_
    by_cases hs : pairSet p2 ⊆ U.1
    · have heU : e U = ⟨U.1 \ pairSet p2, even_sdiff_pairSet U p2 hs⟩ := dif_pos hs
      have hcard : (U.1 \ pairSet p2).card + 3 = U.1.card + 1 := by
        rw [Finset.card_sdiff_of_subset hs, card_pairSet]
        have hc := Finset.card_le_card hs
        rw [card_pairSet] at hc; omega
      have hdisj_iff : Disjoint U.1 (pairSet p1) ↔
          Disjoint (U.1 \ pairSet p2) (pairSet p1 ∪ pairSet p2) := by
        rw [Finset.disjoint_union_right]
        refine ⟨fun hd1 => ⟨hd1.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩,
          fun ⟨hd1, _⟩ => ?_⟩
        have hu : U.1 = (U.1 \ pairSet p2) ∪ pairSet p2 := (Finset.sdiff_union_of_subset hs).symm
        rw [hu, Finset.disjoint_union_left]
        exact ⟨hd1, hp.symm⟩
      by_cases h1 : Disjoint U.1 (pairSet p1) ∧ U.1.card + 1 = m
      · have h2 : Disjoint (e U).1 (pairSet p1 ∪ pairSet p2) ∧ (e U).1.card + 3 = m := by
          rw [heU]; exact ⟨hdisj_iff.mp h1.1, hcard.trans h1.2⟩
        rw [dif_pos h1, dif_pos hs, dif_pos h2]
        have hleft : f ⟨U.1 \ pairSet p2, even_sdiff_pairSet U p2 hs⟩ = f (e U) :=
          congr_arg f heU.symm
        rw [hleft]
        congr 2
        apply Subtype.ext
        change (U.1 ∪ pairSet p1)ᶜ = ((e U).1 ∪ (pairSet p1 ∪ pairSet p2))ᶜ
        rw [heU]
        congr 1
        calc U.1 ∪ pairSet p1 = ((U.1 \ pairSet p2) ∪ pairSet p2) ∪ pairSet p1 := by
              rw [Finset.sdiff_union_of_subset hs]
          _ = (U.1 \ pairSet p2) ∪ (pairSet p1 ∪ pairSet p2) := by
              ext i; simp only [Finset.mem_union]; tauto
      · have h2 : ¬ (Disjoint (e U).1 (pairSet p1 ∪ pairSet p2) ∧ (e U).1.card + 3 = m) := by
          rw [heU]; exact fun ⟨ha, hb⟩ => h1 ⟨hdisj_iff.mpr ha, hcard.symm.trans hb⟩
        rw [dif_neg h1, dif_neg h2]
    · have hnd2 : ¬ (Disjoint (e U).1 (pairSet p1 ∪ pairSet p2) ∧ (e U).1.card + 3 = m) := by
        rintro ⟨hd12, _⟩
        have hd2 := (Finset.disjoint_union_right.mp hd12).2
        by_cases hd : Disjoint U.1 (pairSet p2)
        · have : (e U).1 = U.1 ∪ pairSet p2 := by simp [e, hs, hd]
          rw [this] at hd2
          exact Finset.disjoint_left.mp hd2 (Finset.subset_union_right hp20) hp20
        · have : e U = U := by simp [e, hs, hd]
          rw [this] at hd2; exact hd hd2
      rw [dif_neg hnd2]
      split_ifs with h1
      · exact zero_mul _
      · rfl
  · rw [Finset.not_disjoint_iff] at hp
    rcases hp with ⟨i, hi1, hi2⟩
    refine Finset.sum_eq_zero fun U _ => ?_
    split_ifs with h
    · have hns : ¬ pairSet p2 ⊆ U.1 := fun hs => Finset.disjoint_left.mp h.1 (hs hi2) hi1
      simp [dPair, hns]
    · rfl

private noncomputable def alphaPairFun {m : ℕ} (p : Pairs m) (x : Mm m) : Mm m :=
  ⟨x.f + dPair p x.f, x.z + gammaPair p x.f⟩

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma alphaPairFun_involution {m : ℕ} (hm3 : 3 ≤ m) (p : Pairs m) (x : Mm m) :
    alphaPairFun p (alphaPairFun p x) = x := by
  refine Mm.ext ?_ ?_
  · change x.f + dPair p x.f + dPair p (x.f + dPair p x.f) = x.f
    rw [dPair_add, dPair_dPair_self, add_zero]
    have : x.f + dPair p x.f + dPair p x.f = x.f + (dPair p x.f + dPair p x.f) := by abel
    rw [this, evens_f_add_self, add_zero]
  · change x.z + gammaPair p x.f + gammaPair p (x.f + dPair p x.f) = x.z
    rw [gammaPair_add_dPair_self hm3, add_assoc, f4_add_self, add_zero]

private lemma alphaPairFun_mul {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (p : Pairs m)
    (x y : Mm m) : alphaPairFun p (x * y) = alphaPairFun p x * alphaPairFun p y := by
  refine Mm.ext ?_ ?_
  · change x.f + y.f + dPair p (x.f + y.f) = x.f + dPair p x.f + (y.f + dPair p y.f)
    rw [dPair_add]; abel
  · change x.z + y.z + betaForm x.f y.f + gammaPair p (x.f + y.f) =
      x.z + gammaPair p x.f + (y.z + gammaPair p y.f) +
        betaForm (x.f + dPair p x.f) (y.f + dPair p y.f)
    rw [gammaPair_add hm3, betaForm_dPair_sum hm]
    ring

private lemma alphaPairFun_comm {m : ℕ} (hm3 : 3 ≤ m) (p1 p2 : Pairs m) (x : Mm m) :
    alphaPairFun p1 (alphaPairFun p2 x) = alphaPairFun p2 (alphaPairFun p1 x) := by
  refine Mm.ext ?_ ?_
  · change x.f + dPair p2 x.f + dPair p1 (x.f + dPair p2 x.f) =
      x.f + dPair p1 x.f + dPair p2 (x.f + dPair p1 x.f)
    rw [dPair_add, dPair_add, dPair_comm]
    abel
  · change x.z + gammaPair p2 x.f + gammaPair p1 (x.f + dPair p2 x.f) =
      x.z + gammaPair p1 x.f + gammaPair p2 (x.f + dPair p1 x.f)
    suffices h : gammaPair p1 (x.f + dPair p2 x.f) + gammaPair p1 x.f =
        gammaPair p2 (x.f + dPair p1 x.f) + gammaPair p2 x.f by
      calc x.z + gammaPair p2 x.f + gammaPair p1 (x.f + dPair p2 x.f)
          = x.z + gammaPair p1 x.f + gammaPair p2 x.f +
              (gammaPair p1 (x.f + dPair p2 x.f) + gammaPair p1 x.f) := by
            have : x.z + gammaPair p1 x.f + gammaPair p2 x.f +
                (gammaPair p1 (x.f + dPair p2 x.f) + gammaPair p1 x.f) =
              x.z + gammaPair p2 x.f + gammaPair p1 (x.f + dPair p2 x.f) +
                (gammaPair p1 x.f + gammaPair p1 x.f) := by ring
            rw [this, f4_add_self, add_zero]
        _ = x.z + gammaPair p1 x.f + gammaPair p2 x.f +
              (gammaPair p2 (x.f + dPair p1 x.f) + gammaPair p2 x.f) := by rw [h]
        _ = x.z + gammaPair p1 x.f + gammaPair p2 (x.f + dPair p1 x.f) := by
            have : x.z + gammaPair p1 x.f + gammaPair p2 x.f +
                (gammaPair p2 (x.f + dPair p1 x.f) + gammaPair p2 x.f) =
              x.z + gammaPair p1 x.f + gammaPair p2 (x.f + dPair p1 x.f) +
                (gammaPair p2 x.f + gammaPair p2 x.f) := by ring
            rw [this, f4_add_self, add_zero]
    rw [gammaPair_add_dPair_other hm3 p1 p2, gammaPair_add_dPair_other hm3 p2 p1]
    by_cases hp : Disjoint (pairSet p1) (pairSet p2)
    · have hp' : Disjoint (pairSet p2) (pairSet p1) := hp.symm
      simp only [hp, hp', ↓reduceDIte]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hu : pairSet p1 ∪ pairSet p2 = pairSet p2 ∪ pairSet p1 := Finset.union_comm _ _
      by_cases h1 : Disjoint S.1 (pairSet p1 ∪ pairSet p2) ∧ S.1.card + 3 = m
      · have h2 : Disjoint S.1 (pairSet p2 ∪ pairSet p1) ∧ S.1.card + 3 = m :=
          ⟨hu ▸ h1.1, h1.2⟩
        rw [dif_pos h1, dif_pos h2]
        congr 2
        exact Subtype.ext (congr_arg (fun W => (S.1 ∪ W)ᶜ) hu)
      · have h2 : ¬ (Disjoint S.1 (pairSet p2 ∪ pairSet p1) ∧ S.1.card + 3 = m) :=
          fun ⟨ha, hb⟩ => h1 ⟨hu.symm ▸ ha, hb⟩
        rw [dif_neg h1, dif_neg h2]
    · have hp' : ¬ Disjoint (pairSet p2) (pairSet p1) := fun h => hp h.symm
      simp [hp, hp']

private noncomputable def alphaList {m : ℕ} (L : List (Pairs m)) (y : Pairs m → ZMod 2)
    (x : Mm m) : Mm m :=
  L.foldr (fun p acc => if y p = 1 then alphaPairFun p acc else acc) x

private lemma alphaList_cons {m : ℕ} (q : Pairs m) (qs : List (Pairs m))
    (y : Pairs m → ZMod 2) (x : Mm m) :
    alphaList (q :: qs) y x =
      if y q = 1 then alphaPairFun q (alphaList qs y x) else alphaList qs y x := rfl

private lemma alphaList_comm_pair {m : ℕ} (hm3 : 3 ≤ m) (L : List (Pairs m))
    (y : Pairs m → ZMod 2) (p : Pairs m) (x : Mm m) :
    alphaPairFun p (alphaList L y x) = alphaList L y (alphaPairFun p x) := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [alphaList_cons]
    split_ifs
    · rw [alphaPairFun_comm hm3 p q, ih]
    · exact ih

private lemma alphaList_zero {m : ℕ} (L : List (Pairs m)) (x : Mm m) :
    alphaList L 0 x = x := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [alphaList_cons, Pi.zero_apply, zero_ne_one, ↓reduceIte]
    exact ih

private lemma alphaList_add {m : ℕ} (hm3 : 3 ≤ m) (L : List (Pairs m))
    (y1 y2 : Pairs m → ZMod 2) (x : Mm m) :
    alphaList L (y1 + y2) x = alphaList L y1 (alphaList L y2 x) := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [alphaList_cons, Pi.add_apply]
    rcases zmod2_eq_zero_or_one (y1 q) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (y2 q) with h2 | h2
    · simp only [h1, h2, add_zero, zero_ne_one, ↓reduceIte]; exact ih
    · simp only [h1, h2, zero_add, ↓reduceIte, zero_ne_one]
      rw [ih]; exact alphaList_comm_pair hm3 qs y1 q _
    · simp only [h1, h2, add_zero, ↓reduceIte, zero_ne_one]; rw [ih]
    · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      simp only [h1, h2, h11, zero_ne_one, ↓reduceIte]
      rw [ih, ← alphaList_comm_pair hm3 qs y1 q, alphaPairFun_involution hm3]

private lemma alphaList_mul {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (L : List (Pairs m))
    (y : Pairs m → ZMod 2) (x1 x2 : Mm m) :
    alphaList L y (x1 * x2) = alphaList L y x1 * alphaList L y x2 := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [alphaList_cons]
    split_ifs
    · rw [ih, alphaPairFun_mul hm hm3]
    · exact ih

private noncomputable def pairsEnum (m : ℕ) : List (Pairs m) :=
  (Finset.univ : Finset (Pairs m)).toList

private noncomputable def alphaY {m : ℕ} (y : Pairs m → ZMod 2) (x : Mm m) : Mm m :=
  alphaList (pairsEnum m) y x

private lemma alphaY_zero {m : ℕ} (x : Mm m) : alphaY 0 x = x :=
  alphaList_zero _ x

private lemma alphaY_add {m : ℕ} (hm3 : 3 ≤ m) (y1 y2 : Pairs m → ZMod 2) (x : Mm m) :
    alphaY (y1 + y2) x = alphaY y1 (alphaY y2 x) :=
  alphaList_add hm3 _ y1 y2 x

private lemma alphaY_mul {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (y : Pairs m → ZMod 2)
    (x1 x2 : Mm m) : alphaY y (x1 * x2) = alphaY y x1 * alphaY y x2 :=
  alphaList_mul hm hm3 _ y x1 x2

private noncomputable def scaleS {m : ℕ} (s : ZMod 3) (x : Mm m) : Mm m :=
  ⟨fun U => f4OmPow s * x.f U, f4OmPow (s + s) * x.z⟩

private lemma scaleS_zero {m : ℕ} (x : Mm m) : scaleS 0 x = x := by
  refine Mm.ext (funext fun U => ?_) ?_
  · change f4OmPow 0 * x.f U = x.f U; rw [f4OmPow_zero, one_mul]
  · change f4OmPow (0 + 0) * x.z = x.z; rw [add_zero, f4OmPow_zero, one_mul]

private lemma scaleS_add {m : ℕ} (s t : ZMod 3) (x : Mm m) :
    scaleS (s + t) x = scaleS s (scaleS t x) := by
  refine Mm.ext (funext fun U => ?_) ?_
  · change f4OmPow (s + t) * x.f U = f4OmPow s * (f4OmPow t * x.f U)
    rw [f4OmPow_add, mul_assoc]
  · change f4OmPow ((s + t) + (s + t)) * x.z = f4OmPow (s + s) * (f4OmPow (t + t) * x.z)
    have : (s + t) + (s + t) = (s + s) + (t + t) := by ring
    rw [this, f4OmPow_add, mul_assoc]

private lemma scaleS_mul {m : ℕ} (s : ZMod 3) (x y : Mm m) :
    scaleS s (x * y) = scaleS s x * scaleS s y := by
  refine Mm.ext (funext fun U => ?_) ?_
  · change f4OmPow s * (x.f U + y.f U) = f4OmPow s * x.f U + f4OmPow s * y.f U
    exact mul_add _ _ _
  · change f4OmPow (s + s) * (x.z + y.z + betaForm x.f y.f) =
      f4OmPow (s + s) * x.z + f4OmPow (s + s) * y.z +
        betaForm (fun U => f4OmPow s * x.f U) (fun U => f4OmPow s * y.f U)
    have hb : betaForm (fun U => f4OmPow s * x.f U) (fun U => f4OmPow s * y.f U) =
        f4OmPow (s + s) * betaForm x.f y.f := by
      unfold betaForm
      rw [Finset.mul_sum, f4OmPow_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs
      · ring
      · exact (mul_zero _).symm
    rw [hb]; ring

private lemma scaleS_comm_alphaPair {m : ℕ} (s : ZMod 3) (p : Pairs m) (x : Mm m) :
    scaleS s (alphaPairFun p x) = alphaPairFun p (scaleS s x) := by
  refine Mm.ext (funext fun V => ?_) ?_
  · change f4OmPow s * (x.f V + dPair p x.f V) =
      f4OmPow s * x.f V + dPair p (fun U => f4OmPow s * x.f U) V
    rw [mul_add]
    congr 1
    unfold dPair
    split_ifs <;> simp
  · change f4OmPow (s + s) * (x.z + gammaPair p x.f) =
      f4OmPow (s + s) * x.z + gammaPair p (fun U => f4OmPow s * x.f U)
    rw [mul_add]
    congr 1
    unfold gammaPair
    rw [Finset.mul_sum, f4OmPow_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs
    · ring
    · exact mul_zero _

private lemma scaleS_comm_alphaY {m : ℕ} (s : ZMod 3) (y : Pairs m → ZMod 2) (x : Mm m) :
    scaleS s (alphaY y x) = alphaY y (scaleS s x) := by
  unfold alphaY
  induction pairsEnum m with
  | nil => rfl
  | cons q qs ih =>
    simp only [alphaList_cons]
    split_ifs
    · rw [scaleS_comm_alphaPair, ih]
    · exact ih

/-! #### Rank-two matching cancellation for `alphaY (wedge u v)` -/

private def xmul {m : ℕ} (x1 x2 : Fin (2 * m) → ZMod 2) : Pairs m → ZMod 2 :=
  fun p => x1 p.1.1 * x2 p.1.2

private def wedge {m : ℕ} (u v : Fin (2 * m) → ZMod 2) : Pairs m → ZMod 2 :=
  fun p => u p.1.1 * v p.1.2 + u p.1.2 * v p.1.1

private def isMatching {m : ℕ} (M : Finset (Pairs m)) (S : Finset (Fin (2 * m))) : Prop :=
  (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
    M.biUnion pairSet = S

private instance {m : ℕ} (M : Finset (Pairs m)) (S : Finset (Fin (2 * m))) :
    Decidable (isMatching M S) := by
  unfold isMatching; infer_instance

private lemma card_of_isMatching {m : ℕ} {M : Finset (Pairs m)} {S : Finset (Fin (2 * m))}
    (hM : isMatching M S) : S.card = 2 * M.card := by
  rw [← hM.2, Finset.card_biUnion (fun p1 hp1 p2 hp2 hne => hM.1 p1 hp1 p2 hp2 hne)]
  have : ∀ p ∈ M, (pairSet p).card = 2 := fun p _ => card_pairSet p
  rw [Finset.sum_const_nat this, mul_comm]

private lemma even_sdiff_of_even {m : ℕ} (V : Evens m) (S : Finset (Fin (2 * m)))
    (hS : Even S.card) (hsub : S ⊆ V.1) : Even (V.1 \ S).card := by
  have hc : (V.1 \ S).card + S.card = V.1.card := Finset.card_sdiff_add_card_eq_card hsub
  rcases V.2 with ⟨a, ha⟩
  rcases hS with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

private def matchCond {m : ℕ} (y : Pairs m → ZMod 2) (M : Finset (Pairs m))
    (U : Finset (Fin (2 * m))) : Prop :=
  (∀ p ∈ M, y p = 1) ∧
    (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
    M.biUnion pairSet ⊆ U

private noncomputable instance {m : ℕ} (y : Pairs m → ZMod 2) (M : Finset (Pairs m))
    (U : Finset (Fin (2 * m))) : Decidable (matchCond y M U) :=
  Classical.propDecidable _

private lemma alphaList_f_matching {m : ℕ} (L : List (Pairs m)) (hnd : L.Nodup)
    (y : Pairs m → ZMod 2) (x : Mm m) (V : Evens m) :
    (alphaList L y x).f V =
      ∑ M ∈ L.toFinset.powerset,
        if h : matchCond y M V.1 then
          x.f ⟨V.1 \ M.biUnion pairSet, even_sdiff_of_even V _
            ⟨M.card, by
              have := card_of_isMatching (M := M) (S := M.biUnion pairSet) ⟨h.2.1, rfl⟩
              omega⟩ h.2.2⟩
        else 0 := by
  classical
  induction L generalizing V with
  | nil =>
    simp only [alphaList, List.foldr_nil, List.toFinset_nil, Finset.powerset_empty,
      Finset.sum_singleton]
    have h0 : matchCond y ∅ V.1 := ⟨by simp, by simp, by simp⟩
    rw [dif_pos h0]
    congr 1; apply Subtype.ext; simp
  | cons q qs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hqn, hnd'⟩
    have hqnf : q ∉ qs.toFinset := by simpa using hqn
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union
        (Finset.disjoint_left.mpr fun M hM1 hM2 => by
          rcases Finset.mem_image.mp hM2 with ⟨N, _, rfl⟩
          exact hqnf (Finset.mem_powerset.mp hM1 (Finset.mem_insert_self q N))),
      Finset.sum_image (fun N1 hN1 N2 hN2 heq => by
        have h1 : q ∉ N1 := fun h => hqnf (Finset.mem_powerset.mp hN1 h)
        have h2 : q ∉ N2 := fun h => hqnf (Finset.mem_powerset.mp hN2 h)
        ext r
        by_cases hr : r = q
        · subst hr; simp [h1, h2]
        · have := Finset.ext_iff.mp heq r
          simpa [hr] using this)]
    simp only [alphaList_cons]
    by_cases hyq : y q = 1
    · simp only [hyq, ↓reduceIte, alphaPairFun, Pi.add_apply, dPair]
      rw [ih hnd' V]
      congr 1
      by_cases hqV : pairSet q ⊆ V.1
      · simp only [hqV, ↓reduceDIte, ih hnd' ⟨V.1 \ pairSet q, even_sdiff_pairSet V q hqV⟩]
        refine Finset.sum_congr rfl fun N hN => ?_
        have hqN : q ∉ N := fun h => hqnf (Finset.mem_powerset.mp hN h)
        have hiff : matchCond y N (V.1 \ pairSet q) ↔ matchCond y (insert q N) V.1 := by
          unfold matchCond
          rw [Finset.biUnion_insert, Finset.union_subset_iff, Finset.subset_sdiff]
          refine ⟨fun ⟨ha, hb, hc, hd⟩ => ⟨?_, ?_, hqV, hc⟩,
            fun ⟨ha, hb, _, hc⟩ => ⟨?_, ?_, hc, ?_⟩⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hyq
            · exact ha p hp'
          · intro p1 hp1 p2 hp2 hne
            rcases Finset.mem_insert.mp hp1 with rfl | hp1' <;>
              rcases Finset.mem_insert.mp hp2 with rfl | hp2'
            · exact absurd rfl hne
            · exact (hd.mono_left (Finset.subset_biUnion_of_mem pairSet hp2')).symm
            · exact hd.mono_left (Finset.subset_biUnion_of_mem pairSet hp1')
            · exact hb p1 hp1' p2 hp2' hne
          · exact fun p hp => ha p (Finset.mem_insert_of_mem hp)
          · exact fun p1 hp1 p2 hp2 hne =>
              hb p1 (Finset.mem_insert_of_mem hp1) p2 (Finset.mem_insert_of_mem hp2) hne
          · rw [Finset.disjoint_biUnion_left]
            intro p hp
            exact hb p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_self q N)
              (fun he => hqN (he ▸ hp))
        by_cases hL : matchCond y N (V.1 \ pairSet q)
        · have hR := hiff.mp hL
          rw [dif_pos hL, dif_pos hR]
          congr 1; apply Subtype.ext
          change (V.1 \ pairSet q) \ N.biUnion pairSet = V.1 \ (insert q N).biUnion pairSet
          rw [Finset.biUnion_insert, sdiff_sdiff_left, Finset.sup_eq_union, Finset.union_comm]
        · have hR : ¬ matchCond y (insert q N) V.1 := fun h => hL (hiff.mpr h)
          rw [dif_neg hL, dif_neg hR]
      · simp only [hqV, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun N _ => ?_
        split_ifs with hR
        · exact absurd ((Finset.subset_biUnion_of_mem pairSet
            (Finset.mem_insert_self q N)).trans hR.2.2) hqV
        · rfl
    · simp only [hyq, ↓reduceIte]
      rw [ih hnd' V]
      symm
      rw [add_eq_left]
      refine Finset.sum_eq_zero fun N _ => ?_
      split_ifs with hR
      · exact absurd (hR.1 q (Finset.mem_insert_self q N)) hyq
      · rfl

private noncomputable def swapPair {m : ℕ} (a b : Fin (2 * m)) (p : Pairs m) : Pairs m :=
  let i := Equiv.swap a b p.1.1
  let j := Equiv.swap a b p.1.2
  have hne : i ≠ j := fun h => (ne_of_lt p.2) ((Equiv.swap a b).injective h)
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private lemma pairSet_swapPair {m : ℕ} (a b : Fin (2 * m)) (p : Pairs m) :
    pairSet (swapPair a b p) = (pairSet p).image (Equiv.swap a b) := by
  unfold swapPair pairSet
  dsimp only
  split_ifs <;> ext x <;> simp [or_comm]

private lemma swapPair_involutive {m : ℕ} (a b : Fin (2 * m)) :
    Function.Involutive (swapPair a b) := by
  intro p
  have hset : pairSet (swapPair a b (swapPair a b p)) = pairSet p := by
    rw [pairSet_swapPair, pairSet_swapPair, Finset.image_image]
    ext x
    simp
  set q := swapPair a b (swapPair a b p)
  have h1 : q.1.1 ∈ pairSet p := hset ▸ Finset.mem_insert_self _ _
  have h2 : q.1.2 ∈ pairSet p :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hq := q.2; have hp := p.2
  apply Subtype.ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso; exact lt_irrefl p.1.1 (by rwa [h1, h2] at hq)
  · exact Prod.ext h1 h2
  · exfalso; exact lt_asymm hp (by rwa [h1, h2] at hq)
  · exfalso; exact lt_irrefl p.1.2 (by rwa [h1, h2] at hq)

private lemma wedge_swapPair {m : ℕ} {u v : Fin (2 * m) → ZMod 2} {a b : Fin (2 * m)}
    (hu : u a = u b) (hv : v a = v b) (p : Pairs m) :
    wedge u v (swapPair a b p) = wedge u v p := by
  have hus : ∀ x, u (Equiv.swap a b x) = u x := fun x => by
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left]; exact hu.symm
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right]; exact hu
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hvs : ∀ x, v (Equiv.swap a b x) = v x := fun x => by
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left]; exact hv.symm
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right]; exact hv
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  unfold swapPair wedge
  dsimp only
  split_ifs <;> simp only [hus, hvs, add_comm]

private lemma sum_f4_involution_eq_zero {α : Type*} (s : Finset α)
    (τ : α → α) (hmem : ∀ x ∈ s, τ x ∈ s) (hinv : ∀ x ∈ s, τ (τ x) = x)
    (hne : ∀ x ∈ s, τ x ≠ x) (c : F4) :
    (∑ _x ∈ s, c) = 0 := by
  classical
  have heven : Even s.card := by
    have hpart : ∀ n, ∀ t : Finset α, t.card = n →
        (∀ x ∈ t, τ x ∈ t) → (∀ x ∈ t, τ (τ x) = x) → (∀ x ∈ t, τ x ≠ x) →
        Even t.card := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro t htn hmt hit hnt
        by_cases hte : t = ∅
        · rw [hte, Finset.card_empty]; exact Even.zero
        · rcases Finset.nonempty_iff_ne_empty.mpr hte with ⟨x, hx⟩
          let y := τ x
          have hy : y ∈ t := hmt x hx
          have hyx : y ≠ x := hnt x hx
          let t' := (t.erase x).erase y
          have hcard : t.card = t'.card + 2 := by
            have hyt : y ∈ t.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
            have hc1 : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
            have hc2 : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hyt
            omega
          have ht' : Even t'.card := by
            refine ih t'.card (by omega) t' rfl ?_
              (fun z hz => hit z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
              (fun z hz => hnt z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
            intro z hz
            have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
            have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
            have hzt : z ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmt z hzt⟩⟩
            · intro he
              have h1 : τ (τ z) = τ y := congr_arg τ he
              rw [hit z hzt, hit x hx] at h1
              exact hzx h1
            · intro he
              have h1 : τ (τ z) = τ x := congr_arg τ he
              rw [hit z hzt] at h1
              exact hzy h1
          rw [hcard]
          exact ht'.add even_two
    exact hpart s.card s rfl hmem hinv hne
  rw [Finset.sum_const]
  rcases heven with ⟨d, hd⟩
  rw [hd]
  clear hd
  induction d with
  | zero => simp
  | succ d ih =>
    have : (d + 1 + (d + 1)) • c = (d + d) • c + (c + c) := by
      have he : d + 1 + (d + 1) = (d + d) + 2 := by omega
      rw [he, add_nsmul, two_nsmul]
    rw [this, ih, f4_add_self, add_zero]

private lemma wedge_matching_cancel {m : ℕ} (u v : Fin (2 * m) → ZMod 2)
    (S : Finset (Fin (2 * m))) (hS4 : 4 ≤ S.card) (c : F4) :
    (∑ M ∈ (Finset.univ : Finset (Finset (Pairs m))) with
        (∀ p ∈ M, wedge u v p = 1) ∧ isMatching M S, c) = 0 := by
  classical
  set good := ({M ∈ (Finset.univ : Finset (Finset (Pairs m))) |
    (∀ p ∈ M, wedge u v p = 1) ∧ isMatching M S})
  by_cases hzero : ∃ i ∈ S, u i = 0 ∧ v i = 0
  · rcases hzero with ⟨i, hiS, hui, hvi⟩
    have hempty : good = ∅ := by
      ext M
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hw, _, hbi⟩
      rw [← hbi, Finset.mem_biUnion] at hiS
      rcases hiS with ⟨p, hpM, hip⟩
      have hwp := hw p hpM
      unfold wedge at hwp
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hip
      rcases hip with rfl | rfl <;> simp [hui, hvi] at hwp
    rw [hempty, Finset.sum_empty]
  · have hpig : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ u a = u b ∧ v a = v b := by
      by_contra hno
      let φ : Fin (2 * m) → {w : ZMod 2 × ZMod 2 // w ≠ (0, 0)} := fun i =>
        if h : (u i, v i) ≠ (0, 0) then ⟨(u i, v i), h⟩ else ⟨(1, 0), by simp⟩
      have hinj : Set.InjOn φ S := by
        intro a ha b hb hab
        by_contra hne
        have ha0 : (u a, v a) ≠ (0, 0) := fun h =>
          hzero ⟨a, ha, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        have hb0 : (u b, v b) ≠ (0, 0) := fun h =>
          hzero ⟨b, hb, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        have hae : φ a = ⟨(u a, v a), ha0⟩ := dif_pos ha0
        have hbe : φ b = ⟨(u b, v b), hb0⟩ := dif_pos hb0
        have hp := Prod.mk.inj (congr_arg Subtype.val (hae.symm.trans (hab.trans hbe)))
        exact hno ⟨a, ha, b, hb, hne, hp.1, hp.2⟩
      have hc1 : S.card ≤ Fintype.card {w : ZMod 2 × ZMod 2 // w ≠ (0, 0)} := by
        calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset {w : ZMod 2 × ZMod 2 // w ≠ (0, 0)}).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card _ := rfl
      have hc2 : Fintype.card {w : ZMod 2 × ZMod 2 // w ≠ (0, 0)} = 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, Fintype.card_unique]
      omega
    rcases hpig with ⟨a, haS, b, hbS, hab, huab, hvab⟩
    let τ : Finset (Pairs m) → Finset (Pairs m) := fun M => M.image (swapPair a b)
    have hinv_pair := swapPair_involutive a b
    refine sum_f4_involution_eq_zero good τ ?_ ?_ ?_ c
    · intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨hw, hdisj, hbi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [wedge_swapPair huab hvab]
        exact hw p hp
      · intro q1 hq1 q2 hq2 hne
        rcases Finset.mem_image.mp hq1 with ⟨p1, hp1, rfl⟩
        rcases Finset.mem_image.mp hq2 with ⟨p2, hp2, rfl⟩
        have hpne : p1 ≠ p2 := fun h => hne (h ▸ rfl)
        rw [pairSet_swapPair, pairSet_swapPair]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        rcases Finset.mem_image.mp hz1 with ⟨z1, hz1', rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨z2, hz2', heq'⟩
        exact Finset.disjoint_left.mp (hdisj p1 hp1 p2 hp2 hpne) hz1'
          ((Equiv.swap a b).injective heq' ▸ hz2')
      · ext x
        simp only [τ, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
          rw [pairSet_swapPair, Finset.mem_image] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hyS : y ∈ S := hbi ▸ Finset.mem_biUnion.mpr ⟨p, hp, hy⟩
          by_cases hya : y = a
          · subst hya; simpa using hbS
          · by_cases hyb : y = b
            · subst hyb; simpa using haS
            · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hyS
        · intro hxS
          have hswS : Equiv.swap a b x ∈ S := by
            by_cases hxa : x = a
            · subst hxa; simpa using hbS
            · by_cases hxb : x = b
              · subst hxb; simpa using haS
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hxS
          rw [← hbi, Finset.mem_biUnion] at hswS
          rcases hswS with ⟨p, hp, hxp⟩
          refine ⟨swapPair a b p, ⟨p, hp, rfl⟩, ?_⟩
          rw [pairSet_swapPair, Finset.mem_image]
          exact ⟨Equiv.swap a b x, hxp, Equiv.swap_apply_self a b x⟩
    · intro M _
      ext p
      simp only [τ, Finset.mem_image]
      refine ⟨?_, fun hp => ⟨swapPair a b p, ⟨p, hp, rfl⟩, hinv_pair p⟩⟩
      rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rwa [hinv_pair r]
    · intro M hM heq
      rcases (Finset.mem_filter.mp hM).2 with ⟨hw, hdisj, hbi⟩
      have haM : a ∈ M.biUnion pairSet := hbi.symm ▸ haS
      rcases Finset.mem_biUnion.mp haM with ⟨p, hpM, hap⟩
      have hspM : swapPair a b p ∈ M := heq ▸ Finset.mem_image_of_mem _ hpM
      have hb_sp : b ∈ pairSet (swapPair a b p) := by
        rw [pairSet_swapPair, Finset.mem_image]
        exact ⟨a, hap, Equiv.swap_apply_left a b⟩
      by_cases hpe : swapPair a b p = p
      · have hbp : b ∈ pairSet p := hpe ▸ hb_sp
        have hwp := hw p hpM
        unfold wedge at hwp
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hap hbp
        rcases hap with ha1 | ha2 <;> rcases hbp with hb1 | hb2
        · exact hab (ha1.trans hb1.symm)
        · rw [← ha1, ← hb2, huab, hvab, mul_comm (u b) (v b), zmod2_add_self] at hwp
          exact zero_ne_one hwp
        · rw [← ha2, ← hb1, huab, hvab, mul_comm (u b) (v b), zmod2_add_self] at hwp
          exact zero_ne_one hwp
        · exact hab (ha2.trans hb2.symm)
      · rcases (by
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hap
          exact hap : a = p.1.1 ∨ a = p.1.2) with ha1 | ha2
        · let c' := p.1.2
          have hca : c' ≠ a := fun h => ne_of_lt p.2 (ha1.symm.trans h.symm)
          have hsp_disj := hdisj (swapPair a b p) hspM p hpM hpe
          have hcb : c' ≠ b := by
            intro hcb'
            have hps : pairSet (swapPair a b p) = pairSet p := by
              rw [pairSet_swapPair]
              ext w
              simp only [pairSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ← ha1]
              change (∃ y, (y = a ∨ y = c') ∧ Equiv.swap a b y = w) ↔ w = a ∨ w = c'
              rw [hcb']
              refine ⟨?_, ?_⟩
              · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
              · rintro (rfl | rfl)
                · exact ⟨b, Or.inr rfl, Equiv.swap_apply_right _ _⟩
                · exact ⟨_, Or.inl rfl, Equiv.swap_apply_left _ _⟩
            exact Finset.disjoint_left.mp hsp_disj (hps ▸ hap) hap
          have hcp : c' ∈ pairSet p := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hcsp : c' ∈ pairSet (swapPair a b p) := by
            rw [pairSet_swapPair, Finset.mem_image]
            exact ⟨c', hcp, Equiv.swap_apply_of_ne_of_ne hca hcb⟩
          exact Finset.disjoint_left.mp hsp_disj hcsp hcp
        · let c' := p.1.1
          have hca : c' ≠ a := fun h => ne_of_lt p.2 (h.trans ha2)
          have hsp_disj := hdisj (swapPair a b p) hspM p hpM hpe
          have hcb : c' ≠ b := by
            intro hcb'
            have hps : pairSet (swapPair a b p) = pairSet p := by
              rw [pairSet_swapPair]
              ext w
              simp only [pairSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ← ha2]
              change (∃ y, (y = c' ∨ y = a) ∧ Equiv.swap a b y = w) ↔ w = c' ∨ w = a
              rw [hcb']
              refine ⟨?_, ?_⟩
              · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
              · rintro (rfl | rfl)
                · exact ⟨a, Or.inr rfl, Equiv.swap_apply_left _ _⟩
                · exact ⟨_, Or.inl rfl, Equiv.swap_apply_right _ _⟩
            exact Finset.disjoint_left.mp hsp_disj (hps ▸ hap) hap
          have hcp : c' ∈ pairSet p := Finset.mem_insert_self _ _
          have hcsp : c' ∈ pairSet (swapPair a b p) := by
            rw [pairSet_swapPair, Finset.mem_image]
            exact ⟨c', hcp, Equiv.swap_apply_of_ne_of_ne hca hcb⟩
          exact Finset.disjoint_left.mp hsp_disj hcsp hcp

private lemma alphaY_wedge_f {m : ℕ} (u v : Fin (2 * m) → ZMod 2) (x : Mm m) (V : Evens m) :
    (alphaY (wedge u v) x).f V =
      x.f V + ∑ p : Pairs m, if wedge u v p = 1 then dPair p x.f V else 0 := by
  classical
  unfold alphaY
  have hnd : (pairsEnum m).Nodup := Finset.nodup_toList _
  have htf : (pairsEnum m).toFinset = Finset.univ := Finset.toList_toFinset _
  rw [alphaList_f_matching (pairsEnum m) hnd (wedge u v) x V, htf]
  have hup : (Finset.univ : Finset (Pairs m)).powerset = Finset.univ := by
    ext M; simp
  rw [hup]
  let term : Finset (Pairs m) → F4 := fun M =>
    if h : (∀ p ∈ M, wedge u v p = 1) ∧
        (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
        M.biUnion pairSet ⊆ V.1 then
      x.f ⟨V.1 \ M.biUnion pairSet, even_sdiff_of_even V _
        ⟨M.card, by
          have := card_of_isMatching (M := M) (S := M.biUnion pairSet) ⟨h.2.1, rfl⟩
          omega⟩ h.2.2⟩
    else 0
  have hts : (∑ M : Finset (Pairs m),
      if h : matchCond (wedge u v) M V.1 then
        x.f ⟨V.1 \ M.biUnion pairSet, even_sdiff_of_even V _
          ⟨M.card, by
            have := card_of_isMatching (M := M) (S := M.biUnion pairSet) ⟨h.2.1, rfl⟩
            omega⟩ h.2.2⟩
      else 0) = ∑ M : Finset (Pairs m), term M :=
    Finset.sum_congr rfl fun M _ => by
      by_cases h : matchCond (wedge u v) M V.1
      · have h' : (∀ p ∈ M, wedge u v p = 1) ∧
            (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
            M.biUnion pairSet ⊆ V.1 := h
        rw [dif_pos h]; dsimp only [term]; rw [dif_pos h']
      · have h' : ¬ ((∀ p ∈ M, wedge u v p = 1) ∧
            (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
            M.biUnion pairSet ⊆ V.1) := h
        rw [dif_neg h]; dsimp only [term]; rw [dif_neg h']
  rw [hts]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun M : Finset (Pairs m) => M.card ≤ 1)
    term]
  have hhigh : (∑ M ∈ Finset.univ with ¬ M.card ≤ 1, term M) = 0 := by
    have hfib : (∑ M ∈ Finset.univ with ¬ M.card ≤ 1, term M) =
        ∑ S ∈ V.1.powerset.filter (fun S => Even S.card ∧ 4 ≤ S.card),
          ∑ M ∈ (Finset.univ : Finset (Finset (Pairs m))) with
              (∀ p ∈ M, wedge u v p = 1) ∧ isMatching M S,
            term M := by
      have h1 : (∑ M ∈ Finset.univ with ¬ M.card ≤ 1, term M) =
          ∑ M ∈ Finset.univ with
              (∀ p ∈ M, wedge u v p = 1) ∧
              (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
              M.biUnion pairSet ⊆ V.1 ∧ 2 ≤ M.card,
            term M := by
        rw [← Finset.sum_filter_add_sum_filter_not
          ({M ∈ Finset.univ | ¬ M.card ≤ 1})
          (fun M => (∀ p ∈ M, wedge u v p = 1) ∧
            (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
            M.biUnion pairSet ⊆ V.1) term]
        have hz : (∑ M ∈ ({M ∈ Finset.univ | ¬ M.card ≤ 1}) with
            ¬ ((∀ p ∈ M, wedge u v p = 1) ∧
              (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
              M.biUnion pairSet ⊆ V.1), term M) = 0 := by
          refine Finset.sum_eq_zero fun M hM => ?_
          have hn := (Finset.mem_filter.mp hM).2
          exact dif_neg hn
        rw [hz, add_zero, Finset.filter_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨ha, hb, hc, hd⟩ => ⟨hb, hc, hd, by omega⟩,
          fun ⟨hb, hc, hd, ha⟩ => ⟨by omega, hb, hc, hd⟩⟩
      rw [h1]
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext M
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, ⟨hSV, _, hS4⟩, hw, hdisj, hbi⟩
          subst hbi
          have hc := card_of_isMatching (M := M) (S := M.biUnion pairSet) ⟨hdisj, rfl⟩
          exact ⟨hw, hdisj, hSV, by omega⟩
        · rintro ⟨hw, hdisj, hSV, hM2⟩
          have hc := card_of_isMatching (M := M) (S := M.biUnion pairSet) ⟨hdisj, rfl⟩
          exact ⟨M.biUnion pairSet, ⟨hSV, ⟨M.card, by omega⟩, by omega⟩, hw, hdisj, rfl⟩
      · intro S1 _ S2 _ hne
        refine Finset.disjoint_left.mpr fun M hM1 hM2 => ?_
        have h1' := (Finset.mem_filter.mp hM1).2.2.2
        have h2' := (Finset.mem_filter.mp hM2).2.2.2
        exact hne (h1'.symm.trans h2')
    rw [hfib]
    refine Finset.sum_eq_zero fun S hS => ?_
    rcases Finset.mem_filter.mp hS with ⟨hSV, hSe, hS4⟩
    have hSV' : S ⊆ V.1 := Finset.mem_powerset.mp hSV
    have hconst :
        (∑ M ∈ (Finset.univ : Finset (Finset (Pairs m))) with
            (∀ p ∈ M, wedge u v p = 1) ∧ isMatching M S, term M) =
          (∑ M ∈ (Finset.univ : Finset (Finset (Pairs m))) with
            (∀ p ∈ M, wedge u v p = 1) ∧ isMatching M S,
            x.f ⟨V.1 \ S, even_sdiff_of_even V S hSe hSV'⟩) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      rcases (Finset.mem_filter.mp hM).2 with ⟨hw, hdisj, hbi⟩
      have hcond : (∀ p ∈ M, wedge u v p = 1) ∧
          (∀ p1 ∈ M, ∀ p2 ∈ M, p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
          M.biUnion pairSet ⊆ V.1 := ⟨hw, hdisj, hbi.symm ▸ hSV'⟩
      dsimp only [term]; rw [dif_pos hcond]
      congr 1; apply Subtype.ext
      change V.1 \ M.biUnion pairSet = V.1 \ S; rw [hbi]
    rw [hconst]
    exact wedge_matching_cancel u v S hS4 _
  rw [hhigh, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not
    ({M ∈ Finset.univ | M.card ≤ 1}) (fun M => M.card = 0) term]
  have h0 : (∑ M ∈ ({M ∈ Finset.univ | M.card ≤ 1}) with M.card = 0, term M) = x.f V := by
    have hs : ({M ∈ ({M ∈ (Finset.univ : Finset (Finset (Pairs m))) | M.card ≤ 1}) |
        M.card = 0}) = {∅} := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
        Finset.mem_singleton, and_iff_right_iff_imp]; rintro rfl; simp
    rw [hs, Finset.sum_singleton]
    have hc : (∀ p ∈ (∅ : Finset (Pairs m)), wedge u v p = 1) ∧
        (∀ p1 ∈ (∅ : Finset (Pairs m)), ∀ p2 ∈ (∅ : Finset (Pairs m)),
          p1 ≠ p2 → Disjoint (pairSet p1) (pairSet p2)) ∧
        (∅ : Finset (Pairs m)).biUnion pairSet ⊆ V.1 := by simp
    dsimp only [term]; rw [dif_pos hc]
    congr 1; apply Subtype.ext; exact Finset.sdiff_empty
  have h1 : (∑ M ∈ ({M ∈ Finset.univ | M.card ≤ 1}) with ¬ M.card = 0, term M) =
      ∑ p : Pairs m, if wedge u v p = 1 then dPair p x.f V else 0 := by
    have hs : ({M ∈ ({M ∈ (Finset.univ : Finset (Finset (Pairs m))) | M.card ≤ 1}) |
        ¬ M.card = 0}) = (Finset.univ : Finset (Pairs m)).image (fun p => {p}) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hle, hne⟩ => ?_, ?_⟩
      · have h1 : M.card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨p, rfl⟩; simp
    rw [hs, Finset.sum_image (fun p1 _ p2 _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold term dPair
    simp only [Finset.mem_singleton, forall_eq, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      Finset.singleton_biUnion, true_and]
    by_cases hw : wedge u v p = 1 <;> by_cases hp : pairSet p ⊆ V.1
    · rw [dif_pos ⟨hw, hp⟩, if_pos hw, dif_pos hp]
    · rw [dif_neg (fun h => hp h.2), if_pos hw, dif_neg hp]
    · rw [dif_neg (fun h => hw h.1), if_neg hw]
    · rw [dif_neg (fun h => hw h.1), if_neg hw]
  rw [h0, h1]

/-! #### The quotient `Qm m`, co-induced group `Om m`, and separating words `wWord m` -/

private structure Qm (m : ℕ) where
  x : Fin (2 * m) → ZMod 2
  y : Pairs m → ZMod 2

private lemma Qm.ext {m : ℕ} {a b : Qm m} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

private lemma xmul_add_left {m : ℕ} (a b c : Fin (2 * m) → ZMod 2) :
    xmul (a + b) c = xmul a c + xmul b c := by
  funext p; exact add_mul _ _ _

private lemma xmul_add_right {m : ℕ} (a b c : Fin (2 * m) → ZMod 2) :
    xmul a (b + c) = xmul a b + xmul a c := by
  funext p; exact mul_add _ _ _

private lemma xmul_zero_left {m : ℕ} (c : Fin (2 * m) → ZMod 2) : xmul 0 c = 0 := by
  funext p; exact zero_mul _

private lemma xmul_zero_right {m : ℕ} (a : Fin (2 * m) → ZMod 2) : xmul a 0 = 0 := by
  funext p; exact mul_zero _

private instance (m : ℕ) : Group (Qm m) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.x + b.x, a.y + b.y + xmul a.x b.x⟩
  inv a := ⟨a.x, a.y + xmul a.x a.x⟩
  mul_assoc a b c := Qm.ext (add_assoc a.x b.x c.x) (funext fun p => by
    change (a.y p + b.y p + xmul a.x b.x p) + c.y p + xmul (a.x + b.x) c.x p =
      a.y p + (b.y p + c.y p + xmul b.x c.x p) + xmul a.x (b.x + c.x) p
    rw [xmul_add_left, xmul_add_right, Pi.add_apply, Pi.add_apply]; ring)
  one_mul a := Qm.ext (zero_add a.x) (funext fun p => by
    change 0 + a.y p + xmul 0 a.x p = a.y p
    rw [xmul_zero_left, Pi.zero_apply, zero_add, add_zero])
  mul_one a := Qm.ext (add_zero a.x) (funext fun p => by
    change a.y p + 0 + xmul a.x 0 p = a.y p
    rw [xmul_zero_right, Pi.zero_apply, add_zero, add_zero])
  inv_mul_cancel a := Qm.ext (funext fun i => zmod2_add_self (a.x i)) (funext fun p => by
    change (a.y p + xmul a.x a.x p) + a.y p + xmul a.x a.x p = 0
    have : (a.y p + xmul a.x a.x p) + a.y p + xmul a.x a.x p =
        (a.y p + a.y p) + (xmul a.x a.x p + xmul a.x a.x p) := by ring
    rw [this, zmod2_add_self, zmod2_add_self, add_zero])

private lemma qm_comm_eq {m : ℕ} (a b : Qm m) :
    a⁻¹ * b⁻¹ * a * b = ⟨0, wedge a.x b.x⟩ := by
  refine Qm.ext (funext fun i => ?_) (funext fun p => ?_)
  · change a.x i + b.x i + a.x i + b.x i = 0
    have : a.x i + b.x i + a.x i + b.x i = (a.x i + a.x i) + (b.x i + b.x i) := by ring
    rw [this, zmod2_add_self, zmod2_add_self, add_zero]
  · change ((a.y + xmul a.x a.x) + (b.y + xmul b.x b.x) + xmul a.x b.x +
      a.y + xmul (a.x + b.x) a.x + b.y + xmul (a.x + b.x + a.x) b.x) p = wedge a.x b.x p
    rw [xmul_add_left, xmul_add_left, xmul_add_left]
    simp only [Pi.add_apply]
    have : a.y p + xmul a.x a.x p + (b.y p + xmul b.x b.x p) + xmul a.x b.x p +
        a.y p + (xmul a.x a.x p + xmul b.x a.x p) + b.y p +
        (xmul a.x b.x p + xmul b.x b.x p + xmul a.x b.x p) =
      (a.y p + a.y p) + (b.y p + b.y p) + (xmul a.x a.x p + xmul a.x a.x p) +
        (xmul b.x b.x p + xmul b.x b.x p) + (xmul a.x b.x p + xmul a.x b.x p) +
        (xmul a.x b.x p + xmul b.x a.x p) := by ring
    rw [this, zmod2_add_self (a.y p), zmod2_add_self (b.y p), zmod2_add_self (xmul a.x a.x p),
      zmod2_add_self (xmul b.x b.x p), zmod2_add_self (xmul a.x b.x p)]
    simp only [xmul, wedge, zero_add, add_zero]; ring

private lemma qm_central_of_x_zero {m : ℕ} (a b : Qm m) (ha : a.x = 0) :
    b * a = a * b := by
  refine Qm.ext (add_comm b.x a.x) (funext fun p => ?_)
  change b.y p + a.y p + xmul b.x a.x p = a.y p + b.y p + xmul a.x b.x p
  rw [ha, xmul_zero_left, xmul_zero_right, Pi.zero_apply, add_zero, add_zero, add_comm]

private lemma qm_pow_four {m : ℕ} (a : Qm m) : a ^ 4 = 1 := by
  have hsq : a * a = ⟨0, xmul a.x a.x⟩ :=
    Qm.ext (funext fun i => zmod2_add_self (a.x i)) (funext fun p => by
      change a.y p + a.y p + xmul a.x a.x p = xmul a.x a.x p
      rw [zmod2_add_self, zero_add])
  have h4 : a ^ 4 = (a * a) * (a * a) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [h4, hsq]
  refine Qm.ext (zero_add 0) (funext fun p => ?_)
  change xmul a.x a.x p + xmul a.x a.x p + xmul 0 0 p = 0
  rw [zmod2_add_self, xmul_zero_left, Pi.zero_apply, add_zero]

private def qmEquiv (m : ℕ) : Qm m ≃ (Fin (2 * m) → ZMod 2) × (Pairs m → ZMod 2) where
  toFun a := (a.x, a.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (m : ℕ) : Fintype (Qm m) :=
  Fintype.ofEquiv _ (qmEquiv m).symm

private lemma card_qm (m : ℕ) :
    Fintype.card (Qm m) = 2 ^ (2 * m + Fintype.card (Pairs m)) := by
  rw [Fintype.card_congr (qmEquiv m), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← pow_add]

private abbrev Mtilde (m : ℕ) : Type := (Fin (2 * m) → ZMod 2) → Mm m

private noncomputable def omAct {m : ℕ} (q : Qm m) (s : ZMod 3) (F : Mtilde m) : Mtilde m :=
  fun t => alphaY (q.y + xmul q.x (q.x + t)) (scaleS s (F (q.x + t)))

private lemma omAct_one {m : ℕ} (F : Mtilde m) : omAct 1 0 F = F := by
  funext t
  change alphaY (0 + xmul 0 (0 + t)) (scaleS 0 (F (0 + t))) = F t
  rw [xmul_zero_left, add_zero, zero_add, scaleS_zero, alphaY_zero]

private lemma omAct_mul {m : ℕ} (hm3 : 3 ≤ m) (q1 q2 : Qm m) (s1 s2 : ZMod 3) (F : Mtilde m) :
    omAct (q1 * q2) (s1 + s2) F = omAct q1 s1 (omAct q2 s2 F) := by
  funext t
  simp only [omAct, scaleS_comm_alphaY, ← alphaY_add hm3, ← scaleS_add]
  have hxt : (q1 * q2).x + t = q2.x + (q1.x + t) := by
    funext i; change (q1.x i + q2.x i) + t i = q2.x i + (q1.x i + t i); ring
  have hcoc : (q1 * q2).y + xmul (q1 * q2).x ((q1 * q2).x + t) =
      (q1.y + xmul q1.x (q1.x + t)) + (q2.y + xmul q2.x (q2.x + (q1.x + t))) := by
    funext p
    change (q1.y p + q2.y p + xmul q1.x q2.x p) +
        xmul (q1.x + q2.x) ((q1.x + q2.x) + t) p =
      (q1.y p + xmul q1.x (q1.x + t) p) + (q2.y p + xmul q2.x (q2.x + (q1.x + t)) p)
    simp only [xmul, Pi.add_apply]
    have h2 : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
    have : q1.y p + q2.y p + q1.x p.1.1 * q2.x p.1.2 +
        (q1.x p.1.1 + q2.x p.1.1) * (q1.x p.1.2 + q2.x p.1.2 + t p.1.2) =
      q1.y p + q1.x p.1.1 * (q1.x p.1.2 + t p.1.2) +
        (q2.y p + q2.x p.1.1 * (q2.x p.1.2 + (q1.x p.1.2 + t p.1.2))) +
        (q1.x p.1.1 * q2.x p.1.2 + q1.x p.1.1 * q2.x p.1.2) := by ring
    rw [this, h2 (q1.x p.1.1 * q2.x p.1.2), add_zero]
  rw [hcoc, hxt]

private lemma omAct_mm_mul {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (q : Qm m) (s : ZMod 3)
    (F1 F2 : Mtilde m) : omAct q s (F1 * F2) = omAct q s F1 * omAct q s F2 := by
  funext t
  simp only [omAct, Pi.mul_apply, scaleS_mul, alphaY_mul hm hm3]

private lemma omAct_mm_one {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (q : Qm m) (s : ZMod 3) :
    omAct q s (1 : Mtilde m) = 1 := by
  have h := omAct_mm_mul hm hm3 q s 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

private lemma omAct_mm_inv {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (q : Qm m) (s : ZMod 3)
    (F : Mtilde m) : omAct q s F⁻¹ = (omAct q s F)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← omAct_mm_mul hm hm3, inv_mul_cancel, omAct_mm_one hm hm3]

private structure OddGe3 where
  val : ℕ
  hodd : Odd val
  hge : 3 ≤ val

private structure Om (M : OddGe3) where
  F : Mtilde M.val
  q : Qm M.val
  s : ZMod 3

private lemma Om.ext {M : OddGe3} {a b : Om M} (hF : a.F = b.F) (hq : a.q = b.q)
    (hs : a.s = b.s) : a = b := by
  cases a; cases b; cases hF; cases hq; cases hs; rfl

private noncomputable instance (M : OddGe3) : Group (Om M) where
  one := ⟨1, 1, 0⟩
  mul a b := ⟨a.F * omAct a.q a.s b.F, a.q * b.q, a.s + b.s⟩
  inv a := ⟨omAct a.q⁻¹ (-a.s) a.F⁻¹, a.q⁻¹, -a.s⟩
  mul_assoc a b c := Om.ext
    (by
      change (a.F * omAct a.q a.s b.F) * omAct (a.q * b.q) (a.s + b.s) c.F =
        a.F * omAct a.q a.s (b.F * omAct b.q b.s c.F)
      rw [omAct_mm_mul M.hodd M.hge, ← omAct_mul M.hge, mul_assoc])
    (mul_assoc a.q b.q c.q) (add_assoc a.s b.s c.s)
  one_mul a := Om.ext
    (by change (1 : Mtilde M.val) * omAct 1 0 a.F = a.F; rw [omAct_one, one_mul])
    (one_mul a.q) (zero_add a.s)
  mul_one a := Om.ext
    (by change a.F * omAct a.q a.s 1 = a.F; rw [omAct_mm_one M.hodd M.hge, mul_one])
    (mul_one a.q) (add_zero a.s)
  inv_mul_cancel a := Om.ext
    (by
      change omAct a.q⁻¹ (-a.s) a.F⁻¹ * omAct a.q⁻¹ (-a.s) a.F = 1
      rw [← omAct_mm_mul M.hodd M.hge, inv_mul_cancel, omAct_mm_one M.hodd M.hge])
    (inv_mul_cancel a.q) (neg_add_cancel a.s)

private lemma om_mul_F {M : OddGe3} (a b : Om M) : (a * b).F = a.F * omAct a.q a.s b.F := rfl
private lemma om_mul_q {M : OddGe3} (a b : Om M) : (a * b).q = a.q * b.q := rfl
private lemma om_mul_s {M : OddGe3} (a b : Om M) : (a * b).s = a.s + b.s := rfl
private lemma om_one_F {M : OddGe3} : (1 : Om M).F = 1 := rfl
private lemma om_one_q {M : OddGe3} : (1 : Om M).q = 1 := rfl
private lemma om_one_s {M : OddGe3} : (1 : Om M).s = 0 := rfl

private lemma om_mtilde_mul {M : OddGe3} (F1 F2 : Mtilde M.val) :
    (⟨F1, 1, 0⟩ : Om M) * ⟨F2, 1, 0⟩ = ⟨F1 * F2, 1, 0⟩ :=
  Om.ext (by rw [om_mul_F, omAct_one]) (one_mul 1) (add_zero 0)

private lemma om_mtilde_inv {M : OddGe3} (F1 : Mtilde M.val) :
    (⟨F1, 1, 0⟩ : Om M)⁻¹ = ⟨F1⁻¹, 1, 0⟩ :=
  inv_eq_of_mul_eq_one_right (by rw [om_mtilde_mul, mul_inv_cancel]; rfl)

private lemma om_pow_q {M : OddGe3} (g : Om M) (n : ℕ) : (g ^ n).q = g.q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, om_mul_q, ih]

private lemma om_pow_s {M : OddGe3} (g : Om M) (n : ℕ) : (g ^ n).s = n • g.s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, succ_nsmul, om_mul_s, ih]

private lemma om_pow_of_qs_one {M : OddGe3} (g : Om M) (hq : g.q = 1) (hs : g.s = 0) (n : ℕ) :
    g ^ n = ⟨g.F ^ n, 1, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine Om.ext ?_ (by rw [om_mul_q, one_mul, hq]) (by rw [om_mul_s, zero_add, hs])
    rw [om_mul_F, omAct_one, pow_succ]

private lemma om_pow_48 {M : OddGe3} (g : Om M) : g ^ 48 = 1 := by
  have hq12 : (g ^ 12).q = 1 := by
    rw [om_pow_q, show (12 : ℕ) = 4 * 3 from rfl, pow_mul, qm_pow_four, one_pow]
  have hs12 : (g ^ 12).s = 0 := by
    rw [om_pow_s, nsmul_eq_mul]
    have h0 : ((12 : ℕ) : ZMod 3) = 0 := rfl
    rw [h0, zero_mul]
  rw [show (48 : ℕ) = 12 * 4 from rfl, pow_mul, om_pow_of_qs_one (g ^ 12) hq12 hs12 4]
  refine Om.ext ?_ rfl rfl
  funext t; exact mm_pow_four _

private def omTopHom (M : OddGe3) : Om M →* Qm M.val × Multiplicative (ZMod 3) where
  toFun g := (g.q, Multiplicative.ofAdd g.s)
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma omTop_pow_12 {M : OddGe3} (p : Qm M.val × Multiplicative (ZMod 3)) :
    p ^ 12 = 1 := by
  apply Prod.ext
  · change p.1 ^ 12 = 1
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, qm_pow_four, one_pow]
  · change Multiplicative.ofAdd ((12 : ℕ) • Multiplicative.toAdd p.2) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, show ((12 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]

private def omEquiv (M : OddGe3) : Om M ≃ Mtilde M.val × Qm M.val × ZMod 3 where
  toFun g := (g.F, g.q, g.s)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (M : OddGe3) : Fintype (Om M) :=
  Fintype.ofEquiv _ (omEquiv M).symm

private lemma card_om_eq (M : OddGe3) :
    ∃ E : ℕ, Fintype.card (Om M) = 2 ^ E * 3 := by
  refine ⟨2 ^ (2 * M.val) * (2 * Fintype.card (Evens M.val) + 2) +
    (2 * M.val + Fintype.card (Pairs M.val)), ?_⟩
  rw [Fintype.card_congr (omEquiv M), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, card_mm, card_qm, ZMod.card, ZMod.card,
    Fintype.card_fin, ← pow_mul, mul_comm (2 * Fintype.card (Evens M.val) + 2),
    ← mul_assoc, ← pow_add]

private lemma coprime_five_card_om (M : OddGe3) : Nat.Coprime 5 (Fintype.card (Om M)) := by
  rcases card_om_eq M with ⟨E, hE⟩
  rw [hE]
  exact ((by norm_num : Nat.Coprime 5 2).pow_right E).mul_right (by norm_num : Nat.Coprime 5 3)

private lemma card_om_le (M : OddGe3) :
    Fintype.card (Om M) ≤ 2 ^ (2 ^ (4 * M.val + 2)) := by
  have hm3 : 3 ≤ M.val := M.hge
  have hev : Fintype.card (Evens M.val) ≤ 2 ^ (2 * M.val) := by
    calc Fintype.card (Evens M.val)
        ≤ Fintype.card (Finset (Fin (2 * M.val))) := Fintype.card_subtype_le _
      _ = 2 ^ (2 * M.val) := by rw [Fintype.card_finset, Fintype.card_fin]
  have hpr : Fintype.card (Pairs M.val) ≤ 4 * M.val ^ 2 := by
    calc Fintype.card (Pairs M.val)
        ≤ Fintype.card (Fin (2 * M.val) × Fin (2 * M.val)) := Fintype.card_subtype_le _
      _ = 4 * M.val ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin]; ring
  rw [Fintype.card_congr (omEquiv M), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, card_mm, card_qm, ZMod.card, ZMod.card,
    Fintype.card_fin, ← pow_mul, ← mul_assoc, ← pow_add]
  calc 2 ^ ((2 * Fintype.card (Evens M.val) + 2) * 2 ^ (2 * M.val) +
          (2 * M.val + Fintype.card (Pairs M.val))) * 3
      ≤ 2 ^ ((2 * Fintype.card (Evens M.val) + 2) * 2 ^ (2 * M.val) +
          (2 * M.val + Fintype.card (Pairs M.val))) * 2 ^ 2 :=
        Nat.mul_le_mul_left _ (by norm_num)
    _ = 2 ^ ((2 * Fintype.card (Evens M.val) + 2) * 2 ^ (2 * M.val) +
          (2 * M.val + Fintype.card (Pairs M.val)) + 2) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 ^ (4 * M.val + 2)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : (2 * Fintype.card (Evens M.val) + 2) * 2 ^ (2 * M.val) ≤
            2 * 2 ^ (4 * M.val) + 2 * 2 ^ (2 * M.val) := by
          have : 2 ^ (2 * M.val) * 2 ^ (2 * M.val) = 2 ^ (4 * M.val) := by
            rw [← pow_add]; congr 1; omega
          nlinarith
        have h2 : 4 * M.val ^ 2 + 2 * M.val + 2 ≤ 2 ^ (4 * M.val) := by
          have haux : ∀ n : ℕ, 3 ≤ n → 4 * n ^ 2 + 2 * n + 2 ≤ 2 ^ (4 * n) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              have he : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
                rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; ring
              rw [he]; nlinarith
          exact haux M.val hm3
        have h3 : 2 * 2 ^ (2 * M.val) ≤ 2 ^ (4 * M.val) := by
          rw [show 2 * 2 ^ (2 * M.val) = 2 ^ (2 * M.val + 1) by ring]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ (4 * M.val + 2) = 4 * 2 ^ (4 * M.val) := by
          rw [pow_add]; ring
        omega

private def fgComm (a b : FreeGroup ℕ) : FreeGroup ℕ := a⁻¹ * b⁻¹ * a * b

private def fgG0 : FreeGroup ℕ := fgComm (FreeGroup.of 0) (FreeGroup.of 1 ^ 4)

private def fgH : ℕ → FreeGroup ℕ
  | 0 => fgG0
  | r + 1 => fgComm (fgH r) (fgComm (FreeGroup.of (2 + 2 * r)) (FreeGroup.of (3 + 2 * r)))

private def wWord (m : ℕ) : FreeGroup ℕ := fgComm (fgH m) fgG0

private lemma om_comm_mtilde_general {M : OddGe3} (h : Mtilde M.val) (c : Om M)
    (hcq : ∃ y, c.q = ⟨0, y⟩) (hcs : c.s = 0) :
    ∃ y : Pairs M.val → ZMod 2, c.q = ⟨0, y⟩ ∧
      ∃ F' : Mtilde M.val,
        (⟨h, 1, 0⟩ : Om M)⁻¹ * c⁻¹ * ⟨h, 1, 0⟩ * c = ⟨F', 1, 0⟩ ∧
        ∀ t V, (F' t).f V = (h t).f V + (alphaY y (h t)).f V := by
  rcases hcq with ⟨y, hy⟩
  refine ⟨y, hy, ?_⟩
  have hsplit : c = ⟨c.F, 1, 0⟩ * ⟨1, ⟨0, y⟩, 0⟩ :=
    Om.ext (by rw [om_mul_F, omAct_one, mul_one])
      (by rw [om_mul_q, one_mul, hy]) (by rw [om_mul_s, add_zero, hcs])
  let g : Om M := (⟨h, 1, 0⟩ : Om M)⁻¹ * c⁻¹ * ⟨h, 1, 0⟩ * c
  refine ⟨g.F, ?_, ?_⟩
  · have hgq : g.q = 1 := by
      simp only [g, om_mul_q]
      change (⟨h, 1, 0⟩ : Om M)⁻¹.q * c.q⁻¹ * 1 * c.q = 1
      rw [om_mtilde_inv]; group
    have hgs : g.s = 0 := by
      change (⟨h, 1, 0⟩ : Om M)⁻¹.s + -c.s + 0 + c.s = 0
      rw [om_mtilde_inv]; abel
    exact Om.ext rfl hgq hgs
  · intro t V
    have hcinv : c⁻¹ = ⟨1, ⟨0, y⟩, 0⟩⁻¹ * ⟨c.F, 1, 0⟩⁻¹ := by
      conv_lhs => rw [hsplit]
      rw [mul_inv_rev]
    have hyinv : (⟨1, ⟨0, y⟩, 0⟩ : Om M)⁻¹ = ⟨1, ⟨0, y⟩, 0⟩ := by
      apply inv_eq_of_mul_eq_one_right
      refine Om.ext (by rw [om_mul_F, omAct_mm_one M.hodd M.hge, mul_one]; rfl)
        (Qm.ext (add_zero 0) (funext fun p => by
          change y p + y p + xmul 0 0 p = 0
          rw [zmod2_add_self, xmul_zero_left, Pi.zero_apply, add_zero]))
        (add_zero 0)
    have hg_eq : g = ⟨h⁻¹, 1, 0⟩ * (⟨1, ⟨0, y⟩, 0⟩ *
        ⟨c.F⁻¹ * h * c.F, 1, 0⟩ * ⟨1, ⟨0, y⟩, 0⟩) := by
      have hm1 : (⟨c.F⁻¹, 1, 0⟩ : Om M) * ⟨h, 1, 0⟩ * ⟨c.F, 1, 0⟩ =
          ⟨c.F⁻¹ * h * c.F, 1, 0⟩ := by
        rw [om_mtilde_mul, om_mtilde_mul]
      calc g = ⟨h, 1, 0⟩⁻¹ * (⟨1, ⟨0, y⟩, 0⟩⁻¹ *
            (⟨c.F, 1, 0⟩⁻¹ * ⟨h, 1, 0⟩ * ⟨c.F, 1, 0⟩) * ⟨1, ⟨0, y⟩, 0⟩) := by
            dsimp only [g]; rw [hcinv]; nth_rw 2 [hsplit]; group
        _ = _ := by rw [om_mtilde_inv h, hyinv, om_mtilde_inv c.F, hm1]
    have hcf_f : ∀ t', ((c.F⁻¹ * h * c.F) t').f = (h t').f := fun t' => by
      simp only [Pi.mul_apply, Pi.inv_apply, mm_mul_f, mm_inv_f]
      have : (c.F t').f + (h t').f + (c.F t').f =
          (h t').f + ((c.F t').f + (c.F t').f) := by abel
      rw [this, evens_f_add_self, add_zero]
    have hconj_F : (⟨1, ⟨0, y⟩, 0⟩ * (⟨c.F⁻¹ * h * c.F, 1, 0⟩ : Om M) * ⟨1, ⟨0, y⟩, 0⟩).F t =
        alphaY y ((c.F⁻¹ * h * c.F) t) := by
      simp only [om_mul_F, omAct_mm_one M.hodd M.hge, mul_one, one_mul, omAct,
        xmul_zero_left, add_zero, zero_add, scaleS_zero]
    have halpha_f : (alphaY y ((c.F⁻¹ * h * c.F) t)).f = (alphaY y (h t)).f := by
      set u := (c.F⁻¹ * h * c.F) t
      have hsame : u = h t * ⟨0, u.z + (h t).z⟩ := by
        refine Mm.ext (by rw [mm_mul_f, add_zero]; exact hcf_f t) ?_
        simp only [mm_mul_z, betaForm_zero_right, add_zero]
        have : (h t).z + (u.z + (h t).z) = u.z + ((h t).z + (h t).z) := by ring
        rw [this, f4_add_self, add_zero]
      rw [hsame, alphaY_mul M.hodd M.hge, mm_mul_f]
      have hz0 : ∀ z0 : F4, (alphaY y (⟨0, z0⟩ : Mm M.val)).f = 0 := by
        intro z0
        unfold alphaY
        induction pairsEnum M.val with
        | nil => rfl
        | cons p ps ih =>
          simp only [alphaList_cons]
          split_ifs
          · change (alphaList ps y ⟨0, z0⟩).f + dPair p (alphaList ps y ⟨0, z0⟩).f = 0
            rw [ih, zero_add]; funext U; simp [dPair]
          · exact ih
      rw [hz0, add_zero]
    have hgf : g.F t = (h t)⁻¹ * alphaY y ((c.F⁻¹ * h * c.F) t) := by
      rw [hg_eq, om_mul_F, omAct_one, Pi.mul_apply, hconj_F]; rfl
    rw [hgf, mm_mul_f, mm_inv_f, halpha_f]; rfl

private lemma om_inv_q {M : OddGe3} (a : Om M) : a⁻¹.q = a.q⁻¹ := rfl
private lemma om_inv_s {M : OddGe3} (a : Om M) : a⁻¹.s = -a.s := rfl

private lemma lift_fgG0_mtilde {M : OddGe3} (ν : ℕ → Om M) :
    (FreeGroup.lift ν fgG0).q = 1 ∧ (FreeGroup.lift ν fgG0).s = 0 := by
  have he : FreeGroup.lift ν fgG0 = (ν 0)⁻¹ * ((ν 1) ^ 4)⁻¹ * ν 0 * (ν 1) ^ 4 := by
    simp [fgG0, fgComm]
  have hq4 : ((ν 1) ^ 4).q = 1 := by rw [om_pow_q, qm_pow_four]
  rw [he]
  refine ⟨?_, ?_⟩
  · simp only [om_mul_q, om_inv_q, hq4]; group
  · simp only [om_mul_s, om_inv_s]; abel

private lemma lift_fgH_expansion {M : OddGe3} (ν : ℕ → Om M) (r : ℕ) :
    let g0 := FreeGroup.lift ν fgG0
    let hr := FreeGroup.lift ν (fgH r)
    hr.q = 1 ∧ hr.s = 0 ∧
      ∀ t : Fin (2 * M.val) → ZMod 2,
        ∃ coef : {S : Finset (Fin (2 * M.val)) // S.card = 2 * r} → ZMod 2,
          ∀ V : Evens M.val,
            (hr.F t).f V =
              ∑ S : {S : Finset (Fin (2 * M.val)) // S.card = 2 * r},
                if h : coef S = 1 ∧ S.1 ⊆ V.1 then
                  (g0.F t).f ⟨V.1 \ S.1, even_sdiff_of_even V S.1 ⟨r, by omega⟩ h.2⟩
                else 0 := by
  classical
  induction r with
  | zero =>
    rcases lift_fgG0_mtilde ν with ⟨hq, hs⟩
    refine ⟨hq, hs, fun t => ⟨fun _ => 1, fun V => ?_⟩⟩
    have huniq : ∀ S : {S : Finset (Fin (2 * M.val)) // S.card = 2 * 0},
        S = ⟨∅, Finset.card_empty⟩ := fun S =>
      Subtype.ext (Finset.card_eq_zero.mp S.2)
    rw [Finset.sum_eq_single ⟨∅, Finset.card_empty⟩
      (fun S _ hne => absurd (huniq S) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hc : (1 : ZMod 2) = 1 ∧ (∅ : Finset (Fin (2 * M.val))) ⊆ V.1 :=
      ⟨rfl, Finset.empty_subset _⟩
    rw [dif_pos hc]
    congr 1; apply Subtype.ext; exact Finset.sdiff_empty.symm
  | succ r ih =>
    rcases ih with ⟨hq, hs, hcoef⟩
    set hr := FreeGroup.lift ν (fgH r)
    set a := ν (2 + 2 * r)
    set b := ν (3 + 2 * r)
    set cr := a⁻¹ * b⁻¹ * a * b
    have hhr_eq : hr = ⟨hr.F, 1, 0⟩ := Om.ext rfl hq hs
    have hcr_q : cr.q = ⟨0, wedge a.q.x b.q.x⟩ := qm_comm_eq a.q b.q
    have hcr_s : cr.s = 0 := by change -a.s + -b.s + a.s + b.s = 0; abel
    have hstep : FreeGroup.lift ν (fgH (r + 1)) = hr⁻¹ * cr⁻¹ * hr * cr := by
      simp [fgH, fgComm, hr, cr, a, b]
    rcases om_comm_mtilde_general hr.F cr ⟨wedge a.q.x b.q.x, hcr_q⟩ hcr_s with
      ⟨y, hy, F', hF'eq, hF'f⟩
    have hyw : y = wedge a.q.x b.q.x := by
      have := hcr_q.symm.trans hy
      exact (Qm.mk.inj this).2.symm
    rw [hstep, hhr_eq, hF'eq]
    refine ⟨rfl, rfl, fun t => ?_⟩
    rcases hcoef t with ⟨coef, hct⟩
    let coef' : {T : Finset (Fin (2 * M.val)) // T.card = 2 * (r + 1)} → ZMod 2 :=
      fun T => ∑ p : Pairs M.val,
        if hp : y p = 1 ∧ pairSet p ⊆ T.1 then
          coef ⟨T.1 \ pairSet p, by
            rw [Finset.card_sdiff_of_subset hp.2, card_pairSet, T.2]; omega⟩
        else 0
    refine ⟨coef', fun V => ?_⟩
    rw [hF'f t V, hyw, alphaY_wedge_f, ← add_assoc, f4_add_self, zero_add, ← hyw]
    have hsum1 :
        (∑ p : Pairs M.val, if y p = 1 then dPair p (hr.F t).f V else 0) =
          ∑ p : Pairs M.val,
            ∑ S : {S : Finset (Fin (2 * M.val)) // S.card = 2 * r},
              if h : y p = 1 ∧ coef S = 1 ∧ Disjoint S.1 (pairSet p) ∧
                  S.1 ∪ pairSet p ⊆ V.1 then
                ((FreeGroup.lift ν fgG0).F t).f ⟨V.1 \ (S.1 ∪ pairSet p),
                  even_sdiff_of_even V _ ⟨r + 1, by
                    rw [Finset.card_union_of_disjoint h.2.2.1, S.2, card_pairSet]; omega⟩
                  h.2.2.2⟩
              else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hyp : y p = 1
      · simp only [hyp, true_and, ↓reduceIte, dPair]
        by_cases hpV : pairSet p ⊆ V.1
        · simp only [hpV, ↓reduceDIte, hct ⟨V.1 \ pairSet p, even_sdiff_pairSet V p hpV⟩]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hiff : S.1 ⊆ V.1 \ pairSet p ↔
              Disjoint S.1 (pairSet p) ∧ S.1 ∪ pairSet p ⊆ V.1 := by
            rw [Finset.subset_sdiff, Finset.union_subset_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1, hpV⟩, fun ⟨h2, h1, _⟩ => ⟨h1, h2⟩⟩
          by_cases hcS : coef S = 1 <;> by_cases hSsub : S.1 ⊆ V.1 \ pairSet p
          · have hr' := hiff.mp hSsub
            have hL : coef S = 1 ∧ S.1 ⊆ V.1 \ pairSet p := ⟨hcS, hSsub⟩
            have hR : coef S = 1 ∧ Disjoint S.1 (pairSet p) ∧ S.1 ∪ pairSet p ⊆ V.1 :=
              ⟨hcS, hr'.1, hr'.2⟩
            rw [dif_pos hL, dif_pos hR]
            congr 1; apply Subtype.ext
            change (V.1 \ pairSet p) \ S.1 = V.1 \ (S.1 ∪ pairSet p)
            rw [sdiff_sdiff_left, Finset.sup_eq_union, Finset.union_comm]
          · have hnr : ¬ (Disjoint S.1 (pairSet p) ∧ S.1 ∪ pairSet p ⊆ V.1) :=
              fun h => hSsub (hiff.mpr h)
            have hnr' : ¬ (coef S = 1 ∧ Disjoint S.1 (pairSet p) ∧ S.1 ∪ pairSet p ⊆ V.1) :=
              fun h => hnr h.2
            rw [dif_neg (fun h : coef S = 1 ∧ S.1 ⊆ V.1 \ pairSet p => hSsub h.2), dif_neg hnr']
          · simp [hcS]
          · simp [hcS]
        · simp only [hpV, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun S _ => ?_
          split_ifs with h
          · exact absurd (Finset.subset_union_right.trans h.2.2) hpV
          · rfl
      · simp only [hyp, false_and, ↓reduceIte, ↓reduceDIte, Finset.sum_const_zero]
    rw [hsum1]
    have hgroup : ∀ T : {T : Finset (Fin (2 * M.val)) // T.card = 2 * (r + 1)},
        (if h : coef' T = 1 ∧ T.1 ⊆ V.1 then
          ((FreeGroup.lift ν fgG0).F t).f
            ⟨V.1 \ T.1, even_sdiff_of_even V T.1 ⟨r + 1, by omega⟩ h.2⟩
        else 0) =
        ∑ p : Pairs M.val,
          if hp : pairSet p ⊆ T.1 then
            if h2 : y p = 1 ∧
                coef ⟨T.1 \ pairSet p, by
                  rw [Finset.card_sdiff_of_subset hp, card_pairSet, T.2]; omega⟩ = 1 ∧
                T.1 ⊆ V.1 then
              ((FreeGroup.lift ν fgG0).F t).f
                ⟨V.1 \ T.1, even_sdiff_of_even V T.1 ⟨r + 1, by omega⟩ h2.2.2⟩
            else 0
          else 0 := by
      intro T
      by_cases hTV : T.1 ⊆ V.1
      · set val : F4 := ((FreeGroup.lift ν fgG0).F t).f
          ⟨V.1 \ T.1, even_sdiff_of_even V T.1 ⟨r + 1, by omega⟩ hTV⟩
        have hparity : ∀ (s : Finset (Pairs M.val)) (g : Pairs M.val → ZMod 2),
            (if (∑ p ∈ s, g p) = 1 then val else 0) =
              ∑ p ∈ s, if g p = 1 then val else 0 := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert q qs hqn ihs =>
            rw [Finset.sum_insert hqn, Finset.sum_insert hqn, ← ihs]
            rcases zmod2_eq_zero_or_one (g q) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (∑ p ∈ qs, g p) with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
              simp [h1, h2, h11, f4_add_self]
        have hp := hparity Finset.univ (fun p =>
          if hp : y p = 1 ∧ pairSet p ⊆ T.1 then
            coef ⟨T.1 \ pairSet p, by
              rw [Finset.card_sdiff_of_subset hp.2, card_pairSet, T.2]; omega⟩
          else 0)
        have hL : (if h : coef' T = 1 ∧ T.1 ⊆ V.1 then
            ((FreeGroup.lift ν fgG0).F t).f
              ⟨V.1 \ T.1, even_sdiff_of_even V T.1 ⟨r + 1, by omega⟩ h.2⟩
            else 0) = if coef' T = 1 then val else 0 := by
          by_cases hc : coef' T = 1
          · rw [dif_pos ⟨hc, hTV⟩, if_pos hc]
          · rw [dif_neg (fun h => hc h.1), if_neg hc]
        rw [hL, hp]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h2 : pairSet p ⊆ T.1 <;> by_cases h1 : y p = 1
        · rw [dif_pos h2]
          have h12 : y p = 1 ∧ pairSet p ⊆ T.1 := ⟨h1, h2⟩
          rw [dif_pos h12]
          by_cases h3 : coef ⟨T.1 \ pairSet p, by
              rw [Finset.card_sdiff_of_subset h2, card_pairSet, T.2]; omega⟩ = 1
          · rw [if_pos h3, dif_pos ⟨h1, h3, hTV⟩]
          · rw [if_neg h3, dif_neg (fun h => h3 h.2.1)]
        · rw [dif_pos h2, dif_neg (fun h : y p = 1 ∧ pairSet p ⊆ T.1 => h1 h.1),
            if_neg zero_ne_one, dif_neg (fun h => h1 h.1)]
        · rw [dif_neg h2, dif_neg (fun h : y p = 1 ∧ pairSet p ⊆ T.1 => h2 h.2),
            if_neg zero_ne_one]
        · rw [dif_neg h2, dif_neg (fun h : y p = 1 ∧ pairSet p ⊆ T.1 => h2 h.2),
            if_neg zero_ne_one]
      · simp [hTV]
    have hgr := Finset.sum_congr (s₁ := Finset.univ) rfl fun T _ => hgroup T
    rw [hgr]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsplit_S := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : {S : Finset (Fin (2 * M.val)) // S.card = 2 * r} => Disjoint S.1 (pairSet p))
      (fun S => if h : y p = 1 ∧ coef S = 1 ∧ Disjoint S.1 (pairSet p) ∧
          S.1 ∪ pairSet p ⊆ V.1 then
        ((FreeGroup.lift ν fgG0).F t).f
          ⟨V.1 \ (S.1 ∪ pairSet p), even_sdiff_of_even V _ ⟨r + 1, by
            rw [Finset.card_union_of_disjoint h.2.2.1, S.2, card_pairSet]; omega⟩ h.2.2.2⟩
      else (0 : F4))).symm
    rw [hsplit_S]
    have hzS : (∑ S ∈ Finset.univ with ¬ Disjoint S.1 (pairSet p),
        if h : y p = 1 ∧ coef S = 1 ∧ Disjoint S.1 (pairSet p) ∧
            S.1 ∪ pairSet p ⊆ V.1 then
          ((FreeGroup.lift ν fgG0).F t).f
            ⟨V.1 \ (S.1 ∪ pairSet p), even_sdiff_of_even V _ ⟨r + 1, by
              rw [Finset.card_union_of_disjoint h.2.2.1, S.2, card_pairSet]; omega⟩ h.2.2.2⟩
        else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [(Finset.mem_filter.mp hS).2]
    rw [hzS, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : {T : Finset (Fin (2 * M.val)) // T.card = 2 * (r + 1)} => pairSet p ⊆ T.1)]
    have hzT : (∑ T ∈ (Finset.univ : Finset {T : Finset (Fin (2 * M.val)) //
          T.card = 2 * (r + 1)}) with ¬ pairSet p ⊆ T.1,
        if hp : pairSet p ⊆ T.1 then
          if h2 : y p = 1 ∧
              coef ⟨T.1 \ pairSet p, by
                rw [Finset.card_sdiff_of_subset hp, card_pairSet, T.2]; omega⟩ = 1 ∧
              T.1 ⊆ V.1 then
            ((FreeGroup.lift ν fgG0).F t).f
              ⟨V.1 \ T.1, even_sdiff_of_even V T.1 ⟨r + 1, by omega⟩ h2.2.2⟩
          else 0
        else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => dif_neg (Finset.mem_filter.mp hT).2
    rw [hzT, add_zero]
    refine Finset.sum_bij
      (fun T hT => ⟨T.1 \ pairSet p, by
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hT).2, card_pairSet, T.2]; omega⟩)
      (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩)
      (fun T1 hT1 T2 hT2 heq => Subtype.ext <| by
        have h1 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT1).2
        have h2 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT2).2
        have hs : T1.1 \ pairSet p = T2.1 \ pairSet p := congr_arg Subtype.val heq
        rw [← h1, ← h2, hs])
      (fun S hS => by
        have hd := (Finset.mem_filter.mp hS).2
        refine ⟨⟨S.1 ∪ pairSet p, by
            rw [Finset.card_union_of_disjoint hd, S.2, card_pairSet]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
          Subtype.ext (Finset.union_sdiff_cancel_right hd)⟩)
      (fun T hT => by
        have hs := (Finset.mem_filter.mp hT).2
        have hd : Disjoint (T.1 \ pairSet p) (pairSet p) := Finset.sdiff_disjoint
        have hu : (T.1 \ pairSet p) ∪ pairSet p = T.1 := Finset.sdiff_union_of_subset hs
        rw [dif_pos hs]
        by_cases h1 : y p = 1 <;>
          by_cases h2 : coef ⟨T.1 \ pairSet p, by
            rw [Finset.card_sdiff_of_subset hs, card_pairSet, T.2]; omega⟩ = 1 <;>
          by_cases h3 : T.1 ⊆ V.1
        · have hL : y p = 1 ∧
              coef ⟨T.1 \ pairSet p, by
                rw [Finset.card_sdiff_of_subset hs, card_pairSet, T.2]; omega⟩ = 1 ∧
              T.1 ⊆ V.1 := ⟨h1, h2, h3⟩
          have hR : y p = 1 ∧
              coef ⟨T.1 \ pairSet p, by
                rw [Finset.card_sdiff_of_subset hs, card_pairSet, T.2]; omega⟩ = 1 ∧
              Disjoint (T.1 \ pairSet p) (pairSet p) ∧
              (T.1 \ pairSet p) ∪ pairSet p ⊆ V.1 := ⟨h1, h2, hd, hu.symm ▸ h3⟩
          rw [dif_pos hL, dif_pos hR]
          exact congr_arg ((FreeGroup.lift ν fgG0).F t).f
            (Subtype.ext (congr_arg (V.1 \ ·) hu.symm))
        all_goals simp [h1, h2, h3, hu])

private lemma wWord_eq_one_of_ne (m : ℕ) (M : OddGe3) (hne : m ≠ M.val) (ν : ℕ → Om M) :
    FreeGroup.lift ν (wWord m) = 1 := by
  classical
  rcases lift_fgG0_mtilde ν with ⟨hgq, hgs⟩
  rcases lift_fgH_expansion ν m with ⟨hhq, hhs, hcoef⟩
  set g0 := FreeGroup.lift ν fgG0
  set hm := FreeGroup.lift ν (fgH m)
  have hg0 : g0 = ⟨g0.F, 1, 0⟩ := Om.ext rfl hgq hgs
  have hhm : hm = ⟨hm.F, 1, 0⟩ := Om.ext rfl hhq hhs
  have hcomm : FreeGroup.lift ν (wWord m) =
      ⟨fun t => (hm.F t)⁻¹ * (g0.F t)⁻¹ * (hm.F t) * (g0.F t), 1, 0⟩ := by
    have he : FreeGroup.lift ν (wWord m) = hm⁻¹ * g0⁻¹ * hm * g0 := by
      simp [wWord, fgComm, hm, g0]
    rw [he]
    nth_rw 1 [hhm]; nth_rw 2 [hhm]; nth_rw 1 [hg0]; nth_rw 2 [hg0]
    rw [om_mtilde_inv, om_mtilde_inv, om_mtilde_mul, om_mtilde_mul, om_mtilde_mul]; rfl
  rw [hcomm]
  refine Om.ext ?_ rfl rfl
  funext t
  change (hm.F t)⁻¹ * (g0.F t)⁻¹ * (hm.F t) * (g0.F t) = 1
  rw [mm_comm_eq M.hodd]
  rcases hcoef t with ⟨coef, hct⟩
  refine Mm.ext rfl ?_
  change (∑ V : Evens M.val, (hm.F t).f V * (g0.F t).f (evensComp V)) = 0
  simp_rw [hct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case `m < M.val`: `Sᶜ` is nonempty, so complementary pairs `{U, (U ∪ S)ᶜ}` cancel
    by_cases hcS : coef S = 1
    · simp only [hcS, true_and]
      have hcomp_ne : S.1ᶜ.Nonempty := by
        rw [← Finset.card_pos]
        have : S.1.card + S.1ᶜ.card = 2 * M.val := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        have := S.2
        omega
      rcases hcomp_ne with ⟨i0, hi0⟩
      let e : Evens M.val ≃ Evens M.val :=
        { toFun := fun V =>
            if h : S.1 ⊆ V.1 then
              ⟨(V.1 \ S.1)ᶜ, by
                have h1 := even_sdiff_of_even V S.1 ⟨m, by have := S.2; omega⟩ h
                exact (evensComp ⟨V.1 \ S.1, h1⟩).2⟩
            else V
          invFun := fun V =>
            if h : S.1 ⊆ V.1 then
              ⟨(V.1 \ S.1)ᶜ, by
                have h1 := even_sdiff_of_even V S.1 ⟨m, by have := S.2; omega⟩ h
                exact (evensComp ⟨V.1 \ S.1, h1⟩).2⟩
            else V
          left_inv := fun V => by
            by_cases h : S.1 ⊆ V.1
            · have hs' : S.1 ⊆ (V.1 \ S.1)ᶜ := fun x hx =>
                Finset.mem_compl.mpr fun hxs => (Finset.mem_sdiff.mp hxs).2 hx
              simp only [h, ↓reduceDIte, hs']
              apply Subtype.ext
              ext x; simp only [Finset.mem_compl, Finset.mem_sdiff]
              have := @h x; tauto
            · simp [h]
          right_inv := fun V => by
            by_cases h : S.1 ⊆ V.1
            · have hs' : S.1 ⊆ (V.1 \ S.1)ᶜ := fun x hx =>
                Finset.mem_compl.mpr fun hxs => (Finset.mem_sdiff.mp hxs).2 hx
              simp only [h, ↓reduceDIte, hs']
              apply Subtype.ext
              ext x; simp only [Finset.mem_compl, Finset.mem_sdiff]
              have := @h x; tauto
            · simp [h] }
      have hval : ∀ V : Evens M.val, (h : S.1 ⊆ V.1) →
          e V ≠ V ∧ S.1 ⊆ (e V).1 ∧
            (g0.F t).f ⟨(e V).1 \ S.1,
              even_sdiff_of_even (e V) S.1 ⟨m, by have := S.2; omega⟩
                (by
                  simp only [e, Equiv.coe_fn_mk, h, ↓reduceDIte]
                  exact fun x hx => Finset.mem_compl.mpr fun hxs =>
                    (Finset.mem_sdiff.mp hxs).2 hx)⟩ *
              (g0.F t).f (evensComp (e V)) =
            (g0.F t).f ⟨V.1 \ S.1, even_sdiff_of_even V S.1 ⟨m, by have := S.2; omega⟩ h⟩ *
              (g0.F t).f (evensComp V) := by
        intro V h
        have heV : (e V).1 = (V.1 \ S.1)ᶜ := by simp [e, h]
        have hns : i0 ∉ S.1 := Finset.mem_compl.mp hi0
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          have hiff := Finset.ext_iff.mp (heV.symm.trans (congr_arg Subtype.val heq)) i0
          simp only [Finset.mem_compl, Finset.mem_sdiff, hns, not_false_eq_true,
            and_true] at hiff
          tauto
        · rw [heV]
          exact fun x hx => Finset.mem_compl.mpr fun hxs => (Finset.mem_sdiff.mp hxs).2 hx
        · rw [mul_comm]
          congr 2
          · apply Subtype.ext
            change (e V).1ᶜ = V.1 \ S.1
            rw [heV, compl_compl]
          · apply Subtype.ext
            change (e V).1 \ S.1 = V.1ᶜ
            rw [heV]
            ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
            have := @h x; tauto
      let term : Evens M.val → F4 := fun V =>
        if h : S.1 ⊆ V.1 then
          (g0.F t).f ⟨V.1 \ S.1, even_sdiff_of_even V S.1 ⟨m, by have := S.2; omega⟩ h⟩ *
            (g0.F t).f (evensComp V)
        else 0
      have htm : (∑ V : Evens M.val,
          (if h : S.1 ⊆ V.1 then
            (g0.F t).f ⟨V.1 \ S.1, even_sdiff_of_even V S.1 ⟨m, by have := S.2; omega⟩ h⟩
          else 0) * (g0.F t).f (evensComp V)) = ∑ V : Evens M.val, term V :=
        Finset.sum_congr rfl fun V _ => by dsimp only [term]; split_ifs <;> simp
      rw [htm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun V : Evens M.val => finsetMask V.1 < finsetMask (e V).1) term]
      have hright : (∑ V ∈ Finset.univ with ¬ finsetMask V.1 < finsetMask (e V).1, term V) =
          (∑ V ∈ Finset.univ with finsetMask V.1 < finsetMask (e V).1, term V) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          ({V ∈ Finset.univ | ¬ finsetMask V.1 < finsetMask (e V).1})
          (fun V : Evens M.val => finsetMask (e V).1 < finsetMask V.1) term]
        have hdiag : (∑ V ∈ ({V ∈ Finset.univ | ¬ finsetMask V.1 < finsetMask (e V).1}) with
            ¬ finsetMask (e V).1 < finsetMask V.1, term V) = 0 := by
          refine Finset.sum_eq_zero fun V hV => ?_
          rcases Finset.mem_filter.mp hV with ⟨hV1, h2⟩
          have h1 := (Finset.mem_filter.mp hV1).2
          have heq : e V = V := Subtype.ext (finsetMask_injective (by omega)).symm
          have hns : ¬ S.1 ⊆ V.1 := fun hs => (hval V hs).1 heq
          exact dif_neg hns
        rw [hdiag, add_zero, Finset.filter_filter]
        refine Finset.sum_bij (fun V _ => e V)
          (fun V hV => by
            have hgt' := (Finset.mem_filter.mp hV).2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hee : e (e V) = V := e.left_inv V
            rwa [hee] )
          (fun V1 _ V2 _ h => e.injective h)
          (fun W hW => by
            have hlt' := (Finset.mem_filter.mp hW).2
            refine ⟨e W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              e.apply_symm_apply W⟩
            · have hee : e (e W) = W := e.left_inv W
              rw [hee]; exact not_lt_of_gt hlt'
            · have hee : e (e W) = W := e.left_inv W
              rwa [hee])
          (fun V _ => by
            by_cases hs : S.1 ⊆ V.1
            · rcases hval V hs with ⟨_, hs', heq'⟩
              simp only [term, hs, hs', ↓reduceDIte]
              exact heq'.symm
            · have hns' : ¬ S.1 ⊆ (e V).1 := by simp [e, hs]
              simp [term, hs, hns'])
      rw [hright, f4_add_self]
    · simp only [hcS, false_and, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  · -- Case `M.val < m`: impossible since `S.card = 2 * m > 2 * M.val`
    exfalso
    have hle : S.1.card ≤ 2 * M.val := by
      calc S.1.card ≤ (Finset.univ : Finset (Fin (2 * M.val))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * M.val := Fintype.card_fin _
    have := S.2
    omega

private def firstEven (m r : ℕ) : Evens m :=
  ⟨Finset.univ.filter (fun i : Fin (2 * m) => i.1 < 2 * r), by
    by_cases hle : r ≤ m
    · have hc : (Finset.univ.filter (fun i : Fin (2 * m) => i.1 < 2 * r)).card = 2 * r := by
        have hbij : (Finset.univ.filter (fun i : Fin (2 * m) => i.1 < 2 * r)).image Fin.val =
            Finset.range (2 * r) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi,
            fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      exact ⟨r, by omega⟩
    · have hall : Finset.univ.filter (fun i : Fin (2 * m) => i.1 < 2 * r) = Finset.univ := by
        ext i; simp; omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
      exact ⟨m, by omega⟩⟩

private lemma wWord_ne_one_self (M : OddGe3) :
    ∃ ν : ℕ → Om M, FreeGroup.lift ν (wWord M.val) ≠ 1 := by
  classical
  let f0 : Evens M.val → F4 := fun U => if U = firstEven M.val 0 then 1 else 0
  let F0 : Mtilde M.val := fun t => if t = 0 then ⟨f0, 0⟩ else 1
  let ν : ℕ → Om M := fun n =>
    if n = 0 then ⟨F0, 1, 0⟩
    else if n = 1 then ⟨1, 1, 1⟩
    else if h : n - 2 < 2 * M.val then
      ⟨1, ⟨Pi.single ⟨n - 2, h⟩ 1, 0⟩, 0⟩
    else 1
  refine ⟨ν, ?_⟩
  let c0 : F4 := 1 + f4OmPow (-1)
  have hg0 : FreeGroup.lift ν fgG0 =
      ⟨fun t => if t = 0 then ⟨fun U => if U = firstEven M.val 0 then c0 else 0, 0⟩ else 1,
        1, 0⟩ := by
    have hν0 : ν 0 = ⟨F0, 1, 0⟩ := rfl
    have hν1 : ν 1 = ⟨1, 1, 1⟩ := rfl
    have hp4 : (ν 1) ^ 4 = ⟨1, 1, 1⟩ := by
      have hp : ∀ k : ℕ, (ν 1) ^ k = ⟨1, 1, (k : ZMod 3)⟩ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, ih, hν1]
          refine Om.ext ?_ (one_mul 1) (by push_cast; rfl)
          change (1 : Mtilde M.val) * omAct 1 (k : ZMod 3) 1 = 1
          rw [omAct_mm_one M.hodd M.hge, mul_one]
      rw [hp 4]
      exact Om.ext rfl rfl rfl
    have hfg : FreeGroup.lift ν fgG0 =
        (⟨F0, 1, 0⟩ : Om M)⁻¹ * (⟨1, 1, 1⟩ : Om M)⁻¹ * ⟨F0, 1, 0⟩ * ⟨1, 1, 1⟩ := by
      rw [show FreeGroup.lift ν fgG0 = (ν 0)⁻¹ * ((ν 1) ^ 4)⁻¹ * ν 0 * (ν 1) ^ 4 by
        simp [fgG0, fgComm], hp4, hν0]
    rw [hfg]
    have h0inv : (⟨F0, 1, 0⟩ : Om M)⁻¹ = ⟨F0, 1, 0⟩ := by
      apply inv_eq_of_mul_eq_one_right
      rw [om_mtilde_mul]
      refine Om.ext ?_ rfl rfl
      funext t
      change F0 t * F0 t = 1
      by_cases ht : t = 0
      · subst ht
        simp only [F0, ↓reduceIte]
        refine Mm.ext (evens_f_add_self f0) ?_
        change (0 : F4) + 0 + betaForm f0 f0 = 0
        rw [add_zero, zero_add]
        unfold betaForm
        refine Finset.sum_eq_zero fun U _ => ?_
        split_ifs with hlt
        · by_cases hU : U = firstEven M.val 0
          · have hne : evensComp U ≠ firstEven M.val 0 := by
              intro he
              have h0 : (firstEven M.val 0).1 = ∅ := by ext i; simp [firstEven]
              have hi : (⟨0, by have := M.hge; omega⟩ : Fin (2 * M.val)) ∈ (evensComp U).1 := by
                rw [hU]; simp [evensComp, h0]
              rw [he, h0] at hi
              exact Finset.notMem_empty _ hi
            simp [f0, hne]
          · simp [f0, hU]
        · rfl
      · simp [F0, ht]
    have h1inv : (⟨1, 1, 1⟩ : Om M)⁻¹ = ⟨1, 1, -1⟩ := by
      apply inv_eq_of_mul_eq_one_right
      refine Om.ext ?_ (one_mul 1) (neg_add_cancel 1)
      change (1 : Mtilde M.val) * omAct 1 (-1) 1 = 1
      rw [omAct_mm_one M.hodd M.hge, mul_one]
    have hconj : (⟨1, 1, -1⟩ : Om M) * ⟨F0, 1, 0⟩ * ⟨1, 1, 1⟩ =
        ⟨fun t => scaleS (-1) (F0 t), 1, 0⟩ := by
      refine Om.ext ?_ (by change (1 : Qm M.val) * 1 * 1 = 1; group)
        (by change (-1 : ZMod 3) + 0 + 1 = 0; abel)
      funext t
      simp only [om_mul_F, omAct_mm_one M.hodd M.hge, mul_one, one_mul]
      change alphaY (0 + xmul 0 (0 + t)) (scaleS (-1) (F0 (0 + t))) = scaleS (-1) (F0 t)
      rw [xmul_zero_left, add_zero, zero_add, alphaY_zero]
    have hassoc : (⟨F0, 1, 0⟩ : Om M) * ⟨1, 1, -1⟩ * ⟨F0, 1, 0⟩ * ⟨1, 1, 1⟩ =
        ⟨F0, 1, 0⟩ * (⟨1, 1, -1⟩ * ⟨F0, 1, 0⟩ * ⟨1, 1, 1⟩) := by group
    rw [h0inv, h1inv, hassoc, hconj]
    refine Om.ext ?_ (one_mul 1) (add_zero 0)
    funext t
    change F0 t * omAct 1 0 (fun t' => scaleS (-1) (F0 t')) t = _
    rw [omAct_one]
    by_cases ht : t = 0
    · subst ht
      simp only [F0, ↓reduceIte, scaleS]
      refine Mm.ext (funext fun U => ?_) ?_
      · change f0 U + f4OmPow (-1) * f0 U = if U = firstEven M.val 0 then c0 else 0
        by_cases hU : U = firstEven M.val 0 <;> simp [f0, hU, c0]
      · change (0 : F4) + f4OmPow (-1 + -1) * 0 +
            betaForm f0 (fun U => f4OmPow (-1) * f0 U) = 0
        rw [mul_zero, add_zero, zero_add]
        unfold betaForm
        refine Finset.sum_eq_zero fun U _ => ?_
        split_ifs
        · by_cases hU : U = firstEven M.val 0
          · have hne : evensComp U ≠ firstEven M.val 0 := by
              intro he
              have h0 : (firstEven M.val 0).1 = ∅ := by ext i; simp [firstEven]
              have hi : (⟨0, by have := M.hge; omega⟩ : Fin (2 * M.val)) ∈ (evensComp U).1 := by
                rw [hU]; simp [evensComp, h0]
              rw [he, h0] at hi; exact Finset.notMem_empty _ hi
            simp [f0, hne]
          · simp [f0, hU]
        · rfl
    · simp only [F0, ht, ↓reduceIte]
      have : scaleS (-1) (1 : Mm M.val) = 1 :=
        Mm.ext (funext fun _ => mul_zero _) (mul_zero _)
      rw [this, mul_one]
  have hind : ∀ r : ℕ, r ≤ M.val →
      let hr := FreeGroup.lift ν (fgH r)
      hr.q = 1 ∧ hr.s = 0 ∧
        (hr.F 0).f = fun U => if U = firstEven M.val r then c0 else 0 := by
    intro r hrle
    induction r with
    | zero =>
      change (FreeGroup.lift ν fgG0).q = 1 ∧ (FreeGroup.lift ν fgG0).s = 0 ∧
        ((FreeGroup.lift ν fgG0).F 0).f = _
      rw [hg0]; simp
    | succ r ih =>
      rcases ih (by omega) with ⟨hq, hs, hf0⟩
      set hr := FreeGroup.lift ν (fgH r)
      have hhr : hr = ⟨hr.F, 1, 0⟩ := Om.ext rfl hq hs
      have hlt1 : 2 * r < 2 * M.val := by omega
      have hlt2 : 2 * r + 1 < 2 * M.val := by omega
      let i1 : Fin (2 * M.val) := ⟨2 * r, hlt1⟩
      let i2 : Fin (2 * M.val) := ⟨2 * r + 1, hlt2⟩
      let p0 : Pairs M.val := ⟨(i1, i2), by change 2 * r < 2 * r + 1; omega⟩
      have hνa : ν (2 + 2 * r) = ⟨1, ⟨Pi.single i1 1, 0⟩, 0⟩ := by
        have h1 : 2 + 2 * r ≠ 0 := by omega
        have h2 : 2 + 2 * r ≠ 1 := by omega
        have h3 : (2 + 2 * r) - 2 = 2 * r := by omega
        simp only [ν, h1, h2, ↓reduceIte, h3, hlt1, ↓reduceDIte]; rfl
      have hνb : ν (3 + 2 * r) = ⟨1, ⟨Pi.single i2 1, 0⟩, 0⟩ := by
        have h1 : 3 + 2 * r ≠ 0 := by omega
        have h2 : 3 + 2 * r ≠ 1 := by omega
        have h3 : (3 + 2 * r) - 2 = 2 * r + 1 := by omega
        simp only [ν, h1, h2, ↓reduceIte, h3, hlt2, ↓reduceDIte]; rfl
      have hw : wedge (Pi.single i1 (1 : ZMod 2)) (Pi.single i2 1) = Pi.single p0 1 := by
        funext p
        unfold wedge
        by_cases hp : p = p0
        · subst hp
          have hne12 : i1 ≠ i2 := ne_of_lt p0.2
          let u1 : Fin (2 * M.val) → ZMod 2 := Pi.single i1 1
          let u2 : Fin (2 * M.val) → ZMod 2 := Pi.single i2 1
          have h12 : u1 i1 * u2 i2 = 1 := by simp [u1, u2]
          have h21 : u1 i2 * u2 i1 = 0 := by
            simp only [u1]; rw [Pi.single_eq_of_ne hne12.symm, zero_mul]
          change u1 i1 * u2 i2 + u1 i2 * u2 i1 =
            (Pi.single p0 (1 : ZMod 2) : Pairs M.val → ZMod 2) p0
          rw [h12, h21, add_zero, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hp]
          have hnot : ¬ (p.1.1 = i1 ∧ p.1.2 = i2) := fun ⟨h1, h2⟩ =>
            hp (Subtype.ext (Prod.ext h1 h2))
          have hnot' : ¬ (p.1.2 = i1 ∧ p.1.1 = i2) := fun ⟨h1, h2⟩ => by
            have := p.2; rw [h2, h1] at this
            change 2 * r + 1 < 2 * r at this; omega
          have hs1 : (if p.1.1 = i1 then (1 : ZMod 2) else 0) *
              (if p.1.2 = i2 then 1 else 0) = 0 := by
            by_cases h1 : p.1.1 = i1 <;> by_cases h2 : p.1.2 = i2
            · exact absurd ⟨h1, h2⟩ hnot
            · simp [h2]
            · simp [h1]
            · simp [h1]
          have hs2 : (if p.1.2 = i1 then (1 : ZMod 2) else 0) *
              (if p.1.1 = i2 then 1 else 0) = 0 := by
            by_cases h3 : p.1.2 = i1 <;> by_cases h4 : p.1.1 = i2
            · exact absurd ⟨h3, h4⟩ hnot'
            · simp [h4]
            · simp [h3]
            · simp [h3]
          simp only [Pi.single_apply]
          exact (congr_arg₂ (· + ·) hs1 hs2).trans (add_zero 0)
      set cr := (ν (2 + 2 * r))⁻¹ * (ν (3 + 2 * r))⁻¹ * ν (2 + 2 * r) * ν (3 + 2 * r)
      have hcr_q : cr.q = ⟨0, Pi.single p0 1⟩ := by
        change (ν (2 + 2 * r)).q⁻¹ * (ν (3 + 2 * r)).q⁻¹ *
          (ν (2 + 2 * r)).q * (ν (3 + 2 * r)).q = _
        rw [qm_comm_eq, hνa, hνb, hw]
      have hcr_s : cr.s = 0 := by
        change -(ν (2 + 2 * r)).s + -(ν (3 + 2 * r)).s +
          (ν (2 + 2 * r)).s + (ν (3 + 2 * r)).s = 0
        abel
      have hstep : FreeGroup.lift ν (fgH (r + 1)) = hr⁻¹ * cr⁻¹ * hr * cr := by
        simp [fgH, fgComm, hr, cr]
      rcases om_comm_mtilde_general hr.F cr ⟨Pi.single p0 1, hcr_q⟩ hcr_s with
        ⟨y, hy, F', hF'eq, hF'f⟩
      have hyp0 : y = Pi.single p0 1 := (Qm.mk.inj (hcr_q.symm.trans hy)).2.symm
      rw [hstep, hhr, hF'eq]
      refine ⟨rfl, rfl, ?_⟩
      funext U
      rw [hF'f 0 U, hyp0, ← hw, alphaY_wedge_f, ← add_assoc, f4_add_self, zero_add, hw]
      rw [Finset.sum_eq_single p0
        (fun p _ hne => by simp [Pi.single_eq_of_ne hne])
        (fun h => absurd (Finset.mem_univ p0) h)]
      simp only [Pi.single_eq_same, ↓reduceIte, dPair, hf0]
      by_cases hU : U = firstEven M.val (r + 1)
      · have hsub : pairSet p0 ⊆ U.1 := by
          rw [hU]
          intro x hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [firstEven, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl
          · change 2 * r < 2 * (r + 1); omega
          · change 2 * r + 1 < 2 * (r + 1); omega
        have hsdiff : (⟨U.1 \ pairSet p0, even_sdiff_pairSet U p0 hsub⟩ : Evens M.val) =
            firstEven M.val r := by
          apply Subtype.ext
          change U.1 \ pairSet p0 = (firstEven M.val r).1
          rw [hU]
          ext x
          have hp1 : p0.1.1.1 = 2 * r := rfl
          have hp2 : p0.1.2.1 = 2 * r + 1 := rfl
          simp only [firstEven, pairSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hp1, hp2]
          omega
        rw [dif_pos hsub, if_pos hsdiff, if_pos hU]
      · rw [if_neg hU]
        split_ifs with hsub heq
        · exfalso; apply hU; apply Subtype.ext
          have hu : U.1 = (U.1 \ pairSet p0) ∪ pairSet p0 :=
            (Finset.sdiff_union_of_subset hsub).symm
          have heq' : U.1 \ pairSet p0 = (firstEven M.val r).1 := congr_arg Subtype.val heq
          rw [hu, heq']
          ext x
          have hp1 : p0.1.1.1 = 2 * r := rfl
          have hp2 : p0.1.2.1 = 2 * r + 1 := rfl
          simp only [firstEven, pairSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hp1, hp2]
          omega
        · rfl
        · rfl
  rcases hind M.val le_rfl with ⟨hhq, hhs, hhf⟩
  intro h1
  set hm := FreeGroup.lift ν (fgH M.val)
  set g0 := FreeGroup.lift ν fgG0
  have hhm : hm = ⟨hm.F, 1, 0⟩ := Om.ext rfl hhq hhs
  have hmul : ∀ F1 F2 : Mtilde M.val,
      (⟨F1, 1, 0⟩ : Om M) * ⟨F2, 1, 0⟩ = ⟨F1 * F2, 1, 0⟩ := fun F1 F2 =>
    Om.ext (by change F1 * omAct 1 0 F2 = F1 * F2; rw [omAct_one]) (one_mul 1) (add_zero 0)
  have hinv : ∀ F1 : Mtilde M.val, (⟨F1, 1, 0⟩ : Om M)⁻¹ = ⟨F1⁻¹, 1, 0⟩ := om_mtilde_inv
  have hw_eval : ((FreeGroup.lift ν (wWord M.val)).F 0).z = c0 * c0 := by
    have hfe : FreeGroup.lift ν (wWord M.val) = hm⁻¹ * g0⁻¹ * hm * g0 := by
      simp [wWord, fgComm, hm, g0]
    have hg0' : g0 = ⟨g0.F, 1, 0⟩ := by rw [hg0]
    rw [hfe]
    nth_rw 1 [hhm]; nth_rw 2 [hhm]; nth_rw 1 [hg0']; nth_rw 2 [hg0']
    rw [hinv, hinv, hmul, hmul, hmul]
    change ((hm.F 0)⁻¹ * (g0.F 0)⁻¹ * (hm.F 0) * (g0.F 0)).z = c0 * c0
    rw [mm_comm_eq M.hodd, hhf]
    have hg0f : (g0.F 0).f = fun U => if U = firstEven M.val 0 then c0 else 0 := by
      have : g0.F 0 = ⟨fun U => if U = firstEven M.val 0 then c0 else 0, 0⟩ := by
        rw [hg0]; simp
      rw [this]
    rw [hg0f]
    rw [Finset.sum_eq_single (firstEven M.val M.val)
      (fun U _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hcomp : evensComp (firstEven M.val M.val) = firstEven M.val 0 := by
      apply Subtype.ext; ext x; simp [evensComp, firstEven]
    simp [hcomp]
  have hz0 : ((FreeGroup.lift ν (wWord M.val)).F 0).z = 0 := by rw [h1]; rfl
  exact f4_witness_ne_zero (hw_eval.symm.trans hz0)


/-! ### Section 2: Truncated-polynomial `5`-groups `Pr U` and isomorphism transversal -/

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma natCard_zmod5_mod (V : Type*) [AddCommGroup V] [Module (ZMod 5) V]
    [Module.Finite (ZMod 5) V] : Nat.card V = 5 ^ Module.finrank (ZMod 5) V := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod 5) V
  have _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 5) V) :=
    FiniteDimensional.fintypeBasisIndex b
  let e : V ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 5) V → ZMod 5) :=
    b.equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Module.finrank_eq_card_basis b]

private lemma finrank_zmod5_fun {ι : Type*} [Fintype ι] :
    Module.finrank (ZMod 5) (ι → ZMod 5) = Fintype.card ι := by
  classical
  have h := natCard_zmod5_mod (ι → ZMod 5)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] at h
  exact Nat.pow_right_injective (by omega : 2 ≤ 5) h.symm

private abbrev Er (r : ℕ) : Type := Fin r → ZMod 5

private abbrev Monom (r : ℕ) : Type := Fin r → Fin 5

private abbrev Poly (r : ℕ) : Type := Monom r → ZMod 5

private def mdeg {r : ℕ} (α : Monom r) : ℕ := ∑ i : Fin r, (α i).1

private lemma mdeg_le {r : ℕ} (α : Monom r) : mdeg α ≤ 4 * r := by
  unfold mdeg
  calc ∑ i : Fin r, (α i).1 ≤ ∑ _i : Fin r, 4 :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (α i).2
    _ = 4 * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private def mtop (r : ℕ) : Monom r := fun _ => ⟨4, by omega⟩

private lemma mdeg_mtop (r : ℕ) : mdeg (mtop r) = 4 * r := by
  unfold mdeg mtop
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private def monomDec {r : ℕ} (α : Monom r) (i : Fin r) (h : 0 < (α i).1) : Monom r :=
  Function.update α i ⟨(α i).1 - 1, by have := (α i).2; omega⟩

private lemma mdeg_monomDec {r : ℕ} (α : Monom r) (i : Fin r) (h : 0 < (α i).1) :
    mdeg (monomDec α i h) + 1 = mdeg α := by
  unfold mdeg monomDec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (Function.update α i ⟨(α i).1 - 1, by have := (α i).2; omega⟩ j).1 =
      ∑ j ∈ Finset.univ.erase i, (α j).1 :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  dsimp only
  omega

private def deltaShift {r : ℕ} (i : Fin r) : Module.End (ZMod 5) (Poly r) where
  toFun f α := if h : 0 < (α i).1 then f (monomDec α i h) else 0
  map_add' f g := funext fun α => by
    simp only [Pi.add_apply]
    by_cases h : 0 < (α i).1
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c f := funext fun α => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : 0 < (α i).1
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, mul_zero]

private lemma deltaShift_apply {r : ℕ} (i : Fin r) (f : Poly r) (α : Monom r) :
    deltaShift i f α = if h : 0 < (α i).1 then f (monomDec α i h) else 0 := rfl

private lemma deltaShift_comm {r : ℕ} (i j : Fin r) :
    Commute (deltaShift (r := r) i) (deltaShift j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · apply LinearMap.ext; intro f; funext α
    change deltaShift i (deltaShift j f) α = deltaShift j (deltaShift i f) α
    simp only [deltaShift_apply]
    have hji : (h : 0 < (α i).1) → (monomDec α i h j).1 = (α j).1 := fun h => by
      simp [monomDec, Function.update_of_ne (Ne.symm hij)]
    have hij' : (h : 0 < (α j).1) → (monomDec α j h i).1 = (α i).1 := fun h => by
      simp [monomDec, Function.update_of_ne hij]
    by_cases hi : 0 < (α i).1 <;> by_cases hj : 0 < (α j).1
    · have hj' : 0 < (monomDec α i hi j).1 := (hji hi).symm ▸ hj
      have hi' : 0 < (monomDec α j hj i).1 := (hij' hj).symm ▸ hi
      rw [dif_pos hi, dif_pos hj', dif_pos hj, dif_pos hi']
      congr 1
      funext k
      by_cases hki : k = i
      · subst hki; simp [monomDec, Function.update_of_ne hij]
      · by_cases hkj : k = j
        · subst hkj; simp [monomDec, Function.update_of_ne (Ne.symm hij)]
        · simp [monomDec, Function.update_of_ne hki, Function.update_of_ne hkj]
    · have hj' : ¬ 0 < (monomDec α i hi j).1 := (hji hi).symm ▸ hj
      rw [dif_pos hi, dif_neg hj', dif_neg hj]
    · have hi' : ¬ 0 < (monomDec α j hj i).1 := (hij' hj).symm ▸ hi
      rw [dif_neg hi, dif_pos hj, dif_neg hi']
    · rw [dif_neg hi, dif_neg hj]

private lemma deltaShift_pow_apply {r : ℕ} (i : Fin r) (k : ℕ) (f : Poly r) (α : Monom r) :
    ((deltaShift i ^ k) f) α =
      if h : k ≤ (α i).1 then
        f (Function.update α i ⟨(α i).1 - k, by have := (α i).2; omega⟩)
      else 0 := by
  induction k generalizing α with
  | zero =>
    have h0 : 0 ≤ (α i).1 := Nat.zero_le _
    rw [pow_zero, Module.End.one_apply, dif_pos h0]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, deltaShift_apply]
    by_cases h0 : 0 < (α i).1
    · rw [dif_pos h0, ih]
      have hval : (monomDec α i h0 i).1 = (α i).1 - 1 := by simp [monomDec]
      by_cases hk : k + 1 ≤ (α i).1
      · have hk' : k ≤ (monomDec α i h0 i).1 := by omega
        rw [dif_pos hk', dif_pos hk]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, hval, Fin.mk.injEq]; omega
        · simp [monomDec, Function.update_of_ne hj]
      · have hk' : ¬ k ≤ (monomDec α i h0 i).1 := by omega
        rw [dif_neg hk', dif_neg hk]
    · have hk : ¬ k + 1 ≤ (α i).1 := by omega
      rw [dif_neg h0, dif_neg hk]

private lemma deltaShift_pow_five {r : ℕ} (i : Fin r) :
    (deltaShift (r := r) i) ^ 5 = 0 := by
  apply LinearMap.ext; intro f; funext α
  rw [deltaShift_pow_apply, LinearMap.zero_apply, Pi.zero_apply,
    dif_neg (by have := (α i).2; omega)]

private def uniShift {r : ℕ} (i : Fin r) : Module.End (ZMod 5) (Poly r) :=
  1 + deltaShift i

private lemma uniShift_comm {r : ℕ} (i j : Fin r) :
    Commute (uniShift (r := r) i) (uniShift j) :=
  (Commute.one_left _).add_left ((Commute.one_right _).add_right (deltaShift_comm i j))

private lemma uniShift_pow_five {r : ℕ} (i : Fin r) :
    (uniShift (r := r) i) ^ 5 = 1 := by
  unfold uniShift
  set d := deltaShift (r := r) i
  have hexp : (1 + d) ^ 5 = 1 + (5 : ℕ) • d + (10 : ℕ) • d ^ 2 +
      (10 : ℕ) • d ^ 3 + (5 : ℕ) • d ^ 4 + d ^ 5 := by
    have hmul_d : ∀ (k : ℕ) (a : Module.End (ZMod 5) (Poly r)),
        (k • a) * d = k • (a * d) := fun k a => by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, add_mul, ih, succ_nsmul]
    have h2 : (1 + d) ^ 2 = 1 + (2 : ℕ) • d + d ^ 2 := by
      rw [sq, add_mul, one_mul, mul_add, mul_one, ← sq, two_nsmul]; abel
    have h3 : (1 + d) ^ 3 = 1 + (3 : ℕ) • d + (3 : ℕ) • d ^ 2 + d ^ 3 := by
      rw [show (1 + d) ^ 3 = (1 + d) ^ 2 * (1 + d) from pow_succ _ 2, h2]
      simp only [mul_add, add_mul, mul_one, one_mul, hmul_d, ← pow_succ, ← sq]
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel
    have h4 : (1 + d) ^ 4 = 1 + (4 : ℕ) • d + (6 : ℕ) • d ^ 2 + (4 : ℕ) • d ^ 3 + d ^ 4 := by
      rw [show (1 + d) ^ 4 = (1 + d) ^ 3 * (1 + d) from pow_succ _ 3, h3]
      simp only [mul_add, add_mul, mul_one, one_mul, hmul_d, ← pow_succ, ← sq]
      rw [show (4 : ℕ) = 3 + 1 from rfl, show (6 : ℕ) = 3 + 3 from rfl,
        add_nsmul, add_nsmul, one_nsmul]; abel
    rw [show (1 + d) ^ 5 = (1 + d) ^ 4 * (1 + d) from pow_succ _ 4, h4]
    simp only [mul_add, add_mul, mul_one, one_mul, hmul_d, ← pow_succ, ← sq]
    have h5d : (4 : ℕ) • d + d = (5 : ℕ) • d := (succ_nsmul d 4).symm
    have h10d2 : (6 : ℕ) • d ^ 2 + (4 : ℕ) • d ^ 2 = (10 : ℕ) • d ^ 2 :=
      (add_nsmul (d ^ 2) 6 4).symm
    have h10d3 : (4 : ℕ) • d ^ 3 + (6 : ℕ) • d ^ 3 = (10 : ℕ) • d ^ 3 :=
      (add_nsmul (d ^ 3) 4 6).symm
    have h5d4 : d ^ 4 + (4 : ℕ) • d ^ 4 = (5 : ℕ) • d ^ 4 := (succ_nsmul' (d ^ 4) 4).symm
    rw [← h5d, ← h10d2, ← h10d3, ← h5d4]
    abel
  have h5 : ∀ g : Module.End (ZMod 5) (Poly r), (5 : ℕ) • g = 0 := fun g => by
    apply LinearMap.ext; intro f; funext α
    rw [LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
      show ((5 : ℕ) : ZMod 5) = 0 from rfl, zero_mul]
  have h10 : ∀ g : Module.End (ZMod 5) (Poly r), (10 : ℕ) • g = 0 := fun g => by
    rw [show (10 : ℕ) = 5 + 5 from rfl, add_nsmul, h5, add_zero]
  rw [hexp, h5, h10, h10, h5, deltaShift_pow_five]
  simp

private lemma uniShift_pow_mod {r : ℕ} (i : Fin r) (n : ℕ) :
    (uniShift (r := r) i) ^ (n % 5) = (uniShift i) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, uniShift_pow_five, one_pow, one_mul]

private def erListEnd {r : ℕ} (L : List (Fin r)) (x : Er r) : Module.End (ZMod 5) (Poly r) :=
  L.foldr (fun i acc => (uniShift i) ^ (x i).val * acc) 1

private lemma erListEnd_cons {r : ℕ} (i : Fin r) (is : List (Fin r)) (x : Er r) :
    erListEnd (i :: is) x = (uniShift i) ^ (x i).val * erListEnd is x := rfl

private lemma erListEnd_comm_uni {r : ℕ} (L : List (Fin r)) (x : Er r) (j : Fin r) (k : ℕ) :
    Commute (erListEnd L x) ((uniShift j) ^ k) := by
  induction L with
  | nil => exact Commute.one_left _
  | cons i is ih =>
    rw [erListEnd_cons]
    exact (((uniShift_comm i j).pow_left _).pow_right k).mul_left ih

private lemma erListEnd_zero {r : ℕ} (L : List (Fin r)) : erListEnd L 0 = 1 := by
  induction L with
  | nil => rfl
  | cons i is ih => rw [erListEnd_cons, Pi.zero_apply, ZMod.val_zero, pow_zero, one_mul, ih]

private lemma erListEnd_add {r : ℕ} (L : List (Fin r)) (x y : Er r) :
    erListEnd L (x + y) = erListEnd L x * erListEnd L y := by
  induction L with
  | nil => exact (one_mul 1).symm
  | cons i is ih =>
    simp only [erListEnd_cons, Pi.add_apply, ZMod.val_add, uniShift_pow_mod, pow_add, ih]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, (erListEnd_comm_uni is x i (y i).val).symm.eq, mul_assoc]

private def erEnd {r : ℕ} (x : Er r) : Module.End (ZMod 5) (Poly r) :=
  erListEnd (List.finRange r) x

private lemma erEnd_zero {r : ℕ} : erEnd (0 : Er r) = 1 := erListEnd_zero _

private lemma erEnd_add {r : ℕ} (x y : Er r) : erEnd (x + y) = erEnd x * erEnd y :=
  erListEnd_add _ x y

private lemma erEnd_single_one {r : ℕ} (i : Fin r) :
    erEnd (Pi.single i (1 : ZMod 5)) = uniShift i := by
  have haux : ∀ L : List (Fin r), L.Nodup →
      erListEnd L (Pi.single i (1 : ZMod 5)) = if i ∈ L then uniShift i else 1 := by
    intro L hnd
    induction L with
    | nil => simp [erListEnd]
    | cons j js ih =>
      rcases List.nodup_cons.mp hnd with ⟨hjn, hnd'⟩
      rw [erListEnd_cons, ih hnd']
      by_cases hij : i = j
      · subst hij
        have hni : i ∉ js := hjn
        have hv1 : (1 : ZMod 5).val = 1 := rfl
        simp [Pi.single_eq_same, hni, hv1]
      · have hne : j ≠ i := Ne.symm hij
        have h0 : (Pi.single i (1 : ZMod 5) : Er r) j = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ZMod 5) hne 1
        rw [h0]; simp [hij]
  rw [erEnd, haux (List.finRange r) (List.nodup_finRange r), if_pos (List.mem_finRange i)]

private lemma erEnd_sub_single {r : ℕ} (y : Er r) (i : Fin r) (f : Poly r) :
    erEnd (y + Pi.single i 1) f - erEnd y f = erEnd y (deltaShift i f) := by
  rw [erEnd_add, erEnd_single_one, Module.End.mul_apply,
    (show uniShift i = 1 + deltaShift i from rfl)]
  simp [map_add]

private lemma diffShift_prod_mtop {r : ℕ} (α : Monom r) (f : Poly r) :
    ((List.finRange r).foldr (fun i acc => (deltaShift i ^ (4 - (α i).1)) * acc) 1) f
      (mtop r) = f α := by
  have haux : ∀ (L : List (Fin r)), L.Nodup → ∀ β : Monom r,
      (∀ i ∈ L, (β i).1 = 4) →
      (L.foldr (fun i acc => (deltaShift i ^ (4 - (α i).1)) * acc) 1) f β =
        f (fun j => if j ∈ L then α j else β j) := by
    intro L hnd
    induction L with
    | nil => intro β _; simp
    | cons i is ih =>
      rcases List.nodup_cons.mp hnd with ⟨hin, hnd'⟩
      intro β hβ
      simp only [List.foldr_cons, Module.End.mul_apply]
      rw [deltaShift_pow_apply]
      have hβi : (β i).1 = 4 := hβ i (List.mem_cons_self ..)
      have hle : 4 - (α i).1 ≤ (β i).1 := by omega
      rw [dif_pos hle, ih hnd' _ (fun j hj => by
        rw [Function.update_of_ne (fun he : j = i => hin (he ▸ hj))]
        exact hβ j (List.mem_cons_of_mem i hj))]
      congr 1; funext j
      by_cases hji : j = i
      · subst hji
        simp only [hin, ↓reduceIte, List.mem_cons_self, Function.update_self]
        apply Fin.ext; dsimp only; have := (α j).2; omega
      · have hiff : j ∈ i :: is ↔ j ∈ is := by simp [hji]
        simp only [hiff]
        split_ifs
        · rfl
        · exact Function.update_of_ne hji _ _
  rw [haux (List.finRange r) (List.nodup_finRange r) (mtop r) (fun _ _ => rfl)]
  congr 1; funext j; simp [List.mem_finRange j]

private lemma poly_eq_zero_of_erEnd_mtop {r : ℕ} {f : Poly r}
    (hf : ∀ y : Er r, erEnd y f (mtop r) = 0) : f = 0 := by
  have hstep : ∀ (i : Fin r) (k : ℕ) (g : Poly r),
      (∀ y : Er r, erEnd y g (mtop r) = 0) →
      ∀ y : Er r, erEnd y ((deltaShift i ^ k) g) (mtop r) = 0 := by
    intro i k
    induction k with
    | zero => intro g hg y; simpa using hg y
    | succ k ih =>
      intro g hg y
      rw [pow_succ, Module.End.mul_apply]
      refine ih (deltaShift i g) (fun z => ?_) y
      rw [← erEnd_sub_single, Pi.sub_apply, hg, hg, sub_zero]
  have hlist : ∀ (L : List (Fin r)) (α : Monom r),
      ∀ y : Er r,
        erEnd y ((L.foldr (fun i acc => (deltaShift i ^ (4 - (α i).1)) * acc) 1) f)
          (mtop r) = 0 := by
    intro L α
    induction L with
    | nil => intro y; simpa using hf y
    | cons i is ih =>
      intro y
      simp only [List.foldr_cons, Module.End.mul_apply]
      exact hstep i (4 - (α i).1) _ ih y
  funext α
  rw [Pi.zero_apply, ← diffShift_prod_mtop α f]
  have h0 := hlist (List.finRange r) α 0
  rwa [erEnd_zero, Module.End.one_apply] at h0

private def highSub (r d : ℕ) : Submodule (ZMod 5) (Poly r) where
  carrier := {f | ∀ α, mdeg α < d → f α = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb α hα := by simp [ha α hα, hb α hα]
  smul_mem' c _ ha α hα := by simp [ha α hα]

private lemma deltaShift_mem_highSub {r d : ℕ} (i : Fin r) {f : Poly r}
    (hf : f ∈ highSub r d) : deltaShift i f ∈ highSub r (d + 1) := by
  intro α hα
  rw [deltaShift_apply]
  split_ifs with h0
  · refine hf _ ?_
    have := mdeg_monomDec α i h0
    omega
  · rfl

private lemma uniShift_pow_sub_mem_highSub {r d : ℕ} (i : Fin r) (k : ℕ) {f : Poly r}
    (hf : f ∈ highSub r d) : (uniShift i ^ k) f - f ∈ highSub r (d + 1) := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply, sub_self]; exact (highSub r (d + 1)).zero_mem
  | succ k ih =>
    have hfk : (uniShift i ^ k) f ∈ highSub r d := fun α hα => by
      have h1 : ((uniShift i ^ k) f - f) α = 0 := ih α (Nat.lt_succ_of_lt hα)
      rw [Pi.sub_apply, hf α hα, sub_zero] at h1
      exact h1
    have hstep : (uniShift i ^ (k + 1)) f - f =
        deltaShift i ((uniShift i ^ k) f) + ((uniShift i ^ k) f - f) := by
      rw [pow_succ', Module.End.mul_apply]; unfold uniShift
      simp only [LinearMap.add_apply, Module.End.one_apply]; abel
    rw [hstep]
    exact (highSub r (d + 1)).add_mem (deltaShift_mem_highSub i hfk) ih

private lemma erEnd_sub_mem_highSub {r d : ℕ} (x : Er r) {f : Poly r}
    (hf : f ∈ highSub r d) : erEnd x f - f ∈ highSub r (d + 1) := by
  unfold erEnd
  induction List.finRange r with
  | nil =>
    change f - f ∈ highSub r (d + 1)
    rw [sub_self]; exact (highSub r (d + 1)).zero_mem
  | cons i is ih =>
    rw [erListEnd_cons, Module.End.mul_apply]
    have hfis : erListEnd is x f ∈ highSub r d := fun α hα => by
      have h1 : (erListEnd is x f - f) α = 0 := ih α (Nat.lt_succ_of_lt hα)
      rw [Pi.sub_apply, hf α hα, sub_zero] at h1; exact h1
    have hsplit : (uniShift i ^ (x i).val) (erListEnd is x f) - f =
        ((uniShift i ^ (x i).val) (erListEnd is x f) - erListEnd is x f) +
          (erListEnd is x f - f) := by abel
    rw [hsplit]
    exact (highSub r (d + 1)).add_mem (uniShift_pow_sub_mem_highSub i _ hfis) ih

private lemma erEnd_mem_highSub {r d : ℕ} (x : Er r) {f : Poly r}
    (hf : f ∈ highSub r d) : erEnd x f ∈ highSub r d := by
  intro α hα
  have h1 : (erEnd x f - f) α = 0 := erEnd_sub_mem_highSub x hf α (Nat.lt_succ_of_lt hα)
  rw [Pi.sub_apply, hf α hα, sub_zero] at h1; exact h1

private abbrev Slice (r k : ℕ) : Type := {α : Monom r // mdeg α = k}

private lemma exists_optK (r : ℕ) :
    ∃ k ≤ 4 * r, 5 ^ r ≤ (4 * r + 1) * Fintype.card (Slice r k) := by
  classical
  have hne : (Finset.range (4 * r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  rcases Finset.exists_max_image (Finset.range (4 * r + 1))
    (fun k => Fintype.card (Slice r k)) hne with ⟨k, hk, hmax⟩
  refine ⟨k, by have := Finset.mem_range.mp hk; omega, ?_⟩
  have hpart : 5 ^ r = ∑ j ∈ Finset.range (4 * r + 1), Fintype.card (Slice r j) := by
    have hcard : Fintype.card (Monom r) = 5 ^ r := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard]
    have hfc : ∀ j, Fintype.card (Slice r j) =
        (Finset.univ.filter (fun α : Monom r => mdeg α = j)).card :=
      fun j => Fintype.card_subtype _
    simp_rw [hfc]
    rw [← Finset.card_biUnion (fun j1 _ j2 _ hne =>
      Finset.disjoint_left.mpr fun α h1 h2 => by
        have e1 : mdeg α = j1 := (Finset.mem_filter.mp h1).2
        have e2 : mdeg α = j2 := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2))]
    have huniv : (Finset.range (4 * r + 1)).biUnion
        (fun j => Finset.univ.filter (fun α : Monom r => mdeg α = j)) = Finset.univ := by
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨mdeg α, Nat.lt_succ_of_le (mdeg_le α), rfl⟩⟩
    rw [huniv, Finset.card_univ]
  calc 5 ^ r = ∑ j ∈ Finset.range (4 * r + 1), Fintype.card (Slice r j) := hpart
    _ ≤ ∑ _j ∈ Finset.range (4 * r + 1), Fintype.card (Slice r k) :=
        Finset.sum_le_sum fun j hj => hmax j hj
    _ = (4 * r + 1) * Fintype.card (Slice r k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private noncomputable def optK (r : ℕ) : ℕ := Classical.choose (exists_optK r)

private lemma optK_spec (r : ℕ) :
    optK r ≤ 4 * r ∧ 5 ^ r ≤ (4 * r + 1) * Fintype.card (Slice r (optK r)) :=
  Classical.choose_spec (exists_optK r)

private noncomputable def optD (r : ℕ) : ℕ := Fintype.card (Slice r (optK r))

private noncomputable def optT (r : ℕ) : ℕ := optD r / 2

private lemma card_slice_ge_4r_sub_2 (r k : ℕ) (hk : 4 * r ≤ k + 2) :
    Fintype.card (Slice r k) ≤ (r + 1) ^ 2 := by
  classical
  -- Each `α` with `mdeg α ≥ 4r - 2` has total deficit `∑ i, (4 - α_i) ≤ 2`,
  -- so it is uniquely determined by an element of `Option (Fin r) × Option (Fin r)`.
  let dec1 : Option (Fin r) → (Fin r → ℕ) := fun o i =>
    match o with
    | none => 0
    | some a => if i = a then 1 else 0
  let phi : Option (Fin r) × Option (Fin r) → Monom r := fun p i =>
    ⟨4 - (dec1 p.1 i + dec1 p.2 i), by omega⟩
  have hsurj : ∀ s : Slice r k, ∃ p : Option (Fin r) × Option (Fin r), phi p = s.1 := by
    intro s
    have hdef : ∑ i : Fin r, (4 - (s.1 i).1) ≤ 2 := by
      have hsum : (∑ i : Fin r, (4 - (s.1 i).1)) + mdeg s.1 = 4 * r := by
        unfold mdeg
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin r, 4 - (s.1 i).1 + (s.1 i).1 = 4 := fun i => by
          have := (s.1 i).2; omega
        simp_rw [this]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      rw [s.2] at hsum; omega
    let bad := Finset.univ.filter (fun i : Fin r => (s.1 i).1 < 4)
    have hbad_le : bad.card ≤ ∑ i ∈ bad, (4 - (s.1 i).1) := by
      calc bad.card = ∑ _i ∈ bad, 1 := by simp
        _ ≤ ∑ i ∈ bad, (4 - (s.1 i).1) := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; omega
    have hsub_sum : ∑ i ∈ bad, (4 - (s.1 i).1) ≤ 2 :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ bad)) hdef
    have hbc : bad.card ≤ 2 := le_trans hbad_le hsub_sum
    have hgood : ∀ i : Fin r, i ∉ bad → (s.1 i).1 = 4 := fun i hi => by
      have h1 : ¬ (s.1 i).1 < 4 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have h2 := (s.1 i).2; omega
    by_cases h0 : bad.card = 0
    · have he : bad = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨(none, none), funext fun i => Fin.ext ?_⟩
      have hi := hgood i (by simp [he])
      simp [phi, dec1, hi]
    · by_cases h1 : bad.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
        have hda : 4 - (s.1 a).1 ≤ 2 := by
          have : ∑ i ∈ bad, (4 - (s.1 i).1) = 4 - (s.1 a).1 := by rw [ha, Finset.sum_singleton]
          omega
        have hma : a ∈ bad := by rw [ha]; exact Finset.mem_singleton_self a
        have hlt : (s.1 a).1 < 4 := (Finset.mem_filter.mp hma).2
        by_cases hd1 : (s.1 a).1 = 3
        · refine ⟨(some a, none), funext fun i => Fin.ext ?_⟩
          by_cases hia : i = a
          · subst hia; simp [phi, dec1, hd1]
          · have hi := hgood i (by simp [ha, hia]); simp [phi, dec1, hia, hi]
        · have hd2 : (s.1 a).1 = 2 := by omega
          refine ⟨(some a, some a), funext fun i => Fin.ext ?_⟩
          by_cases hia : i = a
          · subst hia; simp [phi, dec1, hd2]
          · have hi := hgood i (by simp [ha, hia]); simp [phi, dec1, hia, hi]
      · have h2 : bad.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hab_eq⟩
        have hsum_ab : (4 - (s.1 a).1) + (4 - (s.1 b).1) ≤ 2 := by
          rwa [hab_eq, Finset.sum_pair hab] at hsub_sum
        have hma : a ∈ bad := by rw [hab_eq]; exact Finset.mem_insert_self a {b}
        have hmb : b ∈ bad := by
          rw [hab_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hla : (s.1 a).1 < 4 := (Finset.mem_filter.mp hma).2
        have hlb : (s.1 b).1 < 4 := (Finset.mem_filter.mp hmb).2
        have hda : (s.1 a).1 = 3 := by omega
        have hdb : (s.1 b).1 = 3 := by omega
        refine ⟨(some a, some b), funext fun i => Fin.ext ?_⟩
        by_cases hia : i = a
        · subst hia; simp [phi, dec1, hab, hda]
        · by_cases hib : i = b
          · subst hib; simp [phi, dec1, Ne.symm hab, hdb]
          · have hi := hgood i (by simp [hab_eq, hia, hib])
            simp [phi, dec1, hia, hib, hi]
  let psi : Slice r k → Option (Fin r) × Option (Fin r) := fun s => Classical.choose (hsurj s)
  have hinj : Function.Injective psi := fun s1 s2 h => by
    have h1 : phi (psi s1) = s1.1 := Classical.choose_spec (hsurj s1)
    have h2 : phi (psi s2) = s2.1 := Classical.choose_spec (hsurj s2)
    exact Subtype.ext (h1.symm.trans ((congr_arg phi h).trans h2))
  calc Fintype.card (Slice r k)
      ≤ Fintype.card (Option (Fin r) × Option (Fin r)) := Fintype.card_le_of_injective psi hinj
    _ = (r + 1) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, sq]

private lemma optK_add_three_le {r : ℕ} (hr : 16 ≤ r) : optK r + 3 ≤ 4 * r := by
  by_contra hlt
  have hge : 4 * r ≤ optK r + 2 := by omega
  have h1 := card_slice_ge_4r_sub_2 r (optK r) hge
  have h2 := (optK_spec r).2
  have hmul : 5 ^ r ≤ (4 * r + 1) * (r + 1) ^ 2 :=
    le_trans h2 (Nat.mul_le_mul_left _ h1)
  have hstrict : ∀ n : ℕ, 16 ≤ n → (4 * n + 1) * (n + 1) ^ 2 < 5 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (4 * (m + 1) + 1) * (m + 2) ^ 2 ≤ 5 * ((4 * m + 1) * (m + 1) ^ 2) := by
        have h1 : 4 * (m + 1) + 1 ≤ 2 * (4 * m + 1) := by omega
        have h2 : 2 * (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := by nlinarith
        calc (4 * (m + 1) + 1) * (m + 2) ^ 2
            ≤ (2 * (4 * m + 1)) * (m + 2) ^ 2 := Nat.mul_le_mul_right _ h1
          _ = (4 * m + 1) * (2 * (m + 2) ^ 2) := by ring
          _ ≤ (4 * m + 1) * (5 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ h2
          _ = 5 * ((4 * m + 1) * (m + 1) ^ 2) := by ring
      have hmul5 : 5 * ((4 * m + 1) * (m + 1) ^ 2) < 5 ^ (m + 1) := by
        have hp : 5 ^ (m + 1) = 5 * 5 ^ m := pow_succ' 5 m
        rw [hp]; exact (Nat.mul_lt_mul_left (by omega : 0 < 5)).mpr ih
      exact lt_of_le_of_lt hstep hmul5
  exact not_lt_of_ge hmul (hstrict r hr)

private abbrev MidSpace (r : ℕ) : Type := Slice r (optK r) → ZMod 5

private abbrev MidSub (r : ℕ) : Type :=
  {U : Submodule (ZMod 5) (MidSpace r) // Module.finrank (ZMod 5) U = optT r}

private noncomputable instance (r : ℕ) : Fintype (MidSub r) := by
  classical exact Subtype.fintype _

private lemma card_midSub_ge (r : ℕ) :
    5 ^ (optT r * (optD r - optT r)) ≤ Fintype.card (MidSub r) := by
  classical
  have htle : optT r ≤ optD r := Nat.div_le_self _ 2
  have hsplit : Fintype.card (Fin (optT r) ⊕ Fin (optD r - optT r)) =
      Fintype.card (Slice r (optK r)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    change optT r + (optD r - optT r) = optD r
    omega
  let e : Fin (optT r) ⊕ Fin (optD r - optT r) ≃ Slice r (optK r) :=
    Fintype.equivOfCardEq hsplit
  let A := Fin (optT r) → ZMod 5
  let B := Fin (optD r - optT r) → ZMod 5
  let graphMap : (A →ₗ[ZMod 5] B) → MidSub r := fun L =>
    let emb : A →ₗ[ZMod 5] MidSpace r :=
      { toFun := fun u s => Sum.elim u (L u) (e.symm s)
        map_add' := fun u v => funext fun s => by
          change Sum.elim (u + v) (L (u + v)) (e.symm s) =
            Sum.elim u (L u) (e.symm s) + Sum.elim v (L v) (e.symm s)
          rw [map_add]; cases e.symm s <;> rfl
        map_smul' := fun c u => funext fun s => by
          change Sum.elim (c • u) (L (c • u)) (e.symm s) = c * Sum.elim u (L u) (e.symm s)
          rw [map_smul]; cases e.symm s <;> rfl }
    have hemb_inj : Function.Injective emb := fun u v huv => funext fun i => by
      have := congr_fun huv (e (Sum.inl i))
      simpa [emb] using this
    ⟨LinearMap.range emb, by
      rw [LinearMap.finrank_range_of_inj hemb_inj, finrank_zmod5_fun,
        Fintype.card_fin]⟩
  have hginj : Function.Injective graphMap := fun L1 L2 h => by
    have hsub : (graphMap L1).1 = (graphMap L2).1 := congr_arg Subtype.val h
    apply LinearMap.ext; intro u
    have hmem1 : (fun s => Sum.elim u (L1 u) (e.symm s)) ∈ (graphMap L1).1 := ⟨u, rfl⟩
    have hmem2 : (fun s => Sum.elim u (L1 u) (e.symm s)) ∈ (graphMap L2).1 := hsub ▸ hmem1
    rcases hmem2 with ⟨v, hv⟩
    have hvu : v = u := funext fun i' => by
      have := congr_fun hv (e (Sum.inl i'))
      simpa using this
    subst hvu
    funext j
    have hj := congr_fun hv (e (Sum.inr j))
    simpa using hj.symm
  let ofMat : (Fin (optT r) → Fin (optD r - optT r) → ZMod 5) → (A →ₗ[ZMod 5] B) := fun M =>
    { toFun := fun u j => ∑ i : Fin (optT r), u i * M i j
      map_add' := fun u v => funext fun j => by
        change (∑ i, (u i + v i) * M i j) = (∑ i, u i * M i j) + ∑ i, v i * M i j
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => funext fun j => by
        change (∑ i, (c * u i) * M i j) = c * ∑ i, u i * M i j
        simp only [mul_assoc, Finset.mul_sum] }
  have hminj : Function.Injective ofMat := fun M1 M2 h => funext fun i => funext fun j => by
    have h1 := congr_fun (LinearMap.congr_fun h (Pi.single i 1)) j
    simpa [ofMat, Pi.single_apply] using h1
  have hcardM : Fintype.card (Fin (optT r) → Fin (optD r - optT r) → ZMod 5) =
      5 ^ (optT r * (optD r - optT r)) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  rw [← hcardM]
  exact Fintype.card_le_of_injective (graphMap ∘ ofMat) (hginj.comp hminj)

private noncomputable def midProj (r : ℕ) : Poly r →ₗ[ZMod 5] MidSpace r where
  toFun f s := f s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def idealU {r : ℕ} (U : MidSub r) : Submodule (ZMod 5) (Poly r) where
  carrier := {f | f ∈ highSub r (optK r) ∧ midProj r f ∈ U.1}
  zero_mem' := ⟨(highSub r (optK r)).zero_mem, U.1.zero_mem⟩
  add_mem' ha hb := ⟨(highSub r (optK r)).add_mem ha.1 hb.1,
    by rw [map_add]; exact U.1.add_mem ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨(highSub r (optK r)).smul_mem c ha.1,
    by rw [map_smul]; exact U.1.smul_mem c ha.2⟩

private lemma highSub_succ_le_idealU {r : ℕ} (U : MidSub r) :
    highSub r (optK r + 1) ≤ idealU U := by
  intro f hf
  refine ⟨fun α hα => hf α (Nat.lt_succ_of_lt hα), ?_⟩
  have hz : midProj r f = 0 := funext fun s => hf s.1 (by rw [s.2]; omega)
  rw [hz]; exact U.1.zero_mem

private lemma erEnd_mem_idealU {r : ℕ} (U : MidSub r) (x : Er r) {f : Poly r}
    (hf : f ∈ idealU U) : erEnd x f ∈ idealU U := by
  have hdiff : erEnd x f - f ∈ idealU U :=
    highSub_succ_le_idealU U (erEnd_sub_mem_highSub x hf.1)
  have hsum := (idealU U).add_mem hdiff hf
  rwa [sub_add_cancel] at hsum

private noncomputable instance {r : ℕ} (U : MidSub r) : Fintype (idealU U) := by
  classical exact Subtype.fintype _

private noncomputable def idealUCard (r : ℕ) : ℕ :=
  5 ^ (optT r + Fintype.card {α : Monom r // optK r < mdeg α})

private lemma card_idealU {r : ℕ} (U : MidSub r) :
    Fintype.card (idealU U) = idealUCard r := by
  classical
  let Above := {α : Monom r // optK r < mdeg α}
  let e : (U.1 × (Above → ZMod 5)) ≃ idealU U :=
    { toFun := fun p =>
        ⟨fun α =>
          if h1 : mdeg α = optK r then p.1.1 ⟨α, h1⟩
          else if h2 : optK r < mdeg α then p.2 ⟨α, h2⟩
          else 0,
         ⟨fun α hα => by
            dsimp only; rw [dif_neg (by omega), dif_neg (by omega)],
          by
            have : (midProj r fun α =>
                if h1 : mdeg α = optK r then p.1.1 ⟨α, h1⟩
                else if h2 : optK r < mdeg α then p.2 ⟨α, h2⟩
                else 0) = p.1.1 := funext fun s => dif_pos s.2
            rw [this]; exact p.1.2⟩⟩
      invFun := fun f => (⟨midProj r f.1, f.2.2⟩, fun a => f.1 a.1)
      left_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext; funext s; exact dif_pos s.2
        · funext a
          have hne : mdeg a.1 ≠ optK r := ne_of_gt a.2
          simp [hne, a.2]
      right_inv := fun f => by
        apply Subtype.ext; funext α
        by_cases h1 : mdeg α = optK r
        · exact dif_pos h1
        · by_cases h2 : optK r < mdeg α
          · simp [h1, h2]
          · have hlt : mdeg α < optK r := by omega
            simp [h1, h2, f.2.1 α hlt] }
  rw [← Fintype.card_congr e, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := U.1),
    natCard_zmod5_mod U.1, U.2,
    Fintype.card_fun, ZMod.card, ← pow_add]
  rfl

private lemma card_idealU_le {r : ℕ} (U : MidSub r) :
    Fintype.card (idealU U) ≤ 5 ^ (5 ^ r) := by
  calc Fintype.card (idealU U) ≤ Fintype.card (Poly r) := Fintype.card_subtype_le _
    _ = 5 ^ (5 ^ r) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private structure Pr {r : ℕ} (U : MidSub r) where
  f : idealU U
  x : Er r

private lemma Pr.ext {r : ℕ} {U : MidSub r} {a b : Pr U} (hf : a.f = b.f) (hx : a.x = b.x) :
    a = b := by
  cases a; cases b; cases hf; cases hx; rfl

private noncomputable def idealAct {r : ℕ} {U : MidSub r} (x : Er r) (f : idealU U) :
    idealU U :=
  ⟨erEnd x f.1, erEnd_mem_idealU U x f.2⟩

private lemma idealAct_zero {r : ℕ} {U : MidSub r} (f : idealU U) : idealAct 0 f = f :=
  Subtype.ext (by change erEnd 0 f.1 = f.1; rw [erEnd_zero, Module.End.one_apply])

private lemma idealAct_add {r : ℕ} {U : MidSub r} (x y : Er r) (f : idealU U) :
    idealAct (x + y) f = idealAct x (idealAct y f) :=
  Subtype.ext (by change erEnd (x + y) f.1 = erEnd x (erEnd y f.1); rw [erEnd_add]; rfl)

private lemma idealAct_fadd {r : ℕ} {U : MidSub r} (x : Er r) (f g : idealU U) :
    idealAct x (f + g) = idealAct x f + idealAct x g :=
  Subtype.ext (map_add (erEnd x) f.1 g.1)

private lemma idealAct_neg {r : ℕ} {U : MidSub r} (x : Er r) (f : idealU U) :
    idealAct x (-f) = -idealAct x f :=
  Subtype.ext (map_neg (erEnd x) f.1)

private noncomputable instance {r : ℕ} (U : MidSub r) : Group (Pr U) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.f + idealAct a.x b.f, a.x + b.x⟩
  inv a := ⟨idealAct (-a.x) (-a.f), -a.x⟩
  mul_assoc a b c := Pr.ext
    (by
      change (a.f + idealAct a.x b.f) + idealAct (a.x + b.x) c.f =
        a.f + idealAct a.x (b.f + idealAct b.x c.f)
      rw [idealAct_fadd, idealAct_add, add_assoc])
    (add_assoc a.x b.x c.x)
  one_mul a := Pr.ext (by change 0 + idealAct 0 a.f = a.f; rw [idealAct_zero, zero_add])
    (zero_add a.x)
  mul_one a := Pr.ext
    (by
      change a.f + idealAct a.x 0 = a.f
      have hz : idealAct a.x (0 : idealU U) = 0 := Subtype.ext (map_zero (erEnd a.x))
      rw [hz, add_zero])
    (add_zero a.x)
  inv_mul_cancel a := Pr.ext
    (by
      change idealAct (-a.x) (-a.f) + idealAct (-a.x) a.f = 0
      rw [← idealAct_fadd, neg_add_cancel]
      exact Subtype.ext (map_zero (erEnd (-a.x))))
    (neg_add_cancel a.x)

private lemma pr_mul_f {r : ℕ} {U : MidSub r} (a b : Pr U) :
    (a * b).f = a.f + idealAct a.x b.f := rfl
private lemma pr_mul_x {r : ℕ} {U : MidSub r} (a b : Pr U) : (a * b).x = a.x + b.x := rfl
private lemma pr_inv_x {r : ℕ} {U : MidSub r} (a : Pr U) : a⁻¹.x = -a.x := rfl

private def prEquiv {r : ℕ} (U : MidSub r) : Pr U ≃ idealU U × Er r where
  toFun a := (a.f, a.x)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance {r : ℕ} (U : MidSub r) : Fintype (Pr U) :=
  Fintype.ofEquiv _ (prEquiv U).symm

private lemma card_pr {r : ℕ} (U : MidSub r) :
    Fintype.card (Pr U) = idealUCard r * 5 ^ r := by
  rw [Fintype.card_congr (prEquiv U), Fintype.card_prod, card_idealU, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

private lemma card_pr_le {r : ℕ} (U : MidSub r) :
    Fintype.card (Pr U) ≤ 5 ^ (5 ^ r + r) := by
  rw [Fintype.card_congr (prEquiv U), Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_add]
  exact Nat.mul_le_mul_right _ (card_idealU_le U)

private lemma pr_pow_x {r : ℕ} {U : MidSub r} (g : Pr U) (n : ℕ) : (g ^ n).x = n • g.x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pr_mul_x, ih, succ_nsmul]

private lemma zmod5_five_nsmul {r : ℕ} (f : Poly r) : (5 : ℕ) • f = 0 := by
  funext α
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
    show ((5 : ℕ) : ZMod 5) = 0 from rfl, zero_mul]

private lemma pr_pow_of_x_zero {r : ℕ} {U : MidSub r} (f : idealU U) (n : ℕ) :
    (⟨f, 0⟩ : Pr U) ^ n = ⟨n • f, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine Pr.ext ?_ (add_zero 0)
    rw [pr_mul_f, idealAct_zero, succ_nsmul]

private lemma pr_pow_25 {r : ℕ} {U : MidSub r} (g : Pr U) : g ^ 25 = 1 := by
  have hx5 : (g ^ 5).x = 0 := by
    rw [pr_pow_x]
    funext i
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
      show ((5 : ℕ) : ZMod 5) = 0 from rfl, zero_mul]
  have hg5 : g ^ 5 = ⟨(g ^ 5).f, 0⟩ := Pr.ext rfl hx5
  rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul, hg5, pr_pow_of_x_zero]
  refine Pr.ext ?_ rfl
  exact Subtype.ext (zmod5_five_nsmul (g ^ 5).f.1)

private def prTopHom {r : ℕ} (U : MidSub r) : Pr U →* Multiplicative (Er r) where
  toFun g := Multiplicative.ofAdd g.x
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma pr_comm_mem_ideal {r : ℕ} {U : MidSub r} (a b : Pr U) :
    (a⁻¹ * b⁻¹ * a * b).x = 0 := by
  simp only [pr_mul_x, pr_inv_x]; abel

private lemma pr_ideal_comm {r : ℕ} {U : MidSub r} (a b : Pr U) (ha : a.x = 0) (hb : b.x = 0) :
    a * b = b * a := by
  refine Pr.ext ?_ (by rw [pr_mul_x, pr_mul_x, ha, hb])
  rw [pr_mul_f, pr_mul_f, ha, hb, idealAct_zero, idealAct_zero, add_comm]

/-! #### Faithful transitive action of `Pr U` on `OmegaR r` -/

private abbrev OmegaR (r : ℕ) : Type := ZMod 5 × Er r

private lemma card_omegaR (r : ℕ) : Fintype.card (OmegaR r) = 5 ^ (r + 1) := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ']

private noncomputable def prAct {r : ℕ} {U : MidSub r} (g : Pr U) (w : OmegaR r) : OmegaR r :=
  (w.1 + erEnd (-w.2 - g.x) g.f.1 (mtop r), w.2 + g.x)

private lemma prAct_one {r : ℕ} {U : MidSub r} (w : OmegaR r) : prAct (1 : Pr U) w = w := by
  apply Prod.ext
  · change w.1 + erEnd (-w.2 - 0) 0 (mtop r) = w.1
    rw [map_zero, Pi.zero_apply, add_zero]
  · exact add_zero w.2

private lemma prAct_mul {r : ℕ} {U : MidSub r} (g1 g2 : Pr U) (w : OmegaR r) :
    prAct (g1 * g2) w = prAct g1 (prAct g2 w) := by
  apply Prod.ext
  · change w.1 + erEnd (-w.2 - (g1.x + g2.x)) (g1.f.1 + erEnd g1.x g2.f.1) (mtop r) =
      w.1 + erEnd (-w.2 - g2.x) g2.f.1 (mtop r) +
        erEnd (-(w.2 + g2.x) - g1.x) g1.f.1 (mtop r)
    rw [map_add, Pi.add_apply, ← Module.End.mul_apply, ← erEnd_add]
    have h1 : -w.2 - (g1.x + g2.x) + g1.x = -w.2 - g2.x := by abel
    have h2 : -(w.2 + g2.x) - g1.x = -w.2 - (g1.x + g2.x) := by abel
    rw [h1, h2]; ring
  · change w.2 + (g1.x + g2.x) = w.2 + g2.x + g1.x; abel

private lemma prAct_faithful {r : ℕ} {U : MidSub r} {g : Pr U}
    (hg : ∀ w : OmegaR r, prAct g w = w) : g = 1 := by
  have hx : g.x = 0 := by
    have := congr_arg Prod.snd (hg (0, 0))
    simpa [prAct] using this
  refine Pr.ext (Subtype.ext ?_) hx
  refine poly_eq_zero_of_erEnd_mtop fun y => ?_
  have := congr_arg Prod.fst (hg (0, -y))
  simp only [prAct, hx, sub_zero, neg_neg, zero_add] at this
  exact this

private lemma prAct_transitive {r : ℕ} (hr : 16 ≤ r) (U : MidSub r) (w1 w2 : OmegaR r) :
    ∃ g : Pr U, prAct g w1 = w2 := by
  classical
  have hklt : optK r < 4 * r := by have := optK_add_three_le hr; omega
  let x : Er r := w2.2 - w1.2
  let c : ZMod 5 := w2.1 - w1.1
  let f0 : Poly r := Pi.single (mtop r) c
  have hf0_mem : f0 ∈ idealU U := by
    refine highSub_succ_le_idealU U fun α hα => ?_
    have hne : α ≠ mtop r := fun he => by rw [he, mdeg_mtop] at hα; omega
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 5) hne c
  have hfix : ∀ z : Er r, erEnd z f0 = f0 := fun z => by
    have hsub : erEnd z f0 - f0 ∈ highSub r (4 * r + 1) :=
      erEnd_sub_mem_highSub z (fun α hα => by
        have hne : α ≠ mtop r := fun he => by rw [he, mdeg_mtop] at hα; omega
        exact Pi.single_eq_of_ne (M := fun _ => ZMod 5) hne c)
    funext α
    have h0 : (erEnd z f0 - f0) α = 0 := hsub α (Nat.lt_succ_of_le (mdeg_le α))
    exact sub_eq_zero.mp h0
  refine ⟨⟨⟨f0, hf0_mem⟩, x⟩, Prod.ext ?_ ?_⟩
  · simp only [prAct, hfix, f0, Pi.single_eq_same, c]; ring
  · simp only [prAct, x]; abel

/-! #### Uniqueness of the maximum-order abelian subgroup and isomorphism rigidity -/

private noncomputable def idealSub {r : ℕ} (U : MidSub r) : Subgroup (Pr U) where
  carrier := {g | g.x = 0}
  one_mem' := rfl
  mul_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  inv_mem' ha := by change -_ = 0; rw [ha, neg_zero]

private lemma card_idealSub {r : ℕ} (U : MidSub r) :
    Nat.card (idealSub U) = idealUCard r := by
  let e : idealSub U ≃ idealU U :=
    { toFun := fun g => g.1.f
      invFun := fun f => ⟨⟨f, 0⟩, rfl⟩
      left_inv := fun g => Subtype.ext (Pr.ext rfl g.2.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_idealU]

private lemma pr_comm_ideal_iff {r : ℕ} {U : MidSub r} (f : idealU U) (g : Pr U) :
    (⟨f, 0⟩ : Pr U) * g = g * ⟨f, 0⟩ ↔ erEnd g.x f.1 = f.1 := by
  constructor
  · intro h
    have hf : f + idealAct 0 g.f = g.f + idealAct g.x f := congr_arg Pr.f h
    rw [idealAct_zero, add_comm f g.f] at hf
    exact (congr_arg Subtype.val (add_left_cancel hf)).symm
  · intro h
    refine Pr.ext ?_ (by rw [pr_mul_x, pr_mul_x, zero_add, add_zero])
    rw [pr_mul_f, pr_mul_f, idealAct_zero, show idealAct g.x f = f from Subtype.ext h, add_comm]

private def testMonom {r : ℕ} (i : Fin r) (s : Option (Fin r)) : Monom r :=
  match s with
  | none => fun k => if k = i then ⟨3, by omega⟩ else ⟨4, by omega⟩
  | some a => fun k =>
      ⟨4 - ((if k = i then 1 else 0) + (if k = a then 1 else 0)), by omega⟩

private lemma mdeg_testMonom_none {r : ℕ} (i : Fin r) :
    mdeg (testMonom i none) = 4 * r - 1 := by
  have h1 : ∑ k : Fin r, (if k = i then (1 : ℕ) else 0) = 1 := by simp
  have hsum : mdeg (testMonom i none) + 1 = 4 * r := by
    change (∑ k : Fin r, (testMonom i none k).1) + 1 = 4 * r
    conv_lhs => rw [← h1]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ k : Fin r, (testMonom i none k).1 + (if k = i then 1 else 0) = 4 := fun k => by
      dsimp only [testMonom]; split_ifs <;> rfl
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  omega

private lemma mdeg_testMonom_some {r : ℕ} (i a : Fin r) :
    mdeg (testMonom i (some a)) = 4 * r - 2 := by
  have h2 : ∑ k : Fin r, ((if k = i then (1 : ℕ) else 0) + (if k = a then 1 else 0)) = 2 := by
    rw [Finset.sum_add_distrib]; simp
  have hsum : mdeg (testMonom i (some a)) + 2 = 4 * r := by
    change (∑ k : Fin r, (testMonom i (some a) k).1) + 2 = 4 * r
    conv_lhs => rw [← h2]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ k : Fin r, (testMonom i (some a) k).1 +
        ((if k = i then 1 else 0) + (if k = a then 1 else 0)) = 4 := fun k => by
      dsimp only [testMonom]; split_ifs <;> omega
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  omega

private lemma erEnd_linear_part {r d : ℕ} (x : Er r) {f : Poly r} (hf : f ∈ highSub r d) :
    erEnd x f - f - ∑ j : Fin r, x j • deltaShift j f ∈ highSub r (d + 2) := by
  have huni : ∀ (j : Fin r) (k : ℕ) (g : Poly r), g ∈ highSub r d →
      (uniShift j ^ k) g - g - (k : ZMod 5) • deltaShift j g ∈ highSub r (d + 2) := by
    intro j k
    induction k with
    | zero =>
      intro g _; simp [(highSub r (d + 2)).zero_mem]
    | succ k ih =>
      intro g hg
      have hgk_sub := uniShift_pow_sub_mem_highSub j k hg
      have hshift_sub : deltaShift j ((uniShift j ^ k) g - g) ∈ highSub r (d + 2) :=
        deltaShift_mem_highSub j hgk_sub
      have hdecomp : (uniShift j ^ (k + 1)) g - g - ((k + 1 : ℕ) : ZMod 5) • deltaShift j g =
          ((uniShift j ^ k) g - g - (k : ZMod 5) • deltaShift j g) +
            deltaShift j ((uniShift j ^ k) g - g) := by
        rw [pow_succ', Module.End.mul_apply]; unfold uniShift
        rw [LinearMap.add_apply, Module.End.one_apply, map_sub, Nat.cast_add, Nat.cast_one,
          add_smul, one_smul]
        abel
      rw [hdecomp]
      exact (highSub r (d + 2)).add_mem (ih g hg) hshift_sub
  have hsub_list : ∀ M : List (Fin r), erListEnd M x f - f ∈ highSub r (d + 1) := by
    intro M
    induction M with
    | nil => change f - f ∈ _; rw [sub_self]; exact (highSub r (d + 1)).zero_mem
    | cons i is ihs =>
      rw [erListEnd_cons, Module.End.mul_apply]
      have h1 : erListEnd is x f ∈ highSub r d := fun α hα => by
        have h0 := ihs α (Nat.lt_succ_of_lt hα)
        rw [Pi.sub_apply, hf α hα, sub_zero] at h0; exact h0
      have hsp : (uniShift i ^ (x i).val) (erListEnd is x f) - f =
          ((uniShift i ^ (x i).val) (erListEnd is x f) - erListEnd is x f) +
            (erListEnd is x f - f) := by abel
      rw [hsp]
      exact (highSub r (d + 1)).add_mem (uniShift_pow_sub_mem_highSub i _ h1) ihs
  have hlist : ∀ M : List (Fin r), M.Nodup →
      erListEnd M x f - f - ∑ j ∈ M.toFinset, x j • deltaShift j f ∈ highSub r (d + 2) := by
    intro M hM
    induction M with
    | nil => simp [erListEnd, (highSub r (d + 2)).zero_mem]
    | cons j js ih =>
      rcases List.nodup_cons.mp hM with ⟨hjn, hnd'⟩
      have hjnf : j ∉ js.toFinset := by simpa using hjn
      rw [erListEnd_cons, Module.End.mul_apply, List.toFinset_cons, Finset.sum_insert hjnf]
      set g := erListEnd js x f
      have hg_sub : g - f ∈ highSub r (d + 1) := hsub_list js
      have hg : g ∈ highSub r d := fun α hα => by
        have h0 := hg_sub α (Nat.lt_succ_of_lt hα)
        rw [Pi.sub_apply, hf α hα, sub_zero] at h0; exact h0
      have h1 := huni j (x j).val g hg
      rw [ZMod.natCast_zmod_val] at h1
      have h2 : x j • deltaShift j (g - f) ∈ highSub r (d + 2) :=
        (highSub r (d + 2)).smul_mem (x j) (deltaShift_mem_highSub j hg_sub)
      have h3 := ih hnd'
      have hdecomp : (uniShift j ^ (x j).val) g - f -
          (x j • deltaShift j f + ∑ i ∈ js.toFinset, x i • deltaShift i f) =
        ((uniShift j ^ (x j).val) g - g - x j • deltaShift j g) +
          x j • deltaShift j (g - f) +
          (g - f - ∑ i ∈ js.toFinset, x i • deltaShift i f) := by
        rw [map_sub, smul_sub]; abel
      rw [hdecomp]
      exact (highSub r (d + 2)).add_mem ((highSub r (d + 2)).add_mem h1 h2) h3
  have htf : (List.finRange r).toFinset = Finset.univ := by ext j; simp
  unfold erEnd
  rw [← htf]
  exact hlist (List.finRange r) (List.nodup_finRange r)

private lemma max_abelian_eq_idealSub {r : ℕ} (hr : 16 ≤ r) (U : MidSub r)
    (A : Subgroup (Pr U)) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcard : idealUCard r ≤ Nat.card A) : A = idealSub U := by
  classical
  have hle_sub : A ≤ idealSub U := by
    by_contra hnot
    have hex : ∃ g ∈ A, g.x ≠ 0 := by
      by_contra hno
      exact hnot fun g hg => by
        by_contra hgx
        exact hno ⟨g, hg, hgx⟩
    rcases hex with ⟨g0, hg0, hx0⟩
    have hex_i : ∃ i : Fin r, g0.x i ≠ 0 := by
      by_contra hno
      exact hx0 (funext fun i => by by_contra hi; exact hno ⟨i, hi⟩)
    rcases hex_i with ⟨i, hi0⟩
    -- Define `A0 ≤ idealU U` as `{f | (f, 0) ∈ A}`
    let A0 : Submodule (ZMod 5) (idealU U) :=
      { carrier := {f | (⟨f, 0⟩ : Pr U) ∈ A}
        zero_mem' := A.one_mem
        add_mem' := fun {f1 f2} h1 h2 => by
          have hm := A.mul_mem h1 h2
          have he : (⟨f1, 0⟩ : Pr U) * ⟨f2, 0⟩ = ⟨f1 + f2, 0⟩ :=
            Pr.ext (by rw [pr_mul_f, idealAct_zero]) (add_zero 0)
          rwa [he] at hm
        smul_mem' := fun c f hf => by
          have hp := A.pow_mem hf c.val
          rw [pr_pow_of_x_zero] at hp
          have he : c.val • f = c • f := Subtype.ext (funext fun α => by
            simp only [SetLike.val_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
              nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val])
          rwa [he] at hp }
    -- Every `f ∈ A0` satisfies `erEnd g0.x f.1 = f.1`
    have hfix : ∀ f ∈ A0, erEnd g0.x f.1 = f.1 := fun f hf =>
      (pr_comm_ideal_iff f g0).mp (hcomm ⟨f, 0⟩ hf g0 hg0)
    -- Construct an `(r + 1)`-dimensional test subspace `T ≤ idealU U` with `A0 ⊓ T = ⊥`
    have hk3 : optK r + 3 ≤ 4 * r := optK_add_three_le hr
    have htm_mem : ∀ s : Option (Fin r), Pi.single (testMonom i s) (1 : ZMod 5) ∈ idealU U := by
      intro s
      refine highSub_succ_le_idealU U fun α hα => ?_
      have hne : α ≠ testMonom i s := fun he => by
        cases s with
        | none => rw [he, mdeg_testMonom_none] at hα; omega
        | some _ => rw [he, mdeg_testMonom_some] at hα; omega
      exact Pi.single_eq_of_ne (M := fun _ => ZMod 5) hne 1
    let emb : (Option (Fin r) → ZMod 5) →ₗ[ZMod 5] idealU U :=
      { toFun := fun c =>
          ∑ s : Option (Fin r), c s • ⟨Pi.single (testMonom i s) 1, htm_mem s⟩
        map_add' := fun c1 c2 => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have htm_inj : Function.Injective (testMonom i) := by
      intro s1 s2 hs
      have hd : mdeg (testMonom i s1) = mdeg (testMonom i s2) := congr_arg mdeg hs
      cases s1 with
      | none =>
        cases s2 with
        | none => rfl
        | some b => rw [mdeg_testMonom_none, mdeg_testMonom_some] at hd; omega
      | some a =>
        cases s2 with
        | none => rw [mdeg_testMonom_some, mdeg_testMonom_none] at hd; omega
        | some b =>
          congr 1
          by_contra hab
          by_cases hai : a = i
          · subst hai
            have h1 := congr_arg Fin.val (congr_fun hs a)
            simp [testMonom, hab] at h1
          · have h1 := congr_arg Fin.val (congr_fun hs a)
            simp [testMonom, hai, hab] at h1
    have hemb_val : ∀ (c : Option (Fin r) → ZMod 5) (α : Monom r),
        (emb c).1 α = ∑ s : Option (Fin r),
          if α = testMonom i s then c s else 0 := fun c α => by
      have hv : (emb c).1 = ∑ s : Option (Fin r), c s • Pi.single (testMonom i s) (1 : ZMod 5) :=
        Submodule.coe_sum _ _ _
      rw [hv, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Pi.single_apply]
    have hemb_inj : Function.Injective emb := fun c1 c2 hc => funext fun s => by
      have h1 := congr_fun (congr_arg Subtype.val hc) (testMonom i s)
      rw [hemb_val, hemb_val,
        Finset.sum_eq_single s (fun s' _ hne => if_neg fun h => hne (htm_inj h.symm))
          (fun h => absurd (Finset.mem_univ s) h),
        Finset.sum_eq_single s (fun s' _ hne => if_neg fun h => hne (htm_inj h.symm))
          (fun h => absurd (Finset.mem_univ s) h),
        if_pos rfl, if_pos rfl] at h1
      exact h1
    have hdisj : A0 ⊓ LinearMap.range emb = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f ⟨hfA, hfT⟩
      rcases hfT with ⟨c, rfl⟩
      have hfx : erEnd g0.x (emb c).1 - (emb c).1 = 0 := sub_eq_zero.mpr (hfix (emb c) hfA)
      -- First show `c (some a) = 0` for all `a : Fin r` using degree `4 * r - 1`
      have hhigh2 : (emb c).1 ∈ highSub r (4 * r - 2) := fun α hα => by
        rw [hemb_val]
        refine Finset.sum_eq_zero fun s _ => if_neg fun he => ?_
        cases s with
        | none => rw [he, mdeg_testMonom_none] at hα; omega
        | some _ => rw [he, mdeg_testMonom_some] at hα; omega
      have hlin2 := erEnd_linear_part g0.x hhigh2
      have heval_lin : ∀ a : Fin r,
          (∑ j : Fin r, g0.x j * deltaShift j (emb c).1
            (fun k => if k = a then ⟨3, by omega⟩ else ⟨4, by omega⟩)) = 0 := by
        intro a
        let γ : Monom r := fun k => if k = a then ⟨3, by omega⟩ else ⟨4, by omega⟩
        have hγdeg : mdeg γ < 4 * r - 2 + 2 := by
          have : mdeg γ = mdeg (testMonom a none) := rfl
          rw [this, mdeg_testMonom_none]; omega
        have h0 := hlin2 γ hγdeg
        rw [Pi.sub_apply, hfx, Pi.zero_apply, zero_sub, neg_eq_zero, Finset.sum_apply] at h0
        exact h0
      have hcsome_ne : ∀ a : Fin r, a ≠ i → c (some a) = 0 := by
        intro a hai
        let γ : Monom r := fun k => if k = a then ⟨3, by omega⟩ else ⟨4, by omega⟩
        have hev := heval_lin a
        change (∑ j : Fin r, g0.x j * deltaShift j (emb c).1 γ) = 0 at hev
        have hsingle : (∑ j : Fin r, g0.x j * deltaShift j (emb c).1 γ) =
            g0.x i * c (some a) := by
          rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
          · have hipos : 0 < (γ i).1 := by dsimp only [γ]; split_ifs <;> norm_num
            rw [deltaShift_apply, dif_pos hipos, hemb_val]
            have heq : monomDec γ i hipos = testMonom i (some a) := by
              funext k; apply Fin.ext
              by_cases hki : k = i
              · subst hki; simp [monomDec, γ, testMonom, Ne.symm hai]
              · rw [monomDec, Function.update_of_ne hki]
                by_cases hka : k = a
                · subst hka; simp [γ, testMonom, hai]
                · simp [γ, testMonom, hki, hka]
            rw [Finset.sum_eq_single (some a)
              (fun s _ hne => if_neg fun h => hne (htm_inj (heq.symm.trans h).symm))
              (fun h => absurd (Finset.mem_univ _) h), if_pos heq]
          · have hjpos : 0 < (γ j).1 := by dsimp only [γ]; split_ifs <;> norm_num
            rw [deltaShift_apply, dif_pos hjpos, hemb_val, Finset.sum_eq_zero fun s _ =>
              if_neg fun hs => ?_, mul_zero]
            have hvi := congr_arg Fin.val (congr_fun hs i)
            have hli : (monomDec γ j hjpos i).1 = 4 := by
              simp [monomDec, γ, Function.update_of_ne (Ne.symm hji), Ne.symm hai]
            rw [hli] at hvi
            cases s with
            | none => simp [testMonom] at hvi
            | some b => by_cases hib : i = b <;> simp [testMonom, hib] at hvi
        rw [hsingle] at hev
        exact (mul_eq_zero.mp hev).resolve_left hi0
      have hcsome_i : c (some i) = 0 := by
        let γ : Monom r := fun k => if k = i then ⟨3, by omega⟩ else ⟨4, by omega⟩
        have hev := heval_lin i
        change (∑ j : Fin r, g0.x j * deltaShift j (emb c).1 γ) = 0 at hev
        have hsingle : (∑ j : Fin r, g0.x j * deltaShift j (emb c).1 γ) =
            g0.x i * c (some i) := by
          rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
          · have hipos : 0 < (γ i).1 := by dsimp only [γ]; split_ifs <;> norm_num
            rw [deltaShift_apply, dif_pos hipos, hemb_val]
            have heq : monomDec γ i hipos = testMonom i (some i) := by
              funext k; apply Fin.ext
              by_cases hki : k = i <;> simp [monomDec, γ, testMonom, hki, Function.update_of_ne]
            rw [Finset.sum_eq_single (some i)
              (fun s _ hne => if_neg fun h => hne (htm_inj (heq.symm.trans h).symm))
              (fun h => absurd (Finset.mem_univ _) h), if_pos heq]
          · have hjpos : 0 < (γ j).1 := by dsimp only [γ]; split_ifs <;> norm_num
            rw [deltaShift_apply, dif_pos hjpos, hemb_val]
            have heq : monomDec γ j hjpos = testMonom i (some j) := by
              funext k; apply Fin.ext
              by_cases hkj : k = j
              · rw [hkj]; simp [monomDec, γ, testMonom, hji]
              · rw [monomDec, Function.update_of_ne hkj]
                by_cases hki : k = i
                · subst hki; simp [γ, testMonom, Ne.symm hji]
                · simp [γ, testMonom, hkj, hki]
            rw [Finset.sum_eq_single (some j)
              (fun s _ hne => if_neg fun h => hne (htm_inj (heq.symm.trans h).symm))
              (fun h => absurd (Finset.mem_univ _) h), if_pos heq, hcsome_ne j hji, mul_zero]
        rw [hsingle] at hev
        exact (mul_eq_zero.mp hev).resolve_left hi0
      have hcsome : ∀ a : Fin r, c (some a) = 0 := fun a =>
        if hai : a = i then hai ▸ hcsome_i else hcsome_ne a hai
      -- Finally show `c none = 0` at `mtop r` (degree `4 * r`)
      have hhigh1 : (emb c).1 ∈ highSub r (4 * r - 1) := fun α hα => by
        rw [hemb_val]
        refine Finset.sum_eq_zero fun s _ => ?_
        cases s with
        | none =>
          exact if_neg fun he => by rw [he, mdeg_testMonom_none] at hα; omega
        | some a => rw [hcsome a, ite_self]
      have hlin1 := erEnd_linear_part g0.x hhigh1 (mtop r) (by rw [mdeg_mtop]; omega)
      rw [Pi.sub_apply, hfx, Pi.zero_apply, zero_sub, neg_eq_zero, Finset.sum_apply] at hlin1
      have htop_eval : (∑ j : Fin r, g0.x j • deltaShift j (emb c).1 (mtop r)) =
          g0.x i * c none := by
        rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
        · have hipos : 0 < (mtop r i).1 := by change 0 < 4; omega
          rw [smul_eq_mul, deltaShift_apply, dif_pos hipos, hemb_val]
          have heq : monomDec (mtop r) i hipos = testMonom i none := by
            funext k; apply Fin.ext
            by_cases hki : k = i <;> simp [monomDec, mtop, testMonom, hki, Function.update_of_ne]
          rw [Finset.sum_eq_single none
            (fun s _ hne => if_neg fun h => hne (htm_inj (heq.symm.trans h).symm))
            (fun h => absurd (Finset.mem_univ _) h), if_pos heq]
        · have hjpos : 0 < (mtop r j).1 := by change 0 < 4; omega
          rw [smul_eq_mul, deltaShift_apply, dif_pos hjpos, hemb_val,
            Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_, mul_zero]
          cases s with
          | none =>
            have hvi := congr_arg Fin.val (congr_fun hs i)
            simp [monomDec, mtop, testMonom, Function.update_of_ne (Ne.symm hji)] at hvi
          | some a =>
            have hd := congr_arg mdeg hs
            have hm1 := mdeg_monomDec (mtop r) j hjpos
            rw [mdeg_mtop] at hm1
            rw [mdeg_testMonom_some] at hd
            omega
      have hlin1' : g0.x i * c none = 0 := htop_eval.symm.trans hlin1
      have hcnone : c none = 0 := (mul_eq_zero.mp hlin1').resolve_left hi0
      have hc0 : c = 0 := funext fun s => by
        cases s with | none => exact hcnone | some a => exact hcsome a
      exact hc0 ▸ emb.map_zero
    -- Dimension bound: `finrank A0 + (r + 1) ≤ finrank (idealU U)`
    have hdim : Module.finrank (ZMod 5) A0 + (r + 1) ≤ Module.finrank (ZMod 5) (idealU U) := by
      have hfrT : Module.finrank (ZMod 5) (LinearMap.range emb) = r + 1 := by
        rw [LinearMap.finrank_range_of_inj hemb_inj, finrank_zmod5_fun,
          Fintype.card_option, Fintype.card_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq A0 (LinearMap.range emb)
      rw [hdisj, finrank_bot, add_zero, hfrT] at hsup
      rw [← hsup]
      exact Submodule.finrank_le _
    have hcardA0 : Fintype.card A0 * 5 ^ (r + 1) ≤ idealUCard r := by
      rw [← card_idealU U, ← Nat.card_eq_fintype_card (α := A0),
        ← Nat.card_eq_fintype_card (α := idealU U),
        natCard_zmod5_mod A0, natCard_zmod5_mod (idealU U), ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hdim
    -- Coset bound: `Nat.card A ≤ Fintype.card A0 * 5 ^ r`
    have hcoset : Nat.card A ≤ Fintype.card A0 * 5 ^ r := by
      let rep : {x : Er r // ∃ g ∈ A, g.x = x} → A := fun x =>
        ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
      let phi : A → A0 × Er r := fun a =>
        let rx := rep ⟨a.1.x, a.1, a.2, rfl⟩
        have hrx : rx.1.x = a.1.x :=
          (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : ∃ g ∈ A, g.x = a.1.x)).2
        have hmem : a.1 * rx.1⁻¹ ∈ A := A.mul_mem a.2 (A.inv_mem rx.2)
        have hx0' : (a.1 * rx.1⁻¹).x = 0 := by rw [pr_mul_x, pr_inv_x, hrx, add_neg_cancel]
        have hfeq : (⟨(a.1 * rx.1⁻¹).f, 0⟩ : Pr U) = a.1 * rx.1⁻¹ := Pr.ext rfl hx0'.symm
        (⟨(a.1 * rx.1⁻¹).f, hfeq.symm ▸ hmem⟩, a.1.x)
      have hphi_inj : Function.Injective phi := fun a1 a2 h => by
        have hx : a1.1.x = a2.1.x := congr_arg Prod.snd h
        have hf : (a1.1 * (rep ⟨a1.1.x, a1.1, a1.2, rfl⟩).1⁻¹).f =
            (a2.1 * (rep ⟨a2.1.x, a2.1, a2.2, rfl⟩).1⁻¹).f :=
          congr_arg Subtype.val (congr_arg Prod.fst h)
        have hrep : rep ⟨a1.1.x, a1.1, a1.2, rfl⟩ = rep ⟨a2.1.x, a2.1, a2.2, rfl⟩ := by
          congr 1; exact Subtype.ext hx
        rw [← hrep] at hf
        set rx := (rep ⟨a1.1.x, a1.1, a1.2, rfl⟩).1
        have hrx : rx.x = a1.1.x :=
          (Classical.choose_spec (⟨a1.1, a1.2, rfl⟩ : ∃ g ∈ A, g.x = a1.1.x)).2
        have hmul_eq : a1.1 * rx⁻¹ = a2.1 * rx⁻¹ := Pr.ext hf (by
          rw [pr_mul_x, pr_mul_x, pr_inv_x, hrx, ← hx])
        exact Subtype.ext (mul_right_cancel hmul_eq)
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card A ≤ Fintype.card (A0 × Er r) := Fintype.card_le_of_injective phi hphi_inj
        _ = Fintype.card A0 * 5 ^ r := by
          rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpos : 0 < idealUCard r := by unfold idealUCard; positivity
    have : Nat.card A * 5 ≤ idealUCard r := by
      calc Nat.card A * 5 ≤ Fintype.card A0 * 5 ^ r * 5 := Nat.mul_le_mul_right _ hcoset
        _ = Fintype.card A0 * 5 ^ (r + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ idealUCard r := hcardA0
    omega
  exact Subgroup.eq_of_le_of_card_ge hle_sub (by rwa [card_idealSub])

private lemma pr_iso_maps_idealSub {r : ℕ} (hr : 16 ≤ r) {U1 U2 : MidSub r}
    (φ : Pr U1 ≃* Pr U2) : (idealSub U1).map φ.toMonoidHom = idealSub U2 := by
  refine max_abelian_eq_idealSub hr U2 _ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, pr_ideal_comm a b ha hb]
  · have hcard : Nat.card ((idealSub U1).map φ.toMonoidHom) = Nat.card (idealSub U1) :=
      Nat.card_congr (Subgroup.equivMapOfInjective (idealSub U1) φ.toMonoidHom φ.injective).symm
    rw [hcard, card_idealSub]

private lemma card_pr_iso_class_le {r : ℕ} (hr : 16 ≤ r) (U : MidSub r) :
    Nat.card {U' : MidSub r // Nonempty (Pr U ≃* Pr U')} ≤ 5 ^ (r ^ 2 + 5 ^ r) := by
  classical
  let Target := (Er r →ₗ[ZMod 5] Er r) × (highSub r (optK r + 2) →ₗ[ZMod 5] ZMod 5)
  have hk2 : ∀ f : highSub r (optK r + 2), f.1 ∈ idealU U := fun f =>
    highSub_succ_le_idealU U fun α hα => f.2 α (Nat.lt_succ_of_lt hα)
  let sig : {U' : MidSub r // Nonempty (Pr U ≃* Pr U')} → Target := fun item =>
    let φ : Pr U ≃* Pr item.1 := Classical.choice item.2
    have hmap := pr_iso_maps_idealSub hr φ
    have hφI : ∀ f : idealU U, (φ ⟨f, 0⟩).x = 0 := fun f => by
      have : φ ⟨f, 0⟩ ∈ idealSub item.1 := hmap ▸ ⟨⟨f, 0⟩, rfl, rfl⟩
      exact this
    let ψ : Er r →ₗ[ZMod 5] Er r :=
      { toFun := fun x => (φ ⟨0, x⟩).x
        map_add' := fun x y => by
          have hm : (⟨0, x + y⟩ : Pr U) = ⟨0, x⟩ * ⟨0, y⟩ :=
            Pr.ext (by rw [pr_mul_f,
              show idealAct x (0 : idealU U) = 0 from Subtype.ext (map_zero _), add_zero]) rfl
          rw [hm, map_mul, pr_mul_x]
        map_smul' := fun c x => by
          have hp : (⟨0, c.val • x⟩ : Pr U) = (⟨0, x⟩ : Pr U) ^ c.val := by
            induction c.val with
            | zero => rfl
            | succ k ih =>
              rw [succ_nsmul, pow_succ, ← ih]
              exact Pr.ext (by rw [pr_mul_f,
                show idealAct (k • x) (0 : idealU U) = 0 from Subtype.ext (map_zero _),
                add_zero]) rfl
          have hcx : c.val • x = c • x := funext fun i => by
            simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val]
          rw [RingHom.id_apply, ← hcx, hp, map_pow, pr_pow_x]
          funext i
          simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val] }
    let θ : highSub r (optK r + 2) →ₗ[ZMod 5] ZMod 5 :=
      { toFun := fun f => (φ ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 (mtop r)
        map_add' := fun f1 f2 => by
          have hm : (⟨⟨(f1 + f2).1, hk2 (f1 + f2)⟩, 0⟩ : Pr U) =
              ⟨⟨f1.1, hk2 f1⟩, 0⟩ * ⟨⟨f2.1, hk2 f2⟩, 0⟩ :=
            Pr.ext (by rw [pr_mul_f, idealAct_zero]; rfl) (add_zero 0).symm
          rw [hm, map_mul, pr_mul_f, hφI ⟨f1.1, hk2 f1⟩, idealAct_zero]
          rfl
        map_smul' := fun c f => by
          have hp : (⟨⟨(c • f).1, hk2 (c • f)⟩, 0⟩ : Pr U) =
              (⟨⟨f.1, hk2 f⟩, 0⟩ : Pr U) ^ c.val := by
            rw [pr_pow_of_x_zero]
            refine Pr.ext (Subtype.ext (funext fun α => ?_)) rfl
            simp only [SetLike.val_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
              nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val]
          have hpowI : ∀ (g : Pr item.1), g.x = 0 → ∀ k : ℕ, (g ^ k).f = k • g.f := by
            intro g hgx k
            have hg : g = ⟨g.f, 0⟩ := Pr.ext rfl hgx
            rw [hg, pr_pow_of_x_zero]
          rw [RingHom.id_apply, hp, map_pow, hpowI _ (hφI ⟨f.1, hk2 f⟩)]
          change ((c.val • (φ ⟨⟨f.1, hk2 f⟩, 0⟩).f).1) (mtop r) =
            c * (φ ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 (mtop r)
          rw [Submodule.coe_smul_of_tower, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val] }
    (ψ, θ)
  have hsig_inj : Function.Injective sig := fun item1 item2 hsig => by
    let φ1 : Pr U ≃* Pr item1.1 := Classical.choice item1.2
    let φ2 : Pr U ≃* Pr item2.1 := Classical.choice item2.2
    have hψ : ∀ x : Er r, (φ1 ⟨0, x⟩).x = (φ2 ⟨0, x⟩).x := fun x =>
      congr_fun (congr_arg DFunLike.coe (congr_arg Prod.fst hsig)) x
    have hθ : ∀ f : highSub r (optK r + 2),
        (φ1 ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 (mtop r) = (φ2 ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 (mtop r) :=
      fun f => congr_fun (congr_arg DFunLike.coe (congr_arg Prod.snd hsig)) f
    have hequiv : ∀ {U' : MidSub r} (φ : Pr U ≃* Pr U') (f : idealU U) (x : Er r),
        (φ ⟨idealAct x f, 0⟩).f.1 = erEnd (φ ⟨0, x⟩).x (φ ⟨f, 0⟩).f.1 := by
      intro U' φ f x
      have hmap := pr_iso_maps_idealSub hr φ
      have hfx : (φ ⟨f, 0⟩).x = 0 := by
        have : φ ⟨f, 0⟩ ∈ idealSub U' := hmap ▸ ⟨⟨f, 0⟩, rfl, rfl⟩
        exact this
      have hconj : (⟨0, x⟩ : Pr U) * ⟨f, 0⟩ = ⟨idealAct x f, 0⟩ * ⟨0, x⟩ :=
        Pr.ext (by
          rw [pr_mul_f, pr_mul_f, zero_add,
            show idealAct 0 (0 : idealU U) = 0 from Subtype.ext (map_zero _), add_zero])
          (by rw [pr_mul_x, pr_mul_x, zero_add, add_zero])
      have himg := congr_arg Pr.f (congr_arg φ hconj)
      rw [map_mul, map_mul, pr_mul_f, pr_mul_f] at himg
      have hfx' : (φ ⟨idealAct x f, 0⟩).x = 0 := by
        have : φ ⟨idealAct x f, 0⟩ ∈ idealSub U' := hmap ▸ ⟨⟨idealAct x f, 0⟩, rfl, rfl⟩
        exact this
      rw [hfx', idealAct_zero, add_comm _ (φ ⟨0, x⟩).f] at himg
      exact (congr_arg Subtype.val (add_left_cancel himg)).symm
    have hsub_eq : ∀ {U' : MidSub r} (φ : Pr U ≃* Pr U') (f1 f2 : idealU U),
        (φ ⟨f1 - f2, 0⟩).f.1 = (φ ⟨f1, 0⟩).f.1 - (φ ⟨f2, 0⟩).f.1 := by
      intro U' φ f1 f2
      have hmap := pr_iso_maps_idealSub hr φ
      have hx : (φ ⟨f1 - f2, 0⟩).x = 0 := by
        have : φ ⟨f1 - f2, 0⟩ ∈ idealSub U' := hmap ▸ ⟨⟨f1 - f2, 0⟩, rfl, rfl⟩
        exact this
      have hm : (⟨f1, 0⟩ : Pr U) = ⟨f1 - f2, 0⟩ * ⟨f2, 0⟩ :=
        Pr.ext (by rw [pr_mul_f, idealAct_zero, sub_add_cancel]) (add_zero 0).symm
      have hf := congr_arg Subtype.val (congr_arg Pr.f (congr_arg φ hm))
      rw [map_mul, pr_mul_f, hx, idealAct_zero] at hf
      exact eq_sub_of_add_eq hf.symm
    have hψ_surj : Function.Surjective (fun x : Er r => (φ1 ⟨0, x⟩).x) := by
      intro y
      rcases φ1.surjective ⟨0, y⟩ with ⟨g, hg⟩
      refine ⟨g.x, ?_⟩
      have hsplit : g = ⟨g.f, 0⟩ * ⟨0, g.x⟩ :=
        Pr.ext (by rw [pr_mul_f,
          show idealAct 0 (0 : idealU U) = 0 from Subtype.ext (map_zero _), add_zero])
          (zero_add g.x).symm
      have hmap := pr_iso_maps_idealSub hr φ1
      have hfx : (φ1 ⟨g.f, 0⟩).x = 0 := by
        have : φ1 ⟨g.f, 0⟩ ∈ idealSub item1.1 := hmap ▸ ⟨⟨g.f, 0⟩, rfl, rfl⟩
        exact this
      have hy : (φ1 g).x = y := congr_arg Pr.x hg
      rw [hsplit, map_mul, pr_mul_x, hfx, zero_add] at hy
      exact hy
    -- Step 1: `Φ1 = Φ2` on `highSub r (optK r + 2)`
    have heq_high : ∀ f : highSub r (optK r + 2),
        (φ1 ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 = (φ2 ⟨⟨f.1, hk2 f⟩, 0⟩).f.1 := by
      intro f
      apply sub_eq_zero.mp
      refine poly_eq_zero_of_erEnd_mtop fun y => ?_
      rcases hψ_surj y with ⟨x, rfl⟩
      let fx : highSub r (optK r + 2) := ⟨erEnd x f.1, erEnd_mem_highSub x f.2⟩
      have h1 := hequiv φ1 ⟨f.1, hk2 f⟩ x
      have h2 := hequiv φ2 ⟨f.1, hk2 f⟩ x
      rw [← hψ x] at h2
      rw [map_sub, Pi.sub_apply, ← h1, ← h2]
      exact sub_eq_zero.mpr (hθ fx)
    -- Step 2: `Φ1 f` and `Φ2 f` agree at all `α` with `mdeg α ≤ 4 * r - 2` for every `f ∈ idealU U`
    have heq_mid : ∀ f : idealU U, midProj r (φ1 ⟨f, 0⟩).f.1 = midProj r (φ2 ⟨f, 0⟩).f.1 := by
      intro f
      have hdd : ∀ j1 j2 : Fin r,
          deltaShift j1 (deltaShift j2 ((φ1 ⟨f, 0⟩).f.1 - (φ2 ⟨f, 0⟩).f.1)) = 0 := by
        intro j1 j2
        rcases hψ_surj (Pi.single j1 1) with ⟨v1, hv1⟩
        rcases hψ_surj (Pi.single j2 1) with ⟨v2, hv2⟩
        let g1 : idealU U := idealAct v2 f - f
        let g2 : idealU U := idealAct v1 g1 - g1
        have hg1 : g1.1 ∈ highSub r (optK r + 1) := erEnd_sub_mem_highSub v2 f.2.1
        have hg2 : g2.1 ∈ highSub r (optK r + 2) := erEnd_sub_mem_highSub v1 hg1
        have hcalc : ∀ {U' : MidSub r} (φ : Pr U ≃* Pr U'),
            (φ ⟨0, v1⟩).x = Pi.single j1 1 → (φ ⟨0, v2⟩).x = Pi.single j2 1 →
            (φ ⟨g2, 0⟩).f.1 = deltaShift j1 (deltaShift j2 (φ ⟨f, 0⟩).f.1) := by
          intro U' φ ha1 ha2
          have hstep1 : (φ ⟨g1, 0⟩).f.1 = deltaShift j2 (φ ⟨f, 0⟩).f.1 := by
            rw [hsub_eq, hequiv, ha2, erEnd_single_one]
            unfold uniShift; simp
          rw [hsub_eq, hequiv, ha1, hstep1, erEnd_single_one]
          unfold uniShift; simp
        have hc1 := hcalc φ1 hv1 hv2
        have hc2 := hcalc φ2 ((hψ v1).symm.trans hv1) ((hψ v2).symm.trans hv2)
        have he := heq_high ⟨g2.1, hg2⟩
        change (φ1 ⟨g2, 0⟩).f.1 = (φ2 ⟨g2, 0⟩).f.1 at he
        rw [map_sub, map_sub, ← hc1, ← hc2, he, sub_self]
      funext s
      apply sub_eq_zero.mp
      set δ : Poly r := (φ1 ⟨f, 0⟩).f.1 - (φ2 ⟨f, 0⟩).f.1
      change δ s.1 = 0
      have hsdeg : mdeg s.1 + 3 ≤ 4 * r := by rw [s.2]; exact optK_add_three_le hr
      by_cases hex2 : ∃ j : Fin r, (s.1 j).1 ≤ 2
      · rcases hex2 with ⟨j, hj⟩
        let β1 : Monom r := Function.update s.1 j ⟨(s.1 j).1 + 1, by omega⟩
        let β2 : Monom r := Function.update s.1 j ⟨(s.1 j).1 + 2, by omega⟩
        have hz : deltaShift j (deltaShift j δ) β2 = 0 := by rw [hdd j j]; rfl
        have hp2 : 0 < (β2 j).1 := by simp [β2]
        have hd2 : monomDec β2 j hp2 = β1 := by
          funext k; by_cases hk : k = j
          · subst hk; simp [monomDec, β2, β1]
          · simp [monomDec, β2, β1, Function.update_of_ne hk]
        have hp1 : 0 < (β1 j).1 := by simp [β1]
        have hd1 : monomDec β1 j hp1 = s.1 := by
          funext k; by_cases hk : k = j
          · subst hk; simp [monomDec, β1]
          · simp [monomDec, β1, Function.update_of_ne hk]
        rw [deltaShift_apply, dif_pos hp2, hd2, deltaShift_apply, dif_pos hp1, hd1] at hz
        exact hz
      · have hge3 : ∀ j : Fin r, 3 ≤ (s.1 j).1 := fun j => by
          by_contra h; exact hex2 ⟨j, by omega⟩
        let s3 := Finset.univ.filter (fun j : Fin r => (s.1 j).1 = 3)
        have hs3_card : 2 ≤ s3.card := by
          have hsum : mdeg s.1 + s3.card = 4 * r := by
            unfold mdeg
            have hc : s3.card = ∑ j : Fin r, if (s.1 j).1 = 3 then 1 else 0 := by
              rw [Finset.sum_boole]; simp [s3]
            rw [hc, ← Finset.sum_add_distrib]
            have : ∀ j : Fin r, (s.1 j).1 + (if (s.1 j).1 = 3 then 1 else 0) = 4 := fun j => by
              have h1 := hge3 j; have h2 := (s.1 j).2; split_ifs <;> omega
            simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
          omega
        rcases Finset.one_lt_card.mp (by omega : 1 < s3.card) with ⟨j1, hj1, j2, hj2, hne⟩
        have hv1 : (s.1 j1).1 = 3 := (Finset.mem_filter.mp hj1).2
        have hv2 : (s.1 j2).1 = 3 := (Finset.mem_filter.mp hj2).2
        let β1 : Monom r := Function.update s.1 j2 ⟨4, by omega⟩
        let β2 : Monom r := Function.update β1 j1 ⟨4, by omega⟩
        have hz : deltaShift j1 (deltaShift j2 δ) β2 = 0 := by rw [hdd j1 j2]; rfl
        have hp2 : 0 < (β2 j1).1 := by simp [β2]
        have hd2 : monomDec β2 j1 hp2 = β1 := by
          funext k; by_cases hk : k = j1
          · subst hk; apply Fin.ext; simp [monomDec, β2, β1, Function.update_of_ne hne, hv1]
          · simp [monomDec, β2, Function.update_of_ne hk]
        have hp1 : 0 < (β1 j2).1 := by simp [β1]
        have hd1 : monomDec β1 j2 hp1 = s.1 := by
          funext k; by_cases hk : k = j2
          · subst hk; apply Fin.ext; simp [monomDec, β1, hv2]
          · simp [monomDec, β1, Function.update_of_ne hk]
        rw [deltaShift_apply, dif_pos hp2, hd2, deltaShift_apply, dif_pos hp1, hd1] at hz
        exact hz
    -- Step 3: conclude `item1.1 = item2.1`
    apply Subtype.ext; apply Subtype.ext
    have hsurjI : ∀ {U' : MidSub r} (φ : Pr U ≃* Pr U') (u : MidSpace r),
        u ∈ U'.1 ↔ ∃ f : idealU U, midProj r (φ ⟨f, 0⟩).f.1 = u := by
      intro U' φ u
      constructor
      · intro hu
        let f' : idealU U' :=
          ⟨fun α => if h : mdeg α = optK r then u ⟨α, h⟩ else 0,
            ⟨fun α hα => dif_neg (by omega),
              by
                have : (midProj r fun α => if h : mdeg α = optK r then u ⟨α, h⟩ else 0) = u :=
                  funext fun s => dif_pos s.2
                rwa [this]⟩⟩
        have hmap := pr_iso_maps_idealSub hr φ
        have hmem : (⟨f', 0⟩ : Pr U') ∈ (idealSub U).map φ.toMonoidHom := by
          rw [hmap]; rfl
        rcases hmem with ⟨g, hg, hge⟩
        have hgeq : g = ⟨g.f, 0⟩ := Pr.ext rfl hg
        refine ⟨g.f, ?_⟩
        have hge' : φ ⟨g.f, 0⟩ = ⟨f', 0⟩ := hgeq ▸ hge
        rw [hge']
        funext s; exact dif_pos s.2
      · rintro ⟨f, rfl⟩
        exact (φ ⟨f, 0⟩).f.2.2
    ext u
    rw [hsurjI φ1 u, hsurjI φ2 u]
    exact ⟨fun ⟨f, hf⟩ => ⟨f, (heq_mid f).symm.trans hf⟩,
      fun ⟨f, hf⟩ => ⟨f, (heq_mid f).trans hf⟩⟩
  let bW := Module.Basis.ofVectorSpace (ZMod 5) (highSub r (optK r + 2))
  let IW := Module.Basis.ofVectorSpaceIndex (ZMod 5) (highSub r (optK r + 2))
  have _ : Fintype IW := FiniteDimensional.fintypeBasisIndex bW
  let toMat : Target → (Fin r → Fin r → ZMod 5) × (IW → ZMod 5) :=
    fun p => (fun i j => p.1 (Pi.single i 1) j, fun i => p.2 (bW i))
  have htoMat_inj : Function.Injective toMat := fun p1 p2 h => by
    apply Prod.ext
    · apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ZMod 5) := by
        funext k; simp [Pi.single_apply]
      rw [hx, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      congr 1; funext j
      exact congr_fun (congr_fun (Prod.mk.inj h).1 i) j
    · exact bW.ext fun i => congr_fun (Prod.mk.inj h).2 i
  have hIW : Fintype.card IW ≤ 5 ^ r := by
    rw [← Module.finrank_eq_card_basis bW]
    calc Module.finrank (ZMod 5) (highSub r (optK r + 2))
        ≤ Module.finrank (ZMod 5) (Poly r) := Submodule.finrank_le _
      _ = 5 ^ r := by
          rw [finrank_zmod5_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {U' : MidSub r // Nonempty (Pr U ≃* Pr U')}
      ≤ Fintype.card ((Fin r → Fin r → ZMod 5) × (IW → ZMod 5)) :=
        Fintype.card_le_of_injective (toMat ∘ sig) (htoMat_inj.comp hsig_inj)
    _ = 5 ^ (r ^ 2) * 5 ^ Fintype.card IW := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, ← pow_mul, sq]
    _ ≤ 5 ^ (r ^ 2) * 5 ^ (5 ^ r) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hIW)
    _ = 5 ^ (r ^ 2 + 5 ^ r) := (pow_add _ _ _).symm

private def prIsoSetoid (r : ℕ) : Setoid (MidSub r) where
  r U1 U2 := Nonempty (Pr U1 ≃* Pr U2)
  iseqv :=
    ⟨fun U => ⟨MulEquiv.refl (Pr U)⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

private noncomputable def isRepSub {r : ℕ} (U : MidSub r) : Prop :=
  U = Quotient.out (Quotient.mk (prIsoSetoid r) U)

private abbrev RepSet (r : ℕ) : Type := {U : MidSub r // isRepSub U}

private noncomputable instance (r : ℕ) : Fintype (RepSet r) := by
  classical exact Subtype.fintype _

private lemma repSet_eq_of_iso {r : ℕ} {U1 U2 : RepSet r} (h : Nonempty (Pr U1.1 ≃* Pr U2.1)) :
    U1 = U2 := by
  apply Subtype.ext
  have hq : Quotient.mk (prIsoSetoid r) U1.1 = Quotient.mk (prIsoSetoid r) U2.1 :=
    Quotient.sound h
  exact U1.2.trans ((congr_arg Quotient.out hq).trans U2.2.symm)

private lemma card_repSet_ge {r : ℕ} (hr : 16 ≤ r) :
    5 ^ (optT r * (optD r - optT r) - (r ^ 2 + 5 ^ r)) ≤ Fintype.card (RepSet r) := by
  classical
  have hmul : Fintype.card (MidSub r) ≤ Fintype.card (RepSet r) * 5 ^ (r ^ 2 + 5 ^ r) := by
    let toRep : MidSub r → RepSet r := fun U =>
      let R := Quotient.out (Quotient.mk (prIsoSetoid r) U)
      ⟨R, by
        unfold isRepSub
        rw [Quotient.out_eq]⟩
    have hpart : Fintype.card (MidSub r) =
        ∑ R : RepSet r, (Finset.univ.filter (fun U : MidSub r => toRep U = R)).card := by
      rw [← Finset.card_biUnion (fun R1 _ R2 _ hne =>
        Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have huniv : Finset.univ.biUnion
          (fun R : RepSet r => Finset.univ.filter (fun U : MidSub r => toRep U = R)) =
          Finset.univ := by ext U; simp
      rw [huniv, Finset.card_univ]
    rw [hpart]
    calc ∑ R : RepSet r, (Finset.univ.filter (fun U : MidSub r => toRep U = R)).card
        ≤ ∑ _R : RepSet r, 5 ^ (r ^ 2 + 5 ^ r) := Finset.sum_le_sum fun R _ => by
          have hsub : (Finset.univ.filter (fun U : MidSub r => toRep U = R)).card ≤
              Nat.card {U' : MidSub r // Nonempty (Pr R.1 ≃* Pr U')} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            refine Finset.card_le_card fun U hU => ?_
            have hR : Quotient.out (Quotient.mk (prIsoSetoid r) U) = R.1 :=
              congr_arg Subtype.val (Finset.mem_filter.mp hU).2
            have hrel : (prIsoSetoid r).r (Quotient.out (Quotient.mk (prIsoSetoid r) U)) U :=
              Quotient.exact (Quotient.out_eq (Quotient.mk (prIsoSetoid r) U))
            rw [hR] at hrel
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, hrel⟩
          exact le_trans hsub (card_pr_iso_class_le hr R.1)
      _ = Fintype.card (RepSet r) * 5 ^ (r ^ 2 + 5 ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmid := card_midSub_ge r
  by_cases hle : r ^ 2 + 5 ^ r ≤ optT r * (optD r - optT r)
  · have hpos : 0 < 5 ^ (r ^ 2 + 5 ^ r) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    rw [← pow_add, Nat.sub_add_cancel hle]
    exact le_trans hmid hmul
  · have hsub0 : optT r * (optD r - optT r) - (r ^ 2 + 5 ^ r) = 0 := by omega
    rw [hsub0, pow_zero]
    have hne : Nonempty (MidSub r) := Fintype.card_pos_iff.mp
      (lt_of_lt_of_le (by positivity) hmid)
    rcases hne with ⟨U0⟩
    have hR : Nonempty (RepSet r) :=
      ⟨⟨Quotient.out (Quotient.mk (prIsoSetoid r) U0), by unfold isRepSub; rw [Quotient.out_eq]⟩⟩
    exact Fintype.card_pos_iff.mpr hR

/-! ### Section 3: Geometric Sperner schedule and tag groups `TagGroup t` -/

private def schedR : ℕ → ℕ
  | 0 => 2 ^ 240
  | t + 1 => (5 * schedR t) / 4

private lemma schedR_ge_init (t : ℕ) : 2 ^ 240 ≤ schedR t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    unfold schedR
    omega

private lemma schedR_ge_16 (t : ℕ) : 16 ≤ schedR t :=
  le_trans (by norm_num : 16 ≤ 2 ^ 240) (schedR_ge_init t)

private lemma schedR_strictMono : StrictMono schedR := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have h := schedR_ge_16 t
  change schedR t < (5 * schedR t) / 4
  omega

private lemma schedR_shift_350 (t : ℕ) : 2 ^ 112 * schedR t ≤ schedR (t + 350) := by
  have hinv : ∀ k : ℕ,
      5 ^ k * (schedR t - 3) + 3 * 4 ^ k ≤ 4 ^ k * schedR (t + k) := by
    intro k
    induction k with
    | zero =>
      have hge := schedR_ge_16 t
      simp only [pow_zero, one_mul, mul_one, Nat.add_zero]
      omega
    | succ k ih =>
      have hstep : 5 * schedR (t + k) ≤ 4 * schedR (t + (k + 1)) + 3 := by
        rw [← Nat.add_assoc]
        change 5 * schedR (t + k) ≤ 4 * ((5 * schedR (t + k)) / 4) + 3
        omega
      have h1 : 5 * (5 ^ k * (schedR t - 3) + 3 * 4 ^ k) ≤ 5 * (4 ^ k * schedR (t + k)) :=
        Nat.mul_le_mul_left 5 ih
      have h2 : 4 ^ k * (5 * schedR (t + k)) ≤ 4 ^ k * (4 * schedR (t + (k + 1)) + 3) :=
        Nat.mul_le_mul_left (4 ^ k) hstep
      have h3 : 5 ^ (k + 1) * (schedR t - 3) + 15 * 4 ^ k =
          5 * (5 ^ k * (schedR t - 3) + 3 * 4 ^ k) := by rw [pow_succ']; ring
      have h4 : 5 * (4 ^ k * schedR (t + k)) = 4 ^ k * (5 * schedR (t + k)) := by ring
      have h5 : 4 ^ k * (4 * schedR (t + (k + 1)) + 3) =
          4 ^ (k + 1) * schedR (t + (k + 1)) + 3 * 4 ^ k := by rw [pow_succ']; ring
      have h6 : 3 * 4 ^ (k + 1) = 12 * 4 ^ k := by rw [pow_succ']; ring
      omega
  have h350 := hinv 350
  have hnum : 3 * (4 ^ 350 * 2 ^ 112) ≤ 2 * 5 ^ 350 := by
    have h70 : 101 * (4 ^ 70 * 2 ^ 22) ≤ 70 * 5 ^ 70 := by norm_num
    have h70_5 : (101 * (4 ^ 70 * 2 ^ 22)) ^ 5 ≤ (70 * 5 ^ 70) ^ 5 :=
      Nat.pow_le_pow_left h70 5
    have hcoef : 3 * (70 ^ 5 * 2 ^ 2) ≤ 2 * 101 ^ 5 := by norm_num
    have hpos : 0 < 70 ^ 5 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have h4 : (4 ^ 70) ^ 5 = 4 ^ 350 := by rw [← pow_mul]
    have h5 : (5 ^ 70) ^ 5 = 5 ^ 350 := by rw [← pow_mul]
    have h2 : 2 ^ 2 * (2 ^ 22) ^ 5 = 2 ^ 112 := by rw [← pow_mul, ← pow_add]
    calc 70 ^ 5 * (3 * (4 ^ 350 * 2 ^ 112))
        = 70 ^ 5 * (3 * ((4 ^ 70) ^ 5 * (2 ^ 2 * (2 ^ 22) ^ 5))) := by rw [h4, h2]
      _ = (3 * (70 ^ 5 * 2 ^ 2)) * (4 ^ 70 * 2 ^ 22) ^ 5 := by rw [mul_pow]; ring
      _ ≤ (2 * 101 ^ 5) * (4 ^ 70 * 2 ^ 22) ^ 5 := Nat.mul_le_mul_right _ hcoef
      _ = 2 * (101 * (4 ^ 70 * 2 ^ 22)) ^ 5 := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2 * (70 * 5 ^ 70) ^ 5 := Nat.mul_le_mul_left 2 h70_5
      _ = 70 ^ 5 * (2 * (5 ^ 70) ^ 5) := by rw [mul_pow]; ring
      _ = 70 ^ 5 * (2 * 5 ^ 350) := by rw [h5]
  have hst : 2 * schedR t ≤ 3 * (schedR t - 3) := by
    have hge : 16 ≤ schedR t := schedR_ge_16 t
    clear hinv h350 hnum; omega
  have habs : ∀ (p q k a b : ℕ), 3 * (p * k) ≤ 2 * q → 2 * a ≤ 3 * (a - 3) →
      q * (a - 3) + 3 * p ≤ p * b → 0 < p → k * a ≤ b := by
    intro p q k a b h1 h2 h3 hp
    have hpos : 0 < 2 * p := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc 2 * p * (k * a) = (p * k) * (2 * a) := by ring
      _ ≤ (p * k) * (3 * (a - 3)) := Nat.mul_le_mul_left _ h2
      _ = (3 * (p * k)) * (a - 3) := by ring
      _ ≤ (2 * q) * (a - 3) := Nat.mul_le_mul_right _ h1
      _ = 2 * (q * (a - 3)) := by ring
      _ ≤ 2 * (q * (a - 3) + 3 * p) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
      _ ≤ 2 * (p * b) := Nat.mul_le_mul_left 2 h3
      _ = 2 * p * b := by ring
  exact habs (4 ^ 350) (5 ^ 350) (2 ^ 112) (schedR t) (schedR (t + 350))
    hnum hst h350 (by positivity)

private lemma schedR_block_lower (t : ℕ) : 2 ^ (240 + 112 * (t / 350)) ≤ schedR t := by
  have hblock : ∀ k : ℕ, 2 ^ (240 + 112 * k) ≤ schedR (350 * k) := by
    intro k
    induction k with
    | zero => simp [schedR]
    | succ k ih =>
      calc 2 ^ (240 + 112 * (k + 1))
          = 2 ^ 112 * 2 ^ (240 + 112 * k) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ 112 * schedR (350 * k) := Nat.mul_le_mul_left _ ih
        _ ≤ schedR (350 * k + 350) := schedR_shift_350 (350 * k)
        _ = schedR (350 * (k + 1)) := by congr 1
  have hle : 350 * (t / 350) ≤ t := Nat.mul_div_le t 350
  exact le_trans (hblock (t / 350)) (schedR_strictMono.monotone hle)

private abbrev HalfSub14 : Type := {A : Finset (Fin 14) // A.card = 7}

private lemma exists_sperner_inj : ∃ f : Fin 350 → HalfSub14, Function.Injective f := by
  have hcard : 350 ≤ Fintype.card HalfSub14 := by
    have heq : Fintype.card HalfSub14 = Nat.choose 14 7 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun A : Finset (Fin 14) => A.card = 7)) =
          (Finset.univ : Finset (Fin 14)).powersetCard 7 := by
        ext A; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch : 350 ≤ Nat.choose 14 7 := by
      have hid : Nat.choose 14 7 * Nat.factorial 7 * Nat.factorial 7 = Nat.factorial 14 := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : 7 ≤ 14)
        simpa using this
      have hf7 : Nat.factorial 7 = 5040 := by
        simp [Nat.factorial_succ]
      have hf14 : Nat.factorial 14 = 87178291200 := by
        simp [Nat.factorial_succ]
      rw [hf7, hf14] at hid
      omega
    omega
  have hle : Fintype.card (Fin 350) ≤ Fintype.card HalfSub14 := by
    rwa [Fintype.card_fin]
  rcases Function.Embedding.nonempty_of_card_le hle with ⟨e⟩
  exact ⟨e, e.injective⟩

private noncomputable def spernerMap : Fin 350 → HalfSub14 :=
  Classical.choose exists_sperner_inj

private lemma spernerMap_injective : Function.Injective spernerMap :=
  Classical.choose_spec exists_sperner_inj

private noncomputable def schedVal (t : ℕ) (a : Fin 14) : OddGe3 where
  val := 28 * (t / 350 + 1) + 3 + 2 * a.1
  hodd := ⟨14 * (t / 350 + 1) + 1 + a.1, by omega⟩
  hge := by omega

private noncomputable def schedIdx (t : ℕ) : Type :=
  {a : Fin 14 // a ∈ (spernerMap ⟨t % 350, Nat.mod_lt t (by omega)⟩).1}

private noncomputable instance (t : ℕ) : Fintype (schedIdx t) := Subtype.fintype _

private lemma sched_antichain {t1 t2 : ℕ} (hne : t1 ≠ t2) :
    ∃ i1 : schedIdx t1, ∀ i2 : schedIdx t2, (schedVal t1 i1.1).val ≠ (schedVal t2 i2.1).val := by
  by_cases hq : t1 / 350 = t2 / 350
  · have hmod : t1 % 350 ≠ t2 % 350 := fun hm =>
      hne (by
        have h1 := Nat.div_add_mod t1 350
        have h2 := Nat.div_add_mod t2 350
        omega)
    set A1 := spernerMap ⟨t1 % 350, Nat.mod_lt t1 (by omega)⟩
    set A2 := spernerMap ⟨t2 % 350, Nat.mod_lt t2 (by omega)⟩
    have hAne : A1.1 ≠ A2.1 := fun he =>
      hmod (congr_arg Fin.val (spernerMap_injective (Subtype.ext he)))
    have hnsub : ¬ A1.1 ⊆ A2.1 := fun hsub =>
      hAne (Finset.eq_of_subset_of_card_le hsub (by rw [A1.2, A2.2]))
    rcases Finset.not_subset.mp hnsub with ⟨a, ha1, ha2⟩
    refine ⟨⟨a, ha1⟩, fun i2 heq => ?_⟩
    simp only [schedVal, hq] at heq
    have haeq : a = i2.1 := Fin.ext (by omega)
    exact ha2 (haeq ▸ i2.2)
  · have hne0 : (spernerMap ⟨t1 % 350, Nat.mod_lt t1 (by omega)⟩).1.Nonempty :=
      Finset.card_pos.mp (by rw [(spernerMap _).2]; omega)
    rcases hne0 with ⟨a, ha⟩
    refine ⟨⟨a, ha⟩, fun i2 heq => ?_⟩
    simp only [schedVal] at heq
    have h1 := a.2; have h2 := i2.1.2
    omega

private abbrev TagGroup (t : ℕ) : Type := ∀ i : schedIdx t, Om (schedVal t i.1)

private noncomputable instance (t : ℕ) : Fintype (TagGroup t) := by
  classical exact Pi.instFintype

private lemma tagGroup_pow_48 {t : ℕ} (g : TagGroup t) : g ^ 48 = 1 :=
  funext fun i => om_pow_48 (g i)

private lemma coprime_five_card_tagGroup (t : ℕ) :
    Nat.Coprime 5 (Fintype.card (TagGroup t)) := by
  have hpi : Fintype.card (TagGroup t) =
      ∏ i : schedIdx t, Fintype.card (Om (schedVal t i.1)) := by
    classical convert Fintype.card_pi
  rw [hpi]
  exact Nat.Coprime.prod_right fun i _ => coprime_five_card_om (schedVal t i.1)

private lemma coprime_25_card_tagGroup (t : ℕ) : Nat.Coprime 25 (Fintype.card (TagGroup t)) := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
  exact (coprime_five_card_tagGroup t).pow_left 2

private lemma tagGroup_eq_one_of_pow_25 {t : ℕ} {g : TagGroup t} (hg : g ^ 25 = 1) : g = 1 := by
  have hord : orderOf g ∣ 25 := orderOf_dvd_of_pow_eq_one hg
  have hcard : orderOf g ∣ Fintype.card (TagGroup t) := orderOf_dvd_card
  have hdvd1 : orderOf g ∣ 1 := by
    rw [← (coprime_25_card_tagGroup t).gcd_eq_one]
    exact Nat.dvd_gcd hord hcard
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)

private lemma card_tagGroup_le (t : ℕ) :
    Fintype.card (TagGroup t) ≤ 2 ^ (schedR t / 128) := by
  have hpi : Fintype.card (TagGroup t) =
      ∏ i : schedIdx t, Fintype.card (Om (schedVal t i.1)) := by
    classical convert Fintype.card_pi
  rw [hpi]
  let B : ℕ := 2 ^ (112 * (t / 350) + 230)
  have hfactor : ∀ i : schedIdx t, Fintype.card (Om (schedVal t i.1)) ≤ 2 ^ B := fun i => by
    refine le_trans (card_om_le (schedVal t i.1)) (Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) ?_))
    have hi := i.1.2
    simp only [schedVal]; omega
  have hprod : (∏ i : schedIdx t, Fintype.card (Om (schedVal t i.1))) ≤
      ∏ _i : schedIdx t, (2 ^ B : ℕ) := by
    classical
    have haux : ∀ s : Finset (schedIdx t),
        (∏ i ∈ s, Fintype.card (Om (schedVal t i.1))) ≤ ∏ _i ∈ s, (2 ^ B : ℕ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s han ih =>
        rw [Finset.prod_insert han, Finset.prod_insert han]
        exact Nat.mul_le_mul (hfactor a) ih
    exact haux Finset.univ
  have hcidx : Fintype.card (schedIdx t) = 7 := by
    let A := (spernerMap ⟨t % 350, Nat.mod_lt t (by omega)⟩).1
    have h1 : Fintype.card (schedIdx t) = A.card :=
      (@Fintype.card_congr (schedIdx t) A _ (Finset.Subtype.fintype A) (Equiv.refl _)).trans
        (Fintype.card_coe A)
    exact h1.trans (spernerMap _).2
  calc (∏ i : schedIdx t, Fintype.card (Om (schedVal t i.1)))
      ≤ ∏ _i : schedIdx t, (2 ^ B : ℕ) := hprod
    _ = 2 ^ (7 * B) := by rw [Finset.prod_const, Finset.card_univ, hcidx, ← pow_mul, mul_comm]
    _ ≤ 2 ^ (schedR t / 128) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hrb := schedR_block_lower t
        have h7B : 7 * B ≤ 2 ^ (112 * (t / 350) + 233) := by
          have h1 : 7 * B ≤ B * 8 := by rw [mul_comm B 8]; exact Nat.mul_le_mul_right B (by omega)
          have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
          have h2 : B * 8 = 2 ^ ((112 * (t / 350) + 230) + 3) := by
            rw [h8]; exact (pow_add 2 (112 * (t / 350) + 230) 3).symm
          have h3 : (112 * (t / 350) + 230) + 3 = 112 * (t / 350) + 233 := by omega
          rwa [h2, h3] at h1
        have h240 : 128 * 2 ^ (112 * (t / 350) + 233) = 2 ^ (240 + 112 * (t / 350)) := by
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_add]; congr 1; omega
        omega

private lemma tagGroup_no_section_of_ne {t1 t2 : ℕ} (hne : t1 ≠ t2)
    (S : Subgroup (TagGroup t2)) (ψ : S →* TagGroup t1) : ¬ Function.Surjective ψ := by
  intro hsurj
  rcases sched_antichain hne with ⟨i1, hi1⟩
  rcases wWord_ne_one_self (schedVal t1 i1.1) with ⟨ν1, hν1⟩
  let proj : TagGroup t1 →* Om (schedVal t1 i1.1) := Pi.evalMonoidHom _ i1
  let θ : S →* Om (schedVal t1 i1.1) := proj.comp ψ
  have hp_surj : Function.Surjective proj := fun x => by
    classical exact ⟨fun j => if h : j = i1 then h ▸ x else 1, dif_pos rfl⟩
  have hθ_surj : Function.Surjective θ := hp_surj.comp hsurj
  let νS : ℕ → S := fun n => Classical.choose (hθ_surj (ν1 n))
  have hνS : ∀ n, θ (νS n) = ν1 n := fun n => Classical.choose_spec (hθ_surj (ν1 n))
  have hlift_θ : θ (FreeGroup.lift νS (wWord (schedVal t1 i1.1).val)) =
      FreeGroup.lift ν1 (wWord (schedVal t1 i1.1).val) := by
    have hcomp : θ.comp (FreeGroup.lift νS) = FreeGroup.lift ν1 := by
      ext n; simp [hνS]
    exact DFunLike.congr_fun hcomp _
  have hS_one : FreeGroup.lift νS (wWord (schedVal t1 i1.1).val) = 1 := by
    apply Subtype.ext
    have hsub : S.subtype.comp (FreeGroup.lift νS) = FreeGroup.lift (fun n => (νS n).1) := by
      ext n; rfl
    change (S.subtype.comp (FreeGroup.lift νS)) (wWord (schedVal t1 i1.1).val) = 1
    rw [hsub]
    funext i2
    let p2 : TagGroup t2 →* Om (schedVal t2 i2.1) := Pi.evalMonoidHom _ i2
    have hp2 : p2.comp (FreeGroup.lift (fun n => (νS n).1)) =
        FreeGroup.lift (fun n => (νS n).1 i2) := by
      ext n; rfl
    change (p2.comp (FreeGroup.lift (fun n => (νS n).1))) (wWord (schedVal t1 i1.1).val) = 1
    rw [hp2]
    exact wWord_eq_one_of_ne (schedVal t1 i1.1).val (schedVal t2 i2.1) (hi1 i2) _
  rw [hS_one, map_one] at hlift_θ
  exact hν1 hlift_θ.symm

/-! ### Section 4: Monolithic wreath products `Kt t U`, local finiteness, and index bound -/

private abbrev A5 : Type := alternatingGroup (Fin 5)

private lemma card_a5 : Fintype.card A5 = 60 := by
  have h2 := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at h2
  have hf5 : Nat.factorial 5 = 120 := by simp [Nat.factorial_succ]
  rw [hf5] at h2; unfold A5; omega

private lemma a5_isSimple : IsSimpleGroup A5 := inferInstance

private lemma a5_nonabelian : ∃ x y : A5, x * y ≠ y * x := by
  let s01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  let s13 : Equiv.Perm (Fin 5) := Equiv.swap 1 3
  have hx_mem : s01 * s12 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by omega : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by omega : (1 : Fin 5) ≠ 2)]
    norm_num
  have hy_mem : s01 * s13 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by omega : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by omega : (1 : Fin 5) ≠ 3)]
    norm_num
  refine ⟨⟨s01 * s12, hx_mem⟩, ⟨s01 * s13, hy_mem⟩, fun h => ?_⟩
  have h2 : ((s01 * s12) * (s01 * s13)) (2 : Fin 5) =
      ((s01 * s13) * (s01 * s12)) (2 : Fin 5) :=
    congr_fun (congr_arg DFunLike.coe (congr_arg Subtype.val h)) 2
  have hL : ((s01 * s12) * (s01 * s13)) (2 : Fin 5) = 0 := by
    change s01 (s12 (s01 (s13 2))) = 0
    have h_a : s13 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h_b : s01 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h_c : s12 2 = 1 := Equiv.swap_apply_right 1 2
    have h_d : s01 1 = 0 := Equiv.swap_apply_right 0 1
    rw [h_a, h_b, h_c, h_d]
  have hR : ((s01 * s13) * (s01 * s12)) (2 : Fin 5) = 1 := by
    change s01 (s13 (s01 (s12 2))) = 1
    have h_a : s12 2 = 1 := Equiv.swap_apply_right 1 2
    have h_b : s01 1 = 0 := Equiv.swap_apply_right 0 1
    have h_c : s13 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h_d : s01 0 = 1 := Equiv.swap_apply_left 0 1
    rw [h_a, h_b, h_c, h_d]
  rw [hL, hR] at h2
  exact absurd (congr_arg Fin.val h2) (by omega)

private lemma a5_comm_eq_top :
    Subgroup.closure {z : A5 | ∃ x y : A5, x⁻¹ * y⁻¹ * x * y = z} = ⊤ := by
  let D : Subgroup A5 := Subgroup.closure {z : A5 | ∃ x y : A5, x⁻¹ * y⁻¹ * x * y = z}
  have hnorm : D.Normal := ⟨fun z hz g =>
    Subgroup.closure_induction
      (fun _ hw => by
        rcases hw with ⟨x, y, rfl⟩
        exact Subgroup.subset_closure ⟨g * x * g⁻¹, g * y * g⁻¹, by group⟩)
      (by simp)
      (fun a b _ _ ha hb => by
        have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [this]; exact D.mul_mem ha hb)
      (fun a _ ha => by
        have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [this]; exact D.inv_mem ha) hz⟩
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exfalso
    rcases a5_nonabelian with ⟨x, y, hne⟩
    have hmem : x⁻¹ * y⁻¹ * x * y ∈ D := Subgroup.subset_closure ⟨x, y, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have : y * x = x * y := by
      calc y * x = y * x * (x⁻¹ * y⁻¹ * x * y) := by rw [hmem, mul_one]
        _ = x * y := by group
    exact hne this.symm
  · exact htop

private lemma a5_center_trivial {z : A5} (hz : ∀ x : A5, z * x = x * z) : z = 1 := by
  have hmem : z ∈ Subgroup.center A5 := Subgroup.mem_center_iff.mpr fun x => (hz x).symm
  have hnorm : (Subgroup.center A5).Normal := inferInstance
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · rwa [hbot, Subgroup.mem_bot] at hmem
  · exfalso
    rcases a5_nonabelian with ⟨x, y, hne⟩
    have hx : x ∈ Subgroup.center A5 := htop ▸ Subgroup.mem_top x
    exact hne (Subgroup.mem_center_iff.mp hx y).symm

private lemma a5_pow_30 (g : A5) : g ^ 30 = 1 := by
  apply Subtype.ext
  change g.1 ^ 30 = 1
  ext i
  rw [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_pow]
  -- Let `d` be the size of the orbit of `i` under `g.1`: `1 ≤ d ≤ 5` and `(g.1^[d]) i = i`.
  let orb := (Finset.range 6).image (fun k => (g.1^[k]) i)
  have horb_le : orb.card ≤ 5 := by
    calc orb.card ≤ (Finset.univ : Finset (Fin 5)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 5 := Fintype.card_fin 5
  have hpig : ∃ a b : ℕ, a < b ∧ b ≤ 5 ∧ (g.1^[a]) i = (g.1^[b]) i := by
    by_contra hno
    have hinj : Set.InjOn (fun k => (g.1^[k]) i) (Finset.range 6) := by
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno ⟨a, b, hlt, by omega, hab⟩
      · exact hno ⟨b, a, hgt, by omega, hab.symm⟩
    have hc : orb.card = 6 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  have hex_per : ∃ p : ℕ, 1 ≤ p ∧ p ≤ 5 ∧ (g.1^[p]) i = i := by
    rcases hpig with ⟨a, b, hlt, hble, heq⟩
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hinj_iter : Function.Injective (g.1^[a]) := g.1.injective.iterate a
    apply hinj_iter
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), heq]
  let p := Nat.find hex_per
  have hp_spec := Nat.find_spec hex_per
  have hiter_mul : ∀ m : ℕ, (g.1^[p * m]) i = i := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hp_spec.2.2, ih]
  have hp_ne_4 : p ≠ 4 := by
    intro hp4
    -- Distinct elements `x0, x1, x2, x3`, so `g.1 = swap x0 x1 * swap x1 x2 * swap x2 x3` (sign -1)
    let x : Fin 4 → Fin 5 := fun k => (g.1^[k.1]) i
    have hx_inj : Function.Injective x := by
      intro k1 k2 hk
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : k1.1 = k2.1 => hne (Fin.ext h)) with hlt | hgt
      · have hd_lt : k2.1 - k1.1 < p := by have := k2.2; omega
        have hd_per : 1 ≤ k2.1 - k1.1 ∧ k2.1 - k1.1 ≤ 5 ∧ (g.1^[k2.1 - k1.1]) i = i := by
          refine ⟨by omega, by omega, g.1.injective.iterate k1.1 ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hk.symm
        exact Nat.find_min hex_per hd_lt hd_per
      · have hd_lt : k1.1 - k2.1 < p := by have := k1.2; omega
        have hd_per : 1 ≤ k1.1 - k2.1 ∧ k1.1 - k2.1 ≤ 5 ∧ (g.1^[k1.1 - k2.1]) i = i := by
          refine ⟨by omega, by omega, g.1.injective.iterate k2.1 ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
          exact hk
        exact Nat.find_min hex_per hd_lt hd_per
    let cyc : Equiv.Perm (Fin 5) :=
      Equiv.swap (x 0) (x 1) * (Equiv.swap (x 1) (x 2) * Equiv.swap (x 2) (x 3))
    have hne01 : x 0 ≠ x 1 := fun h => absurd (hx_inj h) (by omega)
    have hne02 : x 0 ≠ x 2 := fun h => absurd (hx_inj h) (by omega)
    have hne03 : x 0 ≠ x 3 := fun h => absurd (hx_inj h) (by omega)
    have hne12 : x 1 ≠ x 2 := fun h => absurd (hx_inj h) (by omega)
    have hne13 : x 1 ≠ x 3 := fun h => absurd (hx_inj h) (by omega)
    have hne23 : x 2 ≠ x 3 := fun h => absurd (hx_inj h) (by omega)
    have hgx : g.1 = cyc := Equiv.ext fun z => by
      by_cases h0 : z = x 0
      · rw [h0]
        simp only [cyc, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne02 hne03,
          Equiv.swap_apply_of_ne_of_ne hne01 hne02, Equiv.swap_apply_left]; rfl
      · by_cases h1 : z = x 1
        · subst h1
          simp only [cyc, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hne12 hne13, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]; rfl
        · by_cases h2 : z = x 2
          · subst h2
            simp only [cyc, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne13.symm hne23.symm,
              Equiv.swap_apply_of_ne_of_ne hne03.symm hne13.symm]; rfl
          · by_cases h3 : z = x 3
            · subst h3
              have hg3 : g.1 (x 3) = x 0 := by
                change g.1 ((g.1^[3]) i) = i
                rw [← Function.iterate_succ_apply' g.1 3 i]
                have hp4' : (g.1^[4]) i = i := hp4 ▸ hp_spec.2.2
                exact hp4'
              rw [hg3]
              simp only [cyc, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · -- Remaining single element `z` must be fixed by `g.1` and by `cyc`
              have hgz_ne : ∀ k : Fin 4, g.1 z ≠ x k := by
                intro k he
                rcases k with ⟨kv, hkv⟩
                match kv with
                | 0 =>
                  have hg3 : g.1 (x 3) = x 0 := by
                    change g.1 ((g.1^[3]) i) = i
                    rw [← Function.iterate_succ_apply' g.1 3 i]
                    have hp4' : (g.1^[4]) i = i := hp4 ▸ hp_spec.2.2
                    exact hp4'
                  have : g.1 z = g.1 (x 3) := he.trans hg3.symm
                  exact h3 (g.1.injective this)
                | 1 => exact h0 (g.1.injective he)
                | 2 => exact h1 (g.1.injective he)
                | 3 => exact h2 (g.1.injective he)
              have huniq : ∀ w : Fin 5, (∀ k : Fin 4, w ≠ x k) → w = z := by
                intro w hw
                by_contra hwz
                let s4 : Finset (Fin 5) := Finset.univ.image x
                have hc4 : s4.card = 4 := by
                  rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
                have hzn : z ∉ s4 := by
                  simp only [s4, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
                  intro k hk
                  fin_cases k <;> simp_all
                have hwn : w ∉ insert z s4 := by
                  simp only [Finset.mem_insert, s4, Finset.mem_image, Finset.mem_univ, true_and,
                    not_or, not_exists]
                  exact ⟨hwz, fun k hk => hw k hk.symm⟩
                have hc6 : (insert w (insert z s4)).card = 6 := by
                  rw [Finset.card_insert_of_notMem hwn, Finset.card_insert_of_notMem hzn, hc4]
                have hle5 : (insert w (insert z s4)).card ≤ 5 := by
                  calc _ ≤ (Finset.univ : Finset (Fin 5)).card :=
                        Finset.card_le_card (Finset.subset_univ _)
                    _ = 5 := Fintype.card_fin 5
                omega
              have hgz : g.1 z = z := huniq (g.1 z) hgz_ne
              have hcz : cyc z = z := by
                change Equiv.swap (x 0) (x 1) (Equiv.swap (x 1) (x 2)
                  (Equiv.swap (x 2) (x 3) z)) = z
                rw [Equiv.swap_apply_of_ne_of_ne h2 h3,
                  Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h0 h1]
              rw [hgz, hcz]
    have hsign : Equiv.Perm.sign g.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
    rw [hgx, map_mul, map_mul, Equiv.Perm.sign_swap hne01, Equiv.Perm.sign_swap hne12,
      Equiv.Perm.sign_swap hne23] at hsign
    exact absurd hsign (by norm_num)
  have hdvd : p ∣ 30 := by
    have h1 := hp_spec.1; have h2 := hp_spec.2.1
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5) with hp | hp | hp | hp <;>
      (rw [hp]; norm_num)
  rcases hdvd with ⟨m, hm⟩
  have h30 : (g.1^[30]) i = i := hm ▸ hiter_mul m
  exact congr_arg Fin.val h30

private lemma a5_prod_normal_eq_top (D : Subgroup (A5 × A5)) (hD : D.Normal)
    (h1 : ∀ a : A5, ∃ b : A5, (a, b) ∈ D) (h2 : ∀ b : A5, ∃ a : A5, (a, b) ∈ D) :
    D = ⊤ := by
  let L : Subgroup A5 :=
    { carrier := {a | (a, 1) ∈ D}
      one_mem' := D.one_mem
      mul_mem' := fun ha hb => by simpa using D.mul_mem ha hb
      inv_mem' := fun ha => by simpa using D.inv_mem ha }
  have hL_norm : L.Normal := by
    refine ⟨fun a ha g => ?_⟩
    have hc := hD.conj_mem (a, 1) ha (g, 1)
    simpa [L] using hc
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    rcases a5_nonabelian with ⟨x, y, hne⟩
    rcases h1 x with ⟨b, hxb⟩
    have hconj : (y, (1 : A5)) * (x, b) * (y, 1)⁻¹ ∈ D := hD.conj_mem (x, b) hxb (y, 1)
    have hprod := D.mul_mem hconj (D.inv_mem hxb)
    have hsimp : (y, (1 : A5)) * (x, b) * (y, 1)⁻¹ * (x, b)⁻¹ = (y * x * y⁻¹ * x⁻¹, 1) :=
      Prod.ext rfl (by change 1 * b * 1⁻¹ * b⁻¹ = 1; group)
    rw [hsimp] at hprod
    have hmem : y * x * y⁻¹ * x⁻¹ ∈ L := hprod
    rw [hbot, Subgroup.mem_bot] at hmem
    have : x * y = y * x := by
      calc x * y = (y * x * y⁻¹ * x⁻¹)⁻¹ * (y * x) := by group
        _ = y * x := by rw [hmem, inv_one, one_mul]
    exact hne this
  have hL_top : L = ⊤ := by
    have := a5_isSimple
    exact (hL_norm.eq_bot_or_eq_top).resolve_left hL_ne
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  rcases h2 b with ⟨a0, ha0⟩
  have hl : (a * a0⁻¹, (1 : A5)) ∈ D := by
    have : a * a0⁻¹ ∈ L := hL_top ▸ Subgroup.mem_top _
    exact this
  have hm := D.mul_mem hl ha0
  simpa using hm

private abbrev LambdaT (t : ℕ) : Type := OmegaR (schedR t) × TagGroup t

private abbrev BaseT (t : ℕ) : Type := LambdaT t → A5

private noncomputable instance (t : ℕ) : Fintype (BaseT t) := by
  classical exact Pi.instFintype

private abbrev TopT (t : ℕ) (U : RepSet (schedR t)) : Type := Pr U.1 × TagGroup t

private noncomputable def topAct {t : ℕ} {U : RepSet (schedR t)} (q : TopT t U)
    (lam : LambdaT t) : LambdaT t :=
  (prAct q.1 lam.1, q.2 * lam.2)

private lemma topAct_one {t : ℕ} {U : RepSet (schedR t)} (lam : LambdaT t) :
    topAct (1 : TopT t U) lam = lam :=
  Prod.ext (prAct_one lam.1) (one_mul lam.2)

private lemma topAct_mul {t : ℕ} {U : RepSet (schedR t)} (q1 q2 : TopT t U) (lam : LambdaT t) :
    topAct (q1 * q2) lam = topAct q1 (topAct q2 lam) :=
  Prod.ext (prAct_mul q1.1 q2.1 lam.1) (mul_assoc q1.2 q2.2 lam.2)

private lemma topAct_faithful {t : ℕ} {U : RepSet (schedR t)} {q : TopT t U}
    (hq : ∀ lam : LambdaT t, topAct q lam = lam) : q = 1 := by
  apply Prod.ext
  · exact prAct_faithful fun w => congr_arg Prod.fst (hq (w, 1))
  · have h := congr_arg Prod.snd (hq ((0, 0), 1))
    simpa [topAct] using h

private lemma topAct_transitive (t : ℕ) (U : RepSet (schedR t)) (l1 l2 : LambdaT t) :
    ∃ q : TopT t U, topAct q l1 = l2 := by
  rcases prAct_transitive (schedR_ge_16 t) U.1 l1.1 l2.1 with ⟨p, hp⟩
  exact ⟨(p, l2.2 * l1.2⁻¹), Prod.ext hp (by change l2.2 * l1.2⁻¹ * l1.2 = l2.2; group)⟩

private structure Kt (t : ℕ) (U : RepSet (schedR t)) where
  base : BaseT t
  top : TopT t U

private lemma Kt.ext {t : ℕ} {U : RepSet (schedR t)} {a b : Kt t U}
    (hb : a.base = b.base) (ht : a.top = b.top) : a = b := by
  cases a; cases b; cases hb; cases ht; rfl

private noncomputable def baseShift {t : ℕ} {U : RepSet (schedR t)} (q : TopT t U)
    (f : BaseT t) : BaseT t :=
  fun lam => f (topAct q⁻¹ lam)

private lemma baseShift_one {t : ℕ} {U : RepSet (schedR t)} (f : BaseT t) :
    baseShift (1 : TopT t U) f = f :=
  funext fun lam => by change f (topAct (1 : TopT t U)⁻¹ lam) = f lam; rw [inv_one, topAct_one]

private lemma baseShift_mul {t : ℕ} {U : RepSet (schedR t)} (q1 q2 : TopT t U) (f : BaseT t) :
    baseShift (q1 * q2) f = baseShift q1 (baseShift q2 f) :=
  funext fun lam => by simp only [baseShift, mul_inv_rev, topAct_mul]

private lemma baseShift_bmul {t : ℕ} {U : RepSet (schedR t)} (q : TopT t U) (f1 f2 : BaseT t) :
    baseShift q (f1 * f2) = baseShift q f1 * baseShift q f2 := rfl

private lemma baseShift_bone {t : ℕ} {U : RepSet (schedR t)} (q : TopT t U) :
    baseShift q (1 : BaseT t) = 1 := rfl

private noncomputable instance (t : ℕ) (U : RepSet (schedR t)) : Group (Kt t U) where
  one := ⟨1, 1⟩
  mul a b := ⟨a.base * baseShift a.top b.base, a.top * b.top⟩
  inv a := ⟨baseShift a.top⁻¹ a.base⁻¹, a.top⁻¹⟩
  mul_assoc a b c := Kt.ext
    (by
      change a.base * baseShift a.top b.base * baseShift (a.top * b.top) c.base =
        a.base * baseShift a.top (b.base * baseShift b.top c.base)
      rw [baseShift_bmul, baseShift_mul, mul_assoc])
    (mul_assoc a.top b.top c.top)
  one_mul a := Kt.ext
    (by change 1 * baseShift 1 a.base = a.base; rw [baseShift_one, one_mul])
    (one_mul a.top)
  mul_one a := Kt.ext
    (by change a.base * baseShift a.top 1 = a.base; rw [baseShift_bone, mul_one])
    (mul_one a.top)
  inv_mul_cancel a := Kt.ext
    (by
      change baseShift a.top⁻¹ a.base⁻¹ * baseShift a.top⁻¹ a.base = 1
      rw [← baseShift_bmul, inv_mul_cancel, baseShift_bone])
    (inv_mul_cancel a.top)

private lemma kt_mul_base {t : ℕ} {U : RepSet (schedR t)} (a b : Kt t U) :
    (a * b).base = a.base * baseShift a.top b.base := rfl
private lemma kt_mul_top {t : ℕ} {U : RepSet (schedR t)} (a b : Kt t U) :
    (a * b).top = a.top * b.top := rfl
private lemma kt_inv_top {t : ℕ} {U : RepSet (schedR t)} (a : Kt t U) :
    a⁻¹.top = a.top⁻¹ := rfl

private def ktTopHom (t : ℕ) (U : RepSet (schedR t)) : Kt t U →* TopT t U where
  toFun g := g.top
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def baseSub (t : ℕ) (U : RepSet (schedR t)) : Subgroup (Kt t U) :=
  (ktTopHom t U).ker

private noncomputable def baseEmb (t : ℕ) (U : RepSet (schedR t)) : BaseT t →* Kt t U where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f1 f2 := Kt.ext (by rw [kt_mul_base, baseShift_one]) (one_mul 1).symm

private lemma kt_pow_36000 {t : ℕ} {U : RepSet (schedR t)} (g : Kt t U) : g ^ 36000 = 1 := by
  have htop1200 : (g ^ 1200).top = 1 := by
    change (ktTopHom t U (g ^ 1200)) = 1
    rw [map_pow]
    apply Prod.ext
    · change g.top.1 ^ 1200 = 1
      rw [show (1200 : ℕ) = 25 * 48 by norm_num, pow_mul, pr_pow_25, one_pow]
    · change g.top.2 ^ 1200 = 1
      rw [show (1200 : ℕ) = 48 * 25 by norm_num, pow_mul, tagGroup_pow_48, one_pow]
  have hg1200 : g ^ 1200 = baseEmb t U (g ^ 1200).base := Kt.ext rfl htop1200
  rw [show (36000 : ℕ) = 1200 * 30 by norm_num, pow_mul, hg1200, ← map_pow]
  have hb30 : (g ^ 1200).base ^ 30 = 1 := funext fun lam => a5_pow_30 _
  rw [hb30, map_one]

private def ktEquiv (t : ℕ) (U : RepSet (schedR t)) : Kt t U ≃ BaseT t × TopT t U where
  toFun g := (g.base, g.top)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (t : ℕ) (U : RepSet (schedR t)) : Fintype (Kt t U) :=
  Fintype.ofEquiv _ (ktEquiv t U).symm

private lemma card_kt_eq (t : ℕ) (U1 U2 : RepSet (schedR t)) :
    Fintype.card (Kt t U1) = Fintype.card (Kt t U2) := by
  rw [Fintype.card_congr (ktEquiv t U1), Fintype.card_congr (ktEquiv t U2),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    card_pr, card_pr]

private lemma kt_conj_base {t : ℕ} {U : RepSet (schedR t)} (g : Kt t U) (f : BaseT t) :
    g * baseEmb t U f * g⁻¹ =
      baseEmb t U (fun lam => g.base lam * f (topAct g.top⁻¹ lam) * (g.base lam)⁻¹) := by
  refine Kt.ext ?_ (by simp only [kt_mul_top, kt_inv_top]; change g.top * 1 * g.top⁻¹ = 1; group)
  funext lam
  change (g.base * baseShift g.top f * baseShift (g.top * 1) (baseShift g.top⁻¹ g.base⁻¹)) lam = _
  rw [mul_one, ← baseShift_mul, mul_inv_cancel, baseShift_one]
  rfl

private lemma baseSub_minimal_normal (t : ℕ) (U : RepSet (schedR t))
    (M : Subgroup (Kt t U)) (hM_norm : M.Normal) (hM_le : M ≤ baseSub t U) (hM_ne : M ≠ ⊥) :
    M = baseSub t U := by
  classical
  have hex : ∃ g ∈ M, g ≠ 1 := by
    by_contra hno
    exact hM_ne ((Subgroup.eq_bot_iff_forall M).mpr fun g hg => by
      by_contra h1; exact hno ⟨g, hg, h1⟩)
  rcases hex with ⟨g0, hg0, hg0_ne⟩
  have hg0_top : g0.top = 1 := hM_le hg0
  have hg0_eq : g0 = baseEmb t U g0.base := Kt.ext rfl hg0_top
  have hex_lam : ∃ lam0 : LambdaT t, g0.base lam0 ≠ 1 := by
    by_contra hno
    exact hg0_ne (hg0_eq.trans (by
      have : g0.base = 1 := funext fun l => by by_contra hl; exact hno ⟨l, hl⟩
      rw [this, map_one]))
  rcases hex_lam with ⟨lam0, hlam0⟩
  let singleBase : LambdaT t → A5 → BaseT t := fun l a l' => if l' = l then a else 1
  have hsingle_mem : ∀ (l : LambdaT t) (a : A5), baseEmb t U (singleBase l a) ∈ M := by
    let L0 : Subgroup A5 :=
      { carrier := {a | baseEmb t U (singleBase lam0 a) ∈ M}
        one_mem' := by
          change baseEmb t U (singleBase lam0 1) ∈ M
          have : singleBase lam0 1 = 1 := funext fun l => by simp [singleBase]
          rw [this, map_one]; exact M.one_mem
        mul_mem' := fun {a b} ha hb => by
          change baseEmb t U (singleBase lam0 (a * b)) ∈ M
          have : singleBase lam0 (a * b) = singleBase lam0 a * singleBase lam0 b :=
            funext fun l => by dsimp only [singleBase, Pi.mul_apply]; split_ifs <;> simp
          rw [this, map_mul]; exact M.mul_mem ha hb
        inv_mem' := fun {a} ha => by
          change baseEmb t U (singleBase lam0 a⁻¹) ∈ M
          have : singleBase lam0 a⁻¹ = (singleBase lam0 a)⁻¹ :=
            funext fun l => by dsimp only [singleBase, Pi.inv_apply]; split_ifs <;> simp
          rw [this, map_inv]; exact M.inv_mem ha }
    have hL0_norm : L0.Normal := ⟨fun a ha y => by
      have hc := hM_norm.conj_mem _ ha (baseEmb t U (singleBase lam0 y))
      rw [kt_conj_base] at hc
      have heq : (fun l => (baseEmb t U (singleBase lam0 y)).base l *
          singleBase lam0 a (topAct ((baseEmb t U (singleBase lam0 y)).top)⁻¹ l) *
          ((baseEmb t U (singleBase lam0 y)).base l)⁻¹) =
          singleBase lam0 (y * a * y⁻¹) := funext fun l => by
        change singleBase lam0 y l * singleBase lam0 a (topAct (1 : TopT t U)⁻¹ l) *
          (singleBase lam0 y l)⁻¹ = _
        rw [inv_one, topAct_one]; dsimp only [singleBase]; split_ifs <;> group
      change baseEmb t U (singleBase lam0 (y * a * y⁻¹)) ∈ M
      rwa [heq] at hc⟩
    have hL0_ne : L0 ≠ ⊥ := by
      intro hbot
      have hex_y : ∃ y : A5, g0.base lam0 * y ≠ y * g0.base lam0 := by
        by_contra hno
        exact hlam0 (a5_center_trivial fun y => by by_contra hy; exact hno ⟨y, hy⟩)
      rcases hex_y with ⟨y, hy⟩
      have hconj := hM_norm.conj_mem g0 hg0 (baseEmb t U (singleBase lam0 y))
      have hcomm := M.mul_mem hconj (M.inv_mem hg0)
      rw [hg0_eq, kt_conj_base, ← map_inv, ← map_mul] at hcomm
      have heq : (fun l => (baseEmb t U (singleBase lam0 y)).base l *
            g0.base (topAct ((baseEmb t U (singleBase lam0 y)).top)⁻¹ l) *
            ((baseEmb t U (singleBase lam0 y)).base l)⁻¹) * g0.base⁻¹ =
          singleBase lam0 (y * g0.base lam0 * y⁻¹ * (g0.base lam0)⁻¹) := funext fun l => by
        change (singleBase lam0 y l * g0.base (topAct (1 : TopT t U)⁻¹ l) *
          (singleBase lam0 y l)⁻¹) * (g0.base l)⁻¹ = _
        rw [inv_one, topAct_one]
        dsimp only [Pi.mul_apply, Pi.inv_apply, singleBase]
        split_ifs with hl
        · subst hl; rfl
        · group
      rw [heq] at hcomm
      have hmem : y * g0.base lam0 * y⁻¹ * (g0.base lam0)⁻¹ ∈ L0 := hcomm
      rw [hbot, Subgroup.mem_bot] at hmem
      have : g0.base lam0 * y = y * g0.base lam0 := by
        calc g0.base lam0 * y =
            (y * g0.base lam0 * y⁻¹ * (g0.base lam0)⁻¹)⁻¹ * (y * g0.base lam0) := by group
          _ = y * g0.base lam0 := by rw [hmem, inv_one, one_mul]
      exact hy this
    have hL0_top : L0 = ⊤ := by
      have := a5_isSimple
      exact hL0_norm.eq_bot_or_eq_top.resolve_left hL0_ne
    intro l a
    rcases topAct_transitive t U lam0 l with ⟨q, hq⟩
    have haL : a ∈ L0 := hL0_top.symm ▸ Subgroup.mem_top a
    have h0 : baseEmb t U (singleBase lam0 a) ∈ M := haL
    have hc := hM_norm.conj_mem _ h0 ⟨1, q⟩
    rw [kt_conj_base] at hc
    have heq : (fun l' => (1 : BaseT t) l' * singleBase lam0 a (topAct q⁻¹ l') *
        ((1 : BaseT t) l')⁻¹) = singleBase l a := funext fun l' => by
      have hiff : topAct q⁻¹ l' = lam0 ↔ l' = l := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [← hq, ← h, ← topAct_mul, mul_inv_cancel, topAct_one]
        · rw [h, ← hq, ← topAct_mul, inv_mul_cancel, topAct_one]
      simp [singleBase, hiff]
    rwa [heq] at hc
  refine le_antisymm hM_le fun g hg => ?_
  have hgeq : g = baseEmb t U g.base := Kt.ext rfl hg
  rw [hgeq]
  have hprod : ∀ s : Finset (LambdaT t),
      baseEmb t U (fun l => if l ∈ s then g.base l else 1) ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun _ : LambdaT t => (1 : A5)) = 1 := rfl
      simp only [Finset.notMem_empty, ↓reduceIte, this, map_one, M.one_mem]
    | insert l s hln ih =>
      have heq : (fun l' => if l' ∈ insert l s then g.base l' else 1) =
          singleBase l (g.base l) * (fun l' => if l' ∈ s then g.base l' else 1) :=
        funext fun l' => by
          by_cases hl' : l' = l
          · subst hl'; simp [singleBase, hln]
          · simp [singleBase, hl']
      rw [heq, map_mul]
      exact M.mul_mem (hsingle_mem l (g.base l)) ih
  have hall := hprod Finset.univ
  simpa using hall

private lemma baseSub_centralizer_trivial (t : ℕ) (U : RepSet (schedR t)) (g : Kt t U)
    (hg : ∀ b ∈ baseSub t U, g * b = b * g) : g = 1 := by
  classical
  rcases a5_nonabelian with ⟨x0, _, hx0_aux⟩
  have hx0 : x0 ≠ 1 := fun h => hx0_aux (by rw [h, one_mul, mul_one])
  have htop : g.top = 1 := by
    apply topAct_faithful
    intro lam
    by_contra hne
    let f : BaseT t := fun l => if l = lam then x0 else 1
    have hcomm : g * baseEmb t U f * g⁻¹ = baseEmb t U f := by
      rw [hg (baseEmb t U f) rfl]; group
    rw [kt_conj_base] at hcomm
    have hev := congr_fun (congr_arg Kt.base hcomm) (topAct g.top lam)
    have hback : topAct g.top⁻¹ (topAct g.top lam) = lam := by
      rw [← topAct_mul, inv_mul_cancel, topAct_one]
    simp only [baseEmb, MonoidHom.coe_mk, OneHom.coe_mk, f, hback, hne, ↓reduceIte] at hev
    have : x0 = 1 := by
      calc x0 = (g.base (topAct g.top lam))⁻¹ *
            (g.base (topAct g.top lam) * x0 * (g.base (topAct g.top lam))⁻¹) *
            g.base (topAct g.top lam) := by group
        _ = 1 := by rw [hev]; group
    exact hx0 this
  refine Kt.ext (funext fun lam => a5_center_trivial fun y => ?_) htop
  let f : BaseT t := fun l => if l = lam then y else 1
  have hcomm := congr_fun (congr_arg Kt.base (hg (baseEmb t U f) rfl)) lam
  simp only [kt_mul_base, baseEmb, MonoidHom.coe_mk, OneHom.coe_mk, htop, baseShift_one,
    Pi.mul_apply, f, ↓reduceIte] at hcomm
  exact hcomm

/-! #### Solvability of `TopT`, free-orbit exactness, and pairwise section-freeness -/

private def iterComm {G : Type*} [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 => Subgroup.closure
      {z : G | ∃ a ∈ iterComm k, ∃ b ∈ iterComm k, a⁻¹ * b⁻¹ * a * b = z}

private lemma map_iterComm_le {G H : Type*} [Group G] [Group H] (φ : G →* H) (k : ℕ) :
    (iterComm k).map φ ≤ iterComm k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    rintro _ ⟨w, hw, rfl⟩
    refine Subgroup.closure_induction (fun z hz => ?_)
      (by rw [map_one]; exact (iterComm (k + 1)).one_mem)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (iterComm (k + 1)).mul_mem h1 h2)
      (fun _ _ h1 => by rw [map_inv]; exact (iterComm (k + 1)).inv_mem h1) hw
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    refine Subgroup.subset_closure ⟨φ a, ih ⟨a, ha, rfl⟩, φ b, ih ⟨b, hb, rfl⟩, ?_⟩
    simp [map_mul, map_inv]

private lemma topT_iterComm_four (t : ℕ) (U : RepSet (schedR t)) :
    iterComm (G := TopT t U) 4 = ⊥ := by
  have hpr : iterComm (G := Pr U.1) 2 = ⊥ := by
    have h1 : ∀ g ∈ iterComm (G := Pr U.1) 1, g.x = 0 := fun g hg =>
      Subgroup.closure_induction
        (fun z hz => by rcases hz with ⟨a, _, b, _, rfl⟩; exact pr_comm_mem_ideal a b)
        rfl
        (fun a b _ _ ha hb => by rw [pr_mul_x, ha, hb, add_zero])
        (fun a _ ha => by rw [pr_inv_x, ha, neg_zero]) hg
    rw [eq_bot_iff]
    intro g hg
    refine Subgroup.closure_induction
      (fun z hz => by
        rcases hz with ⟨a, ha, b, hb, rfl⟩
        have hc := pr_ideal_comm a b (h1 a ha) (h1 b hb)
        calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (b * a) := by rw [← hc]; group
          _ = 1 := by group)
      (Subgroup.mem_bot.mpr rfl)
      (fun _ _ _ _ ha hb => Subgroup.mem_bot.mpr
        (by rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb, mul_one]))
      (fun _ _ ha => Subgroup.mem_bot.mpr (by rw [Subgroup.mem_bot.mp ha, inv_one])) hg
  have hom : ∀ M : OddGe3, iterComm (G := Om M) 4 = ⊥ := fun M => by
    have h1 : ∀ g ∈ iterComm (G := Om M) 1, g.q.x = 0 ∧ g.s = 0 := fun g hg =>
      Subgroup.closure_induction
        (fun z hz => by
          rcases hz with ⟨a, _, b, _, rfl⟩
          refine ⟨?_, ?_⟩
          · have : (a⁻¹ * b⁻¹ * a * b).q = a.q⁻¹ * b.q⁻¹ * a.q * b.q := rfl
            rw [this, qm_comm_eq]
          · change -a.s + -b.s + a.s + b.s = 0; abel)
        ⟨rfl, rfl⟩
        (fun a b _ _ ha hb => ⟨by change a.q.x + b.q.x = 0; rw [ha.1, hb.1, add_zero],
          by rw [om_mul_s, ha.2, hb.2, add_zero]⟩)
        (fun a _ ha => ⟨by change a.q.x = 0; exact ha.1,
          by rw [om_inv_s, ha.2, neg_zero]⟩) hg
    have h2 : ∀ g ∈ iterComm (G := Om M) 2, g.q = 1 ∧ g.s = 0 := fun g hg =>
      Subgroup.closure_induction
        (fun z hz => by
          rcases hz with ⟨a, ha, b, hb, rfl⟩
          refine ⟨?_, ?_⟩
          · change a.q⁻¹ * b.q⁻¹ * a.q * b.q = 1
            have hc := qm_central_of_x_zero a.q b.q (h1 a ha).1
            calc a.q⁻¹ * b.q⁻¹ * a.q * b.q = a.q⁻¹ * b.q⁻¹ * (b.q * a.q) := by rw [hc]; group
              _ = 1 := by group
          · change -a.s + -b.s + a.s + b.s = 0; abel)
        ⟨rfl, rfl⟩
        (fun a b _ _ ha hb => ⟨by rw [om_mul_q, ha.1, hb.1, mul_one],
          by rw [om_mul_s, ha.2, hb.2, add_zero]⟩)
        (fun a _ ha => ⟨by rw [om_inv_q, ha.1, inv_one],
          by rw [om_inv_s, ha.2, neg_zero]⟩) hg
    have h3 : ∀ g ∈ iterComm (G := Om M) 3,
        g.q = 1 ∧ g.s = 0 ∧ ∀ t0, (g.F t0).f = 0 := fun g hg =>
      Subgroup.closure_induction
        (fun z hz => by
          rcases hz with ⟨a, ha, b, hb, rfl⟩
          have ha' : a = ⟨a.F, 1, 0⟩ := Om.ext rfl (h2 a ha).1 (h2 a ha).2
          have hb' : b = ⟨b.F, 1, 0⟩ := Om.ext rfl (h2 b hb).1 (h2 b hb).2
          rw [ha', hb', om_mtilde_inv, om_mtilde_inv, om_mtilde_mul, om_mtilde_mul, om_mtilde_mul]
          refine ⟨rfl, rfl, fun t0 => ?_⟩
          change ((a.F t0)⁻¹ * (b.F t0)⁻¹ * a.F t0 * b.F t0).f = 0
          rw [mm_comm_eq M.hodd])
        ⟨rfl, rfl, fun _ => rfl⟩
        (fun a b _ _ ha hb => ⟨by rw [om_mul_q, ha.1, hb.1, mul_one],
          by rw [om_mul_s, ha.2.1, hb.2.1, add_zero],
          fun t0 => by
            rw [om_mul_F, ha.1, ha.2.1, omAct_one, Pi.mul_apply, mm_mul_f, ha.2.2 t0, hb.2.2 t0,
              add_zero]⟩)
        (fun a _ ha => by
          have ha' : a = ⟨a.F, 1, 0⟩ := Om.ext rfl ha.1 ha.2.1
          rw [ha', om_mtilde_inv]
          exact ⟨rfl, rfl, fun t0 => ha.2.2 t0⟩) hg
    rw [eq_bot_iff]
    intro g hg
    refine Subgroup.closure_induction
      (fun z hz => by
        rcases hz with ⟨a, ha, b, hb, rfl⟩
        rcases h3 a ha with ⟨haq, has, haf⟩
        rcases h3 b hb with ⟨hbq, hbs, _⟩
        have ha' : a = ⟨a.F, 1, 0⟩ := Om.ext rfl haq has
        have hb' : b = ⟨b.F, 1, 0⟩ := Om.ext rfl hbq hbs
        rw [ha', hb', om_mtilde_inv, om_mtilde_inv, om_mtilde_mul, om_mtilde_mul, om_mtilde_mul]
        refine Om.ext (funext fun t0 => ?_) rfl rfl
        change (a.F t0)⁻¹ * (b.F t0)⁻¹ * a.F t0 * b.F t0 = 1
        have hc := mm_central_of_f_zero (a.F t0) (b.F t0) (haf t0)
        calc (a.F t0)⁻¹ * (b.F t0)⁻¹ * a.F t0 * b.F t0
            = (a.F t0)⁻¹ * (b.F t0)⁻¹ * (b.F t0 * a.F t0) := by rw [hc]; group
          _ = 1 := by group)
      (Subgroup.mem_bot.mpr rfl)
      (fun _ _ _ _ ha hb => Subgroup.mem_bot.mpr
        (by rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb, mul_one]))
      (fun _ _ ha => Subgroup.mem_bot.mpr (by rw [Subgroup.mem_bot.mp ha, inv_one])) hg
  have hmono : ∀ {G : Type} [Group G] (k : ℕ), iterComm (G := G) (k + 1) ≤ iterComm k := by
    intro G _ k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      refine (Subgroup.closure_le (iterComm (k + 1))).mpr ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.subset_closure ⟨a, ih ha, b, ih hb, rfl⟩
  have hpr4 : iterComm (G := Pr U.1) 4 = ⊥ :=
    eq_bot_iff.mpr ((hmono (G := Pr U.1) 3).trans ((hmono 2).trans (le_of_eq hpr)))
  rw [eq_bot_iff]
  intro q hq
  apply Prod.ext
  · have h1 := map_iterComm_le (MonoidHom.fst (Pr U.1) (TagGroup t)) 4 ⟨q, hq, rfl⟩
    rwa [hpr4, Subgroup.mem_bot] at h1
  · funext i
    have h2 := map_iterComm_le
      ((Pi.evalMonoidHom (fun j : schedIdx t => Om (schedVal t j.1)) i).comp
        (MonoidHom.snd (Pr U.1) (TagGroup t))) 4 ⟨q, hq, rfl⟩
    rwa [hom _, Subgroup.mem_bot] at h2

private lemma baseSub_le_iterComm (t : ℕ) (U : RepSet (schedR t)) (k : ℕ) :
    baseSub t U ≤ iterComm k := by
  classical
  have ha5 : ∀ k, iterComm (G := A5) k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterComm, ih]; simpa using a5_comm_eq_top
  intro g hg
  have hgeq : g = baseEmb t U g.base := Kt.ext rfl hg
  rw [hgeq]
  have hsingle : ∀ (l : LambdaT t) (a : A5),
      baseEmb t U (fun l' => if l' = l then a else 1) ∈ iterComm k := fun l a => by
    let emb : A5 →* Kt t U :=
      { toFun := fun x => baseEmb t U (fun l' => if l' = l then x else 1)
        map_one' := by
          have : (fun _ : LambdaT t => (1 : A5)) = 1 := rfl
          simp only [ite_self, this, map_one]
        map_mul' := fun x y => by
          rw [← map_mul]; congr 1; funext l'; dsimp only [Pi.mul_apply]; split_ifs <;> simp }
    have ha : a ∈ iterComm (G := A5) k := (ha5 k) ▸ Subgroup.mem_top a
    exact map_iterComm_le emb k ⟨a, ha, rfl⟩
  have hprod : ∀ s : Finset (LambdaT t),
      baseEmb t U (fun l => if l ∈ s then g.base l else 1) ∈ iterComm k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun _ : LambdaT t => (1 : A5)) = 1 := rfl
      simp only [Finset.notMem_empty, ↓reduceIte, this, map_one, (iterComm k).one_mem]
    | insert l s hln ih =>
      have heq : (fun l' => if l' ∈ insert l s then g.base l' else 1) =
          (fun l' => if l' = l then g.base l else 1) *
            (fun l' => if l' ∈ s then g.base l' else 1) :=
        funext fun l' => by
          by_cases hl' : l' = l
          · subst hl'; simp [hln]
          · simp [hl']
      rw [heq, map_mul]
      exact (iterComm k).mul_mem (hsingle l (g.base l)) ih
  simpa using hprod Finset.univ

private lemma free_orbit_exactness {t1 t2 : ℕ} {U1 : RepSet (schedR t1)}
    {U2 : RepSet (schedR t2)} (S : Subgroup (Kt t2 U2)) (ψ : S →* Kt t1 U1)
    (hsurj : Function.Surjective ψ) :
    ((baseSub t2 U2).subgroupOf S).map ψ = baseSub t1 U1 := by
  classical
  set S0 : Subgroup S := (baseSub t2 U2).subgroupOf S
  -- Step 1: `baseSub t1 U1 ≤ S0.map ψ` via solvability of `TopT t2 U2` and perfection of `A5`
  have hbase_le : baseSub t1 U1 ≤ S0.map ψ := by
    have hiter_le : iterComm (G := S) 4 ≤ S0 := by
      intro s hs
      change (ktTopHom t2 U2) s.1 = 1
      let φ : S →* TopT t2 U2 := (ktTopHom t2 U2).comp S.subtype
      have hm := map_iterComm_le φ 4 ⟨s, hs, rfl⟩
      rwa [topT_iterComm_four t2 U2, Subgroup.mem_bot] at hm
    have hsurj_iter : iterComm (G := Kt t1 U1) 4 ≤ (iterComm (G := S) 4).map ψ := by
      have hall : ∀ k : ℕ, iterComm (G := Kt t1 U1) k ≤ (iterComm (G := S) k).map ψ := by
        intro k
        induction k with
        | zero =>
          intro x _
          rcases hsurj x with ⟨s, rfl⟩
          exact ⟨s, Subgroup.mem_top s, rfl⟩
        | succ k ih =>
          refine (Subgroup.closure_le ((iterComm (k + 1)).map ψ)).mpr ?_
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rcases ih ha with ⟨sa, hsa, rfl⟩
          rcases ih hb with ⟨sb, hsb, rfl⟩
          exact ⟨sa⁻¹ * sb⁻¹ * sa * sb, Subgroup.subset_closure ⟨sa, hsa, sb, hsb, rfl⟩,
            by simp [map_mul, map_inv]⟩
      exact hall 4
    exact (baseSub_le_iterComm t1 U1 4).trans
      (hsurj_iter.trans (Subgroup.map_mono hiter_le))
  -- Step 2: `S0.map ψ ≤ baseSub t1 U1` (otherwise a single `A5` factor surjects onto `A5 × A5`)
  refine le_antisymm ?_ hbase_le
  rintro _ ⟨s0, hs0, rfl⟩
  change (ψ s0).top = 1
  by_contra hq_ne
  have hex_lam : ∃ lam1 : LambdaT t1, topAct (ψ s0).top lam1 ≠ lam1 := by
    by_contra hno
    exact hq_ne (topAct_faithful fun l => by by_contra hl; exact hno ⟨l, hl⟩)
  rcases hex_lam with ⟨lam1, hlam_ne⟩
  set lam2 : LambdaT t1 := topAct (ψ s0).top lam1
  -- Normal subgroup `B ≤ S` of elements of `S0` mapping into `baseSub t1 U1`
  let B : Subgroup S := S0 ⊓ (baseSub t1 U1).comap ψ
  have hB_map : ∀ f : BaseT t1, ∃ b ∈ B, ψ b = baseEmb t1 U1 f := fun f => by
    rcases hbase_le (show baseEmb t1 U1 f ∈ baseSub t1 U1 from rfl) with ⟨b, hb0, hbf⟩
    exact ⟨b, ⟨hb0, by change (ψ b).top = 1; rw [hbf]; rfl⟩, hbf⟩
  have hB_conj_s0 : ∀ b ∈ B, s0 * b * s0⁻¹ ∈ B := fun b ⟨hb0, hb1⟩ =>
    ⟨by
       change (s0.1 * b.1 * s0.1⁻¹) ∈ baseSub t2 U2
       exact ((ktTopHom t2 U2).normal_ker).conj_mem b.1 hb0 s0.1,
     by
       change (ψ (s0 * b * s0⁻¹)).top = 1
       have hbt : (ψ b).top = 1 := hb1
       simp only [map_mul, map_inv, kt_mul_top, kt_inv_top, hbt, mul_one, mul_inv_cancel]⟩
  -- Enumerate `LambdaT t2` as `Fin L`
  let L := Fintype.card (LambdaT t2)
  let enum : Fin L ≃ LambdaT t2 := (Fintype.equivFin (LambdaT t2)).symm
  let C : ℕ → Subgroup S := fun j =>
    { carrier := {b | b ∈ B ∧ ∀ i : Fin L, i.1 < j → b.1.base (enum i) = 1}
      one_mem' := ⟨B.one_mem, fun _ _ => rfl⟩
      mul_mem' := fun {u v} hu hv =>
        ⟨B.mul_mem hu.1 hv.1, fun i hi => by
          have hut : u.1.top = 1 := hu.1.1
          change (u.1.base * baseShift u.1.top v.1.base) (enum i) = 1
          rw [hut, baseShift_one, Pi.mul_apply, hu.2 i hi, hv.2 i hi, mul_one]⟩
      inv_mem' := fun {u} hu =>
        ⟨B.inv_mem hu.1, fun i hi => by
          have hut : u.1.top = 1 := hu.1.1
          change (baseShift u.1.top⁻¹ u.1.base⁻¹) (enum i) = 1
          rw [hut, inv_one, baseShift_one, Pi.inv_apply, hu.2 i hi, inv_one]⟩ }
  have hC_conj_B : ∀ j : ℕ, ∀ c ∈ C j, ∀ b ∈ B, b * c * b⁻¹ ∈ C j :=
    fun j c ⟨hcB, hci⟩ b hbB =>
      ⟨⟨by
          change (b.1 * c.1 * b.1⁻¹) ∈ baseSub t2 U2
          exact ((ktTopHom t2 U2).normal_ker).conj_mem c.1 hcB.1 b.1,
        by
          change (ψ (b * c * b⁻¹)).top = 1
          have hct : (ψ c).top = 1 := hcB.2
          simp only [map_mul, map_inv, kt_mul_top, kt_inv_top, hct, mul_one, mul_inv_cancel]⟩,
       fun i hi => by
         have hbe : b.1 = baseEmb t2 U2 b.1.base := Kt.ext rfl hbB.1
         have hce : c.1 = baseEmb t2 U2 c.1.base := Kt.ext rfl hcB.1
         have hval : (b * c * b⁻¹).1 = b.1 * c.1 * b.1⁻¹ := rfl
         rw [hval, hce, kt_conj_base]
         have hbt : b.1.top = 1 := hbB.1
         change b.1.base (enum i) * c.1.base (topAct b.1.top⁻¹ (enum i)) *
           (b.1.base (enum i))⁻¹ = 1
         rw [hbt, inv_one, topAct_one, hci i hi, mul_one, mul_inv_cancel]⟩
  have hC_conj_s0 : ∀ j : ℕ, ∀ c ∈ C j, s0 * c * s0⁻¹ ∈ C j :=
    fun j c ⟨hcB, hci⟩ =>
      ⟨hB_conj_s0 c hcB, fun i hi => by
        have hce : c.1 = baseEmb t2 U2 c.1.base := Kt.ext rfl hcB.1
        have hval : (s0 * c * s0⁻¹).1 = s0.1 * c.1 * s0.1⁻¹ := rfl
        have hst : s0.1.top = 1 := hs0
        rw [hval, hce, kt_conj_base]
        change s0.1.base (enum i) * c.1.base (topAct s0.1.top⁻¹ (enum i)) *
          (s0.1.base (enum i))⁻¹ = 1
        rw [hst, inv_one, topAct_one, hci i hi, mul_one, mul_inv_cancel]⟩
  -- Homomorphism `piLam l : B →* A5`
  let piAt : LambdaT t1 → B → A5 := fun l b => (ψ b.1).base l
  have hpi_mul : ∀ l (b1 b2 : B), piAt l (b1 * b2) = piAt l b1 * piAt l b2 := fun l b1 b2 => by
    have ht1 : (ψ b1.1).top = 1 := b1.2.2
    change (ψ (b1.1 * b2.1)).base l = _
    rw [map_mul, kt_mul_base, ht1, baseShift_one]; rfl
  have hpi_s0 : ∀ (b : B),
      piAt lam2 ⟨s0 * b.1 * s0⁻¹, hB_conj_s0 b.1 b.2⟩ =
        (ψ s0).base lam2 * piAt lam1 b * ((ψ s0).base lam2)⁻¹ := fun b => by
    have hbe : ψ b.1 = baseEmb t1 U1 (ψ b.1).base := Kt.ext rfl b.2.2
    change (ψ (s0 * b.1 * s0⁻¹)).base lam2 = _
    rw [map_mul, map_mul, map_inv, hbe, kt_conj_base]
    have hback : topAct (ψ s0).top⁻¹ lam2 = lam1 := by
      dsimp only [lam2]; rw [← topAct_mul, inv_mul_cancel, topAct_one]
    change (ψ s0).base lam2 * (ψ b.1).base (topAct (ψ s0).top⁻¹ lam2) * ((ψ s0).base lam2)⁻¹ = _
    rw [hback]
  -- Find `j < L` with `C (j + 1)` killed by `piAt lam1` and `C j` not killed by `piAt lam1`
  let trivialOn : ℕ → Prop := fun j => ∀ c (hc : c ∈ C j), piAt lam1 ⟨c, hc.1⟩ = 1
  have htrivL : trivialOn L := fun c hc => by
    have hc1 : c = 1 := by
      apply Subtype.ext
      refine Kt.ext (funext fun l => ?_) hc.1.1
      have h := hc.2 (enum.symm l) (enum.symm l).2
      rwa [enum.apply_symm_apply] at h
    subst hc1
    change (ψ 1).base lam1 = 1
    rw [map_one]; rfl
  have hntriv0 : ¬ trivialOn 0 := by
    intro h0
    rcases a5_nonabelian with ⟨x0, _, hx0a⟩
    have hx0 : x0 ≠ 1 := fun h => hx0a (by rw [h, one_mul, mul_one])
    rcases hB_map (fun l => if l = lam1 then x0 else 1) with ⟨b, hbB, hbf⟩
    have hc0 : b ∈ C 0 := ⟨hbB, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    have h1 := h0 b hc0
    dsimp only [piAt] at h1
    rw [hbf] at h1
    change (if lam1 = lam1 then x0 else 1) = 1 at h1
    rw [if_pos rfl] at h1
    exact hx0 h1
  have hex_triv : ∃ m : ℕ, trivialOn m := ⟨L, htrivL⟩
  let m0 := Nat.find hex_triv
  have hm0_spec : trivialOn m0 := Nat.find_spec hex_triv
  have hm0_pos : 0 < m0 := Nat.pos_of_ne_zero fun h => hntriv0 (h ▸ hm0_spec)
  have hm0_le : m0 ≤ L := Nat.find_min' hex_triv htrivL
  let j : ℕ := m0 - 1
  have hj_lt : j < L := by omega
  have hj1_triv : trivialOn (j + 1) := (show j + 1 = m0 by omega).symm ▸ hm0_spec
  have hj_ntriv : ¬ trivialOn j := Nat.find_min hex_triv (by omega)
  -- `piAt lam2` also vanishes on `C (j + 1)` (by `s0`-conjugation)
  have hj1_triv2 : ∀ c (hc : c ∈ C (j + 1)), piAt lam2 ⟨c, hc.1⟩ = 1 := fun c hc => by
    have hcinv : s0⁻¹ * c * s0 ∈ C (j + 1) := by
      -- Since `s0` has finite order, `s0⁻¹ = s0 ^ (orderOf s0 - 1)`
      have hiter : ∀ k : ℕ, s0 ^ k * c * (s0 ^ k)⁻¹ ∈ C (j + 1) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ih =>
          have : s0 ^ (k + 1) * c * (s0 ^ (k + 1))⁻¹ = s0 * (s0 ^ k * c * (s0 ^ k)⁻¹) * s0⁻¹ := by
            rw [pow_succ']; group
          rw [this]; exact hC_conj_s0 (j + 1) _ ih
      have hpos : 0 < orderOf s0 := IsOfFinOrder.orderOf_pos (isOfFinOrder_of_finite s0)
      have hpow : s0 ^ (orderOf s0 - 1) = s0⁻¹ := by
        apply mul_left_cancel (a := s0)
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one, mul_inv_cancel]
      have h := hiter (orderOf s0 - 1)
      rw [hpow, inv_inv] at h
      exact h
    have heq := hpi_s0 ⟨s0⁻¹ * c * s0, hcinv.1⟩
    rw [hj1_triv _ hcinv, mul_one, mul_inv_cancel] at heq
    have hcc : s0 * (s0⁻¹ * c * s0) * s0⁻¹ = c := by group
    have : (⟨s0 * (s0⁻¹ * c * s0) * s0⁻¹, hB_conj_s0 _ hcinv.1⟩ : B) = ⟨c, hc.1⟩ :=
      Subtype.ext hcc
    rwa [this] at heq
  -- Image `D` of `C j` under `(piAt lam1, piAt lam2)` is normal in `A5 × A5` and hits both factors
  let pairHom : C j →* A5 × A5 :=
    { toFun := fun c => (piAt lam1 ⟨c.1, c.2.1⟩, piAt lam2 ⟨c.1, c.2.1⟩)
      map_one' := by
        have : (ψ 1).base = 1 := by rw [map_one]; rfl
        exact Prod.ext (congr_fun this lam1) (congr_fun this lam2)
      map_mul' := fun c1 c2 =>
        Prod.ext (hpi_mul lam1 ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩)
          (hpi_mul lam2 ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩) }
  have hD_norm : pairHom.range.Normal := by
    refine ⟨fun p hp g => ?_⟩
    rcases hp with ⟨c, rfl⟩
    let fg : BaseT t1 := fun l => if l = lam1 then g.1 else if l = lam2 then g.2 else 1
    rcases hB_map fg with ⟨b, hbB, hbf⟩
    have hc' : b * c.1 * b⁻¹ ∈ C j := hC_conj_B j c.1 c.2 b hbB
    refine ⟨⟨b * c.1 * b⁻¹, hc'⟩, ?_⟩
    have hconj_l : ∀ l : LambdaT t1,
        piAt l ⟨b * c.1 * b⁻¹, hc'.1⟩ = fg l * piAt l ⟨c.1, c.2.1⟩ * (fg l)⁻¹ := fun l => by
      have hpi_inv : ∀ u : B, piAt l u⁻¹ = (piAt l u)⁻¹ := fun u =>
        eq_inv_of_mul_eq_one_left (by
          rw [← hpi_mul, inv_mul_cancel]
          change (ψ 1).base l = 1; rw [map_one]; rfl)
      have heq : (⟨b * c.1 * b⁻¹, hc'.1⟩ : B) =
          ⟨b, hbB⟩ * ⟨c.1, c.2.1⟩ * (⟨b, hbB⟩ : B)⁻¹ := rfl
      rw [heq, hpi_mul, hpi_mul, hpi_inv]
      have hbl : piAt l ⟨b, hbB⟩ = fg l := by dsimp only [piAt]; rw [hbf]; rfl
      rw [hbl]
    apply Prod.ext
    · change piAt lam1 ⟨b * c.1 * b⁻¹, hc'.1⟩ = g.1 * piAt lam1 ⟨c.1, c.2.1⟩ * g.1⁻¹
      rw [hconj_l lam1]; simp [fg]
    · change piAt lam2 ⟨b * c.1 * b⁻¹, hc'.1⟩ = g.2 * piAt lam2 ⟨c.1, c.2.1⟩ * g.2⁻¹
      rw [hconj_l lam2]; simp [fg, hlam_ne]
  have hproj1 : (pairHom.range.map (MonoidHom.fst A5 A5)) = ⊤ := by
    have hn : (pairHom.range.map (MonoidHom.fst A5 A5)).Normal :=
      Subgroup.Normal.map hD_norm _ Prod.fst_surjective
    have hne : pairHom.range.map (MonoidHom.fst A5 A5) ≠ ⊥ := fun hbot =>
      hj_ntriv fun c hc => by
        have hm : piAt lam1 ⟨c, hc.1⟩ ∈ pairHom.range.map (MonoidHom.fst A5 A5) :=
          ⟨pairHom ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, rfl⟩
        rwa [hbot, Subgroup.mem_bot] at hm
    have := a5_isSimple
    exact hn.eq_bot_or_eq_top.resolve_left hne
  have hproj2 : (pairHom.range.map (MonoidHom.snd A5 A5)) = ⊤ := by
    have hn : (pairHom.range.map (MonoidHom.snd A5 A5)).Normal :=
      Subgroup.Normal.map hD_norm _ Prod.snd_surjective
    have hne : pairHom.range.map (MonoidHom.snd A5 A5) ≠ ⊥ := fun hbot =>
      hj_ntriv fun c hc => by
        have hc' := hC_conj_s0 j c hc
        have hm : piAt lam2 ⟨s0 * c * s0⁻¹, hc'.1⟩ ∈ pairHom.range.map (MonoidHom.snd A5 A5) :=
          ⟨pairHom ⟨s0 * c * s0⁻¹, hc'⟩, ⟨⟨s0 * c * s0⁻¹, hc'⟩, rfl⟩, rfl⟩
        rw [hbot, Subgroup.mem_bot, hpi_s0 ⟨c, hc.1⟩] at hm
        calc piAt lam1 ⟨c, hc.1⟩
            = ((ψ s0).base lam2)⁻¹ *
                ((ψ s0).base lam2 * piAt lam1 ⟨c, hc.1⟩ * ((ψ s0).base lam2)⁻¹) *
                (ψ s0).base lam2 := by group
          _ = 1 := by rw [hm]; group
    have := a5_isSimple
    exact hn.eq_bot_or_eq_top.resolve_left hne
  have hD_top : pairHom.range = ⊤ := a5_prod_normal_eq_top pairHom.range hD_norm
    (fun a => by
      have : a ∈ pairHom.range.map (MonoidHom.fst A5 A5) := hproj1 ▸ Subgroup.mem_top a
      rcases this with ⟨⟨_, b⟩, hp, rfl⟩; exact ⟨b, hp⟩)
    (fun b => by
      have : b ∈ pairHom.range.map (MonoidHom.snd A5 A5) := hproj2 ▸ Subgroup.mem_top b
      rcases this with ⟨⟨a, _⟩, hp, rfl⟩; exact ⟨a, hp⟩)
  -- Compare orders: `C j` factors through `pairHom` into `A5 × A5` (card `3600`), yet
  -- `c1⁻¹ * c2 ∈ C (j + 1)` is killed by `pairHom` when `c1, c2` agree at `enum ⟨j, hj_lt⟩`.
  let evJ : C j → A5 := fun c => c.1.1.base (enum ⟨j, hj_lt⟩)
  have hsame : ∀ c1 c2 : C j, evJ c1 = evJ c2 → pairHom c1 = pairHom c2 := fun c1 c2 hev => by
    have hmem : c1.1⁻¹ * c2.1 ∈ C (j + 1) := by
      refine ⟨(C j).mul_mem ((C j).inv_mem c1.2) c2.2 |>.1, fun i hi => ?_⟩
      have ht1 : c1.1.1.top = 1 := c1.2.1.1
      change (baseShift c1.1.1.top⁻¹ c1.1.1.base⁻¹ *
        baseShift c1.1.1.top⁻¹ c2.1.1.base) (enum i) = 1
      rw [ht1, inv_one, baseShift_one, baseShift_one, Pi.mul_apply, Pi.inv_apply]
      by_cases hij : i.1 < j
      · rw [c1.2.2 i hij, c2.2.2 i hij, inv_one, one_mul]
      · have hieq : i = ⟨j, hj_lt⟩ := Fin.ext (show i.1 = j by omega)
        rw [hieq]; change (evJ c1)⁻¹ * evJ c2 = 1; rw [hev, inv_mul_cancel]
    have hk : pairHom ⟨c1.1⁻¹ * c2.1, hmem.1, fun i hi => hmem.2 i (Nat.lt_succ_of_lt hi)⟩ = 1 :=
      Prod.ext (hj1_triv _ hmem) (hj1_triv2 _ hmem)
    have hmul : pairHom ⟨c1.1⁻¹ * c2.1, hmem.1, fun i hi => hmem.2 i (Nat.lt_succ_of_lt hi)⟩ =
        (pairHom c1)⁻¹ * pairHom c2 := by
      change pairHom (c1⁻¹ * c2) = _; rw [map_mul, map_inv]
    exact eq_of_inv_mul_eq_one (hmul ▸ hk)
  have hsurj_pair : Function.Surjective pairHom := fun p =>
    show p ∈ pairHom.range from hD_top.symm ▸ Subgroup.mem_top p
  let sec : A5 × A5 → C j := fun p => Classical.choose (hsurj_pair p)
  have hsec : ∀ p, pairHom (sec p) = p := fun p => Classical.choose_spec (hsurj_pair p)
  have hinj : Function.Injective (fun p : A5 × A5 => evJ (sec p)) := fun p1 p2 h => by
    rw [← hsec p1, ← hsec p2]; exact hsame (sec p1) (sec p2) h
  have hle : Fintype.card (A5 × A5) ≤ Fintype.card A5 := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, card_a5] at hle
  omega

private lemma kt_section_free {t1 t2 : ℕ} {U1 : RepSet (schedR t1)} {U2 : RepSet (schedR t2)}
    (S : Subgroup (Kt t2 U2)) (ψ : S →* Kt t1 U1) (hsurj : Function.Surjective ψ) :
    (⟨t1, U1⟩ : Σ t : ℕ, RepSet (schedR t)) = ⟨t2, U2⟩ := by
  have hexact := free_orbit_exactness S ψ hsurj
  -- First show `t1 = t2` by factoring the projection onto `TagGroup t1` through `TagGroup t2`
  have ht : t1 = t2 := by
    by_contra hne
    let pTag1 : Kt t1 U1 →* TagGroup t1 := (MonoidHom.snd _ _).comp (ktTopHom t1 U1)
    let θ : S →* TagGroup t1 := pTag1.comp ψ
    have htop_surj : Function.Surjective (ktTopHom t1 U1) := fun q => ⟨⟨1, q⟩, rfl⟩
    have hθ_surj : Function.Surjective θ :=
      Prod.snd_surjective.comp (htop_surj.comp hsurj)
    have hkill : ∀ s : S, s.1.top.2 = 1 → θ s = 1 := fun s hs => by
      have hval25 : (s ^ 25).1 = s.1 ^ 25 := Subgroup.coe_pow S s 25
      have htop25 : ktTopHom t2 U2 (s.1 ^ 25) = 1 := by
        rw [map_pow]
        exact Prod.ext (pr_pow_25 s.1.top.1)
          (by change s.1.top.2 ^ 25 = 1; rw [hs, one_pow])
      have hs25 : s ^ 25 ∈ (baseSub t2 U2).subgroupOf S := by
        rw [Subgroup.mem_subgroupOf, hval25]; exact htop25
      have hψ25 : ψ (s ^ 25) ∈ baseSub t1 U1 := hexact ▸ ⟨s ^ 25, hs25, rfl⟩
      have hθ25 : (θ s) ^ 25 = 1 := by
        rw [← map_pow]
        exact congr_arg Prod.snd hψ25
      exact tagGroup_eq_one_of_pow_25 hθ25
    let pTag2 : S →* TagGroup t2 :=
      ((MonoidHom.snd _ _).comp (ktTopHom t2 U2)).comp S.subtype
    let T2 : Subgroup (TagGroup t2) := pTag2.range
    have hsec : ∀ x : T2, ∃ s : S, pTag2 s = x.1 := fun x => x.2
    let liftMap : T2 →* TagGroup t1 :=
      { toFun := fun x => θ (Classical.choose (hsec x))
        map_one' := hkill _ (Classical.choose_spec (hsec 1))
        map_mul' := fun x y => by
          set sx := Classical.choose (hsec x)
          set sy := Classical.choose (hsec y)
          set sxy := Classical.choose (hsec (x * y))
          have hker : ((sx * sy)⁻¹ * sxy).1.top.2 = 1 := by
            change pTag2 ((sx * sy)⁻¹ * sxy) = 1
            rw [map_mul, map_inv, map_mul, Classical.choose_spec (hsec x),
              Classical.choose_spec (hsec y), Classical.choose_spec (hsec (x * y))]
            exact inv_mul_cancel (x.1 * y.1)
          have h1 := hkill _ hker
          rw [map_mul, map_inv, map_mul] at h1
          exact (inv_mul_eq_one.mp h1).symm }
    have hlift_surj : Function.Surjective liftMap := fun z => by
      rcases hθ_surj z with ⟨s, rfl⟩
      refine ⟨⟨pTag2 s, s, rfl⟩, ?_⟩
      set s' := Classical.choose (hsec ⟨pTag2 s, s, rfl⟩)
      have hker : (s⁻¹ * s').1.top.2 = 1 := by
        change pTag2 (s⁻¹ * s') = 1
        rw [map_mul, map_inv, Classical.choose_spec (hsec ⟨pTag2 s, s, rfl⟩), inv_mul_cancel]
      have h1 := hkill _ hker
      rw [map_mul, map_inv] at h1
      exact (inv_mul_eq_one.mp h1).symm
    exact tagGroup_no_section_of_ne hne T2 liftMap hlift_surj
  subst ht
  refine Sigma.ext rfl (heq_of_eq ?_)
  classical
  -- Equal orders force `ψ` to be injective, hence `Pr U2.1 ≃* Pr U1.1`, so `U1 = U2`
  have hcard_le1 : Fintype.card (Kt t1 U1) ≤ Fintype.card S :=
    Fintype.card_le_of_surjective ψ hsurj
  have hcard_le2 : Fintype.card S ≤ Fintype.card (Kt t1 U2) :=
    Fintype.card_subtype_le _
  have hcard_eq : Fintype.card S = Fintype.card (Kt t1 U1) :=
    le_antisymm (hcard_le2.trans (card_kt_eq t1 U2 U1).le) hcard_le1
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, hcard_eq⟩
  have hS_top : S = ⊤ := by
    have hsc : Nat.card S = Nat.card (Kt t1 U2) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq, card_kt_eq t1 U1 U2]
    exact Subgroup.eq_top_of_card_eq S (by rw [hsc])
  -- Induce an isomorphism `Pr U2.1 ≃* Pr U1.1`
  let pHom : Pr U2.1 →* Pr U1.1 :=
    { toFun := fun p => (ψ ⟨⟨1, (p, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩).top.1
      map_one' := by
        have : (⟨⟨1, (1, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩ : S) = 1 := rfl
        rw [this, map_one]; rfl
      map_mul' := fun p1 p2 => by
        have hm : (⟨⟨1, (p1 * p2, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩ : S) =
            ⟨⟨1, (p1, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩ *
              ⟨⟨1, (p2, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩ :=
          Subtype.ext (Kt.ext (one_mul (1 : BaseT t1)).symm
            (Prod.ext rfl (mul_one 1).symm))
        rw [hm, map_mul]; rfl }
  have hp_inj : Function.Injective pHom := fun p1 p2 hp => by
    let s : S := ⟨⟨1, (p1, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩⁻¹ *
      ⟨⟨1, (p2, 1)⟩, hS_top.symm ▸ Subgroup.mem_top _⟩
    have hψ_top1 : (ψ s).top.1 = 1 := by
      dsimp only [s]; rw [map_mul, map_inv]
      change (pHom p1)⁻¹ * pHom p2 = 1
      rw [hp, inv_mul_cancel]
    have hψ_top2 : (ψ s).top.2 = 1 := by
      have hval25 : (s ^ 25).1 = s.1 ^ 25 := Subgroup.coe_pow S s 25
      have hs2 : s.1.top.2 = 1 := by
        change (1 : TagGroup t1)⁻¹ * 1 = 1; rw [inv_one, one_mul]
      have hs25 : s ^ 25 ∈ (baseSub t1 U2).subgroupOf S := by
        rw [Subgroup.mem_subgroupOf, hval25]
        change ktTopHom t1 U2 (s.1 ^ 25) = 1
        rw [map_pow]
        exact Prod.ext (pr_pow_25 _) (by change s.1.top.2 ^ 25 = 1; rw [hs2, one_pow])
      have h25 : ψ (s ^ 25) ∈ baseSub t1 U1 := hexact ▸ ⟨s ^ 25, hs25, rfl⟩
      have hmap25 : ktTopHom t1 U1 (ψ (s ^ 25)) = (ktTopHom t1 U1 (ψ s)) ^ 25 := by
        rw [map_pow, map_pow]
      have h1 : ktTopHom t1 U1 (ψ (s ^ 25)) = 1 := h25
      rw [hmap25] at h1
      exact tagGroup_eq_one_of_pow_25 (congr_arg Prod.snd h1)
    have hψ_base : ψ s ∈ baseSub t1 U1 := Prod.ext hψ_top1 hψ_top2
    have hmem_map : ψ s ∈ ((baseSub t1 U2).subgroupOf S).map ψ := hexact.symm ▸ hψ_base
    rcases hmem_map with ⟨s0, hs0, hs0_eq⟩
    have hss0 : s = s0 := hψ_bij.1 hs0_eq.symm
    have hstop : s.1.top = 1 := hss0 ▸ hs0
    have hp12 : p1⁻¹ * p2 = 1 := congr_arg Prod.fst hstop
    exact inv_mul_eq_one.mp hp12
  have hp_card : Fintype.card (Pr U2.1) = Fintype.card (Pr U1.1) := by
    rw [card_pr, card_pr]
  have hp_bij : Function.Bijective pHom :=
    (Fintype.bijective_iff_injective_and_card pHom).mpr ⟨hp_inj, hp_card⟩
  exact (repSet_eq_of_iso ⟨MulEquiv.ofBijective pHom hp_bij⟩).symm

/-! #### The variety `theLaws`, local finiteness, and the Kovacs-Newman index bound -/

private abbrev GenIdx : Type := Σ t : ℕ, RepSet (schedR t)

private abbrev GenGrp (i : GenIdx) : Type := Kt i.1 i.2

private def theLaws : Set (FreeGroup ℕ) :=
  {w | ∀ (i : GenIdx) (ν : ℕ → GenGrp i), FreeGroup.lift ν w = 1}

private lemma exp_36000_mem_theLaws : FreeGroup.of 0 ^ 36000 ∈ theLaws := by
  intro i ν
  rw [map_pow]
  exact kt_pow_36000 (t := i.1) (U := i.2) _

private lemma satisfies_genGrp (i : GenIdx) : Satisfies theLaws (GenGrp i) :=
  fun _ hw ν => hw i ν

private lemma fg_top_of_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (hg : (⊤ : Subgroup G).FG) :
    (⊤ : Subgroup Q).FG := by
  classical
  rcases hg with ⟨s, hs⟩
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective f hf]

private lemma finite_of_finite_quotient {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] [Finite (G ⧸ H)] : Finite G := by
  classical
  have hsec : ∀ q : G ⧸ H, ∃ g : G, QuotientGroup.mk g = q := QuotientGroup.mk_surjective
  let rep : G ⧸ H → G := fun q => Classical.choose (hsec q)
  have hrep : ∀ q, QuotientGroup.mk (rep q) = q := fun q => Classical.choose_spec (hsec q)
  have hmem : ∀ g : G, (rep (QuotientGroup.mk g))⁻¹ * g ∈ H := fun g =>
    QuotientGroup.eq.mp (hrep (QuotientGroup.mk g))
  let phi : G → (G ⧸ H) × H := fun g =>
    (QuotientGroup.mk g, ⟨(rep (QuotientGroup.mk g))⁻¹ * g, hmem g⟩)
  have hinj : Function.Injective phi := fun g1 g2 h => by
    have hq : QuotientGroup.mk (s := H) g1 = QuotientGroup.mk g2 := (Prod.mk.inj h).1
    have hh : (rep (QuotientGroup.mk g1))⁻¹ * g1 = (rep (QuotientGroup.mk g2))⁻¹ * g2 :=
      congr_arg Subtype.val (Prod.mk.inj h).2
    rw [hq] at hh
    exact mul_left_cancel hh
  exact Finite.of_injective phi hinj

private lemma finite_of_fg_abelian_exp {G : Type*} [Group G] (hg : (⊤ : Subgroup G).FG)
    (e : ℕ) (he : 0 < e) (hcomm : ∀ a b : G, a * b = b * a) (hexp : ∀ a : G, a ^ e = 1) :
    Finite G := by
  classical
  rcases (Subgroup.fg_iff _).mp hg with ⟨S, hS_cl, hS_fin⟩
  let sf : Finset G := hS_fin.toFinset
  let k := sf.card
  let gen : Fin k ≃ sf := (Fintype.equivFinOfCardEq (Fintype.card_coe sf)).symm
  let eval : (Fin k → Fin e) → G := fun c =>
    (List.finRange k).foldr (fun i acc => (gen i).1 ^ (c i).1 * acc) 1
  have hmul_eval : ∀ c1 c2 : Fin k → Fin e, ∃ c3 : Fin k → Fin e,
      eval c1 * eval c2 = eval c3 := fun c1 c2 => by
    refine ⟨fun i => ⟨((c1 i).1 + (c2 i).1) % e, Nat.mod_lt _ he⟩, ?_⟩
    have hpow_mod : ∀ (g : G) (n : ℕ), g ^ (n % e) = g ^ n := fun g n => by
      conv_rhs => rw [← Nat.div_add_mod n e]
      rw [pow_add, pow_mul, hexp g, one_pow, one_mul]
    have hlist : ∀ L : List (Fin k),
        L.foldr (fun i acc => (gen i).1 ^ (c1 i).1 * acc) 1 *
          L.foldr (fun i acc => (gen i).1 ^ (c2 i).1 * acc) 1 =
        L.foldr (fun i acc => (gen i).1 ^ (((c1 i).1 + (c2 i).1) % e) * acc) 1 := by
      intro L
      induction L with
      | nil => exact mul_one 1
      | cons i is ih =>
        simp only [List.foldr_cons]
        rw [hpow_mod, pow_add, ← ih]
        set a := (gen i).1 ^ (c1 i).1
        set b := is.foldr (fun j acc => (gen j).1 ^ (c1 j).1 * acc) 1
        set c := (gen i).1 ^ (c2 i).1
        set d := is.foldr (fun j acc => (gen j).1 ^ (c2 j).1 * acc) 1
        calc (a * b) * (c * d) = a * (b * c) * d := by group
          _ = a * (c * b) * d := by rw [hcomm b c]
          _ = a * c * (b * d) := by group
    exact hlist (List.finRange k)
  let R : Subgroup G :=
    { carrier := Set.range eval
      one_mem' := ⟨fun _ => ⟨0, he⟩, by
        dsimp only [eval]
        induction List.finRange k with
        | nil => rfl
        | cons i is ih => rw [List.foldr_cons, pow_zero, one_mul, ih]⟩
      mul_mem' := by
        rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
        rcases hmul_eval c1 c2 with ⟨c3, hc3⟩
        exact ⟨c3, hc3.symm⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        have hinv_pow : ∀ x : G, x ^ (e - 1) = x⁻¹ := fun x =>
          eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel he, hexp x])
        refine ⟨fun i => ⟨(e - 1) * (c i).1 % e, Nat.mod_lt _ he⟩, ?_⟩
        dsimp only [eval]
        induction List.finRange k with
        | nil => exact inv_one.symm
        | cons i is ih =>
          simp only [List.foldr_cons]
          have hpm : (gen i).1 ^ ((e - 1) * (c i).1 % e) = ((gen i).1 ^ (c i).1)⁻¹ := by
            have hm : ∀ n : ℕ, (gen i).1 ^ (n % e) = (gen i).1 ^ n := fun n => by
              conv_rhs => rw [← Nat.div_add_mod n e]
              rw [pow_add, pow_mul, hexp _, one_pow, one_mul]
            rw [hm, mul_comm, pow_mul, hinv_pow]
          rw [hpm, ih, mul_inv_rev, hcomm] }
  have hS_sub : S ⊆ R := by
    intro g hg
    have hgf : g ∈ sf := hS_fin.mem_toFinset.mpr hg
    let i0 : Fin k := gen.symm ⟨g, hgf⟩
    by_cases he1 : e = 1
    · have hg1 : g = 1 := by simpa [he1] using hexp g
      rw [hg1]; exact R.one_mem
    · refine ⟨fun i => if i = i0 then ⟨1, by omega⟩ else ⟨0, he⟩, ?_⟩
      have haux : ∀ L : List (Fin k), L.Nodup →
          L.foldr (fun i acc =>
            (gen i).1 ^ (if i = i0 then (⟨1, by omega⟩ : Fin e) else ⟨0, he⟩).1 * acc) 1 =
          if i0 ∈ L then (gen i0).1 else 1 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons j js ih =>
          rcases List.nodup_cons.mp hnd with ⟨hjn, hnd'⟩
          simp only [List.foldr_cons, ih hnd']
          by_cases hj : j = i0
          · subst hj; simp [hjn]
          · simp [hj, Ne.symm hj]
      dsimp only [eval]
      rw [haux (List.finRange k) (List.nodup_finRange k), if_pos (List.mem_finRange i0)]
      change (gen (gen.symm ⟨g, hgf⟩)).1 = g
      rw [gen.apply_symm_apply]
  have hR_le : Subgroup.closure S ≤ R := (Subgroup.closure_le R).mpr hS_sub
  have hR_top : R = ⊤ := eq_top_iff.mpr (hS_cl ▸ hR_le)
  have hsurj : Function.Surjective eval := fun g =>
    show g ∈ R from hR_top.symm ▸ Subgroup.mem_top g
  exact Finite.of_surjective eval hsurj

private lemma finite_of_fg_class2_exp {G : Type*} [Group G] (hg : (⊤ : Subgroup G).FG)
    (e : ℕ) (he : 0 < e)
    (hc2 : ∀ a b c : G, c * (a⁻¹ * b⁻¹ * a * b) = (a⁻¹ * b⁻¹ * a * b) * c)
    (hexp : ∀ a : G, a ^ e = 1) : Finite G := by
  classical
  rcases (Subgroup.fg_iff _).mp hg with ⟨S, hS_cl, hS_fin⟩
  let sf : Finset G := hS_fin.toFinset
  let commSet : Finset G := (sf ×ˢ sf).image (fun p => p.1⁻¹ * p.2⁻¹ * p.1 * p.2)
  let C : Subgroup G := Subgroup.closure (commSet : Set G)
  have hC_center : ∀ z ∈ C, ∀ x : G, x * z = z * x := fun z hz =>
    Subgroup.closure_induction
      (fun w hw x => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨⟨a, b⟩, _, rfl⟩
        exact hc2 a b x)
      (fun x => by rw [mul_one, one_mul])
      (fun u v _ _ hu hv x => by rw [← mul_assoc, hu x, mul_assoc, hv x, ← mul_assoc])
      (fun u _ hu x => by
        have := hu x
        calc x * u⁻¹ = u⁻¹ * (u * x) * u⁻¹ := by group
          _ = u⁻¹ * (x * u) * u⁻¹ := by rw [this]
          _ = u⁻¹ * x := by group) hz
  have hC_norm : C.Normal := ⟨fun z hz x => by
    rwa [hC_center z hz x, mul_inv_cancel_right]⟩
  have hC_fg : (⊤ : Subgroup C).FG := by
    refine (Subgroup.fg_iff _).mpr ⟨{z : C | z.1 ∈ commSet}, ?_, ?_⟩
    · rw [eq_top_iff]
      rintro ⟨z, hz⟩ _
      refine Subgroup.closure_induction
        (fun w hw => Subgroup.subset_closure (show w ∈ commSet from hw))
        (Subgroup.closure _).one_mem
        (fun u v hu hv ihu ihv =>
          (Subgroup.closure _).mul_mem ihu ihv)
        (fun _ _ ihu => (Subgroup.closure _).inv_mem ihu) hz
    · exact Set.Finite.of_finite_image (f := Subtype.val)
        (commSet.finite_toSet.subset fun _ ⟨z, hz, he⟩ => he ▸ hz)
        Subtype.val_injective.injOn
  have hC_fin : Finite C := finite_of_fg_abelian_exp hC_fg e he
    (fun a b => Subtype.ext (hC_center b.1 b.2 a.1))
    (fun a => Subtype.ext (by change a.1 ^ e = 1; exact hexp a.1))
  let mk : G →* G ⧸ C := QuotientGroup.mk' C
  have hQ_comm : ∀ q1 q2 : G ⧸ C, q1 * q2 = q2 * q1 := by
    have hgen_comm : ∀ a ∈ S, ∀ b ∈ S, mk a * mk b = mk b * mk a := fun a ha b hb => by
      have hmem : a⁻¹ * b⁻¹ * a * b ∈ C := Subgroup.subset_closure
        (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨hS_fin.mem_toFinset.mpr ha, hS_fin.mem_toFinset.mpr hb⟩, rfl⟩)
      have h1 : mk (a⁻¹ * b⁻¹ * a * b) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      simp only [map_mul, map_inv] at h1
      calc mk a * mk b = mk b * mk a * ((mk a)⁻¹ * (mk b)⁻¹ * mk a * mk b) := by group
        _ = mk b * mk a := by rw [h1, mul_one]
    have hstep1 : ∀ a ∈ S, ∀ y : G, mk a * mk y = mk y * mk a := fun a ha => by
      let H : Subgroup G :=
        { carrier := {y | mk a * mk y = mk y * mk a}
          one_mem' := by simp
          mul_mem' := fun {u v} hu hv => by
            have hu' : mk a * mk u = mk u * mk a := hu
            have hv' : mk a * mk v = mk v * mk a := hv
            change mk a * mk (u * v) = mk (u * v) * mk a
            rw [map_mul, ← mul_assoc, hu', mul_assoc, hv', ← mul_assoc]
          inv_mem' := fun {u} hu => by
            have hu' : mk a * mk u = mk u * mk a := hu
            change mk a * mk u⁻¹ = mk u⁻¹ * mk a
            rw [map_inv]
            calc mk a * (mk u)⁻¹ = (mk u)⁻¹ * (mk u * mk a) * (mk u)⁻¹ := by group
              _ = (mk u)⁻¹ * (mk a * mk u) * (mk u)⁻¹ := by rw [hu']
              _ = (mk u)⁻¹ * mk a := by group }
      have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr (hgen_comm a ha)
      have htop : H = ⊤ := eq_top_iff.mpr (hS_cl ▸ hle)
      exact fun y => show y ∈ H from htop.symm ▸ Subgroup.mem_top y
    have hstep2 : ∀ x y : G, mk x * mk y = mk y * mk x := fun x y => by
      let H : Subgroup G :=
        { carrier := {z | mk z * mk y = mk y * mk z}
          one_mem' := by simp
          mul_mem' := fun {u v} hu hv => by
            have hu' : mk u * mk y = mk y * mk u := hu
            have hv' : mk v * mk y = mk y * mk v := hv
            change mk (u * v) * mk y = mk y * mk (u * v)
            rw [map_mul, mul_assoc, hv', ← mul_assoc, hu', mul_assoc]
          inv_mem' := fun {u} hu => by
            have hu' : mk u * mk y = mk y * mk u := hu
            change mk u⁻¹ * mk y = mk y * mk u⁻¹
            rw [map_inv]
            calc (mk u)⁻¹ * mk y = (mk u)⁻¹ * (mk y * mk u) * (mk u)⁻¹ := by group
              _ = (mk u)⁻¹ * (mk u * mk y) * (mk u)⁻¹ := by rw [hu']
              _ = mk y * (mk u)⁻¹ := by group }
      have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr fun a ha => hstep1 a ha y
      have htop : H = ⊤ := eq_top_iff.mpr (hS_cl ▸ hle)
      exact show x ∈ H from htop.symm ▸ Subgroup.mem_top x
    intro q1 q2
    rcases QuotientGroup.mk'_surjective C q1 with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective C q2 with ⟨y, rfl⟩
    exact hstep2 x y
  have hQ_fg : (⊤ : Subgroup (G ⧸ C)).FG :=
    fg_top_of_surjective mk (QuotientGroup.mk'_surjective C) hg
  have hQ_fin : Finite (G ⧸ C) := finite_of_fg_abelian_exp hQ_fg e he hQ_comm fun q => by
    rcases QuotientGroup.mk'_surjective C q with ⟨x, rfl⟩
    rw [← map_pow, hexp x, map_one]
  exact finite_of_finite_quotient C

private lemma finite_step_extension {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hfg : (⊤ : Subgroup G).FG) (hQ : Finite (G ⧸ N)) : (⊤ : Subgroup N).FG := by
  have _ : Group.FG G := Group.fg_iff.mpr ((Subgroup.fg_iff ⊤).mp hfg)
  have _ : N.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  have hGN : Group.FG N := inferInstance
  exact (Subgroup.fg_iff ⊤).mpr (Group.fg_iff.mp hGN)

private lemma finite_of_fg_sep_by_finite {G F : Type*} [Group G] [Group F] [Finite F]
    (hfg : (⊤ : Subgroup G).FG) (hsep : ∀ g : G, g ≠ 1 → ∃ φ : G →* F, φ g ≠ 1) :
    Finite G := by
  rcases hfg with ⟨s, hs⟩
  have hhom_inj : Function.Injective (fun (φ : G →* F) (x : s) => φ x.1) := fun φ1 φ2 h => by
    have heq_on : ∀ x ∈ (s : Set G), φ1 x = φ2 x := fun x hx => congr_fun h ⟨x, hx⟩
    let E : Subgroup G :=
      { carrier := {g | φ1 g = φ2 g}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change φ1 (a * b) = φ2 (a * b); rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change φ1 a⁻¹ = φ2 a⁻¹; rw [map_inv, map_inv, ha] }
    have hle : Subgroup.closure (s : Set G) ≤ E := (Subgroup.closure_le E).mpr heq_on
    have hE : E = ⊤ := eq_top_iff.mpr (hs ▸ hle)
    exact DFunLike.ext φ1 φ2 fun g => show g ∈ E from hE.symm ▸ Subgroup.mem_top g
  have hhom_fin : Finite (G →* F) := Finite.of_injective _ hhom_inj
  have hev_inj : Function.Injective (fun (g : G) (φ : G →* F) => φ g) := fun g1 g2 h => by
    by_contra hne
    have hne1 : g1⁻¹ * g2 ≠ 1 := fun h1 => hne (inv_mul_eq_one.mp h1)
    rcases hsep (g1⁻¹ * g2) hne1 with ⟨φ, hφ⟩
    apply hφ
    rw [map_mul, map_inv, show φ g1 = φ g2 from congr_fun h φ, inv_mul_cancel]
  exact Finite.of_injective _ hev_inj

private noncomputable def relKer (m : ℕ) : Subgroup (FreeGroup (Fin m)) :=
  ⨅ (i : GenIdx) (φ : FreeGroup (Fin m) →* GenGrp i), φ.ker

private instance (m : ℕ) : (relKer m).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun φ => φ.normal_ker

private noncomputable def ktBaseEvalHom {H : Type*} [Group H] {t : ℕ} {U : RepSet (schedR t)}
    (ψ : H →* Kt t U) (htop : ∀ v : H, (ψ v).top = 1) (l : LambdaT t) : H →* A5 where
  toFun v := (ψ v).base l
  map_one' := by rw [map_one]; rfl
  map_mul' v1 v2 := by rw [map_mul, kt_mul_base, htop v1, baseShift_one]; rfl

private lemma finite_of_fg_tagKilled {G ι : Type} [Group G] (idx : ι → GenIdx)
    (hom : ∀ p : ι, G →* GenGrp (idx p)) (hfg : (⊤ : Subgroup G).FG)
    (hsep : ∀ u : G, u ≠ 1 → ∃ p : ι, hom p u ≠ 1)
    (htag : ∀ (p : ι) (u : G), (hom p u).top.2 = 1) : Finite G := by
  classical
  -- `H3 ≤ G`: kills `Er` part of `Pr` (quotient abelian of exp 5)
  let H3 : Subgroup G := ⨅ (p : ι),
    ((prTopHom (idx p).2.1).comp
      ((MonoidHom.fst _ _).comp ((ktTopHom (idx p).1 (idx p).2).comp (hom p)))).ker
  have _ : H3.Normal := Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker _
  have hQ3_fin : Finite (G ⧸ H3) := by
    have hfg3 : (⊤ : Subgroup (G ⧸ H3)).FG :=
      fg_top_of_surjective (QuotientGroup.mk' H3) (QuotientGroup.mk'_surjective H3) hfg
    refine finite_of_fg_abelian_exp hfg3 5 (by omega) ?_ ?_
    · intro a b
      rcases QuotientGroup.mk'_surjective H3 a with ⟨ua, rfl⟩
      rcases QuotientGroup.mk'_surjective H3 b with ⟨ub, rfl⟩
      suffices hmem : (ua * ub)⁻¹ * (ub * ua) ∈ H3 by
        have h1 : QuotientGroup.mk' H3 _ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [map_mul, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      simp only [H3, Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      intro p; exact mul_comm _ _
    · intro a
      rcases QuotientGroup.mk'_surjective H3 a with ⟨ua, rfl⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (ua ^ 5)).mpr (by
        simp only [H3, Subgroup.mem_iInf, MonoidHom.mem_ker, map_pow]
        intro p
        apply Multiplicative.toAdd.injective
        funext k
        rw [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
          show ((5 : ℕ) : ZMod 5) = 0 from rfl, zero_mul])
  have hH3_fg : (⊤ : Subgroup H3).FG := finite_step_extension hfg hQ3_fin
  -- `H4 ≤ H3`: kills all of `TopT` (quotient embeds into product of `idealU`, abelian of exp 5)
  let H4 : Subgroup H3 := ⨅ (p : ι),
    ((ktTopHom (idx p).1 (idx p).2).comp ((hom p).comp H3.subtype)).ker
  have _ : H4.Normal := Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker _
  have hH3_prop : ∀ (u : H3) (p : ι),
      ((hom p u.1).top.1).x = 0 ∧ (hom p u.1).top.2 = 1 := fun u p => by
    have h3 : u.1 ∈ H3 := u.2
    simp only [H3, Subgroup.mem_iInf, MonoidHom.mem_ker] at h3
    exact ⟨congr_arg Multiplicative.toAdd (h3 p), htag p u.1⟩
  have hQ4_fin : Finite (H3 ⧸ H4) := by
    have hfg4 : (⊤ : Subgroup (H3 ⧸ H4)).FG :=
      fg_top_of_surjective (QuotientGroup.mk' H4) (QuotientGroup.mk'_surjective H4) hH3_fg
    refine finite_of_fg_abelian_exp hfg4 5 (by omega) ?_ ?_
    · intro a b
      rcases QuotientGroup.mk'_surjective H4 a with ⟨ua, rfl⟩
      rcases QuotientGroup.mk'_surjective H4 b with ⟨ub, rfl⟩
      suffices hmem : (ua * ub)⁻¹ * (ub * ua) ∈ H4 by
        have h1 : QuotientGroup.mk' H4 _ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [map_mul, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      simp only [H4, Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      intro p
      apply Prod.ext
      · exact pr_ideal_comm _ _ (hH3_prop ua p).1 (hH3_prop ub p).1
      · change (hom p ua.1).top.2 * (hom p ub.1).top.2 =
          (hom p ub.1).top.2 * (hom p ua.1).top.2
        rw [(hH3_prop ua p).2, (hH3_prop ub p).2]
    · intro a
      rcases QuotientGroup.mk'_surjective H4 a with ⟨ua, rfl⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (ua ^ 5)).mpr (by
        simp only [H4, Subgroup.mem_iInf, MonoidHom.mem_ker, map_pow]
        intro p
        apply Prod.ext
        · set g := (hom p ua.1).top.1
          have hg : g = ⟨g.f, 0⟩ := Pr.ext rfl (hH3_prop ua p).1
          change g ^ 5 = 1
          rw [hg, pr_pow_of_x_zero]
          exact Pr.ext (Subtype.ext (zmod5_five_nsmul g.f.1)) rfl
        · change ((hom p ua.1).top.2) ^ 5 = 1
          rw [(hH3_prop ua p).2, one_pow])
  have hH4_fg : (⊤ : Subgroup H4).FG := finite_step_extension hH3_fg hQ4_fin
  -- `H4` is finitely generated and separated by homomorphisms into the finite group `A5`.
  have hH4_fin : Finite H4 := by
    let toG4 : H4 →* G := H3.subtype.comp H4.subtype
    have htoG4_inj : Function.Injective toG4 := fun _ _ h => Subtype.ext (Subtype.ext h)
    refine finite_of_fg_sep_by_finite (F := A5) hH4_fg fun u hu => ?_
    have hru : toG4 u ≠ 1 := fun h => hu (htoG4_inj (h.trans toG4.map_one.symm))
    rcases hsep (toG4 u) hru with ⟨p, hp⟩
    have htop_all : ∀ v : H4, (hom p (toG4 v)).top = 1 := fun v => by
      have hv : v.1 ∈ H4 := v.2
      simp only [H4, Subgroup.mem_iInf, MonoidHom.mem_ker] at hv
      exact hv p
    have hex_l : ∃ l : LambdaT (idx p).1, (hom p (toG4 u)).base l ≠ 1 := by
      by_contra hno
      apply hp
      refine Kt.ext (funext fun l => by by_contra hl; exact hno ⟨l, hl⟩) (htop_all u)
    rcases hex_l with ⟨l, hl⟩
    exact ⟨ktBaseEvalHom ((hom p).comp toG4) htop_all l, hl⟩
  have hH3_fin : Finite H3 := finite_of_finite_quotient H4
  exact finite_of_finite_quotient H3

private lemma finite_relFree (m : ℕ) : Finite (FreeGroup (Fin m) ⧸ relKer m) := by
  classical
  let R := FreeGroup (Fin m) ⧸ relKer m
  have hR_fg : (⊤ : Subgroup R).FG := by
    let gs : Finset R :=
      (Finset.univ : Finset (Fin m)).image (fun a => QuotientGroup.mk (FreeGroup.of a))
    refine ⟨gs, ?_⟩
    rw [eq_top_iff]
    intro q _
    rcases QuotientGroup.mk'_surjective (relKer m) q with ⟨w, rfl⟩
    let H : Subgroup (FreeGroup (Fin m)) :=
      (Subgroup.closure (gs : Set R)).comap (QuotientGroup.mk' (relKer m))
    have hle : (⊤ : Subgroup (FreeGroup (Fin m))) ≤ H := by
      rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
    exact hle (Subgroup.mem_top w)
  -- Family of all homomorphisms `ψ : R →* GenGrp i` separating `R`
  let HomIdx := Σ i : GenIdx, R →* GenGrp i
  have hR_sep : ∀ x : R, x ≠ 1 → ∃ p : HomIdx, p.2 x ≠ 1 := by
    intro x hx
    rcases QuotientGroup.mk'_surjective (relKer m) x with ⟨w, rfl⟩
    have hwn : w ∉ relKer m := fun hw => hx ((QuotientGroup.eq_one_iff w).mpr hw)
    simp only [relKer, Subgroup.mem_iInf, MonoidHom.mem_ker] at hwn
    by_contra hno
    apply hwn; intro i φ
    have hker : relKer m ≤ φ.ker := iInf_le_of_le i (iInf_le _ φ)
    let ψ : R →* GenGrp i := QuotientGroup.lift (relKer m) φ fun u hu => hker hu
    by_contra hne
    exact hno ⟨⟨i, ψ⟩, hne⟩
  -- 4-step normal filtration `R ≥ H1 ≥ H2 ≥ H3 ≥ H4`
  -- `H1`: kills all `Qm × ZMod 3` coordinates (quotient class 2 of exp 12)
  let H1 : Subgroup R := ⨅ (p : HomIdx) (j : schedIdx p.1.1),
    ((omTopHom (schedVal p.1.1 j.1)).comp
      ((Pi.evalMonoidHom _ j).comp
        ((MonoidHom.snd _ _).comp ((ktTopHom p.1.1 p.1.2).comp p.2)))).ker
  have _ : H1.Normal := Subgroup.normal_iInf_normal fun _ =>
    Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker _
  have hQ1_fin : Finite (R ⧸ H1) := by
    have hfg1 : (⊤ : Subgroup (R ⧸ H1)).FG := by
      exact fg_top_of_surjective (QuotientGroup.mk' H1)
        (QuotientGroup.mk'_surjective H1) hR_fg
    refine finite_of_fg_class2_exp hfg1 12 (by omega) ?_ ?_
    · intro a b c
      rcases QuotientGroup.mk'_surjective H1 a with ⟨ra, rfl⟩
      rcases QuotientGroup.mk'_surjective H1 b with ⟨rb, rfl⟩
      rcases QuotientGroup.mk'_surjective H1 c with ⟨rc, rfl⟩
      suffices hmem : (rc * (ra⁻¹ * rb⁻¹ * ra * rb))⁻¹ *
          ((ra⁻¹ * rb⁻¹ * ra * rb) * rc) ∈ H1 by
        have h1 : QuotientGroup.mk' H1 _ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [map_mul, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      simp only [H1, Subgroup.mem_iInf, MonoidHom.mem_ker]
      intro p j
      set f := (omTopHom (schedVal p.1.1 j.1)).comp
        ((Pi.evalMonoidHom _ j).comp
          ((MonoidHom.snd _ _).comp ((ktTopHom p.1.1 p.1.2).comp p.2)))
      simp only [map_mul, map_inv, inv_mul_eq_one]
      apply Prod.ext
      · change (f rc).1 * ((f ra).1⁻¹ * (f rb).1⁻¹ * (f ra).1 * (f rb).1) =
          ((f ra).1⁻¹ * (f rb).1⁻¹ * (f ra).1 * (f rb).1) * (f rc).1
        exact qm_central_of_x_zero _ _ (by rw [qm_comm_eq])
      · change (f rc).2 * ((f ra).2⁻¹ * (f rb).2⁻¹ * (f ra).2 * (f rb).2) = _
        exact mul_comm _ _
    · intro a
      rcases QuotientGroup.mk'_surjective H1 a with ⟨ra, rfl⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (ra ^ 12)).mpr (by
      simp only [H1, Subgroup.mem_iInf, MonoidHom.mem_ker, map_pow]
      intro p j; exact omTop_pow_12 _)
  have hH1_fg : (⊤ : Subgroup H1).FG := finite_step_extension hR_fg hQ1_fin
  -- `H2 ≤ H1`: kills `TagGroup` (quotient embeds into product of `Mtilde`, class 2 of exp 4)
  let H2 : Subgroup H1 := ⨅ (p : HomIdx),
    (((MonoidHom.snd _ _).comp ((ktTopHom p.1.1 p.1.2).comp p.2)).comp H1.subtype).ker
  have _ : H2.Normal := Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker _
  have hQ2_fin : Finite (H1 ⧸ H2) := by
    have hfg2 : (⊤ : Subgroup (H1 ⧸ H2)).FG := by
      exact fg_top_of_surjective (QuotientGroup.mk' H2)
        (QuotientGroup.mk'_surjective H2) hH1_fg
    have hmt : ∀ (u : H1) (p : HomIdx) (j : schedIdx p.1.1),
        let g := (p.2 u.1).top.2 j
        g.q = 1 ∧ g.s = 0 := fun u p j => by
      have hu : u.1 ∈ H1 := u.2
      simp only [H1, Subgroup.mem_iInf, MonoidHom.mem_ker] at hu
      have hpj := hu p j
      exact ⟨(Prod.mk.inj hpj).1, congr_arg Multiplicative.toAdd (Prod.mk.inj hpj).2⟩
    refine finite_of_fg_class2_exp hfg2 4 (by omega) ?_ ?_
    · intro a b c
      rcases QuotientGroup.mk'_surjective H2 a with ⟨ua, rfl⟩
      rcases QuotientGroup.mk'_surjective H2 b with ⟨ub, rfl⟩
      rcases QuotientGroup.mk'_surjective H2 c with ⟨uc, rfl⟩
      suffices hmem : (uc * (ua⁻¹ * ub⁻¹ * ua * ub))⁻¹ *
          ((ua⁻¹ * ub⁻¹ * ua * ub) * uc) ∈ H2 by
        have h1 : QuotientGroup.mk' H2 _ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [map_mul, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      simp only [H2, Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      intro p; funext j
      set f : H1 →* Om (schedVal p.1.1 j.1) :=
        (Pi.evalMonoidHom _ j).comp
          (((MonoidHom.snd _ _).comp ((ktTopHom p.1.1 p.1.2).comp p.2)).comp H1.subtype)
      have ha : f ua = ⟨(f ua).F, 1, 0⟩ := Om.ext rfl (hmt ua p j).1 (hmt ua p j).2
      have hb : f ub = ⟨(f ub).F, 1, 0⟩ := Om.ext rfl (hmt ub p j).1 (hmt ub p j).2
      have hc : f uc = ⟨(f uc).F, 1, 0⟩ := Om.ext rfl (hmt uc p j).1 (hmt uc p j).2
      change f uc * ((f ua)⁻¹ * (f ub)⁻¹ * f ua * f ub) =
        ((f ua)⁻¹ * (f ub)⁻¹ * f ua * f ub) * f uc
      rw [ha, hb, hc]
      simp only [om_mtilde_inv, om_mtilde_mul]
      refine Om.ext (funext fun t0 => ?_) rfl rfl
      exact mm_central_of_f_zero _ _ (by
        change (((f ua).F t0)⁻¹ * ((f ub).F t0)⁻¹ * (f ua).F t0 * (f ub).F t0).f = 0
        rw [mm_comm_eq (schedVal p.1.1 j.1).hodd])
    · intro a
      rcases QuotientGroup.mk'_surjective H2 a with ⟨ua, rfl⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (ua ^ 4)).mpr (by
      simp only [H2, Subgroup.mem_iInf, MonoidHom.mem_ker, map_pow]
      intro p; funext j
      change ((p.2 ua.1).top.2 j) ^ 4 = 1
      rw [om_pow_of_qs_one _ (hmt ua p j).1 (hmt ua p j).2 4]
      exact Om.ext (funext fun t0 => mm_pow_four _) rfl rfl)
  have hH2_fg : (⊤ : Subgroup H2).FG := finite_step_extension hH1_fg hQ2_fin
  have hH2_fin : Finite H2 :=
    finite_of_fg_tagKilled (fun p : HomIdx => p.1)
      (fun p => p.2.comp (H1.subtype.comp H2.subtype)) hH2_fg
      (fun u hu => hR_sep u.1.1 fun h => hu (Subtype.ext (Subtype.ext h)))
      (fun p u => by
        have hu : u.1 ∈ H2 := u.2
        simp only [H2, Subgroup.mem_iInf, MonoidHom.mem_ker] at hu
        exact hu p)
  have hH1_fin : Finite H1 := finite_of_finite_quotient H2
  exact finite_of_finite_quotient H1

private lemma finite_birkhoff {G : Type} [Group G] [Finite G] (hG : Satisfies theLaws G) :
    ∃ (M : ℕ) (idx : Fin M → GenIdx) (W : Subgroup (∀ a : Fin M, GenGrp (idx a)))
      (π : W →* G), Function.Surjective π := by
  classical
  cases nonempty_fintype G
  let m := Fintype.card G
  let eG : Fin m ≃ G := (Fintype.equivFin G).symm
  let π0 : FreeGroup (Fin m) →* G := FreeGroup.lift eG
  have hπ0_surj : Function.Surjective π0 := fun g =>
    ⟨FreeGroup.of (eG.symm g), by simp [π0]⟩
  have hker_le : relKer m ≤ π0.ker := by
    intro w hw
    let emb : FreeGroup (Fin m) →* FreeGroup ℕ := FreeGroup.lift (fun a => FreeGroup.of a.1)
    have hw_law : emb w ∈ theLaws := by
      intro i ν
      have hcomp : (FreeGroup.lift ν).comp emb = FreeGroup.lift (fun a => ν a.1) := by
        ext a; simp [emb]
      change ((FreeGroup.lift ν).comp emb) w = 1
      rw [hcomp]
      simp only [relKer, Subgroup.mem_iInf, MonoidHom.mem_ker] at hw
      exact hw i (FreeGroup.lift (fun a => ν a.1))
    let vals : ℕ → G := fun n => if h : n < m then eG ⟨n, h⟩ else 1
    have hcompG : (FreeGroup.lift vals).comp emb = π0 := by
      ext a; simp [emb, π0, vals, a.2]
    change π0 w = 1
    rw [← hcompG]
    exact hG (emb w) hw_law vals
  let R := FreeGroup (Fin m) ⧸ relKer m
  have _ : Finite R := finite_relFree m
  cases nonempty_fintype R
  let πR : R →* G := QuotientGroup.lift (relKer m) π0 fun u hu => hker_le hu
  have hπR_surj : Function.Surjective πR := fun g => by
    rcases hπ0_surj g with ⟨w, rfl⟩
    exact ⟨QuotientGroup.mk w, rfl⟩
  let NonOne := {x : R // x ≠ 1}
  have hsep : ∀ x : NonOne, ∃ (i : GenIdx) (ψ : R →* GenGrp i), ψ x.1 ≠ 1 := fun x => by
    rcases QuotientGroup.mk'_surjective (relKer m) x.1 with ⟨w, hw⟩
    have hwn : w ∉ relKer m := fun hm => x.2 (hw ▸ (QuotientGroup.eq_one_iff w).mpr hm)
    simp only [relKer, Subgroup.mem_iInf, MonoidHom.mem_ker] at hwn
    by_contra hno
    apply hwn; intro i φ
    let ψ : R →* GenGrp i := QuotientGroup.lift (relKer m) φ
      fun u hu => by
        simp only [relKer, Subgroup.mem_iInf, MonoidHom.mem_ker] at hu
        exact hu i φ
    by_contra hne
    exact hno ⟨i, ψ, by rwa [← hw]⟩
  let M := Fintype.card NonOne
  let enumN : Fin M ≃ NonOne := (Fintype.equivFin NonOne).symm
  let idx : Fin M → GenIdx := fun a => Classical.choose (hsep (enumN a))
  let ψa : ∀ a : Fin M, R →* GenGrp (idx a) := fun a =>
    Classical.choose (Classical.choose_spec (hsep (enumN a)))
  let iota : R →* ∀ a : Fin M, GenGrp (idx a) := MonoidHom.pi ψa
  have hiota_inj : Function.Injective iota := fun x1 x2 h => by
    by_contra hne
    have hne1 : x1⁻¹ * x2 ≠ 1 := fun h1 => hne (inv_mul_eq_one.mp h1)
    let a := enumN.symm ⟨x1⁻¹ * x2, hne1⟩
    have ha : ψa a (enumN a).1 ≠ 1 := Classical.choose_spec (Classical.choose_spec (hsep (enumN a)))
    rw [enumN.apply_symm_apply] at ha
    apply ha
    change iota (x1⁻¹ * x2) a = 1
    rw [map_mul, map_inv, h, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel]
  let eW : R ≃* iota.range := MulEquiv.ofBijective iota.rangeRestrict
    ⟨fun x1 x2 h => hiota_inj (congr_arg Subtype.val h), iota.rangeRestrict_surjective⟩
  refine ⟨M, idx, iota.range, πR.comp eW.symm.toMonoidHom, hπR_surj.comp eW.symm.surjective⟩

private lemma kovacs_neumann_lower_bound {n : ℕ} (t : ℕ)
    (hsize : ∀ U : RepSet (schedR t), Fintype.card (Kt t U) ≤ n)
    {G : Type} [Group G] [Finite G] (hU : UniversalUpTo theLaws n G) :
    2 ^ Fintype.card (RepSet (schedR t)) ≤ Nat.card G := by
  classical
  rcases finite_birkhoff hU.1 with ⟨M, idx, W, π, hπ_surj⟩
  let K : Subgroup W := π.ker
  -- Normal chain `D j = {w ∈ W | ∀ a < j, w a = 1}` and `E j = D j ⊔ K`
  let D : ℕ → Subgroup W := fun j =>
    { carrier := {w | ∀ a : Fin M, a.1 < j → w.1 a = 1}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {u v} hu hv a ha => by
        change u.1 a * v.1 a = 1; rw [hu a ha, hv a ha, mul_one]
      inv_mem' := fun {u} hu a ha => by
        change (u.1 a)⁻¹ = 1; rw [hu a ha, inv_one] }
  have hD_norm : ∀ j, (D j).Normal := fun j =>
    ⟨fun u hu g a ha => by
      change g.1 a * u.1 a * (g.1 a)⁻¹ = 1; rw [hu a ha, mul_one, mul_inv_cancel]⟩
  let E : ℕ → Subgroup W := fun j =>
    { carrier := {w | ∃ d ∈ D j, ∃ k ∈ K, w = d * k}
      one_mem' := ⟨1, (D j).one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨d1, hd1, k1, hk1, rfl⟩ ⟨d2, hd2, k2, hk2, rfl⟩
        refine ⟨d1 * (k1 * d2 * k1⁻¹), (D j).mul_mem hd1 ((hD_norm j).conj_mem d2 hd2 k1),
          k1 * k2, K.mul_mem hk1 hk2, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨d, hd, k, hk, rfl⟩
        have hconj : k⁻¹ * d⁻¹ * k ∈ D j := by
          simpa using (hD_norm j).conj_mem d⁻¹ ((D j).inv_mem hd) k⁻¹
        refine ⟨k⁻¹ * d⁻¹ * k, hconj, k⁻¹, K.inv_mem hk, ?_⟩
        group }
  have hE_anti : ∀ j, E (j + 1) ≤ E j := by
    rintro j _ ⟨d, hd, k, hk, rfl⟩
    exact ⟨d, fun a ha => hd a (Nat.lt_succ_of_lt ha), k, hk, rfl⟩
  have hE0 : E 0 = ⊤ := eq_top_iff.mpr fun w _ =>
    ⟨w, fun _ ha => absurd ha (Nat.not_lt_zero _), 1, K.one_mem, (mul_one w).symm⟩
  have hEM : E M = K := le_antisymm
    (by
      rintro _ ⟨d, hd, k, hk, rfl⟩
      have hd1 : d = 1 := Subtype.ext (funext fun a => hd a a.2)
      rw [hd1, one_mul]; exact hk)
    (fun k hk => ⟨1, (D M).one_mem, k, hk, (one_mul k).symm⟩)
  -- For each `U : RepSet (schedR t)`, isolate a coordinate `coord U : Fin M` with
  -- `idx (coord U) = ⟨t, U⟩` and strict containment `E (coord U + 1) < E (coord U)`
  have hisol : ∀ U : RepSet (schedR t),
      ∃ a : Fin M, idx a = ⟨t, U⟩ ∧ 2 * Nat.card (E (a.1 + 1)) ≤ Nat.card (E a.1) := by
    intro U
    have hcard_le : Nat.card (Kt t U) ≤ n := by
      rw [Nat.card_eq_fintype_card]; exact hsize U
    rcases hU.2 (Kt t U) (satisfies_genGrp ⟨t, U⟩) hcard_le with ⟨φ, hφ_inj⟩
    let Htilde : Subgroup W := φ.range.comap π
    let Ntilde : Subgroup W := ((baseSub t U).map φ).comap π
    let inK : ℕ → Prop := fun j => ∀ w, w ∈ D j → w ∈ Ntilde → w ∈ K
    have hinK_M : inK M := fun w hw _ => by
      have hw1 : w = 1 := Subtype.ext (funext fun a => hw a a.2)
      rw [hw1]; exact K.one_mem
    have hninK_0 : ¬ inK 0 := by
      intro h0
      rcases a5_nonabelian with ⟨x0, _, hx0a⟩
      have hx0 : x0 ≠ 1 := fun h => hx0a (by rw [h, one_mul, mul_one])
      let b0 : Kt t U := baseEmb t U (fun _ => x0)
      have hb0_ne : b0 ≠ 1 := fun h => hx0 (congr_fun (congr_arg Kt.base h) ((0, 0), 1))
      rcases hπ_surj (φ b0) with ⟨w, hw⟩
      have hwK : w ∈ K := h0 w (fun _ ha => absurd ha (Nat.not_lt_zero _))
        ⟨b0, show b0.top = 1 from rfl, hw.symm⟩
      have hφ1 : φ b0 = 1 := hw.symm.trans hwK
      exact hb0_ne (hφ_inj (hφ1.trans φ.map_one.symm))
    have hex_inK : ∃ j, inK j := ⟨M, hinK_M⟩
    let j0 := Nat.find hex_inK
    have hj0_spec : inK j0 := Nat.find_spec hex_inK
    have hj0_pos : 0 < j0 := Nat.pos_of_ne_zero fun h => hninK_0 (h ▸ hj0_spec)
    have hj0_le : j0 ≤ M := Nat.find_min' hex_inK hinK_M
    let a : Fin M := ⟨j0 - 1, by omega⟩
    have ha_val : a.1 = j0 - 1 := rfl
    have ha1_inK : inK (a.1 + 1) := by
      have : a.1 + 1 = j0 := by rw [ha_val]; omega
      rwa [this]
    have ha_ninK : ¬ inK a.1 := Nat.find_min hex_inK (by rw [ha_val]; omega)
    -- `A = D a.1 ⊓ Ntilde` projects under `φ⁻¹ ∘ π` to a nontrivial normal subgroup of
    -- `Kt t U` contained in `baseSub t U`, hence ALL of `baseSub t U`!
    let φInv : Htilde →* Kt t U :=
      { toFun := fun h => Classical.choose h.2
        map_one' := hφ_inj ((Classical.choose_spec (Htilde.one_mem)).trans
          (π.map_one.trans φ.map_one.symm))
        map_mul' := fun h1 h2 => hφ_inj <| by
          have hs1 : φ (Classical.choose h1.2) = π h1.1 := Classical.choose_spec h1.2
          have hs2 : φ (Classical.choose h2.2) = π h2.1 := Classical.choose_spec h2.2
          have hs12 : φ (Classical.choose (h1 * h2).2) = π (h1.1 * h2.1) :=
            Classical.choose_spec (h1 * h2).2
          have hpm : π (h1 * h2).1 = π h1.1 * π h2.1 := map_mul π h1.1 h2.1
          exact (hs12.trans hpm).trans ((congr_arg₂ (· * ·) hs1.symm hs2.symm).trans
            (map_mul φ _ _).symm) }
    have hφInv_spec : ∀ h : Htilde, φ (φInv h) = π h.1 := fun h => Classical.choose_spec h.2
    have hφInv_surj : Function.Surjective φInv := fun k => by
      rcases hπ_surj (φ k) with ⟨w, hw⟩
      have hmem : w ∈ Htilde := ⟨k, hw.symm⟩
      exact ⟨⟨w, hmem⟩, hφ_inj ((hφInv_spec ⟨w, hmem⟩).trans hw)⟩
    let A : Subgroup Htilde := (D a.1 ⊓ Ntilde).subgroupOf Htilde
    have hA_norm : A.Normal := ⟨fun u ⟨huD, huN⟩ g =>
      ⟨(hD_norm a.1).conj_mem u.1 huD g.1,
       by
         rcases huN with ⟨b, hb, hbu⟩
         rcases g.2 with ⟨k, hkg⟩
         refine ⟨k * b * k⁻¹,
           ((ktTopHom t U).normal_ker).conj_mem b hb k, ?_⟩
         change φ (k * b * k⁻¹) = π (g.1 * u.1 * g.1⁻¹)
         have hpm : π (g.1 * u.1 * g.1⁻¹) = π g.1 * π u.1 * (π g.1)⁻¹ := by
           rw [map_mul, map_mul, map_inv]
         rw [map_mul, map_mul, map_inv, hkg, hbu]
         exact hpm.symm⟩⟩
    let Msub : Subgroup (Kt t U) := A.map φInv
    have hM_norm : Msub.Normal := Subgroup.Normal.map hA_norm φInv hφInv_surj
    have hM_le : Msub ≤ baseSub t U := by
      rintro _ ⟨u, ⟨_, b, hb, hbu⟩, rfl⟩
      have : φInv u = b := hφ_inj ((hφInv_spec u).trans hbu.symm)
      rwa [this]
    have hM_ne : Msub ≠ ⊥ := fun hbot =>
      ha_ninK fun w hwD hwN => by
        have hwH : w ∈ Htilde := by rcases hwN with ⟨b, _, hb⟩; exact ⟨b, hb⟩
        have hm : φInv ⟨w, hwH⟩ ∈ Msub := ⟨⟨w, hwH⟩, ⟨hwD, hwN⟩, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hm
        change π w = 1
        rw [← hφInv_spec ⟨w, hwH⟩, hm, map_one]
    have hM_eq : Msub = baseSub t U := baseSub_minimal_normal t U Msub hM_norm hM_le hM_ne
    -- Every `h ∈ Htilde` with `h.1 a = 1` kills `Msub` by commutation, hence `φInv h = 1`!
    have hker_factor : ∀ h : Htilde, h.1.1 a = 1 → φInv h = 1 := fun h hha => by
      refine baseSub_centralizer_trivial t U (φInv h) fun b hb => ?_
      rcases hM_eq ▸ hb with ⟨u, ⟨huD, huN⟩, rfl⟩
      have hcomm : h⁻¹ * u⁻¹ * h * u ∈ A := by
        have hu' : h⁻¹ * u⁻¹ * h ∈ A := by
          have := hA_norm.conj_mem u⁻¹ (A.inv_mem ⟨huD, huN⟩) h⁻¹
          simpa using this
        exact A.mul_mem hu' ⟨huD, huN⟩
      have hcomm_D1 : (h⁻¹ * u⁻¹ * h * u).1 ∈ D (a.1 + 1) := by
        intro c hc
        by_cases hlt : c.1 < a.1
        · exact hcomm.1 c hlt
        · have hca : c = a := Fin.ext (by omega)
          subst hca
          change (h.1.1 a)⁻¹ * (u.1.1 a)⁻¹ * h.1.1 a * u.1.1 a = 1
          rw [hha]; group
      have hcomm_K : (h⁻¹ * u⁻¹ * h * u).1 ∈ K := ha1_inK _ hcomm_D1 hcomm.2
      have h1 : φInv (h⁻¹ * u⁻¹ * h * u) = 1 :=
        hφ_inj ((hφInv_spec _).trans (hcomm_K.trans φ.map_one.symm))
      simp only [map_mul, map_inv] at h1
      calc φInv h * φInv u
          = φInv u * φInv h * ((φInv h)⁻¹ * (φInv u)⁻¹ * φInv h * φInv u) := by group
        _ = φInv u * φInv h := by rw [h1, mul_one]
    -- Factor `φInv : Htilde ↠ Kt t U` through `evA : Htilde →* GenGrp (idx a)`
    let evA : Htilde →* GenGrp (idx a) :=
      (Pi.evalMonoidHom (fun c => GenGrp (idx c)) a).comp (W.subtype.comp Htilde.subtype)
    let Sa : Subgroup (Kt (idx a).1 (idx a).2) := evA.range
    have hsec : ∀ s : Sa, ∃ h : Htilde, evA h = s.1 := fun s => s.2
    let ψa : Sa →* Kt t U :=
      { toFun := fun s => φInv (Classical.choose (hsec s))
        map_one' := hker_factor _ (Classical.choose_spec (hsec 1))
        map_mul' := fun s1 s2 => by
          set h1 := Classical.choose (hsec s1)
          set h2 := Classical.choose (hsec s2)
          set h12 := Classical.choose (hsec (s1 * s2))
          have hk : ((h1 * h2)⁻¹ * h12).1.1 a = 1 := by
            change evA ((h1 * h2)⁻¹ * h12) = 1
            rw [map_mul, map_inv, map_mul, Classical.choose_spec (hsec s1),
              Classical.choose_spec (hsec s2), Classical.choose_spec (hsec (s1 * s2))]
            exact inv_mul_cancel _
          have h1 : φInv ((h1 * h2)⁻¹ * h12) = 1 := hker_factor _ hk
          rw [map_mul, map_inv, map_mul] at h1
          exact (inv_mul_eq_one.mp h1).symm }
    have hψa_surj : Function.Surjective ψa := fun k => by
      rcases hφInv_surj k with ⟨h, rfl⟩
      refine ⟨⟨evA h, h, rfl⟩, ?_⟩
      set h' := Classical.choose (hsec ⟨evA h, h, rfl⟩)
      have hk : (h⁻¹ * h').1.1 a = 1 := by
        change evA (h⁻¹ * h') = 1
        rw [map_mul, map_inv, Classical.choose_spec (hsec ⟨evA h, h, rfl⟩), inv_mul_cancel]
      have h1 : φInv (h⁻¹ * h') = 1 := hker_factor _ hk
      rw [map_mul, map_inv] at h1
      exact (inv_mul_eq_one.mp h1).symm
    have hidx : idx a = ⟨t, U⟩ := (kt_section_free Sa ψa hψa_surj).symm
    -- Strict inclusion `E (a.1 + 1) < E a.1` gives `2 * Nat.card (E (a.1 + 1)) ≤ Nat.card (E a.1)`
    have hnot_le : ¬ E a.1 ≤ E (a.1 + 1) := fun hle =>
      ha_ninK fun w hwD hwN => by
        have hwE : w ∈ E a.1 := ⟨w, hwD, 1, K.one_mem, (mul_one w).symm⟩
        rcases hle hwE with ⟨d, hd, k, hk, hwdk⟩
        have hd_eq : d = w * k⁻¹ := by rw [hwdk]; group
        have hkN : k⁻¹ ∈ Ntilde := by
          refine ⟨1, (baseSub t U).one_mem, ?_⟩
          change φ 1 = π k⁻¹
          have hk1 : π k = 1 := hk
          rw [map_inv, hk1, inv_one, map_one]
        have hdN : d ∈ Ntilde := hd_eq ▸ Ntilde.mul_mem hwN hkN
        have hdK : d ∈ K := ha1_inK d hd hdN
        exact hwdk ▸ K.mul_mem hdK hk
    let subE : Subgroup (E a.1) := (E (a.1 + 1)).subgroupOf (E a.1)
    have hsubE_card : Nat.card subE = Nat.card (E (a.1 + 1)) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hE_anti a.1 y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hlag := Subgroup.card_mul_index subE
    have hidx_ge2 : 2 ≤ subE.index := by
      have hne0 : subE.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hne1 : subE.index ≠ 1 := fun h1 => by
        have htop : subE = ⊤ := Subgroup.index_eq_one.mp h1
        exact hnot_le fun w hw => show (⟨w, hw⟩ : E a.1) ∈ subE from htop ▸ Subgroup.mem_top _
      omega
    refine ⟨a, hidx, ?_⟩
    rw [← hlag, ← hsubE_card, mul_comm]
    exact Nat.mul_le_mul_left _ hidx_ge2
  let coord : RepSet (schedR t) → Fin M := fun U => Classical.choose (hisol U)
  have hcoord_inj : Function.Injective coord := fun U1 U2 h => by
    have h1 : idx (coord U1) = ⟨t, U1⟩ := (Classical.choose_spec (hisol U1)).1
    have h2 : idx (coord U2) = ⟨t, U2⟩ := (Classical.choose_spec (hisol U2)).1
    have heq : (⟨t, U1⟩ : GenIdx) = ⟨t, U2⟩ := h1.symm.trans ((congr_arg idx h).trans h2)
    exact eq_of_heq (Sigma.mk.inj heq).2
  have hcoord_dbl : ∀ U : RepSet (schedR t),
      2 * Nat.card (E ((coord U).1 + 1)) ≤ Nat.card (E (coord U).1) :=
    fun U => (Classical.choose_spec (hisol U)).2
  let hit : Finset (Fin M) := Finset.univ.image coord
  have hhit_card : hit.card = Fintype.card (RepSet (schedR t)) := by
    rw [Finset.card_image_of_injective _ hcoord_inj, Finset.card_univ]
  have hchain : ∀ j : ℕ, j ≤ M →
      2 ^ (hit.filter (fun a => a.1 < j)).card * Nat.card (E j) ≤ Nat.card (E 0) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih' := ih (by omega)
      let a : Fin M := ⟨j, hj⟩
      by_cases ha : a ∈ hit
      · have hfilt : hit.filter (fun c => c.1 < j + 1) =
            insert a (hit.filter (fun c => c.1 < j)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hc, hlt⟩ => ?_, ?_⟩
          · by_cases hcj : c.1 = j
            · exact Or.inl (Fin.ext hcj)
            · exact Or.inr ⟨hc, by omega⟩
          · rintro (rfl | ⟨hc, hlt⟩)
            · exact ⟨ha, by change j < j + 1; omega⟩
            · exact ⟨hc, by omega⟩
        have han : a ∉ hit.filter (fun c => c.1 < j) := fun h =>
          lt_irrefl j (Finset.mem_filter.mp h).2
        rcases Finset.mem_image.mp ha with ⟨U, _, hUa⟩
        have hdbl : 2 * Nat.card (E (j + 1)) ≤ Nat.card (E j) := by
          have := hcoord_dbl U; rwa [hUa] at this
        rw [hfilt, Finset.card_insert_of_notMem han, pow_succ, mul_assoc]
        exact le_trans (Nat.mul_le_mul_left _ hdbl) ih'
      · have hfilt : hit.filter (fun c => c.1 < j + 1) = hit.filter (fun c => c.1 < j) := by
          ext c
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hc, hlt⟩ => ⟨hc, ?_⟩, fun ⟨hc, hlt⟩ => ⟨hc, by omega⟩⟩
          by_cases hcj : c.1 = j
          · have hca : c = a := Fin.ext hcj
            exact absurd (hca ▸ hc) ha
          · omega
        have hmonoE : Nat.card (E (j + 1)) ≤ Nat.card (E j) :=
          Nat.card_le_card_of_injective (fun x : E (j + 1) => (⟨x.1, hE_anti j x.2⟩ : E j))
            (fun x1 x2 h => Subtype.ext (congr_arg (fun z : E j => z.1) h))
        rw [hfilt]
        exact le_trans (Nat.mul_le_mul_left _ hmonoE) ih'
  have hM := hchain M le_rfl
  have hall_hit : hit.filter (fun a => a.1 < M) = hit := by
    ext a; exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, a.2⟩⟩
  rw [hall_hit, hhit_card, hEM, hE0] at hM
  have hW_top : Nat.card (⊤ : Subgroup W) = Nat.card W :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hlagK : Nat.card K * K.index = Nat.card W := Subgroup.card_mul_index K
  have hidxG : K.index = Nat.card G := by
    rw [Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv]
  rw [hW_top, ← hlagK, hidxG, mul_comm (Nat.card K)] at hM
  have hK_pos : 0 < Nat.card K := Nat.card_pos
  exact Nat.le_of_mul_le_mul_right hM hK_pos

/-! ### Section 5: Existence of least universal sizes, asymptotic bounds, and main theorems -/

/-- For every set of group laws `laws` and every size bound `n`, there is a least cardinality
of a finite group in the variety of `laws` that embeds all finite groups in the variety of
cardinality at most `n`. -/
theorem exists_least_admissibleSize (laws : Set (FreeGroup ℕ)) (n : ℕ) :
    ∃ k, IsLeast (admissibleSizes laws n) k := by
  classical
  let Table := Σ s : Fin (n + 1), Fin s.1 → Fin s.1 → Fin s.1
  let isModel : Table → Prop := fun T =>
    ∃ grp : Group (Fin T.1.1),
      (∀ x y : Fin T.1.1, grp.mul x y = T.2 x y) ∧ @Satisfies laws (Fin T.1.1) grp
  let Model := {T : Table // isModel T}
  let mGrp : ∀ M : Model, Group (Fin M.1.1.1) := fun M => Classical.choose M.2
  let mSpec : ∀ M : Model,
      (∀ x y, (mGrp M).mul x y = M.1.2 x y) ∧ @Satisfies laws (Fin M.1.1.1) (mGrp M) :=
    fun M => Classical.choose_spec M.2
  let U : Type := ∀ M : Model, Fin M.1.1.1
  let uGrp : Group U := @Pi.group Model (fun M => Fin M.1.1.1) mGrp
  have hU_fin : Finite U := @Pi.finite Model (fun M => Fin M.1.1.1)
    Subtype.finite (fun _ => inferInstance)
  have hU_sat : @Satisfies laws U uGrp := by
    intro w hw vals
    funext M
    have hev : ∀ u : FreeGroup ℕ,
        @FreeGroup.lift ℕ U uGrp vals u M =
          @FreeGroup.lift ℕ (Fin M.1.1.1) (mGrp M) (fun k => vals k M) u := fun u => by
      let evM : @MonoidHom U (Fin M.1.1.1) uGrp.toMulOneClass.toMulOne
          (mGrp M).toMulOneClass.toMulOne :=
        @MonoidHom.mk U (Fin M.1.1.1) uGrp.toMulOneClass.toMulOne
          (mGrp M).toMulOneClass.toMulOne
          (@OneHom.mk U (Fin M.1.1.1) uGrp.toOne (mGrp M).toOne (fun f => f M) rfl)
          (fun _ _ => rfl)
      let lhs := @MonoidHom.comp (FreeGroup ℕ) U (Fin M.1.1.1) _ uGrp.toMulOneClass.toMulOne
        (mGrp M).toMulOneClass.toMulOne evM (@FreeGroup.lift ℕ U uGrp vals)
      let rhs := @FreeGroup.lift ℕ (Fin M.1.1.1) (mGrp M) (fun k => vals k M)
      have hcomp : lhs = rhs :=
        @FreeGroup.ext_hom ℕ (Fin M.1.1.1) (mGrp M).toMonoid lhs rhs fun _ => rfl
      exact @DFunLike.congr_fun _ _ _ _ lhs rhs hcomp u
    exact (hev w).trans ((mSpec M).2 w hw _)
  have hU_univ : @UniversalUpTo laws n U uGrp := by
    refine ⟨hU_sat, fun H hH hHfin hHsat hHcard => ?_⟩
    let c := Nat.card H
    have hcle : c ≤ n := hHcard
    let e : H ≃ Fin c := Finite.equivFinOfCardEq rfl
    let grpFin : Group (Fin c) := e.symm.group
    have hmul_e : ∀ x y : H, grpFin.mul (e x) (e y) = e (x * y) := fun x y => by
      change e (e.symm (e x) * e.symm (e y)) = e (x * y)
      rw [e.symm_apply_apply, e.symm_apply_apply]
    have hFin_sat : @Satisfies laws (Fin c) grpFin := by
      intro w hw vals
      let h1 : @MonoidHom H (Fin c) hH.toMulOneClass.toMulOne grpFin.toMulOneClass.toMulOne :=
        @MonoidHom.mk H (Fin c) hH.toMulOneClass.toMulOne grpFin.toMulOneClass.toMulOne
          (@OneHom.mk H (Fin c) hH.toOne grpFin.toOne e rfl)
          (fun x y => (hmul_e x y).symm)
      let lhs := @MonoidHom.comp (FreeGroup ℕ) H (Fin c) _ hH.toMulOneClass.toMulOne
        grpFin.toMulOneClass.toMulOne h1 (FreeGroup.lift (fun k => e.symm (vals k)))
      let rhs := @FreeGroup.lift ℕ (Fin c) grpFin vals
      have hcomp : lhs = rhs :=
        @FreeGroup.ext_hom ℕ (Fin c) grpFin.toMonoid lhs rhs
          fun k => by
            have hL : lhs (FreeGroup.of k) = e (e.symm (vals k)) :=
              congr_arg e (@FreeGroup.lift_apply_of ℕ H hH (fun j => e.symm (vals j)) k)
            have hR : rhs (FreeGroup.of k) = vals k :=
              @FreeGroup.lift_apply_of ℕ (Fin c) grpFin vals k
            exact hL.trans ((e.apply_symm_apply (vals k)).trans hR.symm)
      have hev : h1 (FreeGroup.lift (fun k => e.symm (vals k)) w) = rhs w :=
        @DFunLike.congr_fun _ _ _ _ lhs rhs hcomp w
      rw [hHsat w hw _, show h1 1 = grpFin.one from rfl] at hev
      exact hev.symm
    let T0 : Table := ⟨⟨c, Nat.lt_succ_of_le hcle⟩, grpFin.mul⟩
    let M0 : Model := ⟨T0, grpFin, fun _ _ => rfl, hFin_sat⟩
    have hm0_mul : ∀ x y : H, (mGrp M0).mul (e x) (e y) = e (x * y) :=
      fun x y => ((mSpec M0).1 (e x) (e y)).trans (hmul_e x y)
    have hm0_one : e 1 = (mGrp M0).one := by
      let g0 := mGrp M0
      have h11 : g0.mul (e 1) (e 1) = g0.mul (e 1) g0.one := by
        rw [hm0_mul 1 1, mul_one]
        exact (@mul_one (Fin M0.1.1.1) g0.toMulOneClass (e 1)).symm
      have hinv := congr_arg (g0.mul (g0.inv (e 1))) h11
      have hL : g0.mul (g0.inv (e 1)) (g0.mul (e 1) (e 1)) = e 1 :=
        (@mul_assoc (Fin M0.1.1.1) g0.toSemigroup (g0.inv (e 1)) (e 1) (e 1)).symm.trans
          ((congr_arg (fun z => g0.mul z (e 1))
            (@inv_mul_cancel (Fin M0.1.1.1) g0 (e 1))).trans
            (@one_mul (Fin M0.1.1.1) g0.toMulOneClass (e 1)))
      have hR : g0.mul (g0.inv (e 1)) (g0.mul (e 1) g0.one) = g0.one :=
        (@mul_assoc (Fin M0.1.1.1) g0.toSemigroup (g0.inv (e 1)) (e 1) g0.one).symm.trans
          ((congr_arg (fun z => g0.mul z g0.one)
            (@inv_mul_cancel (Fin M0.1.1.1) g0 (e 1))).trans
            (@one_mul (Fin M0.1.1.1) g0.toMulOneClass g0.one))
      exact hL.symm.trans (hinv.trans hR)
    let emb : @MonoidHom H U hH.toMulOneClass.toMulOne uGrp.toMulOneClass.toMulOne :=
      @MonoidHom.mk H U hH.toMulOneClass.toMulOne uGrp.toMulOneClass.toMulOne
        (@OneHom.mk H U hH.toOne uGrp.toOne
          (fun x M => if hM : M = M0 then hM ▸ e x else (mGrp M).one)
          (funext fun M => by
            split_ifs with hM
            · subst hM; exact hm0_one
            · rfl))
        (fun x y => funext fun M => by
          change (if hM : M = M0 then hM ▸ e (x * y) else (mGrp M).one) =
            (mGrp M).mul (if hM : M = M0 then hM ▸ e x else (mGrp M).one)
              (if hM : M = M0 then hM ▸ e y else (mGrp M).one)
          split_ifs with hM
          · subst hM; exact (hm0_mul x y).symm
          · exact (@one_mul _ (mGrp M).toMulOneClass _).symm)
    refine ⟨emb, fun x y hxy => e.injective ?_⟩
    have := congr_fun hxy M0
    simpa [emb] using this
  have hne : ∃ k, k ∈ admissibleSizes laws n :=
    ⟨Nat.card U, U, uGrp, hU_fin, rfl, hU_univ⟩
  exact ⟨Nat.find hne, Nat.find_spec hne, fun k hk => Nat.find_min' hne hk⟩

private def threshN (t : ℕ) : ℕ := 2 ^ (5 ^ (3 * schedR t / 2))

private lemma threshN_strictMono : StrictMono threshN := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  unfold threshN
  refine Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) ?_)
  have h := schedR_ge_16 t
  change 3 * schedR t / 2 < 3 * ((5 * schedR t) / 4) / 2
  omega

private lemma card_kt_le_threshN (t : ℕ) (U : RepSet (schedR t)) :
    Fintype.card (Kt t U) ≤ threshN t := by
  let r := schedR t
  have hr : 2 ^ 240 ≤ r := schedR_ge_init t
  have hr100 : 1000 ≤ r := le_trans (by norm_num) hr
  have htag : Fintype.card (TagGroup t) ≤ 2 ^ (r / 128) := card_tagGroup_le t
  have hlam : Fintype.card (LambdaT t) ≤ 5 ^ (r + 1) * 2 ^ (r / 128) := by
    rw [Fintype.card_prod, card_omegaR]
    exact Nat.mul_le_mul_left _ htag
  have hbase : Fintype.card (BaseT t) ≤ 2 ^ (30 * 2 ^ (r / 128) * 5 ^ r) := by
    have hcf : Fintype.card (BaseT t) = (Fintype.card A5) ^ Fintype.card (LambdaT t) := by
      classical convert Fintype.card_fun
    rw [hcf, card_a5]
    calc 60 ^ Fintype.card (LambdaT t)
        ≤ (2 ^ 6) ^ (5 ^ (r + 1) * 2 ^ (r / 128)) :=
          le_trans (Nat.pow_le_pow_left (by norm_num) _)
            (Nat.pow_le_pow_right (by norm_num) hlam)
      _ = 2 ^ (30 * 2 ^ (r / 128) * 5 ^ r) := by
          rw [← pow_mul, pow_succ]; congr 1; ring
  have hpr : Fintype.card (Pr U.1) ≤ 2 ^ (3 * 5 ^ r + 3 * r) := by
    calc Fintype.card (Pr U.1) ≤ 5 ^ (5 ^ r + r) := card_pr_le U.1
      _ ≤ (2 ^ 3) ^ (5 ^ r + r) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (3 * 5 ^ r + 3 * r) := by rw [← pow_mul]; congr 1; ring
  have hr_le_5r : r ≤ 5 ^ r := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 5))
  have htop : Fintype.card (TopT t U) ≤ 2 ^ (4 * 2 ^ (r / 128) * 5 ^ r) := by
    rw [Fintype.card_prod]
    calc Fintype.card (Pr U.1) * Fintype.card (TagGroup t)
        ≤ 2 ^ (3 * 5 ^ r + 3 * r) * 2 ^ (r / 128) := Nat.mul_le_mul hpr htag
      _ = 2 ^ (3 * 5 ^ r + 3 * r + r / 128) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (4 * 2 ^ (r / 128) * 5 ^ r) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : 1 ≤ 2 ^ (r / 128) := Nat.one_le_two_pow
          have h2 : 4 * r ≤ 5 ^ r := by
            have haux : ∀ k : ℕ, 2 ≤ k → 4 * k ≤ 5 ^ k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ k hk ih => rw [pow_succ']; omega
            exact haux r (by omega)
          have h3 : 3 * 5 ^ r + 3 * r + r / 128 ≤ 4 * 5 ^ r := by omega
          have h4 : 4 * 5 ^ r ≤ 4 * 2 ^ (r / 128) * 5 ^ r := by nlinarith
          exact le_trans h3 h4
  rw [Fintype.card_congr (ktEquiv t U), Fintype.card_prod]
  unfold threshN
  calc Fintype.card (BaseT t) * Fintype.card (TopT t U)
      ≤ 2 ^ (30 * 2 ^ (r / 128) * 5 ^ r) * 2 ^ (4 * 2 ^ (r / 128) * 5 ^ r) :=
        Nat.mul_le_mul hbase htop
    _ = 2 ^ (34 * 2 ^ (r / 128) * 5 ^ r) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (5 ^ (3 * r / 2)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h34 : 34 * 2 ^ (r / 128) ≤ 5 ^ (r / 2) := by
          calc 34 * 2 ^ (r / 128) ≤ 2 ^ 6 * 2 ^ (r / 128) :=
                Nat.mul_le_mul_right _ (by norm_num)
            _ = 2 ^ (6 + r / 128) := (pow_add _ _ _).symm
            _ ≤ 2 ^ (r / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ 5 ^ (r / 2) := Nat.pow_le_pow_left (by norm_num) _
        calc 34 * 2 ^ (r / 128) * 5 ^ r
            ≤ 5 ^ (r / 2) * 5 ^ r := Nat.mul_le_mul_right _ h34
          _ = 5 ^ (r / 2 + r) := (pow_add _ _ _).symm
          _ ≤ 5 ^ (3 * r / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma threshN_succ_cube_le_repSet (t : ℕ) :
    threshN (t + 1) ^ 3 ≤ Fintype.card (RepSet (schedR t)) := by
  set r := schedR t
  have hr : 2 ^ 240 ≤ r := schedR_ge_init t
  have hr200 : 200 ≤ r := le_trans (by norm_num) hr
  have hrep := card_repSet_ge (r := r) (by omega)
  -- Step 1: `5 ^ (19 * r / 10) ≤ optT r * (optD r - optT r) - (r ^ 2 + 5 ^ r)`
  have hexp_ge : 5 ^ (19 * r / 10) ≤ optT r * (optD r - optT r) - (r ^ 2 + 5 ^ r) := by
    have hd_spec : 5 ^ r ≤ (4 * r + 1) * optD r := (optK_spec r).2
    have hpoly : ∀ m : ℕ, 20 ≤ m → 18 * (40 * m + 41) ^ 2 ≤ 5 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (40 * (m + 1) + 41) ^ 2 ≤ 5 * (40 * m + 41) ^ 2 := by nlinarith
        calc 18 * (40 * (m + 1) + 41) ^ 2
            ≤ 18 * (5 * (40 * m + 41) ^ 2) := Nat.mul_le_mul_left 18 hstep
          _ = 5 * (18 * (40 * m + 41) ^ 2) := by ring
          _ ≤ 5 * 5 ^ m := Nat.mul_le_mul_left 5 ih
          _ = 5 ^ (m + 1) := (pow_succ' 5 m).symm
    have h5_r10 : 18 * (4 * r + 1) ^ 2 ≤ 5 ^ (r / 10) := by
      refine le_trans ?_ (hpoly (r / 10) (by omega))
      have : 4 * r + 1 ≤ 40 * (r / 10) + 41 := by omega
      exact Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left this 2)
    have hd_ge2 : 2 ≤ optD r := by
      by_contra hlt
      have hd1 : optD r ≤ 1 := by omega
      have h1 : 5 ^ r ≤ 4 * r + 1 := le_trans hd_spec (by nlinarith)
      have h2 : 18 * (4 * r + 1) ^ 2 ≤ 5 ^ r :=
        le_trans h5_r10 (Nat.pow_le_pow_right (by norm_num) (by omega))
      nlinarith
    have h3t : optD r ≤ 3 * optT r := by unfold optT; omega
    have hsubt : optT r ≤ optD r - optT r := by unfold optT; omega
    have h9 : optD r ^ 2 ≤ 9 * (optT r * (optD r - optT r)) := by
      calc optD r ^ 2 ≤ (3 * optT r) ^ 2 := Nat.pow_le_pow_left h3t 2
        _ = 9 * (optT r * optT r) := by ring
        _ ≤ 9 * (optT r * (optD r - optT r)) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left _ hsubt)
    have hprod2 : 2 * 5 ^ (19 * r / 10) ≤ optT r * (optD r - optT r) := by
      have hpos : 0 < 9 * (4 * r + 1) ^ 2 := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc 9 * (4 * r + 1) ^ 2 * (2 * 5 ^ (19 * r / 10))
          = (18 * (4 * r + 1) ^ 2) * 5 ^ (19 * r / 10) := by ring
        _ ≤ 5 ^ (r / 10) * 5 ^ (19 * r / 10) := Nat.mul_le_mul_right _ h5_r10
        _ = 5 ^ (r / 10 + 19 * r / 10) := (pow_add _ _ _).symm
        _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (5 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ ((4 * r + 1) * optD r) ^ 2 := Nat.pow_le_pow_left hd_spec 2
        _ = (4 * r + 1) ^ 2 * optD r ^ 2 := by ring
        _ ≤ (4 * r + 1) ^ 2 * (9 * (optT r * (optD r - optT r))) :=
            Nat.mul_le_mul_left _ h9
        _ = 9 * (4 * r + 1) ^ 2 * (optT r * (optD r - optT r)) := by ring
    have herr : r ^ 2 + 5 ^ r ≤ 5 ^ (19 * r / 10) := by
      have hr2 : r ^ 2 ≤ 5 ^ r := by
        have haux : ∀ k : ℕ, 2 ≤ k → k ^ 2 ≤ 5 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hstep : (k + 1) ^ 2 ≤ 5 * k ^ 2 := by nlinarith
            calc (k + 1) ^ 2 ≤ 5 * k ^ 2 := hstep
              _ ≤ 5 * 5 ^ k := Nat.mul_le_mul_left 5 ih
              _ = 5 ^ (k + 1) := (pow_succ' 5 k).symm
        exact haux r (by omega)
      calc r ^ 2 + 5 ^ r ≤ 5 * 5 ^ r := by omega
        _ = 5 ^ (r + 1) := (pow_succ' 5 r).symm
        _ ≤ 5 ^ (19 * r / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Step 2: `3 * 5 ^ (3 * schedR (t + 1) / 2) ≤ 5 ^ (19 * r / 10)`
  have hnext : 3 * 5 ^ (3 * schedR (t + 1) / 2) ≤ 5 ^ (19 * r / 10) := by
    have hidx : 3 * schedR (t + 1) / 2 + 1 ≤ 19 * r / 10 := by
      change 3 * ((5 * r) / 4) / 2 + 1 ≤ 19 * r / 10
      omega
    calc 3 * 5 ^ (3 * schedR (t + 1) / 2)
        ≤ 5 * 5 ^ (3 * schedR (t + 1) / 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 5 ^ (3 * schedR (t + 1) / 2 + 1) := (pow_succ' _ _).symm
      _ ≤ 5 ^ (19 * r / 10) := Nat.pow_le_pow_right (by norm_num) hidx
  unfold threshN
  calc (2 ^ (5 ^ (3 * schedR (t + 1) / 2))) ^ 3
      = 2 ^ (3 * 5 ^ (3 * schedR (t + 1) / 2)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (5 ^ (19 * r / 10)) := Nat.pow_le_pow_right (by norm_num) hnext
    _ ≤ 5 ^ (5 ^ (19 * r / 10)) := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 5 ^ (optT r * (optD r - optT r) - (r ^ 2 + 5 ^ r)) :=
        Nat.pow_le_pow_right (by norm_num) hexp_ge
    _ ≤ Fintype.card (RepSet r) := hrep

private lemma factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (le_of_lt n.lt_two_pow_self) n
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]

/-- There exists a group variety of bounded exponent dividing `36000` whose least finite
`n`-universal group size `f(n)` satisfies `2 ^ (n ^ 3) <= f(n)` for all sufficiently large `n`
and `(n! : Real) ^ d / (f(n) : Real) -> 0` as `n -> infty` for every `d : Nat`. -/
theorem exists_bounded_exponent_variety_superexponential :
    ∃ (laws : Set (FreeGroup ℕ)) (f : ℕ → ℕ),
      FreeGroup.of 0 ^ 36000 ∈ laws ∧
      (∀ n, IsLeast (admissibleSizes laws n) (f n)) ∧
      (∀ᶠ n in atTop, 2 ^ (n ^ 3) ≤ f n) ∧
      ∀ d : ℕ, Tendsto (fun n => (n.factorial : ℝ) ^ d / (f n : ℝ)) atTop (nhds 0) := by
  let f : ℕ → ℕ := fun n => Classical.choose (exists_least_admissibleSize theLaws n)
  have hf : ∀ n, IsLeast (admissibleSizes theLaws n) (f n) :=
    fun n => Classical.choose_spec (exists_least_admissibleSize theLaws n)
  have hcube : ∀ n : ℕ, threshN 0 ≤ n → 2 ^ (n ^ 3) ≤ f n := by
    intro n hn
    have hex_gt : ∃ s : ℕ, n < threshN s :=
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (threshN_strictMono.id_le (n + 1))⟩
    let s0 := Nat.find hex_gt
    have hs0_gt : n < threshN s0 := Nat.find_spec hex_gt
    have hs0_pos : 0 < s0 := Nat.pos_of_ne_zero fun h => not_lt_of_ge hn (h ▸ hs0_gt)
    let t := s0 - 1
    have hst : t + 1 = s0 := by omega
    have ht_le : threshN t ≤ n := not_lt.mp (Nat.find_min hex_gt (by omega))
    have ht_gt : n < threshN (t + 1) := hst.symm ▸ hs0_gt
    rcases (hf n).1 with ⟨G, grp, hGfin, hGcard, hGuniv⟩
    have hlb : 2 ^ Fintype.card (RepSet (schedR t)) ≤ f n := by
      rw [← hGcard]
      exact @kovacs_neumann_lower_bound n t
        (fun U => le_trans (card_kt_le_threshN t U) ht_le) G grp hGfin hGuniv
    have hn3 : n ^ 3 ≤ Fintype.card (RepSet (schedR t)) :=
      le_trans (Nat.pow_le_pow_left (le_of_lt ht_gt) 3) (threshN_succ_cube_le_repSet t)
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hn3) hlb
  have hev : ∀ᶠ n in atTop, 2 ^ (n ^ 3) ≤ f n :=
    eventually_atTop.mpr ⟨threshN 0, hcube⟩
  refine ⟨theLaws, f, exp_36000_mem_theLaws, hf, hev, fun d => ?_⟩
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun n => by positivity) ?_
  refine eventually_atTop.mpr ⟨max (threshN 0) (d + 2), fun n hn => ?_⟩
  have hn0 : threshN 0 ≤ n := le_trans (le_max_left _ _) hn
  have hnd : d + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnat : n.factorial ^ d * n ≤ f n := by
    calc n.factorial ^ d * n
        ≤ n.factorial ^ d * n.factorial := Nat.mul_le_mul_left _ (Nat.self_le_factorial n)
      _ = n.factorial ^ (d + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ (n ^ 2)) ^ (d + 1) := Nat.pow_le_pow_left (factorial_le_two_pow_sq n) (d + 1)
      _ = 2 ^ (n ^ 2 * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (n ^ 2 * n) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      _ = 2 ^ (n ^ 3) := by rw [← pow_succ]
      _ ≤ f n := hcube n hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (f n : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by positivity : 0 < 2 ^ (n ^ 3)) (hcube n hn0))
  rw [div_le_div_iff₀ hf_pos hn_pos, one_mul]
  exact_mod_cast hnat

/-- Affirmative answer to MathOverflow 512565 (Noah Schweber, June 2026): there exists a
variety of groups whose least finite `n`-universal group size `f(n)` satisfies
`n! / f(n) -> 0` as `n -> infty`. -/
theorem mathoverflow_512565 :
    ∃ (laws : Set (FreeGroup ℕ)) (f : ℕ → ℕ),
      (∀ n, IsLeast (admissibleSizes laws n) (f n)) ∧
      Tendsto (fun n => (n.factorial : ℝ) / (f n : ℝ)) atTop (nhds 0) := by
  rcases exists_bounded_exponent_variety_superexponential with ⟨laws, f, _, hf, _, hlim⟩
  refine ⟨laws, f, hf, ?_⟩
  simpa only [pow_one] using hlim 1

end Mathoverflow512565

theorem OMA.solution : type_of% @OMA.S_mo_512565.main :=
  Mathoverflow512565.mathoverflow_512565
