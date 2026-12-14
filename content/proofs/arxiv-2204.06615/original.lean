import OMAStatements.S_arxiv_2204_06615
import Mathlib

/-!
# Polarised random k-SAT
Credit: @yamelton

The polarised model and both conjectures are from Larsson Danielsson
and Markström, arXiv:2204.06615, Section 1.4 and Conjectures 4 and 5.
For the classical threshold theorem see also G. Carenini, ECCC TR26-229.

The classical threshold and the finite averaging lemmas in OAI.FixedClauseThreshold
come from OpenAI's Lean proof in lean/OAI/Probability/RandomSAT at
https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/RandomSAT
(Apache License 2.0, reproduced at the end of the file).
The modules are combined, classical decidability is opened with a scoped command,
and the proof is adapted to the pinned Mathlib version.
-/

-- OpenAI, RandomSAT/Model.lean
namespace OAI

/-!
Proper clauses choose distinct variables with independent fair signs. Formulas are
independent clause draws with replacement, and their satisfiability probability is
the literal finite cardinality ratio. The empty formula is satisfiable. When
there are fewer variables than literals, nonempty formula lengths have probability
zero by the convention that division by zero is zero.
The threshold assertion concerns fixed clause size and fixed density only, with
no assertion at the critical density.
-/

namespace FixedClauseThreshold

abbrev Assignment (n : ℕ) := Fin n → Bool

abbrev ProperClause (n k : ℕ) :=
  { C : Fin n → Option Bool // (Finset.univ.filter fun i => (C i).isSome).card = k }

abbrev Formula (n k m : ℕ) := Fin m → ProperClause n k

def SatisfiesClause {n k : ℕ} (σ : Assignment n) (C : ProperClause n k) : Prop :=
  ∃ i : Fin n, C.val i = some (σ i)

def Satisfies {n k m : ℕ} (σ : Assignment n) (F : Formula n k m) : Prop :=
  ∀ j, SatisfiesClause σ (F j)

def Satisfiable {n k m : ℕ} (F : Formula n k m) : Prop :=
  ∃ σ : Assignment n, Satisfies σ F

noncomputable def properSATProbability (n k m : ℕ) : ℝ := by
  classical
  exact (Fintype.card { F : Formula n k m // Satisfiable F } : ℝ) /
    (Fintype.card (Formula n k m) : ℝ)

def HasLimitingThreshold (k : ℕ) : Prop :=
  ∃ α : ℝ, 0 < α ∧
    (∀ c : ℝ, 0 ≤ c → c < α →
      Filter.Tendsto (fun n : ℕ => properSATProbability n k ⌊c * (n : ℝ)⌋₊)
        Filter.atTop (nhds 1)) ∧
    (∀ c : ℝ, α < c →
      Filter.Tendsto (fun n : ℕ => properSATProbability n k ⌊c * (n : ℝ)⌋₊)
        Filter.atTop (nhds 0))

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Clauses.lean
namespace OAI

/-!
Signed variable sets, clause cardinalities, and the exact probability of killing
a nonempty solution set.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def clauseSupport {n k : ℕ} (C : ProperClause n k) : Finset (Fin n) :=
  Finset.univ.filter fun i => (C.val i).isSome

@[simp] theorem clauseSupport_card {n k : ℕ} (C : ProperClause n k) :
    (clauseSupport C).card = k := C.property

@[simp] theorem mem_clauseSupport {n k : ℕ} (C : ProperClause n k) (i : Fin n) :
    i ∈ clauseSupport C ↔ (C.val i).isSome := by
  simp [clauseSupport]

abbrev VariableSet (n k : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard k)

abbrev SignedVariableSet (n k : ℕ) := Σ s : VariableSet n k, ↥s.val → Bool

def clauseFromSigns {n k : ℕ} (s : VariableSet n k) (b : ↥s.val → Bool) :
    ProperClause n k :=
  ⟨fun i => if h : i ∈ s.val then some (b ⟨i, h⟩) else none, by
    have hs : (Finset.univ.filter fun i : Fin n =>
        (if h : i ∈ s.val then some (b ⟨i, h⟩) else none).isSome) = s.val := by
      ext i
      by_cases hi : i ∈ s.val <;> simp [hi]
    rw [hs]
    exact (Finset.mem_powersetCard.mp s.property).2⟩

@[simp] theorem clauseSupport_fromSigns {n k : ℕ} (s : VariableSet n k)
    (b : ↥s.val → Bool) : clauseSupport (clauseFromSigns s b) = s.val := by
  ext i
  by_cases hi : i ∈ s.val <;> simp [clauseSupport, clauseFromSigns, hi]

def clauseToSigns {n k : ℕ} (C : ProperClause n k) : SignedVariableSet n k :=
  ⟨⟨clauseSupport C, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, clauseSupport_card C⟩⟩,
    fun i => (C.val i.val).getD false⟩

def properClauseEquiv (n k : ℕ) : ProperClause n k ≃ SignedVariableSet n k where
  toFun := clauseToSigns
  invFun := fun t => clauseFromSigns t.1 t.2
  left_inv C := by
    apply Subtype.ext
    funext i
    dsimp [clauseToSigns, clauseFromSigns]
    by_cases hi : i ∈ clauseSupport C
    · rw [if_pos hi]
      exact Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp
        ((mem_clauseSupport C i).mp hi)) false
    · rw [if_neg hi]
      exact ((Option.not_isSome_iff_eq_none).mp (by simpa using hi)).symm
  right_inv t := by
    rcases t with ⟨s, b⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact clauseSupport_fromSigns s b
    · apply Function.hfunext (by
        change ↥(clauseSupport (clauseFromSigns s b)) = ↥s.val
        rw [clauseSupport_fromSigns])
      intro i j hij
      apply heq_of_eq
      have hv : i.val = j.val := by
        exact (Subtype.heq_iff_coe_eq (fun x => by
          change x ∈ clauseSupport (clauseFromSigns s b) ↔ x ∈ s.val
          rw [clauseSupport_fromSigns])).mp hij
      simp [clauseToSigns, clauseFromSigns, hv, j.property]

@[simp] theorem card_variableSet (n k : ℕ) :
    Fintype.card (VariableSet n k) = n.choose k := by
  simp [VariableSet]

@[simp] theorem card_properClause (n k : ℕ) :
    Fintype.card (ProperClause n k) = n.choose k * 2 ^ k := by
  rw [Fintype.card_congr (properClauseEquiv n k), Fintype.card_sigma]
  have hc (s : VariableSet n k) : Fintype.card (↥s.val → Bool) = 2 ^ k := by
    simp [(Finset.mem_powersetCard.mp s.property).2]
  simp_rw [hc]
  simp

@[simp] theorem card_formula (n k m : ℕ) :
    Fintype.card (Formula n k m) = (n.choose k * 2 ^ k) ^ m := by
  simp [Formula]

theorem nonempty_properClause {n k : ℕ} (hkn : k ≤ n) :
    Nonempty (ProperClause n k) := by
  apply Fintype.card_pos_iff.mp
  rw [card_properClause]
  exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity)

theorem satisfiable_empty (n k : ℕ) (F : Formula n k 0) : Satisfiable F := by
  exact ⟨fun _ => false, fun i => Fin.elim0 i⟩

@[simp] theorem properSATProbability_zero (n k : ℕ) : properSATProbability n k 0 = 1 := by
  classical
  simp [properSATProbability, Fintype.card_subtype, satisfiable_empty]

theorem properSATProbability_nonneg (n k m : ℕ) :
    0 ≤ properSATProbability n k m := by
  unfold properSATProbability
  positivity

theorem properSATProbability_le_one (n k m : ℕ) :
    properSATProbability n k m ≤ 1 := by
  classical
  unfold properSATProbability
  by_cases h : Fintype.card (Formula n k m) = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    exact_mod_cast Fintype.card_subtype_le (fun F : Formula n k m => Satisfiable F)

def frozenCoordinates {n : ℕ} (S : Finset (Assignment n)) (σ₀ : Assignment n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ σ ∈ S, σ i = σ₀ i

def KillsSolutions {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k) : Prop :=
  ∀ σ ∈ S, ¬ SatisfiesClause σ C

theorem kills_iff {n k : ℕ} (S : Finset (Assignment n)) (σ₀ : Assignment n)
    (hσ₀ : σ₀ ∈ S) (C : ProperClause n k) :
    KillsSolutions S C ↔
      clauseSupport C ⊆ frozenCoordinates S σ₀ ∧
      ∀ i ∈ clauseSupport C, C.val i = some (!(σ₀ i)) := by
  constructor
  · intro h
    have hop (σ : Assignment n) (hσ : σ ∈ S) (i : Fin n)
        (hi : i ∈ clauseSupport C) : C.val i = some (!(σ i)) := by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((mem_clauseSupport C i).mp hi)
      have hne : b ≠ σ i := by
        intro heq
        exact h σ hσ ⟨i, hb.trans (congrArg some heq)⟩
      cases hb' : b <;> cases hv : σ i <;> simp_all
    refine ⟨?_, hop σ₀ hσ₀⟩
    intro i hi
    simp only [frozenCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
    intro σ hσ
    have heq := (hop σ hσ i hi).symm.trans (hop σ₀ hσ₀ i hi)
    simpa using heq
  · rintro ⟨hsub, hsign⟩ σ hσ ⟨i, hi⟩
    have his : i ∈ clauseSupport C := by
      rw [mem_clauseSupport, hi]
      rfl
    have hf : σ i = σ₀ i := by
      have hf := hsub his
      simp only [frozenCoordinates, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf σ hσ
    have heq := hi.symm.trans (hsign i his)
    cases hv : σ₀ i <;> simp_all

def forcedVariables {n : ℕ} (S : Finset (Assignment n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => S.Nonempty ∧ ∃ b : Bool, ∀ σ ∈ S, σ i = b

@[simp] theorem forcedVariables_empty (n : ℕ) :
    forcedVariables (∅ : Finset (Assignment n)) = ∅ := by
  simp [forcedVariables]

theorem forcedVariables_eq_frozen {n : ℕ} {S : Finset (Assignment n)}
    {σ₀ : Assignment n} (hσ₀ : σ₀ ∈ S) :
    forcedVariables S = frozenCoordinates S σ₀ := by
  ext i
  simp only [forcedVariables, frozenCoordinates, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, b, hb⟩ σ hσ
    exact (hb σ hσ).trans (hb σ₀ hσ₀).symm
  · intro h
    exact ⟨⟨σ₀, hσ₀⟩, σ₀ i, h⟩

def opposingClause {n k : ℕ} (σ : Assignment n) (s : VariableSet n k) :
    ProperClause n k := clauseFromSigns s (fun i => !(σ i.val))

@[simp] theorem support_opposingClause {n k : ℕ} (σ : Assignment n)
    (s : VariableSet n k) : clauseSupport (opposingClause σ s) = s.val :=
  clauseSupport_fromSigns _ _

def killingClauseEquiv {n k : ℕ} (S : Finset (Assignment n)) (σ₀ : Assignment n)
    (hσ₀ : σ₀ ∈ S) :
    {C : ProperClause n k // KillsSolutions S C} ≃
      ↥((frozenCoordinates S σ₀).powersetCard k) where
  toFun C := ⟨clauseSupport C.val, Finset.mem_powersetCard.mpr
    ⟨((kills_iff S σ₀ hσ₀ C.val).mp C.property).1, clauseSupport_card C.val⟩⟩
  invFun s := ⟨opposingClause σ₀ ⟨s.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp s.property).2⟩⟩, by
    apply (kills_iff S σ₀ hσ₀ _).mpr
    simp only [support_opposingClause]
    refine ⟨(Finset.mem_powersetCard.mp s.property).1, ?_⟩
    intro i hi
    simp [opposingClause, clauseFromSigns, hi]⟩
  left_inv C := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (if i ∈ clauseSupport C.val then some (!(σ₀ i)) else none) = C.val.val i
    by_cases hi : i ∈ clauseSupport C.val
    · rw [if_pos hi]
      exact (((kills_iff S σ₀ hσ₀ C.val).mp C.property).2 i hi).symm
    · rw [if_neg hi]
      apply Eq.symm
      apply Option.not_isSome_iff_eq_none.mp
      simpa only [mem_clauseSupport] using hi
  right_inv s := by
    apply Subtype.ext
    exact support_opposingClause _ _

theorem card_killingClauses {n k : ℕ} (S : Finset (Assignment n))
    (hS : S.Nonempty) :
    Fintype.card {C : ProperClause n k // KillsSolutions S C} =
      (forcedVariables S).card.choose k := by
  obtain ⟨σ₀, hσ₀⟩ := hS
  rw [Fintype.card_congr (killingClauseEquiv S σ₀ hσ₀),
    Fintype.card_coe, Finset.card_powersetCard, forcedVariables_eq_frozen hσ₀]

noncomputable def uniformProbability {α : Type*} [Fintype α] (p : α → Prop) : ℝ := by
  classical
  exact (Fintype.card {a : α // p a} : ℝ) / Fintype.card α

theorem uniformProbability_nonneg {α : Type*} [Fintype α] (p : α → Prop) :
    0 ≤ uniformProbability p := by
  unfold uniformProbability
  positivity

theorem uniformProbability_le_one {α : Type*} [Fintype α] (p : α → Prop) :
    uniformProbability p ≤ 1 := by
  classical
  unfold uniformProbability
  by_cases h : Fintype.card α = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    exact_mod_cast Fintype.card_subtype_le p

theorem uniformProbability_mono {α : Type*} [Fintype α] {p q : α → Prop}
    (hpq : ∀ a, p a → q a) : uniformProbability p ≤ uniformProbability q := by
  classical
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Fintype.card_le_of_injective
    (fun a : {a // p a} => (⟨a.val, hpq a.val a.property⟩ : {a // q a}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {a // q a} => t.val) h))

noncomputable def killingProbability {n : ℕ} (k : ℕ) (S : Finset (Assignment n)) : ℝ :=
  uniformProbability (fun C : ProperClause n k => S.Nonempty ∧ KillsSolutions S C)

theorem killingProbability_of_nonempty {n k : ℕ} (S : Finset (Assignment n))
    (hS : S.Nonempty) :
    killingProbability k S = ((forcedVariables S).card.choose k : ℝ) /
      ((n.choose k : ℝ) * 2 ^ k) := by
  classical
  unfold killingProbability uniformProbability
  simp only [hS, true_and, card_killingClauses S hS, card_properClause,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

@[simp] theorem killingProbability_empty (n k : ℕ) :
    killingProbability k (∅ : Finset (Assignment n)) = 0 := by
  classical
  simp [killingProbability, uniformProbability]

theorem killingProbability_eq {n k : ℕ} (hk : 0 < k) (S : Finset (Assignment n)) :
    killingProbability k S = ((forcedVariables S).card.choose k : ℝ) /
      ((n.choose k : ℝ) * 2 ^ k) := by
  by_cases hS : S.Nonempty
  · exact killingProbability_of_nonempty S hS
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [Nat.choose_eq_zero_of_lt hk]

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Replacement.lean
namespace OAI

/-!
Quantitative comparison of a shorter clause with a block of independent proper
clauses, uniformly over the background solution set.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def killFraction (b n r : ℕ) : ℝ := (b.choose r : ℝ) / ((n.choose r : ℝ) * 2 ^ r)

theorem killFraction_nonneg (b n r : ℕ) : 0 ≤ killFraction b n r := by
  unfold killFraction
  positivity

@[simp] theorem killFraction_zero (b n : ℕ) : killFraction b n 0 = 1 := by
  simp [killFraction]

theorem killFraction_succ {b n r : ℕ} (hrn : r + 1 ≤ n) :
    killFraction b n (r + 1) =
      killFraction b n r * ((b - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) := by
  have hnc : (n.choose r : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r ≤ n))
  have hncs : (n.choose (r + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hrn)
  have hnr : ((n - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n - r ≠ 0)
  have hb : (b.choose (r + 1) : ℝ) * (r + 1) =
      (b.choose r : ℝ) * ((b - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq b r
  have hn : (n.choose (r + 1) : ℝ) * (r + 1) =
      (n.choose r : ℝ) * ((n - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n r
  unfold killFraction
  rw [pow_succ]
  field_simp
  nlinarith [congrArg (fun a : ℝ => a * (n.choose (r + 1) : ℝ)) hb,
    congrArg (fun a : ℝ => a * (b.choose (r + 1) : ℝ)) hn]

theorem sub_ratio_le {b n r : ℕ} (hbn : b ≤ n) (hrb : r ≤ b) (hrn : r < n) :
    ((b - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ≤ (b : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (0 : ℝ) < (n - r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hrn
  rw [div_le_div_iff₀ hnr hn, Nat.cast_sub hrb, Nat.cast_sub (Nat.le_of_lt hrn)]
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (sub_nonneg.mpr hbn')]

theorem killFraction_le_pow {b n r : ℕ} (hbn : b ≤ n) (hrn : r ≤ n)
    (hn : 0 < n) : killFraction b n r ≤ ((b : ℝ) / (2 * n)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hbr : b < r + 1
    · simp only [killFraction, Nat.choose_eq_zero_of_lt hbr, Nat.cast_zero, zero_div]
      positivity
    · have hrb : r ≤ b := by omega
      have ih' := ih (by omega)
      rw [killFraction_succ hrn, pow_succ]
      have hratio := sub_ratio_le hbn hrb (by omega : r < n)
      have hhalf : ((b - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) ≤
          (b : ℝ) / (2 * n) := by
        simpa only [div_mul_eq_div_div_swap] using div_le_div_of_nonneg_right hratio
          (by norm_num : (0 : ℝ) ≤ 2)
      calc
        killFraction b n r * ((b - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) =
            killFraction b n r * (((b - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ))) := by ring
        _ ≤ ((b : ℝ) / (2 * n)) ^ r * ((b : ℝ) / (2 * n)) :=
          mul_le_mul ih' hhalf (by positivity) (by positivity)

theorem killFraction_le_half_pow {b n r : ℕ} (hbn : b ≤ n) (hrn : r ≤ n)
    (hn : 0 < n) : killFraction b n r ≤ (1 / 2 : ℝ) ^ r := by
  apply (killFraction_le_pow hbn hrn hn).trans
  apply pow_le_pow_left₀ (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  linarith

theorem nat_le_internal_choose {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    n ≤ n.choose r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      by_cases h : r = 0
      · subst r
        simp
      · rw [Nat.choose_succ_succ]
        have hlow := ih (by omega : 1 ≤ r) (by omega : r < n)
        have hpos := Nat.choose_pos (by omega : r.succ ≤ n)
        omega

theorem killFraction_small_forcing {b n r : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (hbr : b ≤ r) : killFraction b n r ≤ 1 / (n + 1 : ℝ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnc : (n : ℝ) ≤ n.choose r := by exact_mod_cast nat_le_internal_choose hr hrn
  have hb : (b.choose r : ℝ) ≤ 1 := by
    exact_mod_cast (Nat.choose_le_choose r hbr).trans_eq (Nat.choose_self r)
  have hp : (2 : ℝ) ≤ 2 ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
  have hncpos : (0 : ℝ) < n.choose r := by linarith
  have hden : (0 : ℝ) < (n.choose r : ℝ) * 2 ^ r := by positivity
  unfold killFraction
  apply (div_le_div_iff₀ hden (by positivity : (0 : ℝ) < n + 1)).mpr
  nlinarith [mul_le_mul hnc hp (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ n.choose r)]

theorem succ_ratio_lower {b n r : ℕ} (hrb : r + 1 ≤ b) (hrn : r < n) :
    (b : ℝ) / (2 * n * (r + 1)) ≤
      ((b - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (0 : ℝ) < (n - r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hrn
  have hrb' : (r + 1 : ℝ) ≤ b := by exact_mod_cast hrb
  have hr : (0 : ℝ) ≤ r := by positivity
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n * (r + 1))
    (by positivity : (0 : ℝ) < 2 * (n - r : ℕ))]
  rw [Nat.cast_sub (by omega : r ≤ b), Nat.cast_sub (Nat.le_of_lt hrn)]
  have haux : (b : ℝ) ≤ (b - r) * (r + 1) := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hrb')]
  nlinarith [mul_le_mul_of_nonneg_right haux hn.le,
    mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hr]

theorem killFraction_succ_lower {b n r : ℕ} (hrb : r + 1 ≤ b) (hrn : r < n) :
    killFraction b n r * ((b : ℝ) / (2 * n)) / (r + 1) ≤
      killFraction b n (r + 1) := by
  rw [killFraction_succ (by omega : r + 1 ≤ n)]
  have h := mul_le_mul_of_nonneg_left (succ_ratio_lower hrb hrn)
    (killFraction_nonneg b n r)
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h

theorem power_survival_bound {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : ℕ) :
    (1 - q) ^ g * (1 + (g : ℝ) * q) ≤ 1 := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hstep : (1 - q) * (1 + ((g : ℝ) + 1) * q) ≤ 1 + (g : ℝ) * q := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ g + 1) (sq_nonneg q)]
    calc
      (1 - q) ^ (g + 1) * (1 + ((g + 1 : ℕ) : ℝ) * q) =
          (1 - q) ^ g * ((1 - q) * (1 + ((g : ℝ) + 1) * q)) := by
            push_cast
            ring
      _ ≤ (1 - q) ^ g * (1 + (g : ℝ) * q) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg (sub_nonneg.mpr hq1) _)
      _ ≤ 1 := ih

theorem block_ge_of_double {x q : ℝ} {g : ℕ}
    (hx0 : 0 ≤ x) (hxhalf : x ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hg : 2 * x ≤ (g : ℝ) * q) : x ≤ 1 - (1 - q) ^ g := by
  have h := power_survival_bound hq0 hq1 g
  have hx1 : 0 ≤ 1 - x := by linarith
  have hg0 : 0 ≤ (g : ℝ) * q := by positivity
  have hh : 1 ≤ (1 - x) * (1 + (g : ℝ) * q) := by
    nlinarith [mul_le_mul_of_nonneg_right hg hx1, mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
  have hb : (1 - q) ^ g ≤ 1 - x := by
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < 1 + (g : ℝ) * q)).mp
      (by nlinarith)
  linarith

theorem uniformProbability_true {α : Type*} [Fintype α] [Nonempty α] :
    uniformProbability (fun _ : α => True) = 1 := by
  classical
  unfold uniformProbability
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
  rw [Nat.card_eq_fintype_card]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem uniformProbability_false {α : Type*} [Fintype α] :
    uniformProbability (fun _ : α => False) = 0 := by
  simp [uniformProbability]

theorem uniformProbability_congr {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ a, p a ↔ q a) : uniformProbability p = uniformProbability q := by
  unfold uniformProbability
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]

theorem uniformProbability_not {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    uniformProbability (fun a => ¬ p a) = 1 - uniformProbability p := by
  unfold uniformProbability
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le p), sub_div,
    div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem uniformProbability_forall {α : Type*} [Fintype α] (p : α → Prop) (m : ℕ) :
    uniformProbability (fun f : Fin m → α => ∀ i, p (f i)) = uniformProbability p ^ m := by
  unfold uniformProbability
  have hc : Fintype.card {f : Fin m → α // ∀ i, p (f i)} =
      Fintype.card (Fin m → {a : α // p a}) :=
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : Fin m => p))
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  rw [hc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_pow]

theorem uniformProbability_exists {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) (m : ℕ) :
    uniformProbability (fun f : Fin m → α => ∃ i, p (f i)) =
      1 - (1 - uniformProbability p) ^ m := by
  calc
    _ = uniformProbability (fun f : Fin m → α => ¬ ∀ i, ¬ p (f i)) :=
      uniformProbability_congr (fun _ => by simp)
    _ = 1 - uniformProbability (fun f : Fin m → α => ∀ i, ¬ p (f i)) :=
      uniformProbability_not _
    _ = _ := by rw [uniformProbability_forall (fun a => ¬ p a) m, uniformProbability_not]

def blockUNSATProbability {n : ℕ} (k g : ℕ) (S : Finset (Assignment n)) : ℝ :=
  uniformProbability (fun F : Formula n k g =>
    ¬ ∃ σ ∈ S, Satisfies σ F)

theorem blockUNSAT_lower {n k g : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    1 - (1 - uniformProbability (fun C : ProperClause n k => KillsSolutions S C)) ^ g ≤
      blockUNSATProbability k g S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  rw [← uniformProbability_exists]
  apply uniformProbability_mono
  rintro F ⟨i, hi⟩ ⟨σ, hσ, hs⟩
  exact hi σ hσ (hs i)

theorem replacement_numeric {b v r g : ℕ} {a : ℝ}
    (hr : 1 ≤ r) (hrv : r < v) (hbv : b ≤ v) (ha : 0 < a)
    (hsmall : 1 / (v + 1 : ℝ) ≤ a⁻¹ ^ r)
    (hg : 2 * (r + 1 : ℝ) * a ≤ (g : ℝ)) :
    killFraction b v r - a⁻¹ ^ r ≤ 1 - (1 - killFraction b v (r + 1)) ^ g := by
  let x := killFraction b v r
  let q := killFraction b v (r + 1)
  have hv : 0 < v := by omega
  have hx0 : 0 ≤ x := killFraction_nonneg _ _ _
  have hq0 : 0 ≤ q := killFraction_nonneg _ _ _
  have hxhalf : x ≤ 1 / 2 := by
    apply (killFraction_le_half_pow hbv (Nat.le_of_lt hrv) hv).trans
    calc
      (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = 1 / 2 := by simp
  have hq1 : q ≤ 1 := by
    apply (killFraction_le_half_pow hbv (by omega) hv).trans
    exact pow_le_one₀ (by norm_num) (by norm_num)
  by_cases hx : x ≤ a⁻¹ ^ r
  · have hpow : (1 - q) ^ g ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
    change x - a⁻¹ ^ r ≤ 1 - (1 - q) ^ g
    linarith
  · have hrb : r + 1 ≤ b := by
      by_contra h
      have hb : b ≤ r := by omega
      have hbound := killFraction_small_forcing hr hrv hb
      exact hx (hbound.trans hsmall)
    have ht : a⁻¹ ≤ (b : ℝ) / (2 * v) := by
      by_contra h
      have hle : (b : ℝ) / (2 * v) ≤ a⁻¹ := (lt_of_not_ge h).le
      have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (b : ℝ) / (2 * v)) hle r
      have hbound := killFraction_le_pow hbv (Nat.le_of_lt hrv) hv
      exact hx (hbound.trans hpow)
    have hat : 1 ≤ a * ((b : ℝ) / (2 * v)) := by
      simpa [ne_of_gt ha] using mul_le_mul_of_nonneg_left ht ha.le
    have hqlo := killFraction_succ_lower hrb hrv
    have hprod : (2 * (r + 1 : ℝ) * a) *
        (x * ((b : ℝ) / (2 * v)) / (r + 1)) ≤ (g : ℝ) * q :=
      mul_le_mul hg hqlo (by positivity) (by positivity)
    have hrpos : (r + 1 : ℝ) ≠ 0 := by positivity
    have heq : (2 * (r + 1 : ℝ) * a) *
        (x * ((b : ℝ) / (2 * v)) / (r + 1)) =
        2 * x * (a * ((b : ℝ) / (2 * v))) := by
      field_simp
    rw [heq] at hprod
    have hdbl : 2 * x ≤ (g : ℝ) * q := by
      nlinarith [mul_le_mul_of_nonneg_left hat (by positivity : 0 ≤ 2 * x)]
    have hb := block_ge_of_double hx0 hxhalf hq0 hq1 hdbl
    have heps : 0 ≤ a⁻¹ ^ r := by positivity
    change x - a⁻¹ ^ r ≤ 1 - (1 - q) ^ g
    linarith

def replacementScale (n k : ℕ) : ℝ := (n : ℝ) ^ (1 / (k : ℝ))

def replacementError (n k : ℕ) : ℝ := (replacementScale n k)⁻¹ ^ (k - 1)

def replacementBlock (n k : ℕ) : ℕ := ⌈2 * (k : ℝ) * replacementScale n k⌉₊

theorem replacementScale_pos {n k : ℕ} (hn : 0 < n) :
    0 < replacementScale n k := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem replacementScale_pow {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    replacementScale n k ^ k = (n : ℝ) := by
  unfold replacementScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  rw [one_div_mul_cancel hk', Real.rpow_one]

theorem replacementScale_one_le {n k : ℕ} (hn : 1 ≤ n) :
    1 ≤ replacementScale n k := by
  unfold replacementScale
  exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

theorem replacementError_eq {n k : ℕ} (hn : 0 < n) :
    replacementError n k = (n : ℝ) ^ (-((k - 1 : ℕ) : ℝ) / k) := by
  unfold replacementError replacementScale
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n),
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  congr 1
  ring

theorem replacementError_small {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 / (n : ℝ) ≤ replacementError n k := by
  have ha := replacementScale_pos (k := k) hn
  have hpow : replacementScale n k ^ (k - 1) ≤ (n : ℝ) := by
    calc
      replacementScale n k ^ (k - 1) ≤ replacementScale n k ^ k :=
        pow_le_pow_right₀ (replacementScale_one_le (Nat.succ_le_of_lt hn)) (Nat.sub_le _ _)
      _ = _ := replacementScale_pow hn hk
  unfold replacementError
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

theorem shorter_clause_replacement {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Assignment (n - 1))) :
    uniformProbability (fun Q : ProperClause (n - 1) (k - 1) => KillsSolutions S Q) -
      replacementError n k ≤ blockUNSATProbability k (replacementBlock n k) S := by
  have hkn : k ≤ n - 1 := by omega
  let : Nonempty (ProperClause (n - 1) k) := nonempty_properClause hkn
  have heps : 0 ≤ replacementError n k :=
    pow_nonneg (inv_nonneg.mpr (replacementScale_pos (k := k) (by omega)).le) _
  by_cases hS : S.Nonempty
  · have hkill (r : ℕ) :
        uniformProbability (fun Q : ProperClause (n - 1) r => KillsSolutions S Q) =
          killFraction (forcedVariables S).card (n - 1) r := by
      unfold killFraction
      rw [← killingProbability_of_nonempty S hS]
      exact (uniformProbability_congr (fun _ => by simp [hS])).symm
    rw [hkill]
    apply le_trans _ (blockUNSAT_lower hkn S)
    rw [hkill]
    have hb : (forcedVariables S).card ≤ n - 1 := by
      simpa using Finset.card_le_univ (forcedVariables S)
    have hg : 2 * ((k - 1 : ℕ) + 1 : ℝ) * replacementScale n k ≤
        (replacementBlock n k : ℝ) := by
      have he : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k))
      rw [he]
      exact Nat.le_ceil _
    have hsmall : 1 / ((n - 1 : ℕ) + 1 : ℝ) ≤ (replacementScale n k)⁻¹ ^ (k - 1) := by
      have he : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
      rw [he]
      exact replacementError_small (by omega) (by omega)
    have hrep := replacement_numeric (r := k - 1) (b := (forcedVariables S).card)
      (v := n - 1) (g := replacementBlock n k) (a := replacementScale n k)
      (by omega) (by omega) hb (replacementScale_pos (by omega)) hsmall hg
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k), replacementError] using hrep
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    have hb : blockUNSATProbability k (replacementBlock n k)
        (∅ : Finset (Assignment (n - 1))) = 1 := by
      unfold blockUNSATProbability
      have hf : (fun F : Formula (n - 1) k (replacementBlock n k) =>
          ¬ ∃ σ ∈ (∅ : Finset (Assignment (n - 1))), Satisfies σ F) =
          (fun _ => True) := by
        funext F
        simp
      rw [hf]
      exact uniformProbability_true
    rw [hb]
    have hu := uniformProbability_le_one
      (fun Q : ProperClause (n - 1) (k - 1) => KillsSolutions ∅ Q)
    linarith

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/FiniteMean.lean
namespace OAI

/-!
Uniform finite expectations and variances.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

theorem uniformMean_congr {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a = g a) : uniformMean f = uniformMean g := by
  unfold uniformMean
  congr 1
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem uniformMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformMean (fun _ : α => c) = c := by
  simp [uniformMean, ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos :
    (0 : ℝ) < Fintype.card α)]

theorem uniformMean_zero {α : Type*} [Fintype α] :
    uniformMean (fun _ : α => (0 : ℝ)) = 0 := by
  simp [uniformMean]

theorem uniformMean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, add_div]

theorem uniformMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun a => f a - g a) = uniformMean f - uniformMean g := by
  simp [uniformMean, Finset.sum_sub_distrib, sub_div]

theorem uniformMean_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    uniformMean (fun a => f a * c) = uniformMean f * c := by
  simp only [uniformMean, ← Finset.sum_mul]
  ring

theorem uniformMean_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformMean (fun a => c * f a) = c * uniformMean f := by
  simp only [uniformMean, ← Finset.mul_sum]
  ring

theorem uniformMean_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    uniformMean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, uniformMean (f i) := by
  unfold uniformMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem uniformMean_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem uniformMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformMean f ≤ uniformMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem uniformMean_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean
  rw [e.sum_comp, Fintype.card_congr e]

theorem uniformMean_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℝ) : uniformMean f = uniformMean (fun a => uniformMean (fun b => f (a,b))) := by
  simp only [uniformMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  ring

theorem uniformMean_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformMean (fun a => uniformMean (f a)) =
      uniformMean (fun b => uniformMean (fun a => f a b)) := by
  simp only [uniformMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem uniformProbability_eq_mean {α : Type*} [Fintype α] (p : α → Prop) :
    uniformProbability p = uniformMean (fun a => if p a then 1 else 0) := by
  classical
  unfold uniformProbability uniformMean
  congr 1
  simp [Fintype.card_subtype]

theorem uniformMean_sq_sub {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) :
    uniformMean (fun a => (f a - c)^2) =
      uniformMean (fun a => f a ^ 2) - 2 * c * uniformMean f + c^2 := by
  calc
    _ = uniformMean (fun a => (f a ^ 2 - (2 * c) * f a) + c^2) :=
      uniformMean_congr (fun _ => by ring)
    _ = _ := by rw [uniformMean_add, uniformMean_sub, uniformMean_const_mul, uniformMean_const]

theorem uniformMean_sq_ge {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) : uniformMean f ^ 2 ≤ uniformMean (fun a => f a ^ 2) := by
  have h := uniformMean_nonneg (fun a => sq_nonneg (f a - uniformMean f))
  rw [uniformMean_sq_sub] at h
  nlinarith

def uniformVariance {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  uniformMean (fun a => (f a - uniformMean f)^2)

theorem uniformVariance_eq {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) : uniformVariance f = uniformMean (fun a => f a^2) - uniformMean f ^ 2 := by
  rw [uniformVariance, uniformMean_sq_sub]
  ring

theorem uniformVariance_le_sq_dist {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) : uniformVariance f ≤ uniformMean (fun a => (f a - c)^2) := by
  rw [uniformVariance_eq, uniformMean_sq_sub]
  nlinarith [sq_nonneg (uniformMean f - c)]

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/ClauseProcess.lean
namespace OAI

/-!
Coordinate erasure, independent clause averaging, survival probabilities, and
iterated replacement.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

theorem support_card_cons {v : ℕ} (b : Option Bool) (C : Fin v → Option Bool) :
    (Finset.univ.filter fun i : Fin (v + 1) => (Fin.cons (α := fun _ => Option Bool) b C i).isSome).card =
      (if b.isSome then 1 else 0) + (Finset.univ.filter fun i => (C i).isSome).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

def prependAbsent {v k : ℕ} (C : ProperClause v k) : ProperClause (v + 1) k :=
  ⟨Fin.cons none C.val, by simpa [support_card_cons] using C.property⟩

def prependPresent {v k : ℕ} (hk : 0 < k) (C : ProperClause v (k - 1)) (b : Bool) :
    ProperClause (v + 1) k :=
  ⟨Fin.cons (some b) C.val, by
    rw [support_card_cons]
    simp only [Option.isSome_some, ↓reduceIte, C.property]
    omega⟩

def clauseHeadSplit {v k : ℕ} (hk : 0 < k) (C : ProperClause (v + 1) k) :
    ProperClause v k ⊕ (ProperClause v (k - 1) × Bool) :=
  match hb : C.val 0 with
  | none => Sum.inl ⟨Fin.tail C.val, by
      have h := C.property
      conv_lhs at h => rw [← Fin.cons_self_tail C.val]
      rw [support_card_cons, hb] at h
      simpa using h⟩
  | some b => Sum.inr (⟨Fin.tail C.val, by
      have h := C.property
      conv_lhs at h => rw [← Fin.cons_self_tail C.val]
      rw [support_card_cons, hb] at h
      simp at h
      omega⟩, b)

def clauseHeadEquiv {v k : ℕ} (hk : 0 < k) :
    ProperClause (v + 1) k ≃ ProperClause v k ⊕ (ProperClause v (k - 1) × Bool) where
  toFun := clauseHeadSplit hk
  invFun := Sum.elim prependAbsent (fun p => prependPresent hk p.1 p.2)
  left_inv C := by
    apply Subtype.ext
    simp only [clauseHeadSplit]
    split <;> simp only [Sum.elim_inl, Sum.elim_inr, prependAbsent, prependPresent]
    all_goals simpa only [*] using Fin.cons_self_tail C.val
  right_inv C := by
    cases C with
    | inl C => rfl
    | inr C =>
      rcases C with ⟨C, b⟩
      rfl

@[simp] theorem satisfiesClause_prependAbsent {v k : ℕ}
    (σ : Assignment v) (b : Bool) (C : ProperClause v k) :
    SatisfiesClause (Fin.cons b σ) (prependAbsent C) ↔ SatisfiesClause σ C := by
  simp [SatisfiesClause, prependAbsent, Fin.exists_fin_succ]

@[simp] theorem satisfiesClause_prependPresent {v k : ℕ} (hk : 0 < k)
    (σ : Assignment v) (b t : Bool) (C : ProperClause v (k - 1)) :
    SatisfiesClause (Fin.cons b σ) (prependPresent hk C t) ↔ t = b ∨ SatisfiesClause σ C := by
  simp [SatisfiesClause, prependPresent, Fin.exists_fin_succ]

def addClause {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k) :
    Finset (Assignment n) := S.filter (fun σ => SatisfiesClause σ C)

@[simp] theorem mem_addClause {n k : ℕ} (S : Finset (Assignment n))
    (C : ProperClause n k) (σ : Assignment n) :
    σ ∈ addClause S C ↔ σ ∈ S ∧ SatisfiesClause σ C := by
  simp [addClause]

theorem addClause_comm {n k r : ℕ} (S : Finset (Assignment n))
    (C : ProperClause n k) (D : ProperClause n r) :
    addClause (addClause S C) D = addClause (addClause S D) C := by
  ext σ
  simp only [mem_addClause]
  tauto

def restrictSolutions {n k : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Assignment n)) (F : ι → ProperClause n k) : Finset (Assignment n) :=
  S.filter (fun σ => ∀ i, SatisfiesClause σ (F i))

@[simp] theorem mem_restrictSolutions {n k : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Assignment n)) (F : ι → ProperClause n k) (σ : Assignment n) :
    σ ∈ restrictSolutions S F ↔ σ ∈ S ∧ ∀ i, SatisfiesClause σ (F i) := by
  simp [restrictSolutions]

theorem restrictSolutions_zero {n k : ℕ} (S : Finset (Assignment n))
    (F : Formula n k 0) : restrictSolutions S F = S := by
  ext σ
  simp only [mem_restrictSolutions, Fin.forall_fin_zero, and_true]

theorem restrictSolutions_cons {n k m : ℕ} (S : Finset (Assignment n))
    (C : ProperClause n k) (F : Formula n k m) :
    restrictSolutions S (Fin.cons C F) = restrictSolutions (addClause S C) F := by
  ext σ
  simp only [mem_restrictSolutions, mem_addClause, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  tauto

theorem restrictSolutions_comm {n k r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Finset (Assignment n)) (F : ι → ProperClause n k) (G : κ → ProperClause n r) :
    restrictSolutions (restrictSolutions S F) G = restrictSolutions (restrictSolutions S G) F := by
  ext σ
  simp only [mem_restrictSolutions]
  tauto

theorem uniformMean_fin_succ {α : Type*} [Fintype α] {m : ℕ}
    (f : (Fin (m + 1) → α) → ℝ) :
    uniformMean f = uniformMean (fun a => uniformMean (fun F : Fin m → α =>
      f (Fin.cons a F))) := by
  calc
    _ = uniformMean (fun p : α × (Fin m → α) => f (Fin.cons p.1 p.2)) :=
      (uniformMean_equiv (Fin.consEquiv (fun _ => α)) f).symm
    _ = _ := uniformMean_prod _

def alive {n : ℕ} (S : Finset (Assignment n)) : ℝ := if S.Nonempty then 1 else 0

theorem alive_nonneg {n : ℕ} (S : Finset (Assignment n)) : 0 ≤ alive S := by
  unfold alive
  split <;> norm_num

theorem alive_le_one {n : ℕ} (S : Finset (Assignment n)) : alive S ≤ 1 := by
  unfold alive
  split <;> norm_num

theorem alive_mono {n : ℕ} {S T : Finset (Assignment n)} (hST : S ⊆ T) :
    alive S ≤ alive T := by
  unfold alive
  by_cases hS : S.Nonempty
  · have hT := hS.mono hST
    simp [hS, hT]
  · simp only [if_neg hS]
    split <;> norm_num

def clauseAverage {n : ℕ} (k : ℕ) (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) : ℝ :=
  uniformMean (fun C : ProperClause n k => f (addClause S C))

def survival {n : ℕ} (k : ℕ) (m : ℕ) (S : Finset (Assignment n)) : ℝ :=
  ((clauseAverage k)^[m] alive) S

@[simp] theorem survival_zero {n k : ℕ} (S : Finset (Assignment n)) :
    survival k 0 S = alive S := rfl

theorem survival_succ {n k m : ℕ} (S : Finset (Assignment n)) :
    survival k (m + 1) S = uniformMean (fun C : ProperClause n k =>
      survival k m (addClause S C)) := by
  rw [survival, Function.iterate_succ_apply']
  rfl

theorem survival_eq_mean {n k m : ℕ} (S : Finset (Assignment n)) :
    survival k m S = uniformMean (fun F : Formula n k m => alive (restrictSolutions S F)) := by
  induction m generalizing S with
  | zero =>
    simp only [survival_zero, restrictSolutions_zero]
    exact (uniformMean_const _).symm
  | succ m ih =>
    rw [survival_succ, uniformMean_fin_succ]
    apply uniformMean_congr
    intro C
    rw [ih]
    apply uniformMean_congr
    intro F
    rw [restrictSolutions_cons]

theorem properSATProbability_eq_survival (n k m : ℕ) :
    properSATProbability n k m = survival k m (Finset.univ : Finset (Assignment n)) := by
  rw [survival_eq_mean]
  change uniformProbability (fun F : Formula n k m => Satisfiable F) = _
  rw [uniformProbability_eq_mean]
  apply uniformMean_congr
  intro F
  unfold alive
  congr 1
  simp only [Finset.nonempty_iff_ne_empty]
  apply propext
  rw [← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty, Satisfiable, Satisfies]

theorem survival_nonneg {n k m : ℕ} (S : Finset (Assignment n)) : 0 ≤ survival k m S := by
  rw [survival_eq_mean]
  exact uniformMean_nonneg (fun _ => alive_nonneg _)

theorem survival_le_one {n k m : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    survival k m S ≤ 1 := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  rw [survival_eq_mean, ← uniformMean_const (α := Formula n k m) (1 : ℝ)]
  exact uniformMean_mono (fun _ => alive_le_one _)

theorem survival_mono_solutions {n k m : ℕ} {S T : Finset (Assignment n)} (hST : S ⊆ T) :
    survival k m S ≤ survival k m T := by
  rw [survival_eq_mean, survival_eq_mean]
  apply uniformMean_mono
  intro F
  apply alive_mono
  intro σ hσ
  rw [mem_restrictSolutions] at hσ ⊢
  exact ⟨hST hσ.1, hσ.2⟩

theorem survival_antitone {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    Antitone (fun m => survival k m S) := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  apply antitone_nat_of_succ_le
  intro m
  rw [survival_succ, ← uniformMean_const (α := ProperClause n k) (survival k m S)]
  apply uniformMean_mono
  intro C
  exact survival_mono_solutions (Finset.filter_subset _ _)

theorem properSATProbability_antitone {n k : ℕ} (hkn : k ≤ n) :
    Antitone (properSATProbability n k) := by
  intro i j hij
  rw [properSATProbability_eq_survival, properSATProbability_eq_survival]
  exact survival_antitone hkn _ hij

theorem clauseAverage_mono {n k : ℕ} {f g : Finset (Assignment n) → ℝ}
    (hfg : ∀ S, f S ≤ g S) : ∀ S, clauseAverage k f S ≤ clauseAverage k g S := by
  intro S
  exact uniformMean_mono (fun C => hfg (addClause S C))

theorem clauseAverage_sub_const {n k : ℕ} (hkn : k ≤ n)
    (f : Finset (Assignment n) → ℝ) (c : ℝ) (S : Finset (Assignment n)) :
    clauseAverage k (fun T => f T - c) S = clauseAverage k f S - c := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  exact (uniformMean_sub _ _).trans (by rw [uniformMean_const]; rfl)

theorem clauseAverage_commute {n k r : ℕ} :
    Function.Commute (clauseAverage (n := n) k) (clauseAverage r) := by
  intro f
  funext S
  unfold clauseAverage
  rw [uniformMean_comm]
  apply uniformMean_congr
  intro C
  apply uniformMean_congr
  intro D
  rw [addClause_comm]

theorem clauseAverage_iterate_mono {n k m : ℕ} {f g : Finset (Assignment n) → ℝ}
    (hfg : ∀ S, f S ≤ g S) : ∀ S,
    ((clauseAverage k)^[m] f) S ≤ ((clauseAverage k)^[m] g) S := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact clauseAverage_mono ih

theorem clauseAverage_iterate_sub_const {n k m : ℕ} (hkn : k ≤ n)
    (f : Finset (Assignment n) → ℝ) (c : ℝ) :
    (clauseAverage k)^[m] (fun T => f T - c) =
      (fun S => ((clauseAverage k)^[m] f) S - c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext S
    exact clauseAverage_sub_const hkn _ _ _

theorem survival_shift {n k r m d : ℕ} (S : Finset (Assignment n)) :
    ((clauseAverage k)^[m] (survival r d)) S =
      ((clauseAverage r)^[d] (survival k m)) S := by
  exact congrArg (fun f => f S) ((clauseAverage_commute (n := n) (k := k) (r := r)).iterate_iterate m d alive)

theorem survival_add {n k m d : ℕ} (S : Finset (Assignment n)) :
    ((clauseAverage k)^[m] (survival k d)) S = survival k (m + d) S := by
  exact congrArg (fun f => f S) (Function.iterate_add_apply (clauseAverage k) m d alive).symm

theorem survival_eq_probability {n k m : ℕ} (S : Finset (Assignment n)) :
    survival k m S = uniformProbability (fun F : Formula n k m =>
      ∃ σ ∈ S, Satisfies σ F) := by
  rw [survival_eq_mean, uniformProbability_eq_mean]
  apply uniformMean_congr
  intro F
  unfold alive
  congr 1
  apply propext
  simp [Finset.Nonempty, Satisfies]

theorem blockUNSAT_eq {n k g : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    blockUNSATProbability k g S = 1 - survival k g S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  rw [survival_eq_probability]
  exact uniformProbability_not _

theorem kills_iff_addClause {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k) :
    KillsSolutions S C ↔ ¬ (addClause S C).Nonempty := by
  change (∀ σ ∈ S, ¬ SatisfiesClause σ C) ↔ ¬ ∃ σ, σ ∈ addClause S C
  simp only [mem_addClause, not_exists, not_and]

theorem singleUNSAT_eq {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    uniformProbability (fun C : ProperClause n k => KillsSolutions S C) =
      1 - survival k 1 S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  rw [uniformProbability_eq_mean, survival_succ]
  simp only [survival_zero]
  calc
    _ = uniformMean (fun C : ProperClause n k => 1 - alive (addClause S C)) := by
      apply uniformMean_congr
      intro C
      rw [kills_iff_addClause]
      unfold alive
      by_cases h : (addClause S C).Nonempty <;> simp [h]
    _ = _ := by rw [uniformMean_sub, uniformMean_const]

theorem shorter_survival_replacement {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Assignment (n - 1))) :
    survival k (replacementBlock n k) S - replacementError n k ≤ survival (k - 1) 1 S := by
  have h := shorter_clause_replacement hk hn S
  rw [singleUNSAT_eq (by omega), blockUNSAT_eq (by omega)] at h
  linarith

theorem shorter_survival_replacement_many {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (d : ℕ) (S : Finset (Assignment (n - 1))) :
    survival k (replacementBlock n k * d) S - (d : ℝ) * replacementError n k ≤
      survival (k - 1) d S := by
  induction d generalizing S with
  | zero => simp
  | succ d ih =>
    let g := replacementBlock n k
    let ε := replacementError n k
    have hkn : k ≤ n - 1 := by omega
    have hshort : k - 1 ≤ n - 1 := by omega
    have ha := clauseAverage_mono (k := k - 1) ih S
    have hb := clauseAverage_iterate_mono (k := k) (m := g * d)
      (shorter_survival_replacement hk hn) S
    rw [clauseAverage_sub_const hshort] at ha
    rw [clauseAverage_iterate_sub_const hkn] at hb
    dsimp only at hb
    rw [survival_add] at hb
    have hcomm : clauseAverage (k - 1) (survival k (g * d)) S =
        ((clauseAverage k)^[g * d] (survival (k - 1) 1)) S := by
      exact survival_shift (m := 1) (d := g * d) S
    rw [← hcomm] at hb
    change _ ≤ survival (k - 1) (d + 1) S
    rw [survival_succ]
    have heq : g * (d + 1) = g * d + g := by ring
    rw [show replacementBlock n k * (d + 1) = g * d + g from heq]
    push_cast
    change survival k (g * d + g) S - ((d : ℝ) + 1) * ε ≤ _
    change _ - (d : ℝ) * ε ≤ _ at ha
    change survival k (g * d + g) S - ε ≤ _ at hb
    dsimp only [g, clauseAverage] at ha hb ⊢
    linarith

theorem uniformMean_sum_type {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α ⊕ β → ℝ) :
    uniformMean f =
      ((Fintype.card α : ℝ) / (Fintype.card α + Fintype.card β)) *
        uniformMean (fun a => f (Sum.inl a)) +
      ((Fintype.card β : ℝ) / (Fintype.card α + Fintype.card β)) *
        uniformMean (fun b => f (Sum.inr b)) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformMean, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
  field_simp

theorem head_incidence_ratio {v k : ℕ} (hk : 0 < k) (hkv : k ≤ v) :
    ((v.choose (k - 1) * 2 ^ (k - 1) * 2 : ℕ) : ℝ) /
      ((v.choose k * 2 ^ k + v.choose (k - 1) * 2 ^ (k - 1) * 2 : ℕ) : ℝ) =
      (k : ℝ) / (v + 1) := by
  have hks : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hch : v.choose k + v.choose (k - 1) = (v + 1).choose k := by
    simpa only [Nat.succ_eq_add_one, hks, add_comm] using (Nat.choose_succ_succ v (k - 1)).symm
  have hmult : ((v : ℝ) + 1) * (v.choose (k - 1) : ℝ) =
      ((v + 1).choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast (by simpa only [hks] using Nat.add_one_mul_choose_eq v (k - 1))
  have hpow : (2 : ℝ) ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ, hks]
  have hcpos : (0 : ℝ) < (v + 1).choose k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ v + 1)
  have hvpos : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  push_cast
  simp only [mul_assoc, hpow]
  rw [← add_mul]
  have hc : (v.choose k : ℝ) + v.choose (k - 1) = (v + 1).choose k := by
    exact_mod_cast hch
  rw [hc]
  apply (div_eq_div_iff (by positivity) hvpos.ne').mpr
  nlinarith [congrArg (fun z : ℝ => z * 2 ^ k) hmult]

theorem clauseHead_mean {v k : ℕ} (hk : 0 < k) (hkv : k ≤ v)
    (f : (ProperClause v k ⊕ (ProperClause v (k - 1) × Bool)) → ℝ) :
    uniformMean (fun C : ProperClause (v + 1) k => f (clauseHeadSplit hk C)) =
      (1 - (k : ℝ) / (v + 1)) * uniformMean (fun C => f (Sum.inl C)) +
      ((k : ℝ) / (v + 1)) *
        uniformMean (fun Q => uniformMean (fun b : Bool => f (Sum.inr (Q, b)))) := by
  let : Nonempty (ProperClause v k) := nonempty_properClause hkv
  let : Nonempty (ProperClause v (k - 1)) := nonempty_properClause (by omega)
  change uniformMean (fun C => f (clauseHeadEquiv hk C)) = _
  rw [uniformMean_equiv, uniformMean_sum_type, uniformMean_prod]
  have hr := head_incidence_ratio hk hkv
  have ht : (0 : ℝ) < Fintype.card (ProperClause v k) +
      Fintype.card (ProperClause v (k - 1) × Bool) := by
    exact add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hr' : (Fintype.card (ProperClause v (k - 1) × Bool) : ℝ) /
      (Fintype.card (ProperClause v k) + Fintype.card (ProperClause v (k - 1) × Bool)) =
      (k : ℝ) / (v + 1) := by
    simpa only [Fintype.card_prod, Fintype.card_bool, card_properClause, Nat.cast_add] using hr
  rw [hr', ← hr']
  congr 1
  apply congrArg (fun x : ℝ => x * uniformMean (fun C => f (Sum.inl C)))
  field_simp
  ring

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Binomial.lean
namespace OAI

/-!
Finite Bernoulli-count expectations and integrated telescoping estimates.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def binomialMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => (1 - p) * binomialMean p m f +
      p * binomialMean p m (fun d => f (d + 1))

theorem binomialMean_congr {p : ℝ} {m : ℕ} {f g : ℕ → ℝ}
    (h : ∀ d ≤ m, f d = g d) : binomialMean p m f = binomialMean p m g := by
  induction m generalizing f g with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    simp only [binomialMean]
    rw [ih (fun d hd => h d (by omega)), ih (fun d hd => h (d + 1) (by omega))]

theorem binomialMean_const (p c : ℝ) (m : ℕ) : binomialMean p m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binomialMean, ih]; ring

theorem binomialMean_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    binomialMean p m (fun d => f d + g d) = binomialMean p m f + binomialMean p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [binomialMean, ih]; ring

theorem binomialMean_sub (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    binomialMean p m (fun d => f d - g d) = binomialMean p m f - binomialMean p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [binomialMean, ih]; ring

theorem binomialMean_mul_const (p c : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    binomialMean p m (fun d => f d * c) = binomialMean p m f * c := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [binomialMean, ih]; ring

theorem binomialMean_const_mul (p c : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    binomialMean p m (fun d => c * f d) = c * binomialMean p m f := by
  simpa only [mul_comm] using binomialMean_mul_const p c m f

theorem binomialMean_sum {ι : Type*} (p : ℝ) (m : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    binomialMean p m (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, binomialMean p m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [binomialMean_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, binomialMean_add, ih]

theorem binomialMean_mono {p : ℝ} {m : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : ℕ → ℝ} (h : ∀ d ≤ m, f d ≤ g d) : binomialMean p m f ≤ binomialMean p m g := by
  induction m generalizing f g with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun d hd => h d (by omega))) (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left (ih (fun d hd => h (d + 1) (by omega))) hp0)

theorem binomialMean_nonneg {p : ℝ} {m : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℕ → ℝ} (h : ∀ d ≤ m, 0 ≤ f d) : 0 ≤ binomialMean p m f := by
  simpa only [binomialMean_const] using binomialMean_mono hp0 hp1 h

theorem binomialMean_id (p : ℝ) (m : ℕ) :
    binomialMean p m (fun d => (d : ℝ)) = (m : ℝ) * p := by
  induction m with
  | zero => simp [binomialMean]
  | succ m ih =>
    simp only [binomialMean, Nat.cast_add, Nat.cast_one, binomialMean_add,
      binomialMean_const, ih]
    ring

theorem binomialMean_monotone_trials {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℕ → ℝ} (hf : Monotone f) : Monotone (fun m => binomialMean p m f) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := binomialMean_mono (m := m) hp0 hp1 (f := f) (g := fun d => f (d + 1))
    (fun d _ => hf (by omega))
  change _ ≤ (1 - p) * _ + p * _
  nlinarith

theorem uniformMean_binomialMean {α : Type*} [Fintype α]
    (p : ℝ) (m : ℕ) (f : ℕ → α → ℝ) :
    uniformMean (fun a => binomialMean p m (fun d => f d a)) =
      binomialMean p m (fun d => uniformMean (f d)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [binomialMean, uniformMean_add, uniformMean_const_mul, ih]

theorem sum_shift_difference_le (P : ℕ → ℝ) (hP0 : ∀ j, 0 ≤ P j)
    (hP1 : ∀ j, P j ≤ 1) (l b : ℕ) :
    ∑ j ∈ Finset.range l, (P j - P (j + b)) ≤ (b : ℝ) := by
  have h1 := Finset.sum_range_add P l b
  have h2 := Finset.sum_range_add P b l
  have hid : (∑ j ∈ Finset.range l, (P j - P (j + b))) =
      ∑ j ∈ Finset.range b, (P j - P (j + l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hc : l + b = b + l := Nat.add_comm _ _
    simp only [Nat.add_comm l] at h1
    simp only [Nat.add_comm b] at h2
    rw [hc] at h2
    linarith
  rw [hid]
  calc
    _ ≤ ∑ _j ∈ Finset.range b, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      linarith [hP0 (j + l), hP1 j]
    _ = b := by simp

theorem sum_two_shift_difference_le (P : ℕ → ℝ) (hP0 : ∀ j, 0 ≤ P j)
    (hP1 : ∀ j, P j ≤ 1) (l a b : ℕ) :
    ∑ j ∈ Finset.range l, (P (j - a) - P (j + b)) ≤ (a : ℝ) + b := by
  have h1 := sum_shift_difference_le (fun j => P (j - a))
    (fun j => hP0 _) (fun j => hP1 _) l a
  simp only [Nat.add_sub_cancel] at h1
  have h2 := sum_shift_difference_le P hP0 hP1 l b
  have he : (∑ j ∈ Finset.range l, (P (j - a) - P (j + b))) =
      (∑ j ∈ Finset.range l, (P (j - a) - P j)) +
      ∑ j ∈ Finset.range l, (P j - P (j + b)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  linarith

def replacementDifference (P : ℕ → ℝ) (g j d : ℕ) : ℝ :=
  P (j - d) - P (j + (g - 1) * d)

theorem replacementDifference_mono {P : ℕ → ℝ} (hP : Antitone P) (g j : ℕ) :
    Monotone (replacementDifference P g j) := by
  intro d e hde
  apply sub_le_sub
  · exact hP (Nat.sub_le_sub_left hde j)
  · exact hP (Nat.add_le_add_left (Nat.mul_le_mul_left _ hde) j)

theorem replacementDifference_sum_le {P : ℕ → ℝ}
    (hP0 : ∀ j, 0 ≤ P j) (hP1 : ∀ j, P j ≤ 1) {g : ℕ} (hg : 1 ≤ g) (l d : ℕ) :
    ∑ j ∈ Finset.range l, replacementDifference P g j d ≤ (g : ℝ) * d := by
  have h := sum_two_shift_difference_le P hP0 hP1 l d ((g - 1) * d)
  have he : (d : ℝ) + ((g - 1) * d : ℕ) = (g : ℝ) * d := by
    rw [Nat.cast_mul, Nat.cast_sub hg]
    push_cast
    ring
  simpa only [replacementDifference, he] using h

theorem binomial_replacement_sum_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P : ℕ → ℝ} (hP : Antitone P) (hP0 : ∀ j, 0 ≤ P j) (hP1 : ∀ j, P j ≤ 1)
    {g : ℕ} (hg : 1 ≤ g) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), binomialMean p j (replacementDifference P g j) ≤
      (g : ℝ) * (M : ℝ) * p := by
  calc
    _ ≤ ∑ j ∈ Finset.range (M + 1), binomialMean p M (replacementDifference P g j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjM : j ≤ M := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      exact binomialMean_monotone_trials hp0 hp1 (replacementDifference_mono hP g j) hjM
    _ = binomialMean p M (fun d => ∑ j ∈ Finset.range (M + 1),
        replacementDifference P g j d) := (binomialMean_sum _ _ _ _).symm
    _ ≤ binomialMean p M (fun d => (g : ℝ) * d) :=
      binomialMean_mono hp0 hp1 (fun d _ => replacementDifference_sum_le hP0 hP1 hg _ d)
    _ = _ := by rw [binomialMean_const_mul, binomialMean_id]; ring

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Forcing.lean
namespace OAI

/-!
Deletion and erasure of a coordinate, permutation symmetry, and the integrated
forcing bound.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

abbrev SplitClause (v k : ℕ) := ProperClause v k ⊕ (ProperClause v (k - 1) × Bool)

def DeletedSatisfied {v k : ℕ} (σ : Assignment v) : SplitClause v k → Prop
  | .inl C => SatisfiesClause σ C
  | .inr _ => True

def ErasedSatisfied {v k : ℕ} (σ : Assignment v) : SplitClause v k → Prop
  | .inl C => SatisfiesClause σ C
  | .inr Q => SatisfiesClause σ Q.1

def deletedSolutions {v k m : ℕ} (S : Finset (Assignment v)) (F : Fin m → SplitClause v k) :
    Finset (Assignment v) := S.filter (fun σ => ∀ i, DeletedSatisfied σ (F i))

def erasedSolutions {v k m : ℕ} (S : Finset (Assignment v)) (F : Fin m → SplitClause v k) :
    Finset (Assignment v) := S.filter (fun σ => ∀ i, ErasedSatisfied σ (F i))

@[simp] theorem mem_deletedSolutions {v k m : ℕ} (S : Finset (Assignment v))
    (F : Fin m → SplitClause v k) (σ : Assignment v) :
    σ ∈ deletedSolutions S F ↔ σ ∈ S ∧ ∀ i, DeletedSatisfied σ (F i) := by
  simp [deletedSolutions]

@[simp] theorem mem_erasedSolutions {v k m : ℕ} (S : Finset (Assignment v))
    (F : Fin m → SplitClause v k) (σ : Assignment v) :
    σ ∈ erasedSolutions S F ↔ σ ∈ S ∧ ∀ i, ErasedSatisfied σ (F i) := by
  simp [erasedSolutions]

theorem erasedSolutions_subset {v k m : ℕ} (S : Finset (Assignment v))
    (F : Fin m → SplitClause v k) : erasedSolutions S F ⊆ deletedSolutions S F := by
  intro σ hσ
  rw [mem_erasedSolutions] at hσ
  rw [mem_deletedSolutions]
  refine ⟨hσ.1, fun i => ?_⟩
  have hi := hσ.2 i
  cases hFi : F i with
  | inl C => simpa [ErasedSatisfied, DeletedSatisfied, hFi] using hi
  | inr Q => trivial

theorem satisfies_head_split {v k : ℕ} (hk : 0 < k) (σ : Assignment v)
    (b : Bool) (X : SplitClause v k) :
    SatisfiesClause (Fin.cons b σ) ((clauseHeadEquiv hk).symm X) ↔
      match X with
      | .inl C => SatisfiesClause σ C
      | .inr Q => Q.2 = b ∨ SatisfiesClause σ Q.1 := by
  cases X with
  | inl C => exact satisfiesClause_prependAbsent σ b C
  | inr Q => exact satisfiesClause_prependPresent hk σ b Q.2 Q.1

theorem head_erasure_extension {v k m : ℕ} (hk : 0 < k)
    (F : Fin m → SplitClause v k) {σ : Assignment v}
    (hσ : σ ∈ erasedSolutions Finset.univ F) (b : Bool) :
    Satisfies (Fin.cons b σ) (fun i => (clauseHeadEquiv hk).symm (F i)) := by
  intro i
  rw [satisfies_head_split]
  have hi := ((mem_erasedSolutions _ _ _).mp hσ).2 i
  cases hFi : F i with
  | inl C => simpa [ErasedSatisfied, hFi] using hi
  | inr Q => exact Or.inr (by simpa [ErasedSatisfied, hFi] using hi)

theorem head_deletion_projection {v k m : ℕ} (hk : 0 < k)
    (F : Fin m → SplitClause v k) {σ : Assignment (v + 1)}
    (hσ : Satisfies σ (fun i => (clauseHeadEquiv hk).symm (F i))) :
    Fin.tail σ ∈ deletedSolutions Finset.univ F := by
  rw [mem_deletedSolutions]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  have hi := hσ i
  rw [← Fin.cons_self_tail σ, satisfies_head_split] at hi
  cases hFi : F i with
  | inl C => simpa [DeletedSatisfied, hFi] using hi
  | inr Q => trivial

theorem head_forced_reduction {v k m : ℕ} (hk : 0 < k) (F : Fin m → SplitClause v k)
    (hf : (0 : Fin (v + 1)) ∈ forcedVariables
      (restrictSolutions Finset.univ (fun i => (clauseHeadEquiv hk).symm (F i)))) :
    (deletedSolutions Finset.univ F).Nonempty ∧ ¬ (erasedSolutions Finset.univ F).Nonempty := by
  simp only [forcedVariables, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  obtain ⟨σ, hσ⟩ := hf.1
  have hsat : Satisfies σ (fun i => (clauseHeadEquiv hk).symm (F i)) :=
    ((mem_restrictSolutions _ _ _).mp hσ).2
  refine ⟨⟨Fin.tail σ, head_deletion_projection hk F hsat⟩, ?_⟩
  rintro ⟨τ, hτ⟩
  obtain ⟨b, hb⟩ := hf.2
  have hext (t : Bool) : Fin.cons t τ ∈
      restrictSolutions Finset.univ (fun i => (clauseHeadEquiv hk).symm (F i)) := by
    rw [mem_restrictSolutions]
    exact ⟨Finset.mem_univ _, head_erasure_extension hk F hτ t⟩
  have hfalse := hb _ (hext false)
  have htrue := hb _ (hext true)
  simp only [Fin.cons_zero] at hfalse htrue
  cases b <;> simp_all

theorem head_forced_indicator_le {v k m : ℕ} (hk : 0 < k) (F : Fin m → SplitClause v k) :
    (if (0 : Fin (v + 1)) ∈ forcedVariables
      (restrictSolutions Finset.univ (fun i => (clauseHeadEquiv hk).symm (F i)))
      then (1 : ℝ) else 0) ≤
      alive (deletedSolutions Finset.univ F) - alive (erasedSolutions Finset.univ F) := by
  split
  · rename_i h
    obtain ⟨hd, he⟩ := head_forced_reduction hk F h
    simp [alive, hd, he]
  · have h := alive_mono (erasedSolutions_subset Finset.univ F)
    linarith

theorem deletedSolutions_cons_inl {v k m : ℕ} (S : Finset (Assignment v))
    (C : ProperClause v k) (F : Fin m → SplitClause v k) :
    deletedSolutions S (Fin.cons (.inl C) F) = deletedSolutions (addClause S C) F := by
  ext σ
  simp only [mem_deletedSolutions, mem_addClause, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, DeletedSatisfied]
  tauto

theorem deletedSolutions_cons_inr {v k m : ℕ} (S : Finset (Assignment v))
    (Q : ProperClause v (k - 1)) (b : Bool) (F : Fin m → SplitClause v k) :
    deletedSolutions S (Fin.cons (.inr (Q, b)) F) = deletedSolutions S F := by
  ext σ
  simp only [mem_deletedSolutions, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, DeletedSatisfied, true_and]

theorem erasedSolutions_cons_inl {v k m : ℕ} (S : Finset (Assignment v))
    (C : ProperClause v k) (F : Fin m → SplitClause v k) :
    erasedSolutions S (Fin.cons (.inl C) F) = erasedSolutions (addClause S C) F := by
  ext σ
  simp only [mem_erasedSolutions, mem_addClause, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, ErasedSatisfied]
  tauto

theorem erasedSolutions_cons_inr {v k m : ℕ} (S : Finset (Assignment v))
    (Q : ProperClause v (k - 1)) (b : Bool) (F : Fin m → SplitClause v k) :
    erasedSolutions S (Fin.cons (.inr (Q, b)) F) = erasedSolutions (addClause S Q) F := by
  ext σ
  simp only [mem_erasedSolutions, mem_addClause, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, ErasedSatisfied]
  tauto

def deletedMean {v k : ℕ} (hk : 0 < k) (m : ℕ) (S : Finset (Assignment v)) : ℝ :=
  uniformMean (fun F : Formula (v + 1) k m =>
    alive (deletedSolutions S (fun i => clauseHeadSplit hk (F i))))

def erasedMean {v k : ℕ} (hk : 0 < k) (m : ℕ) (S : Finset (Assignment v)) : ℝ :=
  uniformMean (fun F : Formula (v + 1) k m =>
    alive (erasedSolutions S (fun i => clauseHeadSplit hk (F i))))

@[simp] theorem deletedMean_zero {v k : ℕ} (hk : 0 < k) (S : Finset (Assignment v)) :
    deletedMean hk 0 S = alive S := by
  have h (F : Formula (v + 1) k 0) :
      deletedSolutions S (fun i => clauseHeadSplit hk (F i)) = S := by
    ext σ
    simp
  simp only [deletedMean, h, uniformMean_const]

@[simp] theorem erasedMean_zero {v k : ℕ} (hk : 0 < k) (S : Finset (Assignment v)) :
    erasedMean hk 0 S = alive S := by
  have h (F : Formula (v + 1) k 0) :
      erasedSolutions S (fun i => clauseHeadSplit hk (F i)) = S := by
    ext σ
    simp
  simp only [erasedMean, h, uniformMean_const]

theorem deletedMean_succ {v k m : ℕ} (hk : 0 < k) (hkv : k ≤ v)
    (S : Finset (Assignment v)) :
    deletedMean hk (m + 1) S =
      (1 - (k : ℝ) / (v + 1)) * clauseAverage k (deletedMean hk m) S +
      ((k : ℝ) / (v + 1)) * deletedMean hk m S := by
  let : Nonempty (ProperClause v (k - 1)) := nonempty_properClause (by omega)
  unfold deletedMean
  rw [uniformMean_fin_succ]
  have hcons (C : ProperClause (v + 1) k) (F : Formula (v + 1) k m) :
      (fun i : Fin (m + 1) => clauseHeadSplit hk ((Fin.cons C F : Formula (v + 1) k (m + 1)) i)) =
        Fin.cons (clauseHeadSplit hk C) (fun i => clauseHeadSplit hk (F i)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  simp only [hcons]
  rw [clauseHead_mean hk hkv (fun X => uniformMean (fun F : Formula (v + 1) k m =>
    alive (deletedSolutions S (Fin.cons X (fun i => clauseHeadSplit hk (F i))))))]
  simp only [deletedSolutions_cons_inl, deletedSolutions_cons_inr,
    uniformMean_const]
  rfl

theorem erasedMean_succ {v k m : ℕ} (hk : 0 < k) (hkv : k ≤ v)
    (S : Finset (Assignment v)) :
    erasedMean hk (m + 1) S =
      (1 - (k : ℝ) / (v + 1)) * clauseAverage k (erasedMean hk m) S +
      ((k : ℝ) / (v + 1)) * clauseAverage (k - 1) (erasedMean hk m) S := by
  unfold erasedMean
  rw [uniformMean_fin_succ]
  have hcons (C : ProperClause (v + 1) k) (F : Formula (v + 1) k m) :
      (fun i : Fin (m + 1) => clauseHeadSplit hk ((Fin.cons C F : Formula (v + 1) k (m + 1)) i)) =
        Fin.cons (clauseHeadSplit hk C) (fun i => clauseHeadSplit hk (F i)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  simp only [hcons]
  rw [clauseHead_mean hk hkv (fun X => uniformMean (fun F : Formula (v + 1) k m =>
    alive (erasedSolutions S (Fin.cons X (fun i => clauseHeadSplit hk (F i))))))]
  simp only [erasedSolutions_cons_inl, erasedSolutions_cons_inr,
    uniformMean_const]
  rfl

theorem clauseAverage_binomialMean {v k : ℕ} (p : ℝ) (m : ℕ)
    (f : ℕ → Finset (Assignment v) → ℝ) (S : Finset (Assignment v)) :
    clauseAverage k (fun T => binomialMean p m (fun d => f d T)) S =
      binomialMean p m (fun d => clauseAverage k (f d) S) :=
  uniformMean_binomialMean p m _

theorem clauseAverage_survival {v k t : ℕ} (S : Finset (Assignment v)) :
    clauseAverage k (survival k t) S = survival k (t + 1) S :=
  (survival_succ S).symm

theorem clauseAverage_short_survival {n k t : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Assignment (n - 1))) :
    survival k (t + replacementBlock n k) S - replacementError n k ≤
      clauseAverage (k - 1) (survival k t) S := by
  have h := clauseAverage_iterate_mono (k := k) (m := t)
    (shorter_survival_replacement hk hn) S
  rw [clauseAverage_iterate_sub_const (by omega)] at h
  dsimp only at h
  rw [survival_add] at h
  have he : clauseAverage (k - 1) (survival k t) S =
      ((clauseAverage k)^[t] (survival (k - 1) 1)) S :=
    survival_shift (m := 1) (d := t) S
  rw [he]
  simpa using h

theorem deletedMean_eq_binomial {v k m : ℕ} (hk : 0 < k) (hkv : k ≤ v)
    (S : Finset (Assignment v)) :
    deletedMean hk m S = binomialMean ((k : ℝ) / (v + 1)) m
      (fun d => survival k (m - d) S) := by
  induction m generalizing S with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [deletedMean_succ hk hkv]
    have hfun : deletedMean hk m =
        (fun T : Finset (Assignment v) => binomialMean ((k : ℝ) / (v + 1)) m
          (fun d => survival k (m - d) T)) := funext ih
    rw [hfun, clauseAverage_binomialMean]
    change _ = (1 - (k : ℝ) / (v + 1)) * _ + ((k : ℝ) / (v + 1)) * _
    congr 1
    · congr 1
      apply binomialMean_congr
      intro d hd
      rw [clauseAverage_survival]
      congr 1
      omega
    · congr 1
      apply binomialMean_congr
      intro d _
      congr 1
      omega

theorem erasedMean_replacement {n k m : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Assignment (n - 1))) :
    binomialMean ((k : ℝ) / n) m (fun d =>
      survival k (m - d + replacementBlock n k * d) S -
        (d : ℝ) * replacementError n k) ≤ erasedMean (by omega : 0 < k) m S := by
  have hkn : k ≤ n - 1 := by omega
  have hshort : k - 1 ≤ n - 1 := by omega
  have hn1 : n - 1 + 1 = n := by omega
  have hp0 : 0 ≤ (k : ℝ) / n := by positivity
  have hp1 : (k : ℝ) / n ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (by omega : 0 < n))).mpr
    exact_mod_cast (by omega : k ≤ n)
  induction m generalizing S with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [erasedMean_succ (by omega) hkn]
    have hden : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hn1
    rw [hden]
    have hlong := clauseAverage_mono (k := k) ih S
    have hshorter := clauseAverage_mono (k := k - 1) ih S
    rw [clauseAverage_binomialMean] at hlong hshorter
    have ha : binomialMean ((k : ℝ) / n) m (fun d =>
        survival k (m + 1 - d + replacementBlock n k * d) S -
          (d : ℝ) * replacementError n k) ≤ clauseAverage k (erasedMean (by omega : 0 < k) m) S := by
      calc
        _ = binomialMean ((k : ℝ) / n) m (fun d => clauseAverage k
            (fun T => survival k (m - d + replacementBlock n k * d) T -
              (d : ℝ) * replacementError n k) S) := by
          apply binomialMean_congr
          intro d hd
          rw [clauseAverage_sub_const hkn, clauseAverage_survival]
          congr 2
          omega
        _ ≤ _ := hlong
    have hb : binomialMean ((k : ℝ) / n) m (fun d =>
        survival k (m + 1 - (d + 1) + replacementBlock n k * (d + 1)) S -
          ((d + 1 : ℕ) : ℝ) * replacementError n k) ≤
        clauseAverage (k - 1) (erasedMean (by omega : 0 < k) m) S := by
      apply le_trans _ hshorter
      apply binomialMean_mono hp0 hp1
      intro d _
      rw [clauseAverage_sub_const hshort]
      have h := clauseAverage_short_survival (t := m - d + replacementBlock n k * d) hk hn S
      have he : m + 1 - (d + 1) + replacementBlock n k * (d + 1) =
          m - d + replacementBlock n k * d + replacementBlock n k := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [he]
      push_cast
      linarith
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left hb hp0)

theorem replacementBlock_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 ≤ replacementBlock n k := by
  have hp : 0 < 2 * (k : ℝ) * replacementScale n k :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hk)) (replacementScale_pos hn)
  exact Nat.ceil_pos.mpr hp

theorem replacementError_nonneg (n k : ℕ) : 0 ≤ replacementError n k := by
  unfold replacementError replacementScale
  positivity

def headForcedMean (v k m : ℕ) : ℝ :=
  uniformMean (fun F : Formula (v + 1) k m =>
    if (0 : Fin (v + 1)) ∈ forcedVariables (restrictSolutions Finset.univ F)
      then (1 : ℝ) else 0)

theorem headForcedMean_le_difference {v k m : ℕ} (hk : 0 < k) :
    headForcedMean v k m ≤ deletedMean (v := v) hk m Finset.univ - erasedMean (v := v) hk m Finset.univ := by
  unfold headForcedMean deletedMean erasedMean
  rw [← uniformMean_sub]
  apply uniformMean_mono
  intro F
  have he : (fun i => (clauseHeadEquiv hk).symm (clauseHeadSplit hk (F i))) = F := by
    funext i
    exact (clauseHeadEquiv hk).symm_apply_apply (F i)
  have h := head_forced_indicator_le hk (fun i => clauseHeadSplit hk (F i))
  simpa only [he] using h

theorem headForcedMean_replacement {v k m : ℕ} (hk : 3 ≤ k) (hkv : k ≤ v) :
    headForcedMean v k m ≤
      binomialMean ((k : ℝ) / (v + 1)) m
        (replacementDifference (properSATProbability v k) (replacementBlock (v + 1) k) m) +
      ((m : ℝ) * ((k : ℝ) / (v + 1))) * replacementError (v + 1) k := by
  have hdel := deletedMean_eq_binomial (m := m) (by omega : 0 < k) hkv Finset.univ
  have her := erasedMean_replacement (n := v + 1) (m := m) hk (by omega) Finset.univ
  simp only [Nat.cast_add, Nat.cast_one] at her
  have hforced := headForcedMean_le_difference (v := v) (m := m) (by omega : 0 < k)
  rw [hdel] at hforced
  have hsub : (binomialMean ((k : ℝ) / (v + 1)) m (fun d => survival k (m - d)
      (Finset.univ : Finset (Assignment v)))) -
      binomialMean ((k : ℝ) / (v + 1)) m (fun d =>
        survival k (m - d + replacementBlock (v + 1) k * d)
          (Finset.univ : Finset (Assignment v)) -
          (d : ℝ) * replacementError (v + 1) k) =
      binomialMean ((k : ℝ) / (v + 1)) m
        (replacementDifference (properSATProbability v k) (replacementBlock (v + 1) k) m) +
      ((m : ℝ) * ((k : ℝ) / (v + 1))) * replacementError (v + 1) k := by
    rw [← binomialMean_sub]
    have hg : 1 ≤ replacementBlock (v + 1) k := replacementBlock_pos (by omega) (by omega)
    calc
      _ = binomialMean ((k : ℝ) / (v + 1)) m (fun d =>
          replacementDifference (properSATProbability v k) (replacementBlock (v + 1) k) m d +
            (d : ℝ) * replacementError (v + 1) k) := by
        apply binomialMean_congr
        intro d hd
        unfold replacementDifference
        rw [properSATProbability_eq_survival, properSATProbability_eq_survival]
        have he : m - d + replacementBlock (v + 1) k * d =
            m + (replacementBlock (v + 1) k - 1) * d := by
          have hh := Nat.sub_add_cancel hg
          have := congrArg (fun a : ℕ => a * d) hh
          simp only [Nat.add_mul, Nat.one_mul] at this
          omega
        rw [he]
        ring
      _ = _ := by rw [binomialMean_add, binomialMean_mul_const, binomialMean_id]
  rw [← hsub]
  linarith

theorem integrated_head_forcing {v k : ℕ} (hk : 3 ≤ k) (hkv : k ≤ v) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), headForcedMean v k j ≤
      (replacementBlock (v + 1) k : ℝ) * M * ((k : ℝ) / (v + 1)) +
      ((M + 1 : ℕ) : ℝ) * M * ((k : ℝ) / (v + 1)) * replacementError (v + 1) k := by
  have hp0 : 0 ≤ (k : ℝ) / (v + 1) := by positivity
  have hp1 : (k : ℝ) / (v + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (by omega : k ≤ v + 1)
  calc
    _ ≤ ∑ j ∈ Finset.range (M + 1),
        (binomialMean ((k : ℝ) / (v + 1)) j
          (replacementDifference (properSATProbability v k) (replacementBlock (v + 1) k) j) +
        ((j : ℝ) * ((k : ℝ) / (v + 1))) * replacementError (v + 1) k) :=
      Finset.sum_le_sum (fun _ _ => headForcedMean_replacement hk hkv)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add
      · exact binomial_replacement_sum_le hp0 hp1 (properSATProbability_antitone hkv)
          (fun j => properSATProbability_nonneg v k j) (fun j => properSATProbability_le_one v k j)
          (replacementBlock_pos (by omega) (by omega)) M
      · calc
          _ ≤ ∑ _j ∈ Finset.range (M + 1),
              ((M : ℝ) * ((k : ℝ) / (v + 1))) * replacementError (v + 1) k := by
            apply Finset.sum_le_sum
            intro j hj
            have hjM : (j : ℝ) ≤ M := by
              exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjM hp0)
              (replacementError_nonneg (v + 1) k)
          _ = _ := by simp; ring

def renameClause {n k : ℕ} (e : Fin n ≃ Fin n) (C : ProperClause n k) : ProperClause n k :=
  ⟨fun i => C.val (e i), by
    have h := Fintype.card_congr
      (e.subtypeEquivOfSubtype (p := fun i => (C.val i).isSome))
    simp only [Fintype.card_subtype] at h
    exact h.trans C.property⟩

def renameClauseEquiv {n k : ℕ} (e : Fin n ≃ Fin n) : ProperClause n k ≃ ProperClause n k where
  toFun := renameClause e
  invFun := renameClause e.symm
  left_inv C := by apply Subtype.ext; funext i; simp [renameClause]
  right_inv C := by apply Subtype.ext; funext i; simp [renameClause]

def renameAssignment {n : ℕ} (e : Fin n ≃ Fin n) (σ : Assignment n) : Assignment n :=
  fun i => σ (e i)

def renameFormula {n k m : ℕ} (e : Fin n ≃ Fin n) (F : Formula n k m) : Formula n k m :=
  fun i => renameClause e (F i)

def renameFormulaEquiv {n k m : ℕ} (e : Fin n ≃ Fin n) : Formula n k m ≃ Formula n k m :=
  Equiv.piCongrRight (fun _ => renameClauseEquiv e)

theorem renameFormulaEquiv_apply {n k m : ℕ} (e : Fin n ≃ Fin n) (F : Formula n k m) :
    renameFormulaEquiv e F = renameFormula e F := rfl

theorem satisfiesClause_rename {n k : ℕ} (e : Fin n ≃ Fin n) (σ : Assignment n)
    (C : ProperClause n k) :
    SatisfiesClause (renameAssignment e σ) (renameClause e C) ↔ SatisfiesClause σ C := by
  change (∃ i, C.val (e i) = some (σ (e i))) ↔ ∃ i, C.val i = some (σ i)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa using hi⟩

theorem satisfies_rename {n k m : ℕ} (e : Fin n ≃ Fin n) (σ : Assignment n)
    (F : Formula n k m) :
    Satisfies (renameAssignment e σ) (renameFormula e F) ↔ Satisfies σ F := by
  simp only [Satisfies, renameFormula, satisfiesClause_rename]

theorem satisfies_rename_inverse {n k m : ℕ} (e : Fin n ≃ Fin n) (σ : Assignment n)
    (F : Formula n k m) :
    Satisfies σ (renameFormula e F) ↔ Satisfies (renameAssignment e.symm σ) F := by
  have h := satisfies_rename e (renameAssignment e.symm σ) F
  have he : renameAssignment e (renameAssignment e.symm σ) = σ := by
    funext i
    exact congrArg σ (e.symm_apply_apply i)
  rw [he] at h
  exact h

theorem satisfiable_rename {n k m : ℕ} (e : Fin n ≃ Fin n) (F : Formula n k m) :
    Satisfiable (renameFormula e F) ↔ Satisfiable F := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨renameAssignment e.symm σ, (satisfies_rename_inverse e σ F).mp hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨renameAssignment e σ, (satisfies_rename e σ F).mpr hσ⟩

theorem mem_forced_formula {n k m : ℕ} (F : Formula n k m) (i : Fin n) :
    i ∈ forcedVariables (restrictSolutions Finset.univ F) ↔
      Satisfiable F ∧ ∃ b, ∀ σ, Satisfies σ F → σ i = b := by
  simp [forcedVariables, Finset.Nonempty, Satisfiable, Satisfies]

theorem forcedVariables_rename {n k m : ℕ} (e : Fin n ≃ Fin n) (F : Formula n k m) (i : Fin n) :
    i ∈ forcedVariables (restrictSolutions Finset.univ (renameFormula e F)) ↔
      e i ∈ forcedVariables (restrictSolutions Finset.univ F) := by
  rw [mem_forced_formula, mem_forced_formula, satisfiable_rename]
  constructor
  · rintro ⟨hS, b, hb⟩
    refine ⟨hS, b, fun σ hσ => ?_⟩
    exact hb (renameAssignment e σ) ((satisfies_rename e σ F).mpr hσ)
  · rintro ⟨hS, b, hb⟩
    refine ⟨hS, b, fun σ hσ => ?_⟩
    have h := hb (renameAssignment e.symm σ) ((satisfies_rename_inverse e σ F).mp hσ)
    simpa only [renameAssignment, Equiv.symm_apply_apply] using h

theorem forced_coordinate_mean {v k m : ℕ} (i : Fin (v + 1)) :
    uniformMean (fun F : Formula (v + 1) k m =>
      if i ∈ forcedVariables (restrictSolutions Finset.univ F) then (1 : ℝ) else 0) =
        headForcedMean v k m := by
  let e : Fin (v + 1) ≃ Fin (v + 1) := Equiv.swap 0 i
  calc
    _ = uniformMean (fun F : Formula (v + 1) k m =>
        if (0 : Fin (v + 1)) ∈ forcedVariables
          (restrictSolutions Finset.univ (renameFormula e F)) then (1 : ℝ) else 0) := by
      apply uniformMean_congr
      intro F
      simp only [forcedVariables_rename, e, Equiv.swap_apply_left]
    _ = _ := by
      have h := uniformMean_equiv (renameFormulaEquiv (n := v + 1) (k := k) (m := m) e)
        (fun F : Formula (v + 1) k m => if (0 : Fin (v + 1)) ∈ forcedVariables
          (restrictSolutions Finset.univ F) then (1 : ℝ) else 0)
      have heq : (fun F : Formula (v + 1) k m => if (0 : Fin (v + 1)) ∈ forcedVariables
          (restrictSolutions Finset.univ (renameFormula e F)) then (1 : ℝ) else 0) =
          (fun F : Formula (v + 1) k m => if (0 : Fin (v + 1)) ∈ forcedVariables
          (restrictSolutions Finset.univ (renameFormulaEquiv e F)) then (1 : ℝ) else 0) := by
        funext F
        apply ite_congr
        · rfl
        · intro _; rfl
        · intro _; rfl
      rw [heq]
      exact h

def forcedFractionMean (n k m : ℕ) : ℝ :=
  uniformMean (fun F : Formula n k m =>
    ((forcedVariables (restrictSolutions Finset.univ F)).card : ℝ) / n)

theorem forcedFractionMean_eq_head (v k m : ℕ) :
    forcedFractionMean (v + 1) k m = headForcedMean v k m := by
  have hc (F : Formula (v + 1) k m) :
      ((forcedVariables (restrictSolutions Finset.univ F)).card : ℝ) =
        ∑ i : Fin (v + 1), if i ∈ forcedVariables (restrictSolutions Finset.univ F)
          then (1 : ℝ) else 0 := by simp
  unfold forcedFractionMean
  simp_rw [hc, div_eq_mul_inv]
  rw [uniformMean_mul_const, uniformMean_sum]
  simp only [forced_coordinate_mean, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hv : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem integrated_forcing_finite {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), forcedFractionMean n k j ≤
      (replacementBlock n k : ℝ) * M * ((k : ℝ) / n) +
      ((M + 1 : ℕ) : ℝ) * M * ((k : ℝ) / n) * replacementError n k := by
  cases n with
  | zero => omega
  | succ v =>
    simp only [forcedFractionMean_eq_head]
    simpa only [Nat.cast_add, Nat.cast_one] using integrated_head_forcing hk (by omega) M

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Variance.lean
namespace OAI

/-!
Stopped satisfiable lifetimes, insertion delays, and the coordinate-omission
variance bound in terms of integrated forcing.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

theorem addClause_subset {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k) :
    addClause S C ⊆ S := Finset.filter_subset _ _

theorem addClause_mono {n k : ℕ} {S T : Finset (Assignment n)} (hST : S ⊆ T)
    (C : ProperClause n k) : addClause S C ⊆ addClause T C := by
  intro σ hσ
  rw [mem_addClause] at hσ ⊢
  exact ⟨hST hσ.1, hσ.2⟩

@[simp] theorem addClause_empty {n k : ℕ} (C : ProperClause n k) :
    addClause ∅ C = ∅ := by simp [addClause]

@[simp] theorem alive_empty {n : ℕ} : alive (∅ : Finset (Assignment n)) = 0 := by simp [alive]

@[simp] theorem survival_empty {n k m : ℕ} : survival k m (∅ : Finset (Assignment n)) = 0 := by
  rw [survival_eq_mean]
  have h (F : Formula n k m) : restrictSolutions ∅ F = ∅ := by simp [restrictSolutions]
  simp only [h, alive_empty, uniformMean_zero]

def lifetime {n : ℕ} (k : ℕ) : (m : ℕ) → Finset (Assignment n) → Formula n k m → ℝ
  | 0, _, _ => 0
  | m + 1, S, F => alive (addClause S (F 0)) +
      lifetime k m (addClause S (F 0)) (Fin.tail F)

@[simp] theorem lifetime_zero {n k : ℕ} (S : Finset (Assignment n)) (F : Formula n k 0) :
    lifetime k 0 S F = 0 := rfl

@[simp] theorem lifetime_cons {n k m : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k)
    (F : Formula n k m) : lifetime k (m + 1) S (Fin.cons C F) =
      alive (addClause S C) + lifetime k m (addClause S C) F := rfl

@[simp] theorem lifetime_empty {n k m : ℕ} (F : Formula n k m) : lifetime k m ∅ F = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [lifetime, ih]

theorem lifetime_nonneg {n k m : ℕ} (S : Finset (Assignment n)) (F : Formula n k m) :
    0 ≤ lifetime k m S F := by
  induction m generalizing S with
  | zero => exact le_rfl
  | succ m ih => exact add_nonneg (alive_nonneg _) (ih _ _)

theorem lifetime_le {n k m : ℕ} (S : Finset (Assignment n)) (F : Formula n k m) :
    lifetime k m S F ≤ m := by
  induction m generalizing S with
  | zero => simp [lifetime]
  | succ m ih =>
    simp only [lifetime, Nat.cast_add, Nat.cast_one]
    linarith [alive_le_one (addClause S (F 0)), ih (addClause S (F 0)) (Fin.tail F)]

theorem lifetime_mono {n k m : ℕ} {S T : Finset (Assignment n)} (hST : S ⊆ T)
    (F : Formula n k m) : lifetime k m S F ≤ lifetime k m T F := by
  induction m generalizing S T with
  | zero => exact le_rfl
  | succ m ih =>
    exact add_le_add (alive_mono (addClause_mono hST (F 0)))
      (ih (addClause_mono hST (F 0)) (Fin.tail F))

def lifetimeMean {n : ℕ} (k m : ℕ) (S : Finset (Assignment n)) : ℝ :=
  uniformMean (lifetime k m S)

def lifetimeVariance {n : ℕ} (k m : ℕ) (S : Finset (Assignment n)) : ℝ :=
  uniformVariance (lifetime k m S)

theorem lifetimeMean_succ {n k m : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    lifetimeMean k (m + 1) S = clauseAverage k (fun T => alive T + lifetimeMean k m T) S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  unfold lifetimeMean
  rw [uniformMean_fin_succ]
  simp only [lifetime_cons, uniformMean_add, uniformMean_const]
  simp only [clauseAverage, uniformMean_add]

theorem clauseAverage_sum {n k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Assignment n) → ℝ) (S : Finset (Assignment n)) :
    clauseAverage k (fun T => ∑ i ∈ s, f i T) S =
      ∑ i ∈ s, clauseAverage k (f i) S := uniformMean_sum s _

theorem lifetimeMean_eq_sum {n k m : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    lifetimeMean k m S = ∑ j ∈ Finset.range m, survival k (j + 1) S := by
  induction m generalizing S with
  | zero => exact uniformMean_zero
  | succ m ih =>
    rw [lifetimeMean_succ hkn]
    have hfun : (fun T : Finset (Assignment n) => alive T + lifetimeMean k m T) =
        fun T => ∑ j ∈ Finset.range (m + 1), survival k j T := by
      funext T
      rw [Finset.sum_range_succ', ih, survival_zero]
      ring
    rw [hfun, clauseAverage_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact clauseAverage_survival S

def killingChance {n : ℕ} (k : ℕ) (S : Finset (Assignment n)) : ℝ :=
  alive S - survival k 1 S

theorem killingChance_nonneg {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    0 ≤ killingChance k S := by
  have h := survival_antitone hkn S (Nat.zero_le 1)
  exact sub_nonneg.mpr h

theorem killingChance_le_one {n k : ℕ} (S : Finset (Assignment n)) : killingChance k S ≤ 1 := by
  unfold killingChance
  linarith [alive_le_one S, survival_nonneg (k := k) (m := 1) S]

theorem killingChance_eq_mean {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    killingChance k S = uniformMean (fun C : ProperClause n k => alive S - alive (addClause S C)) := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  rw [uniformMean_sub, uniformMean_const]
  rfl

theorem killingChance_eq_probability {n k : ℕ} (hkn : k ≤ n) {S : Finset (Assignment n)}
    (hS : S.Nonempty) :
    killingChance k S = uniformProbability (fun C : ProperClause n k => KillsSolutions S C) := by
  rw [singleUNSAT_eq hkn]
  simp [killingChance, alive, hS]

theorem survival_le_geometric {n k d : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    survival k d S ≤ (1 - killingChance k S) ^ d := by
  by_cases hS : S.Nonempty
  · have h := blockUNSAT_lower (g := d) hkn S
    rw [blockUNSAT_eq hkn, ← killingChance_eq_probability hkn hS] at h
    linarith
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    rw [survival_empty]
    exact pow_nonneg (sub_nonneg.mpr (killingChance_le_one ∅)) _

def insertionDelay {n : ℕ} (k m : ℕ) (S : Finset (Assignment n))
    (C : ProperClause n k) (F : Formula n k m) : ℝ :=
  (alive S + lifetime k m S F) - (alive (addClause S C) + lifetime k m (addClause S C) F)

def insertionSecond {n : ℕ} (k m : ℕ) (S : Finset (Assignment n)) : ℝ :=
  uniformMean (fun C : ProperClause n k => uniformMean (fun F : Formula n k m =>
    insertionDelay k m S C F ^ 2))

theorem insertionDelay_zero {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k)
    (F : Formula n k 0) : insertionDelay k 0 S C F = alive S - alive (addClause S C) := by
  simp [insertionDelay]

theorem insertionDelay_cons {n k m : ℕ} (S : Finset (Assignment n)) (C D : ProperClause n k)
    (F : Formula n k m) : insertionDelay k (m + 1) S C (Fin.cons D F) =
      alive S - alive (addClause S C) + insertionDelay k m (addClause S D) C F := by
  simp only [insertionDelay, lifetime_cons, addClause_comm S C D]
  ring

theorem pivot_sq {n k : ℕ} (S : Finset (Assignment n)) (C : ProperClause n k) :
    (alive S - alive (addClause S C)) ^ 2 = alive S - alive (addClause S C) := by
  have hsub := alive_mono (addClause_subset S C)
  unfold alive at hsub ⊢
  split_ifs at hsub ⊢ <;> norm_num at *

theorem insertionDelay_cross {n k m : ℕ} {S T : Finset (Assignment n)} (hTS : T ⊆ S)
    (C : ProperClause n k) (F : Formula n k m) :
    (alive S - alive (addClause S C)) * insertionDelay k m T C F =
      (alive S - alive (addClause S C)) * (alive T + lifetime k m T F) := by
  by_cases hzero : alive S - alive (addClause S C) = 0
  · rw [hzero, zero_mul, zero_mul]
  · have he : addClause S C = ∅ := by
      by_contra hn
      have hSC := Finset.nonempty_iff_ne_empty.mpr hn
      have hS := hSC.mono (addClause_subset S C)
      simp [alive, hSC, hS] at hzero
    have hf : addClause T C = ∅ := Finset.subset_empty.mp (by
      rw [← he]
      exact addClause_mono hTS C)
    simp [insertionDelay, hf]

theorem insertionDelay_cons_sq {n k m : ℕ} (S : Finset (Assignment n)) (C D : ProperClause n k)
    (F : Formula n k m) : insertionDelay k (m + 1) S C (Fin.cons D F) ^ 2 =
      insertionDelay k m (addClause S D) C F ^ 2 + (alive S - alive (addClause S C)) +
      2 * (alive S - alive (addClause S C)) *
        (alive (addClause S D) + lifetime k m (addClause S D) F) := by
  rw [insertionDelay_cons]
  have h := insertionDelay_cross (addClause_subset S D) C F
  have hs := pivot_sq S C
  nlinarith [hs, h]

theorem insertionSecond_zero {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    insertionSecond k 0 S = killingChance k S := by
  rw [killingChance_eq_mean hkn]
  unfold insertionSecond
  apply uniformMean_congr
  intro C
  simp only [insertionDelay_zero, pivot_sq, uniformMean_const]

theorem insertionSecond_succ {n k m : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    insertionSecond k (m + 1) S = clauseAverage k (insertionSecond k m) S +
      killingChance k S * (1 + 2 * lifetimeMean k (m + 1) S) := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  unfold insertionSecond
  simp_rw [uniformMean_fin_succ, insertionDelay_cons_sq, uniformMean_add,
    uniformMean_const_mul, uniformMean_const]
  rw [uniformMean_comm (fun C D => uniformMean
    (fun F : Formula n k m => insertionDelay k m (addClause S D) C F ^ 2))]
  rw [← killingChance_eq_mean hkn]
  have hmean : (uniformMean fun D : ProperClause n k =>
      alive (addClause S D) + uniformMean (lifetime k m (addClause S D))) =
      lifetimeMean k (m + 1) S := (lifetimeMean_succ hkn S).symm
  simp_rw [uniformMean_add, uniformMean_const]
  simp only [uniformMean_add] at hmean
  rw [hmean]
  simp only [uniformMean_mul_const, uniformMean_const_mul,
    ← killingChance_eq_mean hkn]
  dsimp only [clauseAverage]
  ring

theorem killing_geometric_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℕ) :
    q * ∑ j ∈ Finset.range t, (1 - q)^j ≤ min ((t : ℝ) * q) 1 := by
  have hgeom : q * ∑ j ∈ Finset.range t, (1 - q)^j = 1 - (1 - q)^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  apply le_min
  · calc
      _ ≤ q * ∑ _j ∈ Finset.range t, (1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
          pow_le_one₀ (by linarith) (by linarith))) hq0
      _ = _ := by simp; ring
  · rw [hgeom]
    linarith [pow_nonneg (sub_nonneg.mpr hq1) t]

def truncatedKilling {n : ℕ} (k M : ℕ) (S : Finset (Assignment n)) : ℝ :=
  min ((M : ℝ) * killingChance k S) 1

theorem pivotal_local_bound {n k m M : ℕ} (hkn : k ≤ n) (hm : m + 1 ≤ M)
    (S : Finset (Assignment n)) :
    killingChance k S * (1 + 2 * lifetimeMean k m S) ≤ 2 * truncatedKilling k M S := by
  have hq0 := killingChance_nonneg hkn S
  have hq1 := killingChance_le_one (k := k) S
  have hsum : 1 + lifetimeMean k m S ≤
      ∑ j ∈ Finset.range (m + 1), (1 - killingChance k S)^j := by
    rw [lifetimeMean_eq_sum hkn, Finset.sum_range_succ']
    simp only [pow_zero]
    simpa only [add_comm] using add_le_add_left
      (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range m) =>
        survival_le_geometric (d := j + 1) hkn S)) 1
  have hgeom := killing_geometric_sum hq0 hq1 (m + 1)
  have hmin : min (((m + 1 : ℕ) : ℝ) * killingChance k S) 1 ≤ truncatedKilling k M S := by
    exact min_le_min (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hq0) le_rfl
  have hh := mul_le_mul_of_nonneg_left hsum hq0
  nlinarith

def occupation {n : ℕ} (k : ℕ) (f : Finset (Assignment n) → ℝ) :
    ℕ → Finset (Assignment n) → ℝ
  | 0, _ => 0
  | m + 1, S => f S + clauseAverage k (occupation k f m) S

theorem occupation_eq_sum {n k m : ℕ} (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) :
    occupation k f m S = ∑ j ∈ Finset.range m, ((clauseAverage k)^[j] f) S := by
  induction m generalizing S with
  | zero => simp [occupation]
  | succ m ih =>
    simp only [occupation]
    have he : occupation k f m = fun T => ∑ j ∈ Finset.range m, ((clauseAverage k)^[j] f) T :=
      funext ih
    rw [he, clauseAverage_sum, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    ring

theorem occupation_nonneg {n k m : ℕ} {f : Finset (Assignment n) → ℝ}
    (hf : ∀ S, 0 ≤ f S) (S : Finset (Assignment n)) : 0 ≤ occupation k f m S := by
  induction m generalizing S with
  | zero => exact le_rfl
  | succ m ih => exact add_nonneg (hf S) (uniformMean_nonneg (fun C => ih _))

theorem insertionSecond_le_occupation {n k m M : ℕ} (hkn : k ≤ n) (hm : m + 1 ≤ M)
    (S : Finset (Assignment n)) :
    insertionSecond k m S ≤ 2 * occupation k (truncatedKilling k M) (m + 1) S := by
  induction m generalizing S with
  | zero =>
    rw [insertionSecond_zero hkn]
    have hp := pivotal_local_bound (m := 0) hkn hm S
    simpa [occupation, clauseAverage, uniformMean_zero, lifetimeMean, lifetime, uniformMean] using hp
  | succ m ih =>
    rw [insertionSecond_succ hkn, occupation]
    have hp := pivotal_local_bound (m := m + 1) hkn hm S
    have havg := clauseAverage_mono (k := k) (fun T => ih (by omega) T) S
    change clauseAverage k (insertionSecond k m) S ≤
      uniformMean (fun C : ProperClause n k => 2 * occupation k (truncatedKilling k M) (m + 1)
        (addClause S C)) at havg
    rw [uniformMean_const_mul] at havg
    change clauseAverage k (insertionSecond k m) S ≤
      2 * clauseAverage k (occupation k (truncatedKilling k M) (m + 1)) S at havg
    linarith

theorem uniformVariance_const_add {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) : uniformVariance (fun a => c + f a) = uniformVariance f := by
  unfold uniformVariance
  rw [uniformMean_add, uniformMean_const]
  apply uniformMean_congr
  intro a
  congr 1
  ring

theorem uniformVariance_product {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → ℝ) :
    uniformVariance (fun p : α × β => f p.1 p.2) =
      uniformMean (fun a => uniformVariance (f a)) +
        uniformVariance (fun a => uniformMean (f a)) := by
  simp only [uniformVariance_eq, uniformMean_prod, uniformMean_sub]
  ring

theorem uniformVariance_fin_succ {α : Type*} [Fintype α] [Nonempty α] {m : ℕ}
    (f : (Fin (m + 1) → α) → ℝ) :
    uniformVariance f = uniformMean (fun C => uniformVariance (fun F : Fin m → α =>
      f (Fin.cons C F))) + uniformVariance (fun C => uniformMean (fun F : Fin m → α =>
      f (Fin.cons C F))) := by
  simp only [uniformVariance_eq, uniformMean_fin_succ, uniformMean_sub]
  ring

theorem lifetimeVariance_succ_le {n k m : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    lifetimeVariance k (m + 1) S ≤
      clauseAverage k (lifetimeVariance k m) S + insertionSecond k m S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  unfold lifetimeVariance
  rw [uniformVariance_fin_succ]
  simp only [lifetime_cons, uniformVariance_const_add]
  apply add_le_add le_rfl
  let c := alive S + lifetimeMean k m S
  calc
    _ ≤ uniformMean (fun C : ProperClause n k =>
        (uniformMean (fun F : Formula n k m =>
          alive (addClause S C) + lifetime k m (addClause S C) F) - c)^2) :=
        uniformVariance_le_sq_dist _ c
    _ ≤ insertionSecond k m S := by
      apply uniformMean_mono
      intro C
      have h := uniformMean_sq_ge (fun F : Formula n k m => insertionDelay k m S C F)
      have he : uniformMean (fun F : Formula n k m => insertionDelay k m S C F) =
          c - uniformMean (fun F : Formula n k m =>
            alive (addClause S C) + lifetime k m (addClause S C) F) := by
        simp only [insertionDelay, uniformMean_sub, uniformMean_add, uniformMean_const,
          c, lifetimeMean]
      rw [he] at h
      nlinarith

theorem clauseAverage_const_mul {n k : ℕ} (c : ℝ) (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) :
    clauseAverage k (fun T => c * f T) S = c * clauseAverage k f S :=
  uniformMean_const_mul c _

theorem lifetimeVariance_le_occupation {n k m M : ℕ} (hkn : k ≤ n) (hm : m ≤ M)
    (S : Finset (Assignment n)) :
    lifetimeVariance k m S ≤ 2 * m * occupation k (truncatedKilling k M) m S := by
  induction m generalizing S with
  | zero => simp [lifetimeVariance, lifetime, uniformVariance, uniformMean]
  | succ m ih =>
    have hv := lifetimeVariance_succ_le (m := m) hkn S
    have hi := insertionSecond_le_occupation hkn hm S
    have havg := clauseAverage_mono (k := k) (fun T => ih (by omega) T) S
    rw [clauseAverage_const_mul] at havg
    have hq : 0 ≤ truncatedKilling k M S :=
      le_min (mul_nonneg (Nat.cast_nonneg _) (killingChance_nonneg hkn S)) zero_le_one
    have he : occupation k (truncatedKilling k M) (m + 1) S =
        truncatedKilling k M S + clauseAverage k (occupation k (truncatedKilling k M) m) S := rfl
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hq]

theorem killingChance_eq_killingProbability {n k : ℕ} (hkn : k ≤ n)
    (S : Finset (Assignment n)) : killingChance k S = killingProbability k S := by
  by_cases hS : S.Nonempty
  · rw [killingChance_eq_probability hkn hS]
    simp [killingProbability, hS]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [killingChance]

def forcedFraction {n : ℕ} (S : Finset (Assignment n)) : ℝ :=
  ((forcedVariables S).card : ℝ) / n

theorem forcedFraction_nonneg {n : ℕ} (S : Finset (Assignment n)) : 0 ≤ forcedFraction S := by
  unfold forcedFraction
  positivity

theorem forcedFraction_le_one {n : ℕ} (S : Finset (Assignment n)) : forcedFraction S ≤ 1 := by
  by_cases hn : n = 0
  · simp [forcedFraction, hn]
  · rw [forcedFraction, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)]
    exact_mod_cast (show (forcedVariables S).card ≤ n by simpa using Finset.card_le_univ (forcedVariables S))

theorem killingChance_le_forced_pow {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (S : Finset (Assignment n)) : killingChance k S ≤ forcedFraction S ^ k := by
  rw [killingChance_eq_killingProbability hkn, killingProbability_eq hk]
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hbn : (forcedVariables S).card ≤ n := by simpa using Finset.card_le_univ (forcedVariables S)
  have h := killFraction_le_pow hbn hkn hn
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold forcedFraction
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hn)
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem truncatedKilling_le_forced {n k M : ℕ} {L : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hL : 1 ≤ L) (hM : (M : ℝ) ≤ L * n)
    (S : Finset (Assignment n)) :
    truncatedKilling k M S ≤ L * replacementScale n k * forcedFraction S := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have ha := replacementScale_pos (k := k) hn
  have hr := forcedFraction_nonneg S
  have ht : 0 ≤ replacementScale n k * forcedFraction S := mul_nonneg ha.le hr
  by_cases hsmall : replacementScale n k * forcedFraction S ≤ 1
  · calc
      truncatedKilling k M S ≤ (M : ℝ) * killingChance k S := min_le_left _ _
      _ ≤ (L * n) * forcedFraction S ^ k :=
        mul_le_mul hM (killingChance_le_forced_pow hk hkn S)
          (killingChance_nonneg hkn S) (by positivity)
      _ = L * (replacementScale n k * forcedFraction S)^k := by
        rw [mul_pow, replacementScale_pow hn hk]
        ring
      _ ≤ L * (replacementScale n k * forcedFraction S) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have he : (replacementScale n k * forcedFraction S)^k =
            (replacementScale n k * forcedFraction S)^(k - 1) *
              (replacementScale n k * forcedFraction S) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [he]
        exact mul_le_of_le_one_left ht (pow_le_one₀ ht hsmall)
      _ = _ := by ring
  · calc
      truncatedKilling k M S ≤ 1 := min_le_right _ _
      _ ≤ L * (replacementScale n k * forcedFraction S) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) ht]
      _ = _ := by ring

theorem clauseAverage_iterate_eq_mean {n k m : ℕ} (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) :
    ((clauseAverage k)^[m] f) S = uniformMean (fun F : Formula n k m =>
      f (restrictSolutions S F)) := by
  induction m generalizing S with
  | zero =>
    simp only [Function.iterate_zero, id_eq, restrictSolutions_zero, uniformMean_const]
  | succ m ih =>
    rw [Function.iterate_succ_apply', uniformMean_fin_succ]
    change uniformMean (fun C : ProperClause n k =>
      ((clauseAverage k)^[m] f) (addClause S C)) = _
    apply uniformMean_congr
    intro C
    rw [ih]
    apply uniformMean_congr
    intro F
    rw [restrictSolutions_cons]

theorem occupation_forced_eq {n k m : ℕ} :
    occupation k (forcedFraction (n := n)) m Finset.univ =
      ∑ j ∈ Finset.range m, forcedFractionMean n k j := by
  rw [occupation_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact clauseAverage_iterate_eq_mean _ _

theorem occupation_mono {n k m : ℕ} {f g : Finset (Assignment n) → ℝ}
    (hfg : ∀ S, f S ≤ g S) (S : Finset (Assignment n)) :
    occupation k f m S ≤ occupation k g m S := by
  rw [occupation_eq_sum, occupation_eq_sum]
  exact Finset.sum_le_sum fun _ _ => clauseAverage_iterate_mono hfg S

theorem occupation_const_mul {n k m : ℕ} (c : ℝ) (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) :
    occupation k (fun T => c * f T) m S = c * occupation k f m S := by
  induction m generalizing S with
  | zero => simp [occupation]
  | succ m ih =>
    simp only [occupation]
    have he : occupation k (fun T => c * f T) m = fun T => c * occupation k f m T := funext ih
    rw [he, clauseAverage_const_mul]
    ring

theorem lifetimeVariance_forcing_bound {n k M : ℕ} {L : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hL : 1 ≤ L) (hM : (M : ℝ) ≤ L * n) :
    lifetimeVariance k M (Finset.univ : Finset (Assignment n)) ≤
      (2 * M * L * replacementScale n k) *
        ∑ j ∈ Finset.range M, forcedFractionMean n k j := by
  have hv := lifetimeVariance_le_occupation hkn (le_refl M) (Finset.univ : Finset (Assignment n))
  have ho := occupation_mono (k := k) (m := M)
    (fun S => truncatedKilling_le_forced hk hkn hL hM S) Finset.univ
  rw [occupation_const_mul, occupation_forced_eq] at ho
  have hmul := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ 2 * M)
  nlinarith

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Concentration.lean
namespace OAI

/-!
Normalized capped centers and polynomial concentration of the proper-clause
satisfiability probability.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def capMultiplier (k : ℕ) : ℕ := 2^(k + 1)

def mainCap (n k : ℕ) : ℕ := capMultiplier k * n

def center (n k : ℕ) : ℝ :=
  lifetimeMean k (mainCap n k) (Finset.univ : Finset (Assignment n)) / n

def varianceConstant (k : ℕ) : ℝ :=
  2 * (capMultiplier k : ℝ)^3 * k * (2 * k + capMultiplier k + 2)

theorem capMultiplier_pos (k : ℕ) : 0 < capMultiplier k := by
  unfold capMultiplier
  positivity

theorem replacementBlock_le {n k : ℕ} (hn : 1 ≤ n) :
    (replacementBlock n k : ℝ) ≤ (2 * k + 1) * replacementScale n k := by
  have ha := replacementScale_one_le (k := k) hn
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * (k : ℝ) * replacementScale n k by positivity)
  change (replacementBlock n k : ℝ) < 2 * k * replacementScale n k + 1 at hc
  nlinarith

theorem replacementError_mul {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (n : ℝ) * replacementError n k = replacementScale n k := by
  have ha := replacementScale_pos (k := k) hn
  have hp : replacementScale n k ^ (k - 1) * replacementScale n k = (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk, replacementScale_pow hn hk]
  unfold replacementError
  rw [inv_pow]
  rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (ne_of_gt ha))]
  nlinarith [hp]

theorem integrated_forcing_capped {n k L : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    ∑ j ∈ Finset.range (L * n), forcedFractionMean n k j ≤
      ((L : ℝ) * k * (2 * k + L + 2)) * replacementScale n k := by
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have h := integrated_forcing_finite hk hn (L * n)
  have hpartial : (∑ j ∈ Finset.range (L * n), forcedFractionMean n k j) ≤
      ∑ j ∈ Finset.range (L * n + 1), forcedFractionMean n k j := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (uniformMean_nonneg (fun _ => by positivity))
  have heps := replacementError_mul (k := k) hn0 (by omega)
  have hg := replacementBlock_le (k := k) (by omega : 1 ≤ n)
  have ha := replacementScale_pos (k := k) hn0
  have he0 := replacementError_nonneg n k
  have hclean : (replacementBlock n k : ℝ) * ((L * n : ℕ) : ℝ) * ((k : ℝ) / n) +
      ((L * n + 1 : ℕ) : ℝ) * ((L * n : ℕ) : ℝ) * ((k : ℝ) / n) * replacementError n k =
      (L : ℝ) * k * replacementBlock n k +
        ((L : ℝ) * n + 1) * L * k * replacementError n k := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    field_simp
  rw [hclean] at h
  have he : replacementError n k ≤ replacementScale n k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) he0]
  have hg' := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ L * k)
  have he' := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ L * k)
  have hp : ((L : ℝ) * n + 1) * L * k * replacementError n k =
      (L : ℝ)^2 * k * replacementScale n k + L * k * replacementError n k := by
    nlinarith [congrArg (fun x : ℝ => (L : ℝ)^2 * k * x) heps]
  rw [hp] at h
  nlinarith

theorem variance_capped {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    lifetimeVariance k (mainCap n k) (Finset.univ : Finset (Assignment n)) ≤
      varianceConstant k * n * replacementScale n k ^ 2 := by
  have hL : (1 : ℝ) ≤ capMultiplier k := by exact_mod_cast capMultiplier_pos k
  have hv := lifetimeVariance_forcing_bound (n := n) (k := k) (M := mainCap n k)
    (L := capMultiplier k) (by omega) (by omega) hL (by simp [mainCap])
  have hf := integrated_forcing_capped (L := capMultiplier k) hk hn
  have hmul := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 2 * (mainCap n k : ℝ) * capMultiplier k * replacementScale n k by
      have ha := replacementScale_pos (k := k) (by omega : 0 < n)
      positivity)
  apply hv.trans
  exact hmul.trans_eq (by simp only [mainCap, Nat.cast_mul, varianceConstant]; ring)

theorem uniform_chebyshev {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {t : ℝ} (ht : 0 < t) :
    uniformProbability (fun a => t ≤ |f a - uniformMean f|) ≤ uniformVariance f / t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), uniformProbability_eq_mean, ← uniformMean_mul_const]
  apply uniformMean_mono
  intro a
  by_cases h : t ≤ |f a - uniformMean f|
  · simp only [if_pos h, one_mul]
    nlinarith [sq_abs (f a - uniformMean f)]
  · simp only [if_neg h, zero_mul]
    exact sq_nonneg _

theorem alive_univ (n : ℕ) : alive (Finset.univ : Finset (Assignment n)) = 1 := by
  simp [alive]

theorem uniformProbability_fin_succ {α : Type*} [Fintype α] {m : ℕ}
    (p : (Fin (m + 1) → α) → Prop) :
    uniformProbability p = uniformMean (fun C : α => uniformProbability
      (fun F : Fin m → α => p (Fin.cons C F))) := by
  rw [uniformProbability_eq_mean, uniformMean_fin_succ]
  apply uniformMean_congr
  intro C
  exact (uniformProbability_eq_mean _).symm

theorem lifetime_tail_probability {n k m M : ℕ} (hkn : k ≤ n) (hm : m ≤ M)
    (S : Finset (Assignment n)) :
    uniformProbability (fun F : Formula n k M => S.Nonempty ∧ (m : ℝ) ≤ lifetime k M S F) =
      survival k m S := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  induction m generalizing M S with
  | zero =>
    rw [uniformProbability_eq_mean, survival_zero]
    have he : (fun F : Formula n k M => if S.Nonempty ∧ (0 : ℝ) ≤ lifetime k M S F
        then (1 : ℝ) else 0) = fun _ => alive S := by
      funext F
      simp only [and_iff_left (lifetime_nonneg S F), alive]
    simp only [Nat.cast_zero, he, uniformMean_const]
  | succ m ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [uniformProbability_fin_succ]
      have he (C : ProperClause n k) (F : Formula n k M) :
          (S.Nonempty ∧ ((m + 1 : ℕ) : ℝ) ≤ lifetime k (M + 1) S (Fin.cons C F)) ↔
          (addClause S C).Nonempty ∧ (m : ℝ) ≤ lifetime k M (addClause S C) F := by
        rw [lifetime_cons, Nat.cast_add, Nat.cast_one]
        by_cases hC : (addClause S C).Nonempty
        · have hS : S.Nonempty := hC.mono (addClause_subset S C)
          simp only [hS, hC, alive, ite_true, true_and]
          constructor <;> intro h <;> linarith
        · have hempty : addClause S C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
          simp only [hempty, alive_empty, lifetime_empty, add_zero, Finset.not_nonempty_empty,
            false_and]
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          constructor
          · rintro ⟨_, hh⟩; linarith
          · exact False.elim
      rw [survival_succ]
      apply uniformMean_congr
      intro C
      exact (uniformProbability_congr (he C)).trans (ih (M := M) (by omega) (addClause S C))

theorem properSATProbability_eq_lifetime_tail {n k m M : ℕ} (hkn : k ≤ n) (hm : m ≤ M) :
    properSATProbability n k m = uniformProbability (fun F : Formula n k M =>
      (m : ℝ) ≤ lifetime k M Finset.univ F) := by
  rw [properSATProbability_eq_survival, ← lifetime_tail_probability hkn hm]
  congr 1
  funext F
  simp

def delta (k : ℕ) : ℝ := ((k : ℝ) - 2) / (4 * k)

def eta (k : ℕ) : ℝ := ((k : ℝ) - 2) / (2 * k)

def fluctuationWindow (n k : ℕ) : ℝ := (n : ℝ) ^ (1 - delta k)

def concentrationError (n k : ℕ) : ℝ := varianceConstant k * (n : ℝ) ^ (-eta k)

theorem delta_pos {k : ℕ} (hk : 3 ≤ k) : 0 < delta k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold delta
  exact div_pos (by linarith) (by positivity)

theorem delta_lt_half {k : ℕ} (hk : 3 ≤ k) : delta k < 1 / 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [delta, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * k)]
  linarith

theorem eta_eq_twice_delta (k : ℕ) : eta k = 2 * delta k := by
  unfold eta delta
  ring

theorem varianceConstant_nonneg (k : ℕ) : 0 ≤ varianceConstant k := by
  unfold varianceConstant
  positivity

theorem fluctuationWindow_pos {n k : ℕ} (hn : 0 < n) : 0 < fluctuationWindow n k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem concentrationError_nonneg (n k : ℕ) : 0 ≤ concentrationError n k :=
  mul_nonneg (varianceConstant_nonneg k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem variance_window_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (n : ℝ) * replacementScale n k ^ 2 =
      fluctuationWindow n k ^ 2 * (n : ℝ)^(-eta k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hexp : 1 + (1 / (k : ℝ)) * 2 = (1 - delta k) * 2 + -eta k := by
    unfold delta eta
    field_simp
    ring
  calc
    _ = (n : ℝ)^(1 + (1 / (k : ℝ)) * 2) := by
      rw [Real.rpow_add hn', Real.rpow_one, Real.rpow_mul hn'.le, Real.rpow_two]
      rfl
    _ = (n : ℝ)^((1 - delta k) * 2 + -eta k) := by rw [hexp]
    _ = _ := by
      rw [Real.rpow_add hn', Real.rpow_mul hn'.le, Real.rpow_two]
      rfl

theorem concentration_capped {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    uniformProbability (fun F : Formula n k (mainCap n k) =>
      fluctuationWindow n k ≤ |lifetime k (mainCap n k) Finset.univ F -
        (n : ℝ) * center n k|) ≤ concentrationError n k := by
  let : Nonempty (ProperClause n k) := nonempty_properClause (by omega)
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn0
  have hm : (n : ℝ) * center n k = lifetimeMean k (mainCap n k) (Finset.univ : Finset (Assignment n)) := by
    unfold center
    field_simp
  rw [hm]
  have h := uniform_chebyshev (lifetime k (mainCap n k) (Finset.univ : Finset (Assignment n)))
    (fluctuationWindow_pos (k := k) hn0)
  apply h.trans
  have hv := div_le_div_of_nonneg_right (variance_capped hk hn)
    (sq_nonneg (fluctuationWindow n k))
  apply hv.trans_eq
  have hid := variance_window_identity (k := k) hn0 (by omega)
  unfold concentrationError
  calc
    _ = varianceConstant k * ((n : ℝ) * replacementScale n k^2) / fluctuationWindow n k^2 := by ring
    _ = _ := by
      rw [hid]
      field_simp [ne_of_gt (fluctuationWindow_pos (k := k) hn0)]

theorem center_nonneg (n k : ℕ) : 0 ≤ center n k := by
  unfold center lifetimeMean
  exact div_nonneg (uniformMean_nonneg (fun F => lifetime_nonneg _ F)) (Nat.cast_nonneg _)

theorem center_le_capMultiplier {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    center n k ≤ capMultiplier k := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  have h := uniformMean_mono (fun F : Formula n k (mainCap n k) => lifetime_le Finset.univ F)
  rw [uniformMean_const] at h
  unfold center lifetimeMean
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  simpa [mainCap] using h

theorem properSATProbability_center_upper {n k m : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (hm : m ≤ mainCap n k)
    (hgap : (n : ℝ) * center n k + fluctuationWindow n k ≤ m) :
    properSATProbability n k m ≤ concentrationError n k := by
  rw [properSATProbability_eq_lifetime_tail (by omega) hm]
  apply (uniformProbability_mono (fun F hF => ?_)).trans (concentration_capped hk hn)
  exact le_trans (by linarith) (le_abs_self _)

theorem properSATProbability_center_lower {n k m : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (hm : m ≤ mainCap n k)
    (hgap : (m : ℝ) + fluctuationWindow n k ≤ (n : ℝ) * center n k) :
    1 - concentrationError n k ≤ properSATProbability n k m := by
  let : Nonempty (ProperClause n k) := nonempty_properClause (by omega)
  rw [properSATProbability_eq_lifetime_tail (by omega) hm]
  have h := uniformProbability_mono (p := fun F : Formula n k (mainCap n k) =>
    ¬ (m : ℝ) ≤ lifetime k (mainCap n k) Finset.univ F)
    (q := fun F => fluctuationWindow n k ≤
      |lifetime k (mainCap n k) Finset.univ F - (n : ℝ) * center n k|) (fun F hF => by
        have hh : lifetime k (mainCap n k) Finset.univ F < m := lt_of_not_ge hF
        exact le_trans (by linarith) (neg_le_abs _))
  rw [uniformProbability_not] at h
  linarith [concentration_capped hk hn]

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/CenterBounds.lean
namespace OAI

/-!
Finite union bounds, a matching criterion for satisfiability, and positive finite
bounds for the normalized centers.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

theorem uniformProbability_exists_le {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) :
    uniformProbability (fun a => ∃ b, p a b) ≤ ∑ b, uniformProbability (fun a => p a b) := by
  simp only [uniformProbability_eq_mean]
  rw [← uniformMean_sum]
  apply uniformMean_mono
  intro a
  by_cases h : ∃ b, p a b
  · obtain ⟨b, hb⟩ := h
    rw [if_pos ⟨b, hb⟩]
    calc
      1 = (if p a b then (1 : ℝ) else 0) := (if_pos hb).symm
      _ ≤ ∑ b, if p a b then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun b => if p a b then (1 : ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun b _ => by split_ifs <;> norm_num)

theorem uniformProbability_forall_fintype {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → Prop) :
    uniformProbability (fun f : β → α => ∀ b, p (f b)) = uniformProbability p ^ Fintype.card β := by
  unfold uniformProbability
  have hc : Fintype.card {f : β → α // ∀ b, p (f b)} =
      Fintype.card (β → {a : α // p a}) :=
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : β => p))
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  rw [hc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.cast_pow, div_pow]

@[simp] theorem forcedVariables_singleton {n : ℕ} (σ : Assignment n) :
    forcedVariables ({σ} : Finset (Assignment n)) = Finset.univ := by
  ext i
  simp [forcedVariables]

theorem randomClause_satisfies {n k : ℕ} (hkn : k ≤ n) (σ : Assignment n) :
    uniformProbability (fun C : ProperClause n k => SatisfiesClause σ C) = 1 - (2 : ℝ)⁻¹ ^ k := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  have h := killingProbability_of_nonempty (k := k) {σ} (Finset.singleton_nonempty σ)
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hkn)
  have hp : killingProbability k {σ} =
      uniformProbability (fun C : ProperClause n k => ¬SatisfiesClause σ C) := by
    apply uniformProbability_congr
    intro C
    simp [KillsSolutions]
  rw [hp, uniformProbability_not, forcedVariables_singleton, Finset.card_univ, Fintype.card_fin] at h
  have hr : (n.choose k : ℝ) / ((n.choose k : ℝ) * 2^k) = (2 : ℝ)⁻¹ ^ k := by
    rw [inv_pow]
    field_simp
  rw [hr] at h
  linarith

theorem first_moment_bound {n k m : ℕ} (hkn : k ≤ n) :
    properSATProbability n k m ≤ (2 : ℝ)^n * (1 - (2 : ℝ)⁻¹ ^ k)^m := by
  change uniformProbability (fun F : Formula n k m => ∃ σ, Satisfies σ F) ≤ _
  have h := uniformProbability_exists_le (fun F : Formula n k m => fun σ => Satisfies σ F)
  have hσ (σ : Assignment n) :
      uniformProbability (fun F : Formula n k m => Satisfies σ F) =
        (1 - (2 : ℝ)⁻¹ ^ k)^m := by
    change uniformProbability (fun F : Formula n k m => ∀ j, SatisfiesClause σ (F j)) = _
    rw [uniformProbability_forall, randomClause_satisfies hkn]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem uniformMean_lower_tail {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (_ht : 0 ≤ t) :
    t * uniformProbability (fun a => t ≤ f a) ≤ uniformMean f := by
  rw [uniformProbability_eq_mean, ← uniformMean_const_mul]
  apply uniformMean_mono
  intro a
  by_cases h : t ≤ f a
  · simpa only [if_pos h, mul_one] using h
  · simpa only [if_neg h, mul_zero] using hf a

theorem uniformMean_upper_cutoff {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {M t : ℝ} (hf : ∀ a, f a ≤ M) (ht : 0 ≤ t) :
    uniformMean f ≤ t + M * uniformProbability (fun a => t ≤ f a) := by
  calc
    _ ≤ uniformMean (fun a => t + M * if t ≤ f a then (1 : ℝ) else 0) := by
      apply uniformMean_mono
      intro a
      by_cases h : t ≤ f a
      · simp only [if_pos h, mul_one]
        linarith [hf a]
      · simp only [if_neg h, mul_zero, add_zero]
        exact le_of_not_ge h
    _ = _ := by rw [uniformMean_add, uniformMean_const, uniformMean_const_mul,
      ← uniformProbability_eq_mean]

theorem center_lower_by_probability {n k m : ℕ} (hkn : k ≤ n) (hm : m ≤ mainCap n k) :
    (m : ℝ) / n * properSATProbability n k m ≤ center n k := by
  have h := uniformMean_lower_tail (lifetime k (mainCap n k) (Finset.univ : Finset (Assignment n)))
    (fun F => lifetime_nonneg _ F) (show 0 ≤ (m : ℝ) by positivity)
  rw [← properSATProbability_eq_lifetime_tail hkn hm] at h
  unfold center lifetimeMean
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  simpa only [div_mul_eq_mul_div] using hh

theorem center_upper_by_probability {n k m : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hm : m ≤ mainCap n k) :
    center n k ≤ (m : ℝ) / n + capMultiplier k * properSATProbability n k m := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  have h := uniformMean_upper_cutoff (lifetime k (mainCap n k) (Finset.univ : Finset (Assignment n)))
    (fun F => lifetime_le _ F) (show 0 ≤ (m : ℝ) by positivity)
  rw [← properSATProbability_eq_lifetime_tail hkn hm] at h
  unfold center lifetimeMean
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  apply hh.trans_eq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [mainCap, Nat.cast_mul]
  field_simp

theorem satisfiable_of_matching {n k m : ℕ} (F : Formula n k m)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hmem : ∀ j, f j ∈ clauseSupport (F j)) : Satisfiable F := by
  let b : Fin m → Bool := fun j => ((F j).val (f j)).getD false
  let σ : Assignment n := fun i => if h : ∃ j, f j = i then b (Classical.choose h) else false
  refine ⟨σ, fun j => ⟨f j, ?_⟩⟩
  have he : ∃ j', f j' = f j := ⟨j, rfl⟩
  have hc : Classical.choose he = j := hf (Classical.choose_spec he)
  have hs : σ (f j) = b j := by simp [σ, he, hc]
  rw [hs]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((mem_clauseSupport _ _).mp (hmem j))
  simp [b, hv]

theorem unsatisfiable_deficiency {n k m : ℕ} (F : Formula n k m) (hF : ¬Satisfiable F) :
    ∃ J : Finset (Fin m), (J.biUnion fun j => clauseSupport (F j)).card < J.card := by
  by_contra h
  push Not at h
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun j => clauseSupport (F j))).mp h
  exact hF (satisfiable_of_matching F f hf hmem)

def firstMomentBase : ℝ := 2 * Real.exp (-1)

theorem firstMomentBase_nonneg : 0 ≤ firstMomentBase := by
  unfold firstMomentBase
  positivity

theorem firstMomentBase_lt_one : firstMomentBase < 1 := by
  rw [firstMomentBase, Real.exp_neg]
  have h : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  exact (mul_inv_lt_iff₀ (Real.exp_pos 1)).mpr (by simpa using h)

theorem first_moment_linear {n k : ℕ} (hkn : k ≤ n) :
    properSATProbability n k (2^k * n) ≤ firstMomentBase^n := by
  apply (first_moment_bound hkn).trans
  have hq : 0 ≤ 1 - (2 : ℝ)⁻¹^k := by
    have := pow_le_one₀ (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := k)
    linarith
  have hp := pow_le_pow_left₀ hq (Real.one_sub_le_exp_neg ((2 : ℝ)⁻¹^k)) (2^k * n)
  have he : Real.exp (-((2 : ℝ)⁻¹^k))^(2^k * n) = Real.exp (-1)^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [inv_pow]
    have hk : (2 : ℝ)^k ≠ 0 := by positivity
    field_simp
  rw [he] at hp
  simpa only [firstMomentBase, mul_pow] using mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2^n)

theorem center_first_moment {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    center n k ≤ (2 : ℝ)^k + capMultiplier k * firstMomentBase^n := by
  have hm : 2^k * n ≤ mainCap n k := by
    dsimp [mainCap, capMultiplier]
    gcongr <;> omega
  have h := center_upper_by_probability hkn hn hm
  have he : ((2^k * n : ℕ) : ℝ) / n = (2 : ℝ)^k := by
    push_cast
    exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.ne_of_gt hn)
  rw [he] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (first_moment_linear hkn)
    (Nat.cast_nonneg (capMultiplier k) : (0 : ℝ) ≤ capMultiplier k)) _)

theorem uniformProbability_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) :
    uniformProbability (fun a => p (e a)) = uniformProbability p := by
  unfold uniformProbability
  rw [Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl)), Fintype.card_congr e]

theorem uniformProbability_prod_first {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → Prop) : uniformProbability (fun x : α × β => p x.1) = uniformProbability p := by
  let e : {x : α × β // p x.1} ≃ {a : α // p a} × β := {
    toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
    invFun := fun x => ⟨(x.1.val, x.2), x.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold uniformProbability
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hb : (Nat.card β : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero (α := β)
  field_simp

theorem uniformProbability_forall_mem {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (J : Finset β) (p : α → Prop) :
    uniformProbability (fun f : β → α => ∀ j ∈ J, p (f j)) = uniformProbability p ^ J.card := by
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ J) (fun _ : β => α)
  calc
    _ = uniformProbability (fun f : β → α => ∀ j : ↥J, p ((e f).1 j)) :=
      uniformProbability_congr (fun f => by simp [e])
    _ = uniformProbability (fun f : (↥J → α) × ({j : β // j ∉ J} → α) =>
        ∀ j, p (f.1 j)) := uniformProbability_equiv
          (α := β → α) (β := (↥J → α) × ({j : β // j ∉ J} → α)) e
          (fun f => ∀ j, p (f.1 j))
    _ = uniformProbability (fun f : ↥J → α => ∀ j, p (f j)) :=
      uniformProbability_prod_first (α := ↥J → α) (β := {j : β // j ∉ J} → α)
        (fun f : ↥J → α => ∀ j, p (f j))
    _ = _ := by
      have h := uniformProbability_forall_fintype (α := α) (β := ↥J) p
      simpa only [Fintype.card_coe] using h

theorem uniformMean_support {n k : ℕ} (f : Finset (Fin n) → ℝ) :
    uniformMean (fun C : ProperClause n k => f (clauseSupport C)) =
      uniformMean (fun s : VariableSet n k => f s.val) := by
  have he := uniformMean_equiv (properClauseEquiv n k) (fun s => f s.1.val)
  change uniformMean (fun C : ProperClause n k => f (clauseSupport C)) = _ at he
  rw [he]
  have hc (s : VariableSet n k) : Fintype.card (↥s.val → Bool) = 2^k := by
    simp [(Finset.mem_powersetCard.mp s.property).2]
  simp only [uniformMean, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_sigma, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have h2 : (2 : ℝ)^k ≠ 0 := by positivity
  push_cast
  field_simp

theorem uniformProbability_support_subset {n k : ℕ} (T : Finset (Fin n)) :
    uniformProbability (fun C : ProperClause n k => clauseSupport C ⊆ T) =
      (T.card.choose k : ℝ) / n.choose k := by
  have hm := uniformMean_support (k := k) (fun S => if S ⊆ T then (1 : ℝ) else 0)
  have hp : uniformProbability (fun C : ProperClause n k => clauseSupport C ⊆ T) =
      uniformProbability (fun s : VariableSet n k => s.val ⊆ T) := by
    rw [uniformProbability_eq_mean, uniformProbability_eq_mean]
    calc
      _ = uniformMean (fun C : ProperClause n k =>
          if clauseSupport C ⊆ T then (1 : ℝ) else 0) := by
            apply uniformMean_congr
            intro C
            by_cases h : clauseSupport C ⊆ T <;> simp only [h, ite_true, ite_false]
      _ = _ := hm
      _ = _ := by
        apply uniformMean_congr
        intro C
        by_cases h : C.val ⊆ T <;> simp only [h, ite_true, ite_false]
  rw [hp]
  let e : {s : VariableSet n k // s.val ⊆ T} ≃ ↥(T.powersetCard k) := {
    toFun := fun s => ⟨s.val.val, Finset.mem_powersetCard.mpr
      ⟨s.property, (Finset.mem_powersetCard.mp s.val.property).2⟩⟩
    invFun := fun s => ⟨⟨s.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp s.property).2⟩⟩,
        (Finset.mem_powersetCard.mp s.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold uniformProbability
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem choose_quotient_le_pow {b n k : ℕ} (hbn : b ≤ n) (hkn : k ≤ n) (hn : 0 < n) :
    (b.choose k : ℝ) / n.choose k ≤ ((b : ℝ) / n)^k := by
  have h := mul_le_mul_of_nonneg_right (killFraction_le_pow hbn hkn hn)
    (by positivity : (0 : ℝ) ≤ 2^k)
  have h2 : (2 : ℝ)^k ≠ 0 := by positivity
  calc
    _ = killFraction b n k * 2^k := by
      unfold killFraction
      field_simp
    _ ≤ ((b : ℝ) / (2 * n))^k * 2^k := h
    _ = _ := by
      rw [← mul_pow]
      congr 1
      field_simp

theorem clause_subset_bound {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) (T : Finset (Fin n)) :
    uniformProbability (fun C : ProperClause n k => clauseSupport C ⊆ T) ≤
      ((T.card : ℝ) / n)^k := by
  rw [uniformProbability_support_subset]
  exact choose_quotient_le_pow (by simpa using Finset.card_le_univ T) hkn hn

theorem unsatisfiable_container {n k m : ℕ} (hmn : m ≤ n) (F : Formula n k m)
    (hF : ¬Satisfiable F) :
    ∃ t : Fin m, ∃ J : VariableSet m (t.val + 1), ∃ T : VariableSet n (t.val + 1),
      ∀ j ∈ J.val, clauseSupport (F j) ⊆ T.val := by
  obtain ⟨J, hdef⟩ := unsatisfiable_deficiency F hF
  have ht : 0 < J.card := lt_of_le_of_lt (Nat.zero_le _) hdef
  have htm : J.card ≤ m := by simpa using Finset.card_le_univ J
  obtain ⟨T, hUT, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (J.biUnion fun j => clauseSupport (F j))) hdef.le
      (show J.card ≤ (Finset.univ : Finset (Fin n)).card by simpa using htm.trans hmn)
  have hts : J.card - 1 + 1 = J.card := Nat.sub_add_cancel ht
  refine ⟨⟨J.card - 1, by omega⟩,
    ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hts.symm⟩⟩,
    ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT.trans hts.symm⟩⟩, ?_⟩
  intro j hj i hi
  exact hUT (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)

theorem deficiency_union_bound {n k m : ℕ} (hkn : k ≤ n) (hn : 0 < n) (hmn : m ≤ n) :
    1 - properSATProbability n k m ≤
      ∑ t ∈ Finset.range m, (m.choose (t + 1) : ℝ) * n.choose (t + 1) *
        (((t + 1 : ℕ) : ℝ) / n)^(k * (t + 1)) := by
  let : Nonempty (ProperClause n k) := nonempty_properClause hkn
  let E (F : Formula n k m) (t : Fin m) (J : VariableSet m (t.val + 1))
      (T : VariableSet n (t.val + 1)) : Prop := ∀ j ∈ J.val, clauseSupport (F j) ⊆ T.val
  have hsat : 1 - properSATProbability n k m =
      uniformProbability (fun F : Formula n k m => ¬Satisfiable F) :=
    (uniformProbability_not (fun F : Formula n k m => Satisfiable F)).symm
  have hE (t : Fin m) (J : VariableSet m (t.val + 1)) (T : VariableSet n (t.val + 1)) :
      uniformProbability (fun F : Formula n k m => E F t J T) ≤
        (((t.val + 1 : ℕ) : ℝ) / n)^(k * (t.val + 1)) := by
    dsimp [E]
    rw [uniformProbability_forall_mem (α := ProperClause n k) (β := Fin m) J.val
      (fun C => clauseSupport C ⊆ T.val)]
    have ht := (Finset.mem_powersetCard.mp T.property).2
    have hj := (Finset.mem_powersetCard.mp J.property).2
    rw [hj]
    have h := pow_le_pow_left₀ (uniformProbability_nonneg _)
      (clause_subset_bound hkn hn T.val) (t.val + 1)
    rwa [ht, ← pow_mul] at h
  rw [hsat]
  calc
    _ ≤ uniformProbability (fun F : Formula n k m => ∃ t, ∃ J, ∃ T, E F t J T) :=
      uniformProbability_mono (fun F hF => unsatisfiable_container hmn F hF)
    _ ≤ ∑ t : Fin m, uniformProbability (fun F : Formula n k m => ∃ J, ∃ T, E F t J T) :=
      uniformProbability_exists_le _
    _ ≤ ∑ t : Fin m, ∑ J : VariableSet m (t.val + 1),
        ∑ T : VariableSet n (t.val + 1),
          uniformProbability (fun F : Formula n k m => E F t J T) := by
      apply Finset.sum_le_sum
      intro t _
      apply (uniformProbability_exists_le _).trans
      apply Finset.sum_le_sum
      intro J _
      exact uniformProbability_exists_le _
    _ ≤ ∑ t : Fin m, ∑ _ : VariableSet m (t.val + 1), ∑ _ : VariableSet n (t.val + 1),
        (((t.val + 1 : ℕ) : ℝ) / n)^(k * (t.val + 1)) := by
      gcongr with t _ J _ T _
      exact hE t J T
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_variableSet, nsmul_eq_mul]
      simp only [← mul_assoc]
      exact Fin.sum_univ_eq_sum_range (fun t => (m.choose (t+1) : ℝ) * n.choose (t+1) *
        (((t+1 : ℕ) : ℝ) / n)^(k*(t+1))) m

theorem choose_exp_bound (N t : ℕ) (ht : 0 < t) :
    (N.choose t : ℝ) ≤ (Real.exp 1 * N / t)^t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hf0 : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have he : (t : ℝ)^t / t.factorial ≤ (Real.exp 1)^t := by
    have h := Real.pow_div_factorial_le_exp (x := (t : ℝ)) (Nat.cast_nonneg t) t
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have hinv : (t.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / t)^t := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos ht0 t)).mpr
    simpa only [div_eq_mul_inv, mul_comm] using he
  calc
    (N.choose t : ℝ) ≤ (N : ℝ)^t / t.factorial := Nat.choose_le_pow_div t N
    _ ≤ (N : ℝ)^t * (Real.exp 1 / t)^t := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

def smallDensity : ℝ := Real.exp (-2) / 4

theorem smallDensity_pos : 0 < smallDensity := by unfold smallDensity; positivity

theorem smallDensity_le_one : smallDensity ≤ 1 := by
  unfold smallDensity
  have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

theorem smallDensity_calibration : Real.exp 1 ^ 2 * smallDensity = 1 / 4 := by
  unfold smallDensity
  rw [← Real.exp_nat_mul]
  norm_num
  rw [← mul_div_assoc, ← Real.exp_add]
  norm_num

theorem hall_summand_bound {n k m t : ℕ} (hk : 3 ≤ k) (hn : 0 < n) (ht : 0 < t)
    (htn : t ≤ n) (hm : (m : ℝ) ≤ smallDensity * n) :
    (m.choose t : ℝ) * n.choose t * ((t : ℝ) / n)^(k * t) ≤
      (1 / n : ℝ) * (1 / 2 : ℝ)^t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hr0 : 0 ≤ (t : ℝ) / n := by positivity
  have hr1 : (t : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast htn)
  have hc : (m.choose t : ℝ) * n.choose t * ((t : ℝ) / n)^(k * t) ≤
      ((1 / 4 : ℝ) * ((t : ℝ) / n))^t := by
    calc
      _ ≤ (Real.exp 1 * m / t)^t * (Real.exp 1 * n / t)^t *
          ((t : ℝ) / n)^(3 * t) := by
        apply mul_le_mul
        · exact mul_le_mul (choose_exp_bound m t ht) (choose_exp_bound n t ht)
            (Nat.cast_nonneg _) (by positivity)
        · exact pow_le_pow_of_le_one hr0 hr1 (Nat.mul_le_mul_right t hk)
        · positivity
        · positivity
      _ = (Real.exp 1 ^ 2 * (m / n) * ((t : ℝ) / n))^t := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        field_simp
      _ ≤ (Real.exp 1 ^ 2 * smallDensity * ((t : ℝ) / n))^t := by
        apply pow_le_pow_left₀ (by positivity)
        gcongr
        exact (div_le_iff₀ hn0).mpr hm
      _ = _ := by rw [smallDensity_calibration]
  apply hc.trans
  calc
    ((1 / 4 : ℝ) * ((t : ℝ) / n))^t = (1 / 4 : ℝ)^t * ((t : ℝ) / n)^t := mul_pow _ _ _
    _ ≤ (1 / 4 : ℝ)^t * ((t : ℝ) / n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one] using pow_le_pow_of_le_one hr0 hr1 ht
    _ ≤ (1 / 4 : ℝ)^t * ((2 : ℝ)^t / n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le) hn0.le
    _ = (1 / n : ℝ) * (1 / 2 : ℝ)^t := by
      rw [← mul_div_assoc, ← mul_pow]
      norm_num
      ring

theorem half_geometric_sum_le (m : ℕ) : ∑ t ∈ Finset.range m, (1 / 2 : ℝ)^(t+1) ≤ 1 := by
  have h := geom_sum_mul (1 / 2 : ℝ) m
  have he : ∑ t ∈ Finset.range m, (1 / 2 : ℝ)^(t+1) =
      (∑ t ∈ Finset.range m, (1 / 2 : ℝ)^t) * (1 / 2) := by
    simp_rw [pow_succ]
    rw [Finset.sum_mul]
  rw [he]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

theorem small_density_probability_bound {n k m : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hm : (m : ℝ) ≤ smallDensity * n) :
    1 - (1 / n : ℝ) ≤ properSATProbability n k m := by
  have hn : 0 < n := by omega
  have hmn : m ≤ n := by
    have h := mul_le_mul_of_nonneg_right smallDensity_le_one (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact_mod_cast (show (m : ℝ) ≤ n from hm.trans (by simpa using h))
  have h := deficiency_union_bound hkn hn hmn
  have hs : (∑ t ∈ Finset.range m, (m.choose (t + 1) : ℝ) * n.choose (t + 1) *
      (((t + 1 : ℕ) : ℝ) / n)^(k * (t + 1))) ≤ 1 / n := by
    calc
      _ ≤ ∑ t ∈ Finset.range m, (1 / n : ℝ) * (1 / 2 : ℝ)^(t+1) := by
        apply Finset.sum_le_sum
        intro t ht
        exact hall_summand_bound hk hn (by omega) (by have := Finset.mem_range.mp ht; omega) hm
      _ = (1 / n : ℝ) * ∑ t ∈ Finset.range m, (1 / 2 : ℝ)^(t+1) := (Finset.mul_sum ..).symm
      _ ≤ 1 / n := by
        simpa using mul_le_mul_of_nonneg_left (half_geometric_sum_le m) (by positivity : (0 : ℝ) ≤ 1/n)
  linarith

def lowerCenterBound : ℝ := smallDensity / 4

theorem lowerCenterBound_pos : 0 < lowerCenterBound := div_pos smallDensity_pos (by norm_num)

theorem center_lower_explicit {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hn : 2 ≤ n) (hlarge : 2 ≤ smallDensity * n) : lowerCenterBound ≤ center n k := by
  let m : ℕ := ⌊smallDensity * n⌋₊
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (m : ℝ) ≤ smallDensity * n := Nat.floor_le (by positivity)
  have hmn : m ≤ n := by
    have h := mul_le_mul_of_nonneg_right smallDensity_le_one hn0.le
    exact_mod_cast (show (m : ℝ) ≤ n from hm.trans (by simpa using h))
  have hmcap : m ≤ mainCap n k := hmn.trans (by
    unfold mainCap
    exact Nat.le_mul_of_pos_left _ (by unfold capMultiplier; positivity))
  have hprob := small_density_probability_bound hk hkn hm
  have hinv : (1 / n : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    exact_mod_cast hn
  have hhalf : (1 / 2 : ℝ) ≤ properSATProbability n k m := by linarith
  have hfloor : smallDensity * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : smallDensity / 2 ≤ (m : ℝ) / n := by
    apply (le_div_iff₀ hn0).mpr
    nlinarith
  have hl := center_lower_by_probability hkn hmcap
  have hmul := mul_le_mul hratio hhalf (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (div_nonneg (Nat.cast_nonneg m) hn0.le)
  unfold lowerCenterBound
  nlinarith

theorem center_bounds_eventually (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop, lowerCenterBound ≤ center n k ∧ center n k ≤ (2 : ℝ)^k + 1 := by
  have hlin : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ smallDensity * n := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop smallDensity_pos
    exact ht.eventually (Filter.eventually_ge_atTop 2)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one firstMomentBase_nonneg firstMomentBase_lt_one
  have ht : Filter.Tendsto (fun n : ℕ => (capMultiplier k : ℝ) * firstMomentBase^n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul (capMultiplier k : ℝ)
  have hu := ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  have hn : ∀ᶠ n : ℕ in Filter.atTop, k + 1 ≤ n := Filter.eventually_ge_atTop _
  filter_upwards [hlin, hu, hn] with n hlarge hu hn
  exact ⟨center_lower_explicit hk (by omega) (by omega) hlarge,
    (center_first_moment (by omega) (by omega)).trans (by linarith)⟩

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Interpolation.lean
namespace OAI

/-!
Auxiliary ordered clauses allow repeated variables. Commuting finite averaging
operators give the fixed-count partition interpolation corresponding to the
marked-Poisson comparison.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

abbrev AuxiliaryClause (n k : ℕ) := Fin k → (Fin n × Bool)

def auxiliarySatisfies {n k : ℕ} (σ : Assignment n) (C : AuxiliaryClause n k) : Prop :=
  ∃ j, σ (C j).1 = (C j).2

def finiteClauseAverage {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) (f : Finset (Assignment n) → ℝ)
    (S : Finset (Assignment n)) : ℝ := uniformMean (fun c => f (S.filter (sat c)))

theorem finiteClauseAverage_mono {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) {f g : Finset (Assignment n) → ℝ}
    (hfg : ∀ S, f S ≤ g S) : ∀ S, finiteClauseAverage sat f S ≤ finiteClauseAverage sat g S := by
  intro S
  exact uniformMean_mono (fun c => hfg _)

theorem finiteClauseAverage_add {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) (f g : Finset (Assignment n) → ℝ) :
    finiteClauseAverage sat (fun S => f S + g S) =
      (fun S => finiteClauseAverage sat f S + finiteClauseAverage sat g S) := by
  funext S
  exact uniformMean_add _ _

theorem finiteClauseAverage_const_mul {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) (f : Finset (Assignment n) → ℝ) (c : ℝ) :
    finiteClauseAverage sat (fun S => c * f S) = (fun S => c * finiteClauseAverage sat f S) := by
  funext S
  exact uniformMean_const_mul _ _

theorem finiteClauseAverage_mul_const {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) (f : Finset (Assignment n) → ℝ) (c : ℝ) :
    finiteClauseAverage sat (fun S => f S * c) = (fun S => finiteClauseAverage sat f S * c) := by
  funext S
  exact uniformMean_mul_const _ _

theorem finiteClauseAverage_commute {n : ℕ} {C D : Type*} [Fintype C] [Fintype D]
    (satC : C → Assignment n → Prop) (satD : D → Assignment n → Prop) :
    Function.Commute (finiteClauseAverage satC) (finiteClauseAverage satD) := by
  intro f
  funext S
  unfold finiteClauseAverage
  rw [uniformMean_comm]
  apply uniformMean_congr
  intro d
  apply uniformMean_congr
  intro c
  congr 1
  ext σ
  simp only [Finset.mem_filter]
  tauto

theorem finiteClauseAverage_binomialMean {n : ℕ} {C : Type*} [Fintype C]
    (sat : C → Assignment n → Prop) (p : ℝ) (m : ℕ)
    (f : ℕ → Finset (Assignment n) → ℝ) :
    finiteClauseAverage sat (fun S => binomialMean p m (fun j => f j S)) =
      (fun S => binomialMean p m (fun j => finiteClauseAverage sat (f j) S)) := by
  funext S
  exact uniformMean_binomialMean _ _ _

theorem iterate_compare_of_commute {X : Type*}
    (A B : (X → ℝ) → (X → ℝ)) (hA : Monotone A) (hB : Monotone B)
    (hcomm : Function.Commute A B) {f : X → ℝ} (hf : B f ≤ A f) (m : ℕ) :
    B^[m] f ≤ A^[m] f := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      B (B^[m] f) ≤ B (A^[m] f) := hB ih
      _ = A^[m] (B f) := (hcomm.symm.iterate_right m f)
      _ ≤ A^[m] (A f) := hA.iterate m hf
      _ = A (A^[m] f) := (Function.iterate_succ_apply A m f).symm.trans
        (Function.iterate_succ_apply' A m f)

def mixedAverage {X : Type*} (p : ℝ) (A B : (X → ℝ) → (X → ℝ))
    (f : X → ℝ) : X → ℝ := fun S => (1 - p) * B f S + p * A f S

theorem mixedAverage_mono {X : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : (X → ℝ) → (X → ℝ)} (hA : Monotone A) (hB : Monotone B) :
    Monotone (mixedAverage p A B) := by
  intro f g hfg S
  exact add_le_add (mul_le_mul_of_nonneg_left (hB hfg S) (sub_nonneg.mpr hp1))
    (mul_le_mul_of_nonneg_left (hA hfg S) hp0)

theorem finiteClauseAverage_commute_mix {n : ℕ} {C D E : Type*}
    [Fintype C] [Fintype D] [Fintype E] (satC : C → Assignment n → Prop)
    (satD : D → Assignment n → Prop) (satE : E → Assignment n → Prop) (p : ℝ) :
    Function.Commute (finiteClauseAverage satC)
      (mixedAverage p (finiteClauseAverage satD) (finiteClauseAverage satE)) := by
  intro f
  unfold mixedAverage
  rw [finiteClauseAverage_add, finiteClauseAverage_const_mul, finiteClauseAverage_const_mul,
    finiteClauseAverage_commute satC satD f, finiteClauseAverage_commute satC satE f]

def embedAuxiliaryClause {n v k : ℕ} (e : Fin v → Fin n) (C : AuxiliaryClause v k) :
    AuxiliaryClause n k := fun j => (e (C j).1, (C j).2)

def embeddedAverage {n v : ℕ} (e : Fin v → Fin n) (k : ℕ) :
    (Finset (Assignment n) → ℝ) → (Finset (Assignment n) → ℝ) :=
  finiteClauseAverage (fun C : AuxiliaryClause v k => fun σ => auxiliarySatisfies σ (embedAuxiliaryClause e C))

def auxiliaryAverage {n : ℕ} (k : ℕ) :
    (Finset (Assignment n) → ℝ) → (Finset (Assignment n) → ℝ) :=
  embeddedAverage (id : Fin n → Fin n) k

def auxiliarySurvival {n : ℕ} (k m : ℕ) (S : Finset (Assignment n)) : ℝ :=
  ((auxiliaryAverage k)^[m] alive) S

def auxiliaryProbability (n k m : ℕ) : ℝ :=
  auxiliarySurvival k m (Finset.univ : Finset (Assignment n))

def embeddedForced {n v : ℕ} (S : Finset (Assignment n)) (e : Fin v → Fin n) : Finset (Fin v) :=
  Finset.univ.filter (fun i => e i ∈ forcedVariables S)

@[simp] theorem mem_embeddedForced {n v : ℕ} (S : Finset (Assignment n)) (e : Fin v → Fin n) (i : Fin v) :
    i ∈ embeddedForced S e ↔ e i ∈ forcedVariables S := by simp [embeddedForced]

@[simp] theorem embeddedForced_id {n : ℕ} (S : Finset (Assignment n)) :
    embeddedForced S (id : Fin n → Fin n) = forcedVariables S := by ext i; simp

theorem opposing_literal_iff {n v : ℕ} (S : Finset (Assignment n)) (e : Fin v → Fin n)
    (σ₀ : Assignment n) (hσ₀ : σ₀ ∈ S) (l : Fin v × Bool) :
    (∀ σ ∈ S, σ (e l.1) ≠ l.2) ↔
      l.1 ∈ embeddedForced S e ∧ l.2 = !(σ₀ (e l.1)) := by
  rw [mem_embeddedForced, forcedVariables_eq_frozen hσ₀]
  simp only [frozenCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h0 := h σ₀ hσ₀
    constructor
    · intro σ hσ
      have hs := h σ hσ
      cases h1 : σ (e l.1) <;> cases h2 : σ₀ (e l.1) <;> cases h3 : l.2 <;> simp_all
    · cases h2 : σ₀ (e l.1) <;> cases h3 : l.2 <;> simp_all
  · rintro ⟨h, hb⟩ σ hσ
    rw [h σ hσ, hb]
    cases σ₀ (e l.1) <;> decide

theorem opposing_literal_probability {n v : ℕ} (S : Finset (Assignment n))
    (e : Fin v → Fin n) (hS : S.Nonempty) :
    uniformProbability (fun l : Fin v × Bool => ∀ σ ∈ S, σ (e l.1) ≠ l.2) =
      ((embeddedForced S e).card : ℝ) / (2 * v) := by
  obtain ⟨σ₀, hσ₀⟩ := hS
  let eqv : {l : Fin v × Bool // ∀ σ ∈ S, σ (e l.1) ≠ l.2} ≃ ↥(embeddedForced S e) := {
    toFun := fun l => ⟨l.val.1, ((opposing_literal_iff S e σ₀ hσ₀ l.val).mp l.property).1⟩
    invFun := fun i => ⟨(i.val, !(σ₀ (e i.val))),
      (opposing_literal_iff S e σ₀ hσ₀ _).mpr ⟨i.property, rfl⟩⟩
    left_inv := fun l => by
      apply Subtype.ext
      change (l.val.1, !(σ₀ (e l.val.1))) = l.val
      apply Prod.ext
      · rfl
      · exact ((opposing_literal_iff S e σ₀ hσ₀ l.val).mp l.property).2.symm
    right_inv := fun _ => rfl }
  unfold uniformProbability
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr eqv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm (v : ℝ) 2]

theorem embedded_kill_probability {n v k : ℕ} (S : Finset (Assignment n))
    (e : Fin v → Fin n) (hS : S.Nonempty) :
    uniformProbability (fun C : AuxiliaryClause v k =>
      ¬ (S.filter fun σ => auxiliarySatisfies σ (embedAuxiliaryClause e C)).Nonempty) =
      (((embeddedForced S e).card : ℝ) / (2 * v))^k := by
  calc
    _ = uniformProbability (fun C : AuxiliaryClause v k =>
        ∀ j, ∀ σ ∈ S, σ (e (C j).1) ≠ (C j).2) := by
      apply uniformProbability_congr
      intro C
      constructor
      · intro h j σ hσ heq
        apply h
        exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, ⟨j, heq⟩⟩⟩
      · intro h ⟨σ, hσ⟩
        obtain ⟨hσ, j, hj⟩ := Finset.mem_filter.mp hσ
        exact h j σ hσ hj
    _ = _ := by
      change (uniformProbability (fun C : Fin k → Fin v × Bool =>
        ∀ j, (fun l : Fin v × Bool => ∀ σ ∈ S, σ (e l.1) ≠ l.2) (C j))) = _
      have hf := uniformProbability_forall_fintype (α := Fin v × Bool) (β := Fin k)
        (fun l => ∀ σ ∈ S, σ (e l.1) ≠ l.2)
      simpa only [Fintype.card_fin, opposing_literal_probability S e hS] using hf

theorem embeddedAverage_alive {n v k : ℕ} (hv : 0 < v) (e : Fin v → Fin n)
    (S : Finset (Assignment n)) :
    embeddedAverage e k alive S = alive S *
      (1 - (((embeddedForced S e).card : ℝ) / (2 * v))^k) := by
  let : NeZero v := ⟨Nat.ne_of_gt hv⟩
  by_cases hS : S.Nonempty
  · have ha : alive S = 1 := by simp [alive, hS]
    rw [ha, one_mul]
    have h := uniformProbability_not (fun C : AuxiliaryClause v k =>
      (S.filter fun σ => auxiliarySatisfies σ (embedAuxiliaryClause e C)).Nonempty)
    rw [embedded_kill_probability S e hS] at h
    have he : embeddedAverage e k alive S = uniformProbability (fun C : AuxiliaryClause v k =>
        (S.filter fun σ => auxiliarySatisfies σ (embedAuxiliaryClause e C)).Nonempty) := by
      rw [uniformProbability_eq_mean]
      unfold embeddedAverage finiteClauseAverage
      apply uniformMean_congr
      intro C
      by_cases hC : (S.filter fun σ => auxiliarySatisfies σ (embedAuxiliaryClause e C)).Nonempty
      · simp only [alive, if_pos hC]
      · simp only [alive, if_neg hC]
    rw [he]
    linarith
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [embeddedAverage, finiteClauseAverage, alive_empty, uniformMean_zero]

theorem auxiliaryAverage_alive {n k : ℕ} (hn : 0 < n) (S : Finset (Assignment n)) :
    auxiliaryAverage k alive S = alive S * (1 - (forcedFraction S / 2)^k) := by
  rw [auxiliaryAverage, embeddedAverage_alive hn, embeddedForced_id]
  congr 2
  unfold forcedFraction
  ring

theorem forced_card_partition {r s : ℕ} (S : Finset (Assignment (r + s))) :
    (forcedVariables S).card = (embeddedForced S (Fin.castAdd s)).card +
      (embeddedForced S (Fin.natAdd r)).card := by
  have h := Fin.sum_univ_add (fun i : Fin (r + s) =>
    if i ∈ forcedVariables S then (1 : ℕ) else 0)
  simpa only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, embeddedForced] using h

theorem partition_kill_convex {r s k : ℕ} (hr : 0 < r) (hs : 0 < s)
    (S : Finset (Assignment (r + s))) :
    (forcedFraction S / 2)^k ≤
      ((r : ℝ) / (r + s)) * (((embeddedForced S (Fin.castAdd s)).card : ℝ) / (2 * r))^k +
      ((s : ℝ) / (r + s)) * (((embeddedForced S (Fin.natAdd r)).card : ℝ) / (2 * s))^k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsum : (r : ℝ) / (r + s) + (s : ℝ) / (r + s) = 1 := by field_simp
  have h := (convexOn_pow (𝕜 := ℝ) k).2
    (show ((embeddedForced S (Fin.castAdd s)).card : ℝ) / (2 * r) ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show ((embeddedForced S (Fin.natAdd r)).card : ℝ) / (2 * s) ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show 0 ≤ (r : ℝ) / (r + s) by positivity)
    (show 0 ≤ (s : ℝ) / (r + s) by positivity) hsum
  simp only [smul_eq_mul] at h
  convert h using 1
  congr 1
  unfold forcedFraction
  rw [forced_card_partition, Nat.cast_add, Nat.cast_add]
  field_simp

theorem globalAverage_ge_local {r s k : ℕ} (hr : 0 < r) (hs : 0 < s) :
    mixedAverage ((r : ℝ) / (r + s)) (embeddedAverage (Fin.castAdd s) k)
      (embeddedAverage (Fin.natAdd r) k) alive ≤ auxiliaryAverage k alive := by
  intro S
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hw : 1 - (r : ℝ) / (r + s) = (s : ℝ) / (r + s) := by field_simp; ring
  unfold mixedAverage
  rw [embeddedAverage_alive hr, embeddedAverage_alive hs, auxiliaryAverage_alive (by omega), hw]
  have h := mul_le_mul_of_nonneg_left (partition_kill_convex (k := k) hr hs S) (alive_nonneg S)
  have hsum : (r : ℝ) / (r + s) + (s : ℝ) / (r + s) = 1 := by field_simp
  have hsum_mul := congrArg (fun x : ℝ => alive S * x) hsum
  nlinarith

theorem mixed_finiteAverage_iterate {n : ℕ} {C D : Type*} [Fintype C] [Fintype D]
    (satC : C → Assignment n → Prop) (satD : D → Assignment n → Prop)
    (p : ℝ) (m : ℕ) (f : Finset (Assignment n) → ℝ) :
    (mixedAverage p (finiteClauseAverage satC) (finiteClauseAverage satD))^[m] f =
      (fun S => binomialMean p m (fun j =>
        ((finiteClauseAverage satC)^[j] ((finiteClauseAverage satD)^[m - j] f)) S)) := by
  induction m with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold mixedAverage
    rw [finiteClauseAverage_binomialMean, finiteClauseAverage_binomialMean]
    funext S
    rw [binomialMean]
    congr 1
    · congr 1
      apply binomialMean_congr
      intro j hj
      rw [(finiteClauseAverage_commute satD satC).iterate_right j,
        ← Function.iterate_succ_apply' (finiteClauseAverage satD) (m - j) f]
      rw [show (m - j).succ = m.succ - j by omega]
    · congr 1
      apply binomialMean_congr
      intro j hj
      rw [← Function.iterate_succ_apply' (finiteClauseAverage satC) j]
      simp only [Nat.add_sub_add_right]

def blockSet {r s : ℕ} (S : Finset (Assignment r)) (T : Finset (Assignment s)) :
    Finset (Assignment (r + s)) :=
  Finset.univ.filter (fun σ => (fun i => σ (Fin.castAdd s i)) ∈ S ∧
    (fun i => σ (Fin.natAdd r i)) ∈ T)

@[simp] theorem mem_blockSet {r s : ℕ} (S : Finset (Assignment r)) (T : Finset (Assignment s))
    (σ : Assignment (r + s)) : σ ∈ blockSet S T ↔
      (fun i => σ (Fin.castAdd s i)) ∈ S ∧ (fun i => σ (Fin.natAdd r i)) ∈ T := by
  simp [blockSet]

@[simp] theorem blockSet_univ (r s : ℕ) :
    blockSet (Finset.univ : Finset (Assignment r)) (Finset.univ : Finset (Assignment s)) =
      Finset.univ := by ext σ; simp

theorem blockSet_nonempty {r s : ℕ} (S : Finset (Assignment r)) (T : Finset (Assignment s)) :
    (blockSet S T).Nonempty ↔ S.Nonempty ∧ T.Nonempty := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (mem_blockSet S T σ).mp hσ
    exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
  · rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
    refine ⟨Fin.addCases σ τ, ?_⟩
    simpa only [mem_blockSet, Fin.addCases_left, Fin.addCases_right] using And.intro hσ hτ

theorem alive_blockSet {r s : ℕ} (S : Finset (Assignment r)) (T : Finset (Assignment s)) :
    alive (blockSet S T) = alive S * alive T := by
  simp only [alive, blockSet_nonempty]
  split_ifs <;> simp_all

theorem filter_blockSet_left {r s k : ℕ} (S : Finset (Assignment r))
    (T : Finset (Assignment s)) (C : AuxiliaryClause r k) :
    (blockSet S T).filter (fun σ => auxiliarySatisfies σ (embedAuxiliaryClause (Fin.castAdd s) C)) =
      blockSet (S.filter (fun σ => auxiliarySatisfies σ C)) T := by
  ext σ
  constructor
  · intro h
    obtain ⟨hσ, hC⟩ := Finset.mem_filter.mp h
    obtain ⟨hS, hT⟩ := (mem_blockSet S T σ).mp hσ
    exact (mem_blockSet _ _ σ).mpr ⟨Finset.mem_filter.mpr ⟨hS, hC⟩, hT⟩
  · intro h
    obtain ⟨hS, hT⟩ := (mem_blockSet _ _ σ).mp h
    obtain ⟨hS, hC⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨(mem_blockSet S T σ).mpr ⟨hS, hT⟩, hC⟩

theorem filter_blockSet_right {r s k : ℕ} (S : Finset (Assignment r))
    (T : Finset (Assignment s)) (C : AuxiliaryClause s k) :
    (blockSet S T).filter (fun σ => auxiliarySatisfies σ (embedAuxiliaryClause (Fin.natAdd r) C)) =
      blockSet S (T.filter (fun σ => auxiliarySatisfies σ C)) := by
  ext σ
  constructor
  · intro h
    obtain ⟨hσ, hC⟩ := Finset.mem_filter.mp h
    obtain ⟨hS, hT⟩ := (mem_blockSet S T σ).mp hσ
    exact (mem_blockSet _ _ σ).mpr ⟨hS, Finset.mem_filter.mpr ⟨hT, hC⟩⟩
  · intro h
    obtain ⟨hS, hT⟩ := (mem_blockSet _ _ σ).mp h
    obtain ⟨hT, hC⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(mem_blockSet S T σ).mpr ⟨hS, hT⟩, hC⟩

theorem auxiliarySurvival_succ {n k m : ℕ} (S : Finset (Assignment n)) :
    auxiliarySurvival k (m + 1) S = uniformMean (fun C : AuxiliaryClause n k =>
      auxiliarySurvival k m (S.filter (fun σ => auxiliarySatisfies σ C))) := by
  unfold auxiliarySurvival
  rw [Function.iterate_succ_apply']
  rfl

theorem local_iterates_block {r s k : ℕ} (j l : ℕ) (S : Finset (Assignment r))
    (T : Finset (Assignment s)) :
    ((embeddedAverage (Fin.castAdd s) k)^[j]
      ((embeddedAverage (Fin.natAdd r) k)^[l] alive)) (blockSet S T) =
      auxiliarySurvival k j S * auxiliarySurvival k l T := by
  induction j generalizing S T with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    change _ = alive S * auxiliarySurvival k l T
    induction l generalizing T with
    | zero => exact alive_blockSet S T
    | succ l ih =>
      rw [Function.iterate_succ_apply', auxiliarySurvival_succ, ← uniformMean_const_mul]
      unfold embeddedAverage finiteClauseAverage
      apply uniformMean_congr
      intro C
      rw [filter_blockSet_right]
      exact ih _
  | succ j ih =>
    rw [Function.iterate_succ_apply', auxiliarySurvival_succ, ← uniformMean_mul_const]
    unfold embeddedAverage finiteClauseAverage
    apply uniformMean_congr
    intro C
    rw [filter_blockSet_left]
    exact ih _ _

theorem auxiliary_interpolation {r s k : ℕ} (hr : 0 < r) (hs : 0 < s) (m : ℕ) :
    binomialMean ((r : ℝ) / (r + s)) m (fun j =>
      auxiliaryProbability r k j * auxiliaryProbability s k (m - j)) ≤
      auxiliaryProbability (r + s) k m := by
  have hp0 : 0 ≤ (r : ℝ) / (r + s) := by positivity
  have hp1 : (r : ℝ) / (r + s) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < r + s)).mpr
    exact le_add_of_nonneg_right (Nat.cast_nonneg s)
  have h := iterate_compare_of_commute (auxiliaryAverage (n := r + s) k)
    (mixedAverage ((r : ℝ) / (r + s)) (embeddedAverage (Fin.castAdd s) k)
      (embeddedAverage (Fin.natAdd r) k))
    (fun _ _ h => finiteClauseAverage_mono _ h) (mixedAverage_mono hp0 hp1
      (fun _ _ h => finiteClauseAverage_mono _ h) (fun _ _ h => finiteClauseAverage_mono _ h))
    (finiteClauseAverage_commute_mix _ _ _ _) (globalAverage_ge_local hr hs) m Finset.univ
  change _ ≤ auxiliaryProbability (r + s) k m at h
  convert h using 1
  unfold embeddedAverage
  rw [mixed_finiteAverage_iterate]
  apply binomialMean_congr
  intro j hj
  change _ = ((embeddedAverage (Fin.castAdd s) k)^[j]
      ((embeddedAverage (Fin.natAdd r) k)^[m - j] alive)) Finset.univ
  rw [← blockSet_univ r s, local_iterates_block]
  rfl

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Transfer.lean
namespace OAI

/-!
The exact probability of distinct variables, birthday bounds, and deletion and
thinning comparisons transfer auxiliary probabilities to the proper-clause law.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def properFraction (n k : ℕ) : ℝ := (n.descFactorial k : ℝ) / (n : ℝ)^k

theorem card_injective_lists (n k : ℕ) :
    Fintype.card {f : Fin k → Fin n // Function.Injective f} = n.descFactorial k := by
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem properFraction_probability (n k : ℕ) :
    properFraction n k = uniformProbability (fun f : Fin k → Fin n => Function.Injective f) := by
  unfold properFraction uniformProbability
  simp only [← Nat.card_eq_fintype_card]
  simp only [Nat.card_eq_fintype_card, card_injective_lists, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]

theorem properFraction_nonneg (n k : ℕ) : 0 ≤ properFraction n k := by
  unfold properFraction
  positivity

theorem properFraction_le_one (n k : ℕ) : properFraction n k ≤ 1 := by
  rw [properFraction_probability]
  exact uniformProbability_le_one _

theorem repetition_count_mono {b n k : ℕ} (hbn : b ≤ n) :
    (b : ℝ)^k - b.descFactorial k ≤ (n : ℝ)^k - n.descFactorial k := by
  let e : {f : Fin k → Fin b // ¬ Function.Injective f} ↪
      {f : Fin k → Fin n // ¬ Function.Injective f} := {
    toFun := fun f => ⟨fun i => Fin.castLE hbn (f.val i), by
      intro hinj
      apply f.property
      intro i j hij
      apply hinj
      exact congrArg (Fin.castLE hbn) hij⟩
    inj' := by
      intro f g h
      apply Subtype.ext
      funext i
      apply Fin.castLE_injective hbn
      exact congrFun (congrArg Subtype.val h) i }
  have h := Fintype.card_le_of_embedding e
  have hf (v : ℕ) : Fintype.card {f : Fin k → Fin v // ¬ Function.Injective f} =
      v^k - v.descFactorial k := by
    simp only [Fintype.card_subtype_compl, card_injective_lists, Fintype.card_fun, Fintype.card_fin]
  have hd (v : ℕ) : v.descFactorial k ≤ v^k := by
    have h := Fintype.card_subtype_le (fun f : Fin k → Fin v => Function.Injective f)
    simpa only [card_injective_lists, Fintype.card_fun, Fintype.card_fin] using h
  rw [hf, hf] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simpa only [Nat.cast_sub (hd _), Nat.cast_pow] using h'

theorem properFraction_mul_kill {b n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    properFraction n k * killFraction b n k =
      (b.descFactorial k : ℝ) / ((2 : ℝ)^k * (n : ℝ)^k) := by
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hkn)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold properFraction killFraction
  rw [Nat.descFactorial_eq_factorial_mul_choose n k, Nat.descFactorial_eq_factorial_mul_choose b k]
  push_cast
  field_simp

theorem auxiliary_kill_le_repetition {b n k : ℕ} (hbn : b ≤ n) (hkn : k ≤ n)
    (hn : 0 < n) :
    ((b : ℝ) / (2 * n))^k ≤ 1 - properFraction n k +
      properFraction n k * killFraction b n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount := repetition_count_mono (k := k) hbn
  have hq := properFraction_le_one n k
  have hden : (0 : ℝ) < (2 : ℝ)^k * (n : ℝ)^k := by positivity
  have hp : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [properFraction_mul_kill hkn hn]
  unfold properFraction at hq ⊢
  rw [div_le_one (by positivity)] at hq
  rw [div_pow, mul_pow]
  have hnonneg : 0 ≤ (n : ℝ)^k - n.descFactorial k := sub_nonneg.mpr hq
  have hm := mul_le_mul_of_nonneg_right hp hnonneg
  have hd : (b : ℝ)^k - b.descFactorial k ≤
      (2 : ℝ)^k * ((n : ℝ)^k - n.descFactorial k) := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hd hden.le
  have he : (2 : ℝ)^k * ((n : ℝ)^k - n.descFactorial k) /
      ((2 : ℝ)^k * (n : ℝ)^k) = 1 - (n.descFactorial k : ℝ) / (n : ℝ)^k := by
    field_simp
  rw [he, sub_div] at hdiv
  linarith

theorem clauseAverage_alive {n k : ℕ} (hkn : k ≤ n) (S : Finset (Assignment n)) :
    clauseAverage k alive S = alive S * (1 - killFraction (forcedVariables S).card n k) := by
  by_cases hS : S.Nonempty
  · have h := singleUNSAT_eq hkn S
    have he : (uniformProbability (fun C : ProperClause n k => KillsSolutions S C)) =
        killingProbability k S := by
      apply uniformProbability_congr
      exact fun _ => (and_iff_right hS).symm
    rw [he, killingProbability_of_nonempty S hS] at h
    change killFraction _ _ _ = 1 - clauseAverage k alive S at h
    simp only [alive, if_pos hS, one_mul]
    linarith
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [clauseAverage, addClause, alive_empty, uniformMean_zero]

theorem auxiliaryAverage_le_proper {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    auxiliaryAverage k alive ≤ clauseAverage (n := n) k alive := by
  intro S
  rw [auxiliaryAverage_alive hn, clauseAverage_alive hkn]
  apply mul_le_mul_of_nonneg_left _ (alive_nonneg S)
  apply sub_le_sub_left
  have hb : (forcedVariables S).card ≤ n := by simpa using Finset.card_le_univ (forcedVariables S)
  have h := killFraction_le_pow hb hkn hn
  simpa only [forcedFraction, div_mul_eq_div_div_swap] using h

theorem scaled_proper_le_auxiliaryAverage {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    (fun S => properFraction n k * clauseAverage k alive S) ≤ auxiliaryAverage (n := n) k alive := by
  intro S
  change properFraction n k * clauseAverage k alive S ≤ auxiliaryAverage k alive S
  rw [auxiliaryAverage_alive hn, clauseAverage_alive hkn]
  have hb : (forcedVariables S).card ≤ n := by simpa using Finset.card_le_univ (forcedVariables S)
  have h := auxiliary_kill_le_repetition hb hkn hn
  have hh : properFraction n k * (1 - killFraction (forcedVariables S).card n k) ≤
      1 - (forcedFraction S / 2)^k := by
    unfold forcedFraction
    rw [div_div]
    rw [mul_comm (n : ℝ) 2]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hh (alive_nonneg S)
  nlinarith

theorem auxiliaryProbability_le_proper {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (m : ℕ) :
    auxiliaryProbability n k m ≤ properSATProbability n k m := by
  rw [properSATProbability_eq_survival]
  exact iterate_compare_of_commute (clauseAverage k) (auxiliaryAverage k)
    (fun _ _ h => finiteClauseAverage_mono _ h) (fun _ _ h => finiteClauseAverage_mono _ h)
    (finiteClauseAverage_commute _ _) (auxiliaryAverage_le_proper hn hkn) m Finset.univ

theorem proper_scaled_le_auxiliaryProbability {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (m : ℕ) :
    (properFraction n k)^m * properSATProbability n k m ≤ auxiliaryProbability n k m := by
  have hstep := scaled_proper_le_auxiliaryAverage hn hkn
  let B : (Finset (Assignment n) → ℝ) → (Finset (Assignment n) → ℝ) :=
    fun f S => properFraction n k * clauseAverage k f S
  have hB : Monotone B := by
    intro f g h S
    exact mul_le_mul_of_nonneg_left (finiteClauseAverage_mono _ h S) (properFraction_nonneg n k)
  have hcomm : Function.Commute (auxiliaryAverage (n := n) k) B := by
    intro f
    unfold B auxiliaryAverage embeddedAverage
    rw [finiteClauseAverage_const_mul]
    funext S
    congr 1
    exact congrFun (finiteClauseAverage_commute
      (fun C : AuxiliaryClause n k => fun σ => auxiliarySatisfies σ (embedAuxiliaryClause id C))
      (fun C : ProperClause n k => fun σ => SatisfiesClause σ C) f) S
  have hit (j : ℕ) (f : Finset (Assignment n) → ℝ) :
      B^[j] f = (fun S => (properFraction n k)^j * (clauseAverage k)^[j] f S) := by
    induction j with
    | zero => funext S; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold B clauseAverage
      funext S
      rw [uniformMean_const_mul]
      rw [Function.iterate_succ_apply', pow_succ]
      ring
  have h := iterate_compare_of_commute (auxiliaryAverage k) B
    (fun _ _ h => finiteClauseAverage_mono _ h) hB hcomm hstep m Finset.univ
  rw [hit] at h
  rw [properSATProbability_eq_survival]
  exact h

def repeatPairs (k : ℕ) : ℝ := (k.choose 2 : ℝ)

@[simp] theorem repeatPairs_zero : repeatPairs 0 = 0 := by norm_num [repeatPairs]

theorem repeatPairs_succ (k : ℕ) : repeatPairs (k + 1) = repeatPairs k + k := by
  simp only [repeatPairs, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
  ring

theorem repeatPairs_nonneg (k : ℕ) : 0 ≤ repeatPairs k := Nat.cast_nonneg _

theorem properFraction_succ {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    properFraction n (k + 1) = properFraction n k * (1 - (k : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold properFraction
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn, pow_succ]
  field_simp

theorem properFraction_lower {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    1 - repeatPairs k / n ≤ properFraction n k := by
  induction k with
  | zero => simp [properFraction]
  | succ k ih =>
    have hkn' : k ≤ n := by omega
    have hi := ih hkn'
    have hle := properFraction_le_one n k
    have hprod := mul_le_mul_of_nonneg_right hle (show 0 ≤ (k : ℝ) / n by positivity)
    rw [properFraction_succ hn hkn', repeatPairs_succ, add_div]
    nlinarith

theorem auxiliarySurvival_nonneg {n k : ℕ} (m : ℕ) (S : Finset (Assignment n)) :
    0 ≤ auxiliarySurvival k m S := by
  induction m generalizing S with
  | zero => exact alive_nonneg S
  | succ m ih => rw [auxiliarySurvival_succ]; exact uniformMean_nonneg (fun _ => ih _)

theorem auxiliarySurvival_le_one {n k : ℕ} (hn : 0 < n) (m : ℕ) (S : Finset (Assignment n)) :
    auxiliarySurvival k m S ≤ 1 := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  induction m generalizing S with
  | zero => exact alive_le_one S
  | succ m ih =>
    rw [auxiliarySurvival_succ, ← uniformMean_const (α := AuxiliaryClause n k) (1 : ℝ)]
    exact uniformMean_mono (fun _ => ih _)

theorem auxiliaryProbability_nonneg (n k m : ℕ) : 0 ≤ auxiliaryProbability n k m :=
  auxiliarySurvival_nonneg _ _

theorem auxiliaryProbability_le_one {n : ℕ} (hn : 0 < n) (k m : ℕ) :
    auxiliaryProbability n k m ≤ 1 := auxiliarySurvival_le_one hn _ _

theorem finite_model_sandwich {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (m : ℕ) :
    (properFraction n k)^m * properSATProbability n k m ≤ auxiliaryProbability n k m ∧
      auxiliaryProbability n k m ≤
        binomialMean (properFraction n k) m (properSATProbability n k) := by
  refine ⟨proper_scaled_le_auxiliaryProbability hn hkn m, ?_⟩
  apply (auxiliaryProbability_le_proper hn hkn m).trans
  rw [← binomialMean_const (properFraction n k) (properSATProbability n k m) m]
  apply binomialMean_mono (properFraction_nonneg n k) (properFraction_le_one n k)
  intro d hd
  exact properSATProbability_antitone hkn hd

theorem thinned_count_mean_bounds {n k m : ℕ} {L : ℝ} (hn : 0 < n) (hkn : k ≤ n)
    (hm : (m : ℝ) ≤ L * n) :
    (m : ℝ) - L * repeatPairs k ≤ binomialMean (properFraction n k) m (fun j => (j : ℝ)) ∧
      binomialMean (properFraction n k) m (fun j => (j : ℝ)) ≤ m := by
  rw [binomialMean_id]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := properFraction_lower hn hkn
  have hu := properFraction_le_one n k
  have h1 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have h2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ repeatPairs k / n by
    exact div_nonneg (repeatPairs_nonneg k) hn'.le)
  have he : L * n * (repeatPairs k / n) = L * repeatPairs k := by field_simp
  rw [he] at h2
  constructor
  · nlinarith
  · nlinarith

theorem exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - x by linarith)
  have hh : 1 ≤ Real.exp (2 * x) * (1 - x) := by nlinarith
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (2 * x))).mp
  rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero]
  simpa only [mul_comm] using hh

def transferFactor (k : ℕ) : ℝ := Real.exp (-2 * (capMultiplier k : ℝ) * repeatPairs k)

def transferLower (k : ℕ) : ℝ := transferFactor k / 2

theorem transferFactor_pos (k : ℕ) : 0 < transferFactor k := Real.exp_pos _

theorem transferLower_pos (k : ℕ) : 0 < transferLower k := div_pos (transferFactor_pos k) (by norm_num)

theorem properFraction_pow_lower {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hnrep : 2 * repeatPairs k ≤ n) (hm : m ≤ mainCap n k) :
    transferFactor k ≤ (properFraction n k)^m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ repeatPairs k / n := div_nonneg (repeatPairs_nonneg k) hn'.le
  have hx : repeatPairs k / n ≤ 1 / 2 := (div_le_iff₀ hn').mpr (by linarith)
  have hbase := (exp_neg_two_le_one_sub hx0 hx).trans (properFraction_lower hn hkn)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase m
  rw [← Real.exp_nat_mul] at hpow
  apply le_trans _ hpow
  apply Real.exp_le_exp.mpr
  have hm' : (m : ℝ) ≤ (capMultiplier k : ℝ) * n := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_right hm' hx0
  have he : ((capMultiplier k : ℝ) * n) * (repeatPairs k / n) =
      (capMultiplier k : ℝ) * repeatPairs k := by field_simp
  rw [he] at hh
  nlinarith

theorem auxiliaryProbability_center_lower {n k m : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (hnrep : 2 * repeatPairs k ≤ n) (herror : concentrationError n k ≤ 1 / 2)
    (hgap : (m : ℝ) + fluctuationWindow n k ≤ (n : ℝ) * center n k) :
    transferLower k ≤ auxiliaryProbability n k m := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcenter := center_le_capMultiplier (by omega : k ≤ n) hn0
  have hm : m ≤ mainCap n k := by
    have hw := (fluctuationWindow_pos (k := k) hn0).le
    have h := mul_le_mul_of_nonneg_left hcenter hn'.le
    have : (m : ℝ) ≤ (mainCap n k : ℝ) := by
      simp only [mainCap, Nat.cast_mul]
      nlinarith
    exact_mod_cast this
  have hprob := properSATProbability_center_lower hk hn hm hgap
  have hhalf : (1 / 2 : ℝ) ≤ properSATProbability n k m := by linarith
  have hmul := mul_le_mul (properFraction_pow_lower hn0 (by omega) hnrep hm) hhalf
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (properFraction_nonneg n k |> fun h => pow_nonneg h m)
  apply le_trans _ (proper_scaled_le_auxiliaryProbability hn0 (by omega) m)
  simpa only [transferLower, div_eq_mul_inv, one_mul] using hmul

theorem auxiliaryProbability_center_upper {n k m : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (hm : m ≤ mainCap n k)
    (hgap : (n : ℝ) * center n k + fluctuationWindow n k ≤ m) :
    auxiliaryProbability n k m ≤ concentrationError n k :=
  (auxiliaryProbability_le_proper (by omega) (by omega) m).trans
    (properSATProbability_center_upper hk hn hm hgap)

theorem binomialMean_square (p : ℝ) (m : ℕ) :
    binomialMean p m (fun j => (j : ℝ)^2) = m * p * (1 - p) + ((m : ℝ) * p)^2 := by
  induction m with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [binomialMean]
    have he : binomialMean p m (fun j => ((j + 1 : ℕ) : ℝ)^2) =
        binomialMean p m (fun j => (j : ℝ)^2) + 2 * ((m : ℝ) * p) + 1 := by
      calc
        _ = binomialMean p m (fun j => (j : ℝ)^2 + 2 * j + 1) := by
          apply binomialMean_congr
          intro j _
          push_cast
          ring
        _ = _ := by
          rw [binomialMean_add, binomialMean_add, binomialMean_const_mul,
            binomialMean_id, binomialMean_const]
    rw [he, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem binomialMean_centered_square (p : ℝ) (m : ℕ) :
    binomialMean p m (fun j => ((j : ℝ) - (m : ℝ) * p)^2) = (m : ℝ) * p * (1 - p) := by
  calc
    _ = binomialMean p m (fun j => (j : ℝ)^2 - 2 * ((m : ℝ) * p) * j + ((m : ℝ) * p)^2) := by
      apply binomialMean_congr
      intro j _
      ring
    _ = _ := by
      rw [binomialMean_add, binomialMean_sub, binomialMean_const_mul,
        binomialMean_const, binomialMean_square, binomialMean_id]
      ring

theorem binomialMean_div_const (p c : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    binomialMean p m (fun j => f j / c) = binomialMean p m f / c := by
  simp only [div_eq_mul_inv, binomialMean_mul_const]

theorem binomialMean_all_success {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (f : ℕ → ℝ) (hf : ∀ j ≤ m, 0 ≤ f j) :
    p^m * f m ≤ binomialMean p m f := by
  induction m generalizing f with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [binomialMean, pow_succ]
    have h0 := binomialMean_nonneg hp0 hp1 (m := m) (f := f) (fun j hj => hf j (by omega))
    have h1 := ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega))
    have hm := mul_le_mul_of_nonneg_left h1 hp0
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) h0]

theorem product_lower_two_deviations {κ x y a b : ℝ} (hκ : 0 ≤ κ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : x < 1 → κ ≤ a) (hby : y < 1 → κ ≤ b) :
    κ^2 * (1 - x - y) ≤ a * b := by
  by_cases hx1 : x < 1
  · by_cases hy1 : y < 1
    · have hprod := mul_le_mul (hax hx1) (hby hy1) hκ ha
      have hle : κ^2 * (1 - x - y) ≤ κ^2 :=
        by
          have hh : 1 - x - y ≤ 1 := by linarith
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (sq_nonneg κ)
      nlinarith
    · have hle : κ^2 * (1 - x - y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) (by linarith)
      exact hle.trans (mul_nonneg ha hb)
  · have hle : κ^2 * (1 - x - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) (by linarith)
    exact hle.trans (mul_nonneg ha hb)

def samplingError (n k : ℕ) : ℝ :=
  (capMultiplier k : ℝ) * n / (fluctuationWindow n k)^2

theorem samplingError_nonneg (n k : ℕ) : 0 ≤ samplingError n k := by
  unfold samplingError
  positivity

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/CenterComparison.lean
namespace OAI

/-!
Partition interpolation and concentration yield summable-error comparisons
for centers of two blocks and of neighboring sizes.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

theorem auxiliary_interpolation_center_lower {r s k m : ℕ} (hk : 3 ≤ k)
    (hr : k + 1 ≤ r) (hs : k + 1 ≤ s)
    (hrrep : 2 * repeatPairs k ≤ r) (hsrep : 2 * repeatPairs k ≤ s)
    (hrerr : concentrationError r k ≤ 1 / 2) (hserr : concentrationError s k ≤ 1 / 2)
    (hm : (m : ℝ) ≤ (capMultiplier k : ℝ) * ((r : ℝ) + s))
    (hgapr : (m : ℝ) * ((r : ℝ) / (r + s)) + 2 * fluctuationWindow r k ≤ (r : ℝ) * center r k)
    (hgaps : (m : ℝ) * ((s : ℝ) / (r + s)) + 2 * fluctuationWindow s k ≤ (s : ℝ) * center s k) :
    (transferLower k)^2 * (1 - samplingError r k - samplingError s k) ≤
      auxiliaryProbability (r + s) k m := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  let p : ℝ := (r : ℝ) / (r + s)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_one (by positivity : (0 : ℝ) < r + s)).mpr
    linarith
  have hpq : 1 - p = (s : ℝ) / (r + s) := by dsimp [p]; field_simp; ring
  have hwr := fluctuationWindow_pos (k := k) hr0
  have hws := fluctuationWindow_pos (k := k) hs0
  have hpoint : ∀ j ≤ m,
      (transferLower k)^2 * (1 - ((j : ℝ) - m * p)^2 / (fluctuationWindow r k)^2 -
        ((j : ℝ) - m * p)^2 / (fluctuationWindow s k)^2) ≤
      auxiliaryProbability r k j * auxiliaryProbability s k (m - j) := by
    intro j hj
    apply product_lower_two_deviations (transferLower_pos k).le (by positivity) (by positivity)
      (auxiliaryProbability_nonneg r k j) (auxiliaryProbability_nonneg s k (m - j))
    · intro hdev
      apply auxiliaryProbability_center_lower hk hr hrrep hrerr
      have hsq : ((j : ℝ) - m * p)^2 < (fluctuationWindow r k)^2 :=
        (div_lt_one (sq_pos_of_pos hwr)).mp hdev
      by_contra hgap
      have hdiff : fluctuationWindow r k < (j : ℝ) - m * p := by
        change (m : ℝ) * p + 2 * fluctuationWindow r k ≤ (r : ℝ) * center r k at hgapr
        linarith
      nlinarith
    · intro hdev
      apply auxiliaryProbability_center_lower hk hs hsrep hserr
      have hsq : ((j : ℝ) - m * p)^2 < (fluctuationWindow s k)^2 :=
        (div_lt_one (sq_pos_of_pos hws)).mp hdev
      rw [← hpq] at hgaps
      rw [Nat.cast_sub hj]
      by_contra hgap
      have hdiff : fluctuationWindow s k < -((j : ℝ) - m * p) := by linarith
      nlinarith
  have hmean := binomialMean_mono hp0 hp1 hpoint
  rw [binomialMean_const_mul, binomialMean_sub, binomialMean_sub, binomialMean_const,
    binomialMean_div_const, binomialMean_div_const, binomialMean_centered_square] at hmean
  apply le_trans _ (hmean.trans (auxiliary_interpolation hr0 hs0 m))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hmp : (m : ℝ) * p ≤ (capMultiplier k : ℝ) * r := by
    have h := mul_le_mul_of_nonneg_right hm hp0
    have he : ((capMultiplier k : ℝ) * ((r : ℝ) + s)) * p =
        (capMultiplier k : ℝ) * r := by dsimp [p]; field_simp
    simpa only [he] using h
  have hmq : (m : ℝ) * (1 - p) ≤ (capMultiplier k : ℝ) * s := by
    have h := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hp1)
    have he : ((capMultiplier k : ℝ) * ((r : ℝ) + s)) * (1 - p) =
        (capMultiplier k : ℝ) * s := by rw [hpq]; field_simp
    simpa only [he] using h
  have hvr : (m : ℝ) * p * (1 - p) ≤ (capMultiplier k : ℝ) * r := by
    have h := mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 by linarith)
      (mul_nonneg (Nat.cast_nonneg m) hp0)
    nlinarith
  have hvs : (m : ℝ) * p * (1 - p) ≤ (capMultiplier k : ℝ) * s := by
    have h := mul_le_mul_of_nonneg_left hp1
      (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hp1))
    nlinarith
  have hfr := div_le_div_of_nonneg_right hvr (sq_nonneg (fluctuationWindow r k))
  have hfs := div_le_div_of_nonneg_right hvs (sq_nonneg (fluctuationWindow s k))
  unfold samplingError
  linarith

def densityWindow (n k : ℕ) : ℝ := (n : ℝ)^(-delta k)

theorem densityWindow_pos {n k : ℕ} (hn : 0 < n) : 0 < densityWindow n k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem fluctuationWindow_eq_mul {n k : ℕ} (hn : 0 < n) :
    fluctuationWindow n k = (n : ℝ) * densityWindow n k := by
  unfold fluctuationWindow densityWindow
  rw [sub_eq_add_neg, Real.rpow_add (by exact_mod_cast hn), Real.rpow_one]

theorem fluctuationWindow_one_le {n k : ℕ} (hk : 3 ≤ k) (hn : 0 < n) :
    1 ≤ fluctuationWindow n k := by
  apply Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h := delta_lt_half hk
  linarith

theorem densityWindow_antitone {r s k : ℕ} (hk : 3 ≤ k) (hr : 0 < r) (hrs : r ≤ s) :
    densityWindow s k ≤ densityWindow r k :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hr) (by exact_mod_cast hrs)
    (neg_nonpos.mpr (delta_pos hk).le)

theorem densityWindow_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => densityWindow n k) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (delta_pos hk)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem concentrationError_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => concentrationError n k) Filter.atTop (nhds 0) := by
  have hη : 0 < eta k := by rw [eta_eq_twice_delta]; positivity [delta_pos hk]
  have ht := (tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [concentrationError, Function.comp_apply, mul_zero] using ht.const_mul (varianceConstant k)

theorem samplingError_identity {n k : ℕ} (hn : 0 < n) :
    samplingError n k = (capMultiplier k : ℝ) * (n : ℝ)^(-(1 - 2 * delta k)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold samplingError fluctuationWindow
  rw [← Real.rpow_two ((n : ℝ)^(1 - delta k)), ← Real.rpow_mul hn'.le]
  have he : -(1 - 2 * delta k) = 1 - (1 - delta k) * 2 := by ring
  rw [he, Real.rpow_sub hn', Real.rpow_one]
  ring

theorem samplingError_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => samplingError n k) Filter.atTop (nhds 0) := by
  have hd : 0 < 1 - 2 * delta k := by linarith [delta_lt_half hk]
  have ht := (tendsto_rpow_neg_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : Filter.Tendsto (fun n : ℕ => (capMultiplier k : ℝ) * (n : ℝ)^(-(1 - 2 * delta k)))
      Filter.atTop (nhds 0) := by simpa only [Function.comp_apply, mul_zero] using ht.const_mul (capMultiplier k : ℝ)
  apply ht'.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (samplingError_identity (k := k) (by omega)).symm

theorem fluctuationWindow_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => fluctuationWindow n k) Filter.atTop Filter.atTop := by
  have hd : 0 < 1 - delta k := by linarith [delta_lt_half hk]
  exact (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem center_lower_of_auxiliary_probability {n k : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hcL : c ≤ capMultiplier k)
    (hprob : concentrationError n k < auxiliaryProbability n k ⌊c * n⌋₊) :
    c - 2 * densityWindow n k < center n k := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hf := Nat.floor_le (mul_nonneg hc0 hn'.le)
  have hm : ⌊c * (n : ℝ)⌋₊ ≤ mainCap n k := by
    have h := hf.trans (mul_le_mul_of_nonneg_right hcL hn'.le)
    exact_mod_cast (show (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ (mainCap n k : ℝ) by
      simpa only [mainCap, Nat.cast_mul] using h)
  by_contra h
  have hw := fluctuationWindow_one_le (n := n) hk hn0
  have he := fluctuationWindow_eq_mul (k := k) hn0
  have hc : center n k + 2 * densityWindow n k ≤ c := by linarith
  have hmul := mul_le_mul_of_nonneg_left hc hn'.le
  have hfloor := Nat.lt_floor_add_one (c * (n : ℝ))
  have hgap : (n : ℝ) * center n k + fluctuationWindow n k ≤ ⌊c * (n : ℝ)⌋₊ := by
    nlinarith
  exact not_lt_of_ge (auxiliaryProbability_center_upper hk hn hm hgap) hprob

theorem center_sum_comparison_of_bounds {r s k : ℕ} (hk : 3 ≤ k)
    (hr : k + 1 ≤ r) (hs : k + 1 ≤ s)
    (hrrep : 2 * repeatPairs k ≤ r) (hsrep : 2 * repeatPairs k ≤ s)
    (hrerr : concentrationError r k ≤ 1 / 2) (hserr : concentrationError s k ≤ 1 / 2)
    (hrsample : samplingError r k ≤ 1 / 4) (hssample : samplingError s k ≤ 1 / 4)
    (hNerr : concentrationError (r + s) k < (transferLower k)^2 / 2)
    (hlow : 2 * densityWindow (min r s) k ≤ min (center r k) (center s k)) :
    min (center r k) (center s k) - 4 * densityWindow (min r s) k ≤ center (r + s) k := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hu0 : 0 < min r s := lt_min hr0 hs0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hN' : (0 : ℝ) < (r : ℝ) + s := by positivity
  let c := min (center r k) (center s k) - 2 * densityWindow (min r s) k
  have hc0 : 0 ≤ c := sub_nonneg.mpr hlow
  have hcL : c ≤ capMultiplier k := by
    have hh := (min_le_left (center r k) (center s k)).trans (center_le_capMultiplier (by omega) hr0)
    dsimp [c]
    have hp := (densityWindow_pos (k := k) hu0).le
    linarith
  have hcr : c + 2 * densityWindow r k ≤ center r k := by
    have hd := densityWindow_antitone hk hu0 (min_le_left r s)
    have hh := min_le_left (center r k) (center s k)
    dsimp [c]
    linarith
  have hcs : c + 2 * densityWindow s k ≤ center s k := by
    have hd := densityWindow_antitone hk hu0 (min_le_right r s)
    have hh := min_le_right (center r k) (center s k)
    dsimp [c]
    linarith
  let m := ⌊c * ((r : ℝ) + s)⌋₊
  have hm : (m : ℝ) ≤ c * ((r : ℝ) + s) := Nat.floor_le (mul_nonneg hc0 hN'.le)
  have hmr : (m : ℝ) * ((r : ℝ) / (r + s)) ≤ c * r := by
    have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ (r : ℝ) / (r + s) by positivity)
    have he : c * ((r : ℝ) + s) * ((r : ℝ) / (r + s)) = c * r := by field_simp
    rwa [he] at hh
  have hms : (m : ℝ) * ((s : ℝ) / (r + s)) ≤ c * s := by
    have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ (s : ℝ) / (r + s) by positivity)
    have he : c * ((r : ℝ) + s) * ((s : ℝ) / (r + s)) = c * s := by field_simp
    rwa [he] at hh
  have hprob := auxiliary_interpolation_center_lower hk hr hs hrrep hsrep hrerr hserr
    (hm.trans (mul_le_mul_of_nonneg_right hcL hN'.le))
    (show (m : ℝ) * ((r : ℝ) / (r + s)) + 2 * fluctuationWindow r k ≤ (r : ℝ) * center r k by
      rw [fluctuationWindow_eq_mul hr0]
      have hh := mul_le_mul_of_nonneg_left hcr hr'.le
      nlinarith)
    (show (m : ℝ) * ((s : ℝ) / (r + s)) + 2 * fluctuationWindow s k ≤ (s : ℝ) * center s k by
      rw [fluctuationWindow_eq_mul hs0]
      have hh := mul_le_mul_of_nonneg_left hcs hs'.le
      nlinarith)
  have hhalf : (transferLower k)^2 / 2 ≤ auxiliaryProbability (r + s) k m := by
    have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - samplingError r k - samplingError s k by linarith)
      (sq_nonneg (transferLower k))
    nlinarith
  have hcN := center_lower_of_auxiliary_probability hk (by omega : k + 1 ≤ r + s) hc0 hcL
    (show concentrationError (r + s) k < auxiliaryProbability (r + s) k ⌊c * ((r + s : ℕ) : ℝ)⌋₊ by
      simpa only [Nat.cast_add, ← show ⌊c * ((r : ℝ) + s)⌋₊ = m from rfl] using hNerr.trans_le hhalf)
  have hd := densityWindow_antitone hk hu0 (show min r s ≤ r + s by omega)
  dsimp [c] at hcN
  linarith

def neighborFactor (k : ℕ) : ℝ := Real.exp (-2 * (capMultiplier k : ℝ))

def neighborLower (k : ℕ) : ℝ := neighborFactor k * transferLower k

theorem neighborLower_pos (k : ℕ) : 0 < neighborLower k :=
  mul_pos (Real.exp_pos _) (transferLower_pos k)

@[simp] theorem auxiliaryProbability_zero (n k : ℕ) : auxiliaryProbability n k 0 = 1 := by
  simp only [auxiliaryProbability, auxiliarySurvival, Function.iterate_zero, id_eq, alive_univ]

theorem neighbor_all_left {s k m : ℕ} (hs : 0 < s) :
    ((s : ℝ) / (s + 1))^m * auxiliaryProbability s k m ≤ auxiliaryProbability (s + 1) k m := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hp0 : 0 ≤ (s : ℝ) / (s + 1) := by positivity
  have hp1 : (s : ℝ) / (s + 1) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < s + 1)).mpr
    linarith
  have h := binomialMean_all_success hp0 hp1 m
    (fun j => auxiliaryProbability s k j * auxiliaryProbability 1 k (m - j))
    (fun j _ => mul_nonneg (auxiliaryProbability_nonneg _ _ _) (auxiliaryProbability_nonneg _ _ _))
  simp only [Nat.sub_self, auxiliaryProbability_zero, mul_one] at h
  apply h.trans
  simpa only [Nat.cast_one] using (auxiliary_interpolation (k := k) hs (by omega : 0 < 1) m)

theorem neighbor_pow_lower {s k m : ℕ} (hs : 0 < s)
    (hm : (m : ℝ) ≤ (capMultiplier k : ℝ) * ((s : ℝ) + 1)) :
    neighborFactor k ≤ ((s : ℝ) / (s + 1))^m := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hN : (0 : ℝ) < s + 1 := by linarith
  have hx0 : (0 : ℝ) ≤ 1 / ((s : ℝ) + 1) := by positivity
  have hx : (1 : ℝ) / ((s : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).mpr
    linarith
  have hbase := exp_neg_two_le_one_sub hx0 hx
  have he : 1 - (1 : ℝ) / ((s : ℝ) + 1) = (s : ℝ) / (s + 1) := by field_simp; ring
  rw [he] at hbase
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase m
  rw [← Real.exp_nat_mul] at hpow
  apply le_trans _ hpow
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hm hx0
  have he' : (capMultiplier k : ℝ) * ((s : ℝ) + 1) * (1 / ((s : ℝ) + 1)) = capMultiplier k := by field_simp
  rw [he'] at hh
  nlinarith

theorem center_neighbor_comparison_of_bounds {s k : ℕ} (hk : 3 ≤ k)
    (hs : k + 1 ≤ s) (hsrep : 2 * repeatPairs k ≤ s)
    (hserr : concentrationError s k ≤ 1 / 2)
    (hNerr : concentrationError (s + 1) k < neighborLower k)
    (hlow : 2 * densityWindow s k ≤ center s k)
    (hwindow : (capMultiplier k : ℝ) ≤ fluctuationWindow s k) :
    center s k - 4 * densityWindow s k ≤ center (s + 1) k := by
  have hs0 : 0 < s := by omega
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  let c := center s k - 2 * densityWindow s k
  have hc0 : 0 ≤ c := sub_nonneg.mpr hlow
  have hcenter := center_le_capMultiplier (by omega : k ≤ s) hs0
  have hcL : c ≤ capMultiplier k := by
    have hp := (densityWindow_pos (k := k) hs0).le
    dsimp [c]
    linarith
  let m := ⌊c * ((s : ℝ) + 1)⌋₊
  have hm : (m : ℝ) ≤ c * ((s : ℝ) + 1) := Nat.floor_le (by positivity)
  have hmL := hm.trans (mul_le_mul_of_nonneg_right hcL (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1))
  have hgap : (m : ℝ) + fluctuationWindow s k ≤ (s : ℝ) * center s k := by
    have hw := fluctuationWindow_eq_mul (k := k) hs0
    have he : c * ((s : ℝ) + 1) = (s : ℝ) * center s k - 2 * fluctuationWindow s k + c := by
      rw [hw]
      dsimp [c]
      ring
    rw [he] at hm
    linarith
  have hlocal := auxiliaryProbability_center_lower hk hs hsrep hserr hgap
  have hpow := neighbor_pow_lower (k := k) hs0 hmL
  have hprod := mul_le_mul hpow hlocal (transferLower_pos k).le
    (pow_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) / (s + 1)) m)
  have hprob : neighborLower k ≤ auxiliaryProbability (s + 1) k m :=
    hprod.trans (neighbor_all_left hs0)
  have hcN := center_lower_of_auxiliary_probability hk (by omega : k + 1 ≤ s + 1) hc0 hcL
    (show concentrationError (s + 1) k < auxiliaryProbability (s + 1) k ⌊c * ((s + 1 : ℕ) : ℝ)⌋₊ by
      simpa only [Nat.cast_add, Nat.cast_one] using hNerr.trans_le hprob)
  have hd := densityWindow_antitone hk hs0 (Nat.le_succ s)
  dsimp [c] at hcN
  linarith

structure CenterRegular (k n : ℕ) : Prop where
  size : k + 1 ≤ n
  repetition : 2 * repeatPairs k ≤ n
  error : concentrationError n k ≤ 1 / 2
  sampling : samplingError n k ≤ 1 / 4
  sumError : concentrationError n k < (transferLower k)^2 / 2
  neighborError : concentrationError n k < neighborLower k
  centerLower : lowerCenterBound ≤ center n k
  densitySmall : 2 * densityWindow n k ≤ lowerCenterBound
  windowLarge : (capMultiplier k : ℝ) ≤ fluctuationWindow n k

theorem centerRegular_eventually (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop, CenterRegular k n := by
  have hsize : ∀ᶠ n : ℕ in Filter.atTop, k + 1 ≤ n := Filter.eventually_ge_atTop _
  have hrep := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Filter.eventually_ge_atTop (2 * repeatPairs k))
  have he := (concentrationError_tendsto k hk).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hs := (samplingError_tendsto k hk).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  have heSum := (concentrationError_tendsto k hk).eventually_lt_const
    (div_pos (sq_pos_of_pos (transferLower_pos k)) (by norm_num) : (0 : ℝ) < (transferLower k)^2 / 2)
  have heNeighbor := (concentrationError_tendsto k hk).eventually_lt_const (neighborLower_pos k)
  have hd := (densityWindow_tendsto k hk).eventually_lt_const
    (div_pos lowerCenterBound_pos (by norm_num) : (0 : ℝ) < lowerCenterBound / 2)
  have hw := (fluctuationWindow_tendsto k hk).eventually (Filter.eventually_ge_atTop (capMultiplier k : ℝ))
  filter_upwards [hsize, hrep, he, hs, heSum, heNeighbor, center_bounds_eventually k hk, hd, hw]
    with n hn hr he hs hes hen hc hd hw
  exact ⟨hn, hr, he.le, hs.le, hes, hen, hc.1, by linarith, hw⟩

theorem center_comparisons (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ,
      (∀ r ≥ N, ∀ s ≥ N,
        min (center r k) (center s k) - 4 * densityWindow (min r s) k ≤ center (r + s) k) ∧
      (∀ s ≥ N, center s k - 4 * densityWindow s k ≤ center (s + 1) k) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (centerRegular_eventually k hk)
  refine ⟨N, ?_, ?_⟩
  · intro r hr s hs
    have hR := hN r hr
    have hS := hN s hs
    have hU := hN (min r s) (le_min hr hs)
    have hT := hN (r + s) (by omega)
    exact center_sum_comparison_of_bounds hk hR.size hS.size hR.repetition hS.repetition
      hR.error hS.error hR.sampling hS.sampling hT.sumError
      (hU.densitySmall.trans (le_min hR.centerLower hS.centerLower))
  · intro s hs
    have hS := hN s hs
    have hT := hN (s + 1) (by omega)
    exact center_neighbor_comparison_of_bounds hk hS.size hS.repetition hS.error hT.neighborError
      (hS.densitySmall.trans hS.centerLower) hS.windowLarge

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Convergence.lean
namespace OAI

/-!
A balanced-block geometric potential proves convergence from boundedness and
summable-min comparisons, including block counts that are not powers of two.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def balanceConstant (β : ℝ) : ℝ := (3 : ℝ)^β / ((3 / 2 : ℝ)^β - 1)

theorem balanceConstant_pos {β : ℝ} (hβ : 0 < β) : 0 < balanceConstant β :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hβ))

theorem balanced_power_potential {β a b q : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (hq : 0 < q) (haq : q / 3 ≤ a) (hbq : b ≤ q / (3 / 2)) :
    a^(-β) ≤ balanceConstant β * (b^(-β) - q^(-β)) := by
  have hA := Real.rpow_le_rpow_of_nonpos (div_pos hq (by norm_num)) haq (neg_nonpos.mpr hβ.le)
  rw [Real.div_rpow hq.le (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    div_inv_eq_mul] at hA
  have hB := Real.rpow_le_rpow_of_nonpos hb hbq (neg_nonpos.mpr hβ.le)
  rw [Real.div_rpow hq.le (by norm_num : (0 : ℝ) ≤ 3 / 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), div_inv_eq_mul] at hB
  have hd : (3 / 2 : ℝ)^β - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hβ))
  have hf : balanceConstant β * ((3 / 2 : ℝ)^β - 1) = (3 : ℝ)^β := by
    exact div_mul_cancel₀ _ hd
  calc
    a^(-β) ≤ q^(-β) * (3 : ℝ)^β := hA
    _ = balanceConstant β * (q^(-β) * ((3 / 2 : ℝ)^β - 1)) := by rw [← hf]; ring
    _ ≤ balanceConstant β * (b^(-β) - q^(-β)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hB]) (balanceConstant_pos hβ).le

theorem balanced_blocks_bound (u : ℕ → ℝ) {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    {N s : ℕ} (hsN : N ≤ s) (hs : 0 < s)
    (hadd : ∀ r ≥ N, ∀ t ≥ N,
      min (u r) (u t) - A * (min r t : ℝ)^(-β) ≤ u (r + t))
    (hnext : u s - A * (s : ℝ)^(-β) ≤ u (s + 1)) :
    ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, r ≤ q →
      u s - A * (s : ℝ)^(-β) -
        A * balanceConstant β * (s : ℝ)^(-β) * (1 - (q : ℝ)^(-β)) ≤ u (q * s + r) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq r hr
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hpow : 0 ≤ (s : ℝ)^(-β) := (Real.rpow_pos_of_pos hs' _).le
    have hcoef : 0 ≤ A * balanceConstant β * (s : ℝ)^(-β) :=
      mul_nonneg (mul_nonneg hA (balanceConstant_pos hβ).le) hpow
    by_cases hq1 : q = 1
    · subst q
      have hr' : r = 0 ∨ r = 1 := by omega
      rcases hr' with hr0 | hr1
      · subst r
        simp only [Nat.cast_one, Real.one_rpow, sub_self, mul_zero, sub_zero, one_mul, add_zero]
        exact sub_le_self _ (mul_nonneg hA hpow)
      · subst r
        simpa only [Nat.cast_one, Real.one_rpow, sub_self, mul_zero, sub_zero, one_mul] using hnext
    · have hq2 : 2 ≤ q := by omega
      let a := q / 2
      let b := q - a
      let r₁ := min r a
      let r₂ := r - r₁
      have ha : 1 ≤ a := by dsimp [a]; omega
      have hb : 1 ≤ b := by dsimp [b, a]; omega
      have haq : a < q := by dsimp [a]; omega
      have hbq : b < q := by dsimp [b, a]; omega
      have hab : a ≤ b := by dsimp [a, b]; omega
      have habq : a + b = q := by dsimp [b, a]; omega
      have hqa : q ≤ 3 * a := by dsimp [a]; omega
      have hbq' : 3 * b ≤ 2 * q := by dsimp [b, a]; omega
      have hr₁ : r₁ ≤ a := min_le_right r a
      have hr₂ : r₂ ≤ b := by dsimp [r₂, r₁, b]; omega
      have hrr : r₁ + r₂ = r := by dsimp [r₂, r₁]; omega
      have hiA := ih a haq ha r₁ hr₁
      have hiB := ih b hbq hb r₂ hr₂
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have habpow : (b : ℝ)^(-β) ≤ (a : ℝ)^(-β) :=
        Real.rpow_le_rpow_of_nonpos ha' (by exact_mod_cast hab) (neg_nonpos.mpr hβ.le)
      have hchild : u s - A * (s : ℝ)^(-β) -
          A * balanceConstant β * (s : ℝ)^(-β) * (1 - (b : ℝ)^(-β)) ≤
          min (u (a * s + r₁)) (u (b * s + r₂)) := by
        apply le_min
        · have hh := mul_le_mul_of_nonneg_left habpow hcoef
          nlinarith
        · exact hiB
      have hsizeA : N ≤ a * s + r₁ := by nlinarith
      have hsizeB : N ≤ b * s + r₂ := by nlinarith
      have hsize : a * s ≤ min (a * s + r₁) (b * s + r₂) := by
        apply le_min <;> nlinarith
      have hminpos : (0 : ℝ) < (a : ℝ) * s := mul_pos ha' hs'
      have hminpow := Real.rpow_le_rpow_of_nonpos hminpos
        (show (a : ℝ) * s ≤ (min (a * s + r₁) (b * s + r₂) : ℝ) by exact_mod_cast hsize)
        (neg_nonpos.mpr hβ.le)
      rw [Real.mul_rpow ha'.le hs'.le] at hminpow
      have herr := mul_le_mul_of_nonneg_left hminpow hA
      have hpotential := balanced_power_potential hβ hb' hq'
        (show (q : ℝ) / 3 ≤ a by
          have hh : (q : ℝ) ≤ 3 * a := by exact_mod_cast hqa
          linarith)
        (show (b : ℝ) ≤ q / (3 / 2) by
          have hh : 3 * (b : ℝ) ≤ 2 * q := by exact_mod_cast hbq'
          linarith)
      have hpot := mul_le_mul_of_nonneg_left hpotential (mul_nonneg hA hpow)
      have hc := hadd (a * s + r₁) hsizeA (b * s + r₂) hsizeB
      have he : a * s + r₁ + (b * s + r₂) = q * s + r := by
        calc
          _ = (a + b) * s + (r₁ + r₂) := by ring
          _ = _ := by rw [habq, hrr]
      rw [he] at hc
      simp only [Nat.cast_add, Nat.cast_mul] at hc
      nlinarith

theorem balanced_tail_bound (u : ℕ → ℝ) {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    {N s : ℕ} (hsN : N ≤ s) (hs : 0 < s)
    (hadd : ∀ r ≥ N, ∀ t ≥ N,
      min (u r) (u t) - A * (min r t : ℝ)^(-β) ≤ u (r + t))
    (hnext : u s - A * (s : ℝ)^(-β) ≤ u (s + 1)) :
    ∀ n ≥ s * s,
      u s - A * (1 + balanceConstant β) * (s : ℝ)^(-β) ≤ u n := by
  intro n hn
  have hq : s ≤ n / s := (Nat.le_div_iff_mul_le hs).mpr hn
  have hr : n % s ≤ n / s := (Nat.mod_lt n hs).le.trans hq
  have hb := balanced_blocks_bound u hA hβ hsN hs hadd hnext (n / s) (by omega) (n % s) hr
  rw [Nat.mul_comm (n / s) s, Nat.div_add_mod] at hb
  have hcoef : 0 ≤ A * balanceConstant β * (s : ℝ)^(-β) * ((n / s : ℕ) : ℝ)^(-β) := by
    have hB := (balanceConstant_pos hβ).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hA hB) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  nlinarith

theorem summable_min_convergence (u : ℕ → ℝ) {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hUpper : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hLower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u)
    (hcompare : ∃ N : ℕ,
      (∀ r ≥ N, ∀ s ≥ N, min (u r) (u s) - A * (min r s : ℝ)^(-β) ≤ u (r + s)) ∧
      (∀ s ≥ N, u s - A * (s : ℝ)^(-β) ≤ u (s + 1))) :
    Filter.Tendsto u Filter.atTop (nhds (Filter.limsup u Filter.atTop)) := by
  obtain ⟨N, hadd, hnext⟩ := hcompare
  let α := Filter.limsup u Filter.atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := (α - a) / 3
    have hε : 0 < ε := by dsimp [ε, α]; linarith
    have ht := (tendsto_rpow_neg_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hcost : Filter.Tendsto (fun s : ℕ => A * (1 + balanceConstant β) * (s : ℝ)^(-β))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_apply, mul_zero] using ht.const_mul (A * (1 + balanceConstant β))
    have hsmall := hcost.eventually_lt_const hε
    have hhigh : ∃ᶠ s : ℕ in Filter.atTop, α - ε < u s :=
      Filter.frequently_lt_of_lt_limsup hLower.isCoboundedUnder_le (by change α - ε < α; linarith)
    have hgood : ∀ᶠ s : ℕ in Filter.atTop,
        N ≤ s ∧ 0 < s ∧ A * (1 + balanceConstant β) * (s : ℝ)^(-β) < ε := by
      filter_upwards [Filter.eventually_ge_atTop (max N 1), hsmall] with s hs he
      exact ⟨by omega, by omega, he⟩
    obtain ⟨s, hsHigh, hsN, hs, hsSmall⟩ := (hhigh.and_eventually hgood).exists
    have htail := balanced_tail_bound u hA hβ hsN hs hadd (hnext s hsN)
    filter_upwards [Filter.eventually_ge_atTop (s * s)] with n hn
    have hh := htail n hn
    dsimp [ε] at hsHigh hsSmall
    linarith
  · intro a ha
    exact Filter.eventually_lt_of_limsup_lt ha hUpper

end

end FixedClauseThreshold

end OAI

-- OpenAI, RandomSAT/Main.lean
namespace OAI

/-!
For every fixed clause size at least three, the proper-clause satisfiability
probability has a positive finite limiting threshold. No conclusion is asserted
at the critical density.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

open scoped Classical

def limitingCenter (k : ℕ) : ℝ := Filter.limsup (fun n : ℕ => center n k) Filter.atTop

theorem center_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => center n k) Filter.atTop (nhds (limitingCenter k)) := by
  have hb := center_bounds_eventually k hk
  have hUpper : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ => center n k) :=
    Filter.isBoundedUnder_of_eventually_le (hb.mono (fun _ h => h.2))
  have hLower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ => center n k) :=
    Filter.isBoundedUnder_of_eventually_ge (hb.mono (fun _ h => h.1))
  apply summable_min_convergence (fun n => center n k) (by norm_num : (0 : ℝ) ≤ 4)
    (delta_pos hk) hUpper hLower
  obtain ⟨N, hadd, hnext⟩ := center_comparisons k hk
  refine ⟨N, ?_, ?_⟩
  · intro r hr s hs
    simpa only [densityWindow, Nat.cast_min] using hadd r hr s hs
  · intro s hs
    exact hnext s hs

theorem limitingCenter_bounds (k : ℕ) (hk : 3 ≤ k) :
    lowerCenterBound ≤ limitingCenter k ∧ limitingCenter k ≤ (2 : ℝ)^k + 1 := by
  have ht := center_tendsto k hk
  have hb := center_bounds_eventually k hk
  exact ⟨ge_of_tendsto ht (hb.mono (fun _ h => h.1)), le_of_tendsto ht (hb.mono (fun _ h => h.2))⟩

theorem limitingCenter_pos (k : ℕ) (hk : 3 ≤ k) : 0 < limitingCenter k :=
  lowerCenterBound_pos.trans_le (limitingCenter_bounds k hk).1

theorem limitingCenter_lt_cap (k : ℕ) (hk : 3 ≤ k) : limitingCenter k < capMultiplier k := by
  have hp : (1 : ℝ) < 2^k := one_lt_pow₀ (by norm_num) (by omega : k ≠ 0)
  have he : (capMultiplier k : ℝ) = 2^k * 2 := by simp [capMultiplier, pow_succ]
  rw [he]
  have h := (limitingCenter_bounds k hk).2
  linarith

theorem floor_density_le_cap {n k : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hcL : c ≤ capMultiplier k) :
    ⌊c * (n : ℝ)⌋₊ ≤ mainCap n k := by
  have h := (Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))).trans
    (mul_le_mul_of_nonneg_right hcL (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  exact_mod_cast (show (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ (mainCap n k : ℝ) by
    simpa only [mainCap, Nat.cast_mul] using h)

theorem subcritical_limit (k : ℕ) (hk : 3 ≤ k) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c < limitingCenter k) :
    Filter.Tendsto (fun n : ℕ => properSATProbability n k ⌊c * (n : ℝ)⌋₊)
      Filter.atTop (nhds 1) := by
  have hcL : c ≤ capMultiplier k := (hc.trans (limitingCenter_lt_cap k hk)).le
  have hcenter : Filter.Tendsto (fun n : ℕ => center n k - densityWindow n k)
      Filter.atTop (nhds (limitingCenter k)) := by
    simpa only [sub_zero] using (center_tendsto k hk).sub (densityWindow_tendsto k hk)
  have hmargin := hcenter.eventually (Ioi_mem_nhds hc)
  have hlower : ∀ᶠ n : ℕ in Filter.atTop,
      1 - concentrationError n k ≤ properSATProbability n k ⌊c * (n : ℝ)⌋₊ := by
    filter_upwards [hmargin, Filter.eventually_ge_atTop (k + 1)] with n hmargin hn
    apply properSATProbability_center_lower hk hn (floor_density_le_cap hc0 hcL)
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [fluctuationWindow_eq_mul hn0]
    have hmul := mul_le_mul_of_nonneg_left hmargin.le hn'.le
    have hf := Nat.floor_le (mul_nonneg hc0 hn'.le)
    nlinarith
  have hlowT : Filter.Tendsto (fun n : ℕ => 1 - concentrationError n k) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (concentrationError_tendsto k hk).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT tendsto_const_nhds hlower
    (Filter.Eventually.of_forall fun n => properSATProbability_le_one n k _)

theorem supercritical_limit_below_cap (k : ℕ) (hk : 3 ≤ k) (c : ℝ)
    (hc : limitingCenter k < c) (hcL : c ≤ capMultiplier k) :
    Filter.Tendsto (fun n : ℕ => properSATProbability n k ⌊c * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) := by
  have hc0 : 0 ≤ c := ((limitingCenter_pos k hk).trans hc).le
  have hd : Filter.Tendsto (fun n : ℕ => 2 * densityWindow n k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (densityWindow_tendsto k hk).const_mul (2 : ℝ)
  have hcenter : Filter.Tendsto (fun n : ℕ => center n k + 2 * densityWindow n k)
      Filter.atTop (nhds (limitingCenter k)) := by
    simpa only [add_zero] using (center_tendsto k hk).add hd
  have hmargin := hcenter.eventually_lt_const hc
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      properSATProbability n k ⌊c * (n : ℝ)⌋₊ ≤ concentrationError n k := by
    filter_upwards [hmargin, Filter.eventually_ge_atTop (k + 1)] with n hmargin hn
    apply properSATProbability_center_upper hk hn (floor_density_le_cap hc0 hcL)
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hw := fluctuationWindow_one_le (n := n) hk hn0
    have he := fluctuationWindow_eq_mul (k := k) hn0
    have hmul := mul_le_mul_of_nonneg_left hmargin.le hn'.le
    have hf := Nat.lt_floor_add_one (c * (n : ℝ))
    nlinarith
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => properSATProbability_nonneg n k _)
    hupper (concentrationError_tendsto k hk)

theorem supercritical_limit (k : ℕ) (hk : 3 ≤ k) (c : ℝ)
    (hc : limitingCenter k < c) :
    Filter.Tendsto (fun n : ℕ => properSATProbability n k ⌊c * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) := by
  let d := min c (capMultiplier k : ℝ)
  have hd : limitingCenter k < d := lt_min hc (limitingCenter_lt_cap k hk)
  have hdL : d ≤ capMultiplier k := min_le_right _ _
  have ht := supercritical_limit_below_cap k hk d hd hdL
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => properSATProbability_nonneg n k _) _ ht
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  apply properSATProbability_antitone hn
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left c (capMultiplier k : ℝ)) (Nat.cast_nonneg n))

theorem main (k : ℕ) (hk : 3 ≤ k) : HasLimitingThreshold k := by
  refine ⟨limitingCenter k, limitingCenter_pos k hk, ?_, ?_⟩
  · intro c hc0 hc
    exact subcritical_limit k hk c hc0 hc
  · intro c hc
    exact supercritical_limit k hk c hc

end

end FixedClauseThreshold

end OAI

/-!
## From the classical theorem to polarised clauses

The comparison has two parts. First colour each signed literal and
retain monochromatic ordered clauses independently. Making the colours
of a variable's two literals identical and fair can only increase the
average failure probability. Iteration compares the fully polarised law
to two classical pools. Second, compare the probability that a single
clause eliminates all solutions of a fixed background. Thinning absorbs
the error due to sampling distinct variables. Together the comparisons
transfer both sides of the classical threshold to every sign parameter.

The main finite inequalities are Polarized.pairing_bound and
Polarized.compare_formulas. The limiting statements for arbitrary
sequences of counts and sign parameters are Polarized.below_limit and
Polarized.above_limit. Polarized.sharp_threshold gives the probability
bounds of Conjecture 5 uniformly in the sign parameter. Applying it
with probability gap one half gives Polarized.uniform_median, from
which the exact median comparison of Conjecture 4 follows.
-/

namespace Polarized
open Finset
open scoped Classical
noncomputable section

/-! Independent retention from a finite pool. -/

variable {α β : Type} {q : ℝ} {U V : Finset α}

def coins (q : ℝ) (U : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ T ∈ U.powerset, q ^ T.card * (1 - q) ^ (U.card - T.card) * f T

@[simp] lemma coins_empty (q : ℝ) (f : Finset α → ℝ) : coins q ∅ f = f ∅ := by
  simp [coins]

lemma coins_insert [DecidableEq α] {a : α} (ha : a ∉ U) (q : ℝ) (f : Finset α → ℝ) :
    coins q (insert a U) f =
      (1 - q) * coins q U f + q * coins q U (fun T => f (insert a T)) := by
  unfold coins
  rw [sum_powerset_insert ha, card_insert_of_notMem ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have ht := card_le_card (mem_powerset.mp hT)
    rw [show U.card + 1 - T.card = U.card - T.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun T hT => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hT) ha), Nat.add_sub_add_right,
      pow_succ]
    ring

lemma coins_congr {f g : Finset α → ℝ} (h : ∀ T ⊆ U, f T = g T) :
    coins q U f = coins q U g := by
  exact sum_congr rfl fun T hT => congrArg (_ * ·) (h T (mem_powerset.mp hT))

lemma coins_mono (hq : 0 ≤ q) (hq' : q ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ T ⊆ U, f T ≤ g T) : coins q U f ≤ coins q U g := by
  have hq1 := sub_nonneg.mpr hq'
  exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h T (mem_powerset.mp hT))
    (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq1 _))

lemma coins_const (q : ℝ) (U : Finset α) (c : ℝ) : coins q U (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih => rw [coins_insert ha, ih]; ring

lemma coins_add (q : ℝ) (U : Finset α) (f g : Finset α → ℝ) :
    coins q U (fun S => f S + g S) = coins q U f + coins q U g := by
  simp only [coins, mul_add, sum_add_distrib]

lemma coins_sub (q : ℝ) (U : Finset α) (f g : Finset α → ℝ) :
    coins q U (fun S => f S - g S) = coins q U f - coins q U g := by
  simp only [coins, mul_sub, sum_sub_distrib]

lemma coins_smul (q : ℝ) (U : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    coins q U (fun S => c * f S) = c * coins q U f := by
  unfold coins
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma coins_mul (q : ℝ) (U : Finset α) (f : Finset α → ℝ) (c : ℝ) :
    coins q U (fun S => f S * c) = coins q U f * c := by
  simp only [coins, ← mul_assoc, sum_mul]

lemma coins_union [DecidableEq α] (h : Disjoint U V) (q : ℝ) (f : Finset α → ℝ) :
    coins q (U ∪ V) f = coins q U (fun S => coins q V (fun T => f (S ∪ T))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    obtain ⟨hav, huv⟩ := Finset.disjoint_insert_left.mp h
    rw [insert_union, coins_insert (notMem_union.mpr ⟨ha, hav⟩), coins_insert ha,
      ih huv f, ih huv (fun T => f (insert a T))]
    simp only [insert_union]

lemma coins_map (q : ℝ) (U : Finset α) (e : α ↪ β) (f : Finset β → ℝ) :
    coins q (U.map e) f = coins q U (fun S => f (S.map e)) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [map_insert, coins_insert (by simpa using ha : e a ∉ U.map e), coins_insert ha,
      ih f, ih (fun S => f (insert (e a) S))]
    simp only [map_insert]

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 Finset
open scoped Classical
noncomputable section

/-! Give each signed literal one of two colours. A pool contains every
ordered proper clause whose literals all have the same colour. -/

variable {n k : ℕ}

abbrev Colouring (n : ℕ) := Fin n → Bool → Bool

def holds (C : Clause n k) (a : Fin n → Bool) : Prop :=
  ∃ j, a (C.1 j) = C.2 j

def feasible (F : Finset (Clause n k)) : Prop :=
  ∃ a, ∀ C ∈ F, holds C a

def fail (F : Finset (Clause n k)) : ℝ := if feasible F then 0 else 1

def failAt (F : Finset (Clause n k)) (i : Fin n) (b : Bool) : ℝ :=
  if ∃ a : Fin n → Bool, a i = b ∧ ∀ C ∈ F, holds C a then 0 else 1

def monochrome (c : Colouring n) (C : Clause n k) : Prop :=
  ∃ t, ∀ j, c (C.1 j) (C.2 j) = t

def pool (k : ℕ) (c : Colouring n) : Finset (Clause n k) :=
  univ.filter (monochrome c)

def recolour (c : Colouring n) (i : Fin n) (u v : Bool) : Colouring n :=
  fun l b => if l = i then (if b then v else u) else c l b

def basePool (k : ℕ) (c : Colouring n) (i : Fin n) : Finset (Clause n k) :=
  (pool k c).filter fun C => ∀ j, C.1 j ≠ i

def incident (k : ℕ) (c : Colouring n) (i : Fin n) (b t : Bool) :
    Finset (Clause n k) :=
  univ.filter fun C =>
    (∃ j, C.1 j = i ∧ C.2 j = b) ∧ (∀ j, C.1 j ≠ i → c (C.1 j) (C.2 j) = t)

@[simp] lemma mem_pool {c : Colouring n} {C : Clause n k} :
    C ∈ pool k c ↔ monochrome c C := by simp [pool]

@[simp] lemma mem_base {c : Colouring n} {C : Clause n k} {i : Fin n} :
    C ∈ basePool k c i ↔ monochrome c C ∧ ∀ j, C.1 j ≠ i := by simp [basePool]

@[simp] lemma mem_incident {c : Colouring n} {C : Clause n k} {i : Fin n} {b t : Bool} :
    C ∈ incident k c i b t ↔
      (∃ j, C.1 j = i ∧ C.2 j = b) ∧ (∀ j, C.1 j ≠ i → c (C.1 j) (C.2 j) = t) := by
  simp [incident]

lemma sign_unique {C : Clause n k} {i : Fin n} {b : Bool}
    (h : ∃ j, C.1 j = i ∧ C.2 j = b) {l : Fin k} (hl : C.1 l = i) : C.2 l = b := by
  obtain ⟨j, hj, hb⟩ := h
  rwa [C.1.injective (hl.trans hj.symm)]

lemma pool_recolour (k : ℕ) (c : Colouring n) (i : Fin n) (u v : Bool) :
    pool k (recolour c i u v) =
      basePool k c i ∪ (incident k c i false u ∪ incident k c i true v) := by
  ext C
  simp only [mem_pool, mem_union, mem_base, mem_incident, monochrome]
  constructor
  · rintro ⟨t, ht⟩
    have old : ∀ j, C.1 j ≠ i → c (C.1 j) (C.2 j) = t := by
      intro j hj
      simpa only [recolour, if_neg hj] using ht j
    by_cases h : ∀ j, C.1 j ≠ i
    · exact Or.inl ⟨⟨t, fun j => old j (h j)⟩, h⟩
    push Not at h
    obtain ⟨j, hj⟩ := h
    have htj := ht j
    cases hb : C.2 j
    · have he : u = t := by simpa [recolour, hj, hb] using htj
      rw [← he] at old
      exact Or.inr (Or.inl ⟨⟨j, hj, hb⟩, old⟩)
    · have he : v = t := by simpa [recolour, hj, hb] using htj
      rw [← he] at old
      exact Or.inr (Or.inr ⟨⟨j, hj, hb⟩, old⟩)
  · rintro (⟨⟨t, ht⟩, h⟩ | ⟨hb, ht⟩ | ⟨hb, ht⟩)
    · exact ⟨t, fun j => by simpa [recolour, h j] using ht j⟩
    · refine ⟨u, fun j => ?_⟩
      by_cases hj : C.1 j = i
      · simp [recolour, hj, sign_unique hb hj]
      · simpa [recolour, hj] using ht j hj
    · refine ⟨v, fun j => ?_⟩
      by_cases hj : C.1 j = i
      · simp [recolour, hj, sign_unique hb hj]
      · simpa [recolour, hj] using ht j hj

lemma base_disjoint (k : ℕ) (c : Colouring n) (i : Fin n) (b t : Bool) :
    Disjoint (basePool k c i) (incident k c i b t) := by
  refine disjoint_left.mpr fun C hC hI => ?_
  obtain ⟨j, hj, _⟩ := (mem_incident.mp hI).1
  exact (mem_base.mp hC).2 j hj

lemma incident_disjoint (k : ℕ) (c : Colouring n) (i : Fin n) (u v : Bool) :
    Disjoint (incident k c i false u) (incident k c i true v) := by
  refine disjoint_left.mpr fun C hC hI => ?_
  obtain ⟨j, hj, hb⟩ := (mem_incident.mp hI).1
  exact Bool.false_ne_true ((sign_unique (mem_incident.mp hC).1 hj).symm.trans hb)

def switchClause (i : Fin n) (C : Clause n k) : Clause n k :=
  (C.1, fun j => if C.1 j = i then !(C.2 j) else C.2 j)

lemma switch_twice (i : Fin n) (C : Clause n k) :
    switchClause i (switchClause i C) = C := by
  refine Prod.ext rfl ?_
  funext j
  simp only [switchClause]
  by_cases hj : C.1 j = i <;> simp [hj]

def switchEmb (k : ℕ) (i : Fin n) : Clause n k ↪ Clause n k :=
  ⟨switchClause i, (show Function.Involutive (switchClause (k := k) i) from
    switch_twice i).injective⟩

lemma switch_incident {c : Colouring n} {i : Fin n} {b t : Bool} {C : Clause n k}
    (hC : C ∈ incident k c i b t) : switchClause i C ∈ incident k c i (!b) t := by
  obtain ⟨⟨j, hj, hs⟩, ht⟩ := mem_incident.mp hC
  refine mem_incident.mpr ⟨⟨j, hj, by simp [switchClause, hj, hs]⟩, ?_⟩
  intro j hj
  change C.1 j ≠ i at hj
  simpa [switchClause, hj] using ht j hj

lemma map_incident (k : ℕ) (c : Colouring n) (i : Fin n) (b t : Bool) :
    (incident k c i b t).map (switchEmb k i) = incident k c i (!b) t := by
  ext C
  rw [mem_map]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact switch_incident hD
  · intro hC
    exact ⟨switchClause i C, by simpa only [Bool.not_not] using switch_incident hC,
      switch_twice i C⟩

def switchAssignment (i : Fin n) (a : Fin n → Bool) : Fin n → Bool :=
  fun l => if l = i then !(a l) else a l

lemma holds_switch (i : Fin n) (a : Fin n → Bool) (C : Clause n k) :
    holds (switchClause i C) (switchAssignment i a) ↔ holds C a := by
  apply exists_congr
  intro j
  by_cases h : C.1 j = i <;> simp [switchClause, switchAssignment, h]

lemma failAt_switch (i : Fin n) (F : Finset (Clause n k)) (b : Bool) :
    failAt (F.map (switchEmb k i)) i (!b) = failAt F i b := by
  unfold failAt
  have he (a : Fin n → Bool) :
      (∀ C ∈ F.map (switchEmb k i), holds C (switchAssignment i a)) ↔
        ∀ C ∈ F, holds C a := by
    rw [forall_mem_map]
    exact forall_congr' fun C => forall_congr' fun _ => holds_switch i a C
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨switchAssignment i a, by simp [switchAssignment, ha], (he _).mp ?_⟩
    have hinv : switchAssignment i (switchAssignment i a) = a := by
      funext j
      by_cases hj : j = i <;> simp [switchAssignment, hj]
    rwa [hinv]
  · rintro ⟨a, ha, h⟩
    exact ⟨switchAssignment i a, by simp [switchAssignment, ha], (he _).mpr h⟩

lemma switch_base {c : Colouring n} {i : Fin n} {F : Finset (Clause n k)}
    (hF : F ⊆ basePool k c i) : F.map (switchEmb k i) = F := by
  have he (C : Clause n k) (hC : C ∈ F) : switchEmb k i C = C := by
    refine Prod.ext rfl ?_
    funext j
    exact if_neg ((mem_base.mp (hF hC)).2 j)
  ext C
  rw [mem_map]
  constructor
  · rintro ⟨D, hD, rfl⟩
    rwa [he D hD]
  · exact fun h => ⟨C, h, he C h⟩

lemma fail_or (A B : Prop) [Decidable A] [Decidable B] [Decidable (A ∨ B)] :
    (if A ∨ B then (0 : ℝ) else 1) = (if A then 0 else 1) * (if B then 0 else 1) := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

lemma fail_split {c : Colouring n} {i : Fin n} {F L R : Finset (Clause n k)}
    {u v : Bool} (hL : L ⊆ incident k c i false u) (hR : R ⊆ incident k c i true v) :
    fail (F ∪ (L ∪ R)) = failAt (F ∪ L) i true * failAt (F ∪ R) i false := by
  have eq : feasible (F ∪ (L ∪ R)) ↔
      (∃ a : Fin n → Bool, a i = true ∧ ∀ C ∈ F ∪ L, holds C a) ∨
      (∃ a : Fin n → Bool, a i = false ∧ ∀ C ∈ F ∪ R, holds C a) := by
    constructor
    · rintro ⟨a, ha⟩
      cases hb : a i
      · right
        refine ⟨a, hb, fun C hC => ha C ?_⟩
        exact mem_union.mpr ((mem_union.mp hC).imp_right (mem_union_right _))
      · left
        refine ⟨a, hb, fun C hC => ha C ?_⟩
        exact mem_union.mpr ((mem_union.mp hC).imp_right (mem_union_left _))
    · rintro (⟨a, hb, ha⟩ | ⟨a, hb, ha⟩)
      · refine ⟨a, fun C hC => ?_⟩
        rcases mem_union.mp hC with h | h
        · exact ha C (mem_union_left _ h)
        rcases mem_union.mp h with h | h
        · exact ha C (mem_union_right _ h)
        obtain ⟨j, hj, hs⟩ := (mem_incident.mp (hR h)).1
        exact ⟨j, by rw [hj, hs, hb]⟩
      · refine ⟨a, fun C hC => ?_⟩
        rcases mem_union.mp hC with h | h
        · exact ha C (mem_union_left _ h)
        rcases mem_union.mp h with h | h
        · obtain ⟨j, hj, hs⟩ := (mem_incident.mp (hL h)).1
          exact ⟨j, by rw [hj, hs, hb]⟩
        exact ha C (mem_union_right _ h)
  unfold fail failAt
  rw [eq]
  exact @fail_or _ _ _ _ _

def sideFail (q : ℝ) (c : Colouring n) (i : Fin n) (F : Finset (Clause n k))
    (t : Bool) : ℝ :=
  coins q (incident k c i false t) (fun L => failAt (F ∪ L) i true)

lemma sideFail_eq (q : ℝ) (c : Colouring n) (i : Fin n) {F : Finset (Clause n k)}
    (hF : F ⊆ basePool k c i) (t : Bool) :
    coins q (incident k c i true t) (fun R => failAt (F ∪ R) i false) =
      sideFail q c i F t := by
  have hmap : (incident k c i false t).map (switchEmb k i) = incident k c i true t :=
    map_incident k c i false t
  rw [← hmap, coins_map]
  refine coins_congr fun T _ => ?_
  have h := failAt_switch i (F ∪ T) true
  rw [map_union, switch_base hF] at h
  exact h

def colourFail (k : ℕ) (q : ℝ) (c : Colouring n) : ℝ := coins q (pool k c) fail

lemma colour_split (k : ℕ) (q : ℝ) (c : Colouring n) (i : Fin n) (u v : Bool) :
    colourFail k q (recolour c i u v) =
      coins q (basePool k c i) (fun F => sideFail q c i F u * sideFail q c i F v) := by
  unfold colourFail
  rw [pool_recolour, coins_union (disjoint_union_right.mpr
    ⟨base_disjoint k c i false u, base_disjoint k c i true v⟩)]
  refine coins_congr fun F hF => ?_
  rw [coins_union (incident_disjoint k c i u v)]
  calc
    _ = coins q (incident k c i false u)
        (fun L => coins q (incident k c i true v)
          (fun R => failAt (F ∪ L) i true * failAt (F ∪ R) i false)) := by
            exact coins_congr fun L hL => coins_congr fun R hR => fail_split hL hR
    _ = _ := by
      simp only [coins_smul, sideFail_eq q c i hF, coins_mul]
      rfl

/-- Pairing opposite colours minimises the conditional chance that both extensions fail. -/
lemma recolour_bound (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (c : Colouring n)
    (i : Fin n) :
    colourFail k q (recolour c i false true) ≤
      (1 / 2) * colourFail k q (recolour c i false false) +
      (1 / 2) * colourFail k q (recolour c i true true) := by
  simp only [colour_split, ← coins_smul, ← coins_add]
  refine coins_mono hq hq' fun F _ => ?_
  nlinarith [sq_nonneg (sideFail q c i F false - sideFail q c i F true)]

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset
open scoped Classical
noncomputable section

variable {n k : ℕ} {q : ℝ}

lemma coins_card {α : Type} (q : ℝ) (U : Finset α) (f : ℕ → ℝ) :
    coins q U (fun S => f S.card) = binomialMean q U.card f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [binomialMean]
  | @insert a U ha ih =>
    rw [coins_insert ha, card_insert_of_notMem ha, binomialMean, ih f,
      ← ih (fun d => f (d+1))]
    congr 2
    exact coins_congr fun T hT => congrArg f (card_insert_of_notMem (notMem_mono hT ha))

def selectVar (U : Finset (Fin n)) : Fin U.card ↪ Fin n :=
  U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma selectVar_mem (U : Finset (Fin n)) (x : Fin U.card) : selectVar U x ∈ U :=
  (U.equivFin.symm x).property

def selectClause (k : ℕ) (U : Finset (Fin n)) : Clause U.card k ↪ Clause n k where
  toFun C := (C.1.trans (selectVar U), C.2)
  inj' := by
    intro C D h
    have hs := congrArg (fun E : Clause n k => E.2) h
    refine Prod.ext ?_ hs
    apply Function.Embedding.ext
    intro j
    exact (selectVar U).injective (congrArg (fun E : Clause n k => E.1 j) h)

def classPool (k : ℕ) (U : Finset (Fin n)) := univ.map (selectClause k U)

lemma mem_classPool {U : Finset (Fin n)} {C : Clause n k} :
    C ∈ classPool k U ↔ ∀ j, C.1 j ∈ U := by
  rw [classPool, mem_map]
  constructor
  · rintro ⟨D, _, rfl⟩ j
    exact selectVar_mem U (D.1 j)
  · intro h
    let d : Fin k ↪ ↥U := ⟨fun j => ⟨C.1 j, h j⟩,
      fun _ _ he => C.1.injective (congrArg Subtype.val he)⟩
    refine ⟨(d.trans U.equivFin.toEmbedding, C.2), mem_univ _, Prod.ext ?_ rfl⟩
    apply Function.Embedding.ext
    intro j
    change (U.equivFin.symm (U.equivFin (d j))).val = C.1 j
    rw [Equiv.symm_apply_apply]
    rfl

def splitColour (U D : Finset (Fin n)) : Colouring n :=
  fun i b => if i ∈ U then b else decide (i ∈ D)

lemma pool_split (k : ℕ) (D : Finset (Fin n)) :
    pool k (splitColour ∅ D) = classPool k D ∪ classPool k Dᶜ := by
  ext C
  rw [mem_pool, mem_union, mem_classPool, mem_classPool]
  simp only [monochrome, splitColour, notMem_empty, if_false, mem_compl]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr (by simpa using hb)
    · exact Or.inl (by simpa using hb)
  · rintro (h | h)
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩

lemma classPool_disjoint (hk : 0 < k) (U : Finset (Fin n)) :
    Disjoint (classPool k U) (classPool k Uᶜ) := by
  refine disjoint_left.mpr fun C h h' => ?_
  exact (mem_compl.mp (mem_classPool.mp h' ⟨0,hk⟩)) (mem_classPool.mp h ⟨0,hk⟩)

lemma paste {U : Finset (Fin n)} {F : Finset (Clause U.card k)}
    {G : Finset (Clause Uᶜ.card k)} (hf : feasible F) (hg : feasible G) :
    feasible (F.map (selectClause k U) ∪ G.map (selectClause k Uᶜ)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let z : Fin n → Bool := fun i =>
    if h : i ∈ U then a (U.equivFin ⟨i,h⟩) else b (Uᶜ.equivFin ⟨i,mem_compl.mpr h⟩)
  have hz (x : Fin U.card) : z (selectVar U x) = a x := by
    dsimp [z]
    rw [dif_pos (selectVar_mem U x)]
    exact congrArg a (U.equivFin.apply_symm_apply x)
  have hz' (x : Fin Uᶜ.card) : z (selectVar Uᶜ x) = b x := by
    dsimp [z]
    rw [dif_neg (mem_compl.mp (selectVar_mem Uᶜ x))]
    exact congrArg b (Uᶜ.equivFin.apply_symm_apply x)
  refine ⟨z, fun C hC => ?_⟩
  rcases mem_union.mp hC with h | h
  · obtain ⟨D, hD, rfl⟩ := mem_map.mp h
    obtain ⟨j,hj⟩ := ha D hD
    exact ⟨j, (hz (D.1 j)).trans hj⟩
  · obtain ⟨D, hD, rfl⟩ := mem_map.mp h
    obtain ⟨j,hj⟩ := hb D hD
    exact ⟨j, (hz' (D.1 j)).trans hj⟩

lemma fail_paste (U : Finset (Fin n)) (F : Finset (Clause U.card k))
    (G : Finset (Clause Uᶜ.card k)) :
    fail (F.map (selectClause k U) ∪ G.map (selectClause k Uᶜ)) ≤ fail F + fail G := by
  by_cases hf : feasible F
  · by_cases hg : feasible G
    · simp [fail, hf, hg, paste (U := U) hf hg]
    · unfold fail
      split_ifs <;> norm_num
  · unfold fail
    split_ifs <;> norm_num

def classicalFail (n k : ℕ) (q : ℝ) : ℝ :=
  coins q (univ : Finset (Clause n k)) fail

def polarFail (n k : ℕ) (q : ℝ) : ℝ :=
  colourFail (n := n) k q (fun _ b => b)

lemma split_fail (hk : 0 < k) (hq : 0 ≤ q) (hq' : q ≤ 1) (D : Finset (Fin n)) :
    colourFail k q (splitColour ∅ D) ≤
      classicalFail D.card k q + classicalFail (n - D.card) k q := by
  rw [colourFail, pool_split, coins_union (classPool_disjoint hk D)]
  unfold classPool
  rw [coins_map]
  simp only [coins_map]
  apply le_trans (b := coins q (univ : Finset (Clause D.card k))
    (fun F => coins q (univ : Finset (Clause Dᶜ.card k)) (fun G => fail F + fail G)))
  · exact coins_mono hq hq' fun F _ => coins_mono hq hq' fun G _ => fail_paste D F G
  · simp only [coins_add, coins_const]
    change classicalFail D.card k q + classicalFail Dᶜ.card k q ≤ _
    rw [card_compl, Fintype.card_fin]

lemma split_induct (k : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) (U D : Finset (Fin n))
    (hd : Disjoint U D) :
    colourFail k q (splitColour U D) ≤
      coins (1/2) U (fun T => colourFail k q (splitColour ∅ (T ∪ D))) := by
  induction U using Finset.induction_on generalizing D with
  | empty => simp
  | @insert i U hi ih =>
    obtain ⟨hid, hud⟩ := disjoint_insert_left.mp hd
    have e (b : Bool) : recolour (splitColour U D) i b b =
        splitColour U (if b then insert i D else D) := by
      funext j t
      by_cases hj : j = i
      · subst j
        cases b <;> simp [recolour, splitColour, hi, hid]
      · cases b <;> simp [recolour, splitColour, hj]
    have e' : recolour (splitColour U D) i false true = splitColour (insert i U) D := by
      funext j t
      by_cases hj : j = i
      · subst j
        cases t <;> simp [recolour, splitColour]
      · simp [recolour, splitColour, hj]
    have h := recolour_bound k hq hq' (splitColour U D) i
    rw [e', e false, e true] at h
    rw [coins_insert hi, show (1:ℝ)-1/2=1/2 by norm_num]
    simp only [Bool.false_eq_true, if_false, if_true] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (ih D hud) (by norm_num)) ?_)
    have hd' : Disjoint U (insert i D) := disjoint_insert_right.mpr ⟨hi, hud⟩
    have h' := ih (insert i D) hd'
    simp only [insert_union, union_insert] at h' ⊢
    exact mul_le_mul_of_nonneg_left h' (by norm_num)

theorem pairing_bound (n : ℕ) (hk : 0 < k) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    polarFail n k q ≤ binomialMean (1/2) n
      (fun j => classicalFail j k q + classicalFail (n-j) k q) := by
  have h := split_induct k hq hq' (univ : Finset (Fin n)) ∅ (by simp)
  have he : splitColour (univ : Finset (Fin n)) ∅ = fun _ b => b := by
    funext i b
    simp [splitColour]
  rw [he] at h
  have hc := coins_card (1/2) (univ : Finset (Fin n))
    (fun j => classicalFail j k q + classicalFail (n-j) k q)
  rw [card_univ, Fintype.card_fin] at hc
  rw [← hc]
  refine h.trans (coins_mono (by norm_num) (by norm_num) fun T _ => ?_)
  rw [union_empty]
  exact split_fail hk hq hq' T

end
end Polarized

namespace Polarized
open OAI.FixedClauseThreshold Finset
open scoped Classical
noncomputable section

/-! Comparison of independent retention and independent draws with replacement.
All estimates are for a test on the set of atoms present. -/

variable {α : Type}

def subsetMean (U : Finset α) (m : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ T ∈ U.powersetCard m, f T) / (U.card.choose m : ℝ)

def drawMean [Fintype α] [DecidableEq α] (m : ℕ) (f : Finset α → ℝ) : ℝ :=
  uniformMean (fun g : Fin m → α => f (univ.image g))

lemma coins_subsets (q : ℝ) (U : Finset α) (f : Finset α → ℝ) :
    coins q U f = binomialMean q U.card (fun m => subsetMean U m f) := by
  rw [← coins_card q U (fun m => subsetMean U m f)]
  unfold coins
  rw [sum_powerset, sum_powerset]
  refine sum_congr rfl fun m hm => ?_
  have h : m ≤ U.card := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hc : (U.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  let w := q ^ m * (1-q) ^ (U.card-m)
  calc
    _ = ∑ T ∈ U.powersetCard m, w * f T := by
      exact sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2]
    _ = ∑ _T ∈ U.powersetCard m, w * subsetMean U m f := by
      rw [← mul_sum, sum_const, card_powersetCard, nsmul_eq_mul, subsetMean]
      field_simp
    _ = _ := by
      exact sum_congr rfl fun T hT => by simp only [w, (mem_powersetCard.mp hT).2]

lemma subsetMean_bounds {U : Finset α} {m : ℕ} {f : Finset α → ℝ}
    (h0 : ∀ T, 0 ≤ f T) (h1 : ∀ T, f T ≤ 1) :
    0 ≤ subsetMean U m f ∧ subsetMean U m f ≤ 1 := by
  unfold subsetMean
  constructor
  · exact div_nonneg (sum_nonneg fun T _ => h0 T) (Nat.cast_nonneg _)
  · apply div_le_of_le_mul₀ (by positivity) (by norm_num)
    simpa [card_powersetCard] using
      sum_le_sum (s := U.powersetCard m) (fun T _ => h1 T)

variable [Fintype α] [DecidableEq α]

lemma image_fibre_card (m : ℕ) (T : Finset α) (ht : T.card = m) :
    ((univ.filter (fun g : Fin m → α => Function.Injective g)).filter
      (fun g => univ.image g = T)).card = m.factorial := by
  let row : (Fin m ≃ ↥T) → Fin m → α := fun e j => (e j).val
  have he : Fintype.card (Fin m ≃ ↥T) = m.factorial := by
    rw [Fintype.card_equiv (equivFinOfCardEq ht).symm, Fintype.card_fin]
  rw [← he, ← card_univ]
  symm
  refine card_bij (fun e _ => row e) ?_ ?_ ?_
  · intro e _
    have hi : Function.Injective (row e) := Subtype.val_injective.comp e.injective
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (e j).property
    · intro hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x,hx⟩
      exact ⟨j, mem_univ _, congrArg Subtype.val hj⟩
  · intro e _ d _ h
    exact Equiv.ext fun j => Subtype.ext (congrFun h j)
  · intro g hg
    obtain ⟨hg', himg⟩ := mem_filter.mp hg
    have hi := (mem_filter.mp hg').2
    let d : Fin m → ↥T := fun j => ⟨g j, by rw [← himg]; exact mem_image_of_mem g (mem_univ _)⟩
    have hb : Function.Bijective d := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun _ _ h => hi (congrArg Subtype.val h), by simp [ht]⟩
    exact ⟨Equiv.ofBijective d hb, mem_univ _, rfl⟩

lemma sum_injective_draws (m : ℕ) (f : Finset α → ℝ) :
    (∑ g ∈ univ.filter (fun g : Fin m → α => Function.Injective g), f (univ.image g)) =
      (m.factorial : ℝ) * ∑ T ∈ (univ : Finset α).powersetCard m, f T := by
  have hm : ∀ g ∈ univ.filter (fun g : Fin m → α => Function.Injective g),
      univ.image g ∈ (univ : Finset α).powersetCard m := by
    intro g hg
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_image_of_injective _ (mem_filter.mp hg).2, card_univ, Fintype.card_fin]
  rw [← sum_fiberwise_of_maps_to (g := fun g => univ.image g) hm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← image_fibre_card m T (mem_powersetCard.mp hT).2, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun g hg => congrArg f (mem_filter.mp hg).2

lemma scaled_subsetMean_le_drawMean (m : ℕ) (hm : m ≤ Fintype.card α)
    {f : Finset α → ℝ} (h0 : ∀ T, 0 ≤ f T) :
    properFraction (Fintype.card α) m * subsetMean univ m f ≤ drawMean m f := by
  have hc : ((Fintype.card α).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hs : (∑ g ∈ univ.filter (fun g : Fin m → α => Function.Injective g), f (univ.image g))
      ≤ ∑ g : Fin m → α, f (univ.image g) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h0 _)
  rw [sum_injective_draws] at hs
  unfold drawMean uniformMean subsetMean properFraction
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_univ,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hc]
  exact div_le_div_of_nonneg_right hs (by positivity)

lemma drawMean_bounds [Nonempty α] {m : ℕ} {f : Finset α → ℝ}
    (h0 : ∀ T, 0 ≤ f T) (h1 : ∀ T, f T ≤ 1) :
    0 ≤ drawMean m f ∧ drawMean m f ≤ 1 := by
  refine ⟨uniformMean_nonneg (fun _ => h0 _), ?_⟩
  rw [← uniformMean_const (α := Fin m → α) 1]
  exact uniformMean_mono fun _ => h1 _

lemma sampling_error [Nonempty α] {m : ℕ} (hm : m ≤ Fintype.card α)
    {f : Finset α → ℝ} (h0 : ∀ T, 0 ≤ f T) (h1 : ∀ T, f T ≤ 1) :
    |subsetMean univ m f - drawMean m f| ≤ (m : ℝ)^2 / Fintype.card α := by
  have hcard := Fintype.card_pos (α := α)
  have hc : ((Fintype.card α).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hsub : subsetMean univ m (fun T => 1 - f T) = 1 - subsetMean univ m f := by
    unfold subsetMean
    rw [sum_sub_distrib, sub_div, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
      card_univ, div_self hc]
  have hdraw : drawMean m (fun T => 1 - f T) = 1 - drawMean m f := by
    unfold drawMean
    rw [uniformMean_sub, uniformMean_const]
  have hmul := scaled_subsetMean_le_drawMean m hm h0
  have hmul' := scaled_subsetMean_le_drawMean m hm
    (f := fun T => 1 - f T) (fun T => sub_nonneg.mpr (h1 T))
  rw [hsub, hdraw] at hmul'
  obtain ⟨hl, hu⟩ := subsetMean_bounds (U := univ) (m := m) h0 h1
  have hp := properFraction_le_one (Fintype.card α) m
  have he := properFraction_lower hcard hm
  have hr : repeatPairs m ≤ (m : ℝ)^2 := by
    rw [repeatPairs, Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hr' := div_le_div_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp) hl,
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

end
end Polarized

namespace Polarized
open OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

/-! A binomial average can be bounded from above by a typical term plus
a vanishing error. Penalising squared deviation lets us choose just one
sequence of counts, even when both the pool size and retention rate vary. -/

variable {m s : ℕ → ℕ} {p : ℕ → ℝ} {r : ℝ}

lemma cast_atTop (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (s n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_iff.mpr hs

lemma count_witness (hs : Tendsto s atTop atTop)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hm : Tendsto (fun n => (m n : ℝ) * p n / s n) atTop (𝓝 r))
    (f : ℕ → ℕ → ℝ) (hf : ∀ᶠ n in atTop, ∀ j ≤ m n, 0 ≤ f n j ∧ f n j ≤ 2) :
    ∃ (j : ℕ → ℕ) (e : ℕ → ℝ), (∀ n, j n ≤ m n) ∧
      Tendsto (fun n => (j n : ℝ) / s n) atTop (𝓝 r) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, binomialMean (p n) (m n) (f n) ≤ f n (j n) + e n := by
  let d (n : ℕ) := (s n : ℝ)
  let a (n : ℕ) := (m n : ℝ) * p n
  let e (n : ℕ) := a n / d n / Real.sqrt (d n)
  let cost (n j : ℕ) := ((j : ℝ) - a n)^2 / (d n * Real.sqrt (d n))
  let score (n j : ℕ) := f n j - cost n j
  have hex (n : ℕ) : ∃ j ≤ m n, ∀ i ≤ m n, score n i ≤ score n j := by
    obtain ⟨j,hj,h⟩ := exists_max_image (range (m n + 1)) (score n)
      (by exact ⟨0, mem_range.mpr (by omega)⟩)
    exact ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj),
      fun i hi => h i (mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩
  choose j hj hmax using hex
  have hd : Tendsto d atTop atTop := cast_atTop hs
  have ht : Tendsto (fun n => Real.sqrt (d n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hd
  have he : Tendsto e atTop (𝓝 0) := hm.div_atTop ht
  have hpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually_gt_atTop 0
  have hkey : ∀ᶠ n in atTop,
      binomialMean (p n) (m n) (f n) + cost n (j n) ≤ f n (j n) + e n := by
    filter_upwards [hp, hpos] with n hp' hd'
    have h := binomialMean_mono hp'.1 hp'.2 (f := score n)
      (g := fun _ => score n (j n)) (hmax n)
    rw [binomialMean_const] at h
    change binomialMean (p n) (m n) (fun i => f n i - cost n i) ≤ f n (j n) - cost n (j n) at h
    rw [binomialMean_sub] at h
    have hc : binomialMean (p n) (m n) (cost n) ≤ e n := by
      unfold cost e a
      rw [binomialMean_div_const, binomialMean_centered_square, div_div]
      have hμ : 0 ≤ (m n : ℝ) * p n := mul_nonneg (Nat.cast_nonneg _) hp'.1
      have hμ' := mul_le_of_le_one_right hμ (sub_le_self 1 hp'.1)
      simpa only [one_mul, mul_one] using div_le_div_of_nonneg_right hμ'
        (show 0 ≤ d n * Real.sqrt (d n) by positivity)
    linarith
  have hdev : Tendsto (fun n => ((j n : ℝ) / d n - a n / d n)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (g := fun n => (2 + e n) / Real.sqrt (d n)) _ ((he.const_add 2).div_atTop ht)
    filter_upwards [hp, hf, hkey, hpos] with n hp' hf' hkey' hd'
    have h0 := binomialMean_nonneg hp'.1 hp'.2 (m := m n) (f := f n)
      (fun i hi => (hf' i hi).1)
    have hc : cost n (j n) ≤ 2 + e n := by linarith [(hf' (j n) (hj n)).2]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hd')]
    refine le_trans (le_of_eq ?_) hc
    unfold cost
    rw [← sub_div, div_pow]
    have hsqrt := Real.sqrt_pos.mpr hd'
    field_simp
    rw [Real.sq_sqrt hd'.le]
  have hsmall : Tendsto (fun n => (j n : ℝ) / d n - a n / d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hdev.sqrt
  refine ⟨j, e, hj, ?_, he, ?_⟩
  · have hm' : Tendsto (fun n => a n / d n) atTop (𝓝 r) := hm
    simpa only [sub_add_cancel, zero_add] using hsmall.add hm'
  · filter_upwards [hkey, hpos] with n h hn
    have hc : 0 ≤ cost n (j n) := by unfold cost; positivity
    linarith

lemma binomial_small (hs : Tendsto s atTop atTop)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hm : Tendsto (fun n => (m n : ℝ) * p n / s n) atTop (𝓝 r))
    (f : ℕ → ℕ → ℝ) (hf : ∀ᶠ n in atTop, ∀ j ≤ m n, 0 ≤ f n j ∧ f n j ≤ 2)
    (hsmall : ∀ j : ℕ → ℕ, (∀ n, j n ≤ m n) →
      Tendsto (fun n => (j n : ℝ) / s n) atTop (𝓝 r) →
      Tendsto (fun n => f n (j n)) atTop (𝓝 0)) :
    Tendsto (fun n => binomialMean (p n) (m n) (f n)) atTop (𝓝 0) := by
  obtain ⟨j, e, hj, hjr, he, hu⟩ := count_witness hs hp hm f hf
  refine squeeze_zero' ?_ hu (by simpa only [zero_add] using (hsmall j hj hjr).add he)
  filter_upwards [hp, hf] with n hp' hf'
  exact binomialMean_nonneg hp'.1 hp'.2 fun i hi => (hf' i hi).1

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Adding an ordered proper clause. The states are the sets of assignments
that still satisfy every clause exposed so far. -/

def signs (p : ℝ) (s : Fin k → Bool) : ℝ :=
  ∏ j, if s j then p else 1 - p

lemma signMass_eq (p : ℝ) (s : Fin k → Bool) :
    signMass p s = (signs p s + signs (1 - p) s) / 2 := by
  simp only [signMass, signs, sub_sub_cancel]

lemma signs_sum (p : ℝ) : ∑ s : Fin k → Bool, signs p s = 1 := by
  unfold signs
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool)
    (fun _ b => if b then p else 1 - p)]
  simp

lemma signMass_sum (p : ℝ) : ∑ s : Fin k → Bool, signMass p s = 1 := by
  simp only [signMass_eq, ← sum_div, sum_add_distrib, signs_sum]
  norm_num

def weight (p : ℝ) (C : Clause n k) : ℝ :=
  signMass p C.2 / Fintype.card (Fin k ↪ Fin n)

lemma weight_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (C : Clause n k) :
    0 ≤ weight p C := by
  have ht := sub_nonneg.mpr hp'
  unfold weight signMass
  refine div_nonneg (div_nonneg (add_nonneg ?_ ?_) (by norm_num)) (Nat.cast_nonneg _)
  · exact prod_nonneg fun _ _ => by split <;> assumption
  · exact prod_nonneg fun _ _ => by split <;> assumption

lemma emb_pos (hkn : k ≤ n) : (0 : ℝ) < Fintype.card (Fin k ↪ Fin n) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro (Fin.castLEEmb hkn))

lemma weight_sum (hkn : k ≤ n) (p : ℝ) : ∑ C : Clause n k, weight p C = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight, ← sum_div, signMass_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_one, div_self (emb_pos hkn).ne']

abbrev States (n : ℕ) := Finset (Assignment n)

def polOp (n k : ℕ) (p : ℝ) (f : States n → ℝ) (S : States n) : ℝ :=
  ∑ C : Clause n k, weight p C * f (S.filter (holds C))

lemma polOp_mono (hp : 0 ≤ p) (hp' : p ≤ 1) : Monotone (polOp n k p) := by
  intro f g h S
  exact sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (h _) (weight_nonneg hp hp' C)

lemma polOp_const (hkn : k ≤ n) (p c : ℝ) :
    polOp n k p (fun _ => c) = fun _ => c := by
  funext S
  rw [polOp, ← sum_mul, weight_sum hkn, one_mul]

lemma polOp_linear (p a b : ℝ) (f g : States n → ℝ) (S : States n) :
    polOp n k p (fun T => a * f T + b * g T) S =
      a * polOp n k p f S + b * polOp n k p g S := by
  simp only [polOp, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma polOp_commute (p u : ℝ) : Function.Commute (polOp n k p) (polOp n k u) := by
  intro f
  funext S
  simp only [polOp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
  rw [filter_filter, filter_filter, mul_left_comm]
  congr 3
  ext
  simp [and_comm]

def retain (S : States n) (F : Fin m → Clause n k) : States n :=
  S.filter (fun a => ∀ i, holds (F i) a)

lemma retain_cons (S : States n) (C : Clause n k) (F : Fin m → Clause n k) :
    retain S (Fin.cons C F) = retain (S.filter (holds C)) F := by
  ext
  simp only [retain, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc]

lemma iterate_sum (p : ℝ) (S : States n) :
    (polOp n k p)^[m] alive S =
      ∑ F : Fin m → Clause n k, (∏ i, weight p (F i)) * alive (retain S F) := by
  induction m generalizing S with
  | zero => simp [retain]
  | succ m ih =>
    conv_rhs =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Clause n k)),
        Fintype.sum_prod_type]
    rw [Function.iterate_succ_apply', polOp]
    refine sum_congr rfl fun C _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun F _ => ?_
    have he : Fin.consEquiv (fun _ : Fin (m + 1) => Clause n k) (C,F) = Fin.cons C F := rfl
    rw [he, Fin.prod_univ_succ, retain_cons, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]

lemma sat_eq (n k m : ℕ) (p : ℝ) :
    satProbability n k m p = (polOp n k p)^[m] alive univ := by
  rw [iterate_sum, satProbability]
  refine sum_congr rfl fun F _ => ?_
  have h : (retain univ F).Nonempty ↔ OMA.S_arxiv_2204_06615.Satisfiable F := by
    unfold Finset.Nonempty retain OMA.S_arxiv_2204_06615.Satisfiable
    exact exists_congr fun a => (mem_filter.trans (and_iff_right (mem_univ a)))
  simp only [alive, h, weight, mul_ite, mul_one, mul_zero]

lemma sat_bounds (hkn : k ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    0 ≤ satProbability n k m p ∧ satProbability n k m p ≤ 1 := by
  have hb (m : ℕ) (S : States n) :
      0 ≤ (polOp n k p)^[m] alive S ∧ (polOp n k p)^[m] alive S ≤ 1 := by
    induction m generalizing S with
    | zero => exact ⟨alive_nonneg _, alive_le_one _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hlo := polOp_mono (n := n) (k := k) hp hp' (a := fun _ => 0)
        (b := (polOp n k p)^[m] alive) (fun T => (ih T).1) S
      have hhi := polOp_mono (n := n) (k := k) hp hp' (a := (polOp n k p)^[m] alive)
        (b := fun _ => 1) (fun T => (ih T).2) S
      rw [polOp_const hkn] at hlo hhi
      exact ⟨hlo, hhi⟩
  rw [sat_eq]
  exact hb _ _

lemma sat_antitone (hkn : k ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Antitone (fun m => satProbability n k m p) := by
  have hstep : polOp n k p alive ≤ alive := by
    intro S
    calc
      _ ≤ ∑ C : Clause n k, weight p C * alive S :=
        sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (alive_mono (filter_subset _ _))
          (weight_nonneg hp hp' C)
      _ = _ := by rw [← sum_mul, weight_sum hkn, one_mul]
  apply antitone_nat_of_succ_le
  intro m
  rw [sat_eq, sat_eq, Function.iterate_succ_apply]
  exact (polOp_mono hp hp').iterate m hstep _

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Uniform draws in the two extreme sign laws. -/

abbrev MonoAtom (n k : ℕ) := (Fin k ↪ Fin n) × Bool

def monoEmb (hk : 0 < k) : MonoAtom n k ↪ Clause n k where
  toFun x := (x.1, fun _ => x.2)
  inj' := by
    intro x y he
    exact Prod.ext (congrArg (fun c : Clause n k => c.1) he)
      (congrArg (fun c : Clause n k => c.2 ⟨0,hk⟩) he)

def monoFail (hk : 0 < k) (U : Finset (MonoAtom n k)) : ℝ :=
  fail (U.map (monoEmb hk))

lemma polar_coins (n : ℕ) (hk : 0 < k) (q : ℝ) :
    polarFail n k q = coins q univ (monoFail (n := n) hk) := by
  have he : pool (n := n) k (fun _ b => b) = univ.map (monoEmb hk) := by
    ext C
    rw [mem_pool, Finset.mem_map]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(C.1, t), mem_univ _, Prod.ext rfl (funext fun j => (ht j).symm)⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.2, fun _ => rfl⟩
  rw [polarFail, colourFail, he, coins_map]
  rfl

lemma draw_law {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (e : α ↪ Clause n k)
    (h : ∀ g : Clause n k → ℝ, ∑ C, weight p C * g C = uniformMean (fun x => g (e x))) :
    drawMean m (fun U => fail (U.map e)) = 1 - satProbability n k m p := by
  have hmean (m : ℕ) (S : States n) :
      (polOp n k p)^[m] alive S =
        uniformMean (fun F : Fin m → α => alive (retain S (fun i => e (F i)))) := by
    induction m generalizing S with
    | zero => simp [retain, uniformMean_const]
    | succ m ih =>
      rw [Function.iterate_succ_apply', polOp, h, uniformMean_fin_succ]
      apply uniformMean_congr
      intro x
      rw [ih]
      apply uniformMean_congr
      intro F
      have hc : (fun i => e ((Fin.cons x F : Fin (m + 1) → α) i)) = Fin.cons (e x) (fun j => e (F j)) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [hc, retain_cons]
  rw [sat_eq, hmean, drawMean]
  refine Eq.trans ?_ ((uniformMean_sub (fun _ : Fin m → α => (1 : ℝ))
    (fun F => alive (retain univ (fun i => e (F i))))).trans (by rw [uniformMean_const]))
  apply uniformMean_congr
  intro F
  have he : feasible ((univ.image F).map e) ↔
      (retain univ (fun i => e (F i))).Nonempty := by
    simp [feasible, Finset.Nonempty, retain]
  rw [fail, he, alive]
  split <;> norm_num

lemma weight_half (C : Clause n k) :
    weight (1 / 2) C = 1 / (Fintype.card (Clause n k) : ℝ) := by
  have ht : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [weight, signMass, ht, ite_self, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_pow, one_pow]
  ring

lemma draw_classical (hkn : k ≤ n) (m : ℕ) :
    drawMean m (fail (n := n) (k := k)) = 1 - satProbability n k m (1 / 2) := by
  let _ : Nonempty (Clause n k) := ⟨Fin.castLEEmb hkn, fun _ => false⟩
  have h (g : Clause n k → ℝ) : ∑ C, weight (1/2) C * g C =
      uniformMean (fun x => g ((Function.Embedding.refl _) x)) := by
    simp only [weight_half, ← mul_sum, uniformMean, Function.Embedding.refl_apply]
    ring
  simpa only [map_refl] using draw_law (m := m) (Function.Embedding.refl _) h


lemma signs_atom (b : Bool) (s : Fin k → Bool) :
    signs (if b then 1 else 0) s = if s = (fun _ => b) then 1 else 0 := by
  calc
    _ = ∏ j, if s j = b then (1:ℝ) else 0 := by
      unfold signs
      exact prod_congr rfl fun j _ => by cases b <;> cases s j <;> norm_num
    _ = _ := by
      rw [Fintype.prod_ite_zero, prod_const_one]
      simp only [funext_iff]
      split_ifs <;> rfl

lemma draw_polar (hkn : k ≤ n) (hk : 0 < k) (m : ℕ) :
    drawMean m (monoFail (n := n) hk) = 1 - satProbability n k m 0 := by
  let _ : Nonempty (MonoAtom n k) := ⟨Fin.castLEEmb hkn, false⟩
  apply draw_law (monoEmb hk)
  intro g
  rw [Fintype.sum_prod_type, uniformMean_prod, uniformMean, sum_div]
  refine sum_congr rfl fun e _ => ?_
  have h0 (s : Fin k → Bool) : signs 0 s =
      if s = (fun _ => false) then 1 else 0 := signs_atom false s
  have h1 (s : Fin k → Bool) : signs 1 s =
      if s = (fun _ => true) then 1 else 0 := signs_atom true s
  simp only [weight, signMass_eq, sub_zero, h0, h1, div_mul_eq_mul_div, add_mul, ite_mul,
    one_mul, zero_mul, ← sum_div, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    uniformMean, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  ring!

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Bounds on the weighted sum over distinct indices. The slack in the
lower bound will be used to thin a comparison formula. -/

def distinctPower (k : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ e : Fin k ↪ Fin n, ∏ j, w (e j)

lemma distinctPower_succ (k : ℕ) (w : Fin n → ℝ) :
    distinctPower (k+1) w =
      ∑ e : Fin k ↪ Fin n, (∏ j, w (e j)) * ∑ i : ↥(Set.range e)ᶜ, w i := by
  calc
    _ = ∑ e : Option (Fin k) ↪ Fin n, ∏ j, w (e j) := by
      apply Fintype.sum_equiv (Equiv.embeddingCongr (finSuccEquiv k) (Equiv.refl _))
      intro e
      apply Fintype.prod_equiv (finSuccEquiv k)
      intro j
      change w (e j) = w (e ((finSuccEquiv k).symm (finSuccEquiv k j)))
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [← Equiv.sum_comp (Function.Embedding.optionEmbeddingEquiv (Fin k) (Fin n)).symm,
        Fintype.sum_sigma]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.prod_option, mul_comm]
      rfl

lemma remaining_bounds {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    (e : Fin k ↪ Fin n) :
    max ((∑ i, w i) - k) 0 ≤ ∑ i : ↥(Set.range e)ᶜ, w i ∧
    (∑ i : ↥(Set.range e)ᶜ, w i) ≤ ∑ i, w i := by
  have he : (∑ i : Set.range e, w i) + (∑ i : ↥(Set.range e)ᶜ, w i) = ∑ i, w i := by
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Set.range e) w using 2
    all_goals congr 1 <;> ext <;> simp
  have hu : (∑ i : Set.range e, w i) ≤ k := by
    refine le_trans (sum_le_card_nsmul _ _ 1 fun i _ => h1 i) ?_
    rw [card_univ, Fintype.card_range e, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hl : 0 ≤ ∑ i : Set.range e, w i := sum_nonneg fun i _ => h0 i
  exact ⟨max_le (by linarith) (sum_nonneg fun i _ => h0 i), by linarith⟩

lemma distinctPower_bounds (k : ℕ) {w : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    (max ((∑ i, w i) - k) 0)^k ≤ distinctPower k w ∧
    distinctPower k w ≤ (∑ i, w i)^k := by
  induction k with
  | zero => simp [distinctPower]
  | succ k ih =>
    let x := ∑ i, w i
    have hx : 0 ≤ x := sum_nonneg fun i _ => h0 i
    have hprod (e : Fin k ↪ Fin n) : 0 ≤ ∏ j, w (e j) :=
      prod_nonneg fun j _ => h0 _
    have hl : (max (x - k) 0)^(k+1) ≤ distinctPower (k+1) w := by
      rw [pow_succ, distinctPower_succ]
      refine le_trans (mul_le_mul_of_nonneg_right ih.1 (le_max_right _ _)) ?_
      rw [distinctPower, sum_mul]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (remaining_bounds h0 h1 e).1 (hprod e)
    refine ⟨le_trans (pow_le_pow_left₀ (le_max_right _ 0) ?_ _) hl, ?_⟩
    · exact max_le_max (sub_le_sub_left (by simp) x) le_rfl
    · rw [pow_succ, distinctPower_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.2 hx)
      rw [distinctPower, sum_mul]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (remaining_bounds h0 h1 e).2 (hprod e)

lemma distinctPower_indicator (k : ℕ) (U : Finset (Fin n)) (t : ℝ) :
    distinctPower k (fun i => if i ∈ U then t else 0) = (U.card.descFactorial k : ℝ) * t^k := by
  have hc : (univ.filter (fun e : Fin k ↪ Fin n => ∀ j, e j ∈ U)).card =
      Fintype.card (Fin k ↪ ↥U) := by
    rw [← card_univ]
    symm
    refine card_bij (fun e _ => e.trans (Function.Embedding.subtype _)) ?_ ?_ ?_
    · exact fun e _ => mem_filter.mpr ⟨mem_univ _, fun j => (e j).property⟩
    · intro e _ d _ h
      exact Function.Embedding.ext fun j => Subtype.ext (congrArg (fun f : Fin k ↪ Fin n => f j) h)
    · intro e he
      let d : Fin k ↪ ↥U := ⟨fun j => ⟨e j, (mem_filter.mp he).2 j⟩,
        fun _ _ h => e.injective (congrArg Subtype.val h)⟩
      exact ⟨d, mem_univ _, rfl⟩
  simp only [distinctPower, Fintype.prod_ite_zero, prod_const, card_univ, Fintype.card_fin,
    ← sum_filter, sum_const, hc, Fintype.card_embedding_eq, Fintype.card_coe, nsmul_eq_mul]

def slack (k : ℕ) (a : ℝ) : ℝ := ((k : ℝ) / (1 - a)) ^ k

lemma power_slack (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a < 1) :
    a^k * x^k - slack k a ≤ (max (x-k) 0)^k := by
  have hd := sub_pos.mpr ha'
  rw [← mul_pow]
  by_cases h : (k : ℝ) / (1 - a) ≤ x
  · have hu : a*x ≤ x - k := by linarith [(div_le_iff₀ hd).mp h]
    exact le_trans (sub_le_self _ (by unfold slack; positivity))
      (pow_le_pow_left₀ (mul_nonneg ha hx) (hu.trans (le_max_left _ _)) _)
  · have hu := (mul_le_of_le_one_left hx ha'.le).trans (not_le.mp h).le
    exact le_trans (sub_nonpos.mpr (pow_le_pow_left₀ (mul_nonneg ha hx) hu _))
      (pow_nonneg (le_max_right _ _) _)

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Only literals that are false on every surviving assignment can occur
in a clause which eliminates all the survivors. -/

def dead (S : States n) (i : Fin n) (b : Bool) : Prop := ∀ a ∈ S, a i ≠ b

def loss (S : States n) (t : ℝ) (i : Fin n) : ℝ :=
  (if dead S i true then t else 0) + (if dead S i false then 1 - t else 0)

def kills (S : States n) (C : Clause n k) : Prop := ∀ j, dead S (C.1 j) (C.2 j)

lemma kills_iff (S : States n) (C : Clause n k) :
    kills S C ↔ ¬ (S.filter (holds C)).Nonempty := by
  constructor
  · rintro h ⟨a, ha⟩
    obtain ⟨ha', j, hj⟩ := mem_filter.mp ha
    exact h j a ha' hj
  · exact fun h j a ha he => h ⟨a, mem_filter.mpr ⟨ha, j, he⟩⟩

lemma loss_bounds (S : States n) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin n) :
    0 ≤ loss S p i ∧ loss S p i ≤ 1 := by
  unfold loss
  split_ifs <;> constructor <;> linarith

lemma loss_prod (S : States n) (t : ℝ) (e : Fin k ↪ Fin n) :
    (∑ s : Fin k → Bool, if kills S (e,s) then signs t s else 0) =
      ∏ j, loss S t (e j) := by
  let f (j : Fin k) (b : Bool) := if dead S (e j) b then (if b then t else 1 - t) else 0
  have he (j : Fin k) : loss S t (e j) = ∑ b : Bool, f j b := by
    rw [Fintype.sum_bool]
    rfl
  simp only [he]
  rw [Fintype.prod_sum f]
  refine sum_congr rfl fun s _ => ?_
  unfold f
  rw [Fintype.prod_ite_zero]
  unfold kills signs
  split_ifs <;> rfl

def killNumerator (k : ℕ) (p : ℝ) (S : States n) : ℝ :=
  (distinctPower k (loss S p) + distinctPower k (loss S (1 - p))) / 2

lemma sum_kills (k : ℕ) (p : ℝ) (S : States n) :
    (∑ C : Clause n k, if kills S C then weight p C else 0) =
      killNumerator k p S / n.descFactorial k := by
  rw [Fintype.sum_prod_type, killNumerator, distinctPower, distinctPower,
    ← sum_add_distrib, sum_div, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [← loss_prod, ← loss_prod, ← sum_add_distrib, sum_div, sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [weight, signMass_eq, Fintype.card_embedding_eq, Fintype.card_fin]
  split <;> simp

lemma polOp_alive (hkn : k ≤ n) (p : ℝ) (S : States n) :
    polOp n k p alive S = 1 - killNumerator k p S / n.descFactorial k := by
  rw [← sum_kills, ← weight_sum hkn p, ← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  rw [kills_iff, alive]
  split_ifs <;> simp_all


lemma loss_half {S : States n} (hS : S.Nonempty) :
    loss S (1/2) = fun i => if i ∈ forcedVariables S then 1/2 else 0 := by
  funext i
  have he : i ∈ forcedVariables S ↔ dead S i true ∨ dead S i false := by
    simp only [forcedVariables, mem_filter, mem_univ, true_and, hS]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inl fun a ha => by simp [hb a ha]
      · exact Or.inr fun a ha => by simp [hb a ha]
    · rintro (h|h)
      · exact ⟨false, fun a ha => Bool.eq_false_iff.mpr (h a ha)⟩
      · exact ⟨true, fun a ha => Bool.eq_true_of_not_eq_false (h a ha)⟩
  have hd : ¬ (dead S i true ∧ dead S i false) := by
    obtain ⟨a, ha⟩ := hS
    exact fun h => h.2 a ha (Bool.eq_false_iff.mpr (h.1 a ha))
  simp only [loss, he]
  split_ifs <;> norm_num <;> tauto

lemma classical_step (hkn : k ≤ n) :
    polOp n k (1/2) alive = clauseAverage k alive := by
  funext S
  by_cases hS : S.Nonempty
  · rw [polOp_alive hkn, clauseAverage_alive hkn, alive, if_pos hS, one_mul, killNumerator,
      show (1:ℝ) - 1/2 = 1/2 by norm_num, loss_half hS, distinctPower_indicator]
    have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    unfold killFraction
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [div_pow, one_pow]
    field_simp
    ring
  · rw [not_nonempty_iff_eq_empty.mp hS, clauseAverage_alive hkn]
    simp [polOp]

lemma classical_commute (n k : ℕ) :
    Function.Commute (polOp n k (1/2)) (clauseAverage k) := by
  intro f
  funext S
  simp only [polOp, clauseAverage, uniformMean, ← sum_div, ← mul_div_assoc, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
  congr 2
  ext
  simp [addClause, and_comm, and_left_comm]

lemma sat_classical (hkn : k ≤ n) (m : ℕ) :
    satProbability n k m (1/2) = properSATProbability n k m := by
  rw [sat_eq, properSATProbability_eq_survival, survival]
  have h := classical_commute n k
  have he (m : ℕ) : (polOp n k (1/2))^[m] alive = (clauseAverage k)^[m] alive := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, h.iterate_right m, classical_step hkn,
        Function.iterate_succ_apply]
  rw [he]

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Comparison with replacement at a fixed background. The powers are
convex in the sign parameter, and averaging the two mirrored parameters
makes the minimum occur at one half and a maximum at zero. -/

variable {a u v : ℝ}

def lossSum (S : States n) (p : ℝ) : ℝ := ∑ i, loss S p i

def moment (k : ℕ) (p : ℝ) (S : States n) : ℝ :=
  (lossSum S p ^ k + lossSum S (1 - p) ^ k) / 2

lemma lossSum_nonneg (S : States n) (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ lossSum S p :=
  sum_nonneg fun i _ => (loss_bounds S hp hp' i).1

lemma lossSum_affine (S : States n) (p u v : ℝ) :
    lossSum S (p*u+(1-p)*v) = p * lossSum S u + (1-p) * lossSum S v := by
  simp only [lossSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold loss
  split_ifs <;> ring

lemma complement_mem (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ 1 - p ∧ 1 - p ≤ 1 :=
  ⟨sub_nonneg.mpr hp', sub_le_self _ hp⟩

lemma moment_mix (S : States n) (k : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    moment k (p*u + (1-p)*(1-u)) S ≤ moment k u S := by
  have hc := complement_mem hu hu'
  have hx : lossSum S u ∈ Set.Ici 0 := lossSum_nonneg S hu hu'
  have hy : lossSum S (1-u) ∈ Set.Ici 0 := lossSum_nonneg S hc.1 hc.2
  have hs : p + (1-p) = 1 := by ring
  have h := (convexOn_pow (𝕜 := ℝ) k).2 hx hy hp (sub_nonneg.mpr hp') hs
  have h' := (convexOn_pow (𝕜 := ℝ) k).2 hy hx hp (sub_nonneg.mpr hp') hs
  simp only [smul_eq_mul] at h h'
  unfold moment
  rw [show 1 - (p*u + (1-p)*(1-u)) = p*(1-u)+(1-p)*u by ring,
    lossSum_affine, lossSum_affine]
  linarith

def dominates (k : ℕ) (u v : ℝ) : Prop :=
  ∀ {n : ℕ} (S : States n), moment k v S ≤ moment k u S

lemma dominates_half (k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : dominates k p (1/2) := by
  intro n S
  have h := moment_mix S k hp hp' (p := 1/2) (by norm_num) (by norm_num)
  rwa [show 1/2*p + (1-1/2)*(1-p) = 1/2 by ring] at h

lemma zero_dominates (k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : dominates k 0 p := by
  intro n S
  have hc := complement_mem hp hp'
  have h := moment_mix S k (u := 0) le_rfl zero_le_one hc.1 hc.2
  simpa only [mul_zero, sub_zero, mul_one, sub_sub_cancel, zero_add] using h

lemma moment_bounds (S : States n) (k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) :
    a^k * moment k p S - slack k a ≤ killNumerator k p S ∧
      killNumerator k p S ≤ moment k p S := by
  have aux {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      a^k * lossSum S t ^ k - slack k a ≤ distinctPower k (loss S t) ∧
        distinctPower k (loss S t) ≤ lossSum S t ^ k := by
    have h := distinctPower_bounds k (w := loss S t) (fun i => (loss_bounds S ht ht' i).1)
      (fun i => (loss_bounds S ht ht' i).2)
    exact ⟨(power_slack k (lossSum_nonneg S ht ht') ha ha').trans h.1, h.2⟩
  have hc := complement_mem hp hp'
  obtain ⟨h1, h2⟩ := aux hp hp'
  obtain ⟨h3, h4⟩ := aux hc.1 hc.2
  unfold moment killNumerator
  constructor <;> linarith

lemma compare_step (hkn : k ≤ n) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hdom : dominates k u v) (ha : 0 ≤ a) (ha' : a < 1)
    (S : States n) :
    polOp n k u alive S ≤ (1-a^k) * alive S + a^k * polOp n k v alive S +
      slack k a / n.descFactorial k := by
  by_cases hS : S.Nonempty
  · have hkill : a^k * killNumerator k v S - slack k a ≤ killNumerator k u S := by
      refine le_trans ?_ (moment_bounds S k hu hu' ha ha').1
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        ((moment_bounds S k hv hv' ha ha').2.trans (hdom S)) (pow_nonneg ha k)) le_rfl
    have h := div_le_div_of_nonneg_right hkill (Nat.cast_nonneg (n.descFactorial k))
    rw [polOp_alive hkn, polOp_alive hkn, alive, if_pos hS]
    rw [sub_div, mul_div_assoc] at h
    linarith
  · have hd := sub_pos.mpr ha'
    rw [not_nonempty_iff_eq_empty.mp hS]
    simp only [polOp, filter_empty, alive_empty, mul_zero, sum_const_zero, zero_add]
    unfold slack
    positivity

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k m : ℕ} {p : ℝ}

/-! Replace each clause by an independently thinned clause from the
comparison law. Adding the one-step error to the comparison operator
preserves commutation and makes the accumulated error linear. -/

variable {a u v ρ ε : ℝ}

def thinned (n k : ℕ) (v ρ ε : ℝ) (f : States n → ℝ) (S : States n) : ℝ :=
  (1-ρ)*f S + ρ * polOp n k v f S + ε

lemma thinned_mono (hv : 0 ≤ v) (hv' : v ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    Monotone (thinned n k v ρ ε) := by
  intro f g h S
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (h S) (sub_nonneg.mpr hρ'))
    (mul_le_mul_of_nonneg_left (polOp_mono hv hv' h S) hρ)) _

lemma polOp_shift (hkn : k ≤ n) (p c : ℝ) (f : States n → ℝ) (S : States n) :
    polOp n k p (fun T => f T + c) S = polOp n k p f S + c := by
  simp only [polOp, mul_add, sum_add_distrib, ← sum_mul, weight_sum hkn, one_mul]

lemma thinned_commute (hkn : k ≤ n) :
    Function.Commute (thinned n k v ρ ε) (polOp n k u) := by
  intro f
  funext S
  unfold thinned
  rw [polOp_shift hkn, polOp_linear, polOp_commute u v f]

lemma polOp_binomial (n k : ℕ) (p ρ : ℝ) (m : ℕ) (f : ℕ → States n → ℝ) (S : States n) :
    polOp n k p (fun T => binomialMean ρ m (fun j => f j T)) S =
      binomialMean ρ m (fun j => polOp n k p (f j) S) := by
  simp only [polOp, binomialMean_sum, binomialMean_const_mul]

lemma thinned_iterate (hkn : k ≤ n) (m : ℕ) (S : States n) :
    (thinned n k v ρ ε)^[m] alive S =
      binomialMean ρ m (fun j => (polOp n k v)^[j] alive S) + m * ε := by
  induction m generalizing S with
  | zero => simp [binomialMean]
  | succ m ih =>
    rw [Function.iterate_succ_apply', thinned, funext ih, polOp_shift hkn,
      polOp_binomial n k v ρ m (fun j => (polOp n k v)^[j] alive), binomialMean]
    simp only [Function.iterate_succ_apply', Nat.cast_succ]
    ring

lemma compare_formulas (hkn : k ≤ n) (m : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hdom : dominates k u v) (ha : 0 ≤ a) (ha' : a < 1) :
    satProbability n k m u ≤ binomialMean (a^k) m (fun j => satProbability n k j v) +
      m * (slack k a / n.descFactorial k) := by
  have h := iterate_compare_of_commute
    (thinned n k v (a^k) (slack k a / n.descFactorial k)) (polOp n k u)
    (thinned_mono hv hv' (pow_nonneg ha k) (pow_le_one₀ ha ha'.le))
    (polOp_mono hu hu') (thinned_commute hkn) (f := alive)
    (compare_step hkn hu hu' hv hv' hdom ha ha') m univ
  simp only [sat_eq]
  rwa [thinned_iterate hkn] at h

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ} {m s : ℕ → ℕ} {r p : ℝ}

/-! The pool sizes grow as a constant times the k-th power of the
number of variables. In particular a linear number of draws costs a
vanishing collision probability for k at least three. -/

lemma ratio_atTop (hr : 0 < r)
    (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 r)) : Tendsto s atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hs.pos_mul_atTop hr (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity)

lemma floor_ratio (hr : 0 < r) :
    Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) atTop (𝓝 r) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr
  have h := (tendsto_nat_floor_div_atTop.comp ht).mul_const r
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma density_lt {l : ℕ → ℕ} {t : ℝ} (hr : r < t)
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 r))
    (hl : Tendsto (fun n => (l n : ℝ) / s n) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, m n < l n := by
  filter_upwards [hm.eventually_lt hl hr] with n h
  exact lt_of_not_ge fun he =>
    h.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _))

lemma proper_limit (k : ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => properFraction (s n) k) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 - repeatPairs k / s n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := repeatPairs k)).div_atTop (cast_atTop hs)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => properFraction_le_one _ _)
  filter_upwards [hs.eventually_gt_atTop 0, hs.eventually_ge_atTop k] with n h0 hk
  exact properFraction_lower h0 hk

lemma falling_growth {l : ℕ} (hl : l < k) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => ((s n).descFactorial k : ℝ) / (s n : ℝ)^l) atTop atTop := by
  have ht : Tendsto (fun n => (s n : ℝ)^(k-l)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k-l ≠ 0)).comp (cast_atTop hs)
  apply ((proper_limit k hs).pos_mul_atTop zero_lt_one ht).congr'
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  unfold properFraction
  have he : (s n : ℝ)^k = (s n : ℝ)^(k-l) * (s n : ℝ)^l := by
    rw [← pow_add, Nat.sub_add_cancel hl.le]
  rw [he]
  field_simp

lemma collision_limit (hk : 3 ≤ k) (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 r)) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => (m n : ℝ)^2 / (↑((s n).descFactorial k * b : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have ht := (falling_growth (k := k) (l := 2) (by omega) hs).atTop_mul_const
    (by exact_mod_cast hb : (0 : ℝ) < b)
  apply ((hm.pow 2).div_atTop ht).congr'
  filter_upwards [hs.eventually_gt_atTop 0, hs.eventually_ge_atTop k] with n hn hkn
  have hd : 0 < (s n).descFactorial k := Nat.descFactorial_pos.mpr hkn
  rw [Nat.cast_mul]
  field_simp

lemma thinning_error (hk : 3 ≤ k) (a : ℝ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => (m n : ℝ) * (slack k a / n.descFactorial k)) atTop (𝓝 0) := by
  have ht := falling_growth (k := k) (l := 1) (by omega) (s := id) tendsto_id
  apply ((hm.mul_const (slack k a)).div_atTop ht).congr'
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop k] with n hn hkn
  have hd : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hkn
  simp only [id_eq, pow_one]
  field_simp

def rate (k : ℕ) (r : ℝ) (n : ℕ) : ℝ := r / (2 * (n : ℝ)^(k-1))

lemma rate_bounds (hk : 3 ≤ k) (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, 0 ≤ rate k r n ∧ rate k r n ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(k-1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k-1 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (rate k r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [he.eventually_lt_const zero_lt_one] with n hn
  exact ⟨by unfold rate; positivity, hn.le⟩

lemma polar_count (hk : 3 ≤ k) (r : ℝ) :
    Tendsto (fun n => (Fintype.card (MonoAtom n k) : ℝ) * rate k r n / n)
      atTop (𝓝 r) := by
  have h := (proper_limit k (s := id) tendsto_id).mul_const r
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [id_eq, properFraction, rate, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have he : (n : ℝ)^k = (n : ℝ)^(k-1) * n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [he]
  field_simp

lemma classical_count (hk : 3 ≤ k) (r : ℝ)
    (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => (Fintype.card (Clause (s n) k) : ℝ) * rate k r n / s n)
      atTop (𝓝 r) := by
  have hs' := ratio_atTop (by norm_num : (0:ℝ) < 1/2) hs
  have h := ((proper_limit k hs').mul_const r).mul ((hs.const_mul 2).pow (k-1))
  rw [one_mul, show (2:ℝ) * (1/2) = 1 by norm_num, one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, hs'.eventually_gt_atTop 0] with n hn hn'
  simp only [properFraction, rate, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_pow, div_pow]
  have he (x : ℝ) : x^k = x^(k-1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [he (s n), he 2]
  field_simp

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ} {m s : ℕ → ℕ} {r p : ℝ}

/-! Transfer the classical subcritical limit first to uniform subsets,
then to independent retention on a random part of the variables. -/

lemma fail_bounds {n : ℕ} (F : Finset (Clause n k)) : 0 ≤ fail F ∧ fail F ≤ 1 := by
  unfold fail
  split <;> norm_num

lemma coins_fail_bounds {n : ℕ} (U : Finset (Clause n k)) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ coins q U fail ∧ coins q U fail ≤ 1 := by
  constructor
  · rw [← coins_const q U 0]
    exact coins_mono hq hq' fun T _ => (fail_bounds T).1
  · rw [← coins_const q U 1]
    exact coins_mono hq hq' fun T _ => (fail_bounds T).2

lemma class_subset_bounds {n m : ℕ} :
    0 ≤ subsetMean univ m (fail (n := n) (k := k)) ∧
    subsetMean univ m (fail (n := n) (k := k)) ≤ 1 :=
  subsetMean_bounds (fun T => (fail_bounds T).1) (fun T => (fail_bounds T).2)

lemma classical_below (hk : 3 ≤ k) (hr : 0 ≤ r) (hr' : r < limitingCenter k)
    (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 r)) :
    Tendsto (fun n => satProbability (s n) k (m n) (1/2)) atTop (𝓝 1) := by
  obtain ⟨t, hrt, ht⟩ := _root_.exists_between hr'
  have ht0 := hr.trans_lt hrt
  have ht' := (subcritical_limit k hk t ht0.le ht).comp hs
  have hf : Tendsto (fun n => (⌊t * s n⌋₊ : ℝ) / s n) atTop (𝓝 t) :=
    (floor_ratio ht0).comp hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds ?_ ?_
  · filter_upwards [density_lt hrt hm hf, hs.eventually_ge_atTop k] with n hn hkn
    rw [sat_classical hkn]
    exact properSATProbability_antitone hkn hn.le
  · filter_upwards [hs.eventually_ge_atTop k] with n hkn
    rw [sat_classical hkn]
    exact properSATProbability_le_one _ _ _

lemma classical_above (hk : 3 ≤ k) (hr : limitingCenter k < r)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => satProbability n k (m n) (1/2)) atTop (𝓝 0) := by
  obtain ⟨t, ht, htr⟩ := _root_.exists_between hr
  have ht0 := (limitingCenter_pos k hk).trans ht
  refine squeeze_zero' ?_ ?_ (supercritical_limit k hk t ht)
  · filter_upwards [eventually_ge_atTop k] with n hkn
    rw [sat_classical hkn]
    exact properSATProbability_nonneg _ _ _
  · filter_upwards [density_lt (s := id) htr (floor_ratio ht0) hm,
      eventually_ge_atTop k] with n hn hkn
    rw [sat_classical hkn]
    exact properSATProbability_antitone hkn hn.le

lemma classical_subset_small (hk : 3 ≤ k) (hr : 0 ≤ r) (hr' : r < limitingCenter k)
    (hs : Tendsto s atTop atTop) (hcard : ∀ n, m n ≤ Fintype.card (Clause (s n) k))
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 r)) :
    Tendsto (fun n => subsetMean univ (m n) (fail (n := s n) (k := k))) atTop (𝓝 0) := by
  have hdraw := (classical_below hk hr hr' hs hm).const_sub 1
  have herr := collision_limit hk hs hm (by positivity : 0 < (2:ℕ)^k)
  have he : Tendsto (fun n => (m n : ℝ)^2 / (Fintype.card (Clause (s n) k) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool] using herr
  rw [sub_self] at hdraw
  refine squeeze_zero' (Eventually.of_forall fun _ => class_subset_bounds.1) ?_
    (by simpa only [add_zero] using hdraw.add he)
  filter_upwards [hs.eventually_ge_atTop k] with n hkn
  let _ : Nonempty (Clause (s n) k) := ⟨Fin.castLEEmb hkn, fun _ => false⟩
  have hh := (abs_le.mp (sampling_error (hcard n) (f := fail) (fun T => (fail_bounds T).1)
    (fun T => (fail_bounds T).2))).2
  rw [draw_classical hkn] at hh
  linarith

lemma classical_coins_small (hk : 3 ≤ k) (hr : 0 ≤ r) (hr' : r < limitingCenter k)
    (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => classicalFail (s n) k (rate k r n)) atTop (𝓝 0) := by
  have hs' := ratio_atTop (by norm_num : (0:ℝ) < 1/2) hs
  simp only [classicalFail, coins_subsets, card_univ]
  refine binomial_small hs' (rate_bounds hk hr) (classical_count hk r hs) _ ?_ ?_
  · exact Eventually.of_forall fun n j _ => ⟨class_subset_bounds.1,
      class_subset_bounds.2.trans (by norm_num)⟩
  · exact fun _ hj hjr => classical_subset_small hk hr hr' hs' hj hjr

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ} {m s : ℕ → ℕ} {r p : ℝ}

lemma other_half (hs : ∀ n, s n ≤ n)
    (hs' : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => ((n - s n : ℕ) : ℝ) / n) atTop (𝓝 (1/2)) := by
  have h := hs'.const_sub 1
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_sub (hs n), sub_div, div_self (by positivity)]

lemma polar_coins_small (hk : 3 ≤ k) (hr : 0 ≤ r) (hr' : r < limitingCenter k) :
    Tendsto (fun n => polarFail n k (rate k r n)) atTop (𝓝 0) := by
  let f := fun n j => classicalFail j k (rate k r n) + classicalFail (n-j) k (rate k r n)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (1/2) / n) atTop (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have hf : ∀ᶠ n in atTop, ∀ j ≤ n, 0 ≤ f n j ∧ f n j ≤ 2 := by
    filter_upwards [rate_bounds hk hr] with n hq
    intro j _
    have hb (l : ℕ) : 0 ≤ classicalFail l k (rate k r n) ∧ classicalFail l k (rate k r n) ≤ 1 :=
      coins_fail_bounds univ hq.1 hq.2
    unfold f
    exact ⟨add_nonneg (hb _).1 (hb _).1, by linarith [(hb j).2, (hb (n-j)).2]⟩
  have hmean := binomial_small (s := id) (m := id) (p := fun _ => 1/2) tendsto_id
    (Eventually.of_forall fun _ => by norm_num) ht f hf
    (fun j hj hjr => by
      have h := (classical_coins_small hk hr hr' hjr).add
        (classical_coins_small hk hr hr' (s := fun n => n - j n) (other_half hj hjr))
      simpa only [add_zero] using h)
  refine squeeze_zero' ?_ ?_ hmean
  · filter_upwards [rate_bounds hk hr] with n hq
    exact (coins_fail_bounds _ hq.1 hq.2).1
  · filter_upwards [rate_bounds hk hr] with n hq
    exact pairing_bound n (by omega : 0 < k) hq.1 hq.2

lemma high_witness {q g : ℕ → ℝ}
    (hq : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1)
    (hm : Tendsto (fun n => (m n : ℝ) * q n / n) atTop (𝓝 r))
    (f : ℕ → ℕ → ℝ) (hf : ∀ᶠ n in atTop, ∀ j ≤ m n, 0 ≤ f n j ∧ f n j ≤ 1)
    (hg : Tendsto g atTop (𝓝 1))
    (hle : ∀ᶠ n in atTop, g n ≤ binomialMean (q n) (m n) (f n)) :
    ∃ j : ℕ → ℕ, (∀ n, j n ≤ m n) ∧ Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 r) ∧
      Tendsto (fun n => f n (j n)) atTop (𝓝 1) := by
  obtain ⟨j,e,hj,hjr,he,hu⟩ := count_witness (s := id) tendsto_id hq hm f
    (by
      filter_upwards [hf] with n hn
      exact fun i hi => ⟨(hn i hi).1, (hn i hi).2.trans (by norm_num)⟩)
  have hlow := hg.sub he
  rw [sub_zero] at hlow
  refine ⟨j, hj, hjr, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [hle, hu] with n h h'
    linarith
  · filter_upwards [hf] with n hn
    exact (hn (j n) (hj n)).2

theorem polar_below_witness (hk : 3 ≤ k) (hr : 0 ≤ r) (hr' : r < limitingCenter k) :
    ∃ m : ℕ → ℕ, Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r) ∧
      Tendsto (fun n => satProbability n k (m n) 0) atTop (𝓝 1) := by
  have hk0 : 0 < k := by omega
  let f (n j : ℕ) := 1 - subsetMean univ j (monoFail (n := n) hk0)
  have hf (n j : ℕ) : 0 ≤ f n j ∧ f n j ≤ 1 := by
    have hb := subsetMean_bounds (m := j) (U := univ) (f := monoFail (n := n) hk0)
      (fun T => (fail_bounds _).1) (fun T => (fail_bounds _).2)
    exact complement_mem hb.1 hb.2
  have hg := (polar_coins_small hk hr hr').const_sub 1
  rw [sub_zero] at hg
  obtain ⟨j,hj,hjr,hj'⟩ := high_witness (rate_bounds hk hr) (polar_count hk r) f
    (Eventually.of_forall fun n i _ => hf n i) hg (by
      refine Eventually.of_forall fun n => ?_
      simp only [f, polar_coins n hk0, coins_subsets, card_univ, binomialMean_sub,
        binomialMean_const, le_refl])
  have he : Tendsto (fun n => (j n : ℝ)^2 / (Fintype.card (MonoAtom n k) : ℝ))
      atTop (𝓝 0) := by
    simpa only [id_eq, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_bool] using collision_limit hk (s := id) tendsto_id hjr (by decide : 0 < 2)
  have hl := hj'.sub he
  rw [sub_zero] at hl
  refine ⟨j, hjr, tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hkn
    let _ : Nonempty (MonoAtom n k) := ⟨Fin.castLEEmb hkn, false⟩
    have hh := (abs_le.mp (sampling_error (hj n) (f := monoFail hk0)
      (fun T => (fail_bounds _).1) (fun T => (fail_bounds _).2))).1
    rw [draw_polar hkn] at hh
    unfold f
    linarith
  · filter_upwards [eventually_ge_atTop k] with n hkn
    exact (sat_bounds hkn le_rfl zero_le_one _).2

end
end Polarized

namespace Polarized
open OMA.S_arxiv_2204_06615 OAI.FixedClauseThreshold Finset Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ} {m : ℕ → ℕ} {r : ℝ}

/-! Transfer the two tails to arbitrary polarisation parameters. -/

lemma choose_thinning (k : ℕ) {t : ℝ} (h : r < t) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ r < t * a^k := by
  have ht : Tendsto (fun a : ℝ => t * a^k) (𝓝 1) (𝓝 t) := by
    simpa only [id_eq, one_pow, mul_one] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1)).pow k).const_mul t
  obtain ⟨a, ha, ha0, ha'⟩ :=
    ((frequently_lt_nhds (1:ℝ)).and_eventually
      ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).and (ht.eventually_const_lt h))).exists
  exact ⟨a, le_of_lt ha0, ha, ha'⟩

lemma thinned_count (a : ℝ) (k : ℕ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => (m n : ℝ) * a^k / n) atTop (𝓝 (r * a^k)) := by
  simpa only [div_mul_eq_mul_div] using hm.mul_const (a^k)

variable {p : ℕ → ℝ}

/-- The sign parameter may vary with the number of variables. -/
theorem below_limit (hk : 3 ≤ k) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hr : r < limitingCenter k)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => satProbability n k (m n) (p n)) atTop (𝓝 1) := by
  obtain ⟨t, hrt, ht⟩ :=
    _root_.exists_between (max_lt hr (limitingCenter_pos k hk))
  obtain ⟨l, hl, hpolar⟩ := polar_below_witness hk ((le_max_right r 0).trans hrt.le) ht
  obtain ⟨a, ha, ha', hslack⟩ := choose_thinning k ((le_max_left r 0).trans_lt hrt)
  have hg := hpolar.sub (thinning_error hk a hl)
  rw [sub_zero] at hg
  have hq : ∀ᶠ _ : ℕ in atTop, 0 ≤ a^k ∧ a^k ≤ 1 :=
    Eventually.of_forall fun _ => ⟨pow_nonneg ha k, pow_le_one₀ ha ha'.le⟩
  obtain ⟨j, _, hj, hj'⟩ := high_witness (q := fun _ => a^k) hq
    (thinned_count a k hl) (fun n i => satProbability n k i (p n))
    (by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact fun i _ => sat_bounds hn (hp n) (hp' n) i)
    hg (by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact sub_le_iff_le_add.mpr
        (compare_formulas hn (l n) le_rfl zero_le_one (hp n) (hp' n) (zero_dominates k (hp n) (hp' n)) ha ha'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hj' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k, density_lt (s := id) hslack hm hj] with n hn h
    exact sat_antitone hn (hp n) (hp' n) h.le
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact (sat_bounds hn (hp n) (hp' n) _).2

theorem above_limit (hk : 3 ≤ k) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hr : limitingCenter k < r)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => satProbability n k (m n) (p n)) atTop (𝓝 0) := by
  obtain ⟨a, ha, ha', hslack⟩ := choose_thinning k hr
  have hq : ∀ᶠ _ : ℕ in atTop, 0 ≤ a^k ∧ a^k ≤ 1 :=
    Eventually.of_forall fun _ => ⟨pow_nonneg ha k, pow_le_one₀ ha ha'.le⟩
  have hhalf : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1 := by norm_num
  have ht := binomial_small (s := id) (p := fun _ => a^k) tendsto_id hq (thinned_count a k hm)
    (fun n i => satProbability n k i (1/2))
    (by
      filter_upwards [eventually_ge_atTop k] with n hn
      intro i _
      have h := sat_bounds hn hhalf.1 hhalf.2 i
      exact ⟨h.1, h.2.trans (by norm_num)⟩)
    (fun _ _ hj => classical_above hk hslack hj)
  have h := ht.add (thinning_error hk a hm)
  rw [add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact (sat_bounds hn (hp n) (hp' n) _).1
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact compare_formulas hn (m n) (hp n) (hp' n) hhalf.1 hhalf.2 (dominates_half k (hp n) (hp' n)) ha ha'

/-- If every sequence of sign parameters eventually has a property, the
index after which it holds can be chosen independently of the parameter. -/
lemma uniform_of_varying (R : ℕ → ℝ → Prop)
    (h : ∀ q : ℕ → ℝ, (∀ n, 0 ≤ q n) → (∀ n, q n ≤ 1) → ∀ᶠ n in atTop, R n (q n)) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → R n t := by
  have hs (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (R n t → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → R n u) := by
    by_cases hgood : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → R n u
    · exact ⟨0, le_rfl, zero_le_one, fun _ => hgood⟩
    · push Not at hgood
      obtain ⟨t, ht, ht', hbad⟩ := hgood
      exact ⟨t, ht, ht', fun ht => (hbad ht).elim⟩
  choose q hq hq' he using hs
  filter_upwards [h q hq hq'] with n hn
  exact he n hn

/-- Uniform sharp threshold, with arbitrary positive density and probability gaps. -/
theorem sharp_threshold (hk : 3 ≤ k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ m : ℕ,
      ((m : ℝ) ≤ (limitingCenter k - ε) * n → 1 - δ < satProbability n k m t) ∧
      ((limitingCenter k + ε) * n ≤ (m : ℝ) → satProbability n k m t < δ) := by
  apply uniform_of_varying
  intro q hq hq'
  have hc := limitingCenter_pos k hk
  let l := max (limitingCenter k / 2) (limitingCenter k - ε)
  have hl : 0 < l := lt_of_lt_of_le (by linarith : 0 < limitingCenter k / 2) (le_max_left _ _)
  have hl' : l < limitingCenter k := max_lt (by linarith) (by linarith)
  have hu : 0 < limitingCenter k + ε := by linarith
  have hlo := below_limit hk hq hq' hl' (floor_ratio hl)
  have hhi := above_limit hk hq hq' (lt_add_of_pos_right _ hε) (floor_ratio hu)
  filter_upwards [eventually_ge_atTop k, hlo.eventually_const_lt (sub_lt_self 1 hδ),
    hhi.eventually_lt_const hδ] with n hn hnlo hnhi
  intro m
  have hant := sat_antitone hn (hq n) (hq' n)
  constructor
  · intro hm
    have hm' : m ≤ ⌊l * n⌋₊ :=
      Nat.le_floor (hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
    exact hnlo.trans_le (hant hm')
  · intro hm
    have hm' : ⌊(limitingCenter k + ε) * n⌋₊ ≤ m := by
      exact_mod_cast (Nat.floor_le (mul_nonneg hu.le (Nat.cast_nonneg n : (0:ℝ) ≤ n))).trans hm
    exact (hant hm').trans_lt hnhi

/-- Uniform convergence of the median densities, including both endpoints. -/
theorem uniform_median (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |medianDensity n k t - limitingCenter k| < ε := by
  have hd : 0 < ε/2 := by positivity
  have ht := sharp_threshold hk hd (by norm_num : (0:ℝ) < 1/2)
  have hn' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1/(ε/2))
  filter_upwards [ht, hn', eventually_gt_atTop 0] with n h hn hn0
  intro t hp hp'
  let A := {m : ℕ | satProbability n k m t ≤ 1/2}
  let u := (limitingCenter k + ε/2) * n
  have hu : 0 ≤ u := mul_nonneg (add_nonneg (limitingCenter_pos k hk).le hd.le) (Nat.cast_nonneg _)
  have hhigh : ⌊u⌋₊ + 1 ∈ A := by
    apply ((h t hp hp' _).2 _).le
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hmin : satProbability n k (sInf A) t ≤ 1/2 := Nat.sInf_mem ⟨_, hhigh⟩
  have hlo : (limitingCenter k - ε/2) * n < (↑(sInf A : ℕ) : ℝ) := by
    by_contra! hle
    linarith [(h t hp hp' (sInf A)).1 hle]
  have hhi : (↑(sInf A : ℕ) : ℝ) ≤ u + 1 := by
    have he : sInf A ≤ ⌊u⌋₊ + 1 := Nat.sInf_le hhigh
    exact le_trans (by exact_mod_cast he : (↑(sInf A : ℕ) : ℝ) ≤ (⌊u⌋₊ : ℝ) + 1)
      (by linarith [Nat.floor_le hu])
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  have hgap := (div_lt_iff₀ hd).mp hn
  change |(↑(sInf A : ℕ) : ℝ) / n - limitingCenter k| < ε
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hnpos, div_lt_iff₀ hnpos]
  unfold u at hhi
  constructor <;> nlinarith

theorem median_limit {t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun n => medianDensity n k t) atTop (𝓝 (limitingCenter k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_median hk hε] with n hn
  rw [Real.dist_eq]
  exact hn t ht ht'

end
end Polarized

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_06615.main := by
  intro k p hk hp hp'
  simpa only [sub_self] using (Polarized.median_limit hk hp hp').sub
    (Polarized.median_limit hk (t := 1 / 2) (by norm_num) (by norm_num))

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
