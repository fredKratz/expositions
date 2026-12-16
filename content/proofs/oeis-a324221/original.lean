import OMAStatements.S_oeis_a324221
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

open OMA.S_oeis_a324221
variable {n : ℕ}

/-
Proof of the three formulas of OEIS A324221. The 120 relabelings of the five nodes act on all
2n-regular loopless multigraphs, connected or not. Exactly one class is disconnected (a double
edge of multiplicity 2n beside a triangle of multiplicity n), so Burnside's lemma counts
a(n) + 1. Fixed graphs are counted for every n for one permutation of each of the seven cycle
types. The class sum gives Mathar's formula by splitting n = 12k + r; Barker's recurrence and
generating function follow from it.
-/

/- Part 1: the model of all regular graphs, the action, Burnside, and the orbit count a(n) + 1. -/

namespace A324221P


/-- All `2n`-regular loopless multigraphs on `Fin 5`, connected or not. -/
structure RG (n : ℕ) where
  mult : Fin 5 → Fin 5 → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0
  regular : ∀ i, ∑ j, mult i j = 2 * n


theorem RG.ext' {G H : RG n} (h : G.mult = H.mult) : G = H := by
  obtain ⟨m1, s1, l1, r1⟩ := G
  obtain ⟨m2, s2, l2, r2⟩ := H
  have h' : m1 = m2 := h
  subst h'
  rfl

theorem RG.mult_le (G : RG n) (i j : Fin 5) : G.mult i j ≤ 2 * n := by
  rw [← G.regular i]
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (G.mult i k)) (Finset.mem_univ j)

instance instFiniteRG (n : ℕ) : Finite (RG n) := by
  refine Finite.of_injective (fun (G : RG n) (i j : Fin 5) =>
    (⟨G.mult i j, Nat.lt_succ_of_le (G.mult_le i j)⟩ : Fin (2 * n + 1))) ?_
  intro G H h
  apply RG.ext'
  funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

/-- The ten edge values of a graph, in the order 01 02 03 04 12 13 14 23 24 34. -/
def mk10 (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : ℕ) : Fin 5 → Fin 5 → ℕ :=
  ![![0, x01, x02, x03, x04], ![x01, 0, x12, x13, x14], ![x02, x12, 0, x23, x24],
    ![x03, x13, x23, 0, x34], ![x04, x14, x24, x34, 0]]

theorem mk10_symm (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : ℕ) (i j : Fin 5) :
    mk10 x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 i j =
      mk10 x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem mk10_loopless (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : ℕ) (i : Fin 5) :
    mk10 x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 i i = 0 := by
  fin_cases i <;> rfl

/-- A graph from its ten edge values and its five degree equations. -/
def mkRG (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : ℕ)
    (h0 : x01 + x02 + x03 + x04 = 2 * n) (h1 : x01 + x12 + x13 + x14 = 2 * n)
    (h2 : x02 + x12 + x23 + x24 = 2 * n) (h3 : x03 + x13 + x23 + x34 = 2 * n)
    (h4 : x04 + x14 + x24 + x34 = 2 * n) : RG n where
  mult := mk10 x01 x02 x03 x04 x12 x13 x14 x23 x24 x34
  symm := mk10_symm _ _ _ _ _ _ _ _ _ _
  loopless := mk10_loopless _ _ _ _ _ _ _ _ _ _
  regular := by
    intro i
    rw [Fin.sum_univ_five]
    fin_cases i
    · show 0 + x01 + x02 + x03 + x04 = 2 * n
      omega
    · show x01 + 0 + x12 + x13 + x14 = 2 * n
      omega
    · show x02 + x12 + 0 + x23 + x24 = 2 * n
      omega
    · show x03 + x13 + x23 + 0 + x34 = 2 * n
      omega
    · show x04 + x14 + x24 + x34 + 0 = 2 * n
      omega

/-- Every graph is given by its ten upper entries. -/
theorem RG.eq_mk10 (G : RG n) :
    G.mult = mk10 (G.mult 0 1) (G.mult 0 2) (G.mult 0 3) (G.mult 0 4) (G.mult 1 2)
      (G.mult 1 3) (G.mult 1 4) (G.mult 2 3) (G.mult 2 4) (G.mult 3 4) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact G.loopless _
    | exact G.symm _ _

/-- The five degree equations in the upper entries. -/
theorem RG.deg (G : RG n) :
    G.mult 0 1 + G.mult 0 2 + G.mult 0 3 + G.mult 0 4 = 2 * n ∧
    G.mult 0 1 + G.mult 1 2 + G.mult 1 3 + G.mult 1 4 = 2 * n ∧
    G.mult 0 2 + G.mult 1 2 + G.mult 2 3 + G.mult 2 4 = 2 * n ∧
    G.mult 0 3 + G.mult 1 3 + G.mult 2 3 + G.mult 3 4 = 2 * n ∧
    G.mult 0 4 + G.mult 1 4 + G.mult 2 4 + G.mult 3 4 = 2 * n := by
  have r0 := G.regular 0
  have r1 := G.regular 1
  have r2 := G.regular 2
  have r3 := G.regular 3
  have r4 := G.regular 4
  simp only [Fin.sum_univ_five] at r0 r1 r2 r3 r4
  have l0 := G.loopless 0
  have l1 := G.loopless 1
  have l2 := G.loopless 2
  have l3 := G.loopless 3
  have l4 := G.loopless 4
  have s10 := G.symm 1 0
  have s20 := G.symm 2 0
  have s21 := G.symm 2 1
  have s30 := G.symm 3 0
  have s31 := G.symm 3 1
  have s32 := G.symm 3 2
  have s40 := G.symm 4 0
  have s41 := G.symm 4 1
  have s42 := G.symm 4 2
  have s43 := G.symm 4 3
  omega

/-- The symmetric group acts on labeled graphs by relabeling the nodes. -/
instance instMulActionRG (n : ℕ) : MulAction (Equiv.Perm (Fin 5)) (RG n) where
  smul σ G :=
    { mult := fun i j => G.mult (σ⁻¹ i) (σ⁻¹ j)
      symm := fun i j => G.symm _ _
      loopless := fun i => G.loopless _
      regular := fun i =>
        (Equiv.sum_comp σ⁻¹ (fun j => G.mult (σ⁻¹ i) j)).trans (G.regular _) }
  one_smul G := RG.ext' rfl
  mul_smul σ τ G := RG.ext' rfl

theorem pinv_apply (σ : Equiv.Perm (Fin 5)) (x : Fin 5) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem papply_inv (σ : Equiv.Perm (Fin 5)) (x : Fin 5) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

@[simp] theorem smul_mult (σ : Equiv.Perm (Fin 5)) (G : RG n) (i j : Fin 5) :
    (σ • G).mult i j = G.mult (σ⁻¹ i) (σ⁻¹ j) := rfl

/-- Burnside's lemma for this action, with `Nat.card`. -/
theorem burnside (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 5), Nat.card (MulAction.fixedBy (RG n) σ) =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 5)) (RG n)) * 120 := by
  classical
  letI : Fintype (RG n) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 5)) (RG n)) :=
    Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin 5)) (RG n)
  simp only [← Nat.card_eq_fintype_card] at h
  rw [h, Nat.card_perm, Nat.card_fin]
  rfl

/-! Connectivity. -/

/-- Connectivity of a graph, as in the statement. -/
def IsConn (G : RG n) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < G.mult a b) i j

theorem adj_symm (G : RG n) {a b : Fin 5} (h : 0 < G.mult a b) : 0 < G.mult b a := by
  rw [G.symm]
  exact h

theorem rtg_symm (G : RG n) {i j : Fin 5}
    (h : Relation.ReflTransGen (fun a b => 0 < G.mult a b) i j) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm G hbc) ih

theorem isConn_smul {G : RG n} (h : IsConn G) (σ : Equiv.Perm (Fin 5)) : IsConn (σ • G) := by
  have key : ∀ x y, Relation.ReflTransGen (fun a b => 0 < G.mult a b) x y →
      Relation.ReflTransGen (fun a b => 0 < (σ • G).mult a b) (σ x) (σ y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      show 0 < (σ • G).mult (σ b) (σ c)
      rw [smul_mult, pinv_apply, pinv_apply]
      exact hbc
  intro i j
  have := key (σ⁻¹ i) (σ⁻¹ j) (h _ _)
  rwa [papply_inv, papply_inv] at this

theorem isConn_smul_iff (G : RG n) (σ : Equiv.Perm (Fin 5)) : IsConn (σ • G) ↔ IsConn G := by
  constructor
  · intro h
    have := isConn_smul h σ⁻¹
    rwa [inv_smul_smul] at this
  · intro h
    exact isConn_smul h σ

theorem two_step (G : RG n) {w i : Fin 5} (h1 : 0 < G.mult 0 w) (h2 : 0 < G.mult i w) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 i :=
  (Relation.ReflTransGen.single (r := fun a b => 0 < G.mult a b) h1).tail (adj_symm G h2)

theorem no_common {n a b c d e f : ℕ} (hab : a + b + c = 2 * n) (hde : d + e + f = 2 * n)
    (la : a < 2 * n) (lb : b < 2 * n) (lc : c < 2 * n) (ld : d < 2 * n) (le : e < 2 * n)
    (lf : f < 2 * n) (h1 : ¬ (0 < a ∧ 0 < d)) (h2 : ¬ (0 < b ∧ 0 < e))
    (h3 : ¬ (0 < c ∧ 0 < f)) : False := by
  omega

theorem reach1 (G : RG n) (hlt : ∀ a b : Fin 5, a ≠ b → G.mult a b < 2 * n) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 1 := by
  obtain ⟨d0, d1, -, -, -⟩ := G.deg
  by_cases h : 0 < G.mult 0 1
  · exact Relation.ReflTransGen.single (r := fun a b => 0 < G.mult a b) h
  by_cases h2 : 0 < G.mult 0 2 ∧ 0 < G.mult 1 2
  · exact two_step G h2.1 h2.2
  by_cases h3 : 0 < G.mult 0 3 ∧ 0 < G.mult 1 3
  · exact two_step G h3.1 h3.2
  by_cases h4 : 0 < G.mult 0 4 ∧ 0 < G.mult 1 4
  · exact two_step G h4.1 h4.2
  exfalso
  have hab : G.mult 0 2 + G.mult 0 3 + G.mult 0 4 = 2 * n := by clear h2 h3 h4; omega
  have hde : G.mult 1 2 + G.mult 1 3 + G.mult 1 4 = 2 * n := by clear h2 h3 h4; omega
  exact no_common hab hde (hlt 0 2 (by decide)) (hlt 0 3 (by decide)) (hlt 0 4 (by decide))
    (hlt 1 2 (by decide)) (hlt 1 3 (by decide)) (hlt 1 4 (by decide)) h2 h3 h4

theorem reach2 (G : RG n) (hlt : ∀ a b : Fin 5, a ≠ b → G.mult a b < 2 * n) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 2 := by
  obtain ⟨d0, -, d2, -, -⟩ := G.deg
  have s21 := G.symm 2 1
  by_cases h : 0 < G.mult 0 2
  · exact Relation.ReflTransGen.single (r := fun a b => 0 < G.mult a b) h
  by_cases h1 : 0 < G.mult 0 1 ∧ 0 < G.mult 2 1
  · exact two_step G h1.1 h1.2
  by_cases h3 : 0 < G.mult 0 3 ∧ 0 < G.mult 2 3
  · exact two_step G h3.1 h3.2
  by_cases h4 : 0 < G.mult 0 4 ∧ 0 < G.mult 2 4
  · exact two_step G h4.1 h4.2
  exfalso
  have hab : G.mult 0 1 + G.mult 0 3 + G.mult 0 4 = 2 * n := by clear h1 h3 h4; omega
  have hde : G.mult 2 1 + G.mult 2 3 + G.mult 2 4 = 2 * n := by clear h1 h3 h4; omega
  exact no_common hab hde (hlt 0 1 (by decide)) (hlt 0 3 (by decide)) (hlt 0 4 (by decide))
    (hlt 2 1 (by decide)) (hlt 2 3 (by decide)) (hlt 2 4 (by decide)) h1 h3 h4

theorem reach3 (G : RG n) (hlt : ∀ a b : Fin 5, a ≠ b → G.mult a b < 2 * n) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 3 := by
  obtain ⟨d0, -, -, d3, -⟩ := G.deg
  have s31 := G.symm 3 1
  have s32 := G.symm 3 2
  by_cases h : 0 < G.mult 0 3
  · exact Relation.ReflTransGen.single (r := fun a b => 0 < G.mult a b) h
  by_cases h1 : 0 < G.mult 0 1 ∧ 0 < G.mult 3 1
  · exact two_step G h1.1 h1.2
  by_cases h2 : 0 < G.mult 0 2 ∧ 0 < G.mult 3 2
  · exact two_step G h2.1 h2.2
  by_cases h4 : 0 < G.mult 0 4 ∧ 0 < G.mult 3 4
  · exact two_step G h4.1 h4.2
  exfalso
  have hab : G.mult 0 1 + G.mult 0 2 + G.mult 0 4 = 2 * n := by clear h1 h2 h4; omega
  have hde : G.mult 3 1 + G.mult 3 2 + G.mult 3 4 = 2 * n := by clear h1 h2 h4; omega
  exact no_common hab hde (hlt 0 1 (by decide)) (hlt 0 2 (by decide)) (hlt 0 4 (by decide))
    (hlt 3 1 (by decide)) (hlt 3 2 (by decide)) (hlt 3 4 (by decide)) h1 h2 h4

theorem reach4 (G : RG n) (hlt : ∀ a b : Fin 5, a ≠ b → G.mult a b < 2 * n) :
    Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 4 := by
  obtain ⟨d0, -, -, -, d4⟩ := G.deg
  have s41 := G.symm 4 1
  have s42 := G.symm 4 2
  have s43 := G.symm 4 3
  by_cases h : 0 < G.mult 0 4
  · exact Relation.ReflTransGen.single (r := fun a b => 0 < G.mult a b) h
  by_cases h1 : 0 < G.mult 0 1 ∧ 0 < G.mult 4 1
  · exact two_step G h1.1 h1.2
  by_cases h2 : 0 < G.mult 0 2 ∧ 0 < G.mult 4 2
  · exact two_step G h2.1 h2.2
  by_cases h3 : 0 < G.mult 0 3 ∧ 0 < G.mult 4 3
  · exact two_step G h3.1 h3.2
  exfalso
  have hab : G.mult 0 1 + G.mult 0 2 + G.mult 0 3 = 2 * n := by clear h1 h2 h3; omega
  have hde : G.mult 4 1 + G.mult 4 2 + G.mult 4 3 = 2 * n := by clear h1 h2 h3; omega
  exact no_common hab hde (hlt 0 1 (by decide)) (hlt 0 2 (by decide)) (hlt 0 3 (by decide))
    (hlt 4 1 (by decide)) (hlt 4 2 (by decide)) (hlt 4 3 (by decide)) h1 h2 h3

/-- If no edge carries the whole degree, the graph is connected: two nodes that are not
adjacent have a common neighbour. -/
theorem conn_of_lt (G : RG n) (hlt : ∀ a b : Fin 5, a ≠ b → G.mult a b < 2 * n) :
    IsConn G := by
  have reach : ∀ i, Relation.ReflTransGen (fun a b => 0 < G.mult a b) 0 i := by
    intro i
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact reach1 G hlt
    · exact reach2 G hlt
    · exact reach3 G hlt
    · exact reach4 G hlt
  intro i j
  exact (rtg_symm G (reach i)).trans (reach j)

theorem exists_full_edge (G : RG n) (h : ¬ IsConn G) :
    ∃ a b : Fin 5, a ≠ b ∧ G.mult a b = 2 * n := by
  by_contra hne
  push_neg at hne
  exact h (conn_of_lt G (fun a b hab => lt_of_le_of_ne (G.mult_le a b) (hne a b hab)))

theorem exists_perm_pair {a b : Fin 5} (h : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 := by
  have hb : Equiv.swap a 0 b ≠ 0 := by
    intro h'
    apply h
    have : Equiv.swap a 0 b = Equiv.swap a 0 a := by rw [h', Equiv.swap_apply_left]
    exact ((Equiv.swap a 0).injective this).symm
  refine ⟨Equiv.swap (Equiv.swap a 0 b) 1 * Equiv.swap a 0, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (by decide)
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The disconnected graph: a double edge of multiplicity `2n` on `{0,1}` and a triangle of
multiplicity `n` on `{2,3,4}`. -/
def D (n : ℕ) : RG n :=
  mkRG (2 * n) 0 0 0 0 0 0 n n n (by omega) (by omega) (by omega) (by omega) (by omega)

theorem eq_D (H : RG n) (h : H.mult 0 1 = 2 * n) : H = D n := by
  apply RG.ext'
  obtain ⟨d0, d1, d2, d3, d4⟩ := H.deg
  have e02 : H.mult 0 2 = 0 := by omega
  have e03 : H.mult 0 3 = 0 := by omega
  have e04 : H.mult 0 4 = 0 := by omega
  have e12 : H.mult 1 2 = 0 := by omega
  have e13 : H.mult 1 3 = 0 := by omega
  have e14 : H.mult 1 4 = 0 := by omega
  have e23 : H.mult 2 3 = n := by omega
  have e24 : H.mult 2 4 = n := by omega
  have e34 : H.mult 3 4 = n := by omega
  show H.mult = mk10 (2 * n) 0 0 0 0 0 0 n n n
  rw [H.eq_mk10, h, e02, e03, e04, e12, e13, e14, e23, e24, e34]

theorem D_not_conn (n : ℕ) : ¬ IsConn (D n) := by
  intro hc
  have key : ∀ k, Relation.ReflTransGen (fun a b => 0 < (D n).mult a b) 0 k → k.val < 2 := by
    intro k hk
    induction hk with
    | refl => decide
    | @tail b c _ hbc ih =>
      have hbc' : 0 < mk10 (2 * n) 0 0 0 0 0 0 n n n b c := hbc
      fin_cases b <;> fin_cases c <;>
        first
        | simp [mk10] at ih hbc' ⊢
        | simp_all [mk10]
        | omega
  have h2 := key 2 (hc 0 2)
  exact absurd h2 (by decide)

theorem orbit_D (G : RG n) (h : ¬ IsConn G) : ∃ σ : Equiv.Perm (Fin 5), σ • D n = G := by
  obtain ⟨a, b, hab, hfull⟩ := exists_full_edge G h
  obtain ⟨σ, ha, hb⟩ := exists_perm_pair hab
  have hD : σ • G = D n := by
    apply eq_D
    rw [smul_mult]
    have ha' : σ⁻¹ 0 = a := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact ha.symm
    have hb' : σ⁻¹ 1 = b := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact hb.symm
    rw [ha', hb', hfull]
  refine ⟨σ⁻¹, ?_⟩
  rw [← hD, inv_smul_smul]

/-! The orbit space and the connected classes. -/

/-- The orbit space of all regular graphs. -/
abbrev Orb (n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin 5)) (RG n)

/-- The class of a graph. -/
def omk (G : RG n) : Orb n := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 5)) (RG n)) G

theorem omk_eq_iff (G H : RG n) : omk G = omk H ↔ ∃ σ : Equiv.Perm (Fin 5), σ • H = G := by
  constructor
  · intro h
    have h' : G ∈ MulAction.orbit (Equiv.Perm (Fin 5)) H := Quotient.exact h
    exact MulAction.mem_orbit_iff.mp h'
  · intro h
    exact Quotient.sound (MulAction.mem_orbit_iff.mpr h)

def toRG (G : Graph5 n) : RG n := ⟨G.mult, G.symm, G.loopless, G.regular⟩

/-- Connectivity on the orbit space. -/
def connQ : Orb n → Prop :=
  Quotient.lift (fun G : RG n => IsConn G) (by
    intro G H hGH
    have h' : G ∈ MulAction.orbit (Equiv.Perm (Fin 5)) H := hGH
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp h'
    subst hσ
    exact propext (isConn_smul_iff H σ))

/-- The map from isomorphism classes of connected graphs to connected orbits. -/
def toConnQ : Quot (@Iso n) → {ω : Orb n // connQ ω} :=
  Quot.lift (fun G => ⟨omk (toRG G), G.connected⟩) (by
    intro G H hGH
    obtain ⟨σ, hσ⟩ := hGH
    apply Subtype.ext
    show omk (toRG G) = omk (toRG H)
    rw [omk_eq_iff]
    refine ⟨σ⁻¹, ?_⟩
    apply RG.ext'
    funext i j
    rw [smul_mult, inv_inv]
    exact (hσ i j).symm)

theorem toConnQ_bijective : Function.Bijective (@toConnQ n) := by
  constructor
  · intro q1 q2 h
    obtain ⟨G, rfl⟩ := Quot.exists_rep q1
    obtain ⟨H, rfl⟩ := Quot.exists_rep q2
    have h' : omk (toRG G) = omk (toRG H) := congrArg Subtype.val h
    rw [omk_eq_iff] at h'
    obtain ⟨σ, hσ⟩ := h'
    apply Quot.sound
    refine ⟨σ⁻¹, fun i j => ?_⟩
    have := congrArg (fun K : RG n => K.mult i j) hσ
    simp only [smul_mult] at this
    exact this.symm
  · intro ⟨ω, hω⟩
    obtain ⟨G, rfl⟩ := Quotient.exists_rep ω
    refine ⟨Quot.mk _ ⟨G.mult, G.symm, G.loopless, G.regular, hω⟩, ?_⟩
    rfl

theorem card_conn_part (n : ℕ) : Nat.card {ω : Orb n // connQ ω} = a324221 n :=
  (Nat.card_eq_of_bijective _ toConnQ_bijective).symm

theorem card_disc_part (n : ℕ) : Nat.card {ω : Orb n // ¬ connQ ω} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨omk (D n), D_not_conn n⟩⟩⟩
  intro x y
  obtain ⟨ω1, h1⟩ := x
  obtain ⟨ω2, h2⟩ := y
  apply Subtype.ext
  obtain ⟨G1, rfl⟩ := Quotient.exists_rep ω1
  obtain ⟨G2, rfl⟩ := Quotient.exists_rep ω2
  have e1 : omk G1 = omk (D n) := (omk_eq_iff _ _).mpr (orbit_D G1 h1)
  have e2 : omk G2 = omk (D n) := (omk_eq_iff _ _).mpr (orbit_D G2 h2)
  exact e1.trans e2.symm

theorem card_orb (n : ℕ) : Nat.card (Orb n) = a324221 n + 1 := by
  classical
  have hsplit : Nat.card (Orb n) =
      Nat.card {ω : Orb n // connQ ω} + Nat.card {ω : Orb n // ¬ connQ ω} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun ω => connQ ω)).symm
  rw [hsplit, card_conn_part, card_disc_part]

end A324221P

/- Part 2: fixed counts are class functions; grouping the 120 permutations by cycle type. -/

namespace A324221P



/-- The number of labeled graphs fixed by a permutation. -/
noncomputable def F (n : ℕ) (σ : Equiv.Perm (Fin 5)) : ℕ := Nat.card (MulAction.fixedBy (RG n) σ)

theorem F_conj (n : ℕ) (σ τ : Equiv.Perm (Fin 5)) : F n (τ * σ * τ⁻¹) = F n σ := by
  unfold F
  apply Nat.card_congr
  exact
    { toFun := fun G => ⟨τ⁻¹ • G.1, by
        have hG : (τ * σ * τ⁻¹) • G.1 = G.1 := G.2
        show σ • τ⁻¹ • G.1 = τ⁻¹ • G.1
        calc σ • τ⁻¹ • G.1 = τ⁻¹ • ((τ * σ * τ⁻¹) • G.1) := by
              rw [mul_smul, mul_smul, inv_smul_smul]
          _ = τ⁻¹ • G.1 := by rw [hG]⟩
      invFun := fun G => ⟨τ • G.1, by
        have hG : σ • G.1 = G.1 := G.2
        show (τ * σ * τ⁻¹) • τ • G.1 = τ • G.1
        rw [mul_smul, mul_smul, inv_smul_smul, hG]⟩
      left_inv := fun G => Subtype.ext (smul_inv_smul τ G.1)
      right_inv := fun G => Subtype.ext (inv_smul_smul τ G.1) }

theorem F_of_cycleType {σ ρ : Equiv.Perm (Fin 5)} (h : σ.cycleType = ρ.cycleType) :
    F n σ = F n ρ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)
  rw [← hc, F_conj]

/-- The cycle types of permutations of five points. -/
theorem multiset_cases (m : Multiset ℕ) (h2 : ∀ k ∈ m, 2 ≤ k) (hs : m.sum ≤ 5) :
    m = 0 ∨ m = {2} ∨ m = {2, 2} ∨ m = {3} ∨ m = {3, 2} ∨ m = {4} ∨ m = {5} := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs' : a + s.sum ≤ 5 := by simpa using hs
    have h2' : ∀ k ∈ s, 2 ≤ k := fun k hk => h2 k (Multiset.mem_cons_of_mem hk)
    rcases ih h2' (by omega) with h | h | h | h | h | h | h <;> subst h
    · have ha5 : a ≤ 5 := by simpa using hs'
      interval_cases a <;> decide
    · have ha3 : a ≤ 3 := by
        have : a + 2 ≤ 5 := by simpa using hs'
        omega
      interval_cases a <;> decide
    · have : a + 4 ≤ 5 := by simpa using hs'
      exfalso
      omega
    · have ha2 : a ≤ 2 := by
        have : a + 3 ≤ 5 := by simpa using hs'
        omega
      interval_cases a
      decide
    · have : a + 5 ≤ 5 := by simpa using hs'
      exfalso
      omega
    · have : a + 4 ≤ 5 := by simpa using hs'
      exfalso
      omega
    · have : a + 5 ≤ 5 := by simpa using hs'
      exfalso
      omega

theorem cycleType_cases (σ : Equiv.Perm (Fin 5)) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
      σ.cycleType = {3, 2} ∨ σ.cycleType = {4} ∨ σ.cycleType = {5} := by
  have hs : σ.cycleType.sum ≤ 5 := by
    have := σ.sum_cycleType_le
    simpa using this
  exact multiset_cases _ (fun k hk => Equiv.Perm.two_le_of_mem_cycleType hk) hs

/-! Representatives of the seven classes. -/

def r2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
def r3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
def r4 : Equiv.Perm (Fin 5) := Fin.cycleRange 2
def r5 : Equiv.Perm (Fin 5) := Fin.cycleRange 2 * Equiv.swap 3 4
def r6 : Equiv.Perm (Fin 5) := Fin.cycleRange 3
def r7 : Equiv.Perm (Fin 5) := Fin.cycleRange 4

theorem ct1 : (1 : Equiv.Perm (Fin 5)).cycleType = 0 := Equiv.Perm.cycleType_one

theorem ct2 : r2.cycleType = {2} := Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩

theorem ct3 : r3.cycleType = {2, 2} := Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

theorem ct4 : r4.cycleType = {3} := by
  rw [r4, Fin.cycleType_cycleRange (i := (2 : Fin 5)) (by decide)]
  rfl

theorem ct6 : r6.cycleType = {4} := by
  rw [r6, Fin.cycleType_cycleRange (i := (3 : Fin 5)) (by decide)]
  rfl

theorem ct7 : r7.cycleType = {5} := by
  rw [r7, Fin.cycleType_cycleRange (i := (4 : Fin 5)) (by decide)]
  rfl

theorem disj5 : Equiv.Perm.Disjoint (Fin.cycleRange (2 : Fin 5)) (Equiv.swap 3 4) := by
  intro x
  fin_cases x <;> decide

theorem ct5 : r5.cycleType = {3, 2} := by
  rw [r5, disj5.cycleType_mul, Fin.cycleType_cycleRange (i := (2 : Fin 5)) (by decide),
    (Equiv.Perm.isSwap_iff_cycleType (σ := Equiv.swap (3 : Fin 5) 4)).mp ⟨3, 4, by decide, rfl⟩]
  first
  | rfl
  | decide

/-- A numerical key that separates the seven cycle types. -/
def key (m : Multiset ℕ) : ℕ := 3 * m.sum + Multiset.card m

/-- The value of the class function on a cycle type. -/
noncomputable def Phi (n : ℕ) (m : Multiset ℕ) : ℕ :=
  if key m = 0 then F n 1 else if key m = 7 then F n r2 else if key m = 14 then F n r3
  else if key m = 10 then F n r4 else if key m = 17 then F n r5 else if key m = 13 then F n r6
  else F n r7

theorem Phi0 : Phi n 0 = F n 1 := by simp [Phi, key]
theorem Phi2 : Phi n {2} = F n r2 := by simp [Phi, key]
theorem Phi22 : Phi n {2, 2} = F n r3 := by simp [Phi, key]
theorem Phi3 : Phi n {3} = F n r4 := by simp [Phi, key]
theorem Phi32 : Phi n {3, 2} = F n r5 := by simp [Phi, key]
theorem Phi4 : Phi n {4} = F n r6 := by simp [Phi, key]
theorem Phi5 : Phi n {5} = F n r7 := by simp [Phi, key]

theorem F_eq_Phi (σ : Equiv.Perm (Fin 5)) : F n σ = Phi n σ.cycleType := by
  rcases cycleType_cases σ with h | h | h | h | h | h | h
  · rw [h, F_of_cycleType (h.trans ct1.symm), Phi0]
  · rw [h, F_of_cycleType (h.trans ct2.symm), Phi2]
  · rw [h, F_of_cycleType (h.trans ct3.symm), Phi22]
  · rw [h, F_of_cycleType (h.trans ct4.symm), Phi3]
  · rw [h, F_of_cycleType (h.trans ct5.symm), Phi32]
  · rw [h, F_of_cycleType (h.trans ct6.symm), Phi4]
  · rw [h, F_of_cycleType (h.trans ct7.symm), Phi5]

/-- The seven cycle types. -/
def Types : Finset (Multiset ℕ) := {0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}}

theorem cycleType_mem (σ : Equiv.Perm (Fin 5)) : σ.cycleType ∈ Types := by
  rcases cycleType_cases σ with h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem sum_Types (f : Multiset ℕ → ℕ) :
    ∑ m ∈ Types, f m = f 0 + f {2} + f {2, 2} + f {3} + f {3, 2} + f {4} + f {5} := by
  rw [Types, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals decide

theorem classCard (m : Multiset ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = m).card =
      if m.sum ≤ 5 ∧ ∀ a ∈ m, 2 ≤ a then
        Nat.factorial 5 / (Nat.factorial (5 - m.sum) * m.prod *
          (∏ k ∈ m.toFinset, Nat.factorial (m.count k)))
      else 0 := by
  have := Equiv.Perm.card_of_cycleType (α := Fin 5) m
  rw [Fintype.card_fin] at this
  exact this

theorem classCard0 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = 0).card = 1 := by
  rw [classCard]; decide
theorem classCard2 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {2}).card = 10 := by
  rw [classCard]; decide
theorem classCard22 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {2, 2}).card = 15 := by
  rw [classCard]; decide
theorem classCard3 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {3}).card = 20 := by
  rw [classCard]; decide
theorem classCard32 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {3, 2}).card = 20 := by
  rw [classCard]; decide
theorem classCard4 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {4}).card = 30 := by
  rw [classCard]; decide
theorem classCard5 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = {5}).card = 24 := by
  rw [classCard]; decide

theorem sum_F (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 5), F n σ =
      F n 1 + 10 * F n r2 + 15 * F n r3 + 20 * F n r4 + 20 * F n r5 + 30 * F n r6 +
        24 * F n r7 := by
  have h1 : ∑ σ : Equiv.Perm (Fin 5), F n σ = ∑ σ : Equiv.Perm (Fin 5), Phi n σ.cycleType :=
    Finset.sum_congr rfl (fun σ _ => F_eq_Phi σ)
  have h2 : ∑ m ∈ Types, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      σ.cycleType = m), Phi n σ.cycleType = ∑ σ : Equiv.Perm (Fin 5), Phi n σ.cycleType :=
    Finset.sum_fiberwise_of_maps_to (fun σ _ => cycleType_mem σ) _
  have h3 : ∀ m ∈ Types, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      σ.cycleType = m), Phi n σ.cycleType =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = m).card * Phi n m := by
    intro m _
    have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ.cycleType = m),
        Phi n σ.cycleType = Phi n m := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  rw [h1, ← h2, Finset.sum_congr rfl h3, sum_Types, classCard0, classCard2, classCard22,
    classCard3, classCard32, classCard4, classCard5, Phi0, Phi2, Phi22, Phi3, Phi32, Phi4, Phi5]
  ring

end A324221P

/- Part 3: counting tools, the fixed-point test, and the four small classes. -/

namespace A324221P



/-! Counting tools. -/

theorem card_le (K : ℕ) : Nat.card {x : ℕ // x ≤ K} = K + 1 := by
  have e : {x : ℕ // x ≤ K} ≃ Fin (K + 1) :=
    { toFun := fun x => ⟨x.1, Nat.lt_succ_of_le x.2⟩
      invFun := fun x => ⟨x.1, Nat.le_of_lt_succ x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

theorem finite_bdd (P : ℕ → Prop) (K : ℕ) (h : ∀ b, P b → b ≤ K) : Finite {b : ℕ // P b} :=
  Finite.of_injective
    (fun b : {b : ℕ // P b} => (⟨b.1, Nat.lt_succ_of_le (h b.1 b.2)⟩ : Fin (K + 1)))
    (fun a b hab => Subtype.ext (congrArg Fin.val hab))

theorem finite_bdd2 (P : ℕ × ℕ → Prop) (K : ℕ) (h : ∀ q, P q → q.1 ≤ K ∧ q.2 ≤ K) :
    Finite {q : ℕ × ℕ // P q} :=
  Finite.of_injective
    (fun q : {q : ℕ × ℕ // P q} =>
      ((⟨q.1.1, Nat.lt_succ_of_le (h q.1 q.2).1⟩ : Fin (K + 1)),
        (⟨q.1.2, Nat.lt_succ_of_le (h q.1 q.2).2⟩ : Fin (K + 1))))
    (fun a b hab => by
      have h1 := congrArg (fun z => (Prod.fst z).val) hab
      have h2 := congrArg (fun z => (Prod.snd z).val) hab
      exact Subtype.ext (Prod.ext h1 h2))

theorem finite_bdd4 (P : (ℕ × ℕ) × (ℕ × ℕ) → Prop) (K : ℕ)
    (h : ∀ q, P q → q.1.1 ≤ K ∧ q.1.2 ≤ K ∧ q.2.1 ≤ K ∧ q.2.2 ≤ K) :
    Finite {q : (ℕ × ℕ) × (ℕ × ℕ) // P q} :=
  Finite.of_injective
    (fun q : {q : (ℕ × ℕ) × (ℕ × ℕ) // P q} =>
      ((⟨q.1.1.1, Nat.lt_succ_of_le (h q.1 q.2).1⟩ : Fin (K + 1)),
        (⟨q.1.1.2, Nat.lt_succ_of_le (h q.1 q.2).2.1⟩ : Fin (K + 1)),
        (⟨q.1.2.1, Nat.lt_succ_of_le (h q.1 q.2).2.2.1⟩ : Fin (K + 1)),
        (⟨q.1.2.2, Nat.lt_succ_of_le (h q.1 q.2).2.2.2⟩ : Fin (K + 1))))
    (fun a b hab => by
      have h1 := congrArg (fun z => z.1.val) hab
      have h2 := congrArg (fun z => z.2.1.val) hab
      have h3 := congrArg (fun z => z.2.2.1.val) hab
      have h4 := congrArg (fun z => z.2.2.2.val) hab
      exact Subtype.ext (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)))

/-- Counting pairs by their first coordinate. -/
theorem card_fiber {β : Type} (P : ℕ → β → Prop) (N : ℕ) (hN : ∀ x b, P x b → x < N)
    (hfin : ∀ x, Finite {b // P x b}) :
    Nat.card {p : ℕ × β // P p.1 p.2} = ∑ x ∈ Finset.range N, Nat.card {b // P x b} := by
  have e : {p : ℕ × β // P p.1 p.2} ≃ Σ x : Fin N, {b // P x.1 b} :=
    { toFun := fun p => ⟨⟨p.1.1, hN _ _ p.2⟩, ⟨p.1.2, p.2⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  haveI : ∀ x : Fin N, Finite {b // P x.1 b} := fun x => hfin x.1
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun x => Nat.card {b // P x b}) N

theorem card_add_le (x m : ℕ) (h : x ≤ m) : Nat.card {b : ℕ // x + b ≤ m} = m - x + 1 := by
  rw [← card_le (m - x)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => by omega))

/-- The number of pairs with sum at most `m`. -/
def PairLe (m : ℕ) (x b : ℕ) : Prop := x + b ≤ m

theorem card_pairs_le (m : ℕ) :
    (Nat.card {q : ℕ × ℕ // PairLe m q.1 q.2} : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  rw [card_fiber (PairLe m) (m + 1) (fun x b h => by unfold PairLe at h; omega)
    (fun x => finite_bdd _ m (fun b h => by unfold PairLe at h; omega))]
  have hx : ∀ x ∈ Finset.range (m + 1),
      ((Nat.card {b // PairLe m x b} : ℕ) : ℚ) = (m : ℚ) - x + 1 := by
    intro x hx
    have hxm : x ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have : Nat.card {b // PairLe m x b} = m - x + 1 := card_add_le x m hxm
    rw [this]
    push_cast [hxm]
    ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hx]
  have key : ∀ K : ℕ, ∑ x ∈ Finset.range K, ((m : ℚ) - x + 1) =
      (K : ℚ) * (m + 1) - (K : ℚ) * ((K : ℚ) - 1) / 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [key]
  push_cast
  ring

/-! The fixed-point test. -/

theorem mem_fixedBy_iff (ρ : Equiv.Perm (Fin 5)) (G : RG n) :
    G ∈ MulAction.fixedBy (RG n) ρ ↔ ∀ i j, G.mult (ρ i) (ρ j) = G.mult i j := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h i j
    have := congrArg (fun H : RG n => H.mult (ρ i) (ρ j)) h
    simp only [smul_mult, pinv_apply] at this
    exact this.symm
  · intro h
    apply RG.ext'
    funext i j
    rw [smul_mult]
    have := h (ρ⁻¹ i) (ρ⁻¹ j)
    rw [papply_inv, papply_inv] at this
    exact this.symm

theorem RG.lower (G : RG n) :
    G.mult 1 0 = G.mult 0 1 ∧ G.mult 2 0 = G.mult 0 2 ∧ G.mult 2 1 = G.mult 1 2 ∧
    G.mult 3 0 = G.mult 0 3 ∧ G.mult 3 1 = G.mult 1 3 ∧ G.mult 3 2 = G.mult 2 3 ∧
    G.mult 4 0 = G.mult 0 4 ∧ G.mult 4 1 = G.mult 1 4 ∧ G.mult 4 2 = G.mult 2 4 ∧
    G.mult 4 3 = G.mult 3 4 :=
  ⟨G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _,
    G.symm _ _, G.symm _ _, G.symm _ _⟩

/-! Values of the representatives. -/

theorem r2_eq : (⇑r2 : Fin 5 → Fin 5) = ![1, 0, 2, 3, 4] := by
  funext x
  fin_cases x <;> first | rfl | decide

theorem r3_eq : (⇑r3 : Fin 5 → Fin 5) = ![1, 0, 3, 2, 4] := by
  funext x
  fin_cases x <;> first | rfl | decide

theorem r4_eq : (⇑r4 : Fin 5 → Fin 5) = ![1, 2, 0, 3, 4] := by
  funext x
  fin_cases x <;> decide

theorem r5_eq : (⇑r5 : Fin 5 → Fin 5) = ![1, 2, 0, 4, 3] := by
  funext x
  show Fin.cycleRange (2 : Fin 5) (Equiv.swap 3 4 x) = _
  fin_cases x <;> decide

theorem r6_eq : (⇑r6 : Fin 5 → Fin 5) = ![1, 2, 3, 0, 4] := by
  funext x
  fin_cases x <;> decide

theorem r7_eq : (⇑r7 : Fin 5 → Fin 5) = ![1, 2, 3, 4, 0] := by
  funext x
  fin_cases x <;> decide

/-! The 5-cycle: two edge values with sum `n`. -/

def fix7Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r7 ≃ {x : ℕ // x ≤ n} where
  toFun G := ⟨G.1.mult 0 1, by
    have hf := (mem_fixedBy_iff r7 G.1).mp G.2
    rw [r7_eq] at hf
    have f1 : G.1.mult 3 0 = G.1.mult 2 4 := hf 2 4
    have f2 : G.1.mult 2 4 = G.1.mult 1 3 := hf 1 3
    have f3 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f4 : G.1.mult 4 0 = G.1.mult 3 4 := hf 3 4
    have f5 : G.1.mult 3 4 = G.1.mult 2 3 := hf 2 3
    have f6 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f7 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have := G.1.lower
    have := G.1.deg
    omega⟩
  invFun x := ⟨mkRG x.1 (n - x.1) (n - x.1) x.1 x.1 (n - x.1) (n - x.1) x.1 (n - x.1) x.1
      (by have := x.2; omega) (by have := x.2; omega) (by have := x.2; omega)
      (by have := x.2; omega) (by have := x.2; omega), by
    rw [mem_fixedBy_iff, r7_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r7 G.1).mp G.2
    rw [r7_eq] at hf
    have f1 : G.1.mult 3 0 = G.1.mult 2 4 := hf 2 4
    have f2 : G.1.mult 2 4 = G.1.mult 1 3 := hf 1 3
    have f3 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f4 : G.1.mult 4 0 = G.1.mult 3 4 := hf 3 4
    have f5 : G.1.mult 3 4 = G.1.mult 2 3 := hf 2 3
    have f6 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f7 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f8 : G.1.mult 4 1 = G.1.mult 3 0 := hf 3 0
    have := G.1.lower
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv x := rfl

theorem F7 (n : ℕ) : F n r7 = n + 1 := by
  unfold F
  rw [Nat.card_congr (fix7Equiv n), card_le]

/-! The 4-cycle: the spokes carry `n/2`, so `n` is even, and one free value. -/

def fix6Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r6 ≃ {x : ℕ // n % 2 = 0 ∧ 4 * x ≤ 3 * n} where
  toFun G := ⟨G.1.mult 0 1, by
    have hf := (mem_fixedBy_iff r6 G.1).mp G.2
    rw [r6_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 3 0 = G.1.mult 2 3 := hf 2 3
    have f4 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f5 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f6 : G.1.mult 2 4 = G.1.mult 1 4 := hf 1 4
    have f7 : G.1.mult 3 4 = G.1.mult 2 4 := hf 2 4
    have := G.1.lower
    have := G.1.deg
    omega⟩
  invFun x := ⟨mkRG x.1 (2 * n - 2 * x.1 - n / 2) x.1 (n / 2) x.1 (2 * n - 2 * x.1 - n / 2)
      (n / 2) x.1 (n / 2) (n / 2)
      (by have := x.2; omega) (by have := x.2; omega) (by have := x.2; omega)
      (by have := x.2; omega) (by have := x.2; omega), by
    rw [mem_fixedBy_iff, r6_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r6 G.1).mp G.2
    rw [r6_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 3 0 = G.1.mult 2 3 := hf 2 3
    have f4 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f5 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f6 : G.1.mult 2 4 = G.1.mult 1 4 := hf 1 4
    have f7 : G.1.mult 3 4 = G.1.mult 2 4 := hf 2 4
    have := G.1.lower
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv x := rfl

theorem F6 (n : ℕ) : F n r6 = if n % 2 = 0 then 3 * n / 4 + 1 else 0 := by
  unfold F
  rw [Nat.card_congr (fix6Equiv n)]
  split_ifs with h
  · rw [← card_le (3 * n / 4)]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
      ⟨fun hx => by omega, fun hx => ⟨h, by omega⟩⟩))
  · haveI : IsEmpty {x : ℕ // n % 2 = 0 ∧ 4 * x ≤ 3 * n} := ⟨fun x => h x.2.1⟩
    exact Nat.card_of_isEmpty

/-! The 3-cycle (012): one free value. -/

def fix4Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r4 ≃ {x : ℕ // x ≤ 2 * n / 3} where
  toFun G := ⟨G.1.mult 0 3, by
    have hf := (mem_fixedBy_iff r4 G.1).mp G.2
    rw [r4_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 3 := hf 1 3
    have f5 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f6 : G.1.mult 2 4 = G.1.mult 1 4 := hf 1 4
    have := G.1.lower
    have := G.1.deg
    omega⟩
  invFun x := ⟨mkRG (n - x.1) (n - x.1) x.1 x.1 (n - x.1) x.1 x.1 x.1 x.1 (2 * n - 3 * x.1)
      (by have := x.2; omega) (by have := x.2; omega) (by have := x.2; omega)
      (by have := x.2; omega) (by have := x.2; omega), by
    rw [mem_fixedBy_iff, r4_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r4 G.1).mp G.2
    rw [r4_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 3 := hf 1 3
    have f5 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f6 : G.1.mult 2 4 = G.1.mult 1 4 := hf 1 4
    have := G.1.lower
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv x := rfl

theorem F4 (n : ℕ) : F n r4 = 2 * n / 3 + 1 := by
  unfold F
  rw [Nat.card_congr (fix4Equiv n), card_le]

/-! The product (012)(34): the same family of graphs. -/

def fix5Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r5 ≃ {x : ℕ // x ≤ 2 * n / 3} where
  toFun G := ⟨G.1.mult 0 3, by
    have hf := (mem_fixedBy_iff r5 G.1).mp G.2
    rw [r5_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 4 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 4 := hf 1 4
    have f5 : G.1.mult 0 4 = G.1.mult 2 3 := hf 2 3
    have f6 : G.1.mult 1 3 = G.1.mult 0 4 := hf 0 4
    have f7 : G.1.mult 2 4 = G.1.mult 1 3 := hf 1 3
    have := G.1.lower
    have := G.1.deg
    omega⟩
  invFun x := ⟨mkRG (n - x.1) (n - x.1) x.1 x.1 (n - x.1) x.1 x.1 x.1 x.1 (2 * n - 3 * x.1)
      (by have := x.2; omega) (by have := x.2; omega) (by have := x.2; omega)
      (by have := x.2; omega) (by have := x.2; omega), by
    rw [mem_fixedBy_iff, r5_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r5 G.1).mp G.2
    rw [r5_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 4 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 4 := hf 1 4
    have f5 : G.1.mult 0 4 = G.1.mult 2 3 := hf 2 3
    have f6 : G.1.mult 1 3 = G.1.mult 0 4 := hf 0 4
    have f7 : G.1.mult 2 4 = G.1.mult 1 3 := hf 1 3
    have := G.1.lower
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv x := rfl

theorem F5 (n : ℕ) : F n r5 = 2 * n / 3 + 1 := by
  unfold F
  rw [Nat.card_congr (fix5Equiv n), card_le]

end A324221P

/- Part 4: the double transposition (01)(23) and the transposition (01). -/

namespace A324221P



/-- The triangular number `(k+1)(k+2)/2`, as a rational. -/
def Tq (k : ℕ) : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2

/-- The same polynomial at a rational argument. -/
def Tr (t : ℚ) : ℚ := (t + 1) * (t + 2) / 2

theorem card_pairs_le' (m : ℕ) : (Nat.card {q : ℕ × ℕ // PairLe m q.1 q.2} : ℚ) = Tq m :=
  card_pairs_le m

/-! The double transposition. -/

/-- Fixed graphs of (01)(23): the spoke value `x`, and the values `c` on 02,13 and `d` on 03,12. -/
def P3 (n x : ℕ) (q : ℕ × ℕ) : Prop :=
  x ≤ n ∧ q.1 + q.2 + x ≤ 2 * n ∧ q.1 + q.2 + n ≤ 2 * n + x

def fix3Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r3 ≃ {p : ℕ × (ℕ × ℕ) // P3 n p.1 p.2} where
  toFun G := ⟨(G.1.mult 0 4, (G.1.mult 0 2, G.1.mult 0 3)), by
    have hf := (mem_fixedBy_iff r3 G.1).mp G.2
    rw [r3_eq] at hf
    have f1 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 2 = G.1.mult 0 3 := hf 0 3
    have f3 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f4 : G.1.mult 3 4 = G.1.mult 2 4 := hf 2 4
    have := G.1.deg
    show G.1.mult 0 4 ≤ n ∧ G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4 ≤ 2 * n ∧
      G.1.mult 0 2 + G.1.mult 0 3 + n ≤ 2 * n + G.1.mult 0 4
    omega⟩
  invFun p := ⟨mkRG (2 * n - p.1.1 - p.1.2.1 - p.1.2.2) p.1.2.1 p.1.2.2 p.1.1 p.1.2.2 p.1.2.1
      p.1.1 (2 * n - (n - p.1.1) - p.1.2.1 - p.1.2.2) (n - p.1.1) (n - p.1.1)
      (by have h := p.2; unfold P3 at h; omega) (by have h := p.2; unfold P3 at h; omega)
      (by have h := p.2; unfold P3 at h; omega) (by have h := p.2; unfold P3 at h; omega)
      (by have h := p.2; unfold P3 at h; omega), by
    rw [mem_fixedBy_iff, r3_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r3 G.1).mp G.2
    rw [r3_eq] at hf
    have f1 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 2 = G.1.mult 0 3 := hf 0 3
    have f3 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have f4 : G.1.mult 3 4 = G.1.mult 2 4 := hf 2 4
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv p := rfl

theorem min_mu (n x : ℕ) (hx : x ≤ n) (s : ℕ) :
    (s + x ≤ 2 * n ∧ s + n ≤ 2 * n + x) ↔ s ≤ n + min x (n - x) := by
  rw [Nat.min_def]
  split_ifs
  · constructor
    · intro h
      omega
    · intro h
      exact ⟨by omega, by omega⟩
  · constructor
    · intro h
      omega
    · intro h
      exact ⟨by omega, by omega⟩

/-- The sum `S(n, t)` of `Tq (t + min x (n - x))` over `x ≤ n`. -/
def Ssum (n t : ℕ) : ℚ := ∑ x ∈ Finset.range (n + 1), Tq (t + min x (n - x))

theorem card_fix3 (n : ℕ) : (F n r3 : ℚ) = Ssum n n := by
  unfold F
  rw [Nat.card_congr (fix3Equiv n)]
  rw [card_fiber (P3 n) (n + 1) (fun x q h => by unfold P3 at h; omega)
    (fun x => finite_bdd2 _ (2 * n) (fun q h => by unfold P3 at h; exact ⟨by omega, by omega⟩))]
  rw [Nat.cast_sum]
  unfold Ssum
  apply Finset.sum_congr rfl
  intro x hx
  have hxn : x ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
  have e : {q : ℕ × ℕ // P3 n x q} ≃ {q : ℕ × ℕ // PairLe (n + min x (n - x)) q.1 q.2} :=
    Equiv.subtypeEquivRight (fun q => by
      unfold P3 PairLe
      constructor
      · intro h
        exact (min_mu n x hxn (q.1 + q.2)).mp ⟨by omega, by omega⟩
      · intro h
        have := (min_mu n x hxn (q.1 + q.2)).mpr h
        exact ⟨hxn, by omega, by omega⟩)
  rw [Nat.card_congr e, card_pairs_le']

theorem Ssum_zero (t : ℕ) : Ssum 0 t = Tq t := by
  unfold Ssum
  rw [Finset.sum_range_one]
  simp

theorem Ssum_one (t : ℕ) : Ssum 1 t = 2 * Tq t := by
  unfold Ssum
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : min 0 (1 - 0) = 0 := by rw [Nat.min_def]; split_ifs <;> omega
  have h2 : min 1 (1 - 1) = 0 := by rw [Nat.min_def]; split_ifs <;> omega
  rw [h1, h2, Nat.add_zero]
  ring

theorem Ssum_step (n t : ℕ) : Ssum (n + 2) t = 2 * Tq t + Ssum n (t + 1) := by
  unfold Ssum
  rw [show n + 2 + 1 = (n + 1 + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : min 0 (n + 2 - 0) = 0 := by rw [Nat.min_def]; split_ifs <;> omega
  have hl : min (n + 1 + 1) (n + 2 - (n + 1 + 1)) = 0 := by rw [Nat.min_def]; split_ifs <;> omega
  have hmid : ∀ x ∈ Finset.range (n + 1),
      Tq (t + min (x + 1) (n + 2 - (x + 1))) = Tq (t + 1 + min x (n - x)) := by
    intro x hx
    have hxn : x ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have : t + min (x + 1) (n + 2 - (x + 1)) = t + 1 + min x (n - x) := by
      rw [Nat.min_def, Nat.min_def]
      split_ifs <;> omega
    rw [this]
  rw [Finset.sum_congr rfl hmid, h0, hl, Nat.add_zero]
  ring

/-- `U t K` is the sum of `Tq (t + k)` over `k < K`. -/
def Uq (t K : ℕ) : ℚ :=
  (K : ℚ) / 3 + (K : ℚ) ^ 2 / 2 + (K : ℚ) ^ 3 / 6 + (t : ℚ) * K + (t : ℚ) * (K : ℚ) ^ 2 / 2 +
    (t : ℚ) ^ 2 * K / 2

def Q3e (m t : ℕ) : ℚ := 2 * Uq t m + Tq (t + m)

def Q3o (m t : ℕ) : ℚ := 2 * Uq t (m + 1)

theorem Ssum_closed (m : ℕ) : ∀ t, Ssum (2 * m) t = Q3e m t ∧ Ssum (2 * m + 1) t = Q3o m t := by
  induction m with
  | zero =>
    intro t
    refine ⟨?_, ?_⟩
    · rw [show 2 * 0 = 0 by rfl, Ssum_zero]
      unfold Q3e Uq Tq
      push_cast
      ring
    · rw [show 2 * 0 + 1 = 1 by rfl, Ssum_one]
      unfold Q3o Uq Tq
      push_cast
      ring
  | succ m ih =>
    intro t
    obtain ⟨he, ho⟩ := ih (t + 1)
    refine ⟨?_, ?_⟩
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, Ssum_step, he]
      unfold Q3e Uq Tq
      push_cast
      ring
    · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Ssum_step, ho]
      unfold Q3o Uq Tq
      push_cast
      ring

/-- The fixed count of (01)(23) by parity. -/
def E3 (n : ℕ) : ℚ := if n % 2 = 0 then Q3e (n / 2) n else Q3o (n / 2) n

theorem F3_closed (n : ℕ) : (F n r3 : ℚ) = E3 n := by
  rw [card_fix3]
  unfold E3
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst hm
    rw [if_pos (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega]
    exact (Ssum_closed m (2 * m)).1
  · subst hm
    rw [if_neg (show ¬ ((2 * m + 1) % 2 = 0) by omega), show (2 * m + 1) / 2 = m by omega]
    exact (Ssum_closed m (2 * m + 1)).2

/-! The transposition (01). -/

/-- Fixed graphs of (01): `S = x2 + x3 + x4` and the pair `(x2, x3)`. -/
def P2 (n S : ℕ) (q : ℕ × ℕ) : Prop :=
  q.1 + q.2 ≤ S ∧ S ≤ 2 * n ∧ S ≤ n + 2 * q.1 ∧ S ≤ n + 2 * q.2 ∧ 2 * q.1 + 2 * q.2 ≤ n + S

def fix2Equiv (n : ℕ) :
    MulAction.fixedBy (RG n) r2 ≃ {p : ℕ × (ℕ × ℕ) // P2 n p.1 p.2} where
  toFun G := ⟨(G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4, (G.1.mult 0 2, G.1.mult 0 3)), by
    have hf := (mem_fixedBy_iff r2 G.1).mp G.2
    rw [r2_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f3 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have := G.1.deg
    show G.1.mult 0 2 + G.1.mult 0 3 ≤ G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4 ∧
      G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4 ≤ 2 * n ∧
      G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4 ≤ n + 2 * G.1.mult 0 2 ∧
      G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4 ≤ n + 2 * G.1.mult 0 3 ∧
      2 * G.1.mult 0 2 + 2 * G.1.mult 0 3 ≤ n + (G.1.mult 0 2 + G.1.mult 0 3 + G.1.mult 0 4)
    omega⟩
  invFun p := ⟨mkRG (2 * n - p.1.1) p.1.2.1 p.1.2.2 (p.1.1 - p.1.2.1 - p.1.2.2) p.1.2.1 p.1.2.2
      (p.1.1 - p.1.2.1 - p.1.2.2) (n + 2 * (p.1.1 - p.1.2.1 - p.1.2.2) - p.1.1)
      (n + 2 * p.1.2.2 - p.1.1) (n + 2 * p.1.2.1 - p.1.1)
      (by have h := p.2; unfold P2 at h; omega) (by have h := p.2; unfold P2 at h; omega)
      (by have h := p.2; unfold P2 at h; omega) (by have h := p.2; unfold P2 at h; omega)
      (by have h := p.2; unfold P2 at h; omega), by
    rw [mem_fixedBy_iff, r2_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply RG.ext'
    have hf := (mem_fixedBy_iff r2 G.1).mp G.2
    rw [r2_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f3 : G.1.mult 1 4 = G.1.mult 0 4 := hf 0 4
    have := G.1.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [G.1.eq_mk10]
    congr 1 <;> omega
  right_inv p := by
    apply Subtype.ext
    have h := p.2
    unfold P2 at h
    show (p.1.2.1 + p.1.2.2 + (p.1.1 - p.1.2.1 - p.1.2.2), (p.1.2.1, p.1.2.2)) = p.1
    refine Prod.ext ?_ rfl
    show p.1.2.1 + p.1.2.2 + (p.1.1 - p.1.2.1 - p.1.2.2) = p.1.1
    omega

/-- The lower bound forced on each of `x2, x3, x4` by `S`. -/
def Lb (n S : ℕ) : ℕ := (S + 1 - n) / 2

theorem fiber2 (n S : ℕ) (hS : S < 2 * n + 1) :
    (Nat.card {q : ℕ × ℕ // P2 n S q} : ℚ) = Tr ((S : ℚ) - 3 * (Lb n S : ℚ)) := by
  have hL : Lb n S = (S + 1 - n) / 2 := rfl
  by_cases h3 : 3 * Lb n S ≤ S
  · have e : {q : ℕ × ℕ // P2 n S q} ≃ {z : ℕ × ℕ // PairLe (S - 3 * Lb n S) z.1 z.2} :=
      { toFun := fun q => ⟨(q.1.1 - Lb n S, q.1.2 - Lb n S), by
          have h := q.2
          unfold P2 at h
          show q.1.1 - Lb n S + (q.1.2 - Lb n S) ≤ S - 3 * Lb n S
          omega⟩
        invFun := fun z => ⟨(z.1.1 + Lb n S, z.1.2 + Lb n S), by
          have h := z.2
          unfold PairLe at h
          show z.1.1 + Lb n S + (z.1.2 + Lb n S) ≤ S ∧ S ≤ 2 * n ∧
            S ≤ n + 2 * (z.1.1 + Lb n S) ∧ S ≤ n + 2 * (z.1.2 + Lb n S) ∧
            2 * (z.1.1 + Lb n S) + 2 * (z.1.2 + Lb n S) ≤ n + S
          refine ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
        left_inv := fun q => by
          have h := q.2
          unfold P2 at h
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · show q.1.1 - Lb n S + Lb n S = q.1.1
            omega
          · show q.1.2 - Lb n S + Lb n S = q.1.2
            omega
        right_inv := fun z => by
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · show z.1.1 + Lb n S - Lb n S = z.1.1
            omega
          · show z.1.2 + Lb n S - Lb n S = z.1.2
            omega }
    rw [Nat.card_congr e, card_pairs_le', Tq, Tr]
    push_cast [h3]
    ring
  · haveI : IsEmpty {q : ℕ × ℕ // P2 n S q} := ⟨fun q => by
      have h := q.2
      unfold P2 at h
      omega⟩
    have h31 : 3 * Lb n S = S + 1 := by omega
    have hc : (S : ℚ) - 3 * (Lb n S : ℚ) = -1 := by
      have : ((3 * Lb n S : ℕ) : ℚ) = ((S + 1 : ℕ) : ℚ) := by rw [h31]
      push_cast at this
      linarith
    rw [Nat.card_of_isEmpty, hc, Tr]
    norm_num

theorem card_fix2 (n : ℕ) :
    (F n r2 : ℚ) = ∑ S ∈ Finset.range (2 * n + 1), Tr ((S : ℚ) - 3 * (Lb n S : ℚ)) := by
  unfold F
  rw [Nat.card_congr (fix2Equiv n)]
  rw [card_fiber (P2 n) (2 * n + 1) (fun S q h => by unfold P2 at h; omega)
    (fun S => finite_bdd2 _ (2 * n) (fun q h => by unfold P2 at h; exact ⟨by omega, by omega⟩))]
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun S hS => fiber2 n S (Finset.mem_range.mp hS))

theorem sum_pairs (h : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), h k = ∑ u ∈ Finset.range m, (h (2 * u) + h (2 * u + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- Closed form of the sum of `Tq k` over `k < K`. -/
theorem sum_Tq (K : ℕ) : ∑ k ∈ Finset.range K, Tr (k : ℚ) =
    (K : ℚ) / 3 + (K : ℚ) ^ 2 / 2 + (K : ℚ) ^ 3 / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Tr]
    push_cast
    ring

/-- Closed form of the sum of `(N - u)^2` over `u < K`. -/
theorem sum_sq (N : ℚ) (K : ℕ) : ∑ u ∈ Finset.range K, (N - u) ^ 2 =
    (K : ℚ) / 6 - (K : ℚ) ^ 2 / 2 + (K : ℚ) ^ 3 / 3 + N * K - N * (K : ℚ) ^ 2 + N ^ 2 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The fixed count of (01) by parity. -/
def E2 (n : ℕ) : ℚ :=
  if n % 2 = 0 then
    ((n : ℚ) + 1) / 3 + ((n : ℚ) + 1) ^ 2 / 2 + ((n : ℚ) + 1) ^ 3 / 6 +
      (((n / 2 : ℕ) : ℚ) / 6 - ((n / 2 : ℕ) : ℚ) ^ 2 / 2 + ((n / 2 : ℕ) : ℚ) ^ 3 / 3 +
        (n : ℚ) * (n / 2 : ℕ) - (n : ℚ) * ((n / 2 : ℕ) : ℚ) ^ 2 + (n : ℚ) ^ 2 * (n / 2 : ℕ))
  else
    ((n : ℚ) + 1) / 3 + ((n : ℚ) + 1) ^ 2 / 2 + ((n : ℚ) + 1) ^ 3 / 6 +
      (((n / 2 : ℕ) : ℚ) / 6 - ((n / 2 : ℕ) : ℚ) ^ 2 / 2 + ((n / 2 : ℕ) : ℚ) ^ 3 / 3 +
        (n : ℚ) * (n / 2 : ℕ) - (n : ℚ) * ((n / 2 : ℕ) : ℚ) ^ 2 + (n : ℚ) ^ 2 * (n / 2 : ℕ)) +
      ((n / 2 : ℕ) : ℚ) * (((n / 2 : ℕ) : ℚ) + 1) / 2

theorem F2_closed (n : ℕ) : (F n r2 : ℚ) = E2 n := by
  rw [card_fix2, show 2 * n + 1 = (n + 1) + n by ring, Finset.sum_range_add]
  have hA : ∀ S ∈ Finset.range (n + 1), Tr ((S : ℚ) - 3 * (Lb n S : ℚ)) = Tr (S : ℚ) := by
    intro S hS
    have : Lb n S = 0 := by
      have := Finset.mem_range.mp hS
      unfold Lb
      omega
    rw [this]
    simp
  rw [Finset.sum_congr rfl hA, sum_Tq]
  have hB : ∀ k ∈ Finset.range n,
      Tr (((n + 1 + k : ℕ) : ℚ) - 3 * (Lb n (n + 1 + k) : ℚ)) =
        Tr ((n : ℚ) + 1 + k - 3 * (((k + 2) / 2 : ℕ) : ℚ)) := by
    intro k _
    have : Lb n (n + 1 + k) = (k + 2) / 2 := by unfold Lb; omega
    rw [this]
    push_cast
    try ring_nf
  rw [Finset.sum_congr rfl hB]
  unfold E2
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst hm
    rw [if_pos (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega, sum_pairs]
    have hC : ∀ u ∈ Finset.range m,
        Tr (((2 * m : ℕ) : ℚ) + 1 + ((2 * u : ℕ) : ℚ) - 3 * (((2 * u + 2) / 2 : ℕ) : ℚ)) +
          Tr (((2 * m : ℕ) : ℚ) + 1 + ((2 * u + 1 : ℕ) : ℚ) - 3 * (((2 * u + 1 + 2) / 2 : ℕ) : ℚ)) =
        (((2 * m : ℕ) : ℚ) - u) ^ 2 := by
      intro u _
      rw [show (2 * u + 2) / 2 = u + 1 by omega, show (2 * u + 1 + 2) / 2 = u + 1 by omega, Tr, Tr]
      push_cast
      ring
    rw [Finset.sum_congr rfl hC, sum_sq]
    push_cast
    ring
  · subst hm
    rw [if_neg (show ¬ ((2 * m + 1) % 2 = 0) by omega), show (2 * m + 1) / 2 = m by omega,
      Finset.sum_range_succ, sum_pairs]
    have hC : ∀ u ∈ Finset.range m,
        Tr (((2 * m + 1 : ℕ) : ℚ) + 1 + ((2 * u : ℕ) : ℚ) - 3 * (((2 * u + 2) / 2 : ℕ) : ℚ)) +
          Tr (((2 * m + 1 : ℕ) : ℚ) + 1 + ((2 * u + 1 : ℕ) : ℚ) -
            3 * (((2 * u + 1 + 2) / 2 : ℕ) : ℚ)) =
        (((2 * m + 1 : ℕ) : ℚ) - u) ^ 2 := by
      intro u _
      rw [show (2 * u + 2) / 2 = u + 1 by omega, show (2 * u + 1 + 2) / 2 = u + 1 by omega, Tr, Tr]
      push_cast
      ring
    rw [Finset.sum_congr rfl hC, sum_sq, show (2 * m + 2) / 2 = m + 1 by omega, Tr]
    push_cast
    ring

end A324221P

/- Part 5: the identity class. Delete node 4: the six edge values of the complete graph on
{0,1,2,3} have sum 3n, and each of the four triangles has sum at least n. Inclusion and
exclusion over the four events in which a triangle has sum below n; no three of them can hold. -/

namespace A324221P



/-- Edge values 01 02 03 12 13 23 of the complete graph on {0,1,2,3}. -/
abbrev K6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def tot (w : K6) : ℕ := w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 + w.2.2.2.2.1 + w.2.2.2.2.2

/-- The triangle opposite node 0: edges 12 13 23. -/
def T0 (w : K6) : ℕ := w.2.2.2.1 + w.2.2.2.2.1 + w.2.2.2.2.2
/-- The triangle opposite node 1: edges 02 03 23. -/
def T1 (w : K6) : ℕ := w.2.1 + w.2.2.1 + w.2.2.2.2.2
/-- The triangle opposite node 2: edges 01 03 13. -/
def T2 (w : K6) : ℕ := w.1 + w.2.2.1 + w.2.2.2.2.1
/-- The triangle opposite node 3: edges 01 02 12. -/
def T3 (w : K6) : ℕ := w.1 + w.2.1 + w.2.2.2.1

def box (K : ℕ) : Finset K6 :=
  Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ
    Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1)

def Wf (n : ℕ) : Finset K6 := (box (3 * n)).filter (fun w => tot w = 3 * n)

theorem mem_box (K : ℕ) (w : K6) (h1 : w.1 ≤ K) (h2 : w.2.1 ≤ K) (h3 : w.2.2.1 ≤ K)
    (h4 : w.2.2.2.1 ≤ K) (h5 : w.2.2.2.2.1 ≤ K) (h6 : w.2.2.2.2.2 ≤ K) : w ∈ box K :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h3),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h4),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h5),
            Finset.mem_range.mpr (Nat.lt_succ_of_le h6)⟩⟩⟩⟩⟩

theorem mem_Wf (w : K6) : w ∈ Wf n ↔ tot w = 3 * n := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have h' := h
    unfold tot at h'
    exact Finset.mem_filter.mpr ⟨mem_box _ w (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h⟩

theorem mem_Wf_filter (p : K6 → Prop) [DecidablePred p] (w : K6) :
    w ∈ (Wf n).filter p ↔ tot w = 3 * n ∧ p w :=
  ⟨fun h => ⟨(mem_Wf w).mp (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨(mem_Wf w).mpr h.1, h.2⟩⟩

/-- The good tuples: every triangle has sum at least `n`. -/
def Good (n : ℕ) (w : K6) : Prop := ¬ T0 w < n ∧ ¬ T1 w < n ∧ ¬ T2 w < n ∧ ¬ T3 w < n

instance (n : ℕ) : DecidablePred (Good n) := fun w => by unfold Good; infer_instance

/-- Inclusion and exclusion, written without subtraction. -/
theorem ie (n : ℕ) :
    ((Wf n).filter (Good n)).card +
      (((Wf n).filter (fun w => T0 w < n)).card + ((Wf n).filter (fun w => T1 w < n)).card +
        ((Wf n).filter (fun w => T2 w < n)).card + ((Wf n).filter (fun w => T3 w < n)).card) =
    (Wf n).card +
      (((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card +
        ((Wf n).filter (fun w => T0 w < n ∧ T2 w < n)).card +
        ((Wf n).filter (fun w => T0 w < n ∧ T3 w < n)).card +
        ((Wf n).filter (fun w => T1 w < n ∧ T2 w < n)).card +
        ((Wf n).filter (fun w => T1 w < n ∧ T3 w < n)).card +
        ((Wf n).filter (fun w => T2 w < n ∧ T3 w < n)).card) := by
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones (Wf n)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have ht : tot w = 3 * n := (mem_Wf w).mp hw
  have hsum : T0 w + T1 w + T2 w + T3 w = 2 * tot w := by
    unfold T0 T1 T2 T3 tot
    ring
  have l0 : T0 w ≤ tot w := by unfold T0 tot; omega
  have l1 : T1 w ≤ tot w := by unfold T1 tot; omega
  have l2 : T2 w ≤ tot w := by unfold T2 tot; omega
  have l3 : T3 w ≤ tot w := by unfold T3 tot; omega
  unfold Good
  by_cases h0 : T0 w < n <;> by_cases h1 : T1 w < n <;> by_cases h2 : T2 w < n <;>
    by_cases h3 : T3 w < n <;> simp [h0, h1, h2, h3] <;> omega

/-- An involution of the six coordinates. -/
def invEquiv (f : K6 → K6) (hf : ∀ w, f (f w) = w) : K6 ≃ K6 := ⟨f, f, hf, hf⟩

theorem card_swap (f : K6 → K6) (hf : ∀ w, f (f w) = w) (htot : ∀ w, tot (f w) = tot w)
    (p q : K6 → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ w, p w ↔ q (f w)) :
    ((Wf n).filter p).card = ((Wf n).filter q).card :=
  Finset.card_equiv (invEquiv f hf) (fun w => by
    rw [mem_Wf_filter, mem_Wf_filter]
    show tot w = 3 * n ∧ p w ↔ tot (f w) = 3 * n ∧ q (f w)
    rw [htot, hpq])

/-- Exchange nodes 0 and 1. -/
def g01 (w : K6) : K6 := (w.1, w.2.2.2.1, w.2.2.2.2.1, w.2.1, w.2.2.1, w.2.2.2.2.2)
/-- Exchange nodes 0 and 2. -/
def g02 (w : K6) : K6 := (w.2.2.2.1, w.2.1, w.2.2.2.2.2, w.1, w.2.2.2.2.1, w.2.2.1)
/-- Exchange nodes 0 and 3. -/
def g03 (w : K6) : K6 := (w.2.2.2.2.1, w.2.2.2.2.2, w.2.2.1, w.2.2.2.1, w.1, w.2.1)
/-- Exchange nodes 1 and 2. -/
def g12 (w : K6) : K6 := (w.2.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.2, w.2.2.2.2.1)
/-- Exchange nodes 1 and 3. -/
def g13 (w : K6) : K6 := (w.2.2.1, w.2.1, w.1, w.2.2.2.2.2, w.2.2.2.2.1, w.2.2.2.1)
/-- Exchange nodes 0,2 and nodes 1,3. -/
def g0213 (w : K6) : K6 := (w.2.2.2.2.2, w.2.1, w.2.2.2.1, w.2.2.1, w.2.2.2.2.1, w.1)

theorem cardB1 : ((Wf n).filter (fun w => T1 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n)).card :=
  card_swap g01 (fun w => rfl) (fun w => by simp only [g01, tot]; try omega) _ _
    (fun w => by simp only [g01, T0, T1]; try (constructor <;> intro h <;> omega))

theorem cardB2 : ((Wf n).filter (fun w => T2 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n)).card :=
  card_swap g02 (fun w => rfl) (fun w => by simp only [g02, tot]; try omega) _ _
    (fun w => by simp only [g02, T0, T2]; try (constructor <;> intro h <;> omega))

theorem cardB3 : ((Wf n).filter (fun w => T3 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n)).card :=
  card_swap g03 (fun w => rfl) (fun w => by simp only [g03, tot]; try omega) _ _
    (fun w => by simp only [g03, T0, T3]; try (constructor <;> intro h <;> omega))

theorem cardB02 : ((Wf n).filter (fun w => T0 w < n ∧ T2 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card :=
  card_swap g12 (fun w => rfl) (fun w => by simp only [g12, tot]; try omega) _ _
    (fun w => by
      simp only [g12, T0, T1, T2]
      try (constructor <;> intro h <;> exact ⟨by omega, by omega⟩))

theorem cardB03 : ((Wf n).filter (fun w => T0 w < n ∧ T3 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card :=
  card_swap g13 (fun w => rfl) (fun w => by simp only [g13, tot]; try omega) _ _
    (fun w => by
      simp only [g13, T0, T1, T3]
      try (constructor <;> intro h <;> exact ⟨by omega, by omega⟩))

theorem cardB12 : ((Wf n).filter (fun w => T1 w < n ∧ T2 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card :=
  card_swap g02 (fun w => rfl) (fun w => by simp only [g02, tot]; try omega) _ _
    (fun w => by
      simp only [g02, T0, T1, T2]
      try (constructor <;> intro h <;> exact ⟨by omega, by omega⟩))

theorem cardB13 : ((Wf n).filter (fun w => T1 w < n ∧ T3 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card :=
  card_swap g03 (fun w => rfl) (fun w => by simp only [g03, tot]; try omega) _ _
    (fun w => by
      simp only [g03, T0, T1, T3]
      try (constructor <;> intro h <;> exact ⟨by omega, by omega⟩))

theorem cardB23 : ((Wf n).filter (fun w => T2 w < n ∧ T3 w < n)).card =
    ((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card :=
  card_swap g0213 (fun w => rfl) (fun w => by simp only [g0213, tot]; try omega) _ _
    (fun w => by
      simp only [g0213, T0, T1, T2, T3]
      try (constructor <;> intro h <;> exact ⟨by omega, by omega⟩))

/-! The tuples with a light triangle 123, by the triangle sum `u`. -/

def PU (n N u : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  u < N ∧ q.1.1 + q.1.2 + u ≤ 3 * n ∧ q.2.1 + q.2.2 ≤ u

def eqvU (n N : ℕ) :
    {w : K6 // w ∈ (Wf n).filter (fun w => T0 w < N)} ≃
      {p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) // PU n N p.1 p.2} where
  toFun w := ⟨(T0 w.1, ((w.1.1, w.1.2.1), (w.1.2.2.2.1, w.1.2.2.2.2.1))), by
    have h := (mem_Wf_filter _ w.1).mp w.2
    unfold tot T0 at h
    show T0 w.1 < N ∧ w.1.1 + w.1.2.1 + T0 w.1 ≤ 3 * n ∧
      w.1.2.2.2.1 + w.1.2.2.2.2.1 ≤ T0 w.1
    unfold T0
    exact ⟨by omega, by omega, by omega⟩⟩
  invFun p := ⟨(p.1.2.1.1, p.1.2.1.2, 3 * n - p.1.1 - p.1.2.1.1 - p.1.2.1.2, p.1.2.2.1,
      p.1.2.2.2, p.1.1 - p.1.2.2.1 - p.1.2.2.2), by
    have h := p.2
    unfold PU at h
    rw [mem_Wf_filter]
    simp only [tot, T0]
    exact ⟨by omega, by omega⟩⟩
  left_inv w := by
    have h := (mem_Wf_filter _ w.1).mp w.2
    unfold tot T0 at h
    apply Subtype.ext
    show (w.1.1, w.1.2.1, 3 * n - T0 w.1 - w.1.1 - w.1.2.1, w.1.2.2.2.1, w.1.2.2.2.2.1,
      T0 w.1 - w.1.2.2.2.1 - w.1.2.2.2.2.1) = w.1
    unfold T0
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))
    · show 3 * n - (w.1.2.2.2.1 + w.1.2.2.2.2.1 + w.1.2.2.2.2.2) - w.1.1 - w.1.2.1 = w.1.2.2.1
      omega
    · show w.1.2.2.2.1 + w.1.2.2.2.2.1 + w.1.2.2.2.2.2 - w.1.2.2.2.1 - w.1.2.2.2.2.1 =
        w.1.2.2.2.2.2
      omega
  right_inv p := by
    have h := p.2
    unfold PU at h
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show p.1.2.2.1 + p.1.2.2.2 + (p.1.1 - p.1.2.2.1 - p.1.2.2.2) = p.1.1
    omega

theorem card_U (n N : ℕ) (hN : N ≤ 3 * n + 1) :
    ((((Wf n).filter (fun w => T0 w < N)).card : ℕ) : ℚ) =
      ∑ u ∈ Finset.range N, Tr ((3 * n : ℚ) - u) * Tq u := by
  rw [← Nat.card_eq_finsetCard, Nat.card_congr (eqvU n N)]
  rw [card_fiber (PU n N) N (fun u q h => by unfold PU at h; exact h.1)
    (fun u => finite_bdd4 _ (3 * n) (fun q h => by
      unfold PU at h
      exact ⟨by omega, by omega, by omega, by omega⟩))]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u < N := Finset.mem_range.mp hu
  have hu3 : u ≤ 3 * n := by omega
  have e : {q : (ℕ × ℕ) × (ℕ × ℕ) // PU n N u q} ≃
      {q : ℕ × ℕ // PairLe (3 * n - u) q.1 q.2} × {q : ℕ × ℕ // PairLe u q.1 q.2} :=
    { toFun := fun q => (⟨q.1.1, by have := q.2; unfold PU at this; unfold PairLe; omega⟩,
        ⟨q.1.2, by have := q.2; unfold PU at this; unfold PairLe; omega⟩)
      invFun := fun r => ⟨(r.1.1, r.2.1), by
        have h1 := r.1.2
        have h2 := r.2.2
        unfold PairLe at h1 h2
        show u < N ∧ r.1.1.1 + r.1.1.2 + u ≤ 3 * n ∧ r.2.1.1 + r.2.1.2 ≤ u
        exact ⟨hu', by omega, h2⟩⟩
      left_inv := fun q => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, card_pairs_le', card_pairs_le', Tq, Tq, Tr]
  push_cast [hu3]
  ring

/-! The tuples with light triangles 123 and 023, by the shared edge value `f` on 23. -/

def PV (n f : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  f < n ∧ q.1.1 + q.1.2 + f < n ∧ q.2.1 + q.2.2 + f < n

def eqvV (n : ℕ) :
    {w : K6 // w ∈ (Wf n).filter (fun w => T0 w < n ∧ T1 w < n)} ≃
      {p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) // PV n p.1 p.2} where
  toFun w := ⟨(w.1.2.2.2.2.2, ((w.1.2.2.2.1, w.1.2.2.2.2.1), (w.1.2.1, w.1.2.2.1))), by
    have h := (mem_Wf_filter _ w.1).mp w.2
    unfold tot T0 T1 at h
    show w.1.2.2.2.2.2 < n ∧ w.1.2.2.2.1 + w.1.2.2.2.2.1 + w.1.2.2.2.2.2 < n ∧
      w.1.2.1 + w.1.2.2.1 + w.1.2.2.2.2.2 < n
    exact ⟨by omega, by omega, by omega⟩⟩
  invFun p := ⟨(3 * n - (p.1.2.2.1 + p.1.2.2.2 + p.1.2.1.1 + p.1.2.1.2 + p.1.1), p.1.2.2.1,
      p.1.2.2.2, p.1.2.1.1, p.1.2.1.2, p.1.1), by
    have h := p.2
    unfold PV at h
    rw [mem_Wf_filter]
    simp only [tot, T0, T1]
    exact ⟨by omega, by omega, by omega⟩⟩
  left_inv w := by
    have h := (mem_Wf_filter _ w.1).mp w.2
    unfold tot T0 T1 at h
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show 3 * n - (w.1.2.1 + w.1.2.2.1 + w.1.2.2.2.1 + w.1.2.2.2.2.1 + w.1.2.2.2.2.2) = w.1.1
    omega
  right_inv p := rfl

theorem card_V (n : ℕ) :
    ((((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card : ℕ) : ℚ) =
      ∑ f ∈ Finset.range n, Tq f ^ 2 := by
  rw [← Nat.card_eq_finsetCard, Nat.card_congr (eqvV n)]
  rw [card_fiber (PV n) n (fun f q h => by unfold PV at h; exact h.1)
    (fun f => finite_bdd4 _ n (fun q h => by
      unfold PV at h
      exact ⟨by omega, by omega, by omega, by omega⟩))]
  rw [Nat.cast_sum]
  rw [← Finset.sum_range_reflect (fun j => Tq j ^ 2) n]
  apply Finset.sum_congr rfl
  intro f hf
  have hf' : f < n := Finset.mem_range.mp hf
  have e : {q : (ℕ × ℕ) × (ℕ × ℕ) // PV n f q} ≃
      {q : ℕ × ℕ // PairLe (n - 1 - f) q.1 q.2} × {q : ℕ × ℕ // PairLe (n - 1 - f) q.1 q.2} :=
    { toFun := fun q => (⟨q.1.1, by have := q.2; unfold PV at this; unfold PairLe; omega⟩,
        ⟨q.1.2, by have := q.2; unfold PV at this; unfold PairLe; omega⟩)
      invFun := fun r => ⟨(r.1.1, r.2.1), by
        have h1 := r.1.2
        have h2 := r.2.2
        unfold PairLe at h1 h2
        show f < n ∧ r.1.1.1 + r.1.1.2 + f < n ∧ r.2.1.1 + r.2.1.2 + f < n
        exact ⟨hf', by omega, by omega⟩⟩
      left_inv := fun q => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, card_pairs_le']
  ring

/-! The good tuples are the labeled graphs. -/

def eqvGood (n : ℕ) : RG n ≃ {w : K6 // w ∈ (Wf n).filter (Good n)} where
  toFun G := ⟨(G.mult 0 1, G.mult 0 2, G.mult 0 3, G.mult 1 2, G.mult 1 3, G.mult 2 3), by
    have := G.deg
    rw [mem_Wf_filter]
    simp only [tot, Good, T0, T1, T2, T3]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
  invFun w := by
    have h := (mem_Wf_filter _ w.1).mp w.2
    unfold tot Good T0 T1 T2 T3 at h
    exact mkRG w.1.1 w.1.2.1 w.1.2.2.1 (2 * n - (w.1.1 + w.1.2.1 + w.1.2.2.1)) w.1.2.2.2.1
      w.1.2.2.2.2.1 (2 * n - (w.1.1 + w.1.2.2.2.1 + w.1.2.2.2.2.1)) w.1.2.2.2.2.2
      (2 * n - (w.1.2.1 + w.1.2.2.2.1 + w.1.2.2.2.2.2))
      (2 * n - (w.1.2.2.1 + w.1.2.2.2.2.1 + w.1.2.2.2.2.2))
      (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv G := by
    apply RG.ext'
    have := G.deg
    show mk10 _ _ _ _ _ _ _ _ _ _ = G.mult
    try dsimp only
    conv_rhs => rw [G.eq_mk10]
    congr 1 <;> omega
  right_inv w := rfl

theorem card_RG (n : ℕ) : Nat.card (RG n) = ((Wf n).filter (Good n)).card := by
  rw [Nat.card_congr (eqvGood n), Nat.card_eq_finsetCard]

/-- The closed form of the sum of `Tr (N - u) * Tq u` over `u < K`. -/
def Pq (N K : ℚ) : ℚ :=
  47 / 60 * K + 5 / 8 * K ^ 2 - 1 / 3 * K ^ 3 - 1 / 8 * K ^ 4 + 1 / 20 * K ^ 5 + 3 / 4 * N * K +
    7 / 8 * N * K ^ 2 - 1 / 8 * N * K ^ 4 + 1 / 6 * N ^ 2 * K + 1 / 4 * N ^ 2 * K ^ 2 +
    1 / 12 * N ^ 2 * K ^ 3

theorem sumP (N : ℚ) (K : ℕ) : ∑ u ∈ Finset.range K, Tr (N - u) * Tq u = Pq N K := by
  induction K with
  | zero =>
    simp only [Finset.sum_range_zero, Pq, Nat.cast_zero]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Pq Tr Tq
    push_cast
    ring

theorem sumC (K : ℕ) : ∑ f ∈ Finset.range K, Tq f ^ 2 =
    1 / 30 * (K : ℚ) + 1 / 4 * (K : ℚ) ^ 2 + 5 / 12 * (K : ℚ) ^ 3 + 1 / 4 * (K : ℚ) ^ 4 +
      1 / 20 * (K : ℚ) ^ 5 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Tq
    push_cast
    ring

/-- The number of labeled `2n`-regular loopless multigraphs on five nodes. -/
theorem F1_closed (n : ℕ) : (F n 1 : ℚ) =
    1 + 47 / 12 * (n : ℚ) + 55 / 8 * (n : ℚ) ^ 2 + 155 / 24 * (n : ℚ) ^ 3 +
      25 / 8 * (n : ℚ) ^ 4 + 5 / 8 * (n : ℚ) ^ 5 := by
  have h1 : F n 1 = Nat.card (RG n) := by
    unfold F
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  have hie := ie n
  rw [cardB1, cardB2, cardB3, cardB02, cardB03, cardB12, cardB13, cardB23] at hie
  have hW : (Wf n).filter (fun w => T0 w < 3 * n + 1) = Wf n := by
    apply Finset.filter_true_of_mem
    intro w hw
    have := (mem_Wf w).mp hw
    show T0 w < 3 * n + 1
    unfold T0
    unfold tot at this
    omega
  have cW : (((Wf n).card : ℕ) : ℚ) = Pq (3 * n) (3 * n + 1) := by
    rw [← hW, card_U n (3 * n + 1) le_rfl, sumP]
    push_cast
    try rfl
  have cB : ((((Wf n).filter (fun w => T0 w < n)).card : ℕ) : ℚ) = Pq (3 * n) n := by
    rw [card_U n n (by omega), sumP]
  have cV : ((((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card : ℕ) : ℚ) =
      1 / 30 * (n : ℚ) + 1 / 4 * (n : ℚ) ^ 2 + 5 / 12 * (n : ℚ) ^ 3 + 1 / 4 * (n : ℚ) ^ 4 +
        1 / 20 * (n : ℚ) ^ 5 := by
    rw [card_V, sumC]
  have hq : ((((Wf n).filter (Good n)).card : ℕ) : ℚ) +
      4 * ((((Wf n).filter (fun w => T0 w < n)).card : ℕ) : ℚ) =
      (((Wf n).card : ℕ) : ℚ) + 6 * ((((Wf n).filter (fun w => T0 w < n ∧ T1 w < n)).card : ℕ) : ℚ) := by
    have := congrArg (fun k : ℕ => (k : ℚ)) hie
    push_cast at this
    linear_combination this
  rw [h1, card_RG]
  rw [cW, cB, cV] at hq
  unfold Pq at hq
  linear_combination hq

end A324221P

/- Part 6: assembly. Burnside gives 120 (a(n) + 1) as the class sum; the closed forms give
Mathar's formula by splitting n = 12k + r; the recurrence and the generating function follow. -/

namespace A324221P


/-- Burnside and the single disconnected class. -/
theorem key_count (n : ℕ) : 120 * (a324221 n + 1) = ∑ σ : Equiv.Perm (Fin 5), F n σ := by
  have hb := burnside n
  have hc : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 5)) (RG n)) =
      a324221 n + 1 := card_orb n
  unfold F
  rw [hb, hc]
  ring

/-- The class sum in closed form. -/
def Sigma (n : ℕ) : ℚ :=
  (1 + 47 / 12 * (n : ℚ) + 55 / 8 * (n : ℚ) ^ 2 + 155 / 24 * (n : ℚ) ^ 3 + 25 / 8 * (n : ℚ) ^ 4 +
      5 / 8 * (n : ℚ) ^ 5) + 10 * E2 n + 15 * E3 n + 40 * (((2 * n / 3 + 1 : ℕ)) : ℚ) +
    30 * (((if n % 2 = 0 then 3 * n / 4 + 1 else 0 : ℕ)) : ℚ) + 24 * (((n + 1 : ℕ)) : ℚ)

theorem count_closed (n : ℕ) : (120 : ℚ) * ((a324221 n : ℚ) + 1) = Sigma n := by
  have h := key_count n
  rw [sum_F] at h
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hq
  rw [hq, F1_closed, F2_closed, F3_closed, F4, F5, F6, F7]
  unfold Sigma
  push_cast
  ring

/-- The right side of Mathar's formula. -/
def Mz (n : ℕ) : ℤ :=
  6 * (n : ℤ) ^ 5 + 30 * (n : ℤ) ^ 4 + 220 * (n : ℤ) ^ 3 + 540 * (n : ℤ) ^ 2 + 1143 * (n : ℤ) -
    353 + 72 * A056594 n + 128 * A049347 n + 153 * A181983 (n + 1)

theorem A056594_shift (k c : ℕ) : A056594 (12 * k + c) = A056594 c := by
  unfold A056594
  rw [show (12 * k + c) % 4 = c % 4 by omega]

theorem A049347_shift (k c : ℕ) : A049347 (12 * k + c) = A049347 c := by
  unfold A049347
  rw [show (12 * k + c) % 3 = c % 3 by omega]

theorem A181983_shift (k c : ℕ) :
    A181983 (12 * k + c) = (-1) ^ (c + 1) * ((12 * k + c : ℕ) : ℤ) := by
  unfold A181983
  rw [show 12 * k + c + 1 = 2 * (6 * k) + (c + 1) by ring, pow_add, pow_mul]
  norm_num

theorem residue (k r : ℕ) (hr : r < 12) :
    48 * Sigma (12 * k + r) = 5 * ((Mz (12 * k + r) : ℚ) + 1152) := by
  have hd2 : (12 * k + r) / 2 = 6 * k + r / 2 := by omega
  have hm2 : (12 * k + r) % 2 = r % 2 := by omega
  have hd3 : 2 * (12 * k + r) / 3 = 8 * k + 2 * r / 3 := by omega
  have hd4 : 3 * (12 * k + r) / 4 = 9 * k + 3 * r / 4 := by omega
  unfold Sigma E2 E3 Mz
  rw [hd2, hm2, hd3, hd4, show 12 * k + r + 1 = 12 * k + (r + 1) by ring, A056594_shift,
    A049347_shift, A181983_shift]
  interval_cases r <;> norm_num [A056594, A049347, Q3e, Q3o, Uq, Tq] <;> push_cast <;> ring

theorem mathar (n : ℕ) :
    1152 * (a324221 n : ℤ) = 6 * (n : ℤ) ^ 5 + 30 * (n : ℤ) ^ 4 + 220 * (n : ℤ) ^ 3 +
      540 * (n : ℤ) ^ 2 + 1143 * (n : ℤ) - 353 + 72 * A056594 n + 128 * A049347 n +
      153 * A181983 (n + 1) := by
  show 1152 * (a324221 n : ℤ) = Mz n
  have h1 := count_closed n
  obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 12 ∧ n = 12 * k + r :=
    ⟨n / 12, n % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 12).symm⟩
  have h2 := residue k r hr
  rw [← hn] at h2
  have h3 : ((1152 * (a324221 n : ℤ) : ℤ) : ℚ) = ((Mz n : ℤ) : ℚ) := by
    push_cast
    linear_combination (48 / 5 : ℚ) * h1 + (1 / 5 : ℚ) * h2
  exact_mod_cast h3

/-! The recurrence. -/

/-- Barker's recurrence operator, with nonnegative shifts. -/
def LopS (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  f (j + 12) - 3 * f (j + 11) + 2 * f (j + 10) + f (j + 9) - f (j + 8) + 2 * f (j + 7) -
    4 * f (j + 6) + 2 * f (j + 5) - f (j + 4) + f (j + 3) + 2 * f (j + 2) - 3 * f (j + 1) + f j

theorem Mz_rec (j : ℕ) : LopS Mz j = 0 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ j = 12 * k + r :=
    ⟨j / 12, j % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 12).symm⟩
  unfold LopS Mz
  simp only [Nat.add_assoc, A056594_shift, A049347_shift, A181983_shift]
  interval_cases r <;> norm_num [A056594, A049347] <;> push_cast <;> ring

theorem recurrence (n : ℕ) (hn : n > 11) :
    (a324221 n : ℤ) = 3 * a324221 (n - 1) - 2 * a324221 (n - 2) - a324221 (n - 3) +
      a324221 (n - 4) - 2 * a324221 (n - 5) + 4 * a324221 (n - 6) - 2 * a324221 (n - 7) +
      a324221 (n - 8) - a324221 (n - 9) - 2 * a324221 (n - 10) + 3 * a324221 (n - 11) -
      a324221 (n - 12) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
  rw [show j + 12 - 1 = j + 11 by omega, show j + 12 - 2 = j + 10 by omega,
    show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega,
    show j + 12 - 5 = j + 7 by omega, show j + 12 - 6 = j + 6 by omega,
    show j + 12 - 7 = j + 5 by omega, show j + 12 - 8 = j + 4 by omega,
    show j + 12 - 9 = j + 3 by omega, show j + 12 - 10 = j + 2 by omega,
    show j + 12 - 11 = j + 1 by omega, show j + 12 - 12 = j by omega]
  have hL := Mz_rec j
  unfold LopS at hL
  have m : ∀ i : ℕ, 1152 * (a324221 (j + i) : ℤ) = Mz (j + i) := fun i => mathar _
  have key : (1152 : ℤ) * ((a324221 (j + 12) : ℤ) - (3 * a324221 (j + 11) -
      2 * a324221 (j + 10) - a324221 (j + 9) + a324221 (j + 8) - 2 * a324221 (j + 7) +
      4 * a324221 (j + 6) - 2 * a324221 (j + 5) + a324221 (j + 4) - a324221 (j + 3) -
      2 * a324221 (j + 2) + 3 * a324221 (j + 1) - a324221 j)) = 0 := by
    linear_combination m 12 - 3 * m 11 + 2 * m 10 + m 9 - m 8 + 2 * m 7 - 4 * m 6 + 2 * m 5 - m 4 +
      m 3 + 2 * m 2 - 3 * m 1 + m 0 + hL
  have := (mul_eq_zero.mp key).resolve_left (by norm_num)
  linarith

/-! The generating function. -/

theorem a_vals : a324221 0 = 0 ∧ a324221 1 = 1 ∧ a324221 2 = 6 ∧ a324221 3 = 15 ∧
    a324221 4 = 36 ∧ a324221 5 = 72 ∧ a324221 6 = 139 ∧ a324221 7 = 244 ∧ a324221 8 = 414 ∧
    a324221 9 = 663 ∧ a324221 10 = 1030 ∧ a324221 11 = 1540 := by
  have h : ∀ m, 1152 * (a324221 m : ℤ) = Mz m := fun m => mathar m
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  norm_num [Mz, A056594, A049347, A181983] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  omega

theorem C2 : (PowerSeries.C (2 : ℚ)) = (2 : PowerSeries ℚ) := by
  first
  | exact map_ofNat PowerSeries.C 2
  | simp
  | norm_num

theorem C3 : (PowerSeries.C (3 : ℚ)) = (3 : PowerSeries ℚ) := by
  first
  | exact map_ofNat PowerSeries.C 3
  | simp
  | norm_num

theorem C4 : (PowerSeries.C (4 : ℚ)) = (4 : PowerSeries ℚ) := by
  first
  | exact map_ofNat PowerSeries.C 4
  | simp
  | norm_num

theorem C6 : (PowerSeries.C (6 : ℚ)) = (6 : PowerSeries ℚ) := by
  first
  | exact map_ofNat PowerSeries.C 6
  | simp
  | norm_num

theorem gfDen_expansion :
    gfDenominator = 1 - PowerSeries.C 3 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 3 - PowerSeries.X ^ 4 + PowerSeries.C 2 * PowerSeries.X ^ 5 -
      PowerSeries.C 4 * PowerSeries.X ^ 6 + PowerSeries.C 2 * PowerSeries.X ^ 7 -
      PowerSeries.X ^ 8 + PowerSeries.X ^ 9 + PowerSeries.C 2 * PowerSeries.X ^ 10 -
      PowerSeries.C 3 * PowerSeries.X ^ 11 + PowerSeries.X ^ 12 := by
  rw [C2, C3, C4]
  unfold gfDenominator
  ring

theorem gfNum_expansion :
    gfNumerator = PowerSeries.X ^ 1 + PowerSeries.C 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
      PowerSeries.C 4 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5 + PowerSeries.C 6 * PowerSeries.X ^ 6 +
      PowerSeries.C 4 * PowerSeries.X ^ 8 - PowerSeries.X ^ 9 - PowerSeries.X ^ 10 +
      PowerSeries.X ^ 11 := by
  rw [C3, C4, C6]
  unfold gfNumerator
  ring

theorem gf : PowerSeries.mk (fun n => (a324221 n : ℚ)) = gfNumerator * gfDenominator⁻¹ := by
  have hD : PowerSeries.constantCoeff gfDenominator ≠ 0 := by
    simp [gfDenominator]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hD, mul_comm]
  ext m
  rw [gfDen_expansion, gfNum_expansion]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hm : 12 ≤ m
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 12 := ⟨m - 12, by omega⟩
    have hr := recurrence (j + 12) (by omega)
    rw [show j + 12 - 1 = j + 11 by omega, show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega, show j + 12 - 6 = j + 6 by omega,
      show j + 12 - 7 = j + 5 by omega, show j + 12 - 8 = j + 4 by omega,
      show j + 12 - 9 = j + 3 by omega, show j + 12 - 10 = j + 2 by omega,
      show j + 12 - 11 = j + 1 by omega, show j + 12 - 12 = j by omega] at hr ⊢
    have hq := congrArg (fun z : ℤ => (z : ℚ)) hr
    push_cast at hq
    linear_combination hq
  · push Not at hm
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := a_vals
    interval_cases m <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] <;> norm_num

theorem main_all :
    PowerSeries.mk (fun n => (a324221 n : ℚ)) = gfNumerator * gfDenominator⁻¹ ∧
    (∀ n : ℕ, n > 11 →
      (a324221 n : ℤ) = 3 * a324221 (n - 1) - 2 * a324221 (n - 2) - a324221 (n - 3) +
        a324221 (n - 4) - 2 * a324221 (n - 5) + 4 * a324221 (n - 6) - 2 * a324221 (n - 7) +
        a324221 (n - 8) - a324221 (n - 9) - 2 * a324221 (n - 10) + 3 * a324221 (n - 11) -
        a324221 (n - 12)) ∧
    (∀ n : ℕ, 1152 * (a324221 n : ℤ) = 6 * (n : ℤ) ^ 5 + 30 * (n : ℤ) ^ 4 + 220 * (n : ℤ) ^ 3 +
      540 * (n : ℤ) ^ 2 + 1143 * (n : ℤ) - 353 + 72 * A056594 n + 128 * A049347 n +
      153 * A181983 (n + 1)) :=
  ⟨gf, recurrence, mathar⟩

end A324221P

theorem OMA.solution : type_of% @OMA.S_oeis_a324221.main := A324221P.main_all
