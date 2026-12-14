/-
Refutation of Conjecture6.4 at t=6, against the exact canonical statement.
New argument: a three-class DRC embedding with two cores per class,
target-specific block-labelled overlap counts, and the probability contradiction.

Credits:
- @romechenko, statement and definitions, PR #89172.
- Elad Aigner-Horev, Dan Hefetz, Mathias Schacht, Ramsey properties of
  randomly perturbed hypergraphs, RANDOM2024 (refereed proceedings),
  DOI10.4230/LIPIcs.APPROX/RANDOM.2024.59; extended arxiv2311.01750v2
  (preprint), Proposition6.2/Corollary6.3 and Conjecture6.4.
- Jacob Fox, Benny Sudakov, Dependent Random Choice, Random Structures
  Algorithms38(2011)68--99, DOI10.1002/rsa.20344 (refereed).
- Svante Janson, Tomasz Luczak, Andrzej Rucinski, Random Graphs,
  Wiley2000, DOI10.1002/9781118032718 (scholarly monograph).
- Troy Lee (@troyjlee), generic finite p-biased probability and Janson
  declarations from tcs-formalizations@55d7c9c11ee4, Apache-2.0:
  https://github.com/troyjlee/tcs-formalizations/tree/55d7c9c11ee4 .
  Original names retained in namespace Sunflower. This openly licensed
  Lean development is not a refereed mathematical paper.
- @Maokami, MIT-licensed RamseyRatio/DRC.lean, consulted/adapted for
  generic function-counting and greedy-deletion organization:
  https://github.com/Maokami/ramsey-ratio-lean/blob/main/RamseyRatio/DRC.lean .
  The MIT notice is retained below. Open Lean development, not refereed.
- @perturbedmuffin's Dec1 audits (referring to notes #842081/#868582)
  identify why the naive tripartite-seed/all-blue-perturbation colouring fails.

Uses: #89172 (statement/definitions); @troyjlee generic Janson ingredient
at55d7c9c11ee4; @Maokami generic DRC counting organization.
-/
import OMAStatements.S_arxiv_2311_01750
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Sups
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Bounds

/-
MIT notice for the cited generic DRC organization:
MIT License

Copyright (c) 2026 ramsey-ratio-lean contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

----

Note on third-party content:

* `docs/openai-ramsey-ratio.pdf` is a copy of the OpenAI write-up that this
  project reproduces. It is reproduced for reference only; its copyright
  remains with its authors and is *not* covered by the MIT license above.

* This project depends on Lean 4 and mathlib (both Apache-2.0) and Verso
  (Apache-2.0) via Lake; their licenses apply to those packages.

-/
/- Exact source definitions copied for small-import research only. Final file
will import OMAStatements.S_arxiv_2311_01750 and delete these definitions.
Statement @romechenko PR89172; source Aigner-Horev/Hefetz/Schacht2024,
DOI10.4230/LIPIcs.APPROX/RANDOM.2024.59 (refereed). Lemmas below are ours. -/
namespace RamseyDensity
open Finset OMA.S_arxiv_2311_01750
open scoped Classical

set_option maxHeartbeats 2000000 in
lemma pair_card (t : ℕ) : Fintype.card (Pair t) = t.choose 2 := by
  simp [Pair,Fintype.card_finset_len]

set_option maxHeartbeats 2000000 in
lemma edge_injective (t : ℕ) : Function.Injective (expandedEdge (t := t)) := by
  intro s u h
  have hm : Sum.inr s ∈ expandedEdge u := h ▸ (by simp [expandedEdge])
  simpa [expandedEdge,mem_map] using hm

set_option maxHeartbeats 2000000 in
lemma clique_card (t : ℕ) : (expandedClique t).card = t.choose 2 := by
  rw [expandedClique,card_image_of_injective _ (edge_injective t),card_univ,pair_card]

set_option maxHeartbeats 2000000 in
lemma clique_support (t : ℕ) (ht : 2 ≤ t) :
    (expandedClique t).biUnion id = univ := by
  apply eq_univ_iff_forall.mpr
  intro v
  cases v with
  | inl i =>
    let j : Fin t := ⟨if i.val=0 then 1 else 0, by split_ifs <;> omega⟩
    have hij : i ≠ j := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [j] at hval
      split_ifs at hval <;> omega
    let s : Pair t := ⟨{i,j},card_pair hij⟩
    apply mem_biUnion.mpr
    refine ⟨expandedEdge s, mem_image.mpr ⟨s,mem_univ _,rfl⟩, ?_⟩
    simp [expandedEdge,s]
  | inr s =>
    exact mem_biUnion.mpr ⟨expandedEdge s,mem_image.mpr ⟨s,mem_univ _,rfl⟩,
      by simp [expandedEdge]⟩

set_option maxHeartbeats 2000000 in
lemma support_card_clique (t : ℕ) (ht : 2 ≤ t) :
    supportCard (expandedClique t) = t + t.choose 2 := by
  classical
  have hcard : supportCard (expandedClique t) = Fintype.card (CliqueVertex t) := by
    unfold supportCard
    apply (card_eq_iff_eq_univ _).mpr
    apply eq_univ_iff_forall.mpr
    intro v
    have h := (eq_univ_iff_forall.mp (clique_support t ht)) v
    simpa only [mem_biUnion] using h
  rw [hcard]
  simp [CliqueVertex,pair_card]

set_option maxHeartbeats 2000000 in
lemma max_three_ge {V : Type} (H F : Finset (Finset V)) (hF : F ⊆ H) :
    threeDensity F ≤ maxThreeDensity H := by
  have hfin : {x : ℝ | ∃ A : Finset (Finset V), A ⊆ H ∧ x = threeDensity A}.Finite := by
    apply ((H.powerset.finite_toSet).image threeDensity).subset
    intro x hx
    obtain ⟨A,hA,rfl⟩ := hx
    exact ⟨A,mem_powerset.mpr hA,rfl⟩
  exact le_csSup hfin.bddAbove ⟨F,hF,rfl⟩

set_option maxHeartbeats 2000000 in
lemma max_three_three : (2:ℝ)/3 ≤ maxThreeDensity (expandedClique 3) := by
  have h := max_three_ge (expandedClique 3) (expandedClique 3) Subset.rfl
  have hc : (expandedClique 3).card = 3 := by rw [clique_card]; decide
  have hs : supportCard (expandedClique 3) = 6 := by
    rw [support_card_clique 3 (by decide)]; decide
  norm_num [threeDensity,hc,hs] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma asymmetric_ge (t : ℕ) (F : Finset (Finset (CliqueVertex t)))
    (hF : F ⊆ expandedClique t) (hne : F.Nonempty) :
    (F.card:ℝ)/((supportCard F:ℝ)-3+1/maxThreeDensity (expandedClique (t/2))) ≤
      asymmetricDensity t := by
  let g : Finset (Finset (CliqueVertex t)) → ℝ := fun A =>
    (A.card:ℝ)/((supportCard A:ℝ)-3+1/maxThreeDensity (expandedClique (t/2)))
  have hfin : {x : ℝ | ∃ A : Finset (Finset (CliqueVertex t)),
      A ⊆ expandedClique t ∧ A.Nonempty ∧ x = g A}.Finite := by
    apply (((expandedClique t).powerset.finite_toSet).image g).subset
    intro x hx
    obtain ⟨A,hA,hAn,rfl⟩ := hx
    exact ⟨A,mem_powerset.mpr hA,rfl⟩
  exact le_csSup hfin.bddAbove ⟨F,hF,hne,rfl⟩

set_option maxHeartbeats 2000000 in
lemma asymmetric_six : (10:ℝ)/13 ≤ asymmetricDensity 6 := by
  have hM := max_three_three
  have hMp : 0 < maxThreeDensity (expandedClique 3) := by linarith
  have hinv : 1/maxThreeDensity (expandedClique 3) ≤ (3:ℝ)/2 :=
    (div_le_iff₀ hMp).mpr (by linarith)
  have hc : (expandedClique 6).card = 15 := by rw [clique_card]; decide
  have hs : supportCard (expandedClique 6) = 21 := by
    rw [support_card_clique 6 (by decide)]; decide
  have hne : (expandedClique 6).Nonempty := card_pos.mp (by rw [hc]; decide)
  have hsup := asymmetric_ge 6 (expandedClique 6) Subset.rfl hne
  rw [hc,hs] at hsup
  norm_num only [Nat.cast_ofNat,Nat.reduceDiv] at hsup
  apply le_trans _ hsup
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  nlinarith

end RamseyDensity


/-!
Finite relational DRC ingredient, NOT a solution/refutation of the root.
Mathematical source: Jacob Fox and Benny Sudakov, Dependent Random Choice,
Random Structures Algorithms38(2011)68--99, DOI10.1002/rsa.20344 (refereed).
Aigner-Horev/Hefetz/Schacht Prop6.2 supplies the hypergraph motivation.
The relation/two-ground-type formulation and implementation below are ours.
We consulted @Maokami's MIT-licensed RamseyRatio/DRC.lean for the familiar
function-subtype counting and greedy-deletion proof organization:
https://github.com/Maokami/ramsey-ratio-lean/blob/main/RamseyRatio/DRC.lean .
No theorem proving our target is reused. Generic counting ingredient only.
-/

open Finset
open scoped Classical
namespace RelationalDRC
variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def common (R : X → Y → Prop) (S : Finset X) : Finset Y := by
  classical
  exact univ.filter fun y => ∀ x ∈ S, R x y

noncomputable def sample (R : X → Y → Prop) {t : ℕ} (u : Fin t → Y) : Finset X := by
  classical
  exact univ.filter fun x => ∀ i, R x (u i)

noncomputable def degree (R : X → Y → Prop) (x : X) : ℕ := by
  classical
  exact (univ.filter fun y : Y => R x y).card

set_option maxHeartbeats 2000000 in
lemma card_tuples (S : Finset Y) (t : ℕ) :
    (univ.filter fun u : Fin t → Y => ∀ i, u i ∈ S).card = S.card ^ t := by
  classical
  let e : {u : Fin t → Y // ∀ i, u i ∈ S} ≃ (Fin t → S) := {
    toFun u := fun i => ⟨u.1 i, u.2 i⟩
    invFun u := ⟨fun i => (u i).1, fun i => (u i).2⟩
    left_inv u := by ext i; rfl
    right_inv u := by ext i; rfl }
  calc
    _ = Fintype.card {u : Fin t → Y // ∀ i, u i ∈ S} := by
      rw [Fintype.card_subtype]
    _ = Fintype.card (Fin t → S) := Fintype.card_congr e
    _ = S.card ^ t := by simp [Fintype.card_fun]

set_option maxHeartbeats 2000000 in
lemma sum_samples (R : X → Y → Prop) (t : ℕ) :
    (∑ u : Fin t → Y, (sample R u).card) =
      ∑ x : X, degree R x ^ t := by
  classical
  simp only [sample, degree, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have h := card_tuples (univ.filter fun y : Y => R x y) t
  simpa only [Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and] using h

set_option maxHeartbeats 2000000 in
lemma sum_bad_samples (R : X → Y → Prop) (B : Finset (Finset X)) (t : ℕ) :
    (∑ u : Fin t → Y, (B.filter fun S => S ⊆ sample R u).card) =
      ∑ S ∈ B, (common R S).card ^ t := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hi : ∀ u : Fin t → Y, S ⊆ sample R u ↔ ∀ i, u i ∈ common R S := by
    intro u
    simp only [sample, common, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h i x hx; exact h hx i
    · intro h x hx i; exact h i x hx
  have h := card_tuples (common R S) t
  simpa only [Finset.card_filter, hi] using h

set_option maxHeartbeats 2000000 in
lemma remove_bad [DecidableEq X] (A : Finset X) (B : Finset (Finset X))
    (hnonempty : ∀ S ∈ B, S.Nonempty) :
    ∃ U ⊆ A, (∀ S ∈ B, ¬ S ⊆ U) ∧ A.card ≤ U.card + B.card := by
  classical
  let pick : (S : Finset X) → S ∈ B → X :=
    fun S h => Classical.choose (hnonempty S h)
  let D := B.attach.image fun S => pick S.1 S.2
  refine ⟨A \ D, sdiff_subset, ?_, ?_⟩
  · intro S hS hSU
    have hp : pick S hS ∈ S := Classical.choose_spec (hnonempty S hS)
    have hd : pick S hS ∈ D := mem_image.mpr ⟨⟨S,hS⟩, mem_attach _ _, rfl⟩
    exact (mem_sdiff.mp (hSU hp)).2 hd
  · have hD : D.card ≤ B.card := (card_image_le).trans_eq (card_attach (s := B))
    have hI : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    have h := card_sdiff_add_card_inter A D
    omega

set_option maxHeartbeats 2000000 in
/-- DRC in two finite ground types, with the degree moment kept explicit. -/
theorem exists_good_set [Nonempty Y] (R : X → Y → Prop)
    (a m r t : ℕ) (hr : 0 < r)
    (hbudget : a * (Fintype.card Y) ^ t + (Fintype.card X).choose r * m ^ t ≤
      ∑ x : X, degree R x ^ t) :
    ∃ U : Finset X, a ≤ U.card ∧
      ∀ S ⊆ U, S.card = r → m ≤ (common R S).card := by
  classical
  let B : Finset (Finset X) :=
    (univ.powersetCard r).filter fun S => (common R S).card < m
  have hBcard : B.card ≤ (Fintype.card X).choose r := by
    simpa [B, Finset.card_powersetCard] using
      (Finset.card_filter_le (s := univ.powersetCard r)
        (p := fun S => (common R S).card < m))
  have hbad : (∑ u : Fin t → Y, (B.filter fun S => S ⊆ sample R u).card) ≤
      (Fintype.card X).choose r * m ^ t := by
    rw [sum_bad_samples]
    calc
      (∑ S ∈ B, (common R S).card ^ t) ≤ ∑ S ∈ B, m ^ t := by
        apply sum_le_sum
        intro S hS
        exact Nat.pow_le_pow_left (le_of_lt ((mem_filter.mp hS).2)) _
      _ = B.card * m ^ t := by simp
      _ ≤ (Fintype.card X).choose r * m ^ t := Nat.mul_le_mul_right _ hBcard
  have hex : ∃ u : Fin t → Y,
      a + (B.filter fun S => S ⊆ sample R u).card ≤ (sample R u).card := by
    by_contra h
    have hall : ∀ u : Fin t → Y,
        (sample R u).card < a + (B.filter fun S => S ⊆ sample R u).card := by
      simpa only [not_exists, not_le] using h
    have hs := Finset.sum_lt_sum_of_nonempty (univ_nonempty :
      (univ : Finset (Fin t → Y)).Nonempty) (fun u _ => hall u)
    rw [sum_samples] at hs
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin] at hs
    nlinarith
  obtain ⟨u,hu⟩ := hex
  obtain ⟨U,hU,havoid,hcard⟩ := remove_bad (sample R u)
    (B.filter fun S => S ⊆ sample R u) (by
      intro S hS
      have hc : S.card = r := (mem_powersetCard.mp
        (mem_filter.mp (mem_filter.mp hS).1).1).2
      exact card_pos.mp (by omega))
  refine ⟨U, by omega, ?_⟩
  intro S hSU hc
  by_contra hm
  have hSB : S ∈ B := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ S, hc⟩, Nat.lt_of_not_ge hm⟩
  exact havoid S (mem_filter.mpr ⟨hSB, hSU.trans hU⟩) hSU

set_option maxHeartbeats 2000000 in
/-- A convenient density input: replace the degree moment by a lower bound
on the total number of incidences, using the power-mean inequality. -/
theorem exists_good_set_of_incidence [Nonempty Y] (R : X → Y → Prop)
    (a m r t E : ℕ) (hr : 0 < r) (ht : 0 < t) (hX : 0 < Fintype.card X)
    (hE : E ≤ ∑ x : X, degree R x)
    (hbudget : (a * (Fintype.card Y) ^ t + (Fintype.card X).choose r * m ^ t) *
      (Fintype.card X) ^ (t - 1) ≤ E ^ t) :
    ∃ U : Finset X, a ≤ U.card ∧
      ∀ S ⊆ U, S.card = r → m ≤ (common R S).card := by
  classical
  apply exists_good_set R a m r t hr
  have hp := pow_sum_le_card_mul_sum_pow
    (s := (univ : Finset X))
    (f := fun x => degree R x)
    (fun _ _ => Nat.zero_le _) (t - 1)
  have ht' : t - 1 + 1 = t := by omega
  rw [ht', card_univ] at hp
  have hEt := Nat.pow_le_pow_left hE t
  have hmul : (a * (Fintype.card Y) ^ t + (Fintype.card X).choose r * m ^ t) *
      (Fintype.card X) ^ (t - 1) ≤
      (∑ x : X, degree R x ^ t) *
        (Fintype.card X) ^ (t - 1) := by
    simpa [Nat.mul_comm] using hbudget.trans (hEt.trans hp)
  have hc : 0 < (Fintype.card X) ^ (t - 1) := Nat.pow_pos hX
  nlinarith


end RelationalDRC


/-!
Our deterministic 21-vertex ingredient for the proposed t=6 refutation.
NOT a proof of the whole root. Source definitions: @romechenko PR89172,
Aigner-Horev/Hefetz/Schacht, DOI10.4230/LIPIcs.APPROX/RANDOM.2024.59
(refereed conference). The three internal edges and reserved-leaf map
below are our proposed new construction; no source proof is copied.
-/
namespace RamseyExpansionTemplate

abbrev Pair (t : ℕ) := {s : Finset (Fin t) // s.card = 2}
abbrev CliqueVertex (t : ℕ) := Fin t ⊕ Pair t

noncomputable def expandedEdge {t : ℕ} (s : Pair t) : Finset (CliqueVertex t) :=
  insert (Sum.inr s) (s.val.map ⟨Sum.inl, Sum.inl_injective⟩)

def pairs : Fin 15 → Pair 6 := ![
  ⟨{0,1}, by decide⟩, ⟨{0,2}, by decide⟩, ⟨{0,3}, by decide⟩,
  ⟨{0,4}, by decide⟩, ⟨{0,5}, by decide⟩, ⟨{1,2}, by decide⟩,
  ⟨{1,3}, by decide⟩, ⟨{1,4}, by decide⟩, ⟨{1,5}, by decide⟩,
  ⟨{2,3}, by decide⟩, ⟨{2,4}, by decide⟩, ⟨{2,5}, by decide⟩,
  ⟨{3,4}, by decide⟩, ⟨{3,5}, by decide⟩, ⟨{4,5}, by decide⟩]

set_option maxHeartbeats 2000000 in
lemma pairs_bijective : Function.Bijective pairs := by decide

noncomputable def pairEquiv : Fin 15 ≃ Pair 6 :=
  Equiv.ofBijective pairs pairs_bijective

def coreSlot : Fin 6 → Fin 3 × Fin 7 :=
  ![(0,0), (0,1), (1,0), (1,1), (2,0), (2,1)]

def leafSlot : Fin 15 → Fin 3 × Fin 7 := ![
  (0,2), (2,3), (2,4), (1,3), (1,4), (2,5), (2,6), (1,5),
  (1,6), (1,2), (0,3), (0,4), (0,5), (0,6), (2,2)]

def slots : (Fin 6 ⊕ Fin 15) ↪ (Fin 3 × Fin 7) :=
  ⟨Sum.elim coreSlot leafSlot, by decide⟩

noncomputable def layout : CliqueVertex 6 ↪ (Fin 3 × Fin 7) :=
  ((Equiv.sumCongr (Equiv.refl (Fin 6)) pairEquiv.symm).toEmbedding).trans slots

set_option maxHeartbeats 2000000 in
@[simp] lemma layout_core (i : Fin 6) : layout (Sum.inl i) = coreSlot i := rfl

@[simp] lemma layout_leaf (i : Fin 15) :
    layout (Sum.inr (pairs i)) = leafSlot i := by
  change leafSlot (pairEquiv.symm (pairEquiv i)) = leafSlot i
  rw [Equiv.symm_apply_apply]

def coreEmbedding : Fin 6 ↪ (Fin 3 × Fin 7) := ⟨coreSlot, by decide⟩

set_option maxHeartbeats 2000000 in
lemma map_expandedEdge (i : Fin 15) :
    (expandedEdge (pairs i)).map layout =
      insert (leafSlot i) (((pairs i).val).map coreEmbedding) := by
  classical
  unfold expandedEdge
  rw [Finset.map_insert, layout_leaf, Finset.map_map]
  rfl

def edgeSlots : Fin 15 → Finset (Fin 3 × Fin 7) := ![
  {(0,0),(0,1),(0,2)}, {(0,0),(1,0),(2,3)}, {(0,0),(1,1),(2,4)},
  {(0,0),(1,3),(2,0)}, {(0,0),(1,4),(2,1)}, {(0,1),(1,0),(2,5)},
  {(0,1),(1,1),(2,6)}, {(0,1),(1,5),(2,0)}, {(0,1),(1,6),(2,1)},
  {(1,0),(1,1),(1,2)}, {(0,3),(1,0),(2,0)}, {(0,4),(1,0),(2,1)},
  {(0,5),(1,1),(2,0)}, {(0,6),(1,1),(2,1)}, {(2,0),(2,1),(2,2)}]

set_option maxHeartbeats 2000000 in
lemma layout_edges (i : Fin 15) : (expandedEdge (pairs i)).map layout = edgeSlots i := by
  rw [map_expandedEdge]
  exact (by decide : ∀ j : Fin 15,
    insert (leafSlot j) ((pairs j).val.map coreEmbedding) = edgeSlots j) i

set_option maxHeartbeats 2000000 in
/-- Three internal red triples in a complete red three-part seed force an
expanded K6. Slots3..6 in each class provide leaves for the other two classes. -/
theorem expanded_six_of_template {V : Type*} [DecidableEq V] (f : (Fin 3 × Fin 7) ↪ V)
    (J : Finset V → Prop)
    (hint : ∀ i : Fin 3, J ({f (i,0), f (i,1), f (i,2)}))
    (hcross : ∀ a b c : Fin 7, J ({f (0,a), f (1,b), f (2,c)})) :
    ∃ g : CliqueVertex 6 ↪ V, ∀ s : Pair 6, J ((expandedEdge s).map g) := by
  classical
  refine ⟨layout.trans f, ?_⟩
  intro s
  obtain ⟨i, rfl⟩ := pairs_bijective.surjective s
  rw [← Finset.map_map, layout_edges]
  fin_cases i
  · simpa [edgeSlots] using hint 0
  · simpa [edgeSlots] using hcross 0 0 3
  · simpa [edgeSlots] using hcross 0 1 4
  · simpa [edgeSlots] using hcross 0 3 0
  · simpa [edgeSlots] using hcross 0 4 1
  · simpa [edgeSlots] using hcross 1 0 5
  · simpa [edgeSlots] using hcross 1 1 6
  · simpa [edgeSlots] using hcross 1 5 0
  · simpa [edgeSlots] using hcross 1 6 1
  · simpa [edgeSlots] using hint 1
  · simpa [edgeSlots] using hcross 3 0 0
  · simpa [edgeSlots] using hcross 4 0 1
  · simpa [edgeSlots] using hcross 5 1 0
  · simpa [edgeSlots] using hcross 6 1 1
  · simpa [edgeSlots] using hint 2

end RamseyExpansionTemplate

/- Our overlap/support bound for the 15-edge expanded K6.
No enumeration oracle is used; the proof counts its core and leaf roles. -/
namespace ExpandedSixOverlap
open Finset RamseyExpansionTemplate
open scoped Classical

noncomputable def completed (T : Finset (CliqueVertex 6)) : Finset (Pair 6) :=
  T.toRight.filter fun s => s.val ⊆ T.toLeft

set_option maxHeartbeats 2000000 in
lemma mem_completed (T : Finset (CliqueVertex 6)) (s : Pair 6) :
    s ∈ completed T ↔ expandedEdge s ⊆ T := by
  constructor
  · intro hs
    obtain ⟨hsr,hsc⟩ := mem_filter.mp hs
    apply insert_subset_iff.mpr
    refine ⟨mem_toRight.mp hsr, ?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact mem_toLeft.mp (hsc ha)
  · intro hs
    have hp := insert_subset_iff.mp hs
    apply mem_filter.mpr
    refine ⟨mem_toRight.mpr hp.1, ?_⟩
    intro x hx
    apply mem_toLeft.mpr
    exact hp.2 (mem_map.mpr ⟨x,hx,rfl⟩)

set_option maxHeartbeats 2000000 in
lemma completed_le_leaves (T : Finset (CliqueVertex 6)) :
    (completed T).card ≤ T.toRight.card := card_filter_le _ _

set_option maxHeartbeats 2000000 in
lemma completed_le_choose (T : Finset (CliqueVertex 6)) :
    (completed T).card ≤ T.toLeft.card.choose 2 := by
  have hi : (completed T).image Subtype.val ⊆ T.toLeft.powersetCard 2 := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp ha).2, a.property⟩
  calc
    (completed T).card = ((completed T).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (T.toLeft.powersetCard 2).card := card_le_card hi
    _ = T.toLeft.card.choose 2 := card_powersetCard _ _

set_option maxHeartbeats 2000000 in
lemma overlap_bound (T : Finset (CliqueVertex 6)) (hne : (completed T).Nonempty) :
    4 * (completed T).card + 3 ≤ 3 * T.card := by
  obtain ⟨s,hs⟩ := hne
  have htwo : 2 ≤ T.toLeft.card := by
    have h := card_le_card (mem_filter.mp hs).2
    simpa only [s.property] using h
  have hsix : T.toLeft.card ≤ 6 := by
    have h := card_le_card (subset_univ T.toLeft)
    simpa using h
  have hc : T.toLeft.card.choose 2 + 3 ≤ 3 * T.toLeft.card := by
    interval_cases h : T.toLeft.card <;> decide
  have he := completed_le_choose T
  have hl := completed_le_leaves T
  have ht := card_toLeft_add_card_toRight (u := T)
  omega

set_option maxHeartbeats 2000000 in
lemma exponent_margin (k e : ℕ) (he : 0 < e) (h : 4*e+3 ≤ 3*k) :
    (601 : ℝ)/600 ≤ (199:ℝ)/200 * k - (33:ℝ)/25 * e := by
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have h' : (4:ℝ)*e+3 ≤ 3*k := by exact_mod_cast h
  linarith

set_option maxHeartbeats 2000000 in
lemma overlap_exponent (T : Finset (CliqueVertex 6))
    (hne : (completed T).Nonempty) :
    (601 : ℝ)/600 ≤ (199:ℝ)/200 * T.card - (33:ℝ)/25 * (completed T).card :=
  exponent_margin _ _ (card_pos.mpr hne) (overlap_bound T hne)

set_option maxHeartbeats 2000000 in
lemma card_cliqueVertex : Fintype.card (CliqueVertex 6) = 21 := by
  have hp : Fintype.card (Pair 6) = 15 := by
    simpa using (Fintype.card_congr pairEquiv).symm
  simp [CliqueVertex, hp]

end ExpandedSixOverlap


/- Our finite labelling helper for the proposed expanded-K6 argument.
Not a whole-root proof. See RAMSEY_DRC_REFUTATION_SKETCH_1327.md. -/
namespace SevenSlots
open Finset

set_option maxHeartbeats 2000000 in
theorem extend_triple {V : Type*} [DecidableEq V] (U e : Finset V)
    (heU : e ⊆ U) (he : e.card = 3) (hU : 7 ≤ U.card) :
    ∃ f : Fin 7 ↪ V, (∀ i, f i ∈ U) ∧ {f 0,f 1,f 2} = e := by
  classical
  let ee : Fin 3 ≃ e := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using he)).symm
  let g : Fin 3 ↪ V := ee.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : ∀ i, g i ∈ e := fun i => (ee i).2
  have hres : 4 ≤ (U \ e).card := by
    rw [card_sdiff_of_subset heU, he]
    omega
  obtain ⟨h,hh⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 4) (β := V) (s := U \ e) (by simpa using hres)
  have hhmem : ∀ i, h i ∈ U \ e := fun i => hh ⟨i,rfl⟩
  let f0 : (Fin 3 ⊕ Fin 4) ↪ V := ⟨Sum.elim g h, by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (g.injective hab)
      | inr j =>
        have hEq : g i = h j := hab
        exact False.elim ((mem_sdiff.mp (hhmem j)).2 (hEq ▸ hg i))
    | inr i =>
      cases b with
      | inl j =>
        have hEq : h i = g j := hab
        exact False.elim ((mem_sdiff.mp (hhmem i)).2 (hEq.symm ▸ hg j))
      | inr j => exact congrArg Sum.inr (h.injective hab)⟩
  let f : Fin 7 ↪ V := (finSumFinEquiv (m := 3) (n := 4)).symm.toEmbedding.trans f0
  refine ⟨f, ?_, ?_⟩
  · intro i
    change f0 ((finSumFinEquiv (m := 3) (n := 4)).symm i) ∈ U
    cases hn : (finSumFinEquiv (m := 3) (n := 4)).symm i with
    | inl j => exact heU (hg j)
    | inr j => exact (mem_sdiff.mp (hhmem j)).1
  · change {g 0,g 1,g 2} = e
    ext x
    constructor
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hg 0
      · exact hg 1
      · exact hg 2
    · intro hx
      obtain ⟨i,hi⟩ := ee.surjective ⟨x,hx⟩
      have hi' : g i = x := congrArg Subtype.val hi
      fin_cases i <;> simp_all

end SevenSlots

/- Our finite Ramsey--Turan implication for the proposed t6 refutation.
This is an ingredient, NOT the root. Mathematical ingredients/credits
are in the joined DRC/template files and RAMSEY_DRC_REFUTATION_SKETCH_1327.md. -/
namespace FiniteRamseyTuran
open Finset RelationalDRC RamseyExpansionTemplate
open scoped Classical

set_option maxHeartbeats 2000000 in
lemma ordered_incidence_ge {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hsize : ∀ e ∈ E, e.card = 3) :
    E.card ≤ ∑ x : V, degree (fun x (yz : V × V) => {x,yz.1,yz.2} ∈ E) x := by
  let W : Finset (V × (V × V)) := univ.filter fun x => {x.1,x.2.1,x.2.2} ∈ E
  have hsub : E ⊆ W.image (fun x => ({x.1,x.2.1,x.2.2} : Finset V)) := by
    intro e he
    obtain ⟨x,y,z,_,_,_,heq⟩ := card_eq_three.mp (hsize e he)
    exact mem_image.mpr ⟨(x,y,z), mem_filter.mpr ⟨mem_univ _, heq ▸ he⟩, heq.symm⟩
  calc
    E.card ≤ (W.image (fun x => ({x.1,x.2.1,x.2.2} : Finset V))).card := card_le_card hsub
    _ ≤ W.card := card_image_le
    _ = _ := by simp only [W, degree, Finset.card_filter, Fintype.sum_prod_type]

set_option maxHeartbeats 2000000 in
lemma joint_incidence {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (A : Finset V) :
    (common (fun a (yz : V × V) => {a,yz.1,yz.2} ∈ E) A).card =
      ∑ b : V, degree (fun b c : V => ∀ a ∈ A, {a,b,c} ∈ E) b := by
  simp only [common, degree, Finset.card_filter, Fintype.sum_prod_type]

set_option maxHeartbeats 2000000 in
/-- Finite, integer-budget version of the dense/small-independence argument.
The parameters will eventually be supplied by polynomial bounds. -/
theorem expanded_six_of_budgets (n N a m t₁ t₂ : ℕ) (hn : 0 < n)
    (hN : 7 ≤ N) (ha : N+7 ≤ a) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (E : Finset (Finset (Fin n))) (hsize : ∀ e ∈ E, e.card = 3)
    (hind : ∀ U : Finset (Fin n), N ≤ U.card → ∃ e ∈ E, e ⊆ U)
    (hb₁ : (a*(n*n)^t₁ + n.choose 7 * m^t₁) * n^(t₁-1) ≤ E.card^t₁)
    (hb₂ : (a*n^t₂ + n.choose 7 * a^t₂) * n^(t₂-1) ≤ m^t₂) :
    ∃ g : CliqueVertex 6 ↪ Fin n, ∀ s : Pair 6, (expandedEdge s).map g ∈ E := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let R : Fin n → (Fin n × Fin n) → Prop := fun x yz => {x,yz.1,yz.2} ∈ E
  have hE : E.card ≤ ∑ x : Fin n, degree R x :=
    ordered_incidence_ge E hsize
  obtain ⟨U₁,hU₁,hgood₁⟩ := exists_good_set_of_incidence R a m 7 t₁ E.card
    (by decide) ht₁ (by simpa using hn) hE (by simpa using hb₁)
  obtain ⟨eA,heA,heAU⟩ := hind U₁ (by omega)
  obtain ⟨gA,hgA,hAe⟩ := SevenSlots.extend_triple U₁ eA heAU (hsize eA heA) (by omega)
  let A : Finset (Fin n) := univ.map gA
  have hAcard : A.card = 7 := by simp [A]
  have hArange : ∀ i, gA i ∈ A := fun i => mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hAsub : A ⊆ U₁ := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; exact hgA i
  have hm : m ≤ (common R A).card := hgood₁ A hAsub hAcard
  let L : Fin n → Fin n → Prop := fun b c => ∀ x ∈ A, {x,b,c} ∈ E
  have hm' : m ≤ ∑ b : Fin n, degree L b := by
    simpa only [R,L,joint_incidence] using hm
  obtain ⟨U₂,hU₂,hgood₂⟩ := exists_good_set_of_incidence L a a 7 t₂ m
    (by decide) ht₂ (by simpa using hn) hm' (by simpa using hb₂)
  have hpool : N ≤ (U₂ \ A).card := by
    have heq := card_sdiff_add_card_inter U₂ A
    have hle := card_le_card (inter_subset_right : U₂ ∩ A ⊆ A)
    omega
  obtain ⟨eB,heB,heBU⟩ := hind (U₂ \ A) hpool
  obtain ⟨gB,hgB,hBe⟩ := SevenSlots.extend_triple (U₂ \ A) eB heBU
    (hsize eB heB) (by omega)
  let B : Finset (Fin n) := univ.map gB
  have hBcard : B.card = 7 := by simp [B]
  have hBrange : ∀ i, gB i ∈ B := fun i => mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hBsub : B ⊆ U₂ := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_sdiff.mp (hgB i)).1
  let C : Finset (Fin n) := common L B
  have hCcard : a ≤ C.card := hgood₂ B hBsub hBcard
  obtain ⟨eC,heC,heCU⟩ := hind C (by omega)
  obtain ⟨gC,hgC,hCe⟩ := SevenSlots.extend_triple C eC heCU (hsize eC heC) (by omega)
  have hcross : ∀ i j k, {gA i,gB j,gC k} ∈ E := by
    intro i j k
    have h : ∀ b ∈ B, L b (gC k) := by
      have hc := hgC k
      simpa only [C, common, mem_filter, mem_univ, true_and] using hc
    exact h (gB j) (hBrange j) (gA i) (hArange i)
  have hAB : ∀ i j, gA i ≠ gB j := by
    intro i j h
    exact (mem_sdiff.mp (hgB j)).2 (h ▸ hArange i)
  have hAC : ∀ i j, gA i ≠ gC j := by
    intro i j h
    have hc := card_triple_eq_three_iff.mp (hsize _ (hcross i 0 j))
    exact hc.2.1 h
  have hBC : ∀ i j, gB i ≠ gC j := by
    intro i j h
    have hc := card_triple_eq_three_iff.mp (hsize _ (hcross 0 i j))
    exact hc.2.2 h
  let val : (Fin 3 × Fin 7) → Fin n := fun x => ![gA x.2,gB x.2,gC x.2] x.1
  have hval : Function.Injective val := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    fin_cases i <;> fin_cases j
    · exact Prod.ext rfl (gA.injective h)
    · exact False.elim (hAB x y h)
    · exact False.elim (hAC x y h)
    · exact False.elim (hAB y x h.symm)
    · exact Prod.ext rfl (gB.injective h)
    · exact False.elim (hBC x y h)
    · exact False.elim (hAC y x h.symm)
    · exact False.elim (hBC y x h.symm)
    · exact Prod.ext rfl (gC.injective h)
  let f : (Fin 3 × Fin 7) ↪ Fin n := ⟨val,hval⟩
  apply expanded_six_of_template f (fun e => e ∈ E)
  · intro i
    fin_cases i
    · change {gA 0,gA 1,gA 2} ∈ E
      rw [hAe]; exact heA
    · change {gB 0,gB 1,gB 2} ∈ E
      rw [hBe]; exact heB
    · change {gC 0,gC 1,gC 2} ∈ E
      rw [hCe]; exact heC
  · exact hcross

end FiniteRamseyTuran


/- Our block-labelled-copy counting ingredient for arxiv-2311.01750.
Not a whole-root proof; no probabilistic oracle or native certificate. -/
namespace BlockAgreement
open Finset
variable {A B V : Type*}

noncomputable def vectorEmbedding (γ : (A × B) ↪ V) (f : A → B) : A ↪ V :=
  ⟨fun a => γ (a,f a), fun x y h => congrArg Prod.fst (γ.injective h)⟩

set_option maxHeartbeats 2000000 in
lemma block_subset [DecidableEq A] [DecidableEq V]
    (γ : (A × B) ↪ V) (f g : A → B) (S T : Finset A) :
    S.map (vectorEmbedding γ f) ⊆ T.map (vectorEmbedding γ g) ↔
      S ⊆ T ∧ ∀ x ∈ S, f x = g x := by
  constructor
  · intro h
    have hx : ∀ x ∈ S, x ∈ T ∧ f x = g x := by
      intro x hx
      obtain ⟨y,hy,heq⟩ := mem_map.mp (h (mem_map.mpr ⟨x,hx,rfl⟩))
      have hp : (y,g y) = (x,f x) := γ.injective heq
      have hyx : y = x := congrArg Prod.fst hp
      subst y
      exact ⟨hy, (congrArg Prod.snd hp).symm⟩
    exact ⟨fun x h => (hx x h).1, fun x h => (hx x h).2⟩
  · rintro ⟨hsub,heq⟩ x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨a,hsub ha, by change γ (a,g a) = γ (a,f a); rw [heq a ha]⟩

def agree [Fintype A] [DecidableEq B] (f g : A → B) : Finset A :=
  univ.filter fun a => f a = g a

set_option maxHeartbeats 2000000 in
lemma fibre_card_le [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (T : Finset A) :
    Fintype.card {g : A → B // agree f g = T} ≤
      (Fintype.card B) ^ (Fintype.card A - T.card) := by
  classical
  let rest : {g : A → B // agree f g = T} → (↥((univ : Finset A) \ T) → B) :=
    fun g x => g.1 x.1
  have hrest : Function.Injective rest := by
    intro g h heq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ T
    · have hg : f x = g.1 x := by
        have hmem : x ∈ agree f g.1 := by rw [g.2]; exact hx
        exact (mem_filter.mp hmem).2
      have hh : f x = h.1 x := by
        have hmem : x ∈ agree f h.1 := by rw [h.2]; exact hx
        exact (mem_filter.mp hmem).2
      exact hg.symm.trans hh
    · exact congrFun heq ⟨x, by simp [hx]⟩
  have hc := Fintype.card_le_of_injective rest hrest
  simpa only [Fintype.card_fun, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ T), card_univ] using hc

set_option maxHeartbeats 2000000 in
/-- Group a nonnegative weight by the exact agreement set, using the
restriction injection to bound each fibre. -/
theorem sum_weight_le [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (w : Finset A → ℝ) (hw : ∀ T, 0 ≤ w T) :
    (∑ g : A → B, w (agree f g)) ≤
      ∑ T : Finset A, (Fintype.card B : ℝ) ^ (Fintype.card A - T.card) * w T := by
  classical
  have hsplit : (∑ g : A → B, w (agree f g)) =
      ∑ T : Finset A, (Fintype.card {g : A → B // agree f g = T} : ℝ) * w T := by
    calc
      (∑ g : A → B, w (agree f g)) =
          ∑ g : A → B, ∑ T : Finset A, if agree f g = T then w T else 0 := by
        apply sum_congr rfl
        intro g hg
        simp
      _ = ∑ T : Finset A, ∑ g : A → B, if agree f g = T then w T else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro T hT
        rw [Fintype.card_subtype, card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro g hg
        split_ifs <;> simp
  rw [hsplit]
  apply sum_le_sum
  intro T hT
  apply mul_le_mul_of_nonneg_right _ (hw T)
  exact_mod_cast fibre_card_le f T


end BlockAgreement

/- Our labelled-copy overlap calculation. Generic Janson is credited separately;
this file supplies the target-specific block labels and exact intersections. -/
namespace RamseyCopyFamily
open Finset RamseyExpansionTemplate ExpandedSixOverlap BlockAgreement
open scoped Classical
abbrev W := CliqueVertex 6
abbrev Triple (n : ℕ) := {e : Finset (Fin n) // e.card = 3}

set_option maxHeartbeats 2000000 in
lemma expandedEdge_card (s : Pair 6) : (expandedEdge s).card = 3 := by
  simp [expandedEdge, s.property]

set_option maxHeartbeats 2000000 in
lemma expandedEdge_injective : Function.Injective (expandedEdge (t := 6)) := by
  intro s t h
  have hm : Sum.inr s ∈ expandedEdge t := h ▸ (by simp [expandedEdge])
  simpa [expandedEdge, Finset.mem_map] using hm

noncomputable def edgeOf {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    (f : W → Fin m) (s : Pair 6) : Triple n :=
  ⟨(expandedEdge s).map (vectorEmbedding γ f), by rw [card_map, expandedEdge_card]⟩

noncomputable def copy {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    (f : W → Fin m) : Finset (Triple n) := univ.image (edgeOf γ f)

set_option maxHeartbeats 2000000 in
lemma edgeOf_injective {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (f : W → Fin m) :
    Function.Injective (edgeOf γ f) := by
  intro s t h
  apply expandedEdge_injective
  apply (map_injective (vectorEmbedding γ f))
  exact congrArg Subtype.val h

set_option maxHeartbeats 2000000 in
lemma copy_card {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (f : W → Fin m) :
    (copy γ f).card = 15 := by
  rw [copy, card_image_of_injective _ (edgeOf_injective γ f), card_univ]
  simpa using (Fintype.card_congr pairEquiv).symm

set_option maxHeartbeats 2000000 in
lemma edgeOf_eq_iff {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    (f g : W → Fin m) (s t : Pair 6) :
    edgeOf γ f s = edgeOf γ g t ↔
      s = t ∧ expandedEdge s ⊆ agree f g := by
  constructor
  · intro h
    have hm := congrArg Subtype.val h
    have hst := (block_subset γ f g (expandedEdge s) (expandedEdge t)).mp
      (le_of_eq hm)
    have hts := (block_subset γ g f (expandedEdge t) (expandedEdge s)).mp
      (le_of_eq hm.symm)
    have heq : s = t := expandedEdge_injective (Subset.antisymm hst.1 hts.1)
    refine ⟨heq, ?_⟩
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, hst.2 x hx⟩
  · rintro ⟨rfl,hs⟩
    apply Subtype.ext
    apply Subset.antisymm
    · apply (block_subset γ f g _ _).mpr
      exact ⟨Subset.rfl, fun x hx => (mem_filter.mp (hs hx)).2⟩
    · apply (block_subset γ g f _ _).mpr
      exact ⟨Subset.rfl, fun x hx => (mem_filter.mp (hs hx)).2.symm⟩

set_option maxHeartbeats 2000000 in
lemma copy_inter {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (f g : W → Fin m) :
    copy γ f ∩ copy γ g = (completed (agree f g)).image (edgeOf γ f) := by
  ext e
  constructor
  · intro he
    obtain ⟨hf,hg⟩ := mem_inter.mp he
    obtain ⟨s,_,hs⟩ := mem_image.mp hf
    obtain ⟨t,_,ht⟩ := mem_image.mp hg
    have heq := (edgeOf_eq_iff γ f g s t).mp (hs.trans ht.symm)
    exact mem_image.mpr ⟨s, (mem_completed _ _).mpr heq.2, hs⟩
  · intro he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have heq := (edgeOf_eq_iff γ f g s s).mpr
      ⟨rfl, (mem_completed _ _).mp hs⟩
    apply mem_inter.mpr
    constructor
    · exact mem_image.mpr ⟨s,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨s,mem_univ _,heq.symm⟩

set_option maxHeartbeats 2000000 in
lemma copy_inter_card {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (f g : W → Fin m) :
    (copy γ f ∩ copy γ g).card = (completed (agree f g)).card := by
  rw [copy_inter, card_image_of_injective _ (edgeOf_injective γ f)]

set_option maxHeartbeats 2000000 in
lemma copy_union_card {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (f g : W → Fin m) :
    (copy γ f ∪ copy γ g).card = 30 - (completed (agree f g)).card := by
  have h := card_union_add_card_inter (copy γ f) (copy γ g)
  rw [copy_card, copy_card, copy_inter_card] at h
  omega

set_option maxHeartbeats 2000000 in
lemma nonempty_completed_of_not_disjoint {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    (f g : W → Fin m) (h : ¬ Disjoint (copy γ f) (copy γ g)) :
    (completed (agree f g)).Nonempty := by
  obtain ⟨e,hf,hg⟩ := not_disjoint_iff.mp h
  apply card_pos.mp
  rw [← copy_inter_card γ f g]
  exact card_pos.mpr ⟨e,mem_inter.mpr ⟨hf,hg⟩⟩

end RamseyCopyFamily

/-
Ingredient reuse, NOT a proof of arxiv-2311.01750.
Copyright (c) 2026 Troy Lee. Released under Apache-2.0.
From troyjlee/tcs-formalizations@55d7c9c11ee4, Sunflower/Robust.lean
and Sunflower/Janson.lean. Generic finite p-biased probability and Janson
only; no sunflower result and no proof of our target is reused.
Source: https://github.com/troyjlee/tcs-formalizations/tree/55d7c9c11ee4
Troy Lee's original names retained in namespace Sunflower.
Classical mathematical ingredient: Svante Janson's inequality, e.g.
Janson/Luczak/Rucinski, Random Graphs (Wiley 2000, scholarly book).
This adapter only selects declarations and replaces local imports.
-/

open Finset
namespace Sunflower
variable {α : Type*} [DecidableEq α]
noncomputable def pBiased (X : Finset α) (p : ℝ) (P : Finset α → Prop) : ℝ :=
  open scoped Classical in
  ∑ R ∈ X.powerset, if P R then p ^ R.card * (1 - p) ^ (X.card - R.card) else 0

set_option maxHeartbeats 2000000 in
/-- The `p`-biased weights sum to `1`: this is `(p + (1 - p))^{|X|} = 1`, read through
`Finset.prod_add`. -/
lemma sum_pBiasedWeight (X : Finset α) (p : ℝ) :
    ∑ R ∈ X.powerset, p ^ R.card * (1 - p) ^ (X.card - R.card) = 1 := by
  have h := Finset.prod_add (fun _ : α => p) (fun _ : α => 1 - p) X
  simp only [Finset.prod_const] at h
  have hp : p + (1 - p) = (1 : ℝ) := by ring
  rw [hp, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun R hR => ?_) h.symm
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR)]

set_option maxHeartbeats 2000000 in
/-- A `p`-biased probability and that of the negated predicate are complementary. -/
lemma pBiased_add_not (X : Finset α) (p : ℝ) (P : Finset α → Prop) :
    pBiased X p P + pBiased X p (fun R => ¬ P R) = 1 := by
  classical
  rw [pBiased, pBiased, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) (sum_pBiasedWeight X p)
  by_cases h : P R <;> simp [h]

set_option maxHeartbeats 2000000 in
omit [DecidableEq α] in
/-- Each `p`-biased weight is nonnegative when `0 ≤ p ≤ 1`. -/
lemma pBiasedWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset α) (n : ℕ) :
    0 ≤ p ^ R.card * (1 - p) ^ (n - R.card) :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

set_option maxHeartbeats 2000000 in
omit [DecidableEq α] in
lemma pBiased_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset α) (P : Finset α → Prop) :
    0 ≤ pBiased X p P := by
  classical
  refine Finset.sum_nonneg fun R _ => ?_
  by_cases h : P R
  · simpa [h] using pBiasedWeight_nonneg hp0 hp1 R X.card
  · simp [h]

set_option maxHeartbeats 2000000 in
omit [DecidableEq α] in
/-- Monotone in the predicate. -/
lemma pBiased_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset α) {P Q : Finset α → Prop}
    (h : ∀ R, P R → Q R) : pBiased X p P ≤ pBiased X p Q := by
  classical
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases hP : P R
  · rw [if_pos hP, if_pos (h R hP)]
  · rw [if_neg hP]
    by_cases hQ : Q R
    · rw [if_pos hQ]; exact pBiasedWeight_nonneg hp0 hp1 R X.card
    · rw [if_neg hQ]

/-! ## The `p`-biased weight, and monotone events

Generic vocabulary shared by every consumer of `pBiased` — the fixed-size bridge, the Janson
chain, and the Rao route alike. `wt` extends the weight by zero off `X.powerset`, which is
what makes log-supermodularity hold on all of `Finset α` when `Janson` feeds it to the four
functions theorem; here it is just a convenient closed form for `pBiased` sums. -/

/-- The `p`-biased weight of `R`, extended by zero off `X.powerset`. -/
noncomputable def wt (X : Finset α) (p : ℝ) (R : Finset α) : ℝ :=
  if R ⊆ X then p ^ R.card * (1 - p) ^ (X.card - R.card) else 0

set_option maxHeartbeats 2000000 in
lemma wt_of_subset {X : Finset α} {p : ℝ} {R : Finset α} (h : R ⊆ X) :
    wt X p R = p ^ R.card * (1 - p) ^ (X.card - R.card) := if_pos h

set_option maxHeartbeats 2000000 in
lemma wt_nonneg {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset α) :
    0 ≤ wt X p R := by
  rw [wt]
  split
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

set_option maxHeartbeats 2000000 in
/-- The weights sum to `1` over `X.powerset`. -/
lemma sum_wt (X : Finset α) (p : ℝ) : ∑ R ∈ X.powerset, wt X p R = 1 := by
  rw [← sum_pBiasedWeight X p]
  exact Finset.sum_congr rfl fun R hR => wt_of_subset (Finset.mem_powerset.mp hR)

/-- `P` is **increasing**: closed under supersets. -/
def Increasing (P : Finset α → Prop) : Prop := ∀ ⦃a b⦄, a ⊆ b → P a → P b

/-- `P` is **decreasing**: closed under subsets. -/
def Decreasing (P : Finset α → Prop) : Prop := ∀ ⦃a b⦄, a ⊆ b → P b → P a

set_option maxHeartbeats 2000000 in
lemma pBiased_eq_sum_wt (X : Finset α) (p : ℝ) (P : Finset α → Prop) [DecidablePred P] :
    pBiased X p P = ∑ R ∈ X.powerset, wt X p R * (if P R then (1 : ℝ) else 0) := by
  rw [pBiased]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [wt_of_subset (Finset.mem_powerset.mp hR)]
  split <;> ring


set_option maxHeartbeats 2000000 in
omit [DecidableEq α] in
/-- `pBiased` respects pointwise equivalence of events. -/
lemma pBiased_congr (X : Finset α) (p : ℝ) {P Q : Finset α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ R, P R ↔ Q R) :
    pBiased X p P = pBiased X p Q := by
  rw [pBiased, pBiased]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hP : P R
  · rw [if_pos hP, if_pos ((h R).mp hP)]
  · rw [if_neg hP, if_neg fun hc => hP ((h R).mpr hc)]

set_option maxHeartbeats 2000000 in
/-- Splitting a subset of `X` along `Y ⊆ X`: `R ↦ (R ∩ Y, R \ Y)` is a bijection from
`X.powerset` onto `Y.powerset ×ˢ (X \ Y).powerset`, with inverse `(A, B) ↦ A ∪ B`. -/
lemma sum_powerset_split {X Y : Finset α} (hY : Y ⊆ X) (F : Finset α → Finset α → ℝ) :
    ∑ R ∈ X.powerset, F (R ∩ Y) (R \ Y)
      = ∑ A ∈ Y.powerset, ∑ B ∈ (X \ Y).powerset, F A B := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun R => (R ∩ Y, R \ Y)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_powerset] at hR
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, fun x hx => ?_⟩
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hR hx.1, hx.2⟩
  · rintro ⟨A, B⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    rw [Finset.mem_powerset]
    exact Finset.union_subset (hq.1.trans hY) fun x hx => (Finset.mem_sdiff.mp (hq.2 hx)).1
  · intro R _
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  · rintro ⟨A, B⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    obtain ⟨hA, hB⟩ := hq
    have hBY : ∀ x ∈ B, x ∉ Y := fun x hx => (Finset.mem_sdiff.mp (hB hx)).2
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxY⟩ => hx.elim id fun hxB => absurd hxY (hBY x hxB),
        fun hx => ⟨Or.inl hx, hA hx⟩⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hxY⟩ => hx.elim (fun hxA => absurd (hA hxA) hxY) id,
        fun hx => ⟨Or.inr hx, hBY x hx⟩⟩
  · intro R _
    rfl

set_option maxHeartbeats 2000000 in
/-- The `p`-biased weight factorises along `Y ⊆ X`. -/
lemma wt_split {X Y : Finset α} (hY : Y ⊆ X) {p : ℝ} {R : Finset α} (hR : R ⊆ X) :
    wt X p R = wt Y p (R ∩ Y) * wt (X \ Y) p (R \ Y) := by
  have h1 : R ∩ Y ⊆ Y := Finset.inter_subset_right
  have h2 : R \ Y ⊆ X \ Y := fun x hx => by
    rw [Finset.mem_sdiff] at hx ⊢; exact ⟨hR hx.1, hx.2⟩
  rw [wt_of_subset hR, wt_of_subset h1, wt_of_subset h2]
  have hcR : (R \ Y).card + (R ∩ Y).card = R.card := Finset.card_sdiff_add_card_inter R Y
  have hcX : (X \ Y).card + Y.card = X.card := Finset.card_sdiff_add_card_eq_card hY
  have hb1 : (R ∩ Y).card ≤ Y.card := Finset.card_le_card h1
  have hb2 : (R \ Y).card ≤ (X \ Y).card := Finset.card_le_card h2
  have e1 : R.card = (R ∩ Y).card + (R \ Y).card := by omega
  have e2 : X.card - R.card
      = (Y.card - (R ∩ Y).card) + ((X \ Y).card - (R \ Y).card) := by omega
  rw [e2, e1, pow_add, pow_add]
  ring

set_option maxHeartbeats 2000000 in
/-- The probability that a fixed `Y ⊆ X` is contained in a `p`-biased random set is `p^|Y|`.
Proved by the splitting bijection: the `Y`-marginal forces `R ∩ Y = Y`, and the `X \ Y`
marginal sums to `1`. -/
lemma pBiased_superset {X Y : Finset α} (hY : Y ⊆ X) (p : ℝ) :
    pBiased X p (fun R => Y ⊆ R) = p ^ Y.card := by
  classical
  rw [pBiased_eq_sum_wt]
  have hiff : ∀ R : Finset α, Y ⊆ R ↔ R ∩ Y = Y := by
    intro R
    exact ⟨fun h => Finset.Subset.antisymm Finset.inter_subset_right
        (Finset.subset_inter h Finset.Subset.rfl),
      fun h x hx => by rw [← h] at hx; exact (Finset.mem_inter.mp hx).1⟩
  have h1 : ∑ R ∈ X.powerset, wt X p R * (if Y ⊆ R then (1 : ℝ) else 0)
      = ∑ R ∈ X.powerset, (wt Y p (R ∩ Y) * (if R ∩ Y = Y then (1 : ℝ) else 0))
          * wt (X \ Y) p (R \ Y) := by
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [wt_split hY (Finset.mem_powerset.mp hR)]
    by_cases h : Y ⊆ R
    · rw [if_pos h, if_pos ((hiff R).mp h)]; ring
    · rw [if_neg h, if_neg fun hc => h ((hiff R).mpr hc)]; ring
  rw [h1, sum_powerset_split hY fun A B =>
    (wt Y p A * (if A = Y then (1 : ℝ) else 0)) * wt (X \ Y) p B]
  have h2 : ∀ A : Finset α,
      (∑ B ∈ (X \ Y).powerset, (wt Y p A * (if A = Y then (1 : ℝ) else 0)) * wt (X \ Y) p B)
        = wt Y p A * (if A = Y then (1 : ℝ) else 0) := by
    intro A; rw [← Finset.mul_sum, sum_wt, mul_one]
  rw [Finset.sum_congr rfl fun A _ => h2 A]
  rw [Finset.sum_eq_single Y]
  · rw [if_pos rfl, mul_one, wt_of_subset (Finset.Subset.refl Y)]
    simp
  · intro A _ hA; rw [if_neg hA, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h

set_option maxHeartbeats 2000000 in
/-- Membership of a single element: `Pr[i ∈ T] = q`. -/
lemma pBiased_mem {ι : Type*} [DecidableEq ι] {V : Finset ι} {i : ι} (hi : i ∈ V) (q : ℝ) :
    pBiased V q (fun T => i ∈ T) = q := by
  have h := pBiased_superset (Finset.singleton_subset_iff.mpr hi) q
  rw [Finset.card_singleton, pow_one] at h
  exact Eq.trans (pBiased_congr V q (P := fun T => i ∈ T)
    (Q := fun T => ({i} : Finset ι) ⊆ T) fun T => Finset.singleton_subset_iff.symm) h

set_option maxHeartbeats 2000000 in
/-- Membership of two distinct elements: `Pr[i ∈ T ∧ j ∈ T] = q²`. -/
lemma pBiased_mem_pair {ι : Type*} [DecidableEq ι] {V : Finset ι} {i j : ι}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) (q : ℝ) :
    pBiased V q (fun T => i ∈ T ∧ j ∈ T) = q ^ 2 := by
  have hsub : ({i, j} : Finset ι) ⊆ V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rw [Finset.mem_singleton] at hx; exact hx ▸ hj
  have h := pBiased_superset hsub q
  rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton] at h
  exact Eq.trans (pBiased_congr V q (P := fun T => i ∈ T ∧ j ∈ T)
    (Q := fun T => ({i, j} : Finset ι) ⊆ T) fun T => by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]) h

open scoped FinsetFamily
set_option maxHeartbeats 2000000 in
lemma wt_mul_le {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : Finset α) :
    wt X p a * wt X p b ≤ wt X p (a ⊓ b) * wt X p (a ⊔ b) := by
  by_cases ha : a ⊆ X
  · by_cases hb : b ⊆ X
    · have hinter : a ⊓ b ⊆ X := by
        rw [Finset.inf_eq_inter]
        exact Finset.inter_subset_left.trans ha
      have hunion : a ⊔ b ⊆ X := by
        rw [Finset.sup_eq_union]
        exact Finset.union_subset ha hb
      rw [wt_of_subset ha, wt_of_subset hb, wt_of_subset hinter, wt_of_subset hunion,
        Finset.inf_eq_inter, Finset.sup_eq_union]
      -- the two exponent pairs agree, by `|a∩b| + |a∪b| = |a| + |b|`
      have hcards : (a ∩ b).card + (a ∪ b).card = a.card + b.card :=
        Finset.card_inter_add_card_union a b
      have hax : a.card ≤ X.card := Finset.card_le_card ha
      have hbx : b.card ≤ X.card := Finset.card_le_card hb
      have hux : (a ∪ b).card ≤ X.card := Finset.card_le_card hunion
      have hix : (a ∩ b).card ≤ X.card := Finset.card_le_card hinter
      have e1 : a.card + b.card = (a ∩ b).card + (a ∪ b).card := hcards.symm
      have e2 : (X.card - a.card) + (X.card - b.card)
          = (X.card - (a ∩ b).card) + (X.card - (a ∪ b).card) := by omega
      refine le_of_eq ?_
      calc p ^ a.card * (1 - p) ^ (X.card - a.card)
              * (p ^ b.card * (1 - p) ^ (X.card - b.card))
          = p ^ (a.card + b.card) * (1 - p) ^ ((X.card - a.card) + (X.card - b.card)) := by
            rw [pow_add, pow_add]; ring
        _ = p ^ ((a ∩ b).card + (a ∪ b).card)
              * (1 - p) ^ ((X.card - (a ∩ b).card) + (X.card - (a ∪ b).card)) := by
            rw [e1, e2]
        _ = p ^ (a ∩ b).card * (1 - p) ^ (X.card - (a ∩ b).card)
              * (p ^ (a ∪ b).card * (1 - p) ^ (X.card - (a ∪ b).card)) := by
            rw [pow_add, pow_add]; ring
    · have hb0 : wt X p b = 0 := by rw [wt, if_neg hb]
      rw [hb0, mul_zero]
      exact mul_nonneg (wt_nonneg hp0 hp1 _) (wt_nonneg hp0 hp1 _)
  · have ha0 : wt X p a = 0 := by rw [wt, if_neg ha]
    rw [ha0, zero_mul]
    exact mul_nonneg (wt_nonneg hp0 hp1 _) (wt_nonneg hp0 hp1 _)

/-! ## `X.powerset` is closed under the lattice operations -/

set_option maxHeartbeats 2000000 in
lemma infs_powerset_self (X : Finset α) : X.powerset ⊼ X.powerset = X.powerset := by
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_infs.mp hc
    rw [Finset.mem_powerset] at ha hb ⊢
    rw [Finset.inf_eq_inter]
    exact Finset.inter_subset_left.trans ha
  · intro a ha
    exact Finset.mem_infs.mpr ⟨a, ha, a, ha, inf_idem a⟩

set_option maxHeartbeats 2000000 in
lemma sups_powerset_self (X : Finset α) : X.powerset ⊻ X.powerset = X.powerset := by
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sups.mp hc
    rw [Finset.mem_powerset] at ha hb ⊢
    rw [Finset.sup_eq_union]
    exact Finset.union_subset ha hb
  · intro a ha
    exact Finset.mem_sups.mpr ⟨a, ha, a, ha, sup_idem a⟩

/-! ## Harris / FKG for the `p`-biased measure

`Increasing`, `Decreasing`, and `pBiased_eq_sum_wt` also live in `Sunflower.Robust`. -/

/-! ### Generic facts about `pBiased` -/

set_option maxHeartbeats 2000000 in
lemma pBiased_true (X : Finset α) (p : ℝ) : pBiased X p (fun _ => True) = 1 := by
  rw [pBiased_eq_sum_wt]
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) (sum_wt X p)
  simp

set_option maxHeartbeats 2000000 in
lemma pBiased_le_one {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset α → Prop) [DecidablePred P] : pBiased X p P ≤ 1 := by
  rw [← pBiased_true X p]
  exact pBiased_mono hp0 hp1 X fun _ _ => trivial

set_option maxHeartbeats 2000000 in
omit [DecidableEq α] in
/-- Splitting an event along another. -/
lemma pBiased_split (X : Finset α) (p : ℝ) (P Q : Finset α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    pBiased X p P
      = pBiased X p (fun R => P R ∧ Q R) + pBiased X p (fun R => P R ∧ ¬ Q R) := by
  rw [pBiased, pBiased, pBiased, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hP : P R <;> by_cases hQ : Q R <;> simp [hP, hQ]

set_option maxHeartbeats 2000000 in
/-- **Union bound**, in the form the Janson step needs. -/
lemma pBiased_and_exists_le_sum {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (U : Finset α → Prop) (f : ι → Finset α → Prop)
    [DecidablePred U] [∀ i, DecidablePred (f i)] :
    pBiased X p (fun R => U R ∧ ∃ i ∈ s, f i R)
      ≤ ∑ i ∈ s, pBiased X p (fun R => U R ∧ f i R) := by
  classical
  have hswap : ∑ i ∈ s, pBiased X p (fun R => U R ∧ f i R)
      = ∑ R ∈ X.powerset, wt X p R
          * ∑ i ∈ s, (if U R ∧ f i R then (1 : ℝ) else 0) := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ s) => pBiased_eq_sum_wt X p (fun R => U R ∧ f i R),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun R _ => by rw [Finset.mul_sum]
  rw [pBiased_eq_sum_wt, hswap]
  refine Finset.sum_le_sum fun R _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg hp0 hp1 R)
  by_cases hU : U R
  · by_cases hex : ∃ i ∈ s, f i R
    · obtain ⟨i, his, hfi⟩ := hex
      calc (if U R ∧ ∃ i ∈ s, f i R then (1 : ℝ) else 0)
          = (if U R ∧ f i R then (1 : ℝ) else 0) := by
            rw [if_pos ⟨hU, ⟨i, his, hfi⟩⟩, if_pos ⟨hU, hfi⟩]
        _ ≤ ∑ j ∈ s, (if U R ∧ f j R then (1 : ℝ) else 0) :=
            Finset.single_le_sum
              (f := fun j => if U R ∧ f j R then (1 : ℝ) else 0)
              (fun j _ => by positivity) his
    · rw [if_neg (fun h => hex h.2)]
      exact Finset.sum_nonneg fun j _ => by split <;> norm_num
  · rw [if_neg (fun h => hU h.1)]
    exact Finset.sum_nonneg fun j _ => by split <;> norm_num

set_option maxHeartbeats 2000000 in
/-- **Harris' inequality (FKG) for the `p`-biased measure**: two increasing events are
positively correlated.

Proved from the Ahlswede–Daykin four functions theorem applied with `𝒜 = ℬ = X.powerset`,
using log-modularity of the weight (`wt_mul_le`) and closure of the powerset under `∩`, `∪`. -/
theorem pBiased_mul_le_pBiased_and {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Finset α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Increasing P) (hQ : Increasing Q) :
    pBiased X p P * pBiased X p Q ≤ pBiased X p (fun R => P R ∧ Q R) := by
  classical
  set f₁ : Finset α → ℝ := fun R => wt X p R * (if P R then (1 : ℝ) else 0) with hf₁
  set f₂ : Finset α → ℝ := fun R => wt X p R * (if Q R then (1 : ℝ) else 0) with hf₂
  set f₃ : Finset α → ℝ := fun R => wt X p R with hf₃
  set f₄ : Finset α → ℝ := fun R =>
    wt X p R * ((if P R then (1 : ℝ) else 0) * (if Q R then (1 : ℝ) else 0)) with hf₄
  have hind : ∀ (S : Finset α → Prop) [DecidablePred S] (R : Finset α),
      (0 : ℝ) ≤ (if S R then (1 : ℝ) else 0) := by
    intro S _ R; split <;> norm_num
  have h₁ : 0 ≤ f₁ := fun R => mul_nonneg (wt_nonneg hp0 hp1 R) (hind P R)
  have h₂ : 0 ≤ f₂ := fun R => mul_nonneg (wt_nonneg hp0 hp1 R) (hind Q R)
  have h₃ : 0 ≤ f₃ := fun R => wt_nonneg hp0 hp1 R
  have h₄ : 0 ≤ f₄ := fun R =>
    mul_nonneg (wt_nonneg hp0 hp1 R) (mul_nonneg (hind P R) (hind Q R))
  have hkey : ∀ a b : Finset α, f₁ a * f₂ b ≤ f₃ (a ⊓ b) * f₄ (a ⊔ b) := by
    intro a b
    by_cases hPa : P a
    · by_cases hQb : Q b
      · have hPab : P (a ⊔ b) := hP (by rw [Finset.sup_eq_union]; exact Finset.subset_union_left) hPa
        have hQab : Q (a ⊔ b) := hQ (by rw [Finset.sup_eq_union]; exact Finset.subset_union_right) hQb
        simp only [hf₁, hf₂, hf₃, hf₄, if_pos hPa, if_pos hQb, if_pos hPab, if_pos hQab,
          mul_one]
        exact wt_mul_le hp0 hp1 a b
      · simp only [hf₁, hf₂, if_neg hQb, mul_zero]
        exact mul_nonneg (h₃ _) (h₄ _)
    · simp only [hf₁, if_neg hPa, mul_zero, zero_mul]
      exact mul_nonneg (h₃ _) (h₄ _)
  have hff := four_functions_theorem f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hkey X.powerset X.powerset
  rw [infs_powerset_self, sups_powerset_self] at hff
  rw [pBiased_eq_sum_wt, pBiased_eq_sum_wt, pBiased_eq_sum_wt]
  refine le_trans hff (le_of_eq ?_)
  rw [show (∑ R ∈ X.powerset, f₃ R) = 1 from sum_wt X p, one_mul]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [hf₄]
  by_cases hPR : P R <;> by_cases hQR : Q R <;> simp [hPR, hQR]

set_option maxHeartbeats 2000000 in
/-- **Harris' inequality, mixed form**: an increasing and a decreasing event are negatively
correlated. This is the form Janson's inequality consumes (`Aᵢ` increasing, `⋂ⱼ ¬Aⱼ`
decreasing). -/
theorem pBiased_and_le_mul {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Finset α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Increasing P) (hQ : Decreasing Q) :
    pBiased X p (fun R => P R ∧ Q R) ≤ pBiased X p P * pBiased X p Q := by
  classical
  -- apply the increasing case to `P` and `¬Q`
  have hnQ : Increasing (fun R => ¬ Q R) := fun a b hab hna hQb => hna (hQ hab hQb)
  have hharris := pBiased_mul_le_pBiased_and (X := X) (p := p) hp0 hp1 hP hnQ
  -- `Pr[P] = Pr[P ∧ Q] + Pr[P ∧ ¬Q]` and `Pr[Q] + Pr[¬Q] = 1`
  have hsplitP : pBiased X p P
      = pBiased X p (fun R => P R ∧ Q R) + pBiased X p (fun R => P R ∧ ¬ Q R) := by
    rw [pBiased, pBiased, pBiased, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hPR : P R <;> by_cases hQR : Q R <;> simp [hPR, hQR]
  have hQsum := pBiased_add_not X p Q
  have hQle : pBiased X p (fun R => ¬ Q R) = 1 - pBiased X p Q := by linarith
  rw [hQle] at hharris
  nlinarith [hharris, hsplitP, pBiased_nonneg hp0 hp1 X (fun R => P R ∧ ¬ Q R)]

/-! ## Step 2: independence on disjoint coordinates

If `P` is determined by `R ∩ Y` and `Q` by `R \ Y`, then `P` and `Q` are independent under
the `p`-biased measure. The proof is the bijection `R ↦ (R ∩ Y, R \ Y)` from `X.powerset` to
`Y.powerset ×ˢ (X \ Y).powerset`, under which the weight factorises (`wt_split`). -/

set_option maxHeartbeats 2000000 in
/-- **Independence on disjoint coordinates.** If the event `P` is determined by `R ∩ Y` and
`Q` by `R \ Y`, then `Pr[P ∧ Q] = Pr[P]·Pr[Q]`.

This is step 2 of the Janson route: in the telescoping product, `Aᵢ = [Sᵢ ⊆ R]` is
determined by `R ∩ Sᵢ`, and the conjunction of the `¬Aⱼ` for `Sⱼ` disjoint from `Sᵢ` is
determined by `R \ Sᵢ`. -/
theorem pBiased_and_of_indep {X Y : Finset α} (hY : Y ⊆ X) {p : ℝ}
    {P Q : Finset α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ R, P R ↔ P (R ∩ Y)) (hQ : ∀ R, Q R ↔ Q (R \ Y)) :
    pBiased X p (fun R => P R ∧ Q R) = pBiased X p P * pBiased X p Q := by
  classical
  have key : ∀ F₁ F₂ : Finset α → ℝ,
      ∑ R ∈ X.powerset, F₁ (R ∩ Y) * F₂ (R \ Y)
        = (∑ A ∈ Y.powerset, F₁ A) * ∑ B ∈ (X \ Y).powerset, F₂ B := by
    intro F₁ F₂
    rw [sum_powerset_split hY fun A B => F₁ A * F₂ B, Finset.sum_mul_sum]
  have hA1 : ∑ A ∈ Y.powerset, wt Y p A = 1 := sum_wt _ _
  have hB1 : ∑ B ∈ (X \ Y).powerset, wt (X \ Y) p B = 1 := sum_wt _ _
  -- the conjunction factorises
  have e1 : pBiased X p (fun R => P R ∧ Q R)
      = (∑ A ∈ Y.powerset, wt Y p A * (if P A then (1 : ℝ) else 0))
        * ∑ B ∈ (X \ Y).powerset, wt (X \ Y) p B * (if Q B then (1 : ℝ) else 0) := by
    rw [pBiased_eq_sum_wt, ← key (fun A => wt Y p A * (if P A then (1 : ℝ) else 0))
      fun B => wt (X \ Y) p B * (if Q B then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [wt_split hY (Finset.mem_powerset.mp hR)]
    by_cases hPR : P R
    · have hPi : P (R ∩ Y) := (hP R).mp hPR
      by_cases hQR : Q R
      · have hQi : Q (R \ Y) := (hQ R).mp hQR
        simp [hPR, hQR, hPi, hQi]
      · have hQi : ¬ Q (R \ Y) := fun hh => hQR ((hQ R).mpr hh)
        simp [hPR, hQR, hPi, hQi]
    · have hPi : ¬ P (R ∩ Y) := fun hh => hPR ((hP R).mpr hh)
      simp [hPR, hPi]
  -- the two marginals
  have e2 : pBiased X p P
      = ∑ A ∈ Y.powerset, wt Y p A * (if P A then (1 : ℝ) else 0) := by
    have h := key (fun A => wt Y p A * (if P A then (1 : ℝ) else 0)) fun B => wt (X \ Y) p B
    rw [hB1, mul_one] at h
    rw [pBiased_eq_sum_wt, ← h]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [wt_split hY (Finset.mem_powerset.mp hR)]
    by_cases hPR : P R
    · have hPi : P (R ∩ Y) := (hP R).mp hPR
      simp [hPR, hPi]
    · have hPi : ¬ P (R ∩ Y) := fun hh => hPR ((hP R).mpr hh)
      simp [hPR, hPi]
  have e3 : pBiased X p Q
      = ∑ B ∈ (X \ Y).powerset, wt (X \ Y) p B * (if Q B then (1 : ℝ) else 0) := by
    have h := key (fun A => wt Y p A) fun B => wt (X \ Y) p B * (if Q B then (1 : ℝ) else 0)
    rw [hA1, one_mul] at h
    rw [pBiased_eq_sum_wt, ← h]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [wt_split hY (Finset.mem_powerset.mp hR)]
    by_cases hQR : Q R
    · have hQi : Q (R \ Y) := (hQ R).mp hQR
      simp [hQR, hQi]
    · have hQi : ¬ Q (R \ Y) := fun hh => hQR ((hQ R).mpr hh)
      simp [hQR, hQi]
  rw [e1, e2, e3]

/-! ## Step 3: basic Janson

The events are `Aᵢ R = [S i ⊆ R]` for `S : Fin n → Finset α`, linearly ordered by the index.
Everything is carried out for an arbitrary sub-collection `T : Finset (Fin n)` — the extended
form in step 4 averages over a random such `T`, so the restricted version is what it needs.

Division-free: instead of conditional probabilities we induct on the multiplicative form
`Pr[C ∧ ¬Aₖ] ≤ Pr[C] · (1 − Pr[Aₖ] + ∑_{j ∈ Depₖ} Pr[Aₖ ∧ Aⱼ])`, which degenerates correctly
when `Pr[C] = 0`. -/

variable {n : ℕ}

/-- The event that no set indexed by `T` below `k` is contained in `R`. -/
def NoneBelow (S : Fin n → Finset α) (T : Finset (Fin n)) (k : ℕ) (R : Finset α) : Prop :=
  ∀ j : Fin n, j ∈ T → (j : ℕ) < k → ¬ (S j ⊆ R)

instance (S : Fin n → Finset α) (T : Finset (Fin n)) (k : ℕ) :
    DecidablePred (NoneBelow S T k) :=
  fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- The indices of `T` below `k` whose set meets `S k'` — the "dependent" predecessors. -/
def depBelow (S : Fin n → Finset α) (T : Finset (Fin n)) (k : ℕ) (k' : Fin n) :
    Finset (Fin n) :=
  T.filter fun j => (j : ℕ) < k ∧ ¬ Disjoint (S j) (S k')

/-- The Janson factor at index `k'`, with predecessors taken from `T` below `k`. -/
noncomputable def jansonFactor (X : Finset α) (p : ℝ) (S : Fin n → Finset α)
    (T : Finset (Fin n)) (k : ℕ) (k' : Fin n) : ℝ :=
  1 - pBiased X p (fun R => S k' ⊆ R)
    + ∑ j ∈ depBelow S T k k', pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R)

set_option maxHeartbeats 2000000 in
lemma jansonFactor_nonneg {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Fin n → Finset α) (T : Finset (Fin n)) (k : ℕ) (k' : Fin n) :
    0 ≤ jansonFactor X p S T k k' := by
  have h1 : pBiased X p (fun R => S k' ⊆ R) ≤ 1 := pBiased_le_one hp0 hp1 _
  have h2 : 0 ≤ ∑ j ∈ depBelow S T k k', pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R) :=
    Finset.sum_nonneg fun j _ => pBiased_nonneg hp0 hp1 _ _
  rw [jansonFactor]; linarith

set_option maxHeartbeats 2000000 in
/-- **The Janson step.** `Pr[C ∧ ¬Aₖ] ≤ Pr[C] · (1 − Pr[Aₖ] + ∑_{dep} Pr[Aₖ ∧ Aⱼ])`.

Split the predecessors of `k` into those disjoint from `S k` — giving a decreasing event `E`
independent of `Aₖ`, by `pBiased_and_of_indep` — and the rest, bounded by a union bound with
each term controlled by `pBiased_and_le_mul` (`Aₖ ∧ Aⱼ` increasing, `E` decreasing). Then
`Pr[C] ≤ Pr[E]`, and a sign split on the bracket. -/
theorem janson_step {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) (T : Finset (Fin n)) (k : ℕ) (k' : Fin n)
    (hk'T : k' ∈ T) (hk : (k' : ℕ) = k) :
    pBiased X p (NoneBelow S T (k + 1))
      ≤ pBiased X p (NoneBelow S T k) * jansonFactor X p S T k k' := by
  classical
  set E : Finset α → Prop :=
    fun R => ∀ j : Fin n, j ∈ T → (j : ℕ) < k → Disjoint (S j) (S k') → ¬ (S j ⊆ R) with hEdef
  set A : Finset α → Prop := fun R => S k' ⊆ R with hAdef
  have hEdec : Decreasing E :=
    fun a b hab hEb j hjT hj hd hsub => hEb j hjT hj hd (hsub.trans hab)
  have hCE : ∀ R, NoneBelow S T k R → E R := fun R hC j hjT hj _ => hC j hjT hj
  have hsucc : ∀ R, NoneBelow S T (k + 1) R ↔ (NoneBelow S T k R ∧ ¬ A R) := by
    intro R
    constructor
    · exact fun h => ⟨fun j hjT hj => h j hjT (by omega), h k' hk'T (by omega)⟩
    · rintro ⟨h1, h2⟩ j hjT hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact h1 j hjT hlt
      · have hjk : j = k' := Fin.ext (by omega)
        rw [hjk]; exact h2
  have hEA : pBiased X p (fun R => A R ∧ E R) = pBiased X p A * pBiased X p E := by
    refine pBiased_and_of_indep (hS k') (fun R => ?_) (fun R => ?_)
    · rw [hAdef]
      exact ⟨fun h => Finset.subset_inter h le_rfl, fun h => h.trans Finset.inter_subset_left⟩
    · rw [hEdef]
      refine ⟨fun h j hjT hj hd hsub => h j hjT hj hd (hsub.trans Finset.sdiff_subset), ?_⟩
      intro h j hjT hj hd hsub
      refine h j hjT hj hd fun x hx => ?_
      rw [Finset.mem_sdiff]
      exact ⟨hsub hx, fun hxk => (Finset.disjoint_left.mp hd) hx hxk⟩
  have hsplitEA := pBiased_split X p (fun R => A R ∧ E R)
    (fun R => ∀ j ∈ depBelow S T k k', ¬ (S j ⊆ R))
  have hub : pBiased X p (fun R => (A R ∧ E R) ∧ ¬ ∀ j ∈ depBelow S T k k', ¬ (S j ⊆ R))
      ≤ ∑ j ∈ depBelow S T k k', pBiased X p (fun R => (A R ∧ E R) ∧ S j ⊆ R) := by
    refine le_trans (le_of_eq (pBiased_congr X p ?_)) (pBiased_and_exists_le_sum hp0 hp1
      (depBelow S T k k') (fun R => A R ∧ E R) fun j R => S j ⊆ R)
    intro R
    constructor
    · rintro ⟨hAE, hne⟩
      refine ⟨hAE, ?_⟩
      by_contra hc
      exact hne fun j hj hsub => hc ⟨j, hj, hsub⟩
    · rintro ⟨hAE, j, hj, hsub⟩
      exact ⟨hAE, fun hall => hall j hj hsub⟩
  have hterm : ∀ j ∈ depBelow S T k k',
      pBiased X p (fun R => (A R ∧ E R) ∧ S j ⊆ R)
        ≤ pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R) * pBiased X p E := by
    intro j _
    have hinc : Increasing (fun R => S k' ⊆ R ∧ S j ⊆ R) :=
      fun a b hab h => ⟨h.1.trans hab, h.2.trans hab⟩
    refine le_trans (le_of_eq (pBiased_congr X p fun R => ?_))
      (pBiased_and_le_mul hp0 hp1 hinc hEdec)
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hCA : pBiased X p E * (pBiased X p A
        - ∑ j ∈ depBelow S T k k', pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R))
      ≤ pBiased X p (fun R => NoneBelow S T k R ∧ A R) := by
    have hmono : pBiased X p (fun R => (A R ∧ E R) ∧ ∀ j ∈ depBelow S T k k', ¬ (S j ⊆ R))
        ≤ pBiased X p (fun R => NoneBelow S T k R ∧ A R) := by
      refine pBiased_mono hp0 hp1 X fun R hR => ?_
      obtain ⟨⟨hA, hE⟩, hB⟩ := hR
      refine ⟨fun j hjT hj => ?_, hA⟩
      by_cases hd : Disjoint (S j) (S k')
      · exact hE j hjT hj hd
      · exact hB j (Finset.mem_filter.mpr ⟨hjT, hj, hd⟩)
    have hsum : ∑ j ∈ depBelow S T k k', pBiased X p (fun R => (A R ∧ E R) ∧ S j ⊆ R)
        ≤ (∑ j ∈ depBelow S T k k', pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R))
            * pBiased X p E := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    rw [hEA] at hsplitEA
    nlinarith [hsplitEA, hub, hsum, hmono]
  have hCleE : pBiased X p (NoneBelow S T k) ≤ pBiased X p E := pBiased_mono hp0 hp1 X hCE
  have hCnn : 0 ≤ pBiased X p (NoneBelow S T k) := pBiased_nonneg hp0 hp1 _ _
  have hsplitC := pBiased_split X p (NoneBelow S T k) A
  have hgoal : pBiased X p (fun R => NoneBelow S T k R ∧ ¬ A R)
      ≤ pBiased X p (NoneBelow S T k) * jansonFactor X p S T k k' := by
    set Tv : ℝ := pBiased X p A
      - ∑ j ∈ depBelow S T k k', pBiased X p (fun R => S k' ⊆ R ∧ S j ⊆ R) with hTv
    have hfac : jansonFactor X p S T k k' = 1 - Tv := by rw [jansonFactor, hTv, hAdef]; ring
    rcases le_or_gt 0 Tv with hTpos | hTneg
    · have hkey : pBiased X p (NoneBelow S T k) * Tv
          ≤ pBiased X p (fun R => NoneBelow S T k R ∧ A R) :=
        le_trans (mul_le_mul_of_nonneg_right hCleE hTpos) hCA
      rw [hfac]; nlinarith [hsplitC]
    · have hle : pBiased X p (fun R => NoneBelow S T k R ∧ ¬ A R)
          ≤ pBiased X p (NoneBelow S T k) :=
        pBiased_mono hp0 hp1 X fun R hR => hR.1
      rw [hfac]; nlinarith
  exact le_trans (le_of_eq (pBiased_congr X p hsucc)) hgoal

set_option maxHeartbeats 2000000 in
/-- **Janson's inequality, product form**, over an arbitrary sub-collection `T`. -/
theorem janson_prod {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) (T : Finset (Fin n)) :
    ∀ k : ℕ, k ≤ n →
      pBiased X p (NoneBelow S T k)
        ≤ ∏ i ∈ T.filter fun i : Fin n => (i : ℕ) < k, jansonFactor X p S T (i : ℕ) i := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : pBiased X p (NoneBelow S T 0) = 1 := by
      have hcg : pBiased X p (NoneBelow S T 0) = pBiased X p (fun _ : Finset α => True) :=
        pBiased_congr X p fun R =>
          ⟨fun _ => trivial, fun _ j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      rw [hcg, pBiased_true]
    rw [h0]
    have hemptyf : (T.filter fun i : Fin n => (i : ℕ) < 0) = ∅ := by ext i; simp
    rw [hemptyf, Finset.prod_empty]
  | succ k ih =>
    intro hkn
    have hk' : k < n := by omega
    set k' : Fin n := ⟨k, hk'⟩ with hk'def
    have hkval : (k' : ℕ) = k := by rw [hk'def]
    by_cases hk'T : k' ∈ T
    · have hstep := janson_step hp0 hp1 hS T k k' hk'T hkval
      have hprod : (T.filter fun i : Fin n => (i : ℕ) < k + 1)
          = insert k' (T.filter fun i : Fin n => (i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiT, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inr ⟨hiT, h⟩
          · exact Or.inl (Fin.ext (by omega))
        · rintro (rfl | ⟨hiT, h⟩)
          · exact ⟨hk'T, by omega⟩
          · exact ⟨hiT, by omega⟩
      have hnotmem : k' ∉ T.filter fun i : Fin n => (i : ℕ) < k := by simp [hkval]
      rw [hprod, Finset.prod_insert hnotmem]
      calc pBiased X p (NoneBelow S T (k + 1))
          ≤ pBiased X p (NoneBelow S T k) * jansonFactor X p S T k k' := hstep
        _ ≤ (∏ i ∈ T.filter fun i : Fin n => (i : ℕ) < k, jansonFactor X p S T (i : ℕ) i)
              * jansonFactor X p S T k k' :=
            mul_le_mul_of_nonneg_right (ih (by omega))
              (jansonFactor_nonneg hp0 hp1 S T k k')
        _ = jansonFactor X p S T (k' : ℕ) k'
              * ∏ i ∈ T.filter fun i : Fin n => (i : ℕ) < k, jansonFactor X p S T (i : ℕ) i := by
            rw [hkval]; ring
    · -- the new index is not in `T`: nothing changes
      have hev : pBiased X p (NoneBelow S T (k + 1)) = pBiased X p (NoneBelow S T k) := by
        refine pBiased_congr X p fun R => ⟨fun h j hjT hj => h j hjT (by omega), ?_⟩
        intro h j hjT hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact h j hjT hlt
        · exact absurd (show j = k' from Fin.ext (by omega)) fun hjk => hk'T (hjk ▸ hjT)
      have hf : (T.filter fun i : Fin n => (i : ℕ) < k + 1)
          = T.filter fun i : Fin n => (i : ℕ) < k := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiT, hi⟩
          refine ⟨hiT, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact h
          · exact absurd (show i = k' from Fin.ext (by omega)) fun hik => hk'T (hik ▸ hiT)
        · rintro ⟨hiT, hi⟩; exact ⟨hiT, by omega⟩
      rw [hev, hf]
      exact ih (by omega)

set_option maxHeartbeats 2000000 in
/-- **Janson's inequality (basic form)**, over a sub-collection `T`:
`Pr[⋀_{i∈T} ¬Aᵢ] ≤ exp(−μ_T + Δ_T)`. -/
theorem janson_on {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) (T : Finset (Fin n)) :
    pBiased X p (fun R => ∀ i ∈ T, ¬ (S i ⊆ R))
      ≤ Real.exp (- (∑ i ∈ T, pBiased X p (fun R => S i ⊆ R))
          + ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i,
              pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) := by
  classical
  have hfilter : (T.filter fun i : Fin n => (i : ℕ) < n) = T := by
    ext i; simp
  have h1 : pBiased X p (fun R => ∀ i ∈ T, ¬ (S i ⊆ R)) = pBiased X p (NoneBelow S T n) :=
    pBiased_congr X p fun R => ⟨fun h j hjT _ => h j hjT, fun h j hjT => h j hjT j.isLt⟩
  have h2 := janson_prod hp0 hp1 hS T n le_rfl
  rw [hfilter] at h2
  rw [h1]
  refine le_trans h2 ?_
  set a : Fin n → ℝ := fun i => pBiased X p (fun R => S i ⊆ R) with ha
  set b : Fin n → ℝ := fun i => ∑ j ∈ depBelow S T (i : ℕ) i,
    pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R) with hb
  have hstep : ∀ i : Fin n, jansonFactor X p S T (i : ℕ) i ≤ Real.exp (b i - a i) := by
    intro i
    have hfac : jansonFactor X p S T (i : ℕ) i = (b i - a i) + 1 := by
      rw [jansonFactor, ha, hb]; ring
    rw [hfac]
    exact Real.add_one_le_exp _
  calc ∏ i ∈ T, jansonFactor X p S T (i : ℕ) i
      ≤ ∏ i ∈ T, Real.exp (b i - a i) :=
        Finset.prod_le_prod (fun i _ => jansonFactor_nonneg hp0 hp1 S T _ i) fun i _ => hstep i
    _ = Real.exp (∑ i ∈ T, (b i - a i)) := (Real.exp_sum _ _).symm
    _ = Real.exp (- (∑ i ∈ T, a i) + ∑ i ∈ T, b i) := by
        congr 1
        rw [Finset.sum_sub_distrib]
        ring

set_option maxHeartbeats 2000000 in
/-- **Janson's inequality (basic form)**, over the whole family. -/
theorem janson {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) :
    pBiased X p (fun R => ∀ i : Fin n, ¬ (S i ⊆ R))
      ≤ Real.exp (- (∑ i : Fin n, pBiased X p (fun R => S i ⊆ R))
          + ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
              pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) := by
  have h := janson_on hp0 hp1 hS (Finset.univ : Finset (Fin n))
  refine le_trans (le_of_eq (pBiased_congr X p fun R => ?_)) h
  exact ⟨fun hh j _ => hh j, fun hh j => hh j (Finset.mem_univ j)⟩

/-! ## Step 4: extended Janson

The standard route (Alon–Spencer): apply basic Janson to a *random* sub-collection `T`,
including each index independently with probability `q`. Then `E[μ_T] = q·μ` and
`E[Δ_T] = q²·Δ`, so some `T` achieves `−μ_T + Δ_T ≤ −qμ + q²Δ`.

The random sub-collection is itself a `p`-biased set — on the index type `Fin n` — so the
whole averaging reuses `wt`, `pBiased_mem` and `pBiased_mem_pair` with ground set `univ`.

We state the `q`-parameterised bound (`janson_ext_q`), which is division-free, and derive the
optimised `exp(−μ²/(4Δ))` from it. -/

set_option maxHeartbeats 2000000 in
/-- A weighted average is attained from below: some `T` is at least as good as the mean. -/
lemma exists_le_of_wt_avg {ι : Type*} [DecidableEq ι] (V : Finset ι) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Finset ι → ℝ) {M : ℝ}
    (h : ∑ T ∈ V.powerset, wt V q T * f T = M) :
    ∃ T ∈ V.powerset, f T ≤ M := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ T ∈ V.powerset, wt V q T * M < ∑ T ∈ V.powerset, wt V q T * f T := by
    refine Finset.sum_lt_sum (fun T hT => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hcon T hT).le (wt_nonneg hq0 hq1 T)
    · -- some set carries positive weight, since the weights sum to `1`
      by_contra hall
      push Not at hall
      have : ∑ T ∈ V.powerset, wt V q T * M = ∑ T ∈ V.powerset, wt V q T * f T := by
        refine Finset.sum_congr rfl fun T hT => ?_
        exact le_antisymm (mul_le_mul_of_nonneg_left (hcon T hT).le (wt_nonneg hq0 hq1 T))
          (hall T hT)
      have hpos : (0 : ℝ) < ∑ T ∈ V.powerset, wt V q T * (f T - M) := by
        have hne : ∑ T ∈ V.powerset, wt V q T = 1 := sum_wt V q
        by_contra hle
        push Not at hle
        have : ∑ T ∈ V.powerset, wt V q T * (f T - M) = 0 := by
          refine le_antisymm hle (Finset.sum_nonneg fun T hT => ?_)
          exact mul_nonneg (wt_nonneg hq0 hq1 T) (by linarith [hcon T hT])
        have hzero : ∀ T ∈ V.powerset, wt V q T * (f T - M) = 0 := by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun T hT =>
            mul_nonneg (wt_nonneg hq0 hq1 T) (by linarith [hcon T hT])).mp this
        have : ∀ T ∈ V.powerset, wt V q T = 0 := by
          intro T hT
          rcases mul_eq_zero.mp (hzero T hT) with h1 | h2
          · exact h1
          · exact absurd h2 (by linarith [hcon T hT])
        rw [Finset.sum_congr rfl this, Finset.sum_const_zero] at hne
        exact absurd hne (by norm_num)
      have hrw : ∑ T ∈ V.powerset, wt V q T * (f T - M)
          = (∑ T ∈ V.powerset, wt V q T * f T) - ∑ T ∈ V.powerset, wt V q T * M := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun T _ => by ring
      rw [hrw, ← this] at hpos
      linarith
  rw [← Finset.sum_mul, sum_wt, one_mul, h] at hsum
  exact absurd hsum (lt_irrefl M)

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Extended Janson, `q`-form.** For every `q ∈ [0,1]`,
`Pr[⋀ᵢ ¬Aᵢ] ≤ exp(−q·μ + q²·Δ)`. Division-free; the optimised form follows by choosing `q`. -/
theorem janson_ext_q {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pBiased X p (fun R => ∀ i : Fin n, ¬ (S i ⊆ R))
      ≤ Real.exp (- (q * ∑ i : Fin n, pBiased X p (fun R => S i ⊆ R))
          + q ^ 2 * ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
              pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) := by
  classical
  set a : Fin n → ℝ := fun i => pBiased X p (fun R => S i ⊆ R) with ha
  set c : Fin n → Fin n → ℝ := fun i j => pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R) with hc
  set μ : ℝ := ∑ i : Fin n, a i with hμ
  set D : ℝ := ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i, c i j with hD
  have hdep : ∀ (T : Finset (Fin n)) (i : Fin n),
      depBelow S T (i : ℕ) i = (depBelow S Finset.univ (i : ℕ) i).filter fun j => j ∈ T := by
    intro T i
    ext j
    simp only [depBelow, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  -- `E[μ_T] = q·μ`
  have hE1 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      wt Finset.univ q T * ∑ i ∈ T, a i = q * μ := by
    have h1 : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        wt Finset.univ q T * ∑ i ∈ T, a i
          = ∑ i : Fin n, wt Finset.univ q T * (if i ∈ T then a i else 0) := by
      intro T _
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, hμ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := pBiased_mem (V := (Finset.univ : Finset (Fin n))) (Finset.mem_univ i) q
    rw [pBiased_eq_sum_wt] at hm
    calc ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          wt Finset.univ q T * (if i ∈ T then a i else 0)
        = a i * ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
            wt Finset.univ q T * (if i ∈ T then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hiT : i ∈ T <;> simp [hiT]; ring
      _ = a i * q := by rw [hm]
      _ = q * a i := by ring
  -- rewriting `Δ_T` with indicators
  have h2 : ∀ T : Finset (Fin n),
      ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j
        = ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
            (if i ∈ T ∧ j ∈ T then c i j else 0) := by
    intro T
    have houter : ∑ i ∈ T, (∑ j ∈ depBelow S T (i : ℕ) i, c i j)
        = ∑ i : Fin n, (if i ∈ T then ∑ j ∈ depBelow S T (i : ℕ) i, c i j else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [houter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiT : i ∈ T
    · rw [if_pos hiT, hdep T i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjT : j ∈ T
      · rw [if_pos hjT, if_pos ⟨hiT, hjT⟩]
      · rw [if_neg hjT, if_neg fun hh => hjT hh.2]
    · rw [if_neg hiT]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [if_neg fun hh => hiT hh.1]
  -- `E[Δ_T] = q²·Δ`
  have hE2 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      wt Finset.univ q T * (∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j) = q ^ 2 * D := by
    have hstep : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        wt Finset.univ q T * (∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j)
          = ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
              wt Finset.univ q T * (if i ∈ T ∧ j ∈ T then c i j else 0) := by
      intro T _
      rw [h2 T, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by
      simp only [depBelow, Finset.mem_filter] at hj
      intro hh; rw [hh] at hj; omega
    have hm := pBiased_mem_pair (V := (Finset.univ : Finset (Fin n)))
      (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji) q
    rw [pBiased_eq_sum_wt] at hm
    calc ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          wt Finset.univ q T * (if i ∈ T ∧ j ∈ T then c i j else 0)
        = c i j * ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
            wt Finset.univ q T * (if i ∈ T ∧ j ∈ T then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hh : i ∈ T ∧ j ∈ T <;> simp [hh]; ring
      _ = c i j * q ^ 2 := by rw [hm]
      _ = q ^ 2 * c i j := by ring
  -- combine into one average and pick a good `T`
  have havg : ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      wt Finset.univ q T * ((- ∑ i ∈ T, a i)
        + ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j)
      = (- (q * μ)) + q ^ 2 * D := by
    have hsplit : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        wt Finset.univ q T * ((- ∑ i ∈ T, a i)
            + ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j)
          = (-1) * (wt Finset.univ q T * ∑ i ∈ T, a i)
            + wt Finset.univ q T * ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j :=
      fun T _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hE1, hE2]
    ring
  obtain ⟨T, _, hTle⟩ := exists_le_of_wt_avg (Finset.univ : Finset (Fin n)) hq0 hq1
    (fun T => (- ∑ i ∈ T, a i) + ∑ i ∈ T, ∑ j ∈ depBelow S T (i : ℕ) i, c i j) havg
  have hmono : pBiased X p (fun R => ∀ i : Fin n, ¬ (S i ⊆ R))
      ≤ pBiased X p (fun R => ∀ i ∈ T, ¬ (S i ⊆ R)) :=
    pBiased_mono hp0 hp1 X fun R hR i _ => hR i
  exact le_trans hmono (le_trans (janson_on hp0 hp1 hS T) (Real.exp_le_exp.mpr hTle))

set_option maxHeartbeats 2000000 in
/-- **Extended Janson.** If `0 < Δ` and `μ ≤ 2Δ`, then `Pr[⋀ᵢ ¬Aᵢ] ≤ exp(−μ²/(4Δ))`.

This is ALWZ's Lemma 2.10 ingredient (their `exp(−μ²/2Δ̄)`, with `Δ̄` the ordered-pair sum
`2Δ`). Obtained from `janson_ext_q` at the optimal `q = μ/(2Δ)`. -/
theorem janson_ext {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X)
    (hDpos : 0 < ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
        pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R))
    (hle : (∑ i : Fin n, pBiased X p (fun R => S i ⊆ R))
      ≤ 2 * ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
          pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) :
    pBiased X p (fun R => ∀ i : Fin n, ¬ (S i ⊆ R))
      ≤ Real.exp (- ((∑ i : Fin n, pBiased X p (fun R => S i ⊆ R)) ^ 2
          / (4 * ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
              pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)))) := by
  classical
  set μ : ℝ := ∑ i : Fin n, pBiased X p (fun R => S i ⊆ R) with hμ
  set D : ℝ := ∑ i : Fin n, ∑ j ∈ depBelow S Finset.univ (i : ℕ) i,
    pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R) with hD
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => pBiased_nonneg hp0 hp1 _ _
  set q : ℝ := μ / (2 * D) with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by linarith)]
    linarith
  refine le_trans (janson_ext_q hp0 hp1 hS hq0 hq1) (Real.exp_le_exp.mpr ?_)
  have hDne : D ≠ 0 := ne_of_gt hDpos
  rw [hq]
  field_simp
  ring_nf
  nlinarith [sq_nonneg μ, hDpos]

end Sunflower

/- Our wrapper for the cited Janson ingredient: sum over all ordered
intersecting pairs, including the diagonal; no index-order dependence.
This is only an ingredient, not a whole-root refutation. -/
namespace RamseyJanson
open Sunflower Finset
open scoped Classical
variable {α : Type*} [DecidableEq α] {n : ℕ}

noncomputable def mu (X : Finset α) (p : ℝ) (S : Fin n → Finset α) : ℝ :=
  ∑ i, pBiased X p (fun R => S i ⊆ R)

noncomputable def delta (X : Finset α) (p : ℝ) (S : Fin n → Finset α) : ℝ :=
  ∑ i, ∑ j, if Disjoint (S i) (S j) then 0 else
    pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)

set_option maxHeartbeats 2000000 in
lemma delta_nonneg {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Fin n → Finset α) : 0 ≤ delta X p S := by
  apply sum_nonneg; intro i hi
  apply sum_nonneg; intro j hj
  split_ifs
  · exact le_rfl
  · exact pBiased_nonneg hp0 hp1 _ _

set_option maxHeartbeats 2000000 in
lemma ordered_delta_le {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Fin n → Finset α) :
    (∑ i : Fin n, ∑ j ∈ depBelow S univ (i : ℕ) i,
      pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) ≤ delta X p S := by
  apply sum_le_sum
  intro i hi
  calc
    (∑ j ∈ depBelow S univ (i : ℕ) i,
      pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) =
      ∑ j ∈ depBelow S univ (i : ℕ) i,
        if Disjoint (S i) (S j) then 0 else
          pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R) := by
      apply sum_congr rfl
      intro j hj
      have hd : ¬ Disjoint (S i) (S j) :=
        fun h => (mem_filter.mp hj).2.2 h.symm
      simp only [if_neg hd]
    _ ≤ ∑ j : Fin n, if Disjoint (S i) (S j) then 0 else
          pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro j hj hjnot
      split_ifs
      · exact le_rfl
      · exact pBiased_nonneg hp0 hp1 _ _

set_option maxHeartbeats 2000000 in
/-- A uniform exponential bound with the diagonal included in Delta. -/
theorem no_copy_le_exp {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Fin n → Finset α} (hS : ∀ i, S i ⊆ X) (hmu : 0 < mu X p S) :
    pBiased X p (fun R => ∀ i, ¬ S i ⊆ R) ≤
      Real.exp (- (mu X p S)^2 / (4 * (mu X p S + delta X p S))) := by
  let M := mu X p S
  let D := delta X p S
  have hM : 0 < M := hmu
  have hD : 0 ≤ D := delta_nonneg hp0 hp1 S
  have hMD : 0 < M + D := by linarith
  let q := M / (2 * (M + D))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity : 0 < 2*(M+D))]
    linarith
  apply (Sunflower.janson_ext_q hp0 hp1 hS hq0 hq1).trans
  apply Real.exp_le_exp.mpr
  have hord := ordered_delta_le (X := X) hp0 hp1 S
  change - (q * M) + q^2 * _ ≤ - M^2 / (4*(M+D))
  calc
    - (q * M) + q^2 * _ ≤ - (q * M) + q^2 * D := by
      have h := mul_le_mul_of_nonneg_left hord (sq_nonneg q)
      dsimp [D]
      linarith
    _ ≤ - M^2 / (4*(M+D)) := by
      dsimp [q]
      field_simp
      nlinarith [mul_nonneg (le_of_lt hM) hD]

end RamseyJanson
/- Our arbitrary-finite-index and normalised-score wrappers around
Troy Lee's credited generic Janson ingredient. Not a whole-root proof. -/
namespace RamseyJansonAny
open Finset Sunflower
open scoped Classical
variable {α I : Type*} [DecidableEq α] [Fintype I]

noncomputable def mass (X : Finset α) (p : ℝ) (S : I → Finset α) : ℝ :=
  ∑ i, pBiased X p (fun R => S i ⊆ R)

noncomputable def dependence (X : Finset α) (p : ℝ) (S : I → Finset α) : ℝ :=
  ∑ i, ∑ j, if Disjoint (S i) (S j) then 0 else
    pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)

set_option maxHeartbeats 2000000 in
theorem no_copy_le_exp {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : I → Finset α} (hS : ∀ i, S i ⊆ X) (hM : 0 < mass X p S) :
    pBiased X p (fun R => ∀ i, ¬ S i ⊆ R) ≤
      Real.exp (- (mass X p S)^2 / (4*(mass X p S + dependence X p S))) := by
  let e := Fintype.equivFin I
  let SF : Fin (Fintype.card I) → Finset α := fun i => S (e.symm i)
  have hm : RamseyJanson.mu X p SF = mass X p S := by
    exact e.symm.sum_comp (fun i => pBiased X p (fun R => S i ⊆ R))
  have hd : RamseyJanson.delta X p SF = dependence X p S := by
    apply Fintype.sum_equiv e.symm
    intro i
    apply Fintype.sum_equiv e.symm
    intro j
    rfl
  have hevent : pBiased X p (fun R => ∀ i, ¬ S i ⊆ R) =
      pBiased X p (fun R => ∀ i, ¬ SF i ⊆ R) := by
    apply pBiased_congr
    intro R
    constructor
    · intro h i; exact h (e.symm i)
    · intro h i; simpa [SF] using h (e i)
  rw [hevent]
  have hb := RamseyJanson.no_copy_le_exp hp0 hp1
    (S := SF) (fun i => hS (e.symm i)) (by rw [hm]; exact hM)
  simpa only [hm,hd] using hb

set_option maxHeartbeats 2000000 in
lemma mass_le_dependence {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : I → Finset α} (hne : ∀ i, (S i).Nonempty) :
    mass X p S ≤ dependence X p S := by
  apply sum_le_sum
  intro i hi
  have hd : ¬ Disjoint (S i) (S i) := by
    obtain ⟨x,hx⟩ := hne i
    exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
  have hsingle := single_le_sum (s := (univ : Finset I)) (a := i)
    (f := fun j => if Disjoint (S i) (S j) then (0:ℝ) else
      pBiased X p (fun R => S i ⊆ R ∧ S j ⊆ R)) (by
      intro j hj; split_ifs
      · exact le_rfl
      · exact pBiased_nonneg hp0 hp1 _ _) (mem_univ i)
  simpa only [if_neg hd, and_self] using hsingle

set_option maxHeartbeats 2000000 in
/-- Normalise the probability estimate by an upper bound on Delta/Mu². -/
theorem no_copy_le_score {X : Finset α} {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : I → Finset α} (hS : ∀ i, S i ⊆ X) (hne : ∀ i, (S i).Nonempty)
    (hM : 0 < mass X p S)
    (hD : dependence X p S ≤ (mass X p S)^2 * B) :
    pBiased X p (fun R => ∀ i, ¬ S i ⊆ R) ≤ Real.exp (-1/(8*B)) := by
  let M := mass X p S
  let D := dependence X p S
  have hMD : M ≤ D := mass_le_dependence hp0 hp1 hne
  have hMpos : 0 < M := hM
  have hDpos : 0 < D := lt_of_lt_of_le hMpos hMD
  have hBpos : 0 < B := by
    by_contra h
    have hnp : M^2 * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) (le_of_not_gt h)
    linarith
  apply (no_copy_le_exp hp0 hp1 hS hM).trans
  apply Real.exp_le_exp.mpr
  change - M^2 / (4*(M+D)) ≤ -1/(8*B)
  have hsum : M+D ≤ 2*M^2*B := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end RamseyJansonAny

/- Our target-specific finite Janson score. The generic Janson proof is
Troy Lee's Apache2 ingredient, explicitly credited in the joined file. -/
namespace RamseyCopyProbability
open Finset Sunflower RamseyExpansionTemplate ExpandedSixOverlap BlockAgreement
open RamseyCopyFamily RamseyJansonAny
open scoped Classical

noncomputable def score (m : ℕ) (p : ℝ) : ℝ :=
  ∑ T : Finset W, if (completed T).Nonempty then
    1 / ((m:ℝ)^T.card * p^(completed T).card) else 0

set_option maxHeartbeats 2000000 in
lemma mass_copy {n m : ℕ} (γ : (W × Fin m) ↪ Fin n) (p : ℝ) :
    mass univ p (copy γ) = (m:ℝ)^21 * p^15 := by
  have h : ∀ f : W → Fin m,
      pBiased univ p (fun R => copy γ f ⊆ R) = p^15 := by
    intro f
    rw [pBiased_superset (subset_univ _), copy_card]
  unfold mass
  simp_rw [h]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, card_cliqueVertex, Nat.cast_pow]

set_option maxHeartbeats 2000000 in
lemma joint_copy_probability {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    (p : ℝ) (f g : W → Fin m) :
    pBiased univ p (fun R => copy γ f ⊆ R ∧ copy γ g ⊆ R) =
      p^(30 - (completed (agree f g)).card) := by
  rw [pBiased_congr (P := fun R => copy γ f ⊆ R ∧ copy γ g ⊆ R)
    (Q := fun R => copy γ f ∪ copy γ g ⊆ R) univ p
    (fun R => union_subset_iff.symm)]
  rw [pBiased_superset (subset_univ _), copy_union_card]

set_option maxHeartbeats 2000000 in
lemma monomial_identity {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {k e : ℕ} (hk : k ≤ 21) (he : e ≤ 30) :
    r^21 * (r^(21-k) * p^(30-e)) = (r^21*p^15)^2 * (1/(r^k*p^e)) := by
  rw [mul_one_div]
  apply (eq_div_iff (by positivity : r^k*p^e ≠ 0)).mpr
  calc
    (r^21 * (r^(21-k) * p^(30-e))) * (r^k*p^e) =
      r^21 * (r^(21-k)*r^k) * (p^(30-e)*p^e) := by ring
    _ = r^21*r^21*p^30 := by
      rw [← pow_add r (21-k) k, Nat.sub_add_cancel hk,
        ← pow_add p (30-e) e, Nat.sub_add_cancel he]
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
lemma dependence_bound {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    {p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    dependence univ p (copy γ) ≤ (mass univ p (copy γ))^2 * score m p := by
  let w : Finset W → ℝ := fun T =>
    if (completed T).Nonempty then p^(30-(completed T).card) else 0
  have hw : ∀ T, 0 ≤ w T := by
    intro T; dsimp [w]; split_ifs <;> positivity
  have hpair : ∀ f g : W → Fin m,
      (if Disjoint (copy γ f) (copy γ g) then (0:ℝ) else
        pBiased univ p (fun R => copy γ f ⊆ R ∧ copy γ g ⊆ R)) ≤ w (agree f g) := by
    intro f g
    by_cases hd : Disjoint (copy γ f) (copy γ g)
    · simp only [if_pos hd]; exact hw _
    · have hc := nonempty_completed_of_not_disjoint γ f g hd
      rw [if_neg hd, joint_copy_probability]
      simp only [w,if_pos hc, le_refl]
  unfold dependence
  calc
    (∑ f : W → Fin m, ∑ g : W → Fin m,
      if Disjoint (copy γ f) (copy γ g) then (0:ℝ) else
        pBiased univ p (fun R => copy γ f ⊆ R ∧ copy γ g ⊆ R)) ≤
      ∑ f : W → Fin m, ∑ g : W → Fin m, w (agree f g) := by
        apply sum_le_sum; intro f hf
        exact sum_le_sum fun g hg => hpair f g
    _ ≤ ∑ _f : W → Fin m, ∑ T : Finset W, (m:ℝ)^(21-T.card)*w T := by
      apply sum_le_sum; intro f hf
      simpa only [Fintype.card_fin,card_cliqueVertex] using sum_weight_le f w hw
    _ = (m:ℝ)^21 * ∑ T : Finset W, (m:ℝ)^(21-T.card)*w T := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_fin,card_cliqueVertex,Nat.cast_pow]
    _ = (mass univ p (copy γ))^2 * score m p := by
      rw [mass_copy,score,mul_sum,mul_sum]
      apply sum_congr rfl
      intro T hT
      by_cases hc : (completed T).Nonempty
      · simp only [w,if_pos hc, le_refl]
        have hk : T.card ≤ 21 := by
          simpa only [card_univ,card_cliqueVertex] using card_le_card (subset_univ T)
        have he : (completed T).card ≤ 30 := by
          have h := card_le_card (subset_univ (completed T))
          have h15 : Fintype.card (Pair 6) = 15 := by
            simpa using (Fintype.card_congr pairEquiv).symm
          simp only [card_univ,h15] at h
          omega
        exact monomial_identity (by exact_mod_cast hm) hp hk he
      · simp [w,hc]

set_option maxHeartbeats 2000000 in
theorem no_copy_probability {n m : ℕ} (γ : (W × Fin m) ↪ Fin n)
    {p : ℝ} (hm : 0 < m) (hp : 0 < p) (hp1 : p ≤ 1) :
    pBiased univ p (fun R => ∀ f : W → Fin m, ¬ copy γ f ⊆ R) ≤
      Real.exp (-1/(8*score m p)) := by
  apply no_copy_le_score (le_of_lt hp) hp1 (fun f => subset_univ _)
  · intro f; exact card_pos.mp (by rw [copy_card]; decide)
  · rw [mass_copy]; positivity
  · exact dependence_bound γ hm hp

end RamseyCopyProbability


/- Our elementary asymptotic parameter lemmas for the proposed refutation.
No whole-root conclusion is claimed by this standalone file. -/
namespace RamseyAsymBasics
open Filter
open scoped Topology

set_option maxHeartbeats 2000000 in
/-- A fixed larger exponent eventually absorbs any coefficient. -/
lemma eventually_mul_rpow_le (a b C : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop C), eventually_ge_atTop 1] with n hn h1
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    C*(n:ℝ)^a ≤ (n:ℝ)^(b-a)*(n:ℝ)^a :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (by positivity) _)
    _ = (n:ℝ)^b := by rw [← Real.rpow_add hx]; congr 1; ring

set_option maxHeartbeats 2000000 in
lemma eventually_two_terms_le (a b c C D E : ℝ) (ha : a < c) (hb : b < c)
    (hE : 0 < E) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a + D*(n:ℝ)^b ≤ E*(n:ℝ)^c := by
  filter_upwards [eventually_mul_rpow_le a c (2*C/E) ha,
    eventually_mul_rpow_le b c (2*D/E) hb] with n h1 h2
  have h1' := (div_le_iff₀ hE).mp (show (2*C*(n:ℝ)^a)/E ≤ (n:ℝ)^c by
    simpa only [div_mul_eq_mul_div] using h1)
  have h2' := (div_le_iff₀ hE).mp (show (2*D*(n:ℝ)^b)/E ≤ (n:ℝ)^c by
    simpa only [div_mul_eq_mul_div] using h2)
  nlinarith

set_option maxHeartbeats 2000000 in
lemma ceil_rpow_le (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 ≤ b) :
    (⌈(n:ℝ)^b⌉₊ : ℝ) ≤ 2*(n:ℝ)^b := by
  have hpow : 1 ≤ (n:ℝ)^b := Real.one_le_rpow (by exact_mod_cast hn) hb
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) b)
  linarith

set_option maxHeartbeats 2000000 in
lemma rpow_pow_nat (x : ℝ) (hx : 0 ≤ x) (b : ℝ) (k : ℕ) :
    (x^b)^k = x^(b*(k:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

set_option maxHeartbeats 2000000 in
/-- The reciprocal monomial used for every nonempty overlap pattern. -/
lemma reciprocal_overlap_bound (x r : ℝ) (hx : 1 ≤ x) (hr : x^((199:ℝ)/200)/42 ≤ r)
    (k e : ℕ) (hk : k ≤ 21)
    (hmargin : (601:ℝ)/600 ≤ (199:ℝ)/200*k - (33:ℝ)/25*e) :
    1 / (r^k * (x^(-(33:ℝ)/25))^e) ≤ (42:ℝ)^21 * x^(-(601:ℝ)/600) := by
  have hxpos : 0 < x := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hp : 0 < x^(-(33:ℝ)/25) := Real.rpow_pos_of_pos hxpos _
  have hpowr : (x^((199:ℝ)/200)/42)^k ≤ r^k := by gcongr
  have h42 : (42:ℝ)^k ≤ (42:ℝ)^21 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 42) hk)
  have hxpow : x^((601:ℝ)/600) ≤ x^((199:ℝ)/200*k - (33:ℝ)/25*e) :=
    Real.rpow_le_rpow_of_exponent_le hx hmargin
  have hprod : x^((601:ℝ)/600) ≤ (42:ℝ)^21 * (r^k * (x^(-(33:ℝ)/25))^e) := by
    calc
      x^((601:ℝ)/600) ≤ x^((199:ℝ)/200*k - (33:ℝ)/25*e) := hxpow
      _ = (42:ℝ)^k * ((x^((199:ℝ)/200)/42)^k * (x^(-(33:ℝ)/25))^e) := by
        rw [div_pow, rpow_pow_nat _ (le_of_lt hxpos), rpow_pow_nat _ (le_of_lt hxpos)]
        field_simp
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ (42:ℝ)^21 * (r^k * (x^(-(33:ℝ)/25))^e) := by gcongr
  rw [show -(601:ℝ)/600 = -((601:ℝ)/600) by ring,
    Real.rpow_neg (le_of_lt hxpos) ((601:ℝ)/600)]
  change 1/(r^k*(x^(-(33:ℝ)/25))^e) ≤ (42:ℝ)^21 / x^((601:ℝ)/600)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hprod)

end RamseyAsymBasics

/- Our polynomial instantiation of the finite DRC budgets.
Generic sample counts stay symbolic so enormous powers of2 are not evaluated. -/
namespace RamseyBudget
open Filter RamseyAsymBasics
open scoped Topology

noncomputable def ceilPow (b : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ)^b⌉₊

def leftBudget (n a m v t : ℕ) : ℕ :=
  (a*(n^v)^t+n.choose 7*m^t)*n^(t-1)

set_option maxHeartbeats 2000000 in
lemma leftBudget_bound (n v t : ℕ) (hn : 1 ≤ n) (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (leftBudget n (ceilPow b n) (ceilPow q n) v t : ℝ) ≤
      2*(n:ℝ)^(b+(v:ℝ)*t+((t-1:ℕ):ℝ)) +
      (2:ℝ)^t*(n:ℝ)^(7+q*t+((t-1:ℕ):ℝ)) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : (ceilPow b n:ℝ) ≤ 2*(n:ℝ)^b := ceil_rpow_le n hn b hb
  have hm : (ceilPow q n:ℝ)^t ≤ (2:ℝ)^t*(n:ℝ)^(q*(t:ℝ)) := by
    calc
      (ceilPow q n:ℝ)^t ≤ (2*(n:ℝ)^q)^t := by
        have h := ceil_rpow_le n hn q hq
        gcongr
        simpa only [ceilPow] using h
      _ = _ := by rw [mul_pow,rpow_pow_nat _ (le_of_lt hx)]
  have hc : (n.choose 7:ℝ) ≤ (n:ℝ)^7 := by exact_mod_cast Nat.choose_le_pow n 7
  have hy : ((n:ℝ)^v)^t = (n:ℝ)^((v:ℝ)*(t:ℝ)) := by
    rw [← Real.rpow_natCast (n:ℝ) v,rpow_pow_nat _ (le_of_lt hx)]
  unfold leftBudget
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  rw [hy]
  calc
    (((ceilPow b n:ℝ)*(n:ℝ)^((v:ℝ)*t)) +
      (n.choose 7:ℝ)*(ceilPow q n:ℝ)^t)*(n:ℝ)^(t-1) ≤
      (2*(n:ℝ)^b*(n:ℝ)^((v:ℝ)*t) +
        (n:ℝ)^7*((2:ℝ)^t*(n:ℝ)^(q*t)))*(n:ℝ)^(t-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right ha (by positivity)
      · exact mul_le_mul hc hm (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (n:ℝ) 7, ← Real.rpow_natCast (n:ℝ) (t-1)]
      simp only [Real.rpow_add hx]
      ring

set_option maxHeartbeats 2000000 in
lemma eventually_hyper_budget (b q d : ℝ) (t : ℕ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht : 0 < t) (hd : 0 < d)
    (h₁ : b+2*(t:ℝ)+((t-1:ℕ):ℝ) < 3*(t:ℝ))
    (h₂ : 7+q*(t:ℝ)+((t-1:ℕ):ℝ) < 3*(t:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℕ, d*(n:ℝ)^3 ≤ E →
      leftBudget n (ceilPow b n) (ceilPow q n) 2 t ≤ E^t := by
  have hmain := eventually_two_terms_le
    (b+2*(t:ℝ)+((t-1:ℕ):ℝ)) (7+q*(t:ℝ)+((t-1:ℕ):ℝ))
    (3*(t:ℝ)) 2 ((2:ℝ)^t) (d^t) h₁ h₂ (by positivity)
  filter_upwards [hmain,eventually_ge_atTop 1] with n hdom hn
  intro E hE
  have hbound := (leftBudget_bound n 2 t hn b q hb hq).trans hdom
  have heq : (d*(n:ℝ)^3)^t = d^t*(n:ℝ)^(3*(t:ℝ)) := by
    rw [mul_pow,← Real.rpow_natCast (n:ℝ) 3,rpow_pow_nat _ (by positivity)]
    norm_num
  rw [← heq] at hbound
  have hpow : (d*(n:ℝ)^3)^t ≤ (E:ℝ)^t := by gcongr
  exact_mod_cast hbound.trans hpow

set_option maxHeartbeats 2000000 in
lemma eventually_graph_budget (b q : ℝ) (t : ℕ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (h₁ : b+(t:ℝ)+((t-1:ℕ):ℝ) < q*(t:ℝ))
    (h₂ : 7+b*(t:ℝ)+((t-1:ℕ):ℝ) < q*(t:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      leftBudget n (ceilPow b n) (ceilPow b n) 1 t ≤ (ceilPow q n)^t := by
  have hmain := eventually_two_terms_le
    (b+(t:ℝ)+((t-1:ℕ):ℝ)) (7+b*(t:ℝ)+((t-1:ℕ):ℝ))
    (q*(t:ℝ)) 2 ((2:ℝ)^t) 1 h₁ h₂ (by norm_num)
  filter_upwards [hmain,eventually_ge_atTop 1] with n hdom hn
  have hbound := (leftBudget_bound n 1 t hn b b hb hb).trans (by simpa using hdom)
  have hlo : (n:ℝ)^(q*(t:ℝ)) ≤ (ceilPow q n:ℝ)^t := by
    rw [← rpow_pow_nat _ (by positivity)]
    have hceil := Nat.le_ceil ((n:ℝ)^q)
    gcongr
    simpa only [ceilPow] using hceil
  exact_mod_cast hbound.trans hlo

end RamseyBudget

/- Source definitions for reduced-import research. Final proof imports the
canonical statement and omits this block. @romechenko PR89172. -/

/- Our deterministic bridge from the finite budgets and hereditary random
copy property to the exact canonical Ramsey predicate. -/
namespace RamseyCanonicalBridge
open Finset OMA.S_arxiv_2311_01750
open scoped Classical
abbrev Qualifying (n N : ℕ) := {U : Finset (Fin n) // N ≤ U.card}

noncomputable def coloured {n : ℕ} (Q : Hypergraph n) (color : Triple n → Bool) (b : Bool) :
    Finset (Finset (Fin n)) := (Q.filter fun e => color e = b).image Subtype.val

set_option maxHeartbeats 2000000 in
lemma coloured_card {n : ℕ} (Q : Hypergraph n) (color : Triple n → Bool) (b : Bool) :
    (coloured Q color b).card = (Q.filter fun e => color e=b).card := by
  rw [coloured, card_image_of_injective _ Subtype.val_injective]

set_option maxHeartbeats 2000000 in
lemma exists_majority {n : ℕ} (H R : Hypergraph n) (color : Triple n → Bool) :
    ∃ b : Bool, H.card ≤ 2*(coloured (H ∪ R) color b).card := by
  let Q := H ∪ R
  have hsum := card_filter_add_card_filter_not (s := Q) (fun e => color e=false)
  have hfilter : Q.filter (fun e => ¬color e=false) = Q.filter (fun e => color e=true) := by
    apply filter_congr
    intro e he
    cases hc : color e <;> simp [hc]
  rw [hfilter, ← coloured_card Q color false, ← coloured_card Q color true] at hsum
  have hle : H.card ≤ Q.card := card_le_card subset_union_left
  change ∃ b : Bool, H.card ≤ 2*(coloured Q color b).card
  by_cases h : H.card ≤ 2*(coloured Q color false).card
  · exact ⟨false,h⟩
  · exact ⟨true,by omega⟩

set_option maxHeartbeats 2000000 in
lemma coloured_size {n : ℕ} (Q : Hypergraph n) (color : Triple n → Bool) (b : Bool) :
    ∀ e ∈ coloured Q color b, e.card = 3 := by
  intro e he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp he
  exact s.property

set_option maxHeartbeats 2000000 in
theorem isRamsey_of_block_good (n N a m w t₁ t₂ : ℕ) (hn : 0 < n)
    (hN : 7 ≤ N) (ha : N+7 ≤ a) (ht₁ : 0<t₁) (ht₂ : 0<t₂)
    (H R : Hypergraph n)
    (γ : Qualifying n N → (RamseyCopyFamily.W × Fin w) ↪ Fin n)
    (hγ : ∀ U x, γ U x ∈ U.val)
    (hgood : ∀ U : Qualifying n N, ∃ f : RamseyCopyFamily.W → Fin w,
      RamseyCopyFamily.copy (γ U) f ⊆ R)
    (hb₁ : ∀ k : ℕ, H.card ≤ 2*k →
      (a*(n*n)^t₁+n.choose 7*m^t₁)*n^(t₁-1) ≤ k^t₁)
    (hb₂ : (a*n^t₂+n.choose 7*a^t₂)*n^(t₂-1) ≤ m^t₂) :
    IsRamsey (H ∪ R) 6 := by
  intro color
  obtain ⟨b,hmajority⟩ := exists_majority H R color
  let E := coloured (H ∪ R) color b
  by_contra hnone
  have hind : ∀ U : Finset (Fin n), N ≤ U.card → ∃ e ∈ E, e ⊆ U := by
    intro U hU
    let U' : Qualifying n N := ⟨U,hU⟩
    obtain ⟨f,hf⟩ := hgood U'
    by_contra hNoEdge
    apply hnone
    refine ⟨BlockAgreement.vectorEmbedding (γ U') f, !b, ?_⟩
    intro s
    let e := RamseyCopyFamily.edgeOf (γ U') f s
    have her : e ∈ R := hf (mem_image.mpr ⟨s,mem_univ _,rfl⟩)
    have heq : e ∈ H ∪ R := mem_union.mpr (Or.inr her)
    have hsub : e.val ⊆ U := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact hγ U' (v,f v)
    have hneq : color e ≠ b := by
      intro hc
      apply hNoEdge
      exact ⟨e.val,mem_image.mpr ⟨e,mem_filter.mpr ⟨heq,hc⟩,rfl⟩,hsub⟩
    have hc : color e = !b := by
      cases b <;> cases hce : color e <;> simp_all
    exact ⟨e,heq,rfl,hc⟩
  obtain ⟨g,hg⟩ := FiniteRamseyTuran.expanded_six_of_budgets n N a m t₁ t₂ hn hN ha ht₁ ht₂
    E (coloured_size _ _ _) hind (hb₁ E.card hmajority) hb₂
  apply hnone
  refine ⟨g,b,?_⟩
  intro s
  obtain ⟨e,he,heval⟩ := mem_image.mp (hg s)
  obtain ⟨heQ,hcol⟩ := mem_filter.mp he
  exact ⟨e,heQ,heval,hcol⟩

end RamseyCanonicalBridge

/- Our finite probability lower bound for the exact canonical target.
The random-copy estimate uses Troy Lee's credited Janson ingredient. -/
namespace RamseyFiniteProbability
open Finset Sunflower OMA.S_arxiv_2311_01750 RamseyCanonicalBridge
open scoped Classical

set_option maxHeartbeats 2000000 in
lemma probability_eq {n : ℕ} (H : Hypergraph n) (p : ℝ) :
    ramseyProbability H 6 p = pBiased univ p (fun R => IsRamsey (H ∪ R) 6) := by
  have hc : Fintype.card (Triple n) = n.choose 3 := by
    simp [Triple,Fintype.card_finset_len]
  have hpow : (univ : Finset (Triple n)).powerset = univ := by ext R; simp
  unfold ramseyProbability pBiased
  rw [hpow]
  simp only [card_univ,hc]

set_option maxHeartbeats 2000000 in
lemma qualifying_card_le (n N : ℕ) : Fintype.card (Qualifying n N) ≤ 2^n := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : Qualifying n N → Finset (Fin n)) Subtype.val_injective
  simpa only [Fintype.card_finset,Fintype.card_fin] using h

set_option maxHeartbeats 2000000 in
theorem probability_lower_bound (n N a M w t₁ t₂ : ℕ) (hn : 0<n)
    (hN : 7≤N) (ha : N+7≤a) (ht₁ : 0<t₁) (ht₂ : 0<t₂)
    (hpositions : 21*w≤N) (hw : 0<w) (H : Hypergraph n) {p : ℝ}
    (hp : 0<p) (hp1 : p≤1)
    (hb₁ : ∀ k : ℕ, H.card ≤ 2*k →
      (a*(n*n)^t₁+n.choose 7*M^t₁)*n^(t₁-1) ≤ k^t₁)
    (hb₂ : (a*n^t₂+n.choose 7*a^t₂)*n^(t₂-1) ≤ M^t₂) :
    1 - (2:ℝ)^n * Real.exp (-1/(8*RamseyCopyProbability.score w p)) ≤
      ramseyProbability H 6 p := by
  have hex : ∀ U : Qualifying n N,
      ∃ γ : (RamseyCopyFamily.W × Fin w) ↪ Fin n, Set.range γ ⊆ U.val := by
    intro U
    apply Function.Embedding.exists_of_card_le_finset
    simpa only [Fintype.card_prod,ExpandedSixOverlap.card_cliqueVertex,Fintype.card_fin]
      using hpositions.trans U.property
  choose γ hγ using hex
  let Bad : Hypergraph n → Prop := fun R => ∃ U : Qualifying n N,
    ∀ f : RamseyCopyFamily.W → Fin w, ¬ RamseyCopyFamily.copy (γ U) f ⊆ R
  have hbad : pBiased univ p Bad ≤
      (2:ℝ)^n * Real.exp (-1/(8*RamseyCopyProbability.score w p)) := by
    have hu := pBiased_and_exists_le_sum (X := (univ : Finset (Triple n))) (le_of_lt hp) hp1
      (univ : Finset (Qualifying n N)) (fun _ => True)
      (fun U R => ∀ f : RamseyCopyFamily.W → Fin w,
        ¬ RamseyCopyFamily.copy (γ U) f ⊆ R)
    have hu' : pBiased univ p Bad ≤
      ∑ U : Qualifying n N, pBiased univ p
        (fun R => ∀ f : RamseyCopyFamily.W → Fin w,
          ¬ RamseyCopyFamily.copy (γ U) f ⊆ R) := by
      simpa only [Bad,mem_univ,true_and] using hu
    apply hu'.trans
    calc
      (∑ U : Qualifying n N, pBiased univ p
        (fun R => ∀ f : RamseyCopyFamily.W → Fin w,
          ¬ RamseyCopyFamily.copy (γ U) f ⊆ R)) ≤
        ∑ _U : Qualifying n N, Real.exp (-1/(8*RamseyCopyProbability.score w p)) := by
        apply sum_le_sum
        intro U hU
        exact RamseyCopyProbability.no_copy_probability (γ U) hw hp hp1
      _ = (Fintype.card (Qualifying n N):ℝ) *
        Real.exp (-1/(8*RamseyCopyProbability.score w p)) := by simp [nsmul_eq_mul]
      _ ≤ (2:ℝ)^n * Real.exp (-1/(8*RamseyCopyProbability.score w p)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast qualifying_card_le n N
  have hgood : ∀ R : Hypergraph n, ¬Bad R → IsRamsey (H ∪ R) 6 := by
    intro R hnb
    apply isRamsey_of_block_good n N a M w t₁ t₂ hn hN ha ht₁ ht₂ H R γ
      (fun U x => hγ U ⟨x,rfl⟩) _ hb₁ hb₂
    intro U
    by_contra h
    exact hnb ⟨U,by simpa only [not_exists] using h⟩
  have hmono := pBiased_mono (le_of_lt hp) hp1 univ
    (P := fun R => ¬Bad R) (Q := fun R => IsRamsey (H ∪ R) 6)
    (fun R hnb => hgood R hnb)
  have hcomp := pBiased_add_not (univ : Finset (Triple n)) p Bad
  rw [probability_eq]
  linarith

end RamseyFiniteProbability

/- Our polynomial choices and the exponential union-bound estimate.
Not yet a whole-root proof; canonical probability bridge is separate. -/
namespace RamseyParameters
open Finset Filter RamseyBudget RamseyAsymBasics ExpandedSixOverlap RamseyCopyProbability
open scoped Classical Topology
noncomputable abbrev alpha : ℝ := 199/200
noncomputable abbrev beta : ℝ := 399/400
noncomputable abbrev q : ℝ := 2-1/3200000
noncomputable abbrev kappa : ℝ := 601/600
def tHyper : ℕ := 22400001
def tGraph : ℕ := 4000
noncomputable def N (n : ℕ) : ℕ := ceilPow alpha n
noncomputable def a (n : ℕ) : ℕ := ceilPow beta n
noncomputable def M (n : ℕ) : ℕ := ceilPow q n
noncomputable def w (n : ℕ) : ℕ := ⌈(n:ℝ)^alpha/42⌉₊
noncomputable def C : ℝ := (2:ℝ)^21*(42:ℝ)^21

set_option maxHeartbeats 2000000 in
lemma score_positive (m : ℕ) (hm : 0 < m) (p : ℝ) (hp : 0<p) : 0 < score m p := by
  have hne : (completed (univ : Finset RamseyCopyFamily.W)).Nonempty :=
    ⟨RamseyExpansionTemplate.pairs 0, (mem_completed _ _).mpr (subset_univ _)⟩
  have hnonneg : ∀ T : Finset RamseyCopyFamily.W,
      0 ≤ (if (completed T).Nonempty then 1/((m:ℝ)^T.card*p^(completed T).card) else 0) := by
    intro T; split_ifs <;> positivity
  apply lt_of_lt_of_le _ (single_le_sum (s := univ) (a := (univ : Finset RamseyCopyFamily.W))
    (fun T hT => hnonneg T) (mem_univ _))
  rw [if_pos hne]
  positivity

set_option maxHeartbeats 2000000 in
lemma score_upper (n m : ℕ) (hn : 1≤n)
    (hm : (n:ℝ)^alpha/42 ≤ (m:ℝ)) :
    score m ((n:ℝ)^(-(33:ℝ)/25)) ≤ C*(n:ℝ)^(-kappa) := by
  have hterm : ∀ T : Finset RamseyCopyFamily.W,
      (if (completed T).Nonempty then
        1/((m:ℝ)^T.card*((n:ℝ)^(-(33:ℝ)/25))^(completed T).card) else 0) ≤
        (42:ℝ)^21*(n:ℝ)^(-kappa) := by
    intro T
    by_cases hne : (completed T).Nonempty
    · rw [if_pos hne]
      have hk : T.card ≤ 21 := by
        simpa only [card_univ,card_cliqueVertex] using card_le_card (subset_univ T)
      have h := reciprocal_overlap_bound (n:ℝ) (m:ℝ) (by exact_mod_cast hn) hm
        T.card (completed T).card hk (overlap_exponent T hne)
      simpa only [kappa,neg_div] using h
    · rw [if_neg hne]; positivity
  unfold score
  calc
    _ ≤ ∑ _T : Finset RamseyCopyFamily.W, (42:ℝ)^21*(n:ℝ)^(-kappa) :=
      sum_le_sum fun T hT => hterm T
    _ = C*(n:ℝ)^(-kappa) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,
        card_cliqueVertex,Nat.cast_pow,Nat.cast_ofNat]
      unfold C
      ring

set_option maxHeartbeats 2000000 in
lemma eventually_sizes : ∀ᶠ n : ℕ in atTop,
    0<n ∧ 7≤N n ∧ N n+7≤a n ∧ 21*w n≤N n ∧ 0<w n := by
  have hpow : ∀ᶠ n : ℕ in atTop, 42≤(n:ℝ)^alpha :=
    ((tendsto_rpow_atTop (by norm_num : 0<alpha)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 42)
  have hdom := eventually_mul_rpow_le alpha beta 3 (by norm_num)
  filter_upwards [hpow,hdom,eventually_ge_atTop 1] with n hp hd hn
  have hNlo : (n:ℝ)^alpha ≤ (N n:ℝ) := Nat.le_ceil _
  have hNhi : (N n:ℝ) ≤ 2*(n:ℝ)^alpha := ceil_rpow_le n hn alpha (by norm_num)
  have halo : (n:ℝ)^beta ≤ (a n:ℝ) := Nat.le_ceil _
  have hwlo : (n:ℝ)^alpha/42 ≤ (w n:ℝ) := Nat.le_ceil _
  have hwhi : (w n:ℝ) < (n:ℝ)^alpha/42+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have h : (7:ℝ) ≤ (N n:ℝ) := by linarith
    exact_mod_cast h
  · have h : (N n:ℝ)+7 ≤ (a n:ℝ) := by nlinarith
    exact_mod_cast h
  · have h : (21:ℝ)*(w n:ℝ) ≤ (N n:ℝ) := by nlinarith
    exact_mod_cast h
  · have h : (0:ℝ) < (w n:ℝ) := by linarith
    exact_mod_cast h

set_option maxHeartbeats 2000000 in
lemma eventually_budgets (d : ℝ) (hd : 0<d) : ∀ᶠ n : ℕ in atTop,
    (∀ E : ℕ, d*(n:ℝ)^3 ≤ E → leftBudget n (a n) (M n) 2 tHyper ≤ E^tHyper) ∧
    leftBudget n (a n) (a n) 1 tGraph ≤ (M n)^tGraph := by
  have hh := eventually_hyper_budget beta q d tHyper (by norm_num) (by norm_num)
    (by decide) hd (by norm_num [tHyper]) (by norm_num [tHyper])
  have hg := eventually_graph_budget beta q tGraph (by norm_num) (by norm_num)
    (by norm_num [tGraph]) (by norm_num [tGraph])
  filter_upwards [hh,hg] with n h1 h2
  exact ⟨h1,h2⟩

set_option maxHeartbeats 2000000 in
/-- The full union bound is eventually at most one half. -/
lemma eventually_bad_le_half : ∀ᶠ n : ℕ in atTop,
    (2:ℝ)^n * Real.exp (-1/(8*score (w n) ((n:ℝ)^(-(33:ℝ)/25)))) ≤ 1/2 := by
  have hC : 0<C := by unfold C; positivity
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hdom := eventually_mul_rpow_le 1 kappa (16*C*Real.log 2) (by norm_num)
  filter_upwards [hdom,eventually_sizes] with n hdom hsizes
  have hn : 1≤n := by omega
  have hx : 0<(n:ℝ) := by exact_mod_cast hsizes.1
  have hp : 0<(n:ℝ)^(-(33:ℝ)/25) := Real.rpow_pos_of_pos hx _
  let B := score (w n) ((n:ℝ)^(-(33:ℝ)/25))
  have hB : 0<B := score_positive (w n) hsizes.2.2.2.2 _ hp
  have hscore : B ≤ C*(n:ℝ)^(-kappa) := score_upper n (w n) hn (Nat.le_ceil _)
  have hxpow : 0<(n:ℝ)^kappa := Real.rpow_pos_of_pos hx _
  have hprod : B*(n:ℝ)^kappa ≤ C := by
    rw [Real.rpow_neg (le_of_lt hx)] at hscore
    exact (le_div_iff₀ hxpow).mp (by simpa only [div_eq_mul_inv] using hscore)
  have hdom' : 16*C*Real.log 2*(n:ℝ) ≤ (n:ℝ)^kappa := by simpa using hdom
  have hnorm : 16*B*((n:ℝ)*Real.log 2) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left hC).mp
    have h := mul_le_mul_of_nonneg_right hdom' (le_of_lt hB)
    nlinarith
  have hrec : 2*((n:ℝ)*Real.log 2) ≤ 1/(8*B) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hpow : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    (2:ℝ)^n * Real.exp (-1/(8*B)) ≤
        Real.exp ((n:ℝ)*Real.log 2) * Real.exp (-2*((n:ℝ)*Real.log 2)) := by
      rw [← hpow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      simpa only [neg_div,neg_mul] using neg_le_neg hrec
    _ = Real.exp (-((n:ℝ)*Real.log 2)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have hx1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hnl : Real.log 2 ≤ (n:ℝ)*Real.log 2 :=
        le_mul_of_one_le_left (le_of_lt hlog) hx1
      exact neg_le_neg hnl
    _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num

end RamseyParameters

/- Our whole-root refutation attempt. Exact target is repeated as a Prop only
for reduced-import research; final OMA.disproof will use the canonical type. -/
namespace RamseyRoot
open Filter OMA.S_arxiv_2311_01750 RamseyParameters RamseyBudget RamseyAsymBasics
open scoped Topology
noncomputable def Target : Prop :=
    ∀ t : ℕ, 6 ≤ t → Even t →
      ∃ (d c : ℝ), 0 < d ∧ 0 < c ∧ ∃ H : (n : ℕ) → Hypergraph n,
        (∀ᶠ n : ℕ in atTop, d * (n : ℝ) ^ 3 ≤ (H n).card) ∧
        ∀ p : ℕ → ℝ,
          (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          (∀ᶠ n : ℕ in atTop, p n ≤ c * (n : ℝ) ^ (-1 / asymmetricDensity t)) →
            Tendsto (fun n => ramseyProbability (H n) t (p n)) atTop (nhds 0)

set_option maxHeartbeats 2000000 in
theorem root_disproof : ¬Target := by
  intro h
  obtain ⟨d,c,hd,hc,H,hDense,hBound⟩ := h 6 (by decide) ⟨3,by decide⟩
  let p : ℕ → ℝ := fun n => (n:ℝ)^(-(33:ℝ)/25)
  have hIcc : ∀ n, p n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    constructor
    · exact Real.rpow_nonneg (by positivity) _
    · by_cases hn : n=0
      · subst n; norm_num [p]
      · apply Real.rpow_le_one_of_one_le_of_nonpos
        · exact_mod_cast (show 1≤n by omega)
        · norm_num
  have hM := RamseyDensity.asymmetric_six
  have hMp : 0<asymmetricDensity 6 := by linarith
  have hinv : 1/asymmetricDensity 6 ≤ (13:ℝ)/10 :=
    (div_le_iff₀ hMp).mpr (by nlinarith)
  have hrate : -(33:ℝ)/25 < -1/asymmetricDensity 6 := by
    have hh : -(33:ℝ)/25 < -(1/asymmetricDensity 6) := by linarith
    simpa only [neg_div] using hh
  have hBelow : ∀ᶠ n : ℕ in atTop, p n ≤ c*(n:ℝ)^(-1/asymmetricDensity 6) := by
    filter_upwards [eventually_mul_rpow_le (-(33:ℝ)/25)
      (-1/asymmetricDensity 6) (1/c) hrate] with n hn
    have hpdiv : p n/c ≤ (n:ℝ)^(-1/asymmetricDensity 6) := by
      simpa only [p,one_div,div_eq_mul_inv,mul_comm,mul_one] using hn
    have he := (div_le_iff₀ hc).mp hpdiv
    simpa only [mul_comm] using he
  have htend := hBound p hIcc hBelow
  have hsmall : ∀ᶠ n : ℕ in atTop, ramseyProbability (H n) 6 (p n) < (1:ℝ)/4 :=
    htend.eventually (Iio_mem_nhds (by norm_num))
  have hbudgets := eventually_budgets (d/2) (by positivity)
  have hev := hDense.and (eventually_sizes.and
    (hbudgets.and (eventually_bad_le_half.and hsmall)))
  obtain ⟨n,hDn,hSz,hBu,hBad,hSmall⟩ := hev.exists
  have hb₁ : ∀ k : ℕ, (H n).card≤2*k →
      (a n*(n*n)^tHyper+n.choose 7*M n^tHyper)*n^(tHyper-1) ≤ k^tHyper := by
    intro k hk
    have hk' : ((H n).card:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hk
    have hhalf : (d/2)*(n:ℝ)^3 ≤ (k:ℝ) := by nlinarith
    simpa only [leftBudget,pow_two] using hBu.1 k hhalf
  have hb₂ : (a n*n^tGraph+n.choose 7*a n^tGraph)*n^(tGraph-1) ≤ M n^tGraph := by
    simpa only [leftBudget,pow_one] using hBu.2
  have hp : 0<p n := Real.rpow_pos_of_pos (by exact_mod_cast hSz.1) _
  have hprob := RamseyFiniteProbability.probability_lower_bound
    n (N n) (a n) (M n) (w n) tHyper tGraph hSz.1 hSz.2.1 hSz.2.2.1
    (by decide) (by decide) hSz.2.2.2.1 hSz.2.2.2.2 (H n) hp (hIcc n).2 hb₁ hb₂
  change 1-(2:ℝ)^n*Real.exp (-1/(8*RamseyCopyProbability.score (w n) (p n))) ≤
    ramseyProbability (H n) 6 (p n) at hprob
  change (2:ℝ)^n*Real.exp (-1/(8*RamseyCopyProbability.score (w n) (p n))) ≤ 1/2 at hBad
  linarith

end RamseyRoot

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_01750.main) :=
  RamseyRoot.root_disproof
