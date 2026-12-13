import OMAStatements.S_arxiv_1901_09560

/-!
A counterexample to the conjectured sharpness of the triangle-degree bounds.

Source: Victor Falgas-Ravry, Klas Markström, Yi Zhao,
"Triangle-degrees in graphs and tetrahedron coverings in 3-graphs",
Combinatorics, Probability and Computing 30 (2021), 175–199 (refereed),
https://doi.org/10.1017/S0963548320000061, https://arxiv.org/abs/1901.09560.
The target is Conjecture 1.5 in the initial arXiv version (Conjecture 1.7
in the published version); the formulas are in Theorem 1.4.
Uses: #92949 — @romechenko's canonical statement and definitions.

The construction and all proofs below are new here. Take independent parts
of orders 11,11,9,9, join distinct parts completely except for a cyclic
6-regular bipartite graph between the last two parts. There are 571 edges
and at most 253 triangles at any vertex. Balanced blowups therefore give
  tau (571/800) <= 4555/14400 < 1139/3600 = predicted 3 (571/800).
The finite graph counts use kernel reduction; the blowup and liminf arguments
are symbolic and apply to arbitrarily large graphs. No numerical optimizer,
external evaluator, or extra hypothesis is used in the proof.
-/

namespace TriangleCounterexample
open Finset Filter
open OMA.S_arxiv_1901_09560


def pairSum {V : Type*} [Fintype V] (P : V → V → Prop) [DecidableRel P] : ℕ :=
  ∑ x, ∑ y, if P x y then 1 else 0

lemma pairSum_twice_ordered {V : Type*} [Fintype V] [LinearOrder V]
    (P : V → V → Prop) [DecidableRel P]
    (hs : ∀ x y, P x y → P y x) (hi : ∀ x, ¬ P x x) :
    pairSum P = 2 * (∑ x, ∑ y, if x < y ∧ P x y then 1 else 0) := by
  have he (x y : V) :
      (if P x y then 1 else 0 : ℕ) =
        (if x < y ∧ P x y then 1 else 0) +
        (if y < x ∧ P y x then 1 else 0) := by
    rcases lt_trichotomy x y with h | h | h
    · by_cases hp : P x y
      · simp [h, hp, not_lt_of_gt h, hs x y hp]
      · have hq : ¬ P y x := fun hq => hp (hs y x hq)
        simp [h, hp, hq]
    · subst y; simp [hi]
    · by_cases hp : P y x
      · simp [h, hp, not_lt_of_gt h, hs y x hp]
      · have hq : ¬ P x y := fun hq => hp (hs x y hq)
        simp [h, hp, hq]
  unfold pairSum
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < x ∧ P y x then 1 else 0)]
  omega

lemma ncard_ordered {V : Type*} [Fintype V] [LinearOrder V]
    (P : V → V → Prop) [DecidableRel P] :
    ({e : V × V | e.1 < e.2 ∧ P e.1 e.2} : Set (V × V)).ncard =
      ∑ x, ∑ y, if x < y ∧ P x y then 1 else 0 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma triangle_twice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    2 * triangleDegree G v =
      pairSum (fun x y => G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) := by
  classical
  rw [pairSum_twice_ordered]
  · congr 1
    exact ncard_ordered (fun x y => G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)
  · intro x y h; exact ⟨h.2.1,h.1,h.2.2.symm⟩
  · intro x h; exact G.irrefl h.2.2

lemma edges_twice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = pairSum G.Adj := by
  classical
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    exact (Set.ncard_eq_toFinset_card' G.edgeSet)
  rw [he,G.two_mul_card_edgeFinset]
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- Blow up each base vertex by an independent set of size m. -/
def blow {N m : ℕ} (G : SimpleGraph (Fin N)) : SimpleGraph (Fin (N*m)) :=
  G.comap (fun x => (finProdFinEquiv.symm x).1)

lemma pairSum_blow {N m : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P] :
    pairSum (fun x y : Fin (N*m) =>
      P (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1) =
      pairSum P * m^2 := by
  classical
  unfold pairSum
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Equiv.symm_apply_apply]
  simp only [Fintype.sum_prod_type]
  change (∑ x : Fin N, ∑ _a : Fin m, ∑ y : Fin N, ∑ _b : Fin m,
    if P x y then 1 else 0) = (∑ x, ∑ y, if P x y then 1 else 0) * m^2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, Nat.cast_id]
  ring

end TriangleCounterexample

namespace TriangleBaseFacts
open Finset

def part (x : Fin 40) : ℕ :=
  if x.val < 11 then 0 else if x.val < 22 then 1 else if x.val < 31 then 2 else 3

def baseAdj (x y : Fin 40) : Prop :=
  part x ≠ part y ∧
    (if part x = 2 ∧ part y = 3 then
       (y.val - 31 + 9 - (x.val - 22)) % 9 < 6
     else if part y = 2 ∧ part x = 3 then
       (x.val - 31 + 9 - (y.val - 22)) % 9 < 6
     else True)

instance : DecidableRel baseAdj := fun x y => by unfold baseAdj; infer_instance

def base : SimpleGraph (Fin 40) where
  Adj := baseAdj
  symm := ⟨by
    intro x y h
    rcases h with ⟨hne,h⟩
    refine ⟨hne.symm,?_⟩
    by_cases h1 : part x = 2 ∧ part y = 3
    · have h2 : ¬ (part y = 2 ∧ part x = 3) := by omega
      simpa [h1,h2] using h
    · by_cases h2 : part y = 2 ∧ part x = 3
      · simpa [h1,h2] using h
      · simp [h1,h2]⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance : DecidableRel base.Adj := fun x y => inferInstanceAs (Decidable (baseAdj x y))

def pairSum {V : Type*} [Fintype V] (P : V → V → Prop) [DecidableRel P] : ℕ :=
  ∑ x, ∑ y, if P x y then 1 else 0



set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma base_edges : pairSum base.Adj = 1142 := by decide +kernel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma base_triangles (v : Fin 40) :
    pairSum (fun x y => base.Adj v x ∧ base.Adj v y ∧ base.Adj x y) ≤ 506 := by
  fin_cases v <;> decide +kernel

end TriangleBaseFacts

namespace TriangleAnalysis
open Filter OMA.S_arxiv_1901_09560

lemma minNormalized_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ minNormalized ρ n := by
  apply Real.sInf_nonneg
  rintro t ⟨G,hρ,rfl⟩
  positivity

lemma minNormalized_le {ρ : ℝ} {n : ℕ} (G : SimpleGraph (Fin n))
    (hρ : ρ ≤ density G) :
    minNormalized ρ n ≤ (maxTriangleDegree G : ℝ) / ((n-1).choose 2 : ℝ) := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro t ⟨H,hH,rfl⟩
    positivity
  · exact ⟨G,hρ,rfl⟩

lemma density_bound {m : ℕ} (hm : 1000 ≤ m)
    (G : SimpleGraph (Fin (40*m))) (he : G.edgeSet.ncard = 571*m^2) :
    (571/800 : ℝ) ≤ density G := by
  have hx : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  rw [density,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two]
  norm_num only [Nat.cast_mul,Nat.cast_ofNat]
  have hpos : (0 : ℝ) < 40*(m:ℝ)-1 := by linarith
  have hd : (0 : ℝ) < (40*(m:ℝ))*(40*(m:ℝ)-1)/2 := by positivity
  apply (le_div_iff₀ hd).2
  nlinarith

lemma ratio_bound {m : ℕ} (hm : 1000 ≤ m)
    (t : ℕ) (ht : t ≤ 253*m^2) :
    (t : ℝ) / ((40*m-1).choose 2 : ℝ) ≤ (4555/14400 : ℝ) := by
  have hx : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have ht' : (t : ℝ) ≤ 253*(m:ℝ)^2 := by exact_mod_cast ht
  have hs : ((40*m-1 : ℕ) : ℝ) = 40*(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 40*m)]
    norm_num
  rw [Nat.cast_choose_two,hs]
  have hp1 : (0 : ℝ) < 40*(m:ℝ)-1 := by linarith
  have hp2 : (0 : ℝ) < 40*(m:ℝ)-1-1 := by linarith
  have hd : (0 : ℝ) < (40*(m:ℝ)-1)*(40*(m:ℝ)-1-1)/2 := by positivity
  apply (div_le_iff₀ hd).2
  have hq : 0 ≤ ((m:ℝ)-1000)*(m:ℝ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma tau_bound
    (h : ∀ m : ℕ, 1000 ≤ m → ∃ G : SimpleGraph (Fin (40*m)),
      G.edgeSet.ncard = 571*m^2 ∧ maxTriangleDegree G ≤ 253*m^2) :
    tau (571/800 : ℝ) ≤ (4555/14400 : ℝ) := by
  apply liminf_le_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro n
    obtain ⟨G,he,ht⟩ := h (n+1000) (by omega)
    refine ⟨40*(n+1000),by omega,?_⟩
    exact (minNormalized_le G (density_bound (by omega) G he)).trans
      (ratio_bound (by omega) _ ht)
  · refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ minNormalized (571/800) n
    exact Filter.Eventually.of_forall (minNormalized_nonneg _)

lemma formula_at_rho : predicted 3 (571/800) = (1139/3600 : ℝ) := by
  norm_num [predicted]

end TriangleAnalysis

namespace TriangleCounterexample
open OMA.S_arxiv_1901_09560

noncomputable def family (m : ℕ) : SimpleGraph (Fin (40*m)) :=
  blow (m := m) TriangleBaseFacts.base

instance (m : ℕ) : DecidableRel (family m).Adj := by
  unfold family blow
  infer_instance

lemma family_edges (m : ℕ) : (family m).edgeSet.ncard = 571*m^2 := by
  have h := edges_twice (family m)
  change 2 * (family m).edgeSet.ncard =
    pairSum (fun x y : Fin (40*m) =>
      TriangleBaseFacts.base.Adj (finProdFinEquiv.symm x).1
        (finProdFinEquiv.symm y).1) at h
  rw [pairSum_blow] at h
  have hb := TriangleBaseFacts.base_edges
  change pairSum TriangleBaseFacts.base.Adj = 1142 at hb
  rw [hb] at h
  omega

lemma family_triangle (m : ℕ) (v : Fin (40*m)) :
    triangleDegree (family m) v ≤ 253*m^2 := by
  have h := triangle_twice (family m) v
  let u : Fin 40 := (finProdFinEquiv.symm v).1
  change 2 * triangleDegree (family m) v =
    pairSum (fun x y : Fin (40*m) =>
      TriangleBaseFacts.base.Adj u (finProdFinEquiv.symm x).1 ∧
      TriangleBaseFacts.base.Adj u (finProdFinEquiv.symm y).1 ∧
      TriangleBaseFacts.base.Adj (finProdFinEquiv.symm x).1
        (finProdFinEquiv.symm y).1) at h
  rw [pairSum_blow (m := m) (fun x y : Fin 40 =>
    TriangleBaseFacts.base.Adj u x ∧ TriangleBaseFacts.base.Adj u y ∧
      TriangleBaseFacts.base.Adj x y)] at h
  have hb := TriangleBaseFacts.base_triangles u
  change pairSum (fun x y => TriangleBaseFacts.base.Adj u x ∧
    TriangleBaseFacts.base.Adj u y ∧ TriangleBaseFacts.base.Adj x y) ≤ 506 at hb
  have hmul := Nat.mul_le_mul_right (m^2) hb
  nlinarith

lemma family_max (m : ℕ) : maxTriangleDegree (family m) ≤ 253*m^2 := by
  apply csSup_le'
  rintro t ⟨v,rfl⟩
  exact family_triangle m v

lemma root_false : ¬ (tau 1 = 1 ∧ ∀ r : ℕ, 0 < r → ∀ ρ : ℝ,
      let R : ℝ := r
      (R-1)/R ≤ ρ → ρ ≤ R/(R+1) → tau ρ = predicted R ρ) := by
  intro h
  have heq := h.2 3 (by decide) (571/800) (by norm_num) (by norm_num)
  have hb := TriangleAnalysis.tau_bound (fun m _ =>
    ⟨family m, family_edges m, family_max m⟩)
  rw [heq] at hb
  norm_num [predicted] at hb

end TriangleCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_09560.main) := by
  exact TriangleCounterexample.root_false
