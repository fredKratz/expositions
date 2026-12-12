import OMAStatements.S_arxiv_2610_20088
import Mathlib

namespace Proof_S_arxiv_2610_20088

open OMA.S_arxiv_2610_20088

/-- A path on four vertices, with a doubled middle edge and a loop at each end. -/
def source : Fin 6 → Fin 4 := ![0, 0, 1, 1, 2, 3]
def target : Fin 6 → Fin 4 := ![0, 1, 2, 2, 3, 3]
def weight : Fin 6 → ℕ := ![43, 35, 40, 40, 45, 37]

def graph : MetricGraph (Fin 4) (Fin 6) where
  source := source
  target := target
  length a := weight a

lemma graph_connected : (underlying graph).Connected := by
  have step (u v : Fin 4) (a : Fin 6) (hne : u ≠ v)
      (hs : source a = u) (ht : target a = v) : (underlying graph).Reachable u v := by
    apply SimpleGraph.Adj.reachable
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨a, hs, ht⟩⟩
  have h01 := step 0 1 1 (by decide) rfl rfl
  have h12 := step 1 2 2 (by decide) rfl rfl
  have h23 := step 2 3 4 (by decide) rfl rfl
  have from_zero (u : Fin 4) : (underlying graph).Reachable 0 u := by
    fin_cases u
    · exact SimpleGraph.Reachable.refl _
    · exact h01
    · exact h01.trans h12
    · exact h01.trans (h12.trans h23)
  exact SimpleGraph.Connected.mk fun u v => (from_zero u).symm.trans (from_zero v)

lemma weight_lower (a : Fin 6) : 35 ≤ weight a := by
  fin_cases a <;> decide

lemma graph_pos (a : Fin 6) : 0 < graph.length a := by
  change (0 : ℝ) < (weight a : ℝ)
  exact_mod_cast (show 0 < weight a by have := weight_lower a; omega)

lemma graph_total : (∑ a : Fin 6, graph.length a) = 240 := by
  change (∑ a : Fin 6, (weight a : ℝ)) = 240
  rw [← Nat.cast_sum]
  exact_mod_cast (show (∑ a : Fin 6, weight a) = 240 by decide)

abbrev D := Dart (Fin 6)

lemma path_length_lower (p : List D) :
    35 * (p.length : ℝ) ≤ (p.map fun d => graph.length d.1).sum := by
  induction p with
  | nil => simp
  | cons d p ih =>
    have hd : (35 : ℝ) ≤ graph.length d.1 := by
      change (35 : ℝ) ≤ (weight d.1 : ℝ)
      exact_mod_cast weight_lower d.1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

/-- The empty, one-dart and two-dart paths preceding a lifted edge. -/
abbrev ShortLift := (D ⊕ (D × D) ⊕ (D × D × D))
abbrev Lift := List D × D

def shortLift : ShortLift ↪ Lift where
  toFun
    | .inl d => ([], d)
    | .inr (.inl (a, d)) => ([a], d)
    | .inr (.inr (a, b, d)) => ([a, b], d)
  inj' := by
    intro x y h
    rcases x with d | ⟨a, d⟩ | ⟨a, b, d⟩ <;>
      rcases y with d' | ⟨a', d'⟩ | ⟨a', b', d'⟩ <;> simp_all [and_assoc]

lemma shortLift_surj (s : Lift) (h : s.1.length < 3) : ∃ i, shortLift i = s := by
  rcases s with ⟨p, d⟩
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p⟩⟩⟩
  · exact ⟨.inl d, rfl⟩
  · exact ⟨.inr (.inl (a, d)), rfl⟩
  · exact ⟨.inr (.inr (a, b, d)), rfl⟩
  · simp only [List.length_cons] at h
    omega

instance (u : Fin 4) (p : List D) : Decidable (IsReducedFrom graph u p) := by
  unfold IsReducedFrom
  infer_instance

def lengthNat (p : List D) : ℕ := (p.map fun d => weight d.1).sum

def liftNat (u : Fin 4) (r : ℕ) (s : Lift) : ℕ :=
  if IsReducedFrom graph u (s.1 ++ [s.2]) then min (weight s.2.1) (r - lengthNat s.1)
  else 0

lemma lengthNat_cast (p : List D) :
    (lengthNat p : ℝ) = (p.map fun d => graph.length d.1).sum := by
  induction p with
  | nil => simp [lengthNat]
  | cons d p ih =>
    change ((weight d.1 + lengthNat p : ℕ) : ℝ) =
      graph.length d.1 + (p.map fun d => graph.length d.1).sum
    rw [Nat.cast_add, ih]
    rfl

lemma clip_cast (w r s : ℕ) :
    (min w (r - s) : ℕ) = (min (w : ℝ) (max 0 ((r : ℝ) - s)) : ℝ) := by
  rw [Nat.cast_min]
  by_cases h : s ≤ r
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have h' : r ≤ s := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h'))]

noncomputable def liftReal (u : Fin 4) (R : ℝ) (s : Lift) : ℝ :=
  @ite ℝ (IsReducedFrom graph u (s.1 ++ [s.2])) (Classical.propDecidable _)
    (min (graph.length s.2.1) (max 0 (R - (s.1.map fun d => graph.length d.1).sum))) 0

lemma liftNat_cast (u : Fin 4) (r : ℕ) (s : Lift) :
    (liftNat u r s : ℝ) = liftReal u r s := by
  unfold liftNat liftReal
  by_cases h : IsReducedFrom graph u (s.1 ++ [s.2])
  · rw [if_pos h, if_pos h, clip_cast, lengthNat_cast]
    rfl
  · rw [if_neg h, if_neg h, Nat.cast_zero]

def coverNat (u : Fin 4) (r : ℕ) : ℕ :=
  ∑ i : ShortLift, liftNat u r (shortLift i)

lemma cover_eq (u : Fin 4) (r : ℕ) (hr : r ≤ 100) :
    coverBallLength graph u r = (coverNat u r : ℝ) := by
  classical
  let s : Finset Lift := Finset.univ.map shortLift
  have outside (j : Lift) (hj : j ∉ s) : liftReal u r j = 0 := by
    have hlen : 3 ≤ j.1.length := by
      by_contra! h
      obtain ⟨i, hi⟩ := shortLift_surj j h
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hlen' : (3 : ℝ) ≤ j.1.length := by exact_mod_cast hlen
    have hr' : (r : ℝ) ≤ 100 := by exact_mod_cast hr
    have hsum := path_length_lower j.1
    have hz : (r : ℝ) - (j.1.map fun d => graph.length d.1).sum ≤ 0 := by linarith
    unfold liftReal
    rw [max_eq_left hz, min_eq_right (graph_pos j.2.1).le]
    split_ifs <;> rfl
  change (∑' j : Lift, liftReal u r j) = _
  rw [tsum_eq_sum outside, Finset.sum_map, coverNat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (liftNat_cast u r (shortLift i)).symm

lemma model_eq_small (r : ℝ) (hr : r ≤ 100) :
    trivalentBallLength 40 r =
      ∑ j ∈ Finset.range 3, (3 : ℝ) * 2 ^ j * min 40 (max 0 (r - (j : ℝ) * 40)) := by
  unfold trivalentBallLength
  apply tsum_eq_sum
  intro j hj
  have h : 3 ≤ j := by simpa using hj
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast h
  have hz : r - (j : ℝ) * 40 ≤ 0 := by linarith
  rw [max_eq_left hz, min_eq_right (by norm_num : (0 : ℝ) ≤ 40), mul_zero]

lemma model_sixty : trivalentBallLength 40 60 = 240 := by
  rw [model_eq_small 60 (by norm_num)]
  norm_num [Finset.sum_range_succ, min_def, max_def]

lemma model_hundred : trivalentBallLength 40 100 = 600 := by
  rw [model_eq_small 100 (by norm_num)]
  norm_num [Finset.sum_range_succ, min_def, max_def]

-- Radius 60 reaches into the second layer of lifted edges, and 100 into the third.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cover_values :
    coverNat 0 60 = 239 ∧ coverNat 1 100 = 599 ∧
      coverNat 2 60 = 235 ∧ coverNat 3 100 = 599 := by
  decide +kernel

lemma no_center (u : Fin 4) :
    ∃ R : ℝ, 0 ≤ R ∧ coverBallLength graph u R < trivalentBallLength 40 R := by
  obtain ⟨h0, h1, h2, h3⟩ := cover_values
  fin_cases u
  · refine ⟨(60 : ℕ), by norm_num, ?_⟩
    change coverBallLength graph 0 ((60 : ℕ) : ℝ) < _
    rw [cover_eq _ 60 (by decide), h0]
    norm_num [model_sixty]
  · refine ⟨(100 : ℕ), by norm_num, ?_⟩
    change coverBallLength graph 1 ((100 : ℕ) : ℝ) < _
    rw [cover_eq _ 100 (by decide), h1]
    norm_num [model_hundred]
  · refine ⟨(60 : ℕ), by norm_num, ?_⟩
    change coverBallLength graph 2 ((60 : ℕ) : ℝ) < _
    rw [cover_eq _ 60 (by decide), h2]
    norm_num [model_sixty]
  · refine ⟨(100 : ℕ), by norm_num, ?_⟩
    change coverBallLength graph 3 ((100 : ℕ) : ℝ) < _
    rw [cover_eq _ 100 (by decide), h3]
    norm_num [model_hundred]

end Proof_S_arxiv_2610_20088

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_20088.main) := by
  intro h
  open Proof_S_arxiv_2610_20088 in
  obtain ⟨u, hu⟩ := h 4 6 graph graph_connected graph_pos (by decide) 40
    (by norm_num) (by rw [graph_total]; norm_num)
  obtain ⟨R, hR, hlt⟩ := Proof_S_arxiv_2610_20088.no_center u
  exact (not_lt_of_ge (hu R hR)) hlt
