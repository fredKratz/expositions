import OMAStatements.S_arxiv_2106_04083
import Mathlib

/-!
Join an independent five-vertex set to a ten-cycle. The resulting graph
is minimally 7-connected. Its ten pairs of vertices outside the cycle
have ten internally disjoint paths, and all
other pairs have seven. A degree-partitioned graph at the same order
must be complete bipartite with parts of size seven and eight. Its
average connectivity is strictly smaller, so a maximizer cannot be
degree-partitioned.
-/

open scoped BigOperators
open OMA.S_arxiv_2106_04083

namespace OMA.P_arxiv_2106_04083

abbrev V := Fin 15

def q1 (u : V) : Prop := 5 ≤ u.val

def q2 (u : V) (d : ℕ) : V :=
  ⟨5 + (u.val - 5 + d) % 10, by omega⟩

def q3 (u v : V) : Prop :=
  (u.val < 5 ∧ q1 v) ∨ (v.val < 5 ∧ q1 u) ∨
    (q1 u ∧ q1 v ∧ (q2 u 1 = v ∨ q2 v 1 = u))

instance (u : V) : Decidable (q1 u) := by unfold q1; infer_instance
instance : DecidableRel q3 := fun u v => by unfold q3; infer_instance

def q4 : SimpleGraph V where
  Adj := q3
  symm := ⟨by
    intro u v h
    unfold q3 at *
    tauto⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel q4.Adj := inferInstanceAs (DecidableRel q3)

def q5 : List V := (List.finRange 15).take 5
def q6 : List V := (List.finRange 15).drop 5

def q7 (u v : V) : List (List V) :=
  [[], [q2 v 1], [q2 v 9]] ++
    ((q5.filter (· ≠ u)).zip ((List.range 4).map fun i => q2 v (2 + i))).map
      (fun (w, x) => [x, w])

def q8 (u v : V) : List (List V) :=
  let forward := (v.val + 10 - u.val) % 10
  let f := (List.range (forward - 1)).map fun i => q2 u (i + 1)
  let b := (List.range (9 - forward)).map fun i => q2 u (9 - i)
  (q5.map fun h => [h]) ++ [f, b]

def q9 (u v : V) : List (List V) :=
  if q1 u then
    if q1 v then q8 u v else (q7 v u).map List.reverse
  else
    if q1 v then q7 u v else q6.map fun w => [w]

def q10 (u v : V) (i : Fin 7) : List V := (q9 u v)[i.val]?.getD []
def q11 (_u _v : V) (i : Fin 10) : List V := [q6[i.val]?.getD 0]

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)
    (l : List (Fin n)) : Decidable (IsPath G u v l) := by
  unfold IsPath
  infer_instance

instance {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)
    (p : Fin k → List (Fin n)) : Decidable (VertexPacking G u v p) := by
  unfold VertexPacking Function.Injective List.Disjoint
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem q12 : ∀ u v : V, u ≠ v →
    VertexPacking q4 u v (q10 u v) := by decide +kernel

private theorem q13 : ∀ u v : V, u ≠ v → ¬ q1 u → ¬ q1 v →
    VertexPacking q4 u v (q11 u v) := by decide +kernel

private theorem q14 {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) (p : Fin k → List (Fin n))
    (h : VertexPacking G u v p) : k ≤ degree G u ∧ k ≤ degree G v := by
  let neighbors (a : Fin n) := Finset.univ.filter (G.Adj a)
  have bound {a : Fin n} (f : Fin k → Fin n) (hinj : Function.Injective f)
      (hf : ∀ i, G.Adj a (f i)) : k ≤ degree G a := by
    let emb (i : Fin k) : ↥(neighbors a) :=
      ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i⟩⟩
    have hcard := Fintype.card_le_of_injective emb
      (fun i j hij => hinj (congrArg Subtype.val hij))
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  exact ⟨bound _ h.2.2.1 (fun i => (h.1 i).2.1),
    bound _ h.2.2.2 (fun i => G.adj_symm (h.1 i).2.2.1)⟩

private theorem q15 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : localVertex G u v ≤ degree G u ∧ localVertex G u v ≤ degree G v := by
  classical
  have hzero : ∃ p : Fin 0 → List (Fin n), VertexPacking G u v p :=
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have h := Nat.findGreatest_spec
    (P := fun k => ∃ p : Fin k → List (Fin n), VertexPacking G u v p) (Nat.zero_le n) hzero
  obtain ⟨p, hp⟩ := h
  exact q14 G u v p hp

private theorem q16 {n k : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (p : Fin k → List (Fin n)) (hk : k ≤ n) (hp : VertexPacking G u v p) :
    k ≤ localVertex G u v := by
  classical
  exact Nat.le_findGreatest hk ⟨p, hp⟩

private theorem q17 (u v : V) (h : q4.Adj u v) :
    ∃ w : V, let D := q4.deleteEdges {s(u, v)}
      letI : DecidableRel D.Adj := fun a b => decidable_of_iff
        (q4.Adj a b ∧ s(a, b) ≠ s(u, v)) (SimpleGraph.deleteEdges_adj.trans
          (and_congr_right fun _ => Set.mem_singleton_iff.not)).symm
      degree D w = 6 := by
  have aux : ∀ a b : V, q4.Adj a b →
      ∃ w : V, (Finset.univ.filter fun x =>
        q4.Adj w x ∧ s(w, x) ≠ s(a, b)).card = 6 := by decide +kernel
  obtain ⟨w, hw⟩ := aux u v h
  refine ⟨w, ?_⟩
  intro D
  unfold degree
  convert hw using 2
  · ext x
    simp only [D, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, ne_eq]

private theorem q18 : IsMinimallyVertexConnected q4 7 := by
  refine ⟨fun u v h => ⟨q10 u v, q12 u v h⟩, ?_, ?_⟩
  · intro hc
    obtain ⟨p, hp⟩ := hc 5 0 (by decide)
    have := (q14 q4 5 0 p hp).1
    have hdeg : degree q4 5 = 7 := by decide +kernel
    omega
  · intro u v huv hc
    let D := q4.deleteEdges {s(u, v)}
    letI : DecidableRel D.Adj := fun a b => decidable_of_iff
      (q4.Adj a b ∧ s(a, b) ≠ s(u, v)) (SimpleGraph.deleteEdges_adj.trans
          (and_congr_right fun _ => Set.mem_singleton_iff.not)).symm
    obtain ⟨w, hw⟩ := q17 u v huv
    let other : V := if w = 0 then 1 else 0
    have hne : w ≠ other := by
      unfold other
      split <;> simp_all
    obtain ⟨p, hp⟩ := hc w other hne
    have hbound := (q14 D w other p hp).1
    change degree D w = 6 at hw
    omega

private theorem q19 : 1530 ≤ vertexScore q4 := by
  have hsum : (∑ u : V, ∑ v : V, if u = v then 0
      else if q1 u ∨ q1 v then 7 else 10) = 1530 := by decide +kernel
  rw [← hsum]
  unfold vertexScore
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases huv : u = v
  · simp [huv]
  simp only [if_neg huv]
  by_cases hc : q1 u ∨ q1 v
  · rw [if_pos hc]
    exact q16 q4 u v _ (by decide) (q12 u v huv)
  · rw [if_neg hc]
    exact q16 q4 u v _ (by decide)
      (q13 u v huv (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h)))

private theorem q20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hyp : DegreePartitioned G 7) : vertexScore G ≤ 1519 := by
  classical
  let high : Finset V := Finset.univ.filter fun u => 7 < degree G u
  let low : Finset V := Finset.univ.filter fun u => degree G u = 7
  have high_mem (u : V) : u ∈ high ↔ 7 < degree G u := by simp [high]
  have low_mem (u : V) : u ∈ low ↔ degree G u = 7 := by simp [low]
  have count : low.card + high.card ≤ 15 := by
    have disj : Disjoint low high := Finset.disjoint_left.mpr fun u hl hh => by
      have a := (low_mem u).mp hl
      have b := (high_mem u).mp hh
      omega
    have cap : (low ∪ high).card ≤ 15 := by
      simpa using (Finset.card_le_univ (s := low ∪ high))
    simpa [Finset.card_union_of_disjoint disj] using cap
  have small (u : V) (hu : degree G u = 7) : 7 ≤ high.card := by
    have hs : (Finset.univ.filter (G.Adj u)) ⊆ high := by
      intro v hv
      have hadj := (Finset.mem_filter.mp hv).2
      rcases hyp.2 u v hadj with h | h
      · exact (high_mem v).mpr h.2
      · omega
    have hc := Finset.card_le_card hs
    rw [show (Finset.univ.filter (G.Adj u)).card = 7 from hu] at hc
    exact hc
  have big (u : V) (hu : 7 < degree G u) : degree G u ≤ low.card := by
    apply Finset.card_le_card
    intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    rcases hyp.2 u v hadj with h | h
    · omega
    · exact (low_mem v).mpr h.2
  have hhigh : high.card ≤ 7 := by
    by_cases h : high.Nonempty
    · obtain ⟨u, hu⟩ := h
      have a := (high_mem u).mp hu
      have b := big u a
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hdegree (u : V) : degree G u ≤ 8 := by
    by_cases hu : 7 < degree G u
    · have hle := big u hu
      have hnon : (Finset.univ.filter (G.Adj u)).Nonempty :=
        Finset.card_pos.mp (by change 0 < degree G u; omega)
      obtain ⟨v, hv⟩ := hnon
      have hadj := (Finset.mem_filter.mp hv).2
      rcases hyp.2 u v hadj with h | h
      · omega
      · have := small v h.2
        omega
    · omega
  let base (u v : V) : ℕ := if u = v then 0 else 7
  let extra (u v : V) : ℕ := (if u ∈ high then 1 else 0) * (if v ∈ high then 1 else 0)
  have base_sum : (∑ u, ∑ v, base u v) = 1470 := by decide +kernel
  have extra_sum : (∑ u, ∑ v, extra u v) = high.card * high.card := by
    simp only [extra, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite,
      Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    simp
  have point (u v : V) : (if u = v then 0 else localVertex G u v) ≤
      base u v + extra u v := by
    by_cases h : u = v
    · simp [h]
    have hab := q15 G u v
    by_cases hu : u ∈ high <;> by_cases hv : v ∈ high
    · simpa [base, extra, h, hu, hv] using hab.1.trans (hdegree u)
    · have hb : degree G v ≤ 7 := by simpa [high_mem] using hv
      simpa [base, extra, h, hu, hv] using hab.2.trans hb
    · have hb : degree G u ≤ 7 := by simpa [high_mem] using hu
      simpa [base, extra, h, hu, hv] using hab.1.trans hb
    · have hb : degree G u ≤ 7 := by simpa [high_mem] using hu
      simpa [base, extra, h, hu, hv] using hab.1.trans hb
  calc
    vertexScore G ≤ ∑ u, ∑ v, (base u v + extra u v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => point u v
    _ = 1470 + high.card * high.card := by
      simp_rw [Finset.sum_add_distrib]
      rw [base_sum, extra_sum]
    _ ≤ 1519 := by nlinarith

private theorem q21 (G : SimpleGraph V) : vertexScore G ≤ 3375 := by
  classical
  calc
    vertexScore G ≤ ∑ _u : V, ∑ _v : V, 15 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      split
      · omega
      · unfold localVertex
        exact Nat.findGreatest_le _
    _ = 3375 := by decide +kernel

end OMA.P_arxiv_2106_04083

open OMA.P_arxiv_2106_04083

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_04083.main) := by
  classical
  intro conjecture
  let attainable (score : ℕ) : Prop :=
    ∃ G : SimpleGraph V, IsMinimallyVertexConnected G 7 ∧ vertexScore G = score
  let best := Nat.findGreatest attainable 3375
  have hbest : attainable best :=
    Nat.findGreatest_spec (P := attainable) (q21 q4)
      ⟨q4, q18, rfl⟩
  obtain ⟨G, hm, hs⟩ := hbest
  have maximal (H : SimpleGraph V) (h : IsMinimallyVertexConnected H 7) :
      vertexScore H ≤ vertexScore G := by
    rw [hs]
    exact Nat.le_findGreatest (P := attainable) (q21 H) ⟨H, h, rfl⟩
  have partitioned := (conjecture 7 15 (by decide) (by decide) G).1 hm maximal
  have hupper := q20 G partitioned
  have hlower := q19.trans (maximal q4 q18)
  omega
