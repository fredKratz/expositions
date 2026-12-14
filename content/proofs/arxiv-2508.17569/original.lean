import OMAStatements.S_arxiv_2508_17569
import Mathlib

-- Disproof of arxiv-2508.17569 (Boriboon-Kittipassorn, Conjecture 4: m(n, d) = C(n - d, 2) + n + 2).
-- Credit: @SulkBash
--
-- For n = 7 and d = 3 the conjectured value is C(4, 2) + 9 = 15, but already 14 edges suffice:
-- every bridgeless graph on 7 vertices with at least 14 edges has an orientation of diameter at
-- most 3 (`forces`). Hence 14 belongs to the set whose least element is claimed to be 15.
--
-- Proof of `forces`: a bridgeless graph has minimum degree delta >= 2. Relabel the vertices so that
-- a vertex of minimum degree becomes 6 and its neighbourhood becomes {0, ..., delta - 1}
-- (`relabel`, via `Equiv.ofFiberEquiv`). The graph is then determined by delta and the 15 inner
-- adjacencies, and the degree and size conditions become linear guards on those bits. The kernel
-- check `caseD` verifies, for every such case, that one of 38 fixed tournaments, restricted to
-- the edges, has diameter at most 3 (bitmask BFS, proved sound in `diamOK_sound`).

namespace OMA.Disproof_arxiv_2508_17569
open OMA.S_arxiv_2508_17569

def pidx (a b : ℕ) : ℕ := a * (13 - a) / 2 + (b - a - 1)

def dirB (T : ℕ) (a b : Fin 7) : Bool :=
  if a.val < b.val then !T.testBit (pidx a.val b.val) else T.testBit (pidx b.val a.val)

def arc (E T : ℕ) (a b : Fin 7) : Bool :=
  (a != b) && E.testBit (pidx (min a.val b.val) (max a.val b.val)) && dirB T a b

def outMask (E T : ℕ) (a : Fin 7) : ℕ :=
  (if arc E T a 0 then 2 ^ 0 else 0) ||| (if arc E T a 1 then 2 ^ 1 else 0) |||
  (if arc E T a 2 then 2 ^ 2 else 0) ||| (if arc E T a 3 then 2 ^ 3 else 0) |||
  (if arc E T a 4 then 2 ^ 4 else 0) ||| (if arc E T a 5 then 2 ^ 5 else 0) |||
  (if arc E T a 6 then 2 ^ 6 else 0)

def stepMask (E T r : ℕ) : ℕ :=
  r ||| (if r.testBit 0 then outMask E T 0 else 0) ||| (if r.testBit 1 then outMask E T 1 else 0) |||
  (if r.testBit 2 then outMask E T 2 else 0) ||| (if r.testBit 3 then outMask E T 3 else 0) |||
  (if r.testBit 4 then outMask E T 4 else 0) ||| (if r.testBit 5 then outMask E T 5 else 0) |||
  (if r.testBit 6 then outMask E T 6 else 0)

def reachMask (E T : ℕ) (s : Fin 7) : ℕ → ℕ
  | 0 => 2 ^ s.val
  | k + 1 => stepMask E T (reachMask E T s k)

def diamOK (E T : ℕ) : Bool :=
  reachMask E T 0 3 == 127 && reachMask E T 1 3 == 127 && reachMask E T 2 3 == 127 &&
  reachMask E T 3 3 == 127 && reachMask E T 4 3 == 127 && reachMask E T 5 3 == 127 &&
  reachMask E T 6 3 == 127

theorem testBit_ite_pow (c : Bool) (j m : ℕ) :
    (if c = true then 2 ^ j else 0).testBit m = (c && decide (j = m)) := by
  cases c <;> simp [Nat.testBit_two_pow]

theorem testBit_ite (c : Bool) (x m : ℕ) :
    (if c = true then x else 0).testBit m = (c && x.testBit m) := by
  cases c <;> simp

theorem outMask_testBit (E T : ℕ) (a v : Fin 7) :
    (outMask E T a).testBit v.val = arc E T a v := by
  unfold outMask
  simp only [Nat.testBit_lor, testBit_ite_pow, -Nat.reducePow]
  fin_cases v <;> simp

theorem reach_snoc {V : Type*} {O : V → V → Prop} :
    ∀ (k : ℕ) (s w v : V), ReachWithin O k s w → O w v → ReachWithin O (k + 1) s v
  | 0, s, w, v, h, hwv => by
    simp only [ReachWithin] at h ⊢
    subst h
    exact Or.inr ⟨v, hwv, rfl⟩
  | k + 1, s, w, v, h, hwv => by
    simp only [ReachWithin] at h ⊢
    rcases h with h | ⟨x, hsx, hxw⟩
    · exact Or.inl (reach_snoc k s w v h hwv)
    · exact Or.inr ⟨x, hsx, reach_snoc k x w v hxw hwv⟩

theorem reach_sound (E T : ℕ) (s : Fin 7) :
    ∀ (k : ℕ) (v : Fin 7), (reachMask E T s k).testBit v.val = true →
      ReachWithin (fun a b => arc E T a b = true) k s v
  | 0, v, h => by
    simp only [reachMask, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact Fin.ext h
  | k + 1, v, h => by
    simp only [reachMask, stepMask, Nat.testBit_lor, testBit_ite, outMask_testBit,
      Bool.or_eq_true, Bool.and_eq_true] at h
    have IH := reach_sound E T s k
    rcases h with ((((((((h | ⟨h0, h0'⟩) | ⟨h1, h1'⟩) | ⟨h2, h2'⟩) | ⟨h3, h3'⟩) | ⟨h4, h4'⟩) |
      ⟨h5, h5'⟩) | ⟨h6, h6'⟩))
    · exact Or.inl (IH v h)
    · exact reach_snoc k s 0 v (IH 0 h0) h0'
    · exact reach_snoc k s 1 v (IH 1 h1) h1'
    · exact reach_snoc k s 2 v (IH 2 h2) h2'
    · exact reach_snoc k s 3 v (IH 3 h3) h3'
    · exact reach_snoc k s 4 v (IH 4 h4) h4'
    · exact reach_snoc k s 5 v (IH 5 h5) h5'
    · exact reach_snoc k s 6 v (IH 6 h6) h6'

theorem diamOK_sound (E T : ℕ) (h : diamOK E T = true) :
    ∀ u v : Fin 7, ReachWithin (fun a b => arc E T a b = true) 3 u v := by
  simp only [diamOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  intro u v
  apply reach_sound
  have key : ∀ w : Fin 7, (127 : ℕ).testBit w.val = true := by decide
  fin_cases u
  · rw [show ((⟨0, _⟩ : Fin 7)) = 0 from rfl, h0]; exact key v
  · rw [show ((⟨1, _⟩ : Fin 7)) = 1 from rfl, h1]; exact key v
  · rw [show ((⟨2, _⟩ : Fin 7)) = 2 from rfl, h2]; exact key v
  · rw [show ((⟨3, _⟩ : Fin 7)) = 3 from rfl, h3]; exact key v
  · rw [show ((⟨4, _⟩ : Fin 7)) = 4 from rfl, h4]; exact key v
  · rw [show ((⟨5, _⟩ : Fin 7)) = 5 from rfl, h5]; exact key v
  · rw [show ((⟨6, _⟩ : Fin 7)) = 6 from rfl, h6]; exact key v

theorem dirB_swap (T : ℕ) (a b : Fin 7) (hab : a ≠ b) : dirB T b a = !dirB T a b := by
  unfold dirB
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [h, not_lt.mpr h.le]
  · exact absurd (Fin.ext h) hab
  · simp [h, not_lt.mpr h.le]

/-- An orientation of a graph whose adjacency is given by the edge mask `E`. -/
theorem orientation_of_mask (G : SimpleGraph (Fin 7)) (E T : ℕ)
    (hG : ∀ a b, G.Adj a b ↔ (a ≠ b ∧ E.testBit (pidx (min a.val b.val) (max a.val b.val)) = true))
    (h : diamOK E T = true) : HasOrientationOfDiamLE G 3 := by
  refine ⟨fun a b => arc E T a b = true, ⟨?_, ?_, ?_⟩, diamOK_sound E T h⟩
  · intro a b hab
    simp only [arc, Bool.and_eq_true, bne_iff_ne, ne_eq] at hab
    exact (hG a b).2 ⟨hab.1.1, hab.1.2⟩
  · intro a b hab
    obtain ⟨hne, hbit⟩ := (hG a b).1 hab
    have hbit' : E.testBit (pidx (min b.val a.val) (max b.val a.val)) = true := by
      rwa [min_comm, max_comm]
    have hsw := dirB_swap T a b hne
    cases hd : dirB T a b
    · right
      simp only [arc, Bool.and_eq_true, bne_iff_ne, ne_eq, hbit', hsw, hd]
      exact ⟨⟨Ne.symm hne, trivial⟩, rfl⟩
    · left
      simp only [arc, Bool.and_eq_true, bne_iff_ne, ne_eq, hbit, hd]
      exact ⟨⟨hne, trivial⟩, trivial⟩
  · intro a b hab hba
    simp only [arc, Bool.and_eq_true, bne_iff_ne, ne_eq] at hab hba
    have hsw := dirB_swap T a b hab.1.1
    rw [hsw, hab.2] at hba
    exact absurd hba.2 (by decide)

end OMA.Disproof_arxiv_2508_17569

/-! ## Glue: from an arbitrary bridgeless graph to the finite check -/

namespace OMA.Disproof_arxiv_2508_17569

open OMA.S_arxiv_2508_17569

/-- Edge mask from `δ` (vertex `6` adjacent exactly to `0, …, δ-1`) and the 15 inner bits. -/
def mk (δ : ℕ) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool) : ℕ :=
  (if b0 then 2 ^ 0 else 0) ||| (if b1 then 2 ^ 1 else 0) ||| (if b2 then 2 ^ 2 else 0) |||
  (if b3 then 2 ^ 3 else 0) ||| (if b4 then 2 ^ 4 else 0) ||| (if decide (0 < δ) then 2 ^ 5 else 0) |||
  (if b5 then 2 ^ 6 else 0) ||| (if b6 then 2 ^ 7 else 0) ||| (if b7 then 2 ^ 8 else 0) |||
  (if b8 then 2 ^ 9 else 0) ||| (if decide (1 < δ) then 2 ^ 10 else 0) |||
  (if b9 then 2 ^ 11 else 0) ||| (if b10 then 2 ^ 12 else 0) ||| (if b11 then 2 ^ 13 else 0) |||
  (if decide (2 < δ) then 2 ^ 14 else 0) ||| (if b12 then 2 ^ 15 else 0) |||
  (if b13 then 2 ^ 16 else 0) ||| (if decide (3 < δ) then 2 ^ 17 else 0) |||
  (if b14 then 2 ^ 18 else 0) ||| (if decide (4 < δ) then 2 ^ 19 else 0) |||
  (if decide (5 < δ) then 2 ^ 20 else 0)

/-- The covering library of 38 tournaments on `Fin 7` (one bit per pair). -/
def lib : List ℕ :=
  [66529, 1815687, 1918237, 148378, 89299, 1822102, 1398286, 1717845, 189157, 1032614, 1496094,
    1324340, 254113, 1879114, 736376, 763026, 1592177, 678699, 5660, 2029665, 407786, 5136,
    734449, 260582, 1103581, 88662, 1437022, 1835828, 1285278, 1452521, 1613010, 812044, 916206,
    259724, 231062, 2747, 867667, 535545]

/-- Some tournament of the library orients the edge mask `E` with diameter at most `3`. -/
def checkE (E : ℕ) : Bool := lib.any (diamOK E)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The finite check: for every `δ ∈ [2, 6]` and every inner graph in which every vertex has
degree at least `δ` and at most `1 + δ` of the 15 inner pairs are missing (that is, at least 14
edges), some tournament of the library gives an orientation of diameter at most `3`. -/
theorem caseD (δ : ℕ) (hδ : 2 ≤ δ ∧ δ ≤ 6) : ∀ b0 b1 b2 b3 b4 : Bool,
    δ ≤ (decide (0 < δ)).toNat + b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat →
    (!b0).toNat + (!b1).toNat + (!b2).toNat + (!b3).toNat + (!b4).toNat ≤ 1 + δ →
    ∀ b5 b6 b7 b8 : Bool,
    δ ≤ (decide (1 < δ)).toNat + b0.toNat + b5.toNat + b6.toNat + b7.toNat + b8.toNat →
    (!b0).toNat + (!b1).toNat + (!b2).toNat + (!b3).toNat + (!b4).toNat + (!b5).toNat +
      (!b6).toNat + (!b7).toNat + (!b8).toNat ≤ 1 + δ →
    ∀ b9 b10 b11 : Bool,
    δ ≤ (decide (2 < δ)).toNat + b1.toNat + b5.toNat + b9.toNat + b10.toNat + b11.toNat →
    (!b0).toNat + (!b1).toNat + (!b2).toNat + (!b3).toNat + (!b4).toNat + (!b5).toNat +
      (!b6).toNat + (!b7).toNat + (!b8).toNat + (!b9).toNat + (!b10).toNat + (!b11).toNat ≤ 1 + δ →
    ∀ b12 b13 : Bool,
    δ ≤ (decide (3 < δ)).toNat + b2.toNat + b6.toNat + b9.toNat + b12.toNat + b13.toNat →
    ∀ b14 : Bool,
    δ ≤ (decide (4 < δ)).toNat + b3.toNat + b7.toNat + b10.toNat + b12.toNat + b14.toNat →
    δ ≤ (decide (5 < δ)).toNat + b4.toNat + b8.toNat + b11.toNat + b13.toNat + b14.toNat →
    (!b0).toNat + (!b1).toNat + (!b2).toNat + (!b3).toNat + (!b4).toNat + (!b5).toNat +
      (!b6).toNat + (!b7).toNat + (!b8).toNat + (!b9).toNat + (!b10).toNat + (!b11).toNat +
      (!b12).toNat + (!b13).toNat + (!b14).toNat ≤ 1 + δ →
    checkE (mk δ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14) = true := by
  obtain ⟨h1, h2⟩ := hδ
  interval_cases δ <;> decide +kernel

theorem ite_toNat (p : Prop) [Decidable p] : (if p then 1 else 0) = (decide p).toNat := by
  by_cases hp : p <;> simp [hp]

theorem not_toNat (b : Bool) : (!b).toNat = 1 - b.toNat := by cases b <;> rfl

theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem deg_eq_sum (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (i : Fin 7) :
    G.degree i = ∑ j, if G.Adj i j then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]

/-- A bridgeless graph on 7 vertices has minimum degree at least 2. -/
theorem two_le_degree (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (h : IsBridgeless G)
    (v : Fin 7) : 2 ≤ G.degree v := by
  by_contra hlt
  push_neg at hlt
  interval_cases hd : G.degree v
  · -- degree 0 contradicts connectedness
    have := h.1.preconnected.degree_pos_of_nontrivial v
    omega
  · -- degree 1: the unique edge is a bridge
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hd
    obtain ⟨u, hu⟩ := hd
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).1 (by rw [hu]; simp)
    have hnb := h.2 s(v, u) ((SimpleGraph.mem_edgeSet _).2 hvu)
    rw [SimpleGraph.isBridge_iff, not_not] at hnb
    obtain ⟨p⟩ := hnb
    cases p with
    | nil => exact G.irrefl hvu
    | cons hadj _ =>
      rw [SimpleGraph.deleteEdges_adj] at hadj
      have hx : _ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.1
      rw [hu, Finset.mem_singleton] at hx
      subst hx
      exact hadj.2 (Set.mem_singleton _)

end OMA.Disproof_arxiv_2508_17569

namespace OMA.Disproof_arxiv_2508_17569

open OMA.S_arxiv_2508_17569

/-- The adjacency of a graph with `N(6) = {0, …, δ-1}` is read off its edge mask. -/
theorem mask_adj (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (δ : ℕ)
    (h6 : ∀ i : Fin 7, G.Adj i 6 ↔ (i ≠ 6 ∧ i.val < δ)) (a b : Fin 7) :
    G.Adj a b ↔ (a ≠ b ∧ (mk δ (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))).testBit
        (pidx (min a.val b.val) (max a.val b.val)) = true) := by
  have key : ∀ a b : Fin 7, a.val < b.val → (G.Adj a b ↔ (mk δ (decide (G.Adj 0 1))
      (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 3 4))
      (decide (G.Adj 3 5)) (decide (G.Adj 4 5))).testBit (pidx a.val b.val) = true) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp only [mk, pidx, Nat.testBit_lor, testBit_ite_pow, -Nat.reducePow] <;> simp [h6]
  rcases lt_trichotomy a.val b.val with h | h | h
  · rw [key a b h, min_eq_left h.le, max_eq_right h.le]
    exact ⟨fun hh => ⟨Fin.ne_of_val_ne h.ne, hh⟩, fun hh => hh.2⟩
  · have hab : a = b := Fin.ext h
    subst hab
    simp
  · rw [G.adj_comm, key b a h, min_eq_right h.le, max_eq_left h.le]
    exact ⟨fun hh => ⟨Fin.ne_of_val_ne h.ne', hh⟩, fun hh => hh.2⟩

set_option maxHeartbeats 4000000 in
/-- Graphs in normal form (`N(6) = {0, …, δ-1}`, minimum degree `δ`, at least 14 edges) have an
orientation of diameter at most `3`. -/
theorem normal_good (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (δ : ℕ) (hδ : 2 ≤ δ ∧ δ ≤ 6)
    (h6 : ∀ i : Fin 7, G.Adj i 6 ↔ (i ≠ 6 ∧ i.val < δ)) (hdeg : ∀ u, δ ≤ G.degree u)
    (hdeg6 : G.degree 6 = δ) (hE : 14 ≤ G.edgeFinset.card) : HasOrientationOfDiamLE G 3 := by
  have e0 : decide (G.Adj 0 6) = decide (0 < δ) := by rw [decide_eq_decide, h6]; simp
  have e1 : decide (G.Adj 1 6) = decide (1 < δ) := by rw [decide_eq_decide, h6]; simp
  have e2 : decide (G.Adj 2 6) = decide (2 < δ) := by rw [decide_eq_decide, h6]; simp
  have e3 : decide (G.Adj 3 6) = decide (3 < δ) := by rw [decide_eq_decide, h6]; simp
  have e4 : decide (G.Adj 4 6) = decide (4 < δ) := by rw [decide_eq_decide, h6]; simp
  have e5 : decide (G.Adj 5 6) = decide (5 < δ) := by rw [decide_eq_decide, h6]; simp
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_seven] at hsum
  have d0 := deg_eq_sum G 0
  have d1 := deg_eq_sum G 1
  have d2 := deg_eq_sum G 2
  have d3 := deg_eq_sum G 3
  have d4 := deg_eq_sum G 4
  have d5 := deg_eq_sum G 5
  have d6 := deg_eq_sum G 6
  simp only [Fin.sum_univ_seven, ite_toNat] at d0 d1 d2 d3 d4 d5 d6
  simp only [G.adj_comm 1 0, G.adj_comm 2 0, G.adj_comm 2 1, G.adj_comm 3 0, G.adj_comm 3 1,
    G.adj_comm 3 2, G.adj_comm 4 0, G.adj_comm 4 1, G.adj_comm 4 2, G.adj_comm 4 3,
    G.adj_comm 5 0, G.adj_comm 5 1, G.adj_comm 5 2, G.adj_comm 5 3, G.adj_comm 5 4,
    G.adj_comm 6 0, G.adj_comm 6 1, G.adj_comm 6 2, G.adj_comm 6 3, G.adj_comm 6 4,
    G.adj_comm 6 5, SimpleGraph.irrefl, decide_false, Bool.toNat_false, e0, e1, e2, e3, e4, e5,
    add_zero, zero_add] at d0 d1 d2 d3 d4 d5 d6
  have g0 := hdeg 0
  have g1 := hdeg 1
  have g2 := hdeg 2
  have g3 := hdeg 3
  have g4 := hdeg 4
  have g5 := hdeg 5
  have t01 := not_toNat (decide (G.Adj 0 1))
  have t02 := not_toNat (decide (G.Adj 0 2))
  have t03 := not_toNat (decide (G.Adj 0 3))
  have t04 := not_toNat (decide (G.Adj 0 4))
  have t05 := not_toNat (decide (G.Adj 0 5))
  have t12 := not_toNat (decide (G.Adj 1 2))
  have t13 := not_toNat (decide (G.Adj 1 3))
  have t14 := not_toNat (decide (G.Adj 1 4))
  have t15 := not_toNat (decide (G.Adj 1 5))
  have t23 := not_toNat (decide (G.Adj 2 3))
  have t24 := not_toNat (decide (G.Adj 2 4))
  have t25 := not_toNat (decide (G.Adj 2 5))
  have t34 := not_toNat (decide (G.Adj 3 4))
  have t35 := not_toNat (decide (G.Adj 3 5))
  have t45 := not_toNat (decide (G.Adj 4 5))
  have l01 := toNat_le (decide (G.Adj 0 1))
  have l02 := toNat_le (decide (G.Adj 0 2))
  have l03 := toNat_le (decide (G.Adj 0 3))
  have l04 := toNat_le (decide (G.Adj 0 4))
  have l05 := toNat_le (decide (G.Adj 0 5))
  have l12 := toNat_le (decide (G.Adj 1 2))
  have l13 := toNat_le (decide (G.Adj 1 3))
  have l14 := toNat_le (decide (G.Adj 1 4))
  have l15 := toNat_le (decide (G.Adj 1 5))
  have l23 := toNat_le (decide (G.Adj 2 3))
  have l24 := toNat_le (decide (G.Adj 2 4))
  have l25 := toNat_le (decide (G.Adj 2 5))
  have l34 := toNat_le (decide (G.Adj 3 4))
  have l35 := toNat_le (decide (G.Adj 3 5))
  have l45 := toNat_le (decide (G.Adj 4 5))
  have hc := caseD δ hδ (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (by omega) (by omega)
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5))
    (by omega) (by omega)
    (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (by omega) (by omega)
    (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (by omega)
    (decide (G.Adj 4 5)) (by omega) (by omega) (by omega)
  obtain ⟨T, -, hT⟩ := List.any_eq_true.1 hc
  exact orientation_of_mask G _ T (mask_adj G δ h6) hT

end OMA.Disproof_arxiv_2508_17569

namespace OMA.Disproof_arxiv_2508_17569

open OMA.S_arxiv_2508_17569

/-- The target classes: `6 ↦ 2`, `i < δ ↦ 0`, the rest `↦ 1`. -/
def stdCls (δ : ℕ) (i : Fin 7) : Fin 3 := if i = 6 then 2 else if i.val < δ then 0 else 1

theorem std_card0 (δ : ℕ) (h : δ ≤ 6) :
    (Finset.univ.filter fun i => stdCls δ i = 0).card = δ := by
  interval_cases δ <;> decide

theorem std_card1 (δ : ℕ) (h : δ ≤ 6) :
    (Finset.univ.filter fun i => stdCls δ i = 1).card = 6 - δ := by
  interval_cases δ <;> decide

theorem std_card2 (δ : ℕ) (h : δ ≤ 6) :
    (Finset.univ.filter fun i => stdCls δ i = 2).card = 1 := by
  interval_cases δ <;> decide

/-- Relabel so that `v` becomes `6` and its neighbourhood becomes `{0, …, δ-1}`. -/
theorem relabel (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (v : Fin 7) (δ : ℕ)
    (hδ : G.degree v = δ) (h6 : δ ≤ 6) :
    ∃ τ : Fin 7 ≃ Fin 7, τ 6 = v ∧ ∀ i : Fin 7, G.Adj v (τ i) ↔ (i ≠ 6 ∧ i.val < δ) := by
  classical
  let g : Fin 7 → Fin 3 := fun u => if u = v then 2 else if G.Adj v u then 0 else 1
  have hg2 : ∀ u, g u = 2 ↔ u = v := by
    intro u; simp only [g]; split_ifs with h1 h2 <;> simp_all
  have hg0 : ∀ u, g u = 0 ↔ G.Adj v u := by
    intro u; simp only [g]; split_ifs with h1 h2
    · subst h1; simp
    · simp [h2]
    · simp [h2]
  have hf2 : ∀ i, stdCls δ i = 2 ↔ i = 6 := by
    intro i; simp only [stdCls]; split_ifs with h1 h2 <;> simp_all
  have hf0 : ∀ i, stdCls δ i = 0 ↔ (i ≠ 6 ∧ i.val < δ) := by
    intro i; simp only [stdCls]; split_ifs with h1 h2 <;> simp_all
  have cg2 : (Finset.univ.filter fun u => g u = 2).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨v, by ext u; simp [hg2]⟩
  have cg0 : (Finset.univ.filter fun u => g u = 0).card = δ := by
    rw [← hδ, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    congr 1; ext u; simp [hg0]
  have cgall : (Finset.univ.filter fun u => g u = 0).card + (Finset.univ.filter fun u => g u = 1).card
      + (Finset.univ.filter fun u => g u = 2).card = 7 := by
    have : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · rw [show (Finset.univ.filter fun u => g u = 0) ∪ (Finset.univ.filter fun u => g u = 1) ∪
          (Finset.univ.filter fun u => g u = 2) = Finset.univ by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact or_assoc.mpr (this (g u))]
      simp
    · rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2; rcases h1 with h | h <;> rw [h] at h2 <;> simp at h2
    · rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; simp at h2
  have hcard : ∀ c, Fintype.card {i // stdCls δ i = c} = Fintype.card {u // g u = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have s0 := std_card0 δ h6
    have s1 := std_card1 δ h6
    have s2 := std_card2 δ h6
    fin_cases c
    · simp only [Fin.zero_eta] at s0 ⊢; omega
    · simp only [Fin.mk_one] at s1 ⊢; omega
    · simp only [Fin.reduceFinMk] at s2 ⊢; omega
  let e : ∀ c, {i // stdCls δ i = c} ≃ {u // g u = c} := fun c => Fintype.equivOfCardEq (hcard c)
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩
  · have h := Equiv.ofFiberEquiv_map e 6
    rw [show stdCls δ 6 = 2 from (hf2 6).2 rfl] at h
    exact (hg2 _).1 h
  · intro i
    have h := Equiv.ofFiberEquiv_map e i
    rw [← hg0, h, hf0]

theorem reach_comap {O' : Fin 7 → Fin 7 → Prop} (τ : Fin 7 ≃ Fin 7) :
    ∀ (k : ℕ) (u v : Fin 7), ReachWithin O' k (τ.symm u) (τ.symm v) →
      ReachWithin (fun a b => O' (τ.symm a) (τ.symm b)) k u v
  | 0, u, v, h => by
    simp only [ReachWithin] at h ⊢
    exact τ.symm.injective h
  | k + 1, u, v, h => by
    simp only [ReachWithin] at h ⊢
    rcases h with h | ⟨w, hw, hw'⟩
    · exact Or.inl (reach_comap τ k u v h)
    · refine Or.inr ⟨τ w, by simpa using hw, reach_comap τ k (τ w) v (by simpa using hw')⟩

theorem transfer (G : SimpleGraph (Fin 7)) (τ : Fin 7 ≃ Fin 7)
    (h : HasOrientationOfDiamLE (G.comap τ) 3) : HasOrientationOfDiamLE G 3 := by
  obtain ⟨O', ⟨h1, h2, h3⟩, hR⟩ := h
  refine ⟨fun a b => O' (τ.symm a) (τ.symm b), ⟨?_, ?_, ?_⟩,
    fun u v => reach_comap τ 3 u v (hR _ _)⟩
  · intro a b hab
    simpa using h1 _ _ hab
  · intro a b hab
    exact h2 _ _ (by simpa using hab)
  · intro a b hab hba
    exact h3 _ _ hab hba

/-- Every bridgeless graph on 7 vertices with at least 14 edges has an orientation of diameter
at most 3. -/
theorem forces : SizeForces 7 3 14 := by
  intro G _ hbr hE
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun u => G.degree u) Finset.univ_nonempty
  have h2 := two_le_degree G hbr v
  have h6 : G.degree v ≤ 6 := by
    have := G.degree_lt_card_verts v
    simp at this
    omega
  obtain ⟨τ, hτ6, hτN⟩ := relabel G v (G.degree v) rfl h6
  apply transfer G τ
  have iso := SimpleGraph.Iso.comap τ G
  have hdeg : ∀ u, (G.comap τ).degree u = G.degree (τ u) := by
    intro u
    rw [← (SimpleGraph.Iso.comap τ G).degree_eq u, SimpleGraph.Iso.comap_apply]
  apply normal_good (G.comap τ) (G.degree v) ⟨h2, h6⟩
  · intro i
    simp only [SimpleGraph.comap_adj, hτ6]
    rw [G.adj_comm]
    exact hτN i
  · intro u
    rw [hdeg]
    exact hv _ (Finset.mem_univ _)
  · rw [hdeg, hτ6]
  · rw [(SimpleGraph.Iso.comap τ G).card_edgeFinset_eq]
    exact hE

end OMA.Disproof_arxiv_2508_17569

open OMA.Disproof_arxiv_2508_17569 OMA.S_arxiv_2508_17569 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_17569.main) := by
  intro h
  have hlow := (h 7 3 (by norm_num) (by norm_num)).2 forces
  exact absurd hlow (by decide)
