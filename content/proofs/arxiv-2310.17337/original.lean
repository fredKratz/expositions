import OMAStatements.S_arxiv_2310_17337

/-!
Counterexample to the `C_k`-isolation conjecture of arXiv:2310.17337 (Conjecture 1.5) at `k = 8`:
the truncated tetrahedron `G` (cubic, 12 vertices, 18 edges). For every vertex `v`, the graph
`G - N[v]` still contains an 8-cycle (listed in `cyc v`), so no set with at most one vertex is
`C_8`-isolating and `ι(G, C_8) ≥ 2`, while `(m + 1) / (k + 2) = 19 / 10 < 2`.
Vertices `0, …, 11`; the four triangles are `{0,1,2}`, `{3,4,5}`, `{6,7,8}`, `{9,10,11}`.
-/

namespace OMA.X_arxiv_2310_17337

open OMA.S_arxiv_2310_17337

def E : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 11), (1, 2), (1, 7), (2, 3), (3, 4), (3, 5), (4, 5), (4, 10), (5, 6),
    (6, 7), (6, 8), (7, 8), (8, 9), (9, 10), (9, 11), (10, 11)]

def G : SimpleGraph (Fin 12) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance decAdj : DecidableRel G.Adj := fun a b => by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  infer_instance

/-- `cyc v` is an 8-cycle of `G` avoiding the closed neighbourhood of `v`. -/
def cyc : Fin 12 → Fin 8 → Fin 12 :=
  ![![3, 4, 10, 9, 8, 7, 6, 5], ![3, 4, 10, 11, 9, 8, 6, 5], ![4, 5, 6, 7, 8, 9, 11, 10],
    ![0, 1, 7, 6, 8, 9, 10, 11], ![0, 2, 1, 7, 6, 8, 9, 11], ![0, 2, 1, 7, 8, 9, 10, 11],
    ![0, 1, 2, 3, 4, 10, 9, 11], ![0, 2, 3, 5, 4, 10, 9, 11], ![0, 1, 2, 3, 5, 4, 10, 11],
    ![0, 1, 7, 6, 5, 4, 3, 2], ![0, 1, 7, 8, 6, 5, 3, 2], ![1, 2, 3, 4, 5, 6, 8, 7]]

set_option maxRecDepth 100000 in
lemma cyc_adj : ∀ v : Fin 12, ∀ a b : Fin 8, (a - b = 1 ∨ b - a = 1) →
    G.Adj (cyc v a) (cyc v b) := by decide

set_option maxRecDepth 100000 in
lemma cyc_inj : ∀ v : Fin 12, ∀ a b : Fin 8, cyc v a = cyc v b → a = b := by decide

set_option maxRecDepth 100000 in
lemma cyc_avoid : ∀ v : Fin 12, ∀ i : Fin 8, cyc v i ≠ v ∧ ¬ G.Adj v (cyc v i) := by decide

set_option maxRecDepth 100000 in
lemma deg : ∀ v : Fin 12, G.degree v = 3 := by decide

set_option maxRecDepth 100000 in
lemma path_adj : ∀ a b : Fin 12, a.val + 1 = b.val → G.Adj a b := by decide

def hom (v : Fin 12) : SimpleGraph.cycleGraph 8 →g G :=
  ⟨cyc v, fun {a b} h => cyc_adj v a b ((SimpleGraph.cycleGraph_adj (n := 6)).mp h)⟩

lemma not_isolating (D : Finset (Fin 12)) (hD : D.card ≤ 1) : ¬ IsIsolating G 8 D := by
  intro h
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp hD
  obtain ⟨i, hi⟩ := h (hom v) (fun a b hab => cyc_inj v a b hab)
  rcases hi with hi | ⟨d, hd, hadj⟩
  · exact (cyc_avoid v i).1 (Finset.mem_singleton.mp (hv hi))
  · have hdv : d = v := Finset.mem_singleton.mp (hv hd)
    subst hdv
    exact (cyc_avoid d i).2 hadj

lemma two_le_isoNum : 2 ≤ isoNum G 8 := by
  unfold isoNum
  apply le_csInf
  · exact ⟨_, Finset.univ, rfl, fun f _ => ⟨0, Or.inl (Finset.mem_univ _)⟩⟩
  · rintro n ⟨D, rfl, hD⟩
    by_contra hlt
    exact not_isolating D (by omega) hD

lemma card_edges : Nat.card G.edgeSet = 18 := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

lemma reach : ∀ k : ℕ, ∀ h : k < 12, G.Reachable 0 ⟨k, h⟩ := by
  intro k
  induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro h
    exact (ih (by omega)).trans (path_adj ⟨k, by omega⟩ ⟨k + 1, h⟩ rfl).reachable

lemma connected : G.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨0, fun w => reach w.val w.isLt⟩

lemma not_iso : ¬ Nonempty (G ≃g SimpleGraph.cycleGraph 8) := by
  rintro ⟨e⟩
  have := Fintype.card_congr e.toEquiv
  simp at this

end OMA.X_arxiv_2310_17337

open OMA.X_arxiv_2310_17337 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_17337.main) := by
  intro hmain
  have h := hmain 8 (by norm_num) (Fin 12) G connected not_iso
  rw [card_edges] at h
  have h2 : (2 : ℝ) ≤ (OMA.S_arxiv_2310_17337.isoNum G 8 : ℝ) := by exact_mod_cast two_le_isoNum
  norm_num at h
  linarith
