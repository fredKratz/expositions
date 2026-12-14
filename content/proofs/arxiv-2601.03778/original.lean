import OMAStatements.S_arxiv_2601_03778

namespace Proof_S_arxiv_2601_03778

open OMA.S_arxiv_2601_03778

private abbrev V := Fin 28

/-- Each row lists the three neighbors of a vertex. Switching takes place in the
three cells on vertices 0–3, 4–7, and 8–11. The six vertices 12–17 each meet
two vertices in one cell, and switching replaces those two by their complement.
The two five-vertex caps start at vertices 18 and 23. -/
private def q1 (switched : Bool) : Array (V × V × V) :=
  if switched then
    #[
      (4, 8, 17), (6, 9, 12), (7, 11, 12), (5, 10, 17),
      (0, 10, 15), (3, 8, 15), (1, 9, 13), (2, 11, 13),
      (0, 5, 16), (1, 6, 14), (3, 4, 16), (2, 7, 14),
      (1, 2, 18), (6, 7, 23), (9, 11, 15), (4, 5, 14),
      (8, 10, 17), (0, 3, 16), (12, 19, 20), (18, 21, 22),
      (18, 21, 22), (19, 20, 22), (19, 20, 21), (13, 24, 25),
      (23, 26, 27), (23, 26, 27), (24, 25, 27), (24, 25, 26)]
  else
    #[
      (4, 8, 12), (6, 9, 17), (7, 11, 17), (5, 10, 12),
      (0, 10, 13), (3, 8, 13), (1, 9, 15), (2, 11, 15),
      (0, 5, 14), (1, 6, 16), (3, 4, 14), (2, 7, 16),
      (0, 3, 18), (4, 5, 23), (8, 10, 15), (6, 7, 14),
      (9, 11, 17), (1, 2, 16), (12, 19, 20), (18, 21, 22),
      (18, 21, 22), (19, 20, 22), (19, 20, 21), (13, 24, 25),
      (23, 26, 27), (23, 26, 27), (24, 25, 27), (24, 25, 26)]

private def q2 (switched : Bool) (v : V) : V × V × V :=
  (q1 switched).getD v.val (0, 0, 0)

private def adjacent (switched : Bool) (v w : V) : Prop :=
  w = (q2 switched v).1 ∨
  w = (q2 switched v).2.1 ∨
  w = (q2 switched v).2.2

private instance (b : Bool) (v w : V) : Decidable (adjacent b v w) :=
  inferInstanceAs (Decidable (w = (q2 b v).1 ∨
    w = (q2 b v).2.1 ∨ w = (q2 b v).2.2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem q3 :
    ∀ (b : Bool) (v w : V), adjacent b v w → adjacent b w v := by
  decide +kernel

private theorem q4 : ∀ (b : Bool) (v : V), ¬ adjacent b v v := by
  decide +kernel

private def q5 (b : Bool) : SimpleGraph V where
  Adj := adjacent b
  symm := ⟨q3 b⟩
  loopless := ⟨q4 b⟩

private theorem q6 : ∀ (b : Bool) (v : V),
    (q2 b v).1 ≠ (q2 b v).2.1 ∧
    (q2 b v).1 ≠ (q2 b v).2.2 ∧
    (q2 b v).2.1 ≠ (q2 b v).2.2 := by
  decide +kernel

private theorem q7 (b : Bool) : Cubic (q5 b) := by
  classical
  intro v
  have h : (q5 b).neighborFinset v =
      {(q2 b v).1, (q2 b v).2.1, (q2 b v).2.2} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rfl
  rcases q6 b v with ⟨h₁, h₂, h₃⟩
  rw [SimpleGraph.degree, h]
  simp [h₁, h₂, h₃]

private def q8 : V → V :=
  fun v => (#[4, 17, 7, 10, 0, 8, 9, 2, 5, 6, 3, 16, 18, 23, 15, 14, 11, 1, 12, 22, 21, 20, 19, 13, 27, 26, 25, 24] : Array V).getD v.val 0

private theorem q9 :
    ∀ v : V, q8 (q8 v) = v ∧ adjacent false v (q8 v) := by
  decide +kernel

private theorem q10 : HasPerfectMatching (q5 false) :=
  ⟨q8, fun v => (q9 v).1, fun v => (q9 v).2⟩

/-- An odd set must contain a vertex whose mate is outside the set. -/
private theorem q11 (s : Finset V) (hs : Odd s.card) {mate : V → V}
    (hi : Function.Involutive mate) (hm : ∀ v, (q5 true).Adj v (mate v)) :
    ∃ v ∈ s, mate v ∉ s := by
  classical
  by_contra! hclosed
  let M : (q5 true).Subgraph :=
    { verts := ↑s
      Adj := fun v w => v ∈ s ∧ mate v = w
      adj_sub := by
        rintro v w ⟨_, rfl⟩
        exact hm v
      edge_vert := fun h => h.1
      symm := ⟨by
        rintro v w ⟨hv, rfl⟩
        exact ⟨hclosed v hv, hi v⟩⟩ }
  let inst : Fintype M.verts := inferInstanceAs (Fintype (↑s : Set V))
  have hM : M.IsMatching := by
    intro v hv
    exact ⟨mate v, ⟨hv, rfl⟩, fun _ hw => hw.2.symm⟩
  have he : Even s.card := by
    simpa [M] using @SimpleGraph.Subgraph.IsMatching.even_card _ _ _ inst hM
  exact Nat.not_even_iff_odd.mpr hs he

private def q12 : Finset V := {18, 19, 20, 21, 22}
private def q13 : Finset V := {23, 24, 25, 26, 27}
private def q14 : Finset V := {1, 6, 9}
private def q15 : Finset V := {2, 7, 11}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem q16 :
    ∀ v w : V, adjacent true v w →
      ((v ∈ q12 → w ∉ q12 → v = 18 ∧ w = 12) ∧
       (v ∈ q13 → w ∉ q13 → v = 23 ∧ w = 13)) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem q17 :
    ∀ v w : V, adjacent true v w →
      ((v ∈ q14 → w ∉ q14 → w = 12 ∨ w = 13 ∨ w = 14) ∧
       (v ∈ q15 → w ∉ q15 → w = 12 ∨ w = 13 ∨ w = 14)) := by
  decide +kernel

/-- The bridges to the caps force vertices 12 and 13 to be matched outside
the two triangles. Both triangles then need vertex 14. -/
private theorem q18 : ¬ HasPerfectMatching (q5 true) := by
  rintro ⟨mate, hi, hm⟩
  obtain ⟨a, ha, hma⟩ := q11 q12 (by decide) hi hm
  obtain ⟨b, hb, hmb⟩ := q11 q13 (by decide) hi hm
  obtain ⟨rfl, h12⟩ := (q16 a (mate a) (hm a)).1 ha hma
  obtain ⟨rfl, h13⟩ := (q16 b (mate b) (hm b)).2 hb hmb
  obtain ⟨c, hc, hmc⟩ := q11 q14 (by decide) hi hm
  obtain ⟨d, hd, hmd⟩ := q11 q15 (by decide) hi hm
  have reach (v : V) (h₁ : v ≠ 18) (h₂ : v ≠ 23)
      (h : mate v = 12 ∨ mate v = 13 ∨ mate v = 14) : mate v = 14 := by
    rcases h with h | h | h
    · exact (h₁ (hi.injective (h.trans h12.symm))).elim
    · exact (h₂ (hi.injective (h.trans h13.symm))).elim
    · exact h
  have bounds : ∀ (v : V), (v ∈ q14 ∨ v ∈ q15) → v ≠ 18 ∧ v ≠ 23 := by
    decide +kernel
  have hc14 := reach c (bounds c (.inl hc)).1 (bounds c (.inl hc)).2
    ((q17 c (mate c) (hm c)).1 hc hmc)
  have hd14 := reach d (bounds d (.inr hd)).1 (bounds d (.inr hd)).2
    ((q17 d (mate d) (hm d)).2 hd hmd)
  have hdisj : ∀ v : V, v ∈ q14 → v ∉ q15 := by decide
  exact hdisj c hc (hi.injective (hc14.trans hd14.symm) ▸ hd)

private def q19 (b : Bool) : Matrix V V ℤ :=
  Matrix.of fun v w => if adjacent b v w then 1 else 0

/-- Twice the switching matrix. Its blocks on the cells are J - 2I,
and its block on the remaining vertices is 2I. -/
private def q : Matrix V V ℤ :=
  Matrix.of fun i j =>
    if i.val < 12 ∧ i.val / 4 = j.val / 4 then
      if i = j then -1 else 1
    else if i = j then 2 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem q20 : ∀ i j : V, (q * q) i j = if i = j then 4 else 0 := by
  decide +kernel

private theorem q21 (b : Bool) (v : V) (f : V → ℤ) :
    (∑ w : V, if adjacent b v w then f w else 0) =
      f (q2 b v).1 + (f (q2 b v).2.1 + f (q2 b v).2.2) := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (adjacent b v) =
      {(q2 b v).1, (q2 b v).2.1, (q2 b v).2.2} := by
    ext w
    simp [adjacent]
  rw [h]
  rcases q6 b v with ⟨h₁, h₂, h₃⟩
  simp [Finset.sum_insert, h₁, h₂, h₃]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem q22 :
    ∀ i j : V,
      q (q2 false i).1 j + (q (q2 false i).2.1 j + q (q2 false i).2.2 j) =
        q i (q2 true j).1 + (q i (q2 true j).2.1 + q i (q2 true j).2.2) := by
  decide +kernel

private theorem q23 (i j : V) :
    (q19 false * q) i j = (q * q19 true) i j := by
  have hleft : (q19 false * q) i j =
      ∑ w : V, if adjacent false i w then q w j else 0 := by
    simp [Matrix.mul_apply, q19, ite_mul]
  have hright : (q * q19 true) i j =
      ∑ w : V, if adjacent true j w then q i w else 0 := by
    simp only [Matrix.mul_apply, q19, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact if_congr ⟨q3 true w j, q3 true j w⟩ rfl rfl
  rw [hleft, hright, q21, q21]
  exact q22 i j

private theorem q24 (b : Bool) :
    adjacencyCharacteristicPolynomial (q5 b) = (q19 b).charpoly := by
  unfold adjacencyCharacteristicPolynomial
  congr 1
  ext v w
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : adjacent b v w <;> simp [q19, q5, h]

private theorem q25 :
    adjacencyCharacteristicPolynomial (q5 false) =
    adjacencyCharacteristicPolynomial (q5 true) := by
  rw [q24, q24]
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  apply Polynomial.map_injective (f := f) (Int.cast_injective (α := ℚ))
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  let Q := q.map f
  let P := (1 / 4 : ℚ) • Q
  have hq : Q * Q = (4 : ℚ) • (1 : Matrix V V ℚ) := by
    have hsq : q * q = (4 : ℤ) • (1 : Matrix V V ℤ) := by
      ext i j
      rw [q20, Matrix.smul_apply, Matrix.one_apply]
      split <;> norm_num
    have hmap := congrArg (fun M : Matrix V V ℤ => M.map f) hsq
    rw [Matrix.map_mul] at hmap
    change Q * Q = _ at hmap
    rw [hmap]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split <;> norm_num [f]
  have hQP : Q * P = 1 := by
    rw [show P = (1 / 4 : ℚ) • Q from rfl, Matrix.mul_smul, hq, smul_smul]
    norm_num
  have hPQ : P * Q = 1 := by
    rw [show P = (1 / 4 : ℚ) • Q from rfl, Matrix.smul_mul, hq, smul_smul]
    norm_num
  have hcomm : (q19 false).map f * Q = Q * (q19 true).map f := by
    have hZ : q19 false * q = q * q19 true :=
      Matrix.ext q23
    simpa [Q, Matrix.map_mul] using congrArg (fun M : Matrix V V ℤ => M.map f) hZ
  let A := (q19 false).map f
  let B := (q19 true).map f
  change A.charpoly = B.charpoly
  calc
    A.charpoly = (A * Q * P).charpoly := by rw [mul_assoc, hQP, mul_one]
    _ = (P * (A * Q)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = B.charpoly := by rw [show A * Q = Q * B from hcomm, ← mul_assoc, hPQ, one_mul]

end Proof_S_arxiv_2601_03778

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_03778.main := by
  exact open Proof_S_arxiv_2601_03778 in
    ⟨28, q5 false, q5 true, q7 false, q7 true,
      q25, q10, q18⟩
