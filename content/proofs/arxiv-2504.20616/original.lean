import OMAStatements.S_arxiv_2504_20616

-- Problem: Unavoidable subgraphs in digraphs with large out-degrees
-- Upstream: statements/arxiv-2504.20616.lean, Conjecture 1.7
-- Credit: @kenja-b (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2504_20616
open Finset

namespace GiantSpiderCounterexample

/- The tournament has 9999 vertices and minimum out-degree 4981.
For each sink, a cost on the eleven classes charges every two-arc branch
at least two units. The whole vertex set has cost less than 9962. -/

-- Replace each vertex of this eleven-vertex tournament by a regular cyclic tournament.
-- Bit j in outMask i records the arc from class i to class j.
-- For sink class r, zeroMask and doubleMask give classes of cost zero and two.
-- Every other class has cost one.
 def halfSize : Fin 11 → ℕ :=
  ![897, 181, 25, 191, 95, 528, 1005, 413, 586, 452, 621]

 def outMask : Fin 11 → ℕ :=
  ![346, 736, 1291, 1346, 846, 1181, 932, 1565, 1698, 1069, 83]

 def zeroMask : Fin 11 → ℕ :=
  ![346, 64, 1033, 322, 330, 1181, 932, 1053, 672, 32, 1]

 def doubleMask : Fin 11 → ℕ :=
  ![1700, 260, 80, 676, 1184, 834, 1051, 322, 29, 144, 264]

 abbrev degree : ℕ := 4981
 abbrev size (i : Fin 11) := 2 * halfSize i + 1
 def edge (i j : Fin 11) := (outMask i).testBit j.val
 def cost (r i : Fin 11) : ℕ :=
  if (zeroMask r).testBit i.val then 0 else if (doubleMask r).testBit i.val then 2 else 1

 theorem edge_irrefl : ∀ i, edge i i = false := by decide
 theorem edge_asymm : ∀ i j, edge i j = true → edge j i = false := by decide

theorem degree_bound : ∀ i, degree ≤ halfSize i +
    ∑ j, if edge i j then size j else 0 := by decide

-- The entire tournament has insufficient cost for degree disjoint branches.
theorem cost_bound : ∀ r, (∑ i, size i * cost r i) < 2 * degree := by decide

theorem path_cost : ∀ r a b, (a = b ∨ edge a b = true) →
    (b = r ∨ edge b r = true) → 2 ≤ cost r a + cost r b := by decide

 abbrev Vertex := (i : Fin 11) × Fin (size i)

 def forward {h : ℕ} (t : Fin (2 * h + 1)) : Bool :=
  decide (0 < t.val ∧ t.val ≤ h)

 theorem forward_neg {h : ℕ} (t : Fin (2 * h + 1)) (hf : forward t = true) :
    forward (-t) = false := by
  have ht : 0 < t.val ∧ t.val ≤ h := of_decide_eq_true hf
  have hne : t ≠ 0 := by intro he; simp [he] at ht
  simp [forward, Fin.val_neg, hne]
  omega

 theorem count_forward (h : ℕ) :
    (∑ x : Fin (2 * h + 1), if forward x then 1 else 0) = h := by
  let f : Fin h ↪ Fin (2 * h + 1) :=
    ⟨fun i => ⟨i.val + 1, by omega⟩, fun i j e => Fin.ext (by simpa using congrArg Fin.val e)⟩
  have heq : (univ.filter fun x : Fin (2 * h + 1) => forward x = true) = univ.map f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, forward, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x.val - 1, by omega⟩, by apply Fin.ext; change x.val - 1 + 1 = x.val; omega⟩
    · rintro ⟨i, rfl⟩
      change 0 < i.val + 1 ∧ i.val + 1 ≤ h
      omega
  rw [← card_filter, heq, card_map, card_univ, Fintype.card_fin]

 def adjacent (x y : Vertex) : Bool :=
  if h : x.1 = y.1 then
    forward (y.2 - Fin.cast (congrArg size h) x.2)
  else edge x.1 y.1

 theorem same_class (i : Fin 11) (a b : Fin (size i)) :
    adjacent ⟨i, a⟩ ⟨i, b⟩ = forward (b - a) := by simp [adjacent]

 theorem adjacent_asymm (x y : Vertex) (h : adjacent x y = true) : adjacent y x = false := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  by_cases hij : i = j
  · subst j
    rw [same_class] at h ⊢
    simpa only [neg_sub] using forward_neg _ h
  · simp only [adjacent, hij, Ne.symm hij] at h ⊢
    exact edge_asymm _ _ h

 theorem class_step (x y : Vertex) (h : adjacent x y = true) :
    x.1 = y.1 ∨ edge x.1 y.1 = true := by
  by_cases he : x.1 = y.1
  · exact Or.inl he
  · exact Or.inr (by simpa [adjacent, he] using h)

-- Counting within each class amounts to subtraction by a fixed vertex.
 theorem out_count (x : Vertex) :
    (∑ y : Vertex, if adjacent x y then 1 else 0) =
      halfSize x.1 + ∑ j, if edge x.1 j then size j else 0 := by
  obtain ⟨i, a⟩ := x
  rw [Fintype.sum_sigma]
  have hrow (j : Fin 11) :
      (∑ b : Fin (size j), if adjacent ⟨i, a⟩ ⟨j, b⟩ then 1 else 0) =
        (if i = j then halfSize i else 0) + (if edge i j then size j else 0) := by
    by_cases he : i = j
    · subst j
      simp only [same_class, edge_irrefl, if_false, if_true, add_zero, Bool.false_eq_true]
      exact ((Equiv.subRight a).sum_comp (fun t => if forward t then 1 else 0)).trans (count_forward _)
    · cases hb : edge i j <;> simp [adjacent, he, hb]
  simp only [hrow, sum_add_distrib, Fintype.sum_ite_eq]

-- The two non-root vertices on each branch use at least two units of cost.
 theorem no_spider (f : Option (Fin degree × Fin 2) ↪ Vertex)
    (first : ∀ i, adjacent (f (some (i, 0))) (f (some (i, 1))) = true)
    (last : ∀ i, adjacent (f (some (i, 1))) (f none) = true) : False := by
  let r := (f none).1
  let w (v : Vertex) := cost r v.1
  have htotal : (∑ v, w v) < 2 * degree := by
    rw [Fintype.sum_sigma]
    simpa [w] using cost_bound r
  let arm : (Fin degree × Fin 2) ↪ Vertex :=
    ⟨fun p => f (some p), fun _ _ h => Option.some.inj (f.injective h)⟩
  have lower : 2 * degree ≤ ∑ p, w (arm p) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _ : Fin degree, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [Fin.sum_univ_two]
        exact path_cost r _ _ (class_step _ _ (first i)) (class_step _ _ (last i))
  have upper : (∑ p, w (arm p)) ≤ ∑ v, w v := by
    rw [← sum_map univ arm w]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

end GiantSpiderCounterexample

open GiantSpiderCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_20616.main) := by
  intro conjecture
  have order : Fintype.card Vertex = 9999 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide
  let e := Fintype.equivFinOfCardEq order
  let arc (u v : Fin 9999) := adjacent (e.symm u) (e.symm v)
  have ho (u v) : arc u v = true → arc v u = false := adjacent_asymm _ _
  have hloop (u) : arc u u = false := by
    cases h : arc u u with
    | false => rfl
    | true => exact h.symm.trans (ho u u h)
  have hout (u) : degree ≤ outDegree arc u := by
    have h := degree_bound (e.symm u).1
    rw [← out_count (e.symm u)] at h
    rw [outDegree, card_filter]
    exact h.trans_eq (e.symm.sum_comp (fun y => if adjacent (e.symm u) y then 1 else 0)).symm
  obtain ⟨f, first, last⟩ := (conjecture 9999 2 degree arc (by decide) (by decide) (by decide) hloop).2 ho
    (fun u => Nat.mul_le_mul_left 2 (hout u))
  exact no_spider (f.trans e.symm.toEmbedding) (fun i => first i 0 1 rfl) (fun i => last i 1 rfl)
