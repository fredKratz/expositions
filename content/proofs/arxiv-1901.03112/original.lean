import OMAStatements.S_arxiv_1901_03112

/-!
The minimum nowhere-zero cyclic group is ZMod 5 on the disjoint union of K3,3 and
the Petersen graph. Extend the flow in Figure 1 of Hušek–Šámal (arXiv:1901.03112)
by zero on the Petersen component and use the universal map of Definition 11.
-/
namespace OMA.P_arxiv_1901_03112

open OMA.S_arxiv_1901_03112
open scoped BigOperators

private theorem q1 {V W E F A : Type} [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [AddCommGroup A]
    (t h : E → V) (t' h' : F → W) (f : E ⊕ F → A) :
    IsFlow (Sum.map t t') (Sum.map h h') f ↔
      IsFlow t h (fun e => f (Sum.inl e)) ∧ IsFlow t' h' (fun e => f (Sum.inr e)) := by
  simp only [IsFlow, Sum.forall, Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false,
    Finset.sum_const_zero, zero_add, add_zero]

private abbrev q2 := Fin 3 ⊕ Fin 3
private abbrev q3 := Fin 3 × Fin 3

private def q4 (e : q3) : q2 := Sum.inl e.1
private def q5 (e : q3) : q2 := Sum.inr e.2

private theorem q6 {A : Type} [AddCommGroup A] (f : q3 → A) :
    IsFlow q4 q5 f ↔
      (∀ i : Fin 3, ∑ j : Fin 3, f (i, j) = 0) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, f (i, j) = 0) := by
  simp only [IsFlow, Sum.forall, q4, q5, Fintype.sum_prod_type, Sum.inl.injEq,
    Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, Finset.sum_const_zero]
  constructor
  · rintro ⟨left, right⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa [Finset.sum_ite_irrel]
        using left i
    · intro j
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using (right j).symm
  · rintro ⟨left, right⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa [Finset.sum_ite_irrel]
        using left i
    · intro j
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using (right j).symm

private def q7 (e : q3) : ZMod 5 :=
  (![![1, 2, 2], ![1, 2, 2], ![3, 1, 1]] : Fin 3 → Fin 3 → ZMod 5) e.1 e.2

private abbrev q8 := Fin 5 ⊕ Fin 5
private abbrev q9 := Fin 5 ⊕ (Fin 5 ⊕ Fin 5)

private def q10 : q9 → q8
  | .inl i => .inl i
  | .inr (.inl i) => .inl i
  | .inr (.inr i) => .inr i

private def q11 : q9 → q8
  | .inl i => .inl (i + 1)
  | .inr (.inl i) => .inr i
  | .inr (.inr i) => .inr (i + 2)

private def q12 : q9 → ZMod 5
  | .inl i => ![1, 2, 1, 2, 3] i
  | .inr (.inl i) => ![2, 4, 1, 4, 4] i
  | .inr (.inr i) => ![3, 2, 4, 1, 3] i

private theorem q13 {A : Type} [AddCommGroup A] (f : q9 → A)
    (hf : IsFlow q10 q11 f) :
    (∀ i : Fin 5, f (.inl i) + f (.inr (.inl i)) = f (.inl (i - 1))) ∧
    (∀ i : Fin 5, f (.inr (.inr i)) = f (.inr (.inl i)) + f (.inr (.inr (i - 2)))) := by
  constructor
  · intro i
    have hv := hf (Sum.inl i)
    fin_cases i <;>
      simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, q10, q11,
        show (-(1 : Fin 5)) = 4 by decide, show (-(2 : Fin 5)) = 3 by decide,
        show (1 : Fin 5) - 2 = 4 by decide] using hv
  · intro i
    have hv := hf (Sum.inr i)
    fin_cases i <;>
      simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, q10, q11,
        show (-(1 : Fin 5)) = 4 by decide, show (-(2 : Fin 5)) = 3 by decide,
        show (1 : Fin 5) - 2 = 4 by decide] using hv

private def q14 {A : Type} [AddCommGroup A] (o : Fin 5 → A) (i : Fin 5) : A :=
  o (i - 1) - o i

private def q15 {A : Type} [AddCommGroup A] (o : Fin 5 → A) (t : A) : Fin 5 → A :=
  let t2 := q14 o 2 + t
  let t4 := q14 o 4 + t2
  let t1 := q14 o 1 + t4
  let t3 := q14 o 3 + t1
  ![t, t1, t2, t3, t4]

private def q16 {A : Type} [AddCommGroup A] (o : Fin 5 → A) (t : A) : Prop :=
  ∀ i, o i ≠ 0 ∧ q14 o i ≠ 0 ∧ q15 o t i ≠ 0

private instance {A : Type} [AddCommGroup A] [DecidableEq A] (o : Fin 5 → A) (t : A) :
    Decidable (q16 o t) := inferInstanceAs (Decidable (∀ i, o i ≠ 0 ∧ q14 o i ≠ 0 ∧ q15 o t i ≠ 0))

private theorem q17 {k : ℕ} (f : q9 → ZMod k)
    (hf : IsFlow q10 q11 f) (hne : ∀ e, f e ≠ 0) :
    q16 (fun i => f (.inl i)) (f (.inr (.inr 0))) := by
  obtain ⟨ho, hi⟩ := q13 f hf
  have hs (i : Fin 5) : q14 (fun j => f (.inl j)) i = f (.inr (.inl i)) := by
    dsimp [q14]
    rw [← ho i]
    abel
  have h2 := hi 2
  have h4 := hi 4
  have h1 := hi 1
  have h3 := hi 3
  change f (.inr (.inr 2)) = f (.inr (.inl 2)) + f (.inr (.inr 0)) at h2
  change f (.inr (.inr 4)) = f (.inr (.inl 4)) + f (.inr (.inr 2)) at h4
  change f (.inr (.inr 1)) = f (.inr (.inl 1)) + f (.inr (.inr 4)) at h1
  change f (.inr (.inr 3)) = f (.inr (.inl 3)) + f (.inr (.inr 1)) at h3
  intro i
  refine ⟨hne _, by rw [hs]; exact hne _, ?_⟩
  fin_cases i <;> simp [q15, hs, ← h2, ← h4, ← h1, ← h3, hne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem q18 (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
    ¬ HasNZFlow q10 q11 k := by
  have cert1 : ∀ (o : Fin 5 → ZMod 1) (t : ZMod 1), ¬ q16 o t := by decide +kernel
  have cert2 : ∀ (o : Fin 5 → ZMod 2) (t : ZMod 2), ¬ q16 o t := by decide +kernel
  have cert3 : ∀ (o : Fin 5 → ZMod 3) (t : ZMod 3), ¬ q16 o t := by decide +kernel
  have cert4 : ∀ (o : Fin 5 → ZMod 4) (t : ZMod 4), ¬ q16 o t := by decide +kernel
  rintro ⟨f, hf, hne⟩
  have h := q17 f hf hne
  interval_cases k
  · exact cert1 _ _ h
  · exact cert2 _ _ h
  · exact cert3 _ _ h
  · exact cert4 _ _ h

private def q19 (a : ZMod 5) (i : ZMod 5) : ℤ := if a = i then 1 else 0

private def q20 (x a : ZMod 5) : ZMod 5 → ℤ :=
  q19 (a + x) - q19 a

private def q21 (f : ZMod 5 → ℤ) : Prop := ∀ i, f i = 0

private instance (f : ZMod 5 → ℤ) : Decidable (q21 f) :=
  inferInstanceAs (Decidable (∀ i : ZMod 5, f i = 0))

private def allowed (x : ZMod 5) (f : ZMod 5 → ℤ) : Prop :=
  ∃ a : ZMod 5, ∀ i : ZMod 5, f i = q20 x a i

private instance (x : ZMod 5) (f : ZMod 5 → ℤ) : Decidable (allowed x f) :=
  inferInstanceAs (Decidable (∃ a : ZMod 5, ∀ i : ZMod 5, f i = q20 x a i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem q22 :
    ∀ a b c d e f : ZMod 5,
      q21 (q20 1 a + q20 2 b + q20 2 c) →
      q21 (q20 1 d + q20 2 e + q20 2 f) →
      ¬ (allowed 3 (-(q20 1 a + q20 1 d)) ∧
         allowed 1 (-(q20 2 b + q20 2 e)) ∧
         allowed 1 (-(q20 2 c + q20 2 f))) := by
  decide +kernel

private theorem q23 (g : q3 → ZMod 5 → ℤ)
    (hg : IsFlow q4 q5 g)
    (hmap : ∀ e, ∃ a, g e = q20 (q7 e) a) : False := by
  obtain ⟨r, s⟩ := (q6 g).mp hg
  obtain ⟨a, ha⟩ := hmap (0, 0)
  obtain ⟨b, hb⟩ := hmap (0, 1)
  obtain ⟨c, hc⟩ := hmap (0, 2)
  obtain ⟨d, hd⟩ := hmap (1, 0)
  obtain ⟨e, he⟩ := hmap (1, 1)
  obtain ⟨f, hf⟩ := hmap (1, 2)
  have rr0 : q20 1 a + q20 2 b + q20 2 c = 0 := by
    simpa [Fin.sum_univ_three, q7, ha, hb, hc] using r 0
  have rr1 : q20 1 d + q20 2 e + q20 2 f = 0 := by
    simpa [Fin.sum_univ_three, q7, hd, he, hf] using r 1
  have col0 : g (2, 0) = -(q20 1 a + q20 1 d) := by
    have h := s 0
    rw [Fin.sum_univ_three, ha, hd] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  have col1 : g (2, 1) = -(q20 2 b + q20 2 e) := by
    have h := s 1
    rw [Fin.sum_univ_three, hb, he] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  have col2 : g (2, 2) = -(q20 2 c + q20 2 f) := by
    have h := s 2
    rw [Fin.sum_univ_three, hc, hf] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  apply q22 a b c d e f (fun i => congrFun rr0 i) (fun i => congrFun rr1 i)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hmap (2, 0)
    exact ⟨x, fun i => congrFun (col0.symm.trans hx) i⟩
  · obtain ⟨x, hx⟩ := hmap (2, 1)
    exact ⟨x, fun i => congrFun (col1.symm.trans hx) i⟩
  · obtain ⟨x, hx⟩ := hmap (2, 2)
    exact ⟨x, fun i => congrFun (col2.symm.trans hx) i⟩

end OMA.P_arxiv_1901_03112

open OMA.S_arxiv_1901_03112 OMA.P_arxiv_1901_03112

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_03112.main) := by
  intro h
  have hc : IsFlow q4 q5 q7 := by
    unfold IsFlow
    decide +kernel
  have hp : IsFlow q10 q11 q12 := by
    unfold IsFlow
    decide +kernel
  have hnz : HasNZFlow (Sum.map q4 q10) (Sum.map q5 q11) 5 := by
    refine ⟨Sum.elim q7 q12, (q1 _ _ _ _ _).mpr ⟨hc, hp⟩, ?_⟩
    decide +kernel
  have hleast (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
      ¬ HasNZFlow (Sum.map q4 q10) (Sum.map q5 q11) k := by
    rintro ⟨g, hg, hgne⟩
    exact q18 k hk hk'
      ⟨fun e => g (Sum.inr e), ((q1 _ _ _ _ _).mp hg).2, fun e => hgne (Sum.inr e)⟩
  obtain ⟨g, hg, hm⟩ :=
    h (q2 ⊕ q8) (q3 ⊕ q9)
      (Sum.map q4 q10) (Sum.map q5 q11) 5 (by decide) hnz hleast
      (ZMod 5 → ℤ) q19 (Sum.elim q7 (fun _ => 0))
      ((q1 _ _ _ _ _).mpr ⟨hc, by simp [IsFlow]⟩)
  exact q23 (fun e => g (Sum.inl e)) ((q1 _ _ _ _ _).mp hg).1
    (fun e => hm (Sum.inl e))
