import OMAStatements.S_arxiv_2112_13743

open OMA.S_arxiv_2112_13743

namespace OMA.CE

def vtx : Fin 21 → Finset (Fin 6) :=
  ![{0}, {1}, {2}, {3}, {4}, {5},
    {0, 1}, {2, 3}, {4, 5}, {0, 2}, {2, 4}, {0, 4}, {1, 3}, {3, 5}, {1, 5},
    {0, 2, 4}, {1, 3, 5}, {0, 1, 2, 3}, {2, 3, 4, 5}, {0, 1, 4, 5}, Finset.univ]

def dm : Fin 21 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3]

def arcT (a b : Fin 6) : Bool :=
  (a, b) ∈ ([(0, 1), (3, 2), (4, 5), (0, 2), (2, 4), (0, 4), (1, 3), (3, 5), (1, 5)] :
    List (Fin 6 × Fin 6))

def reachT (a b : Fin 6) : Bool :=
  a = b ∨ (a, b) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 4), (2, 5), (3, 2), (3, 4), (3, 5), (4, 5)] : List (Fin 6 × Fin 6))

def src : Fin 21 → Fin 6 :=
  ![0, 1, 2, 3, 4, 5, 0, 3, 4, 0, 2, 0, 1, 3, 1, 0, 1, 0, 3, 0, 0]

def snk : Fin 21 → Fin 6 :=
  ![0, 1, 2, 3, 4, 5, 1, 2, 5, 2, 4, 4, 3, 5, 5, 4, 5, 2, 5, 5, 5]

def P : DirectedPolytope (Fin 6) (Fin 21) := ⟨vtx, dm, arcT, reachT, src, snk⟩

lemma inj : Function.Injective P.vertices := by
  unfold Function.Injective; decide +kernel

lemma covers : ∀ a b, P.Covers a b → P.dim b = P.dim a + 1 := by
  unfold DirectedPolytope.Covers DirectedPolytope.Proper; decide +kernel

lemma dir1 : (∀ a b, P.arc a b = true → a ≠ b) ∧
  (∀ a b, a ≠ b →
    ((P.arc a b = true ∨ P.arc b a = true) ↔
     ∃ f, P.dim f = 1 ∧ P.vertices f = {a, b}) ∧
    ¬ (P.arc a b = true ∧ P.arc b a = true)) := by decide +kernel

lemma dir4 : ∀ f, P.source f ∈ P.vertices f ∧ P.sink f ∈ P.vertices f ∧
    (∀ v ∈ P.vertices f, v = P.source f ↔
      ∀ w ∈ P.vertices f, P.arc w v = false) ∧
    (∀ v ∈ P.vertices f, v = P.sink f ↔
      ∀ w ∈ P.vertices f, P.arc v w = false) := by decide +kernel


def crd : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 1], ![0, 1, 0], ![0, 1, 1]]

def fb (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  decide ((Finset.univ.filter fun v => ![b0, b1, b2, b3, b4, b5] v = true) ∈
    Finset.univ.image vtx)

lemma faceIff (s : Finset (Fin 6)) : (∃ f, vtx f = s) ↔
    fb (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))
      (decide (4 ∈ s)) (decide (5 ∈ s)) = true := by
  have hs : s = Finset.univ.filter fun v => ![decide (0 ∈ s), decide (1 ∈ s), decide (2 ∈ s),
      decide (3 ∈ s), decide (4 ∈ s), decide (5 ∈ s)] v = true := by
    ext v; fin_cases v <;> simp
  rw [fb, decide_eq_true_iff, ← hs]
  simp

lemma crd_inj : Function.Injective crd := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases a <;> fin_cases b <;> simp_all [crd]

lemma sc (u : Fin 3 → ℝ) (v : Fin 6) : score crd u v =
    ![0, u 2, u 0, u 0 + u 2, u 1, u 1 + u 2] v := by
  fin_cases v <;> simp [score, crd, Fin.sum_univ_three]

def uT : Fin 21 → Fin 3 → ℝ :=
  ![![-1, -1, -1], ![-1, -1, 1], ![1, -1, -1], ![1, -1, 1], ![-1, 1, -1], ![-1, 1, 1],
    ![-1, -1, 0], ![1, 0, 0], ![0, 1, 0], ![0, -1, -1], ![1, 1, -1], ![-1, 0, -1],
    ![0, -1, 1], ![1, 1, 1], ![-1, 0, 1],
    ![0, 0, -1], ![0, 0, 1], ![0, -1, 0], ![1, 1, 0], ![-1, 0, 0], ![0, 0, 0]]

def mT : Fin 21 → ℝ :=
  ![0, 1, 1, 2, 1, 2, 0, 1, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 0]

lemma sc3 (a b c : ℝ) (v : Fin 6) : score crd ![a, b, c] v =
    ![0, c, a, a + c, b, b + c] v := by
  fin_cases v <;> simp [score, crd, Fin.sum_univ_three]

lemma gf0 (v : Fin 6) : (v ∈ ({0} : Finset (Fin 6)) → score crd ![-1, -1, -1] v = 0) ∧
    (v ∉ ({0} : Finset (Fin 6)) → score crd ![-1, -1, -1] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf1 (v : Fin 6) : (v ∈ ({1} : Finset (Fin 6)) → score crd ![-1, -1, 1] v = 1) ∧
    (v ∉ ({1} : Finset (Fin 6)) → score crd ![-1, -1, 1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf2 (v : Fin 6) : (v ∈ ({2} : Finset (Fin 6)) → score crd ![1, -1, -1] v = 1) ∧
    (v ∉ ({2} : Finset (Fin 6)) → score crd ![1, -1, -1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf3 (v : Fin 6) : (v ∈ ({3} : Finset (Fin 6)) → score crd ![1, -1, 1] v = 2) ∧
    (v ∉ ({3} : Finset (Fin 6)) → score crd ![1, -1, 1] v < 2) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf4 (v : Fin 6) : (v ∈ ({4} : Finset (Fin 6)) → score crd ![-1, 1, -1] v = 1) ∧
    (v ∉ ({4} : Finset (Fin 6)) → score crd ![-1, 1, -1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf5 (v : Fin 6) : (v ∈ ({5} : Finset (Fin 6)) → score crd ![-1, 1, 1] v = 2) ∧
    (v ∉ ({5} : Finset (Fin 6)) → score crd ![-1, 1, 1] v < 2) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf6 (v : Fin 6) : (v ∈ ({0, 1} : Finset (Fin 6)) → score crd ![-1, -1, 0] v = 0) ∧
    (v ∉ ({0, 1} : Finset (Fin 6)) → score crd ![-1, -1, 0] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf7 (v : Fin 6) : (v ∈ ({2, 3} : Finset (Fin 6)) → score crd ![1, 0, 0] v = 1) ∧
    (v ∉ ({2, 3} : Finset (Fin 6)) → score crd ![1, 0, 0] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf8 (v : Fin 6) : (v ∈ ({4, 5} : Finset (Fin 6)) → score crd ![0, 1, 0] v = 1) ∧
    (v ∉ ({4, 5} : Finset (Fin 6)) → score crd ![0, 1, 0] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf9 (v : Fin 6) : (v ∈ ({0, 2} : Finset (Fin 6)) → score crd ![0, -1, -1] v = 0) ∧
    (v ∉ ({0, 2} : Finset (Fin 6)) → score crd ![0, -1, -1] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf10 (v : Fin 6) : (v ∈ ({2, 4} : Finset (Fin 6)) → score crd ![1, 1, -1] v = 1) ∧
    (v ∉ ({2, 4} : Finset (Fin 6)) → score crd ![1, 1, -1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf11 (v : Fin 6) : (v ∈ ({0, 4} : Finset (Fin 6)) → score crd ![-1, 0, -1] v = 0) ∧
    (v ∉ ({0, 4} : Finset (Fin 6)) → score crd ![-1, 0, -1] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf12 (v : Fin 6) : (v ∈ ({1, 3} : Finset (Fin 6)) → score crd ![0, -1, 1] v = 1) ∧
    (v ∉ ({1, 3} : Finset (Fin 6)) → score crd ![0, -1, 1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf13 (v : Fin 6) : (v ∈ ({3, 5} : Finset (Fin 6)) → score crd ![1, 1, 1] v = 2) ∧
    (v ∉ ({3, 5} : Finset (Fin 6)) → score crd ![1, 1, 1] v < 2) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf14 (v : Fin 6) : (v ∈ ({1, 5} : Finset (Fin 6)) → score crd ![-1, 0, 1] v = 1) ∧
    (v ∉ ({1, 5} : Finset (Fin 6)) → score crd ![-1, 0, 1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf15 (v : Fin 6) : (v ∈ ({0, 2, 4} : Finset (Fin 6)) → score crd ![0, 0, -1] v = 0) ∧
    (v ∉ ({0, 2, 4} : Finset (Fin 6)) → score crd ![0, 0, -1] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf16 (v : Fin 6) : (v ∈ ({1, 3, 5} : Finset (Fin 6)) → score crd ![0, 0, 1] v = 1) ∧
    (v ∉ ({1, 3, 5} : Finset (Fin 6)) → score crd ![0, 0, 1] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf17 (v : Fin 6) : (v ∈ ({0, 1, 2, 3} : Finset (Fin 6)) → score crd ![0, -1, 0] v = 0) ∧
    (v ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → score crd ![0, -1, 0] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf18 (v : Fin 6) : (v ∈ ({2, 3, 4, 5} : Finset (Fin 6)) → score crd ![1, 1, 0] v = 1) ∧
    (v ∉ ({2, 3, 4, 5} : Finset (Fin 6)) → score crd ![1, 1, 0] v < 1) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf19 (v : Fin 6) : (v ∈ ({0, 1, 4, 5} : Finset (Fin 6)) → score crd ![-1, 0, 0] v = 0) ∧
    (v ∉ ({0, 1, 4, 5} : Finset (Fin 6)) → score crd ![-1, 0, 0] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma gf20 (v : Fin 6) : (v ∈ (Finset.univ : Finset (Fin 6)) → score crd ![0, 0, 0] v = 0) ∧
    (v ∉ (Finset.univ : Finset (Fin 6)) → score crd ![0, 0, 0] v < 0) := by
  rw [sc3]; fin_cases v <;> constructor <;> intro h <;>
    first | exact absurd h (by decide) | norm_num

lemma geo_fwd (f : Fin 21) :
    (∀ v ∈ vtx f, score crd (uT f) v = mT f) ∧ (∀ v ∉ vtx f, score crd (uT f) v < mT f) := by
  fin_cases f
  · exact ⟨fun v hv => (gf0 v).1 hv, fun v hv => (gf0 v).2 hv⟩
  · exact ⟨fun v hv => (gf1 v).1 hv, fun v hv => (gf1 v).2 hv⟩
  · exact ⟨fun v hv => (gf2 v).1 hv, fun v hv => (gf2 v).2 hv⟩
  · exact ⟨fun v hv => (gf3 v).1 hv, fun v hv => (gf3 v).2 hv⟩
  · exact ⟨fun v hv => (gf4 v).1 hv, fun v hv => (gf4 v).2 hv⟩
  · exact ⟨fun v hv => (gf5 v).1 hv, fun v hv => (gf5 v).2 hv⟩
  · exact ⟨fun v hv => (gf6 v).1 hv, fun v hv => (gf6 v).2 hv⟩
  · exact ⟨fun v hv => (gf7 v).1 hv, fun v hv => (gf7 v).2 hv⟩
  · exact ⟨fun v hv => (gf8 v).1 hv, fun v hv => (gf8 v).2 hv⟩
  · exact ⟨fun v hv => (gf9 v).1 hv, fun v hv => (gf9 v).2 hv⟩
  · exact ⟨fun v hv => (gf10 v).1 hv, fun v hv => (gf10 v).2 hv⟩
  · exact ⟨fun v hv => (gf11 v).1 hv, fun v hv => (gf11 v).2 hv⟩
  · exact ⟨fun v hv => (gf12 v).1 hv, fun v hv => (gf12 v).2 hv⟩
  · exact ⟨fun v hv => (gf13 v).1 hv, fun v hv => (gf13 v).2 hv⟩
  · exact ⟨fun v hv => (gf14 v).1 hv, fun v hv => (gf14 v).2 hv⟩
  · exact ⟨fun v hv => (gf15 v).1 hv, fun v hv => (gf15 v).2 hv⟩
  · exact ⟨fun v hv => (gf16 v).1 hv, fun v hv => (gf16 v).2 hv⟩
  · exact ⟨fun v hv => (gf17 v).1 hv, fun v hv => (gf17 v).2 hv⟩
  · exact ⟨fun v hv => (gf18 v).1 hv, fun v hv => (gf18 v).2 hv⟩
  · exact ⟨fun v hv => (gf19 v).1 hv, fun v hv => (gf19 v).2 hv⟩
  · exact ⟨fun v hv => (gf20 v).1 hv, fun v hv => (gf20 v).2 hv⟩

lemma geo_bwd (s : Finset (Fin 6)) (hs : s.Nonempty) (u : Fin 3 → ℝ) (m : ℝ)
    (h1 : ∀ v ∈ s, score crd u v = m) (h2 : ∀ v ∉ s, score crd u v < m) : ∃ f, vtx f = s := by
  have key : ∀ v, (v ∈ s ∧ score crd u v = m) ∨ (v ∉ s ∧ score crd u v < m) := by
    intro v; by_cases hv : v ∈ s
    · exact Or.inl ⟨hv, h1 v hv⟩
    · exact Or.inr ⟨hv, h2 v hv⟩
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  have k3 := key 3; have k4 := key 4; have k5 := key 5
  simp only [sc] at k0 k1 k2 k3 k4 k5
  simp at k0 k1 k2 k3 k4 k5
  rw [faceIff]
  obtain ⟨x, hx⟩ := hs
  rcases k0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases k1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases k2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases k3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
  rcases k4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> rcases k5 with ⟨a5, b5⟩ | ⟨a5, b5⟩ <;>
  first
    | (simp only [a0, a1, a2, a3, a4, a5, decide_true, decide_false]; decide)
    | (exfalso; linarith)
    | (exfalso; fin_cases x <;> simp_all)

lemma L2 : ∀ a c : Fin 21, P.vertices a ⊆ P.vertices c → P.precedes a c → P.dim a = 0 := by
  unfold DirectedPolytope.precedes; decide +kernel
lemma L3 : ∀ a b : Fin 21, 2 ≤ P.dim a → P.precedes a b → P.dim b ≤ 1 := by
  unfold DirectedPolytope.precedes; decide +kernel
lemma L4 : ∀ c b : Fin 21, P.vertices b ⊆ P.vertices c → P.precedes c b → P.dim b = 0 := by
  unfold DirectedPolytope.precedes; decide +kernel
lemma L1 : ∀ a c : Fin 21, P.vertices a ⊆ P.vertices c → a ≠ c → P.dim a + 1 ≤ P.dim c := by
  decide +kernel


lemma reach_step : ∀ a b c : Fin 6, P.reaches a b = true → P.arc b c = true →
    P.reaches a c = true := by decide +kernel

lemma reachIff (a b : Fin 6) : P.reaches a b = true ↔
    Relation.ReflTransGen (fun a b => P.arc a b = true) a b := by
  constructor
  · intro h
    have st : ∀ x y : Fin 6, P.arc x y = true →
        Relation.ReflTransGen (fun a b => P.arc a b = true) y b →
        Relation.ReflTransGen (fun a b => P.arc a b = true) x b :=
      fun x y hxy hyb => Relation.ReflTransGen.head hxy hyb
    fin_cases a <;> fin_cases b <;>
      first
        | (exact absurd h (by decide))
        | exact Relation.ReflTransGen.refl
        | (exact Relation.ReflTransGen.single (by decide))
        | (refine st _ 1 ?_ (Relation.ReflTransGen.single ?_) <;> decide)
        | (refine st _ 3 ?_ (Relation.ReflTransGen.single ?_) <;> decide)
        | (refine st _ 2 ?_ (Relation.ReflTransGen.single ?_) <;> decide)
        | (refine st _ 4 ?_ (Relation.ReflTransGen.single ?_) <;> decide)
        | (refine st _ 3 ?_ (st _ 2 ?_ (Relation.ReflTransGen.single ?_)) <;> decide)
  · intro h
    induction h with
    | refl => revert a; decide
    | tail _ hbc ih => exact reach_step _ _ _ ih hbc

lemma directed : P.Directed := by
  refine ⟨dir1.1, dir1.2, reachIff, ?_, dir4⟩
  decide +kernel

lemma geometric : P.Geometric := by
  refine ⟨inj, ?_, ?_, covers, 3, crd, crd_inj, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro s hs
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨uT f, mT f, geo_fwd f⟩
    · rintro ⟨u, m, h1, h2⟩
      exact geo_bwd s hs u m h1 h2

lemma sum_le0 (l : List (Fin 21)) (h : ∀ a ∈ l, P.dim a ≤ 1) :
    (l.map fun a => (P.dim a : ℤ) - 1).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

lemma short_aux (c : Fin 21) : ∀ xs : List (Fin 21), xs ≠ [] →
    (∀ a ∈ xs, P.vertices a ⊆ P.vertices c) → xs.Pairwise P.precedes → xs ≠ [c] →
    (xs.map fun a => (P.dim a : ℤ) - 1).sum ≤ (P.dim c : ℤ) - 2 := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hsub hpw hne
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : rest = []
    · subst hr
      have hac : a ≠ c := fun h => hne (by rw [h])
      have := L1 a c (hsub a (by simp)) hac
      simp; omega
    by_cases hrc : rest = [c]
    · subst hrc
      have := L2 a c (hsub a (by simp)) (hpw.1 c (by simp))
      simp; omega
    by_cases ha : 2 ≤ P.dim a
    · have hr0 := sum_le0 rest (fun b hb => L3 a b ha (hpw.1 b hb))
      by_cases hac : a = c
      · subst hac
        obtain ⟨b, rest', rfl⟩ := List.exists_cons_of_ne_nil hr
        have hb := L4 a b (hsub b (by simp)) (hpw.1 b (by simp))
        have := sum_le0 rest' (fun d hd => L3 a d ha (hpw.1 d (by simp [hd])))
        simp only [List.map_cons, List.sum_cons]
        omega
      · have := L1 a c (hsub a (by simp)) hac
        omega
    · have := ih hr (fun b hb => hsub b (by simp [hb])) hpw.2 hrc
      omega

lemma short : P.Short := by
  intro xs c hop hne
  obtain ⟨h1, h2, h3⟩ := hop
  have := short_aux c xs h1 h2 h3 hne
  unfold DirectedPolytope.excess
  omega


abbrev T := BarTree (Fin 21)

theorem valid_in : (t : T) → t.Valid P = true →
    t.inputs ≠ [] ∧ ∀ x ∈ t.inputs, P.vertices x ⊆ P.vertices t.output
  | .leaf c, _ => by simp [BarTree.inputs, BarTree.output]
  | .node c ts, h => by
    have ih : ∀ s ∈ ts, s.Valid P = true →
        s.inputs ≠ [] ∧ ∀ x ∈ s.inputs, P.vertices x ⊆ P.vertices s.output :=
      fun s hs => valid_in s
    simp [BarTree.Valid] at h
    simp [BarTree.inputs, BarTree.output]
    obtain ⟨⟨hop, -⟩, hval⟩ := h
    obtain ⟨hne, hsub, -⟩ := hop
    constructor
    · obtain ⟨s, hs⟩ : ∃ s, s ∈ ts := by
        cases ts with
        | nil => simp at hne
        | cons s _ => exact ⟨s, by simp⟩
      exact ⟨s, hs, (ih s hs (hval s hs)).1⟩
    · intro x s hs hx
      exact ((ih s hs (hval s hs)).2 x hx).trans (hsub _ (List.mem_map_of_mem hs))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hs
  simp_wf
  omega


lemma inputs_node (c : Fin 21) (ts : List T) :
    (BarTree.node c ts).inputs = ts.flatMap BarTree.inputs := by
  simp [BarTree.inputs]

lemma single_child {c : Fin 21} {ts : List T} {x : Fin 21}
    (h : (BarTree.node c ts).Valid P = true) (hin : (BarTree.node c ts).inputs = [x]) :
    ∃ s, ts = [s] ∧ s.inputs = [x] ∧ s.Valid P = true ∧ P.Operation [s.output] c ∧
      s.output ≠ c := by
  simp [BarTree.Valid] at h
  obtain ⟨⟨hop, hne⟩, hval⟩ := h
  rw [inputs_node] at hin
  rcases ts with _ | ⟨s1, _ | ⟨s2, rest⟩⟩
  · simp [DirectedPolytope.Operation] at hop
  · exact ⟨s1, rfl, by simpa using hin, hval s1 (by simp), by simpa using hop, hne s1 rfl⟩
  · have h1 := (valid_in s1 (hval s1 (by simp))).1
    have h2 := (valid_in s2 (hval s2 (by simp))).1
    have hl := congrArg List.length hin
    simp only [List.flatMap_cons, List.length_append, List.length_singleton] at hl
    have := List.length_pos_iff.2 h1
    have := List.length_pos_iff.2 h2
    omega

lemma leafU (t : T) (x : Fin 21) (hv : t.Valid P = true) (hin : t.inputs = [x])
    (hout : t.output = x) : t = .leaf x := by
  cases t with
  | leaf y =>
    simp [BarTree.inputs] at hin
    simp [hin]
  | node c ts =>
    obtain ⟨s, rfl, hsin, hsv, hop, hne⟩ := single_child hv hin
    simp [BarTree.output] at hout
    subst hout
    have h1 := (valid_in s hsv).2 c (by simp [hsin])
    have h2 := hop.2.1 s.output (by simp)
    exact absurd (inj (h2.antisymm h1)) hne

lemma D1 : ∀ o : Fin 21, P.vertices 1 ⊆ P.vertices o → P.vertices 8 ⊆ P.vertices o →
    P.vertices o ⊆ P.vertices 19 → o = 19 := by decide +kernel
lemma D2 : ∀ o1 o2 : Fin 21, P.vertices 1 ⊆ P.vertices o1 → P.vertices 8 ⊆ P.vertices o2 →
    P.vertices o1 ⊆ P.vertices 19 → P.vertices o2 ⊆ P.vertices 19 → P.precedes o1 o2 →
    (o1 = 1 ∨ o1 = 6) ∧ o2 = 8 := by
  unfold DirectedPolytope.precedes; decide +kernel
lemma D3 : ∀ o : Fin 21, P.vertices 1 ⊆ P.vertices o → P.vertices o ⊆ P.vertices 6 →
    o ≠ 6 → o = 1 := by decide +kernel

def T1 : T := .node 19 [.leaf 1, .leaf 8]
def T2 : T := .node 19 [.node 6 [.leaf 1], .leaf 8]

lemma char (t : T) (hv : t.Valid P = true) (hin : t.inputs = [1, 8]) (hout : t.output = 19) :
    t = T1 ∨ t = T2 := by
  cases t with
  | leaf y => simp [BarTree.inputs] at hin
  | node c ts =>
    simp [BarTree.output] at hout
    subst hout
    have hv' := hv
    simp [BarTree.Valid] at hv'
    obtain ⟨⟨hop, hne⟩, hval⟩ := hv'
    rw [inputs_node] at hin
    rcases ts with _ | ⟨s1, _ | ⟨s2, rest⟩⟩
    · simp [DirectedPolytope.Operation] at hop
    · simp at hin
      have hs := valid_in s1 (hval s1 (by simp))
      exfalso
      exact hne s1 rfl (D1 _ (hs.2 1 (by simp [hin])) (hs.2 8 (by simp [hin]))
        (hop.2.1 _ (by simp)))
    · have v1 := hval s1 (by simp)
      have v2 := hval s2 (by simp)
      have n1 := (valid_in s1 v1).1
      have n2 := (valid_in s2 v2).1
      have hrest : ∀ r ∈ rest, r.inputs ≠ [] :=
        fun r hr => (valid_in r (hval r (by simp [hr]))).1
      simp only [List.flatMap_cons] at hin
      obtain ⟨a1, l1, e1⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨a2, l2, e2⟩ := List.exists_cons_of_ne_nil n2
      rw [e1, e2] at hin
      rcases l1 with _ | ⟨b, l1⟩
      swap
      · simp at hin
      rcases l2 with _ | ⟨b, l2⟩
      swap
      · simp at hin
      simp at hin
      obtain ⟨rfl, rfl, hR⟩ := hin
      have : rest = [] := by
        rcases rest with _ | ⟨r, rest⟩
        · rfl
        · exact absurd (hR r (by simp)) (hrest r (by simp))
      subst this
      have ho1 : P.vertices s1.output ⊆ P.vertices 19 := hop.2.1 _ (by simp)
      have ho2 : P.vertices s2.output ⊆ P.vertices 19 := hop.2.1 _ (by simp)
      have hp : P.precedes s1.output s2.output := by simpa using hop.2.2
      have i1 := (valid_in s1 v1).2 1 (by simp [e1])
      have i2 := (valid_in s2 v2).2 8 (by simp [e2])
      obtain ⟨h1 | h1, h2⟩ := D2 _ _ i1 i2 ho1 ho2 hp
      · left
        rw [leafU s1 1 v1 e1 h1, leafU s2 8 v2 e2 h2]
        rfl
      · right
        rw [leafU s2 8 v2 e2 h2]
        cases s1 with
        | leaf y =>
          simp [BarTree.inputs] at e1
          simp [BarTree.output] at h1
          subst e1
          exact absurd h1 (by decide)
        | node c' ts' =>
          simp [BarTree.output] at h1
          subst h1
          obtain ⟨s', rfl, hsin, hsv, hop', hne'⟩ := single_child v1 e1
          have := D3 _ ((valid_in s' hsv).2 1 (by simp [hsin])) (hop'.2.1 _ (by simp)) hne'
          rw [leafU s' 1 hsv hsin this]
          rfl

lemma bd_single (t : T) : boundary (Fin 21) (Finsupp.single t 1) =
    (t.contract.map fun s => Finsupp.single s (1 : Coeff)).sum := by
  simp [boundary]

lemma contract_T1 : T1.contract = [] := by
  simp [T1, BarTree.contract, replaceOne, BarTree.isNode]

lemma contract_T2 : T2.contract = [T1] := by
  simp [T2, T1, BarTree.contract, replaceOne, BarTree.isNode, BarTree.children]

lemma T1_ne_T2 : T1 ≠ T2 := by simp [T1, T2]

lemma valid_T2 : T2.Valid P = true ∧ T2.inputs = [1, 8] ∧ T2.output = 19 ∧ T2.grade = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [T2, BarTree.Valid, DirectedPolytope.Operation]
    decide +kernel
  · simp [T2, BarTree.inputs]
  · simp [T2, BarTree.output]
  · simp [T2, BarTree.grade]

lemma grade_T1 : T1.grade = 1 := by simp [T1, BarTree.grade]

lemma op18 : P.Operation [1, 8] 19 := by
  unfold DirectedPolytope.Operation DirectedPolytope.precedes; decide +kernel
end OMA.CE

open OMA.CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_13743.main) := by
  intro hmain
  obtain ⟨w, z, -, h2, -⟩ := hmain (Fin 6) (Fin 21) P geometric directed short
  obtain ⟨hs, hc, hn⟩ := h2 [1, 8] 19 op18
  set z0 := z [1, 8] 19 with hz0def
  have hdec : z0 = z0 T1 • Finsupp.single T1 1 + z0 T2 • Finsupp.single T2 1 := by
    ext t
    by_cases h1 : t = T1
    · subst h1
      simp [T1_ne_T2]
    by_cases h2 : t = T2
    · subst h2
      simp [T1_ne_T2]
    · have : t ∉ z0.support := fun ht => by
        rcases char t (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2.1 with h | h
        · exact h1 h
        · exact h2 h
      simp [Finsupp.notMem_support_iff.1 this, Ne.symm h1, Ne.symm h2]
  have hb : ∀ a b : Coeff, boundary (Fin 21) (a • Finsupp.single T1 1 + b • Finsupp.single T2 1)
      = b • Finsupp.single T1 1 := by
    intro a b
    rw [map_add, map_smul, map_smul, bd_single, bd_single, contract_T1, contract_T2]
    simp
  have hT2 : z0 T2 = 0 := by
    have h := hc
    rw [hdec, hb] at h
    have := congrArg (fun f => f T1) h
    simpa using this
  apply hn
  refine ⟨z0 T1 • Finsupp.single T2 1, ?_, ?_⟩
  · classical
    intro t ht
    have key : t = T2 ∧ z0 T1 ≠ 0 := by
      rw [Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.single_apply] at ht
      split_ifs at ht with h
      · exact ⟨h.symm, by simpa using ht⟩
      · simp at ht
    obtain ⟨rfl, hne⟩ := key
    have hT1 : T1 ∈ z0.support := Finsupp.mem_support_iff.2 hne
    have hg := (hs T1 hT1).2.2.2
    rw [grade_T1] at hg
    obtain ⟨a, b, c, d⟩ := valid_T2
    exact ⟨a, b, c, by rw [d, ← hg]⟩
  · calc boundary (Fin 21) (z0 T1 • Finsupp.single T2 1)
        = boundary (Fin 21) ((0 : Coeff) • Finsupp.single T1 1 + z0 T1 • Finsupp.single T2 1) := by
          simp
      _ = z0 T1 • Finsupp.single T1 1 := hb _ _
      _ = z0 := by
          conv_rhs => rw [hdec]
          rw [hT2]
          simp
