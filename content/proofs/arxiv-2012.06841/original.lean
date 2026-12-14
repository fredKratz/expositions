import OMAStatements.S_arxiv_2012_06841
import Mathlib

/-!
# Disproof of Conjecture 1.2 of arXiv 2012.06841 (Gaetz, Gao): the strong hull property fails in affine A_3

Counterexample: the affine Coxeter group of type A_3 (Coxeter diagram: the 4-cycle with all labels 3),
realised as affine permutations of period 4 written as windows `(w(1), w(2), w(3), w(4))`:
`v = 1`, `u = [-8, 11, -6, 13]` (length 18), `w = [-19, 22, 23, -16]` (length 40). Then
`|conv(u,v)| = 28`, `|conv(v,w)| = 60`, `|conv(u,v,w)| = 1688 > 1680 = 28 * 60`.

Structure of the proof.
* Part 1 (window model). The simple reflections act on windows from the right (`act`); this gives an action `ra`
  of the presented group `cm.Group` on windows. Theorem `key` shows, by strong induction on the length, that the
  word length of `g` is the number of affine inversions of the window `ra e g` and that descents of the window are
  descents of `g`. Consequences: `length_eq` (exact word lengths) and `ra_inj` (the action on the window of the
  identity is faithful), so equality of group elements and all word lengths are decided by computing with windows.
* Part 2 (any Coxeter system). The distance in the right Cayley graph is `ℓ(a⁻¹ b)` (`dist_eq`); a set that
  contains, with `a` and `b`, every neighbour `a s_i` of `a` that is closer to `b` is convex (`convex_of_local`);
  such a neighbour of two members of a convex hull lies in the hull (`step_mem`).
* Part 3 (certificates, checked by the kernel). `lcOK` checks the local criterion for the explicit lists `Lu`
  (28 elements) and `Lw` (60 elements), which gives the upper bounds. `run` replays a list of 1685 steps
  `(a, b, i)`, each adding `a s_i` to the hull of `{u, v, w}`, and `ins` checks that the 1688 elements obtained
  have pairwise different windows, which gives the lower bound.
-/

namespace OMA.P_arxiv_2012_06841

open OMA.S_arxiv_2012_06841

/-! ## Part 1: the window model of the affine Coxeter group of type A_3 -/

/-- Windows `(w(1), w(2), w(3), w(4))` of affine permutations of period 4. -/
abbrev Win := ℤ × ℤ × ℤ × ℤ

/-- Right multiplication by the simple reflection `s_i` on windows. -/
def act : Win → Fin 4 → Win
  | (a, b, c, d), 0 => (d - 4, b, c, a + 4)
  | (a, b, c, d), 1 => (b, a, c, d)
  | (a, b, c, d), 2 => (a, c, b, d)
  | (a, b, c, d), 3 => (a, b, d, c)

/-- Contribution of the positions holding `x` (left) and `y` (right) to the number of inversions. -/
def p (x y : ℤ) : ℕ := ((y - x) / 4).natAbs

/-- The number of affine inversions of a window. -/
def inv : Win → ℕ
  | (a, b, c, d) => p a b + p a c + p a d + p b c + p b d + p c d

/-- The entries of the window are pairwise incongruent modulo 4. -/
def valid : Win → Prop
  | (a, b, c, d) => (a - b) % 4 ≠ 0 ∧ (a - c) % 4 ≠ 0 ∧ (a - d) % 4 ≠ 0 ∧ (b - c) % 4 ≠ 0 ∧
      (b - d) % 4 ≠ 0 ∧ (c - d) % 4 ≠ 0

/-- `s_i` is a right descent of the window. -/
def des : Win → Fin 4 → Prop
  | (a, _, _, d), 0 => a < d - 4
  | (a, b, _, _), 1 => b < a
  | (_, b, c, _), 2 => c < b
  | (_, _, c, d), 3 => d < c

theorem valid_act (x : Win) (i : Fin 4) (h : valid x) : valid (act x i) := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> simp only [valid, act] at * <;> omega

theorem p_swap (x y : ℤ) (h : (x - y) % 4 ≠ 0) (hlt : y < x) : p y x + 1 = p x y := by
  unfold p; omega

theorem p_shift (x y : ℤ) (h : (x - y) % 4 ≠ 0) : p (y - 4) x = p x y := by
  unfold p; omega

theorem p_shift' (x y : ℤ) (h : (x - y) % 4 ≠ 0) : p x (y + 4) = p y x := by
  unfold p; omega

theorem p_shift2 (a d : ℤ) (h : (a - d) % 4 ≠ 0) (hd : ¬ a < d - 4) :
    p (d - 4) (a + 4) = p a d + 1 := by
  unfold p; omega

/-- Multiplying by a non-descent increases the number of inversions by one. -/
theorem inv_act_asc (x : Win) (i : Fin 4) (h : valid x) (hd : ¬ des x i) :
    inv (act x i) = inv x + 1 := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases i <;> simp only [inv, act, des] at *
  · have e1 := p_shift b d (by omega)
    have e2 := p_shift c d (by omega)
    have e3 := p_shift' b a (by omega)
    have e4 := p_shift' c a (by omega)
    have e5 := p_shift2 a d h3 hd
    omega
  · have := p_swap b a (by omega) (by omega); omega
  · have := p_swap c b (by omega) (by omega); omega
  · have := p_swap d c (by omega) (by omega); omega

theorem des_act_self (x : Win) (i : Fin 4) (h : valid x) (hd : ¬ des x i) : des (act x i) i := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> simp only [valid, act, des] at * <;> omega

/-- The entries of the affine Coxeter matrix of type A_3 (the 4-cycle with all edge labels 3). -/
def mfun (i j : Fin 4) : ℕ := if i = j then 1 else if (i.val + j.val) % 2 = 0 then 2 else 3

/-- The affine Coxeter matrix of type A_3. -/
def cm : CoxeterMatrix (Fin 4) where
  M := Matrix.of mfun
  isSymm := Matrix.IsSymm.ext (by decide : ∀ i j : Fin 4, mfun j i = mfun i j)
  diagonal := (by decide : ∀ i : Fin 4, mfun i i = 1)
  off_diagonal := (by decide : ∀ i j : Fin 4, i ≠ j → mfun i j ≠ 1)

theorem cm_cases (i j : Fin 4) (h : i ≠ j) : cm i j = 2 ∨ cm i j = 3 :=
  (by decide : ∀ i j : Fin 4, i ≠ j → mfun i j = 2 ∨ mfun i j = 3) i j h

theorem des_braid (x : Win) (i j : Fin 4) (hi : des x i) (hj : des x j) (hij : i ≠ j) :
    des (act x j) i ∧ (cm i j = 3 → des (act (act x j) i) j) := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> fin_cases j <;> simp only [act, des] at * <;>
    first
      | exact absurd rfl hij
      | (refine ⟨by omega, fun h3 => ?_⟩
         first
           | omega
           | exact absurd h3 (by decide))

theorem act_act (x : Win) (i : Fin 4) : act (act x i) i = x := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> simp [act]

theorem act_rel2 (x : Win) (i j : Fin 4) (h : mfun i j = 2) :
    act (act (act (act x j) i) j) i = x := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [act]

theorem act_rel3 (x : Win) (i j : Fin 4) (h : mfun i j = 3) :
    act (act (act (act (act (act x j) i) j) i) j) i = x := by
  obtain ⟨a, b, c, d⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [act]

theorem end_mul_apply (f g : Function.End Win) (x : Win) : (f * g) x = f (g x) := rfl

theorem end_one_apply (x : Win) : (1 : Function.End Win) x = x := rfl

/-- Right multiplication by `s_i` as an endomorphism of the set of windows. -/
def actE (i : Fin 4) : Function.End Win := fun x => act x i

theorem act_liftable : @CoxeterMatrix.IsLiftable _ (Function.End Win) _ cm actE := by
  intro i j
  show (actE i * actE j) ^ mfun i j = 1
  rcases (by decide : ∀ i j : Fin 4, (i = j ∧ mfun i j = 1) ∨ mfun i j = 2 ∨ mfun i j = 3) i j
    with ⟨rfl, h⟩ | h | h
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, end_mul_apply, end_one_apply, actE]
    exact act_act x i
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, one_mul, end_mul_apply, end_one_apply, actE]
    exact act_rel2 x i j h
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, one_mul, end_mul_apply, end_one_apply, actE]
    exact act_rel3 x i j h

/-- The Coxeter system of the affine group of type A_3 (the group presented by the Coxeter matrix). -/
abbrev cs : CoxeterSystem cm cm.Group := cm.toCoxeterSystem

/-- The homomorphism from the group to the endomorphisms of the set of windows. -/
noncomputable def phi : cm.Group →* Function.End Win := cs.lift ⟨actE, act_liftable⟩

/-- The right action of the group on windows. -/
noncomputable def ra (x : Win) (g : cm.Group) : Win := phi g⁻¹ x

/-- The window of the identity. -/
abbrev e : Win := (1, 2, 3, 4)

theorem ra_one (x : Win) : ra x 1 = x := by simp [ra, end_one_apply]

theorem ra_mul (x : Win) (g h : cm.Group) : ra x (g * h) = ra (ra x g) h := by
  simp [ra, mul_inv_rev, map_mul, end_mul_apply]

theorem ra_simple (x : Win) (i : Fin 4) : ra x (cs.simple i) = act x i := by
  simp only [ra, cs.inv_simple]
  rw [phi, cs.lift_apply_simple]
  rfl

theorem ra_mul_simple (x : Win) (g : cm.Group) (i : Fin 4) :
    ra x (g * cs.simple i) = act (ra x g) i := by
  rw [ra_mul, ra_simple]

theorem valid_ra (g : cm.Group) : valid (ra e g) :=
  cs.simple_induction_right (p := fun g => valid (ra e g)) g (by rw [ra_one]; simp [valid])
    (fun w i h => by rw [ra_mul_simple]; exact valid_act _ _ h)

/-- Length equals the number of inversions of the window, and window descents are descents. -/
theorem key (m : ℕ) : ∀ g : cm.Group, cs.length g = m →
    inv (ra e g) = m ∧ ∀ i, des (ra e g) i → cs.length (g * cs.simple i) < m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    have dec : g ≠ 1 → ∃ j, cs.length (g * cs.simple j) = m - 1 ∧ 0 < m ∧
        inv (ra e g) = m ∧ des (ra e g) j := by
      intro hne
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hne
      have hj' : cs.length (g * cs.simple j) < cs.length g := hj
      have hl : cs.length (g * cs.simple j) = m - 1 := by
        rcases cs.length_mul_simple g j with h | h <;> omega
      have hpos : 0 < m := by omega
      obtain ⟨hinv, hdes⟩ := ih (m - 1) (by omega) (g * cs.simple j) hl
      have hnd : ¬ des (ra e (g * cs.simple j)) j := fun hd => by
        have := hdes j hd
        rw [cs.simple_mul_simple_cancel_right] at this
        omega
      have hx : act (ra e (g * cs.simple j)) j = ra e g := by
        rw [← ra_mul_simple, cs.simple_mul_simple_cancel_right]
      have h1 := inv_act_asc _ j (valid_ra _) hnd
      have h2 := des_act_self _ j (valid_ra _) hnd
      rw [hx] at h1 h2
      exact ⟨j, hl, hpos, by omega, h2⟩
    have h1 : inv (ra e g) = m := by
      by_cases hne : g = 1
      · subst hne
        rw [cs.length_eq_zero_iff.mpr rfl] at hg
        subst hg
        rw [ra_one]
        decide
      · obtain ⟨j, -, -, h, -⟩ := dec hne
        exact h
    refine ⟨h1, fun i hi => ?_⟩
    have hne : g ≠ 1 := by
      rintro rfl
      rw [ra_one] at hi
      fin_cases i <;> simp [des] at hi
    obtain ⟨j, hl, hpos, -, hdj⟩ := dec hne
    obtain ⟨-, hdes'⟩ := ih (m - 1) (by omega) (g * cs.simple j) hl
    by_cases hij : i = j
    · subst hij; omega
    obtain ⟨hb1, hb2⟩ := des_braid (ra e g) i j hi hdj hij
    rw [← ra_mul_simple] at hb1
    have hk := hdes' i hb1
    rcases cm_cases i j hij with h2 | h3
    · have hrel : cs.simple j * cs.simple i * cs.simple j = cs.simple i := by
        have h := cs.simple_mul_simple_pow j i
        rw [cm.symmetric j i, h2, pow_two] at h
        have h' := eq_inv_of_mul_eq_one_left (a := cs.simple j * cs.simple i * cs.simple j)
          (b := cs.simple i) (by simpa only [mul_assoc] using h)
        rwa [cs.inv_simple] at h'
      have hg' : g * cs.simple i = g * cs.simple j * cs.simple i * cs.simple j := by
        conv_lhs => rw [← hrel]
        simp only [mul_assoc]
      rw [hg']
      have := cs.length_mul_simple (g * cs.simple j * cs.simple i) j
      omega
    · have hrel : cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j
          = cs.simple i := by
        have h := cs.simple_mul_simple_pow j i
        rw [cm.symmetric j i, h3, pow_succ, pow_two] at h
        have h' := eq_inv_of_mul_eq_one_left
          (a := cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j)
          (b := cs.simple i) (by simpa only [mul_assoc] using h)
        rwa [cs.inv_simple] at h'
      have hlk : cs.length (g * cs.simple j * cs.simple i) = m - 2 := by
        have := cs.length_mul_simple (g * cs.simple j) i
        omega
      obtain ⟨-, hdesk⟩ := ih (m - 2) (by omega) _ hlk
      have hdk : des (ra e (g * cs.simple j * cs.simple i)) j := by
        rw [ra_mul_simple, ra_mul_simple]
        exact hb2 h3
      have hkj := hdesk j hdk
      have hg' : g * cs.simple i
          = g * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j := by
        conv_lhs => rw [← hrel]
        simp only [mul_assoc]
      rw [hg']
      have a1 := cs.length_mul_simple (g * cs.simple j * cs.simple i * cs.simple j) i
      have a2 := cs.length_mul_simple
        (g * cs.simple j * cs.simple i * cs.simple j * cs.simple i) j
      omega

theorem length_eq (g : cm.Group) : cs.length g = inv (ra e g) := ((key _ g rfl).1).symm

theorem ra_inj {g h : cm.Group} (hgh : ra e g = ra e h) : g = h := by
  have h1 : ra e (g * h⁻¹) = e := by rw [ra_mul, hgh, ← ra_mul, mul_inv_cancel, ra_one]
  have h2 : cs.length (g * h⁻¹) = 0 := by rw [length_eq, h1]; decide
  exact mul_inv_eq_one.mp (cs.length_eq_zero_iff.mp h2)

theorem ra_word (x : Win) (ω : List (Fin 4)) : ra x (cs.wordProd ω) = ω.foldl act x := by
  induction ω generalizing x with
  | nil => simp [ra_one]
  | cons i ω ih => rw [cs.wordProd_cons, ra_mul, ra_simple, ih, List.foldl_cons]

/-! ## Part 2: distances and convexity in the Cayley graph of a Coxeter system -/

section general

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem cay_adj (a : W) (i : B) : (cay cs).Adj a (a * cs.simple i) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, Or.inl ⟨i, rfl⟩⟩
  intro h
  have h0 := cs.length_simple i
  have h1 : cs.simple i = 1 := by simpa using h
  rw [h1, cs.length_eq_zero_iff.mpr rfl] at h0
  exact absurd h0 (by norm_num)

theorem len_le_walk {a b : W} (q : (cay cs).Walk a b) : cs.length (a⁻¹ * b) ≤ q.length := by
  induction q with
  | nil => simp
  | @cons u v w h q ih =>
    have hstep : ∃ i, v = u * cs.simple i := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, hi⟩
      · exact ⟨i, by rw [hi, cs.simple_mul_simple_cancel_right]⟩
    obtain ⟨i, rfl⟩ := hstep
    have e1 : u⁻¹ * w = cs.simple i * ((u * cs.simple i)⁻¹ * w) := by
      rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
    rw [e1, SimpleGraph.Walk.length_cons]
    have h2 := cs.length_mul_le (cs.simple i) ((u * cs.simple i)⁻¹ * w)
    rw [cs.length_simple] at h2
    omega

theorem walk_of_len (n : ℕ) : ∀ a b : W, cs.length (a⁻¹ * b) = n →
    ∃ q : (cay cs).Walk a b, q.length = n := by
  induction n with
  | zero =>
    intro a b h
    have hab : a = b := inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h)
    subst hab
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro a b h
    have hne : a⁻¹ * b ≠ 1 := by
      intro h1
      rw [h1, cs.length_eq_zero_iff.mpr rfl] at h
      omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hi' : cs.length (cs.simple i * (a⁻¹ * b)) < cs.length (a⁻¹ * b) := hi
    have e1 : (a * cs.simple i)⁻¹ * b = cs.simple i * (a⁻¹ * b) := by
      rw [mul_inv_rev, cs.inv_simple, mul_assoc]
    have hl : cs.length ((a * cs.simple i)⁻¹ * b) = n := by
      rw [e1]
      rcases cs.length_simple_mul (a⁻¹ * b) i with h' | h' <;> omega
    obtain ⟨q, hq⟩ := ih _ b hl
    exact ⟨SimpleGraph.Walk.cons (cay_adj cs a i) q, by rw [SimpleGraph.Walk.length_cons, hq]⟩

/-- The distance in the right Cayley graph is the length of `a⁻¹ b`. -/
theorem dist_eq (a b : W) : (cay cs).dist a b = cs.length (a⁻¹ * b) := by
  obtain ⟨q, hq⟩ := walk_of_len cs _ a b rfl
  refine le_antisymm (hq ▸ SimpleGraph.dist_le q) ?_
  obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
  rw [← hq']
  exact len_le_walk cs q'

theorem len_swap (a b : W) : cs.length (a⁻¹ * b) = cs.length (b⁻¹ * a) := by
  rw [← cs.length_inv (a⁻¹ * b)]
  simp

/-- A set closed under the first steps of geodesics between its members is convex. -/
theorem convex_of_local (C : Set W)
    (h : ∀ a ∈ C, ∀ b ∈ C, ∀ i, cs.length (b⁻¹ * a * cs.simple i) < cs.length (b⁻¹ * a) →
      a * cs.simple i ∈ C) : IsConvex (cay cs) C := by
  intro a ha b hb x hx
  rw [dist_eq, dist_eq, dist_eq] at hx
  obtain ⟨n, hn⟩ : ∃ n, cs.length (a⁻¹ * x) = n := ⟨_, rfl⟩
  induction n generalizing a with
  | zero =>
    have hax : a = x := inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp hn)
    exact hax ▸ ha
  | succ n ih =>
    have s1 := len_swap cs a x
    have hne : x⁻¹ * a ≠ 1 := by
      intro h1
      rw [h1, cs.length_eq_zero_iff.mpr rfl] at s1
      omega
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    have hi' : cs.length (x⁻¹ * a * cs.simple i) < cs.length (x⁻¹ * a) := hi
    have s2 := len_swap cs a b
    have s3 := len_swap cs x b
    have s4 := len_swap cs (a * cs.simple i) x
    have s5 := len_swap cs (a * cs.simple i) b
    have t1 := cs.length_mul_simple (x⁻¹ * a) i
    have t2 := cs.length_mul_simple (b⁻¹ * a) i
    have t3 := cs.length_mul_le (b⁻¹ * x) (x⁻¹ * (a * cs.simple i))
    have e3 : b⁻¹ * x * (x⁻¹ * (a * cs.simple i)) = b⁻¹ * a * cs.simple i := by group
    have e4 : x⁻¹ * (a * cs.simple i) = x⁻¹ * a * cs.simple i := by group
    have e5 : b⁻¹ * (a * cs.simple i) = b⁻¹ * a * cs.simple i := by group
    rw [e3, e4] at t3
    rw [e4] at s4
    rw [e5] at s5
    have hy : a * cs.simple i ∈ C := h a ha b hb i (by omega)
    exact ih (a * cs.simple i) hy (by omega) (by omega)

theorem conv_subset {V : Type*} (G : SimpleGraph V) {X C : Set V} (hC : IsConvex G C)
    (hX : X ⊆ C) : conv G X ⊆ C :=
  Set.sInter_subset_of_mem ⟨hC, hX⟩

theorem subset_conv {V : Type*} (G : SimpleGraph V) (X : Set V) : X ⊆ conv G X :=
  fun _ hx _ hC => hC.2 hx

theorem conv_geo {V : Type*} (G : SimpleGraph V) {X : Set V} {a b x : V} (ha : a ∈ conv G X)
    (hb : b ∈ conv G X) (h : G.dist a x + G.dist x b = G.dist a b) : x ∈ conv G X :=
  fun C hC => hC.1 a (ha C hC) b (hb C hC) x h

/-- The first step of a geodesic between two members of a hull lies in the hull. -/
theorem step_mem (X : Set W) (a b : W) (i : B) (ha : a ∈ conv (cay cs) X)
    (hb : b ∈ conv (cay cs) X)
    (h : cs.length (b⁻¹ * a * cs.simple i) < cs.length (b⁻¹ * a)) :
    a * cs.simple i ∈ conv (cay cs) X := by
  refine conv_geo _ ha hb ?_
  rw [dist_eq, dist_eq, dist_eq]
  have s2 := len_swap cs a b
  have s5 := len_swap cs (a * cs.simple i) b
  have e5 : b⁻¹ * (a * cs.simple i) = b⁻¹ * a * cs.simple i := by group
  have e6 : a⁻¹ * (a * cs.simple i) = cs.simple i := by group
  have t2 := cs.length_mul_simple (b⁻¹ * a) i
  rw [e5] at s5
  rw [e6, cs.length_simple]
  omega

end general

/-! ## Part 3: the counterexample, with kernel-checked certificates

Group elements are given by reversed words: `el R = (s_{R_1} s_{R_2} ⋯)⁻¹`, so that `el (i :: R) = el R * s_i`. -/

/-- The group element with reversed word `R`. -/
noncomputable def el (R : List (Fin 4)) : cm.Group := (cs.wordProd R)⁻¹

/-- The window `x * el R`. -/
def winR (x : Win) (R : List (Fin 4)) : Win := R.foldr (fun i y => act y i) x

theorem el_nil : el [] = 1 := by simp [el]

theorem el_cons (i : Fin 4) (R : List (Fin 4)) : el (i :: R) = el R * cs.simple i := by
  rw [el, cs.wordProd_cons, mul_inv_rev, cs.inv_simple, el]

theorem ra_el (x : Win) (R : List (Fin 4)) : ra x (el R) = winR x R := by
  induction R with
  | nil => rw [el_nil, ra_one]; rfl
  | cons i R ih => rw [el_cons, ra_mul_simple, ih]; rfl

/-- Test whether `s_i` shortens `b⁻¹ a`, for `a = el Ra` and `b = el Rb`. -/
def descTest (Ra Rb : List (Fin 4)) (i : Fin 4) : Bool :=
  decide (inv (act (winR (Rb.foldl act e) Ra) i) < inv (winR (Rb.foldl act e) Ra))

theorem descTest_spec (Ra Rb : List (Fin 4)) (i : Fin 4) :
    descTest Ra Rb i = true ↔
      cs.length ((el Rb)⁻¹ * el Ra * cs.simple i) < cs.length ((el Rb)⁻¹ * el Ra) := by
  have hz : ra e ((el Rb)⁻¹ * el Ra) = winR (Rb.foldl act e) Ra := by
    show ra e (((cs.wordProd Rb)⁻¹)⁻¹ * el Ra) = _
    rw [inv_inv, ra_mul, ra_word, ra_el]
  rw [length_eq, length_eq, ra_mul_simple, hz]
  simp [descTest]

/-- The set of group elements listed in `L`. -/
def setOf (L : List (List (Fin 4))) : Set cm.Group := {g | ∃ R ∈ L, g = el R}

/-- The local convexity criterion for a list of elements. -/
def lcOK (L : List (List (Fin 4))) : Bool :=
  L.all fun Ra => L.all fun Rb => [0, 1, 2, 3].all fun i =>
    !descTest Ra Rb i || L.any fun Rc => decide (winR e Rc = winR e (i :: Ra))

theorem lc_convex (L : List (List (Fin 4))) (h : lcOK L = true) : IsConvex (cay cs) (setOf L) := by
  apply convex_of_local
  rintro a ⟨Ra, hRa, rfl⟩ b ⟨Rb, hRb, rfl⟩ i hlt
  simp only [lcOK, List.all_eq_true] at h
  have h1 := h Ra hRa Rb hRb i (by fin_cases i <;> simp)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [(descTest_spec Ra Rb i).mpr hlt] at h1
    exact absurd h1 (by decide)
  · rw [List.any_eq_true] at h1
    obtain ⟨Rc, hRc, hc⟩ := h1
    refine ⟨Rc, hRc, ?_⟩
    apply ra_inj
    rw [← el_cons, ra_el, ra_el]
    exact (of_decide_eq_true hc).symm

theorem encard_setOf (L : List (List (Fin 4))) : (setOf L).encard ≤ L.length := by
  have hsub : setOf L ⊆ el '' (↑L.toFinset : Set (List (Fin 4))) := by
    rintro g ⟨R, hR, rfl⟩
    exact ⟨R, by simpa using hR, rfl⟩
  calc (setOf L).encard ≤ (el '' (↑L.toFinset : Set (List (Fin 4)))).encard :=
        Set.encard_le_encard hsub
    _ ≤ (↑L.toFinset : Set (List (Fin 4))).encard := Set.encard_image_le _ _
    _ = (L.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (L.length : ℕ∞) := by exact_mod_cast List.toFinset_card_le L

/-- Upper bound for the hull of two listed elements, given the local criterion. -/
theorem hull_le (L : List (List (Fin 4))) (h : lcOK L = true) (R1 R2 : List (Fin 4))
    (h1 : R1 ∈ L) (h2 : R2 ∈ L) :
    (conv (cay cs) {el R1, el R2}).encard ≤ L.length := by
  refine le_trans (Set.encard_le_encard (conv_subset _ (lc_convex L h) ?_)) (encard_setOf L)
  rintro g (rfl | rfl)
  · exact ⟨R1, h1, rfl⟩
  · exact ⟨R2, h2, rfl⟩

/-- Replays a certificate: each step `(ja, jb, i)` adds `a * s_i` for the `ja`-th and `jb`-th elements
`a`, `b` of the current list, provided that `s_i` shortens `b⁻¹ a`. -/
def run : List (ℕ × ℕ × Fin 4) → List (List (Fin 4)) → List (List (Fin 4))
  | [], T => T
  | s :: c, T =>
    match T[s.1]?, T[s.2.1]? with
    | some Ra, some Rb => if descTest Ra Rb s.2.2 then run c ((s.2.2 :: Ra) :: T) else T
    | _, _ => T

theorem run_mem (X : Set cm.Group) (c : List (ℕ × ℕ × Fin 4)) :
    ∀ T : List (List (Fin 4)), (∀ R ∈ T, el R ∈ conv (cay cs) X) →
      ∀ R ∈ run c T, el R ∈ conv (cay cs) X := by
  induction c with
  | nil => intro T hT; exact hT
  | cons s c ih =>
    intro T hT
    unfold run
    split
    · rename_i Ra Rb hα hβ
      split
      · rename_i hd
        apply ih
        intro R hR
        rcases List.mem_cons.mp hR with h | h
        · subst h
          rw [el_cons]
          exact step_mem cs X _ _ _ (hT Ra (List.mem_of_getElem? hα))
            (hT Rb (List.mem_of_getElem? hβ)) ((descTest_spec Ra Rb _).mp hd)
        · exact hT R h
      · exact hT
    · exact hT

/-! The data: a key function, reversed words of `u` and `w`, the two small hulls, the certificate. -/

/-- A numerical key of a window (only used to count distinct elements). -/
def keyW : Win → ℕ
  | (a, b, c, _) => (a + 24).toNat + 48 * ((b + 20).toNat + 48 * (c + 20).toNat)

set_option maxRecDepth 100000 in
def Ru : List (Fin 4) := [0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2]

set_option maxRecDepth 100000 in
def Rw : List (Fin 4) := [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1]

set_option maxRecDepth 100000 in
def Lu : List (List (Fin 4)) := [
  [],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[0],
  [0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[2],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[0,2],
  [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2],[1,0,2],[3,0,2],
  [0,2,1,3,0,2,1,3,0,2,1,3,0,2],[1,3,0,2],[2,1,3,0,2,1,3,0,2,1,3,0,2],[0,1,3,0,2,1,3,0,2,1,3,0,2],
  [0,1,3,0,2],[2,1,3,0,2],[1,3,0,2,1,3,0,2,1,3,0,2],[0,2,1,3,0,2],
  [3,0,2,1,3,0,2,1,3,0,2],[1,0,2,1,3,0,2,1,3,0,2],[1,0,2,1,3,0,2],[3,0,2,1,3,0,2],
  [0,2,1,3,0,2,1,3,0,2],[1,3,0,2,1,3,0,2],[2,1,3,0,2,1,3,0,2],[0,1,3,0,2,1,3,0,2]]

set_option maxRecDepth 100000 in
def Lw : List (List (Fin 4)) := [
  [],[3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,1],[2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1],[3,0,2,1],
  [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,1,3,0,2,1],[2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1],[3,0,2,1,3,0,2,1],
  [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1],[3,0,2,1,3,0,2,1,3,0,2,1],
  [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,1,3,0,2,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[0,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],
  [0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[1,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1],[3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1]]

set_option maxRecDepth 100000 in
def cert : List (ℕ × ℕ × Fin 4) := [
  (1,2,0),(3,2,0),(3,4,2),(5,4,2),(6,4,1),(5,7,3),(6,7,0),(8,7,1),(8,9,2),(8,11,2),
  (9,10,1),(9,12,2),(10,12,1),(10,13,1),(10,14,1),(10,15,0),(11,16,2),(11,19,0),(12,20,2),(12,21,3),
  (13,21,2),(13,21,0),(14,22,2),(14,25,3),(14,26,1),(15,27,3),(15,28,2),(16,27,0),(16,29,1),(17,30,3),
  (17,31,2),(18,31,0),(18,34,0),(19,33,2),(19,35,0),(20,35,2),(20,36,2),(19,39,2),(20,39,3),(20,40,3),
  (20,42,2),(20,43,3),(20,42,2),(19,45,0),(19,46,3),(20,45,0),(21,46,2),(20,49,3),(21,48,0),(20,50,3),
  (21,50,0),(22,51,2),(21,53,3),(22,53,0),(21,56,3),(22,55,2),(21,57,3),(22,57,2),(21,59,1),(22,59,3),
  (22,62,1),(23,63,3),(23,64,2),(23,65,0),(23,65,1),(24,66,3),(24,68,0),(24,69,1),(25,68,3),(25,70,1),
  (25,72,0),(26,73,2),(26,74,3),(27,73,2),(27,76,3),(27,75,0),(27,76,1),(28,77,3),(28,79,0),(29,80,2),
  (29,81,3),(30,81,2),(30,83,3),(30,83,0),(30,84,1),(31,85,3),(31,86,2),(31,87,1),(32,88,3),(32,89,2),
  (32,90,1),(33,91,3),(33,92,3),(32,95,3),(32,95,0),(33,96,2),(33,98,1),(33,99,1),(33,100,0),(34,100,3),
  (34,102,0),(34,102,1),(34,102,3),(33,105,2),(33,106,2),(34,105,3),(34,106,3),(34,109,2),(34,110,3),(35,109,1),
  (35,112,0),(35,113,1),(36,112,3),(36,113,3),(35,115,2),(36,115,3),(36,116,3),(36,118,2),(36,119,3),(37,119,1),
  (37,121,0),(37,122,1),(38,122,3),(38,123,3),(37,126,1),(38,125,3),(38,126,3),(37,128,1),(38,128,3),(38,129,3),
  (37,130,0),(38,131,2),(38,134,0),(39,135,2),(39,136,1),(40,136,2),(40,138,1),(40,138,0),(40,139,2),(40,141,3),
  (40,142,0),(40,143,1),(40,144,2),(40,143,0),(41,144,2),(41,147,3),(41,148,1),(42,149,3),(42,150,2),(42,151,0),
  (42,150,1),(43,151,3),(43,154,0),(44,153,1),(43,154,1),(43,157,2),(44,156,3),(43,159,0),(44,158,2),(44,160,1),
  (45,161,3),(45,162,2),(45,163,0),(45,163,1),(46,164,3),(46,166,0),(47,166,1),(46,167,1),(46,169,2),(47,169,3),
  (46,171,0),(47,171,2),(47,174,0),(48,173,3),(47,176,2),(48,175,0),(48,177,0),(49,177,3),(48,179,2),(49,179,0),
  (49,180,2),(48,183,2),(49,183,1),(49,184,1),(49,186,2),(49,187,1),(49,188,0),(49,189,3),(49,190,3),(49,190,0),
  (50,191,2),(50,193,1),(50,193,2),(50,195,3),(50,194,2),(49,196,0),(49,198,3),(49,197,0),(50,198,2),(50,201,1),
  (50,202,1),(50,203,0),(51,202,3),(51,205,0),(51,204,1),(51,205,0),(52,206,2),(52,209,2),(52,208,3),(52,209,0),
  (53,210,2),(53,211,2),(52,213,3),(52,213,0),(53,214,2),(53,216,1),(53,217,1),(53,218,0),(54,218,3),(54,220,0),
  (54,220,1),(54,221,0),(55,222,2),(55,224,2),(55,224,3),(55,225,0),(56,226,2),(56,227,2),(55,228,3),(55,229,0),
  (56,230,2),(56,231,0),(55,232,3),(55,233,0),(56,234,2),(56,235,0),(55,237,3),(56,237,1),(56,240,1),(57,241,3),
  (57,242,2),(57,243,0),(57,243,1),(58,244,3),(58,246,0),(58,246,3),(58,248,2),(58,249,0),(58,250,1),(59,250,2),
  (59,252,1),(59,252,2),(59,254,3),(59,254,0),(59,256,3),(60,255,1),(60,258,1),(60,259,0),(61,260,2),(61,261,1),
  (62,260,2),(62,263,1),(62,262,0),(62,263,2),(62,266,3),(62,267,0),(63,266,2),(63,269,1),(63,270,2),(64,269,0),
  (64,270,2),(63,273,3),(63,274,0),(64,273,2),(64,274,2),(63,275,1),(64,276,3),(63,278,1),(64,278,2),(64,280,1),
  (64,280,0),(64,281,2),(64,283,3),(64,284,0),(65,284,2),(65,286,1),(65,287,2),(66,287,0),(66,288,2),(65,290,3),
  (65,291,0),(66,291,2),(66,292,2),(65,293,1),(66,294,3),(66,297,2),(67,296,0),(67,297,2),(66,298,1),(67,299,3),
  (67,301,2),(68,301,0),(68,302,2),(67,303,1),(68,304,3),(68,305,1),(67,308,3),(68,308,0),(69,309,2),(68,311,3),
  (68,312,3),(68,313,0),(69,313,3),(69,315,0),(69,315,3),(69,317,2),(69,317,1),(69,318,1),(69,320,2),(69,321,1),
  (69,322,0),(69,323,3),(69,324,0),(69,325,1),(69,324,1),(68,327,2),(68,326,1),(68,327,1),(68,330,2),(68,331,1),
  (68,332,0),(68,333,3),(68,334,3),(68,333,0),(69,334,2),(69,337,1),(70,336,2),(69,337,2),(69,340,3),(70,339,0),
  (69,342,1),(70,341,3),(70,342,0),(70,345,1),(71,344,2),(70,347,3),(71,346,1),(71,347,3),(69,349,1),(68,350,3),
  (68,351,3),(68,351,0),(69,352,2),(69,354,1),(70,354,2),(69,355,2),(69,357,3),(70,357,0),(69,359,1),(70,359,3),
  (70,360,0),(70,362,1),(71,362,2),(70,364,3),(71,364,1),(71,365,3),(70,368,1),(71,367,0),(70,370,3),(71,369,1),
  (71,370,3),(70,372,1),(71,372,0),(70,374,3),(71,374,1),(71,375,3),(70,376,0),(71,377,2),(71,380,0),(72,381,2),
  (72,382,3),(73,382,2),(73,384,3),(73,384,0),(73,385,2),(73,387,3),(73,388,0),(73,389,1),(73,390,2),(73,391,1),
  (73,392,0),(73,393,2),(73,393,1),(74,394,3),(74,396,0),(74,396,3),(74,398,0),(74,398,1),(74,400,2),(74,399,0),
  (75,400,2),(75,402,3),(73,402,1),(74,403,3),(74,406,0),(74,405,3),(74,408,2),(74,409,0),(74,410,1),(75,409,2),
  (75,412,1),(75,411,2),(75,412,1),(76,413,3),(76,416,3),(76,415,0),(76,416,1),(77,417,3),(77,418,3),(76,421,1),
  (76,420,2),(76,421,1),(77,422,3),(77,423,1),(76,426,2),(77,425,0),(74,427,1),(75,427,2),(75,429,1),(75,429,2),
  (75,430,1),(76,431,3),(76,433,3),(76,433,0),(76,434,1),(77,435,3),(77,436,3),(76,438,1),(76,438,2),(76,439,1),
  (77,440,3),(77,441,1),(76,443,2),(77,443,0),(77,444,0),(77,445,1),(78,446,3),(78,447,1),(77,450,0),(78,449,2),
  (78,450,0),(78,451,1),(79,452,3),(79,453,1),(78,455,0),(79,455,2),(79,456,2),(78,459,2),(79,459,3),(79,460,3),
  (79,462,2),(79,463,3),(79,464,0),(79,465,1),(79,466,1),(79,466,0),(80,467,2),(80,469,1),(80,469,2),(80,471,1),
  (80,471,0),(80,473,3),(80,474,3),(80,475,0),(81,475,3),(81,477,0),(81,477,3),(81,479,2),(81,479,1),(81,481,2),
  (81,481,3),(81,481,2),(80,484,0),(80,483,3),(79,484,3),(78,485,1),(78,486,1),(78,489,2),(78,490,1),(79,489,3),
  (79,492,0),(79,493,3),(80,492,1),(80,493,3),(79,496,0),(79,497,1),(80,496,3),(80,497,3),(79,498,0),(80,499,2),
  (80,502,2),(80,503,3),(81,502,1),(81,503,3),(80,504,0),(81,505,2),(81,506,0),(79,508,1),(80,508,3),(79,510,3),
  (80,510,1),(80,511,3),(78,513,1),(79,513,3),(79,514,3),(78,515,0),(79,516,2),(78,518,3),(79,518,1),(79,519,3),
  (78,520,0),(79,521,2),(79,522,0),(78,525,3),(79,524,1),(79,525,3),(78,526,0),(79,527,2),(79,528,2),(78,530,3),
  (79,530,1),(79,531,3),(78,532,0),(79,533,2),(79,534,2),(78,536,1),(79,536,3),(79,539,1),(80,540,3),(80,541,2),
  (80,542,0),(80,542,1),(81,543,3),(81,545,0),(81,545,1),(81,547,2),(81,548,0),(81,549,1),(82,549,2),(82,551,1),
  (82,551,2),(82,553,3),(82,553,0),(82,555,3),(82,555,2),(82,556,0),(82,558,3),(82,559,0),(82,560,1),(82,561,2),
  (82,562,1),(82,563,2),(82,564,3),(82,565,0),(82,566,1),(83,565,3),(83,568,1),(79,567,1),(80,568,3),(80,571,0),
  (81,570,3),(80,571,3),(80,574,0),(81,573,1),(80,576,2),(81,575,0),(81,576,1),(81,579,2),(82,578,3),(81,581,0),
  (82,580,2),(82,581,2),(81,582,3),(81,585,0),(82,584,1),(81,587,2),(82,586,0),(82,587,2),(81,588,1),(82,589,3),
  (82,590,3),(81,591,1),(80,593,2),(81,593,0),(81,594,3),(80,596,0),(81,596,2),(81,597,2),(80,599,0),(81,599,1),
  (80,601,2),(81,601,0),(81,602,2),(80,603,1),(81,604,3),(81,605,1),(80,608,0),(81,607,2),(81,608,2),(80,609,1),
  (81,610,3),(81,611,1),(80,613,0),(81,613,2),(81,614,2),(80,615,1),(81,616,3),(81,617,3),(80,620,3),(80,620,0),
  (81,621,2),(81,623,1),(81,624,1),(81,625,0),(82,625,3),(82,627,0),(82,627,1),(82,629,2),(82,629,3),(82,630,3),
  (82,632,2),(82,633,1),(82,634,0),(82,635,3),(82,636,0),(82,637,3),(82,638,2),(82,639,1),(82,640,1),(82,640,0),
  (83,641,2),(83,643,1),(83,643,2),(83,645,1),(83,645,0),(83,647,3),(83,647,0),(83,649,1),(83,648,3),(82,650,2),
  (82,650,3),(81,651,3),(81,652,0),(82,653,2),(81,654,1),(81,655,0),(82,656,2),(82,657,0),(80,658,3),(80,659,0),
  (81,660,2),(81,661,2),(80,664,3),(81,663,1),(80,664,1),(80,665,0),(81,666,2),(81,667,0),(80,670,1),(81,669,3),
  (81,670,3),(80,671,0),(81,672,2),(81,673,0),(82,674,2),(82,675,0),(81,676,0),(82,677,2),(82,678,2),(81,680,3),
  (82,680,1),(82,681,1),(82,682,0),(83,683,2),(83,684,0),(82,686,1),(83,686,3),(83,687,3),(82,688,0),(83,689,2),
  (83,690,2),(82,693,1),(83,692,3),(83,693,3),(82,694,0),(83,695,2),(83,696,2),(82,698,1),(83,698,3),(83,699,3),
  (82,700,0),(83,701,2),(83,704,0),(84,705,2),(84,706,1),(85,706,2),(85,708,1),(85,708,0),(85,709,2),(85,711,3),
  (85,712,0),(85,713,1),(85,714,2),(85,715,3),(85,716,0),(85,717,2),(85,717,1),(86,718,3),(86,720,0),(86,720,3),
  (86,722,0),(86,722,1),(86,724,2),(86,724,1),(86,726,0),(86,727,2),(86,728,1),(87,728,2),(87,730,1),(87,730,2),
  (87,732,3),(87,732,0),(87,734,3),(87,734,0),(87,736,1),(87,736,2),(87,736,0),(88,737,2),(88,740,3),(88,739,0),
  (89,740,2),(89,741,0),(90,742,2),(90,743,2),(89,744,0),(90,745,2),(90,746,2),(89,747,1),(90,748,3),(90,749,0),
  (91,750,2),(91,751,2),(90,752,1),(91,753,3),(91,754,1),(90,755,0),(91,756,2),(91,757,2),(90,758,1),(91,759,3),
  (91,760,3),(90,763,0),(91,762,2),(91,763,2),(90,764,2),(89,765,1),(90,766,3),(90,767,2),(89,768,1),(90,769,3),
  (90,770,1),(89,771,0),(90,772,2),(90,773,2),(89,774,1),(90,775,3),(90,776,3),(89,778,0),(90,778,2),(90,779,2),
  (89,780,1),(90,781,3),(90,782,3),(89,785,2),(90,784,0),(90,785,2),(89,786,1),(90,787,3),(90,788,3),(89,790,2),
  (90,790,0),(90,791,2),(89,794,2),(90,794,1),(90,795,1),(90,797,2),(90,798,1),(90,799,0),(90,800,3),(90,801,3),
  (90,801,0),(91,802,2),(91,804,1),(91,804,2),(91,806,3),(91,806,0),(91,808,1),(91,809,1),(91,810,0),(92,810,3),
  (92,812,0),(92,812,3),(92,814,2),(92,814,1),(92,816,2),(92,816,1),(92,818,0),(92,818,3),(92,819,3),(92,821,2),
  (92,822,1),(92,823,0),(92,824,3),(92,825,0),(92,826,3),(92,827,2),(92,828,1),(92,829,2),(92,830,3),(92,829,2),
  (91,832,0),(91,831,2),(90,832,2),(89,833,1),(90,834,3),(90,835,2),(89,836,1),(90,837,3),(90,838,3),(89,839,2),
  (88,840,1),(89,841,3),(89,842,3),(88,843,0),(89,844,2),(89,845,2),(88,846,1),(89,847,3),(89,848,3),(88,849,0),
  (89,850,2),(89,851,2),(88,852,1),(89,853,3),(89,854,1),(90,855,3),(90,856,3),(89,857,1),(90,858,3),(90,859,3),
  (89,860,0),(90,861,2),(90,862,2),(89,863,1),(90,864,3),(90,865,3),(89,866,0),(90,867,2),(90,868,2),(89,869,1),
  (90,870,3),(90,871,3),(89,872,0),(90,873,2),(90,874,0),(89,875,1),(90,876,3),(90,877,3),(89,878,0),(90,879,2),
  (90,880,0),(89,882,3),(90,882,1),(90,885,1),(91,886,3),(91,887,2),(91,888,0),(91,888,1),(92,889,3),(92,891,0),
  (92,891,3),(92,893,2),(92,894,0),(92,895,1),(93,895,2),(93,897,1),(93,897,2),(93,899,3),(93,899,0),(93,901,1),
  (93,901,2),(93,902,0),(93,904,3),(93,905,0),(93,906,1),(93,907,2),(93,908,1),(93,909,2),(93,910,3),(93,911,0),
  (93,912,3),(93,913,2),(93,914,0),(93,914,1),(94,915,3),(94,917,0),(94,917,3),(94,919,0),(94,919,1),(94,921,2),
  (93,922,2),(93,922,3),(93,924,0),(93,925,3),(94,924,1),(93,925,1),(94,926,3),(94,927,1),(95,928,3),(95,929,3),
  (94,930,1),(95,931,3),(95,932,3),(94,933,0),(95,934,2),(95,935,1),(96,936,3),(96,937,3),(95,938,0),(96,939,2),
  (96,940,2),(95,941,1),(96,942,3),(96,943,3),(95,944,0),(96,945,2),(96,946,2),(95,947,1),(96,948,3),(96,949,3),
  (95,950,3),(94,951,0),(95,952,2),(95,953,3),(94,954,0),(95,955,2),(95,956,2),(94,957,1),(95,958,3),(95,959,3),
  (94,960,0),(95,961,2),(95,962,2),(94,963,1),(95,964,3),(95,965,3),(94,966,0),(95,967,2),(95,968,2),(94,969,1),
  (95,970,3),(95,971,3),(94,972,0),(95,973,2),(95,974,2),(94,975,1),(95,976,3),(95,977,1),(94,980,3),(95,980,0),
  (96,981,2),(95,983,3),(95,984,3),(95,985,0),(96,985,3),(96,987,0),(96,987,3),(96,989,2),(96,989,1),(96,990,1),
  (96,992,2),(96,993,1),(96,994,0),(96,995,3),(96,996,0),(96,997,1),(96,998,2),(96,999,3),(96,1000,3),(96,1000,0),
  (97,1001,2),(97,1003,1),(97,1003,2),(97,1005,1),(97,1005,0),(97,1007,3),(97,1007,0),(97,1009,3),(97,1009,2),(97,1011,1),
  (97,1012,1),(97,1013,0),(98,1013,3),(98,1015,0),(98,1015,3),(98,1017,2),(98,1017,1),(98,1019,2),(97,1019,3),(97,1021,0),
  (96,1020,1),(95,1021,3),(94,1022,3),(93,1023,0),(94,1024,2),(94,1025,3),(93,1026,0),(94,1027,2),(94,1028,2),(93,1029,3),
  (92,1030,0),(93,1031,2),(93,1032,2),(92,1033,1),(93,1034,3),(93,1035,3),(92,1036,0),(93,1037,2),(93,1038,2),(92,1039,1),
  (93,1040,3),(93,1041,3),(92,1042,0),(93,1043,2),(93,1044,0),(94,1045,2),(94,1046,2),(93,1047,0),(94,1048,2),(94,1049,2),
  (93,1050,1),(94,1051,3),(94,1052,3),(93,1053,0),(94,1054,2),(94,1055,2),(93,1056,1),(94,1057,3),(94,1058,3),(93,1059,0),
  (94,1060,2),(94,1061,2),(93,1062,1),(94,1063,3),(94,1064,3),(93,1065,0),(94,1066,2),(94,1067,2),(93,1068,1),(94,1069,3),
  (94,1070,3),(93,1071,0),(94,1072,2),(94,1075,0),(95,1076,2),(95,1077,3),(96,1077,2),(96,1079,3),(96,1079,0),(96,1080,2),
  (96,1082,3),(96,1083,0),(96,1084,1),(96,1085,2),(96,1086,1),(96,1087,0),(96,1088,2),(96,1088,1),(97,1089,3),(97,1091,0),
  (97,1091,3),(97,1093,0),(97,1093,1),(97,1095,2),(97,1095,3),(97,1097,0),(97,1098,2),(97,1099,1),(98,1099,2),(98,1101,1),
  (98,1101,2),(98,1103,3),(98,1103,0),(98,1105,3),(98,1105,0),(98,1107,1),(98,1107,2),(98,1109,1),(96,1110,3),(96,1111,0),
  (96,1112,1),(96,1113,2),(96,1114,1),(96,1115,2),(96,1116,3),(96,1117,0),(96,1118,1),(96,1117,0),(97,1118,2),(97,1119,0),
  (98,1120,2),(98,1121,0),(99,1122,2),(99,1123,2),(98,1124,0),(99,1125,2),(99,1126,2),(98,1127,1),(99,1128,3),(99,1129,0),
  (100,1130,2),(100,1131,2),(99,1132,1),(100,1133,3),(100,1134,3),(99,1135,0),(100,1136,2),(100,1137,2),(99,1138,1),(100,1139,3),
  (100,1140,3),(99,1141,0),(100,1142,2),(100,1143,2),(99,1144,2),(98,1145,1),(99,1146,3),(99,1147,2),(98,1148,1),(99,1149,3),
  (99,1150,3),(98,1151,0),(99,1152,2),(99,1153,2),(98,1154,1),(99,1155,3),(99,1156,3),(98,1157,0),(99,1158,2),(99,1159,2),
  (98,1160,1),(99,1161,3),(99,1162,3),(98,1163,0),(99,1164,2),(99,1165,2),(98,1166,1),(99,1167,3),(99,1168,3),(98,1169,0),
  (99,1170,2),(99,1171,2),(98,1174,2),(99,1174,3),(99,1175,3),(99,1177,2),(99,1178,3),(99,1179,0),(99,1180,1),(99,1181,1),
  (99,1181,0),(100,1182,2),(100,1184,1),(100,1184,2),(100,1186,1),(100,1186,0),(100,1188,3),(100,1189,3),(100,1190,0),(101,1190,3),
  (101,1192,0),(101,1192,3),(101,1194,2),(101,1194,1),(101,1196,2),(101,1196,3),(101,1198,0),(101,1198,1),(101,1199,1),(101,1201,2),
  (101,1202,1),(101,1203,0),(101,1204,3),(101,1205,0),(101,1206,3),(101,1207,2),(101,1208,1),(101,1209,2),(101,1210,1),(101,1211,0),
  (101,1211,0),(102,1212,2),(102,1214,1),(102,1214,2),(102,1216,1),(101,1217,3),(101,1217,0),(101,1219,1),(100,1218,2),(99,1219,2),
  (98,1220,2),(97,1221,1),(98,1222,3),(98,1223,2),(97,1224,1),(98,1225,3),(98,1226,3),(97,1227,2),(96,1228,1),(97,1229,3),
  (97,1230,3),(96,1231,0),(97,1232,2),(97,1233,2),(96,1234,1),(97,1235,3),(97,1236,3),(96,1237,0),(97,1238,2),(97,1239,2),
  (96,1240,1),(97,1241,3),(97,1242,1),(98,1243,3),(98,1244,3),(97,1245,1),(98,1246,3),(98,1247,3),(97,1248,0),(98,1249,2),
  (98,1250,2),(97,1251,1),(98,1252,3),(98,1253,3),(97,1254,0),(98,1255,2),(98,1256,2),(97,1257,1),(98,1258,3),(98,1259,3),
  (97,1260,0),(98,1261,2),(98,1262,2),(97,1263,1),(98,1264,3),(98,1265,3),(97,1266,0),(98,1267,2),(98,1268,2),(97,1269,1),
  (98,1270,3),(97,1273,2),(97,1274,0),(97,1274,1),(98,1275,3),(98,1277,0),(98,1277,1),(98,1279,2),(98,1280,0),(98,1281,1),
  (99,1281,2),(99,1283,1),(99,1283,2),(99,1285,3),(99,1285,0),(99,1287,3),(99,1287,2),(99,1288,0),(99,1290,3),(99,1291,0),
  (99,1292,1),(99,1293,2),(99,1294,1),(99,1295,2),(99,1296,3),(99,1297,0),(99,1298,1),(99,1299,2),(99,1300,0),(99,1300,1),
  (100,1301,3),(100,1303,0),(100,1303,3),(100,1305,0),(100,1305,1),(100,1307,2),(100,1307,1),(100,1309,2),(99,1310,0),(98,1311,1),
  (99,1311,2),(99,1313,1),(99,1313,2),(99,1315,3),(98,1315,0),(98,1317,1),(97,1316,1),(98,1317,3),(98,1318,1),(99,1319,3),
  (99,1320,1),(100,1321,3),(100,1322,3),(99,1323,1),(100,1324,3),(100,1325,3),(99,1326,0),(100,1327,2),(100,1328,1),(101,1329,3),
  (101,1330,3),(100,1331,0),(101,1332,2),(101,1333,2),(100,1334,1),(101,1335,3),(101,1336,3),(100,1337,0),(101,1338,2),(101,1339,2),
  (100,1340,1),(101,1341,3),(101,1342,3),(100,1343,3),(99,1344,0),(100,1345,2),(100,1346,3),(99,1347,0),(100,1348,2),(100,1349,2),
  (99,1350,1),(100,1351,3),(100,1352,3),(99,1353,0),(100,1354,2),(100,1355,2),(99,1356,1),(100,1357,3),(100,1358,3),(99,1359,0),
  (100,1360,2),(100,1361,2),(99,1362,1),(100,1363,3),(100,1364,3),(99,1365,0),(100,1366,2),(100,1367,2),(99,1368,1),(100,1369,3),
  (96,1372,0),(97,1372,3),(97,1374,0),(97,1374,1),(97,1376,2),(97,1376,3),(97,1377,3),(97,1379,2),(97,1380,1),(97,1381,0),
  (97,1382,3),(97,1383,0),(97,1384,3),(97,1385,2),(97,1386,1),(97,1387,1),(97,1387,0),(98,1388,2),(98,1390,1),(98,1390,2),
  (98,1392,1),(98,1392,0),(98,1394,3),(98,1394,0),(98,1396,1),(98,1396,2),(98,1398,3),(98,1399,3),(98,1400,0),(99,1400,3),
  (99,1402,0),(99,1402,3),(99,1404,2),(99,1404,1),(99,1406,2),(99,1406,1),(99,1408,0),(97,1409,2),(97,1410,1),(97,1411,0),
  (97,1412,3),(97,1413,0),(97,1414,1),(97,1415,2),(97,1414,3),(96,1415,3),(95,1416,3),(94,1417,0),(95,1418,2),(95,1419,3),
  (94,1420,0),(95,1421,2),(95,1422,2),(94,1423,3),(93,1424,0),(94,1425,2),(94,1426,2),(93,1427,1),(94,1428,3),(94,1429,3),
  (93,1430,0),(94,1431,2),(94,1432,2),(93,1433,1),(94,1434,3),(94,1435,3),(93,1436,0),(94,1437,2),(94,1438,0),(95,1439,2),
  (95,1440,2),(94,1441,0),(95,1442,2),(95,1443,2),(94,1444,1),(95,1445,3),(95,1446,3),(94,1447,0),(95,1448,2),(95,1449,2),
  (94,1450,1),(95,1451,3),(93,1452,0),(94,1453,2),(94,1454,2),(93,1455,1),(94,1456,3),(94,1457,3),(93,1458,0),(94,1459,2),
  (94,1460,2),(93,1461,1),(94,1462,3),(91,1465,0),(90,1466,2),(89,1467,0),(89,1468,2),(89,1468,1),(90,1469,3),(90,1471,0),
  (90,1471,3),(90,1473,0),(90,1473,1),(90,1475,2),(90,1475,1),(90,1477,0),(90,1478,2),(90,1479,1),(91,1479,2),(91,1481,1),
  (91,1481,2),(91,1483,3),(91,1483,0),(91,1485,3),(91,1485,0),(91,1487,1),(91,1487,2),(91,1489,3),(89,1490,3),(89,1491,0),
  (89,1492,1),(89,1493,2),(89,1494,1),(89,1495,2),(89,1496,3),(89,1497,0),(89,1498,3),(89,1498,1),(90,1499,3),(90,1501,0),
  (89,1502,0),(89,1502,1),(89,1504,2),(88,1503,0),(89,1504,2),(89,1505,0),(90,1506,2),(90,1507,0),(91,1508,2),(91,1509,2),
  (90,1510,0),(91,1511,2),(91,1512,2),(90,1513,1),(91,1514,3),(91,1515,0),(92,1516,2),(92,1517,2),(91,1518,1),(92,1519,3),
  (92,1520,3),(91,1521,0),(92,1522,2),(92,1523,2),(91,1524,1),(92,1525,3),(92,1526,3),(91,1527,0),(92,1528,2),(92,1529,2),
  (91,1530,2),(90,1531,1),(91,1532,3),(91,1533,2),(90,1534,1),(91,1535,3),(89,1536,0),(90,1537,2),(90,1538,2),(89,1539,1),
  (90,1540,3),(88,1541,2),(87,1542,1),(88,1543,3),(88,1544,3),(87,1545,0),(88,1546,2),(88,1547,2),(87,1548,1),(88,1549,3),
  (82,1552,0),(83,1552,3),(83,1554,0),(83,1554,3),(83,1556,2),(83,1556,1),(83,1558,2),(83,1558,1),(83,1560,0),(83,1560,3),
  (83,1561,3),(83,1563,2),(83,1564,1),(83,1565,0),(83,1566,3),(83,1567,0),(83,1568,3),(83,1569,2),(83,1570,1),(83,1571,2),
  (83,1572,3),(83,1573,0),(83,1573,0),(84,1574,2),(84,1576,1),(84,1576,2),(84,1578,1),(84,1578,0),(84,1580,3),(83,1581,3),
  (82,1582,0),(83,1582,3),(83,1584,0),(82,1584,1),(82,1586,2),(81,1585,2),(80,1586,2),(79,1587,2),(78,1588,1),(79,1589,3),
  (79,1590,2),(78,1591,1),(79,1592,3),(79,1593,3),(78,1594,2),(77,1595,1),(78,1596,3),(78,1597,3),(77,1598,0),(78,1599,2),
  (78,1600,2),(77,1601,1),(78,1602,3),(78,1603,3),(77,1604,0),(78,1605,2),(78,1606,2),(77,1607,1),(78,1608,3),(78,1609,1),
  (79,1610,3),(77,1611,1),(78,1612,3),(76,1613,2),(75,1614,1),(76,1615,3),(74,1616,1),(75,1617,3),(75,1618,3),(74,1619,0),
  (75,1620,2),(75,1621,2),(74,1622,1),(75,1623,3),(72,1626,0),(71,1627,2),(70,1628,2),(69,1629,0),(68,1630,2),(68,1631,0),
  (68,1631,1),(69,1632,3),(69,1634,0),(69,1634,3),(69,1636,0),(69,1636,1),(69,1638,2),(68,1639,2),(68,1639,3),(68,1641,0),
  (67,1642,1),(68,1642,2),(68,1644,1),(68,1644,2),(68,1646,3),(68,1646,0),(68,1648,3),(66,1649,3),(66,1650,0),(66,1651,1),
  (66,1652,2),(66,1653,3),(66,1652,3),(66,1653,1),(67,1654,3),(67,1655,1),(68,1656,3),(68,1657,3),(67,1658,1),(68,1659,3),
  (68,1660,3),(67,1661,0),(68,1662,2),(68,1663,1),(69,1664,3),(69,1665,3),(68,1666,0),(69,1667,2),(69,1668,2),(68,1669,1),
  (69,1670,3),(69,1671,3),(68,1672,0),(69,1673,2),(69,1674,2),(68,1675,1),(69,1676,3),(63,1677,1),(64,1678,3),(62,1679,3),
  (61,1680,0),(62,1681,2),(62,1682,2),(61,1683,1),(62,1684,3)]


/-- No repetition in a list of numbers: `B` is the bitmap of the numbers seen so far. -/
def ins : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: l, B => !B.testBit k && ins l (B ||| 2 ^ k)

theorem ins_nodup : ∀ (l : List ℕ) (B : ℕ), ins l B = true →
    l.Nodup ∧ ∀ j ∈ l, B.testBit j = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | k :: l, B, h => by
    simp only [ins, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hno, hB⟩ := ins_nodup l _ h.2
    have hk : ∀ j ∈ l, j ≠ k ∧ B.testBit j = false := by
      intro j hj
      have h1 := hB j hj
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
      refine ⟨?_, h1.1⟩
      rintro rfl
      rw [Nat.testBit_two_pow_self] at h1
      exact absurd h1.2 (by decide)
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => (hk k hmem).1 rfl, hno⟩, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact (hk j hj).2

/-- Lower bound for a hull from a certificate. -/
theorem hull_ge (X : Set cm.Group) (c : List (ℕ × ℕ × Fin 4)) (T : List (List (Fin 4)))
    (hT : ∀ R ∈ T, el R ∈ conv (cay cs) X)
    (hnd : ins ((run c T).map fun R => keyW (winR e R)) 0 = true) :
    (((run c T).map fun R => keyW (winR e R)).length : ℕ∞) ≤ (conv (cay cs) X).encard := by
  have hno := (ins_nodup _ _ hnd).1
  have hsub : (↑((run c T).map fun R => keyW (winR e R)).toFinset : Set ℕ) ⊆
      (fun g => keyW (ra e g)) '' conv (cay cs) X := by
    intro k hk
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hk
    obtain ⟨R, hR, rfl⟩ := hk
    exact ⟨el R, run_mem X c T hT R hR, by simp only [ra_el]⟩
  calc (((run c T).map fun R => keyW (winR e R)).length : ℕ∞)
      = (((run c T).map fun R => keyW (winR e R)).toFinset.card : ℕ∞) := by
        rw [List.toFinset_card_of_nodup hno]
    _ = (↑((run c T).map fun R => keyW (winR e R)).toFinset : Set ℕ).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ ((fun g => keyW (ra e g)) '' conv (cay cs) X).encard := Set.encard_le_encard hsub
    _ ≤ (conv (cay cs) X).encard := Set.encard_image_le _ _

set_option maxRecDepth 100000 in
theorem lcu : lcOK Lu = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lcw : lcOK Lw = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_ok : ins ((run cert [Rw, Ru, []]).map fun R => keyW (winR e R)) 0 = true ∧
    ((run cert [Rw, Ru, []]).map fun R => keyW (winR e R)).length = 1688 := by decide +kernel

end OMA.P_arxiv_2012_06841

open OMA.S_arxiv_2012_06841 OMA.P_arxiv_2012_06841 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_06841.main) := by
  intro hmain
  have h := hmain (Fin 4) cm cm.Group cs (el Ru) (el []) (el Rw)
  have h1 : (conv (cay cs) {el Ru, el []}).encard ≤ (28 : ℕ) :=
    hull_le Lu lcu Ru [] (by decide) (by decide)
  have h2 : (conv (cay cs) {el [], el Rw}).encard ≤ (60 : ℕ) :=
    hull_le Lw lcw [] Rw (by decide) (by decide)
  have h3 := hull_ge {el Ru, el [], el Rw} cert [Rw, Ru, []] (by
    intro R hR
    apply subset_conv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl <;> simp) cert_ok.1
  rw [cert_ok.2] at h3
  have h4 := h3.trans (h.trans (mul_le_mul' h1 h2))
  exact absurd h4 (by norm_cast)
