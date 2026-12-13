import OMAStatements.S_arxiv_1804_01606

-- Problem: On the number of containments in P-free families (Conjecture 1.9)
-- Upstream: statements/arxiv-1804.01606.lean (declaration OMA.S_arxiv_1804_01606.main)
-- Credit: @samuelkahessay

open Filter
open scoped BigOperators Topology

namespace OMA.P_arxiv_1804_01606

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def below {n : ℕ} (F : Family n) (A : Finset (Fin n)) : Family n :=
  F.filter fun B => B ⊂ A

def above {n : ℕ} (F : Family n) (A : Finset (Fin n)) : Family n :=
  F.filter fun B => A ⊂ B

def Avoids {n : ℕ} (F : Family n) (k l : ℕ) : Prop :=
  ∀ A ∈ F, (below F A).card < k ∧ (above F A).card < l

def wedgeCount {n : ℕ} (F : Family n) (s : ℕ) : ℕ :=
  ∑ A ∈ F, ((below F A).card).choose s

noncomputable def extremalCount (n k l s : ℕ) : ℕ :=
  sSup {v : ℕ | ∃ F : Family n, Avoids F k l ∧ wedgeCount F s = v}

/-! ### Section 1: Master Combinatorial Inequality -/

lemma choose_mul_le {a d s : ℕ} (hs : 0 < s) (hda : d ≤ a) :
    a * d.choose s ≤ d * a.choose s := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.choose_eq_zero_of_lt hs]; simp
  · have hs1 : 0 < s := hs
    have h1 : s * d.choose s = d * (d - 1).choose (s - 1) := by
      cases s with
      | zero => omega
      | succ s' =>
        cases d with
        | zero => omega
        | succ d' =>
          simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq d' s').symm
    have h2 : s * a.choose s = a * (a - 1).choose (s - 1) := by
      cases s with
      | zero => omega
      | succ s' =>
        cases a with
        | zero => omega
        | succ a' =>
          simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq a' s').symm
    have hch : (d - 1).choose (s - 1) ≤ (a - 1).choose (s - 1) :=
      Nat.choose_le_choose (s - 1) (Nat.sub_le_sub_right hda 1)
    have hmul : s * (a * d.choose s) ≤ s * (d * a.choose s) := by
      calc s * (a * d.choose s)
          = a * (s * d.choose s) := by ring
        _ = a * (d * (d - 1).choose (s - 1)) := by rw [h1]
        _ ≤ a * (d * (a - 1).choose (s - 1)) := by
            exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left d hch)
        _ = d * (a * (a - 1).choose (s - 1)) := by ring
        _ = d * (s * a.choose s) := by rw [← h2]
        _ = s * (d * a.choose s) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hs1

/-- Algebraic core inequality for the involution weighting. -/
lemma weight_alg_ineq {a rx ry : ℝ} (ha : 3 ≤ a)
    (hrx1 : 2 ≤ rx) (hrx2 : rx ≤ a - 1)
    (hry1 : 2 ≤ ry) (hry2 : ry ≤ a - 1) :
    2 ≤ (rx / (a - rx) + ry / (a - ry)) * max 1 (a - rx - ry + 2) := by
  have hax : 0 < a - rx := by linarith
  have hay : 0 < a - ry := by linarith
  set u : ℝ := rx + ry
  have hu_lo : 4 ≤ u := by linarith
  have h2au : 0 < 2 * a - u := by linarith
  have hjensen : 2 * u / (2 * a - u) ≤ rx / (a - rx) + ry / (a - ry) := by
    rw [← sub_nonneg]
    have hident : rx / (a - rx) + ry / (a - ry) - 2 * u / (2 * a - u) =
        a * (rx - ry) ^ 2 / ((a - rx) * (a - ry) * (2 * a - u)) := by
      have hne1 : a - rx ≠ 0 := ne_of_gt hax
      have hne2 : a - ry ≠ 0 := ne_of_gt hay
      have hne3 : 2 * a - u ≠ 0 := ne_of_gt h2au
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)]
      have h1 : rx / (a - rx) * ((a - rx) * (a - ry) * (2 * a - u)) = rx * (a - ry) * (2 * a - u) := by
        field_simp [hne1]
      have h2 : ry / (a - ry) * ((a - rx) * (a - ry) * (2 * a - u)) = ry * (a - rx) * (2 * a - u) := by
        field_simp [hne2]
      have h3 : 2 * u / (2 * a - u) * ((a - rx) * (a - ry) * (2 * a - u)) = 2 * u * (a - rx) * (a - ry) := by
        field_simp [hne3]
      calc (rx / (a - rx) + ry / (a - ry) - 2 * u / (2 * a - u)) * ((a - rx) * (a - ry) * (2 * a - u))
          = rx / (a - rx) * ((a - rx) * (a - ry) * (2 * a - u)) +
            ry / (a - ry) * ((a - rx) * (a - ry) * (2 * a - u)) -
            2 * u / (2 * a - u) * ((a - rx) * (a - ry) * (2 * a - u)) := by ring
        _ = rx * (a - ry) * (2 * a - u) + ry * (a - rx) * (2 * a - u) -
            2 * u * (a - rx) * (a - ry) := by rw [h1, h2, h3]
        _ = a * (rx - ry) ^ 2 := by simp only [u]; ring
    rw [hident]
    apply div_nonneg
    · positivity
    · positivity
  have hmpos : 0 ≤ max (1 : ℝ) (a - rx - ry + 2) := le_trans (by norm_num) (le_max_left _ _)
  calc (2 : ℝ)
      ≤ (2 * u / (2 * a - u)) * max 1 (a - rx - ry + 2) := by
        by_cases hua : a ≤ u
        · have h1 : 2 ≤ 2 * u / (2 * a - u) := by
            rw [le_div_iff₀ h2au]; linarith
          calc (2 : ℝ) = 2 * 1 := by ring
            _ ≤ (2 * u / (2 * a - u)) * max 1 (a - rx - ry + 2) :=
              mul_le_mul h1 (le_max_left _ _) (by norm_num) (by linarith)
        · push Not at hua
          have hq : 0 ≤ u * (a - u + 2) - (2 * a - u) := by
            have : u * (a - u + 2) - (2 * a - u) = (u - 4) * (a - u) + (2 * a - u) := by
              ring
            nlinarith
          have h1 : 2 ≤ (2 * u / (2 * a - u)) * (a - rx - ry + 2) := by
            have h2 : (2 * u / (2 * a - u)) * (a - rx - ry + 2) =
                2 * (u * (a - u + 2)) / (2 * a - u) := by
              simp only [u]; ring
            rw [h2, le_div_iff₀ h2au]
            linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    _ ≤ (rx / (a - rx) + ry / (a - ry)) * max 1 (a - rx - ry + 2) :=
        mul_le_mul_of_nonneg_right hjensen hmpos

/-- Double counting: sum of below.card equals sum of above.card. -/
lemma sum_below_eq_sum_above {n : ℕ} (P : Family n) :
    ∑ x ∈ P, (below P x).card = ∑ x ∈ P, (above P x).card := by
  have h1 : ∑ x ∈ P, (below P x).card =
      ((P ×ˢ P).filter fun p => p.1 ⊂ p.2).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [below, Finset.card_filter]
  have h2 : ∑ x ∈ P, (above P x).card =
      ((P ×ˢ P).filter fun p => p.1 ⊂ p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [above, Finset.card_filter]
  exact h1.trans h2.symm

/-- Boolean complement of x inside [A, B]: A ∪ (B \ x). -/
def relComp {n : ℕ} (x A B : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ (B \ x)

lemma relComp_props {n : ℕ} {x A B : Finset (Fin n)} (hAx : A ⊂ x) (hxB : x ⊂ B) :
    A ⊂ relComp x A B ∧
    relComp x A B ⊂ B ∧
    x ∩ relComp x A B = A ∧
    x ∪ relComp x A B = B ∧
    ¬ (x ⊆ relComp x A B) ∧
    ¬ (relComp x A B ⊆ x) ∧
    relComp (relComp x A B) A B = x := by
  have hAx' : A ⊆ x := hAx.1
  have hxB' : x ⊆ B := hxB.1
  have hAB' : A ⊆ B := hAx'.trans hxB'
  have hInter : x ∩ relComp x A B = A := by
    ext t
    simp only [relComp, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨htx, htA | ⟨_, hntx⟩⟩
      · exact htA
      · exact (hntx htx).elim
    · intro htA
      exact ⟨hAx' htA, Or.inl htA⟩
  have hUnion : x ∪ relComp x A B = B := by
    ext t
    simp only [relComp, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (htx | htA | ⟨htB, _⟩)
      · exact hxB' htx
      · exact hAB' htA
      · exact htB
    · intro htB
      by_cases htx : t ∈ x
      · exact Or.inl htx
      · exact Or.inr (Or.inr ⟨htB, htx⟩)
  have hsub1 : A ⊆ relComp x A B := Finset.subset_union_left
  have hsub2 : relComp x A B ⊆ B := Finset.union_subset hAB' (Finset.sdiff_subset)
  have hneA : ¬ relComp x A B ⊆ A := by
    intro hle
    have : B ⊆ x := by
      rw [← hUnion]
      exact Finset.union_subset subset_rfl (hle.trans hAx')
    exact hxB.2 this
  have hneB : ¬ B ⊆ relComp x A B := by
    intro hle
    have : x ⊆ A := by
      rw [← hInter]
      exact Finset.subset_inter subset_rfl (hxB'.trans hle)
    exact hAx.2 this
  have hnot1 : ¬ (x ⊆ relComp x A B) := by
    intro hle
    have : x ⊆ A := by
      rw [← hInter]
      exact Finset.subset_inter subset_rfl hle
    exact hAx.2 this
  have hnot2 : ¬ (relComp x A B ⊆ x) := by
    intro hle
    have : B ⊆ x := by
      rw [← hUnion]
      exact Finset.union_subset subset_rfl hle
    exact hxB.2 this
  have hinv : relComp (relComp x A B) A B = x := by
    ext t
    simp only [relComp, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
    constructor
    · rintro (htA | ⟨htB, hntA, h⟩)
      · exact hAx' htA
      · exact h htB
    · intro htx
      by_cases htA : t ∈ A
      · exact Or.inl htA
      · exact Or.inr ⟨hxB' htx, htA, fun _ => htx⟩
  exact ⟨⟨hsub1, hneA⟩, ⟨hsub2, hneB⟩, hInter, hUnion, hnot1, hnot2, hinv⟩

/-- Incomparable pairs in P whose meet and join both lie in P. -/
def incompPairs {n : ℕ} (P : Family n) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (P ×ˢ P).filter fun p => ¬ (p.1 ⊆ p.2) ∧ ¬ (p.2 ⊆ p.1) ∧ p.1 ∩ p.2 ∈ P ∧ p.1 ∪ p.2 ∈ P

/-- Expanded family P_hat = P union all relative complements A ∪ (B \ x) for A ⊂ x ⊂ B in P. -/
def expandFam {n : ℕ} (P : Family n) : Family n :=
  P ∪ (((P ×ˢ P ×ˢ P).filter fun t => t.2.1 ⊂ t.1 ∧ t.1 ⊂ t.2.2).image
    fun t => relComp t.1 t.2.1 t.2.2)

/-- Crown jewel: |incompPairs P| <= sum_{x in P} (a - d^-(x)) * (b - d^+(x)). -/
lemma card_incompPairs_le {n : ℕ} (P : Family n) {a b : ℕ}
    (ha : ∀ x ∈ P, (below P x).card ≤ a)
    (hb : ∀ x ∈ P, (above P x).card ≤ b) :
    (incompPairs P).card ≤ ∑ x ∈ P, (a - (below P x).card) * (b - (above P x).card) := by
  -- Work in ℝ
  suffices hR : ((incompPairs P).card : ℝ) ≤
      ∑ x ∈ P, ((a - (below P x).card : ℕ) : ℝ) * ((b - (above P x).card : ℕ) : ℝ) by
    exact_mod_cast hR
  -- Helper: for (x, y) in incompPairs P, basic strict inclusions & degree bounds
  have hmem_props : ∀ p ∈ incompPairs P,
      p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ∩ p.2 ∈ P ∧ p.1 ∪ p.2 ∈ P ∧
      p.1 ∩ p.2 ⊂ p.1 ∧ p.1 ∩ p.2 ⊂ p.2 ∧ p.1 ⊂ p.1 ∪ p.2 ∧ p.2 ⊂ p.1 ∪ p.2 ∧
      p.1 ≠ p.2 ∧ ¬ (p.1 ⊆ p.2) ∧ ¬ (p.2 ⊆ p.1) := by
    intro ⟨x, y⟩ hp
    simp only [incompPairs, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hxy, hyx, hinter, hunion⟩
    have hne : x ≠ y := fun h => hxy (h ▸ subset_rfl)
    refine ⟨hx, hy, hinter, hunion, ?_, ?_, ?_, ?_, hne, hxy, hyx⟩
    · exact ⟨Finset.inter_subset_left, fun h => hxy (h.trans Finset.inter_subset_right)⟩
    · exact ⟨Finset.inter_subset_right, fun h => hyx (h.trans Finset.inter_subset_left)⟩
    · exact ⟨Finset.subset_union_left, fun h => hyx (Finset.subset_union_right.trans h)⟩
    · exact ⟨Finset.subset_union_right, fun h => hxy (Finset.subset_union_left.trans h)⟩
  -- For (x, y) ∈ incompPairs P, lower bounds on slack and inclusion-exclusion
  have hincl_ex : ∀ p ∈ incompPairs P,
      1 ≤ (below P p.1).card ∧ 1 ≤ (above P p.1).card ∧
      2 ≤ a - (below P p.1).card ∧ 2 ≤ b - (above P p.1).card ∧
      3 ≤ a ∧ 3 ≤ b ∧
      (below P p.1).card + (below P p.2).card + 1 ≤ a + (below P (p.1 ∩ p.2)).card ∧
      (above P p.1).card + (above P p.2).card + 1 ≤ b + (above P (p.1 ∪ p.2)).card := by
    intro ⟨x, y⟩ hp
    rcases hmem_props (x, y) hp with
      ⟨hx, hy, hinter, hunion, hix, hiy, hxu, hyu, hne, hxy, hyx⟩
    have hdx1 : 1 ≤ (below P x).card :=
      Finset.card_pos.mpr ⟨x ∩ y, Finset.mem_filter.mpr ⟨hinter, hix⟩⟩
    have hux1 : 1 ≤ (above P x).card :=
      Finset.card_pos.mpr ⟨x ∪ y, Finset.mem_filter.mpr ⟨hunion, hxu⟩⟩
    -- below P x ∪ below P y ∪ {x, y} ⊆ below P (x ∪ y), and {x, y} is disjoint from below P x ∪ below P y
    have hsub_u : (below P x ∪ below P y) ∪ {x, y} ⊆ below P (x ∪ y) := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, below,
        Finset.mem_filter] at hz ⊢
      rcases hz with (⟨hzP, hzx⟩ | ⟨hzP, hzy⟩) | rfl | rfl
      · exact ⟨hzP, hzx.trans hxu⟩
      · exact ⟨hzP, hzy.trans hyu⟩
      · exact ⟨hx, hxu⟩
      · exact ⟨hy, hyu⟩
    have hdisj_u : Disjoint (below P x ∪ below P y) ({x, y} : Family n) := by
      rw [Finset.disjoint_right]
      intro z hz hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_union, below, Finset.mem_filter] at hmem
      rcases hz with rfl | rfl
      · rcases hmem with ⟨_, hxx⟩ | ⟨_, hxy'⟩
        · exact hxx.2 subset_rfl
        · exact hxy hxy'.1
      · rcases hmem with ⟨_, hyx'⟩ | ⟨_, hyy⟩
        · exact hyx hyx'.1
        · exact hyy.2 subset_rfl
    have hcard_pair : ({x, y} : Family n).card = 2 := Finset.card_pair hne
    have hcard_le_u : (below P x ∪ below P y).card + 2 ≤ (below P (x ∪ y)).card := by
      have := Finset.card_le_card hsub_u
      rw [Finset.card_union_of_disjoint hdisj_u, hcard_pair] at this
      exact this
    have hcard_u_le_a : (below P (x ∪ y)).card ≤ a := ha (x ∪ y) hunion
    have hrx2 : 2 ≤ a - (below P x).card := by
      have : (below P x).card ≤ (below P x ∪ below P y).card :=
        Finset.card_le_card Finset.subset_union_left
      omega
    -- Intersection below P x ∩ below P y = insert (x ∩ y) (below P (x ∩ y))
    have hinter_eq : below P x ∩ below P y = insert (x ∩ y) (below P (x ∩ y)) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, below, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hzP, hzx⟩, ⟨_, hzy⟩⟩
        have hzi : z ⊆ x ∩ y := Finset.subset_inter hzx.1 hzy.1
        by_cases hzeq : z = x ∩ y
        · exact Or.inl hzeq
        · exact Or.inr ⟨hzP, Finset.ssubset_iff_subset_ne.mpr ⟨hzi, hzeq⟩⟩
      · rintro (rfl | ⟨hzP, hzi⟩)
        · exact ⟨⟨hinter, hix⟩, ⟨hinter, hiy⟩⟩
        · exact ⟨⟨hzP, hzi.trans hix⟩, ⟨hzP, hzi.trans hiy⟩⟩
    have hnotmem_i : x ∩ y ∉ below P (x ∩ y) := by simp [below]
    have hcard_inter : (below P x ∩ below P y).card = (below P (x ∩ y)).card + 1 := by
      rw [hinter_eq, Finset.card_insert_of_notMem hnotmem_i]
    have hie_below : (below P x).card + (below P y).card + 1 ≤ a + (below P (x ∩ y)).card := by
      have hcu := Finset.card_union_add_card_inter (below P x) (below P y)
      omega
    -- Symmetric for above P (x ∩ y)
    have hsub_i : (above P x ∪ above P y) ∪ {x, y} ⊆ above P (x ∩ y) := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, above,
        Finset.mem_filter] at hz ⊢
      rcases hz with (⟨hzP, hxz⟩ | ⟨hzP, hyz⟩) | rfl | rfl
      · exact ⟨hzP, hix.trans hxz⟩
      · exact ⟨hzP, hiy.trans hyz⟩
      · exact ⟨hx, hix⟩
      · exact ⟨hy, hiy⟩
    have hdisj_i : Disjoint (above P x ∪ above P y) ({x, y} : Family n) := by
      rw [Finset.disjoint_right]
      intro z hz hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_union, above, Finset.mem_filter] at hmem
      rcases hz with rfl | rfl
      · rcases hmem with ⟨_, hxx⟩ | ⟨_, hyx'⟩
        · exact hxx.2 subset_rfl
        · exact hyx hyx'.1
      · rcases hmem with ⟨_, hxy'⟩ | ⟨_, hyy⟩
        · exact hxy hxy'.1
        · exact hyy.2 subset_rfl
    have hcard_le_i : (above P x ∪ above P y).card + 2 ≤ (above P (x ∩ y)).card := by
      have := Finset.card_le_card hsub_i
      rw [Finset.card_union_of_disjoint hdisj_i, hcard_pair] at this
      exact this
    have hcard_i_le_b : (above P (x ∩ y)).card ≤ b := hb (x ∩ y) hinter
    have hcx2 : 2 ≤ b - (above P x).card := by
      have : (above P x).card ≤ (above P x ∪ above P y).card :=
        Finset.card_le_card Finset.subset_union_left
      omega
    have hunion_eq : above P x ∩ above P y = insert (x ∪ y) (above P (x ∪ y)) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, above, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hzP, hxz⟩, ⟨_, hyz⟩⟩
        have hzu : x ∪ y ⊆ z := Finset.union_subset hxz.1 hyz.1
        by_cases hzeq : z = x ∪ y
        · exact Or.inl hzeq
        · exact Or.inr ⟨hzP, Finset.ssubset_iff_subset_ne.mpr ⟨hzu, Ne.symm hzeq⟩⟩
      · rintro (rfl | ⟨hzP, hzu⟩)
        · exact ⟨⟨hunion, hxu⟩, ⟨hunion, hyu⟩⟩
        · exact ⟨⟨hzP, hxu.trans hzu⟩, ⟨hzP, hyu.trans hzu⟩⟩
    have hnotmem_u : x ∪ y ∉ above P (x ∪ y) := by simp [above]
    have hcard_union_inter : (above P x ∩ above P y).card = (above P (x ∪ y)).card + 1 := by
      rw [hunion_eq, Finset.card_insert_of_notMem hnotmem_u]
    have hie_above : (above P x).card + (above P y).card + 1 ≤ b + (above P (x ∪ y)).card := by
      have hcu := Finset.card_union_add_card_inter (above P x) (above P y)
      omega
    exact ⟨hdx1, hux1, hrx2, hcx2, by omega, by omega, hie_below, hie_above⟩
  -- Double-counting inequalities for fixed x ∈ P
  have hdc_below : ∀ x ∈ P,
      ∑ y ∈ (P.filter fun y => (x, y) ∈ incompPairs P), ((below P (x ∩ y)).card + 1) ≤
      (below P x).card * (b - (above P x).card) := by
    intro x hx
    set Ix := P.filter fun y => (x, y) ∈ incompPairs P
    have h1 : ∑ y ∈ Ix, ((below P (x ∩ y)).card + 1) =
        ∑ y ∈ Ix, ((below P x).filter fun u => u ⊂ y).card := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hpy : (x, y) ∈ incompPairs P := (Finset.mem_filter.mp hy).2
      rcases hmem_props (x, y) hpy with ⟨_, _, hinter, _, hix, hiy, _, _, _, _, _⟩
      have heq : (below P x).filter (fun u => u ⊂ y) = insert (x ∩ y) (below P (x ∩ y)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, below]
        constructor
        · rintro ⟨⟨huP, hux⟩, huy⟩
          have hui : u ⊆ x ∩ y := Finset.subset_inter hux.1 huy.1
          by_cases hueq : u = x ∩ y
          · exact Or.inl hueq
          · exact Or.inr ⟨huP, Finset.ssubset_iff_subset_ne.mpr ⟨hui, hueq⟩⟩
        · rintro (rfl | ⟨huP, hui⟩)
          · exact ⟨⟨hinter, hix⟩, hiy⟩
          · exact ⟨⟨huP, hui.trans hix⟩, hui.trans hiy⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [below])]
    rw [h1]
    have hswap : ∑ y ∈ Ix, ((below P x).filter fun u => u ⊂ y).card =
        ∑ u ∈ below P x, (Ix.filter fun y => u ⊂ y).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ u ∈ below P x, (Ix.filter fun y => u ⊂ y).card
        ≤ ∑ _u ∈ below P x, (b - (above P x).card) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huP : u ∈ P := (Finset.mem_filter.mp hu).1
          have hux : u ⊂ x := (Finset.mem_filter.mp hu).2
          have hsub : (Ix.filter fun y => u ⊂ y) ∪ insert x (above P x) ⊆ above P u := by
            intro z hz
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, above, Ix] at hz ⊢
            rcases hz with ⟨⟨hzP, _⟩, huz⟩ | rfl | ⟨hzP, hxz⟩
            · exact ⟨hzP, huz⟩
            · exact ⟨hx, hux⟩
            · exact ⟨hzP, hux.trans hxz⟩
          have hdisj : Disjoint (Ix.filter fun y => u ⊂ y) (insert x (above P x)) := by
            rw [Finset.disjoint_left]
            intro y hy hmem
            have hpy : (x, y) ∈ incompPairs P := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            rcases hmem_props (x, y) hpy with ⟨_, _, _, _, _, _, _, _, hne, hxy, _⟩
            simp only [Finset.mem_insert, above, Finset.mem_filter] at hmem
            rcases hmem with rfl | ⟨_, hxy'⟩
            · exact hne rfl
            · exact hxy hxy'.1
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_insert_of_notMem (by simp [above])] at hcard
          have hbu := hb u huP
          omega
      _ = (below P x).card * (b - (above P x).card) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hdc_above : ∀ x ∈ P,
      ∑ y ∈ (P.filter fun y => (x, y) ∈ incompPairs P), ((above P (x ∪ y)).card + 1) ≤
      (above P x).card * (a - (below P x).card) := by
    intro x hx
    set Ix := P.filter fun y => (x, y) ∈ incompPairs P
    have h1 : ∑ y ∈ Ix, ((above P (x ∪ y)).card + 1) =
        ∑ y ∈ Ix, ((above P x).filter fun v => y ⊂ v).card := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hpy : (x, y) ∈ incompPairs P := (Finset.mem_filter.mp hy).2
      rcases hmem_props (x, y) hpy with ⟨_, _, _, hunion, _, _, hxu, hyu, _, _, _⟩
      have heq : (above P x).filter (fun v => y ⊂ v) = insert (x ∪ y) (above P (x ∪ y)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, above]
        constructor
        · rintro ⟨⟨hvP, hxv⟩, hyv⟩
          have huv : x ∪ y ⊆ v := Finset.union_subset hxv.1 hyv.1
          by_cases hveq : v = x ∪ y
          · exact Or.inl hveq
          · exact Or.inr ⟨hvP, Finset.ssubset_iff_subset_ne.mpr ⟨huv, Ne.symm hveq⟩⟩
        · rintro (rfl | ⟨hvP, huv⟩)
          · exact ⟨⟨hunion, hxu⟩, hyu⟩
          · exact ⟨⟨hvP, hxu.trans huv⟩, hyu.trans huv⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [above])]
    rw [h1]
    have hswap : ∑ y ∈ Ix, ((above P x).filter fun v => y ⊂ v).card =
        ∑ v ∈ above P x, (Ix.filter fun y => y ⊂ v).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ v ∈ above P x, (Ix.filter fun y => y ⊂ v).card
        ≤ ∑ _v ∈ above P x, (a - (below P x).card) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
          have hxv : x ⊂ v := (Finset.mem_filter.mp hv).2
          have hsub : (Ix.filter fun y => y ⊂ v) ∪ insert x (below P x) ⊆ below P v := by
            intro z hz
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, below, Ix] at hz ⊢
            rcases hz with ⟨⟨hzP, _⟩, hzv⟩ | rfl | ⟨hzP, hzx⟩
            · exact ⟨hzP, hzv⟩
            · exact ⟨hx, hxv⟩
            · exact ⟨hzP, hzx.trans hxv⟩
          have hdisj : Disjoint (Ix.filter fun y => y ⊂ v) (insert x (below P x)) := by
            rw [Finset.disjoint_left]
            intro y hy hmem
            have hpy : (x, y) ∈ incompPairs P := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            rcases hmem_props (x, y) hpy with ⟨_, _, _, _, _, _, _, _, hne, _, hyx⟩
            simp only [Finset.mem_insert, below, Finset.mem_filter] at hmem
            rcases hmem with rfl | ⟨_, hyx'⟩
            · exact hne rfl
            · exact hyx hyx'.1
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_insert_of_notMem (by simp [below])] at hcard
          have hav := ha v hvP
          omega
      _ = (above P x).card * (a - (below P x).card) := by
          rw [Finset.sum_const, smul_eq_mul]
  -- Define weighted score for each (x, y)
  let r : Finset (Fin n) → ℝ := fun x => ((a - (below P x).card : ℕ) : ℝ)
  let c : Finset (Fin n) → ℝ := fun x => ((b - (above P x).card : ℕ) : ℝ)
  let w : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    (r p.1 / (2 * ((below P p.1).card : ℝ))) * (((below P (p.1 ∩ p.2)).card + 1 : ℕ) : ℝ) +
    (c p.1 / (2 * ((above P p.1).card : ℝ))) * (((above P (p.1 ∪ p.2)).card + 1 : ℕ) : ℝ)
  -- Upper bound on ∑ p ∈ incompPairs P, w p
  have hupper : ∑ p ∈ incompPairs P, w p ≤ ∑ x ∈ P, r x * c x := by
    have hsplit : ∑ p ∈ incompPairs P, w p =
        ∑ x ∈ P, ∑ y ∈ (P.filter fun y => (x, y) ∈ incompPairs P), w (x, y) := by
      have heq : incompPairs P = (P ×ˢ P).filter fun p => p ∈ incompPairs P := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨fun h => ⟨⟨(hmem_props (x, y) h).1, (hmem_props (x, y) h).2.1⟩, h⟩, fun h => h.2⟩
      conv_lhs => rw [heq]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_le_sum fun x hx => ?_
    set Ix := P.filter fun y => (x, y) ∈ incompPairs P
    by_cases hIx : Ix = ∅
    · rw [hIx, Finset.sum_empty]; positivity
    · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hIx
      have hpy0 : (x, y0) ∈ incompPairs P := (Finset.mem_filter.mp hy0).2
      have hdx_pos : (0 : ℝ) < ((below P x).card : ℝ) :=
        Nat.cast_pos.mpr (hincl_ex (x, y0) hpy0).1
      have hux_pos : (0 : ℝ) < ((above P x).card : ℝ) :=
        Nat.cast_pos.mpr (hincl_ex (x, y0) hpy0).2.1
      have h1 : ∑ y ∈ Ix, w (x, y) =
          (r x / (2 * ((below P x).card : ℝ))) *
            (∑ y ∈ Ix, (((below P (x ∩ y)).card + 1 : ℕ) : ℝ)) +
          (c x / (2 * ((above P x).card : ℝ))) *
            (∑ y ∈ Ix, (((above P (x ∪ y)).card + 1 : ℕ) : ℝ)) := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1]
      have hdb : (∑ y ∈ Ix, (((below P (x ∩ y)).card + 1 : ℕ) : ℝ)) ≤
          ((below P x).card : ℝ) * c x := by
        simp only [c]
        exact_mod_cast hdc_below x hx
      have hda : (∑ y ∈ Ix, (((above P (x ∪ y)).card + 1 : ℕ) : ℝ)) ≤
          ((above P x).card : ℝ) * r x := by
        simp only [r]
        exact_mod_cast hdc_above x hx
      have hcoef1 : 0 ≤ r x / (2 * ((below P x).card : ℝ)) := by positivity
      have hcoef2 : 0 ≤ c x / (2 * ((above P x).card : ℝ)) := by positivity
      calc (r x / (2 * ((below P x).card : ℝ))) *
              (∑ y ∈ Ix, (((below P (x ∩ y)).card + 1 : ℕ) : ℝ)) +
            (c x / (2 * ((above P x).card : ℝ))) *
              (∑ y ∈ Ix, (((above P (x ∪ y)).card + 1 : ℕ) : ℝ))
          ≤ (r x / (2 * ((below P x).card : ℝ))) * (((below P x).card : ℝ) * c x) +
            (c x / (2 * ((above P x).card : ℝ))) * (((above P x).card : ℝ) * r x) :=
            add_le_add (mul_le_mul_of_nonneg_left hdb hcoef1) (mul_le_mul_of_nonneg_left hda hcoef2)
        _ = r x * c x := by
            have hne1 : ((below P x).card : ℝ) ≠ 0 := ne_of_gt hdx_pos
            have hne2 : ((above P x).card : ℝ) ≠ 0 := ne_of_gt hux_pos
            field_simp [hne1, hne2]
            ring
  -- Lower bound on ∑ p ∈ incompPairs P, w p by averaging with (x, y) ↦ (y, x)
  have hswap_sum : ∑ p ∈ incompPairs P, w (p.2, p.1) = ∑ p ∈ incompPairs P, w p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [incompPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      rw [Finset.inter_comm, Finset.union_comm]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨x, y⟩ hp
      refine ⟨(y, x), ?_, rfl⟩
      simp only [incompPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      rw [Finset.inter_comm, Finset.union_comm]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · intro _ _; rfl
  have hlower : (2 : ℝ) * ((incompPairs P).card : ℝ) ≤ ∑ p ∈ incompPairs P, (w p + w (p.2, p.1)) := by
    calc (2 : ℝ) * ((incompPairs P).card : ℝ)
        = ∑ _p ∈ incompPairs P, (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ incompPairs P, (w p + w (p.2, p.1)) := by
          refine Finset.sum_le_sum fun ⟨x, y⟩ hp => ?_
          have hpy : (y, x) ∈ incompPairs P := by
            simp only [incompPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
            rw [Finset.inter_comm, Finset.union_comm]
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
          rcases hincl_ex (x, y) hp with ⟨hdx1, hux1, hrx2, hcx2, ha3, hb3, hie_b, hie_a⟩
          rcases hincl_ex (y, x) hpy with ⟨hdy1, huy1, hry2, hcy2, _, _, _, _⟩
          have hxP : x ∈ P := (hmem_props (x, y) hp).1
          have hyP : y ∈ P := (hmem_props (x, y) hp).2.1
          have hdx_le : (below P x).card ≤ a := ha x hxP
          have hdy_le : (below P y).card ≤ a := ha y hyP
          have hux_le : (above P x).card ≤ b := hb x hxP
          have huy_le : (above P y).card ≤ b := hb y hyP
          have hax_eq : (a : ℝ) - r x = ((below P x).card : ℝ) := by
            simp only [r, Nat.cast_sub hdx_le]; ring
          have hay_eq : (a : ℝ) - r y = ((below P y).card : ℝ) := by
            simp only [r, Nat.cast_sub hdy_le]; ring
          have hbx_eq : (b : ℝ) - c x = ((above P x).card : ℝ) := by
            simp only [c, Nat.cast_sub hux_le]; ring
          have hby_eq : (b : ℝ) - c y = ((above P y).card : ℝ) := by
            simp only [c, Nat.cast_sub huy_le]; ring
          have hmax_b : max (1 : ℝ) ((a : ℝ) - r x - r y + 2) ≤
              (((below P (x ∩ y)).card + 1 : ℕ) : ℝ) := by
            apply max_le
            · exact_mod_cast Nat.succ_pos (below P (x ∩ y)).card
            · have h1 : ((below P x).card : ℝ) + ((below P y).card : ℝ) + 1 ≤
                  (a : ℝ) + ((below P (x ∩ y)).card : ℝ) := by exact_mod_cast hie_b
              push_cast
              linarith
          have hmax_a : max (1 : ℝ) ((b : ℝ) - c x - c y + 2) ≤
              (((above P (x ∪ y)).card + 1 : ℕ) : ℝ) := by
            apply max_le
            · exact_mod_cast Nat.succ_pos (above P (x ∪ y)).card
            · have h1 : ((above P x).card : ℝ) + ((above P y).card : ℝ) + 1 ≤
                  (b : ℝ) + ((above P (x ∪ y)).card : ℝ) := by exact_mod_cast hie_a
              push_cast
              linarith
          have hw_b : 2 ≤ (r x / ((a : ℝ) - r x) + r y / ((a : ℝ) - r y)) *
              max (1 : ℝ) ((a : ℝ) - r x - r y + 2) := by
            refine weight_alg_ineq (by exact_mod_cast ha3)
              (by simp only [r]; exact_mod_cast hrx2) ?_
              (by simp only [r]; exact_mod_cast hry2) ?_
            · have : (1 : ℝ) ≤ ((below P x).card : ℝ) := by exact_mod_cast hdx1
              linarith
            · have : (1 : ℝ) ≤ ((below P y).card : ℝ) := by exact_mod_cast hdy1
              linarith
          have hw_a : 2 ≤ (c x / ((b : ℝ) - c x) + c y / ((b : ℝ) - c y)) *
              max (1 : ℝ) ((b : ℝ) - c x - c y + 2) := by
            refine weight_alg_ineq (by exact_mod_cast hb3)
              (by simp only [c]; exact_mod_cast hcx2) ?_
              (by simp only [c]; exact_mod_cast hcy2) ?_
            · have : (1 : ℝ) ≤ ((above P x).card : ℝ) := by exact_mod_cast hux1
              linarith
            · have : (1 : ℝ) ≤ ((above P y).card : ℝ) := by exact_mod_cast huy1
              linarith
          have hpos_b : 0 ≤ r x / ((a : ℝ) - r x) + r y / ((a : ℝ) - r y) := by
            rw [hax_eq, hay_eq]; positivity
          have hpos_a : 0 ≤ c x / ((b : ℝ) - c x) + c y / ((b : ℝ) - c y) := by
            rw [hbx_eq, hby_eq]; positivity
          have hb_bound : 2 ≤ (r x / ((below P x).card : ℝ) + r y / ((below P y).card : ℝ)) *
              (((below P (x ∩ y)).card + 1 : ℕ) : ℝ) := by
            rw [← hax_eq, ← hay_eq]
            exact le_trans hw_b (mul_le_mul_of_nonneg_left hmax_b hpos_b)
          have ha_bound : 2 ≤ (c x / ((above P x).card : ℝ) + c y / ((above P y).card : ℝ)) *
              (((above P (x ∪ y)).card + 1 : ℕ) : ℝ) := by
            rw [← hbx_eq, ← hby_eq]
            exact le_trans hw_a (mul_le_mul_of_nonneg_left hmax_a hpos_a)
          have hsum_eq : w (x, y) + w (y, x) =
              (1 / 2 : ℝ) * ((r x / ((below P x).card : ℝ) + r y / ((below P y).card : ℝ)) *
                (((below P (x ∩ y)).card + 1 : ℕ) : ℝ) +
              (c x / ((above P x).card : ℝ) + c y / ((above P y).card : ℝ)) *
                (((above P (x ∪ y)).card + 1 : ℕ) : ℝ)) := by
            simp only [w, Finset.inter_comm y x, Finset.union_comm y x]
            ring
          rw [hsum_eq]
          linarith
  have h2sum : ∑ p ∈ incompPairs P, (w p + w (p.2, p.1)) = 2 * ∑ p ∈ incompPairs P, w p := by
    rw [Finset.sum_add_distrib, hswap_sum]; ring
  linarith

/-- Master combinatorial inequality: (a + b) * e(P) <= a * b * |expandFam P|. -/
lemma master_comb_ineq {n : ℕ} (P : Family n) {a b : ℕ}
    (ha : ∀ x ∈ P, (below P x).card ≤ a)
    (hb : ∀ x ∈ P, (above P x).card ≤ b) :
    (a + b) * (∑ x ∈ P, (below P x).card) ≤ a * b * (expandFam P).card := by
  set T := (P ×ˢ P ×ˢ P).filter fun t => t.2.1 ⊂ t.1 ∧ t.1 ⊂ t.2.2
  set Tin := T.filter fun t => relComp t.1 t.2.1 t.2.2 ∈ P
  set Tout := T.filter fun t => relComp t.1 t.2.1 t.2.2 ∉ P
  have hT_split : T.card = Tin.card + Tout.card := by
    simpa [Tin, Tout] using (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun t => relComp t.1 t.2.1 t.2.2 ∈ P)).symm
  -- |T| = sum_{x in P} d^-(x) * d^+(x)
  have hT_card : T.card = ∑ x ∈ P, (below P x).card * (above P x).card := by
    have h1 : T.card = ∑ x ∈ P, ((P ×ˢ P).filter fun ab => ab.1 ⊂ x ∧ x ⊂ ab.2).card := by
      simp only [T, Finset.card_filter, Finset.sum_product]
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq : (P ×ˢ P).filter (fun ab => ab.1 ⊂ x ∧ x ⊂ ab.2) = below P x ×ˢ above P x := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, below, above]
      tauto
    rw [heq, Finset.card_product]
  -- |Tin| = |incompPairs P|
  have hTin_eq : Tin.card = (incompPairs P).card := by
    refine Finset.card_bij (fun t _ => (t.1, relComp t.1 t.2.1 t.2.2)) ?_ ?_ ?_
    · intro ⟨x, A, B⟩ ht
      simp only [Tin, T, Finset.mem_filter, Finset.mem_product] at ht
      rcases ht with ⟨⟨⟨hx, hA, hB⟩, hAx, hxB⟩, hYP⟩
      rcases relComp_props hAx hxB with ⟨_, _, hInter, hUnion, hnot1, hnot2, _⟩
      simp only [incompPairs, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hx, hYP⟩, hnot1, hnot2, ?_, ?_⟩
      · rw [hInter]; exact hA
      · rw [hUnion]; exact hB
    · intro ⟨x1, A1, B1⟩ ht1 ⟨x2, A2, B2⟩ ht2 heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hYeq⟩
      simp only [Tin, T, Finset.mem_filter, Finset.mem_product] at ht1 ht2
      have h1 := relComp_props ht1.1.2.1 ht1.1.2.2
      have h2 := relComp_props ht2.1.2.1 ht2.1.2.2
      have hAeq : A1 = A2 := by rw [← h1.2.2.1, ← h2.2.2.1, hYeq]
      have hBeq : B1 = B2 := by rw [← h1.2.2.2.1, ← h2.2.2.2.1, hYeq]
      simp [hAeq, hBeq]
    · intro ⟨x, Y⟩ hp
      simp only [incompPairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hx, hY⟩, hxy, hyx, hinter, hunion⟩
      have hix : x ∩ Y ⊂ x := ⟨Finset.inter_subset_left, fun h => hxy (h.trans Finset.inter_subset_right)⟩
      have hxu : x ⊂ x ∪ Y := ⟨Finset.subset_union_left, fun h => hyx (Finset.subset_union_right.trans h)⟩
      have hrc : relComp x (x ∩ Y) (x ∪ Y) = Y := by
        ext t
        simp only [relComp, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases htx : t ∈ x <;> tauto
      refine ⟨(x, x ∩ Y, x ∪ Y), ?_, ?_⟩
      · simp only [Tin, T, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨hx, hinter, hunion⟩, hix, hxu⟩, ?_⟩
        rw [hrc]; exact hY
      · simp [hrc]
  -- |Tout| <= a * b * |expandFam P \ P|
  have hTout_le : Tout.card ≤ a * b * (expandFam P \ P).card := by
    have hmap : Tout.card = ∑ Y ∈ expandFam P \ P,
        (Tout.filter fun t => relComp t.1 t.2.1 t.2.2 = Y).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ht
          refine ⟨relComp t.1 t.2.1 t.2.2, ?_, ht, rfl⟩
          simp only [expandFam, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
          simp only [Tout, Finset.mem_filter] at ht
          exact ⟨Or.inr ⟨t, ht.1, rfl⟩, ht.2⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      · intro Y1 _ Y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hmap]
    calc ∑ Y ∈ expandFam P \ P, (Tout.filter fun t => relComp t.1 t.2.1 t.2.2 = Y).card
        ≤ ∑ _Y ∈ expandFam P \ P, (a * b) := by
          refine Finset.sum_le_sum fun Y hY => ?_
          set Fy := Tout.filter fun t => relComp t.1 t.2.1 t.2.2 = Y
          by_cases hFy : Fy = ∅
          · rw [hFy, Finset.card_empty]; exact Nat.zero_le _
          · obtain ⟨⟨x0, A0, B0⟩, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hFy
            simp only [Fy, Tout, T, Finset.mem_filter, Finset.mem_product] at ht0
            have h0 := relComp_props ht0.1.1.2.1 ht0.1.1.2.2
            have hA0Y : A0 ⊂ Y := ht0.2 ▸ h0.1
            have hYB0 : Y ⊂ B0 := ht0.2 ▸ h0.2.1
            -- Map (x, A, B) ∈ Fy injectively into (below P B0) ×ˢ (above P A0)
            have hinj : Fy.card ≤ (below P B0 ×ˢ above P A0).card := by
              refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2)) ?_ ?_
              · intro ⟨x, A, B⟩ ht
                simp only [Finset.mem_coe, Fy, Tout, T, Finset.mem_filter, Finset.mem_product] at ht
                have hp := relComp_props ht.1.1.2.1 ht.1.1.2.2
                have hAY : A ⊂ Y := ht.2 ▸ hp.1
                have hYB : Y ⊂ B := ht.2 ▸ hp.2.1
                simp only [Finset.mem_coe, Finset.mem_product, below, above, Finset.mem_filter]
                exact ⟨⟨ht.1.1.1.2.1, hAY.trans hYB0⟩, ⟨ht.1.1.1.2.2, hA0Y.trans hYB⟩⟩
              · intro ⟨x1, A1, B1⟩ ht1 ⟨x2, A2, B2⟩ ht2 heq
                simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                simp only [Finset.mem_coe, Fy, Tout, T, Finset.mem_filter, Finset.mem_product] at ht1 ht2
                have h1 := relComp_props ht1.1.1.2.1 ht1.1.1.2.2
                have h2 := relComp_props ht2.1.1.2.1 ht2.1.1.2.2
                have hx1 : x1 = relComp Y A1 B1 := by rw [← ht1.2]; exact h1.2.2.2.2.2.2.symm
                have hx2 : x2 = relComp Y A1 B1 := by rw [← ht2.2]; exact h2.2.2.2.2.2.2.symm
                simp [hx1, hx2]
            rw [Finset.card_product] at hinj
            exact hinj.trans (Nat.mul_le_mul (ha B0 ht0.1.1.1.2.2) (hb A0 ht0.1.1.1.2.1))
      _ = a * b * (expandFam P \ P).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Assemble in ℤ
  have hcard_exp : (expandFam P).card = P.card + (expandFam P \ P).card := by
    have hsub : P ⊆ expandFam P := Finset.subset_union_left
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hsum_eq := sum_below_eq_sum_above P
  have hTin_le := card_incompPairs_le P ha hb
  rw [← hTin_eq] at hTin_le
  -- Cast algebraic identity to ℤ
  suffices hZ : ((a + b : ℕ) : ℤ) * (∑ x ∈ P, ((below P x).card : ℤ)) ≤
      ((a * b : ℕ) : ℤ) * ((expandFam P).card : ℤ) by
    exact_mod_cast hZ
  have hid : ∑ x ∈ P, (((b : ℤ) * ((below P x).card : ℤ) + (a : ℤ) * ((above P x).card : ℤ)) -
        (a : ℤ) * (b : ℤ)) =
      (T.card : ℤ) - ∑ x ∈ P, (((a - (below P x).card : ℕ) : ℤ) * ((b - (above P x).card : ℕ) : ℤ)) := by
    rw [hT_card, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.cast_mul, Nat.cast_sub (ha x hx), Nat.cast_sub (hb x hx)]
    ring
  have hlhs : ∑ x ∈ P, (((b : ℤ) * ((below P x).card : ℤ) + (a : ℤ) * ((above P x).card : ℤ)) -
        (a : ℤ) * (b : ℤ)) =
      ((a + b : ℕ) : ℤ) * (∑ x ∈ P, ((below P x).card : ℤ)) - ((a * b : ℕ) : ℤ) * (P.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hsumZ : ∑ x ∈ P, ((above P x).card : ℤ) = ∑ x ∈ P, ((below P x).card : ℤ) := by
      exact_mod_cast hsum_eq.symm
    rw [hsumZ]
    push_cast
    ring
  have hTinZ : (Tin.card : ℤ) ≤
      ∑ x ∈ P, (((a - (below P x).card : ℕ) : ℤ) * ((b - (above P x).card : ℕ) : ℤ)) := by
    exact_mod_cast hTin_le
  have hToutZ : (Tout.card : ℤ) ≤ ((a * b : ℕ) : ℤ) * ((expandFam P \ P).card : ℤ) := by
    exact_mod_cast hTout_le
  have hTsplitZ : (T.card : ℤ) = (Tin.card : ℤ) + (Tout.card : ℤ) := by exact_mod_cast hT_split
  have hexpZ : ((a * b : ℕ) : ℤ) * ((expandFam P).card : ℤ) =
      ((a * b : ℕ) : ℤ) * (P.card : ℤ) + ((a * b : ℕ) : ℤ) * ((expandFam P \ P).card : ℤ) := by
    have h1 : ((expandFam P).card : ℤ) = (P.card : ℤ) + ((expandFam P \ P).card : ℤ) := by
      exact_mod_cast hcard_exp
    rw [h1]; ring
  linarith

/-! ### Section 2: Bonferroni-Lubell Inequality on Finset (Fin n) -/

def onChain {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Finset (Fin n)) : Prop :=
  Y.image π = Finset.univ.filter fun i : Fin n => i.val < Y.card

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Finset (Fin n)) : Decidable (onChain π Y) :=
  inferInstanceAs (Decidable (Y.image π = Finset.univ.filter fun i : Fin n => i.val < Y.card))

lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  let e : α ≃ β := Fintype.equivOfCardEq h
  calc Fintype.card (α ≃ β)
      = Fintype.card (Equiv.Perm α) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) e.symm)
    _ = (Fintype.card α).factorial := Fintype.card_perm

lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
  have h : (Finset.univ.filter fun i : Fin n => i.val < k) =
      (Finset.range k).attach.image fun j => ⟨j.val, lt_of_lt_of_le (Finset.mem_range.mp j.2) hk⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi; exact ⟨i.val, hi, rfl⟩
    · rintro ⟨j, hj, hji⟩; rw [← hji]; exact hj
  rw [h, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

lemma card_filter_Ico_fin {n k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < m).card = m - k := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < k)
      (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : (Finset.univ.filter fun i : Fin n => i.val < k) ∪
      (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < m) =
      (Finset.univ.filter fun i : Fin n => i.val < m) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_fin (hkm.trans hmn),
    card_filter_lt_fin hmn] at hc
  omega

lemma onChain_iff_forall {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Finset (Fin n)) :
    onChain π Y ↔ ∀ x : Fin n, x ∈ Y ↔ (π x).val < Y.card := by
  unfold onChain
  constructor
  · intro h x
    constructor
    · intro hx
      have hmem : π x ∈ Finset.univ.filter fun i : Fin n => i.val < Y.card := by
        rw [← h]; exact Finset.mem_image_of_mem π hx
      exact (Finset.mem_filter.mp hmem).2
    · intro hlt
      have hmem : π x ∈ Y.image π := by
        rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      exact π.injective hyx ▸ hy
  · intro h
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).mp hx
    · intro hlt
      refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
      exact (h (π.symm i)).mpr (by simpa using hlt)

lemma card_perm_onChain {n : ℕ} (Y : Finset (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => onChain π Y).card =
      Y.card.factorial * (n - Y.card).factorial := by
  let P1 : Fin n → Prop := fun x => x ∈ Y
  let Q1 : Fin n → Prop := fun i => i.val < Y.card
  let A1 := {x : Fin n // P1 x}
  let A2 := {x : Fin n // ¬ P1 x}
  let B1 := {i : Fin n // Q1 i}
  let B2 := {i : Fin n // ¬ Q1 i}
  have hcard1 : Fintype.card A1 = Y.card := by simp [A1, P1]
  have hcardB1 : Fintype.card B1 = Y.card := by
    rw [Fintype.card_subtype]
    exact card_filter_lt_fin (by simpa using Y.card_le_univ)
  have hcard2 : Fintype.card A2 = n - Y.card := by
    change Fintype.card {x : Fin n // ¬ P1 x} = n - Y.card
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (n - ·) hcard1
  have hcardB2 : Fintype.card B2 = n - Y.card := by
    change Fintype.card {i : Fin n // ¬ Q1 i} = n - Y.card
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (n - ·) hcardB1
  -- Construct explicit splits and bijection between {π // onChain π Y} and (A1 ≃ B1) × (A2 ≃ B2)
  let splitA : Fin n ≃ A1 ⊕ A2 :=
    { toFun := fun x => if hx : x ∈ Y then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr a => a.1
      left_inv := fun x => by by_cases hx : x ∈ Y <;> simp [hx]
      right_inv := fun s => by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp only [P1] at hx <;> simp [hx] }
  let splitB : Fin n ≃ B1 ⊕ B2 :=
    { toFun := fun i => if hi : i.val < Y.card then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
      invFun := fun s => match s with | Sum.inl b => b.1 | Sum.inr b => b.1
      left_inv := fun i => by by_cases hi : i.val < Y.card <;> simp [hi]
      right_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp only [Q1] at hi <;> simp [hi] }
  let fwd : {π : Equiv.Perm (Fin n) // onChain π Y} → (A1 ≃ B1) × (A2 ≃ B2) := fun ⟨π, hπ⟩ =>
    let hiff := (onChain_iff_forall π Y).mp hπ
    (⟨fun x => ⟨π x.1, (hiff x.1).mp x.2⟩,
      fun i => ⟨π.symm i.1, (hiff (π.symm i.1)).mpr (by simpa using i.2)⟩,
      fun x => Subtype.ext (π.symm_apply_apply x.1),
      fun i => Subtype.ext (π.apply_symm_apply i.1)⟩,
     ⟨fun x => ⟨π x.1, fun h => x.2 ((hiff x.1).mpr h)⟩,
      fun i => ⟨π.symm i.1, fun h => i.2 (by simpa using (hiff (π.symm i.1)).mp h)⟩,
      fun x => Subtype.ext (π.symm_apply_apply x.1),
      fun i => Subtype.ext (π.apply_symm_apply i.1)⟩)
  let bwd : (A1 ≃ B1) × (A2 ≃ B2) → {π : Equiv.Perm (Fin n) // onChain π Y} := fun ⟨e1, e2⟩ =>
    let π : Equiv.Perm (Fin n) :=
      splitA.trans ((Equiv.sumCongr e1 e2).trans splitB.symm)
    ⟨π, (onChain_iff_forall π Y).mpr fun x => by
      by_cases hx : x ∈ Y
      · have h1 : π x = (e1 ⟨x, hx⟩).1 := by simp [π, splitA, splitB, hx]
        rw [h1]
        exact ⟨fun _ => (e1 ⟨x, hx⟩).2, fun _ => hx⟩
      · have h2 : π x = (e2 ⟨x, hx⟩).1 := by simp [π, splitA, splitB, hx]
        rw [h2]
        exact ⟨fun h => (hx h).elim, fun h => ((e2 ⟨x, hx⟩).2 h).elim⟩⟩
  have hbij : {π : Equiv.Perm (Fin n) // onChain π Y} ≃ (A1 ≃ B1) × (A2 ≃ B2) :=
    ⟨fwd, bwd,
      fun ⟨π, hπ⟩ => Subtype.ext <| Equiv.ext fun x => by
        by_cases hx : x ∈ Y <;> simp [fwd, bwd, splitA, splitB, hx],
      fun ⟨e1, e2⟩ => Prod.ext
        (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (by simp only [P1] at hx; simp [fwd, bwd, splitA, splitB]))
        (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (by simp only [P1] at hx; simp [fwd, bwd, splitA, splitB, hx]))⟩
  rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_prod,
    card_equiv_of_card_eq (hcard1.trans hcardB1.symm),
    card_equiv_of_card_eq (hcard2.trans hcardB2.symm), hcard1, hcard2]

lemma card_perm_onChain_pair {n : ℕ} {Y Z : Finset (Fin n)} (hYZ : Y ⊂ Z) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => onChain π Y ∧ onChain π Z).card =
      Y.card.factorial * (Z.card - Y.card).factorial * (n - Z.card).factorial := by
  have hYsubZ : Y ⊆ Z := hYZ.1
  have hYltZ : Y.card < Z.card := Finset.card_lt_card hYZ
  have hZle : Z.card ≤ n := by simpa using Z.card_le_univ
  let A1 := {x : Fin n // x ∈ Y}
  let A2 := {x : Fin n // x ∈ Z \ Y}
  let A3 := {x : Fin n // x ∉ Z}
  let B1 := {i : Fin n // i.val < Y.card}
  let B2 := {i : Fin n // Y.card ≤ i.val ∧ i.val < Z.card}
  let B3 := {i : Fin n // ¬ i.val < Z.card}
  have hA1 : Fintype.card A1 = Y.card := by simp [A1]
  have hA2 : Fintype.card A2 = Z.card - Y.card := by
    change Fintype.card ↥(Z \ Y) = Z.card - Y.card
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hYsubZ]
  have hA3 : Fintype.card A3 = n - Z.card := by
    change Fintype.card {x : Fin n // ¬ x ∈ Z} = n - Z.card
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {x : Fin n // x ∈ Z} = Z.card := by simp
    rw [this]
  have hB1 : Fintype.card B1 = Y.card := by
    rw [Fintype.card_subtype]; exact card_filter_lt_fin (le_trans (le_of_lt hYltZ) hZle)
  have hB2 : Fintype.card B2 = Z.card - Y.card := by
    rw [Fintype.card_subtype]; exact card_filter_Ico_fin (le_of_lt hYltZ) hZle
  have hB3 : Fintype.card B3 = n - Z.card := by
    change Fintype.card {i : Fin n // ¬ i.val < Z.card} = n - Z.card
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {i : Fin n // i.val < Z.card} = Z.card := by
      rw [Fintype.card_subtype]; exact card_filter_lt_fin hZle
    rw [this]
  -- Split Fin n ≃ A1 ⊕ A2 ⊕ A3 and Fin n ≃ B1 ⊕ B2 ⊕ B3
  let splitA : Fin n ≃ (A1 ⊕ A2) ⊕ A3 :=
    { toFun := fun x =>
        if hxY : x ∈ Y then Sum.inl (Sum.inl ⟨x, hxY⟩)
        else if hxZ : x ∈ Z then Sum.inl (Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxY⟩⟩)
        else Sum.inr ⟨x, hxZ⟩
      invFun := fun s => match s with
        | Sum.inl (Sum.inl a) => a.1
        | Sum.inl (Sum.inr a) => a.1
        | Sum.inr a => a.1
      left_inv := fun x => by
        by_cases hxY : x ∈ Y
        · simp [hxY]
        · by_cases hxZ : x ∈ Z <;> simp [hxY, hxZ]
      right_inv := fun s => by
        rcases s with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
        · simp [hx]
        · rcases Finset.mem_sdiff.mp hx with ⟨hxZ, hxY⟩
          simp [hxY, hxZ]
        · have hxY : x ∉ Y := fun h => hx (hYsubZ h)
          simp [hxY, hx] }
  let splitB : Fin n ≃ (B1 ⊕ B2) ⊕ B3 :=
    { toFun := fun i =>
        if h1 : i.val < Y.card then Sum.inl (Sum.inl ⟨i, h1⟩)
        else if h2 : i.val < Z.card then Sum.inl (Sum.inr ⟨i, not_lt.mp h1, h2⟩)
        else Sum.inr ⟨i, h2⟩
      invFun := fun s => match s with
        | Sum.inl (Sum.inl b) => b.1
        | Sum.inl (Sum.inr b) => b.1
        | Sum.inr b => b.1
      left_inv := fun i => by
        by_cases h1 : i.val < Y.card
        · simp [h1]
        · by_cases h2 : i.val < Z.card <;> simp [h1, h2]
      right_inv := fun s => by
        rcases s with (⟨i, hi⟩ | ⟨i, hi1, hi2⟩) | ⟨i, hi⟩
        · simp [hi]
        · have h1 : ¬ i.val < Y.card := not_lt.mpr hi1
          simp [h1, hi2]
        · have h1 : ¬ i.val < Y.card := fun h => hi (lt_trans h hYltZ)
          simp [h1, hi] }
  let fwd : {π : Equiv.Perm (Fin n) // onChain π Y ∧ onChain π Z} →
      ((A1 ≃ B1) × (A2 ≃ B2)) × (A3 ≃ B3) := fun ⟨π, hπY, hπZ⟩ =>
    let hY := (onChain_iff_forall π Y).mp hπY
    let hZ := (onChain_iff_forall π Z).mp hπZ
    ((⟨fun x => ⟨π x.1, (hY x.1).mp x.2⟩,
       fun i => ⟨π.symm i.1, (hY (π.symm i.1)).mpr (by simpa using i.2)⟩,
       fun x => Subtype.ext (π.symm_apply_apply x.1),
       fun i => Subtype.ext (π.apply_symm_apply i.1)⟩,
      ⟨fun x => ⟨π x.1,
         not_lt.mp fun h => (Finset.mem_sdiff.mp x.2).2 ((hY x.1).mpr h),
         (hZ x.1).mp (Finset.mem_sdiff.mp x.2).1⟩,
       fun i => ⟨π.symm i.1, Finset.mem_sdiff.mpr
         ⟨(hZ (π.symm i.1)).mpr (by simpa using i.2.2),
          fun h => not_lt.mpr i.2.1 (by simpa using (hY (π.symm i.1)).mp h)⟩⟩,
       fun x => Subtype.ext (π.symm_apply_apply x.1),
       fun i => Subtype.ext (π.apply_symm_apply i.1)⟩),
     ⟨fun x => ⟨π x.1, fun h => x.2 ((hZ x.1).mpr h)⟩,
      fun i => ⟨π.symm i.1, fun h => i.2 (by simpa using (hZ (π.symm i.1)).mp h)⟩,
      fun x => Subtype.ext (π.symm_apply_apply x.1),
      fun i => Subtype.ext (π.apply_symm_apply i.1)⟩)
  let bwd : ((A1 ≃ B1) × (A2 ≃ B2)) × (A3 ≃ B3) →
      {π : Equiv.Perm (Fin n) // onChain π Y ∧ onChain π Z} := fun ⟨⟨e1, e2⟩, e3⟩ =>
    let π : Equiv.Perm (Fin n) :=
      splitA.trans ((Equiv.sumCongr (Equiv.sumCongr e1 e2) e3).trans splitB.symm)
    ⟨π,
     (onChain_iff_forall π Y).mpr fun x => by
       by_cases hxY : x ∈ Y
       · have hval : π x = (e1 ⟨x, hxY⟩).1 := by simp [π, splitA, splitB, hxY]
         rw [hval]; exact ⟨fun _ => (e1 ⟨x, hxY⟩).2, fun _ => hxY⟩
       · by_cases hxZ : x ∈ Z
         · have hval : π x = (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxY⟩⟩).1 := by
             simp [π, splitA, splitB, hxY, hxZ]
           rw [hval]
           exact ⟨fun h => (hxY h).elim, fun h => (not_lt.mpr (e2 _).2.1 h).elim⟩
         · have hval : π x = (e3 ⟨x, hxZ⟩).1 := by simp [π, splitA, splitB, hxY, hxZ]
           rw [hval]
           exact ⟨fun h => (hxY h).elim, fun h => ((e3 _).2 (lt_trans h hYltZ)).elim⟩,
     (onChain_iff_forall π Z).mpr fun x => by
       by_cases hxY : x ∈ Y
       · have hval : π x = (e1 ⟨x, hxY⟩).1 := by simp [π, splitA, splitB, hxY]
         rw [hval]; exact ⟨fun _ => lt_trans (e1 ⟨x, hxY⟩).2 hYltZ, fun _ => hYsubZ hxY⟩
       · by_cases hxZ : x ∈ Z
         · have hval : π x = (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxY⟩⟩).1 := by
             simp [π, splitA, splitB, hxY, hxZ]
           rw [hval]; exact ⟨fun _ => (e2 _).2.2, fun _ => hxZ⟩
         · have hval : π x = (e3 ⟨x, hxZ⟩).1 := by simp [π, splitA, splitB, hxY, hxZ]
           rw [hval]; exact ⟨fun h => (hxZ h).elim, fun h => ((e3 _).2 h).elim⟩⟩
  have hbij : {π : Equiv.Perm (Fin n) // onChain π Y ∧ onChain π Z} ≃
      ((A1 ≃ B1) × (A2 ≃ B2)) × (A3 ≃ B3) :=
    ⟨fwd, bwd,
      fun ⟨π, hπY, hπZ⟩ => Subtype.ext <| Equiv.ext fun x => by
        by_cases hxY : x ∈ Y
        · simp [fwd, bwd, splitA, splitB, hxY]
        · by_cases hxZ : x ∈ Z <;> simp [fwd, bwd, splitA, splitB, hxY, hxZ],
      fun ⟨⟨e1, e2⟩, e3⟩ => Prod.ext
        (Prod.ext
          (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (by simp [fwd, bwd, splitA, splitB]))
          (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (by
            rcases Finset.mem_sdiff.mp hx with ⟨hxZ, hxY⟩
            simp [fwd, bwd, splitA, splitB, hxY, hxZ])))
        (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (by
          have hxY : x ∉ Y := fun h => hx (hYsubZ h)
          simp [fwd, bwd, splitA, splitB, hxY, hx]))⟩
  rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_prod,
    card_equiv_of_card_eq (hA1.trans hB1.symm),
    card_equiv_of_card_eq (hA2.trans hB2.symm),
    card_equiv_of_card_eq (hA3.trans hB3.symm), hA1, hA2, hA3]

lemma le_choose_of_pos_lt {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) : m ≤ m.choose d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d' =>
      rcases Nat.eq_zero_or_pos d' with rfl | hd'
      · simp
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hdm) with hlast | hlt
        · rw [hlast, Nat.choose_succ_self_right]
        · rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
          have h1 : m ≤ m.choose (d' + 1) := ih (by omega) hlt
          have h2 : 1 ≤ m.choose d' := Nat.choose_pos (by omega)
          omega

/-- Bonferroni-Lubell bound for a middle-band family with bounded upper degree. -/
lemma bonferroni_lubell {n L : ℕ} (Q : Family n)
    (hmid : ∀ Y ∈ Q, n < 4 * Y.card ∧ 4 * Y.card < 3 * n)
    (hdeg : ∀ Y ∈ Q, (above Q Y).card ≤ L)
    (hn : 4 * L < n) :
    (1 - (4 * (L : ℝ)) / (n : ℝ)) * ((Q.card : ℝ) / (n.choose (n / 2) : ℝ)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- For every π : Perm (Fin n), m(π) ≤ 1 + pairs(π)
  have hper_perm : ∀ π : Equiv.Perm (Fin n),
      (Q.filter (onChain π)).card ≤
        1 + ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2).card := by
    intro π
    set M := Q.filter (onChain π)
    set pairs := (M ×ˢ M).filter fun p => p.1 ⊂ p.2
    -- Every two distinct elements of M are strictly comparable
    have hcomp : ∀ Y ∈ M, ∀ Z ∈ M, Y ≠ Z → Y ⊂ Z ∨ Z ⊂ Y := by
      intro Y hY Z hZ hne
      have hπY : onChain π Y := (Finset.mem_filter.mp hY).2
      have hπZ : onChain π Z := (Finset.mem_filter.mp hZ).2
      rcases lt_trichotomy Y.card Z.card with hlt | heq | hgt
      · left
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne⟩
        intro x hx
        exact ((onChain_iff_forall π Z).mp hπZ x).mpr (lt_trans (((onChain_iff_forall π Y).mp hπY x).mp hx) hlt)
      · exfalso; apply hne
        ext x
        rw [(onChain_iff_forall π Y).mp hπY x, (onChain_iff_forall π Z).mp hπZ x, heq]
      · right
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne.symm⟩
        intro x hx
        exact ((onChain_iff_forall π Y).mp hπY x).mpr (lt_trans (((onChain_iff_forall π Z).mp hπZ x).mp hx) hgt)
    -- 2 * pairs.card + M.card = M.card * M.card
    set diag := (M ×ˢ M).filter fun p => p.1 = p.2
    set rev := (M ×ˢ M).filter fun p => p.2 ⊂ p.1
    have hrev_eq : rev.card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨Y, Z⟩ hp
        simp only [rev, pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨Y, Z⟩ hp
        refine ⟨(Z, Y), ?_, rfl⟩
        simp only [rev, pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have hdiag_eq : diag.card = M.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨Y, Z⟩ hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hb1 : a1 = b1 := (Finset.mem_filter.mp h1).2
        have hb2 : a2 = b2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (hb1.symm.trans (heq.trans hb2))
      · intro Y hY
        exact ⟨(Y, Y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hY, hY⟩, rfl⟩, rfl⟩
    have hunion : (pairs ∪ rev) ∪ diag = M ×ˢ M := by
      ext ⟨Y, Z⟩
      simp only [Finset.mem_union, pairs, rev, diag, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro ⟨hY, hZ⟩
        by_cases h : Y = Z
        · exact Or.inr ⟨⟨hY, hZ⟩, h⟩
        · rcases hcomp Y hY Z hZ h with h1 | h2
          · exact Or.inl (Or.inl ⟨⟨hY, hZ⟩, h1⟩)
          · exact Or.inl (Or.inr ⟨⟨hY, hZ⟩, h2⟩)
    have hdisj1 : Disjoint pairs rev := by
      rw [Finset.disjoint_left]
      intro ⟨Y, Z⟩ h1 h2
      exact (lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hdisj2 : Disjoint (pairs ∪ rev) diag := by
      rw [Finset.disjoint_left]
      intro ⟨Y, Z⟩ h1 h2
      have heq : Y = Z := (Finset.mem_filter.mp h2).2
      subst heq
      rcases Finset.mem_union.mp h1 with h | h <;> exact lt_irrefl _ (Finset.mem_filter.mp h).2
    have hcard_prod : pairs.card + rev.card + diag.card = M.card * M.card := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_product] at this
      exact this
    rw [hrev_eq, hdiag_eq] at hcard_prod
    -- 2 * pairs.card + M.card = M.card * M.card → M.card ≤ 1 + pairs.card
    have h2 : 2 * M.card ≤ 2 + 2 * pairs.card := by
      have : M.card * M.card = 2 * pairs.card + M.card := by omega
      rcases Nat.eq_zero_or_pos M.card with hm | hm
      · omega
      · nlinarith
    omega
  -- Sum hper_perm over all π : Equiv.Perm (Fin n)
  have hsum_nat :
      ∑ π : Equiv.Perm (Fin n), (Q.filter (onChain π)).card ≤
      n.factorial +
        ∑ π : Equiv.Perm (Fin n),
          ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2).card := by
    calc ∑ π : Equiv.Perm (Fin n), (Q.filter (onChain π)).card
        ≤ ∑ π : Equiv.Perm (Fin n),
            (1 + ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2).card) :=
          Finset.sum_le_sum fun π _ => hper_perm π
      _ = (∑ _π : Equiv.Perm (Fin n), 1) +
            ∑ π : Equiv.Perm (Fin n),
              ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2).card :=
          Finset.sum_add_distrib
      _ = n.factorial + _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
            mul_one]
  -- Swap sums on LHS
  have hlhs_eq : ∑ π : Equiv.Perm (Fin n), (Q.filter (onChain π)).card =
      ∑ Y ∈ Q, Y.card.factorial * (n - Y.card).factorial := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.card_filter]
    exact card_perm_onChain Y
  -- Swap sums on RHS
  set pairsQ := (Q ×ˢ Q).filter fun p => p.1 ⊂ p.2
  have hrhs_eq : ∑ π : Equiv.Perm (Fin n),
        ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2).card =
      ∑ p ∈ pairsQ, p.1.card.factorial * (p.2.card - p.1.card).factorial * (n - p.2.card).factorial := by
    have hstep : ∀ π : Equiv.Perm (Fin n),
        ((Q.filter (onChain π) ×ˢ Q.filter (onChain π)).filter fun p => p.1 ⊂ p.2) =
        pairsQ.filter fun p => onChain π p.1 ∧ onChain π p.2 := by
      intro π; ext ⟨Y, Z⟩
      simp only [pairsQ, Finset.mem_filter, Finset.mem_product]
      tauto
    simp_rw [hstep, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨Y, Z⟩ hp => ?_
    rw [← Finset.card_filter]
    exact card_perm_onChain_pair (Finset.mem_filter.mp hp).2
  rw [hlhs_eq, hrhs_eq] at hsum_nat
  -- Cast to ℝ and divide by n!
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum_R :
      ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) ≤
      1 + ∑ p ∈ pairsQ,
            (1 : ℝ) / ((n.choose p.1.card : ℝ) * ((n - p.1.card).choose (p.2.card - p.1.card) : ℝ)) := by
    have hcast : (∑ Y ∈ Q, ((Y.card.factorial * (n - Y.card).factorial : ℕ) : ℝ)) ≤
        (n.factorial : ℝ) +
          ∑ p ∈ pairsQ,
            ((p.1.card.factorial * (p.2.card - p.1.card).factorial * (n - p.2.card).factorial : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hfac_pos)
    rw [Finset.sum_div, add_div, div_self (ne_of_gt hfac_pos), Finset.sum_div] at hdiv
    have hlhs_div : ∀ Y ∈ Q,
        ((Y.card.factorial * (n - Y.card).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
        (1 : ℝ) / (n.choose Y.card : ℝ) := by
      intro Y _
      have hle : Y.card ≤ n := by simpa using Y.card_le_univ
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      have hchR : (n.choose Y.card : ℝ) * ((Y.card.factorial * (n - Y.card).factorial : ℕ) : ℝ) =
          (n.factorial : ℝ) := by
        push_cast; exact_mod_cast (by linarith : n.choose Y.card * (Y.card.factorial * (n - Y.card).factorial) = n.factorial)
      have hch_pos : (n.choose Y.card : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hle))
      rw [div_eq_div_iff (ne_of_gt hfac_pos) hch_pos]
      linarith
    have hrhs_div : ∀ p ∈ pairsQ,
        ((p.1.card.factorial * (p.2.card - p.1.card).factorial * (n - p.2.card).factorial : ℕ) : ℝ) /
          (n.factorial : ℝ) =
        (1 : ℝ) / ((n.choose p.1.card : ℝ) * ((n - p.1.card).choose (p.2.card - p.1.card) : ℝ)) := by
      intro ⟨Y, Z⟩ hp
      have hYZ : Y ⊂ Z := (Finset.mem_filter.mp hp).2
      have hYltZ : Y.card < Z.card := Finset.card_lt_card hYZ
      have hZle : Z.card ≤ n := by simpa using Z.card_le_univ
      have hYle : Y.card ≤ n := le_trans (le_of_lt hYltZ) hZle
      have hdiff_le : Z.card - Y.card ≤ n - Y.card := Nat.sub_le_sub_right hZle Y.card
      have hsub_eq : (n - Y.card) - (Z.card - Y.card) = n - Z.card := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hYle
      have h2 := Nat.choose_mul_factorial_mul_factorial hdiff_le
      rw [hsub_eq] at h2
      have hmul_nat : (n.choose Y.card * (n - Y.card).choose (Z.card - Y.card)) *
          (Y.card.factorial * (Z.card - Y.card).factorial * (n - Z.card).factorial) = n.factorial := by
        calc (n.choose Y.card * (n - Y.card).choose (Z.card - Y.card)) *
              (Y.card.factorial * (Z.card - Y.card).factorial * (n - Z.card).factorial)
            = n.choose Y.card * Y.card.factorial *
              ((n - Y.card).choose (Z.card - Y.card) * (Z.card - Y.card).factorial * (n - Z.card).factorial) := by ring
          _ = n.choose Y.card * Y.card.factorial * (n - Y.card).factorial := by rw [h2]
          _ = n.factorial := h1
      have hmul_R : ((n.choose Y.card : ℝ) * ((n - Y.card).choose (Z.card - Y.card) : ℝ)) *
          ((Y.card.factorial * (Z.card - Y.card).factorial * (n - Z.card).factorial : ℕ) : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast hmul_nat
      have hd_pos : (n.choose Y.card : ℝ) * ((n - Y.card).choose (Z.card - Y.card) : ℝ) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hYle)))
          (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hdiff_le)))
      rw [div_eq_div_iff (ne_of_gt hfac_pos) hd_pos]
      linarith
    rw [Finset.sum_congr rfl hlhs_div, Finset.sum_congr rfl hrhs_div] at hdiv
    exact hdiv
  -- Bound the pairsQ sum using middle-band binomial bound and above-degree bound L
  have hpairs_le :
      ∑ p ∈ pairsQ,
        (1 : ℝ) / ((n.choose p.1.card : ℝ) * ((n - p.1.card).choose (p.2.card - p.1.card) : ℝ)) ≤
      (4 * (L : ℝ) / (n : ℝ)) * ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) := by
    have hterm : ∀ p ∈ pairsQ,
        (1 : ℝ) / ((n.choose p.1.card : ℝ) * ((n - p.1.card).choose (p.2.card - p.1.card) : ℝ)) ≤
        (4 / (n : ℝ)) * ((1 : ℝ) / (n.choose p.1.card : ℝ)) := by
      intro ⟨Y, Z⟩ hp
      have hY : Y ∈ Q := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hZ : Z ∈ Q := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hYZ : Y ⊂ Z := (Finset.mem_filter.mp hp).2
      have hYmid := hmid Y hY
      have hZmid := hmid Z hZ
      have hYltZ : Y.card < Z.card := Finset.card_lt_card hYZ
      have hZlt_n : Z.card < n := by omega
      have hchoose_ge : n - Y.card ≤ (n - Y.card).choose (Z.card - Y.card) :=
        le_choose_of_pos_lt (by omega) (by omega)
      have h4_le : (n : ℝ) ≤ 4 * ((n - Y.card).choose (Z.card - Y.card) : ℝ) := by
        have : n ≤ 4 * (n - Y.card) := by omega
        exact_mod_cast le_trans this (Nat.mul_le_mul_left 4 hchoose_ge)
      have hch_pos : (0 : ℝ) < ((n - Y.card).choose (Z.card - Y.card) : ℝ) := by
        exact_mod_cast (show 0 < (n - Y.card).choose (Z.card - Y.card) by omega)
      have hinv : (1 : ℝ) / ((n - Y.card).choose (Z.card - Y.card) : ℝ) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ hch_pos hn_pos]
        linarith
      have hY_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (n.choose Y.card : ℝ) := by positivity
      calc (1 : ℝ) / ((n.choose Y.card : ℝ) * ((n - Y.card).choose (Z.card - Y.card) : ℝ))
          = ((1 : ℝ) / ((n - Y.card).choose (Z.card - Y.card) : ℝ)) *
            ((1 : ℝ) / (n.choose Y.card : ℝ)) := by ring
        _ ≤ (4 / (n : ℝ)) * ((1 : ℝ) / (n.choose Y.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv hY_nonneg
    calc ∑ p ∈ pairsQ,
          (1 : ℝ) / ((n.choose p.1.card : ℝ) * ((n - p.1.card).choose (p.2.card - p.1.card) : ℝ))
        ≤ ∑ p ∈ pairsQ, (4 / (n : ℝ)) * ((1 : ℝ) / (n.choose p.1.card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (4 / (n : ℝ)) * ∑ p ∈ pairsQ, (1 : ℝ) / (n.choose p.1.card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (4 / (n : ℝ)) * ∑ Y ∈ Q, ((above Q Y).card : ℝ) * ((1 : ℝ) / (n.choose Y.card : ℝ)) := by
          congr 1
          rw [show pairsQ = (Q ×ˢ Q).filter fun p => p.1 ⊂ p.2 from rfl,
            Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [← Finset.sum_filter]
          change ∑ _Z ∈ above Q Y, (1 : ℝ) / (n.choose Y.card : ℝ) = _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 / (n : ℝ)) * ∑ Y ∈ Q, (L : ℝ) * ((1 : ℝ) / (n.choose Y.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y hY => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg Y hY) (by positivity)
      _ = (4 * (L : ℝ) / (n : ℝ)) * ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) := by
          rw [← Finset.mul_sum]; ring
  -- Combine with Lubell lower bound: Q.card / choose(n, n/2) ≤ ∑ 1 / choose(n, |Y|)
  have hlubell_ge : (Q.card : ℝ) / (n.choose (n / 2) : ℝ) ≤
      ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) := by
    calc (Q.card : ℝ) / (n.choose (n / 2) : ℝ)
        = ∑ _Y ∈ Q, (1 : ℝ) / (n.choose (n / 2) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) := by
          refine Finset.sum_le_sum fun Y _ => ?_
          have hYle : Y.card ≤ n := by simpa using Y.card_le_univ
          have hpos : (0 : ℝ) < (n.choose Y.card : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos hYle)
          have hmid_le : (n.choose Y.card : ℝ) ≤ (n.choose (n / 2) : ℝ) :=
            by exact_mod_cast Nat.choose_le_middle Y.card n
          exact one_div_le_one_div_of_le hpos hmid_le
  have hcoef_nonneg : 0 ≤ 1 - (4 * (L : ℝ)) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast le_of_lt hn
  calc (1 - (4 * (L : ℝ)) / (n : ℝ)) * ((Q.card : ℝ) / (n.choose (n / 2) : ℝ))
      ≤ (1 - (4 * (L : ℝ)) / (n : ℝ)) * ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) :=
        mul_le_mul_of_nonneg_left hlubell_ge hcoef_nonneg
    _ = (∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ)) -
          (4 * (L : ℝ) / (n : ℝ)) * ∑ Y ∈ Q, (1 : ℝ) / (n.choose Y.card : ℝ) := by ring
    _ ≤ 1 := by linarith

/-! ### Section 3: Binomial Tail Bound and Upper Bound Theorem -/

lemma card_low_tail_pow4 {n : ℕ} :
    ((Finset.univ.filter fun A : Finset (Fin n) => 4 * A.card ≤ n).card : ℝ) ^ 4 ≤
      (81 / 8 : ℝ) ^ n := by
  set S := (Finset.univ.filter fun A : Finset (Fin n) => 4 * A.card ≤ n)
  have h1 : (S.card : ℝ) * ((1 / 2 : ℝ) ^ (n / 4)) ≤ (3 / 2 : ℝ) ^ n := by
    have hsum_le : (S.card : ℝ) * ((1 / 2 : ℝ) ^ (n / 4)) ≤
        ∑ A : Finset (Fin n), (1 / 2 : ℝ) ^ A.card := by
      calc (S.card : ℝ) * ((1 / 2 : ℝ) ^ (n / 4))
          = ∑ _A ∈ S, (1 / 2 : ℝ) ^ (n / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ S, (1 / 2 : ℝ) ^ A.card := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hle : A.card ≤ n / 4 := by
              have := (Finset.mem_filter.mp hA).2
              omega
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        _ ≤ ∑ A : Finset (Fin n), (1 / 2 : ℝ) ^ A.card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hbinom : ∑ A : Finset (Fin n), (1 / 2 : ℝ) ^ A.card = (3 / 2 : ℝ) ^ n := by
      have hprod : (∑ A : Finset (Fin n), (1 / 2 : ℝ) ^ A.card) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hfib : (Finset.univ : Finset (Finset (Fin n))) =
            (Finset.range (n + 1)).biUnion fun k =>
              Finset.univ.filter fun A : Finset (Fin n) => A.card = k := by
          ext A
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            true_and, true_iff]
          exact ⟨A.card, Nat.lt_succ_of_le (by simpa using A.card_le_univ), rfl⟩
        conv_lhs => rw [hfib]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hconst : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
              (1 / 2 : ℝ) ^ A.card =
              ((Finset.univ.filter fun A : Finset (Fin n) => A.card = k).card : ℝ) *
                (1 / 2 : ℝ) ^ k := by
            trans ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k), (1 / 2 : ℝ) ^ k
            · refine Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
            · rw [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          congr 1
          have hpow : (Finset.univ.filter fun A : Finset (Fin n) => A.card = k) =
              Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
            ext A; simp [Finset.mem_powersetCard]
          rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        · intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro A h1 h2
          exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hprod]
      have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [h32, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_comm]
    exact hsum_le.trans_eq hbinom
  have hS_le : (S.card : ℝ) ≤ (2 : ℝ) ^ (n / 4) * (3 / 2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n / 4) := by positivity
    calc (S.card : ℝ)
        = (S.card : ℝ) * ((1 / 2 : ℝ) ^ (n / 4)) * (2 : ℝ) ^ (n / 4) := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ (n / 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (n / 4) * (3 / 2 : ℝ) ^ n := by ring
  have hpow4 : (S.card : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (n / 4) * (3 / 2 : ℝ) ^ n) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS_le 4
  have hrhs : ((2 : ℝ) ^ (n / 4) * (3 / 2 : ℝ) ^ n) ^ 4 ≤ (81 / 8 : ℝ) ^ n := by
    have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    calc ((2 : ℝ) ^ (n / 4) * (3 / 2 : ℝ) ^ n) ^ 4
        = (2 : ℝ) ^ (4 * (n / 4)) * ((3 / 2 : ℝ) ^ 4) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm (n / 4) 4, ← pow_mul, mul_comm n 4, pow_mul (3 / 2 : ℝ) 4 n]
      _ ≤ (2 : ℝ) ^ n * ((3 / 2 : ℝ) ^ 4) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) h4
      _ = (81 / 8 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
  exact hpow4.trans hrhs

lemma card_extreme_le_two_low {n : ℕ} :
    (Finset.univ.filter fun A : Finset (Fin n) => ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card ≤
      2 * (Finset.univ.filter fun A : Finset (Fin n) => 4 * A.card ≤ n).card := by
  set S_lo := Finset.univ.filter fun A : Finset (Fin n) => 4 * A.card ≤ n
  set S_hi := Finset.univ.filter fun A : Finset (Fin n) => 3 * n ≤ 4 * A.card
  have hsub : (Finset.univ.filter fun A : Finset (Fin n) => ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)) ⊆
      S_lo ∪ S_hi := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_lo, S_hi] at hA ⊢
    omega
  have hhi_eq : S_hi.card = S_lo.card := by
    refine Finset.card_bij (fun A _ => Aᶜ) ?_ ?_ ?_
    · intro A hA
      simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      have hc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hle : A.card ≤ n := by simpa using A.card_le_univ
      omega
    · intro A1 _ A2 _ h; exact compl_injective h
    · intro A hA
      refine ⟨Aᶜ, ?_, compl_compl A⟩
      simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      have hc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hle : A.card ≤ n := by simpa using A.card_le_univ
      omega
  calc (Finset.univ.filter fun A : Finset (Fin n) => ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card
      ≤ (S_lo ∪ S_hi).card := Finset.card_le_card hsub
    _ ≤ S_lo.card + S_hi.card := Finset.card_union_le S_lo S_hi
    _ = 2 * S_lo.card := by rw [hhi_eq]; omega

lemma tendsto_tail_ratio_zero :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter fun A : Finset (Fin n) =>
        ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card : ℝ) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      (((Finset.univ.filter fun A : Finset (Fin n) =>
        ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card : ℝ) / (n.choose (n / 2) : ℝ)) ^ 4 ≤
      16 * ((n + 1 : ℝ) ^ 4) * (81 / 128 : ℝ) ^ n := by
    intro n
    set E := Finset.univ.filter fun A : Finset (Fin n) => ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)
    set S := Finset.univ.filter fun A : Finset (Fin n) => 4 * A.card ≤ n
    have hE_le : (E.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast card_extreme_le_two_low (n := n)
    have hE4 : (E.card : ℝ) ^ 4 ≤ 16 * (81 / 8 : ℝ) ^ n := by
      calc (E.card : ℝ) ^ 4
          ≤ (2 * (S.card : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hE_le 4
        _ = 16 * (S.card : ℝ) ^ 4 := by ring
        _ ≤ 16 * (81 / 8 : ℝ) ^ n := mul_le_mul_of_nonneg_left card_low_tail_pow4 (by norm_num)
    have hmid_lb : (2 : ℝ) ^ n ≤ (n + 1 : ℝ) * (n.choose (n / 2) : ℝ) := by
      have hsum2 : (2 : ℕ) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j :=
        (Nat.sum_range_choose n).symm
      have hle_nat : (2 : ℕ) ^ n ≤ (n + 1) * n.choose (n / 2) := by
        rw [hsum2]
        calc ∑ j ∈ Finset.range (n + 1), n.choose j
            ≤ ∑ _j ∈ Finset.range (n + 1), n.choose (n / 2) :=
              Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
          _ = (n + 1) * n.choose (n / 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact_mod_cast hle_nat
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hch4_lb : (16 : ℝ) ^ n ≤ ((n + 1 : ℝ) ^ 4) * (n.choose (n / 2) : ℝ) ^ 4 := by
      calc (16 : ℝ) ^ n
          = ((2 : ℝ) ^ n) ^ 4 := by rw [← pow_mul, mul_comm n 4, pow_mul]; norm_num
        _ ≤ ((n + 1 : ℝ) * (n.choose (n / 2) : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hmid_lb 4
        _ = ((n + 1 : ℝ) ^ 4) * (n.choose (n / 2) : ℝ) ^ 4 := mul_pow _ _ 4
    rw [div_pow, div_le_iff₀ (pow_pos hch_pos 4)]
    calc (E.card : ℝ) ^ 4
        ≤ 16 * (81 / 8 : ℝ) ^ n := hE4
      _ = 16 * (81 / 128 : ℝ) ^ n * (16 : ℝ) ^ n := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 16 * (81 / 128 : ℝ) ^ n * (((n + 1 : ℝ) ^ 4) * (n.choose (n / 2) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hch4_lb (by positivity)
      _ = 16 * ((n + 1 : ℝ) ^ 4) * (81 / 128 : ℝ) ^ n * (n.choose (n / 2) : ℝ) ^ 4 := by ring
  -- Show 16 * (n + 1)^4 * (81 / 128)^n → 0
  have hrhs_tend : Tendsto (fun n : ℕ => 16 * ((n + 1 : ℝ) ^ 4) * (81 / 128 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ 4) * (81 / 128 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num) (by norm_num)
    have hshift : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 4) * (81 / 128 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      hpow.comp (tendsto_add_atTop_nat 1)
    have hscale : Tendsto (fun n : ℕ =>
        (16 * (128 / 81 : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ 4) * (81 / 128 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      simpa using hshift.const_mul (16 * (128 / 81 : ℝ))
    refine hscale.congr fun n => ?_
    push_cast
    rw [pow_succ]
    ring
  rw [Metric.tendsto_atTop] at hrhs_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hrhs_tend (ε ^ 4) (pow_pos hε 4)
  refine ⟨N, fun n hn => ?_⟩
  have hnn : 0 ≤ ((Finset.univ.filter fun A : Finset (Fin n) =>
      ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card : ℝ) / (n.choose (n / 2) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have h4 : (((Finset.univ.filter fun A : Finset (Fin n) =>
      ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)).card : ℝ) / (n.choose (n / 2) : ℝ)) ^ 4 < ε ^ 4 :=
    lt_of_le_of_lt (hbound n) h1
  exact (pow_lt_pow_iff_left₀ hnn (le_of_lt hε) (by norm_num : 4 ≠ 0)).mp h4

/-- Upper bound on above-degree in expandFam P. -/
lemma expandFam_above_le {n a b : ℕ} (P : Family n)
    (ha : ∀ x ∈ P, (below P x).card ≤ a)
    (hb : ∀ x ∈ P, (above P x).card ≤ b) :
    ∀ Y ∈ expandFam P, (above (expandFam P) Y).card ≤ b * (1 + a * a) := by
  intro Y hY
  -- Every Y ∈ expandFam P has a witness A0 ∈ P with A0 ⊆ Y
  have hexA0 : ∃ A0 ∈ P, A0 ⊆ Y := by
    simp only [expandFam, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hY
    rcases hY with hYP | ⟨⟨x, A, B⟩, ⟨⟨_, hAP, _⟩, hAx, hxB⟩, rfl⟩
    · exact ⟨Y, hYP, subset_rfl⟩
    · exact ⟨A, hAP, (relComp_props hAx hxB).1.1⟩
  obtain ⟨A0, hA0P, hA0Y⟩ := hexA0
  -- Split above (expandFam P) Y into elements in P and elements in expandFam P \ P
  set S1 := (above (expandFam P) Y).filter fun Z => Z ∈ P
  set S2 := (above (expandFam P) Y).filter fun Z => Z ∉ P
  have hsplit : (above (expandFam P) Y).card = S1.card + S2.card := by
    simpa [S1, S2] using (Finset.card_filter_add_card_filter_not (s := above (expandFam P) Y)
      (p := fun Z => Z ∈ P)).symm
  have hS1 : S1.card ≤ b := by
    have hsub : S1 ⊆ above P A0 := by
      intro Z hZ
      simp only [S1, above, Finset.mem_filter] at hZ ⊢
      exact ⟨hZ.2, lt_of_le_of_lt hA0Y hZ.1.2⟩
    exact (Finset.card_le_card hsub).trans (hb A0 hA0P)
  have hS2 : S2.card ≤ b * (a * a) := by
    -- Every Z ∈ S2 is relComp x A B for some B ∈ above P A0 and A, x ∈ below P B
    set W := (above P A0).biUnion fun B =>
      ((below P B ×ˢ below P B).image fun ax => relComp ax.2 ax.1 B)
    have hsub : S2 ⊆ W := by
      intro Z hZ
      simp only [S2, above, Finset.mem_filter] at hZ
      rcases hZ with ⟨⟨hZexp, hYZ⟩, hZnP⟩
      simp only [expandFam, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product] at hZexp
      rcases hZexp with hZP | ⟨⟨x, A, B⟩, ⟨⟨hxP, hAP, hBP⟩, hAx, hxB⟩, rfl⟩
      · exact (hZnP hZP).elim
      · have hZB : relComp x A B ⊂ B := (relComp_props hAx hxB).2.1
        have hA0B : A0 ⊂ B := lt_of_le_of_lt hA0Y (hYZ.trans hZB)
        simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, above, below,
          Finset.mem_filter]
        exact ⟨B, ⟨hBP, hA0B⟩, (A, x), ⟨⟨hAP, hAx.trans hxB⟩, ⟨hxP, hxB⟩⟩, rfl⟩
    calc S2.card
        ≤ W.card := Finset.card_le_card hsub
      _ ≤ ∑ B ∈ above P A0, ((below P B ×ˢ below P B).image fun ax => relComp ax.2 ax.1 B).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ B ∈ above P A0, (a * a) := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBP : B ∈ P := (Finset.mem_filter.mp hB).1
          calc ((below P B ×ˢ below P B).image fun ax => relComp ax.2 ax.1 B).card
              ≤ (below P B ×ˢ below P B).card := Finset.card_image_le
            _ = (below P B).card * (below P B).card := Finset.card_product _ _
            _ ≤ a * a := Nat.mul_le_mul (ha B hBP) (ha B hBP)
      _ = (above P A0).card * (a * a) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ b * (a * a) := Nat.mul_le_mul_right _ (hb A0 hA0P)
  rw [hsplit, mul_add, mul_one]
  exact Nat.add_le_add hS1 hS2

/-- Asymptotic upper bound on extremalCount n k l s / choose(n, n/2). -/
lemma upper_bound_eventually {k l s : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : 0 < s) (hsk : s ≤ k - 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (extremalCount n k l s : ℝ) / (n.choose (n / 2) : ℝ) ≤
        ((k - 1).choose s : ℝ) * ((l - 1 : ℕ) : ℝ) / ((k + l - 2 : ℕ) : ℝ) + ε := by
  set a : ℕ := k - 1
  set b : ℕ := l - 1
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab_eq : k + l - 2 = a + b := by omega
  set cstar : ℝ := (a.choose s : ℝ) * (b : ℝ) / ((a + b : ℕ) : ℝ)
  set L : ℕ := b * (1 + a * a)
  have hcstar_nonneg : 0 ≤ cstar := by positivity
  -- Choose N1 so tail ratio * (a.choose s * (b + 1)) < ε / 2
  have htail := tendsto_tail_ratio_zero
  rw [Metric.tendsto_atTop] at htail
  set M : ℝ := ((a.choose s * (b + 1) : ℕ) : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := htail (ε / (2 * M)) (by positivity)
  -- Choose N2 so for n ≥ N2, 4 * L < n and cstar / (1 - 4 * L / n) ≤ cstar + ε / 2
  obtain ⟨N2, hN2⟩ := exists_nat_gt (max ((8 * L : ℝ)) (16 * (L : ℝ) * (cstar + 1) / ε))
  rw [Filter.eventually_atTop]
  refine ⟨max N1 (max N2 1), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have h4L_lt : 4 * L < n := by
    have h1 : (8 * L : ℝ) < (N2 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN2
    have h2 : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h3 : (4 * L : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3
  -- Bound wedgeCount F s for every avoiding F
  have hF_bound : ∀ F : Family n, Avoids F k l →
      (wedgeCount F s : ℝ) / (n.choose (n / 2) : ℝ) ≤ cstar + ε := by
    intro F hF
    set P := F.filter fun A => n < 4 * A.card ∧ 4 * A.card < 3 * n
    set E := Finset.univ.filter fun A : Finset (Fin n) => ¬ (n < 4 * A.card ∧ 4 * A.card < 3 * n)
    have hFP_sub : F \ P ⊆ E := by
      intro A hA
      simp only [Finset.mem_sdiff, P, E, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact fun h => hA.2 ⟨hA.1, h⟩
    have haF : ∀ A ∈ F, (below F A).card ≤ a := fun A hA => by have := (hF A hA).1; omega
    have hbF : ∀ A ∈ F, (above F A).card ≤ b := fun A hA => by have := (hF A hA).2; omega
    have haP : ∀ A ∈ P, (below P A).card ≤ a := fun A hA => by
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ F))).trans (haF A hAF)
    have hbP : ∀ A ∈ P, (above P A).card ≤ b := fun A hA => by
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ F))).trans (hbF A hAF)
    -- wedgeCount F s ≤ wedgeCount P s + a.choose s * (b + 1) * (F \ P).card
    have hdrop : wedgeCount F s ≤ wedgeCount P s + a.choose s * (b + 1) * E.card := by
      set bad := (F \ P) ∪ ((F \ P).biUnion fun B => above F B)
      have hbad_card : bad.card ≤ (b + 1) * E.card := by
        calc bad.card
            ≤ (F \ P).card + ((F \ P).biUnion fun B => above F B).card := Finset.card_union_le _ _
          _ ≤ (F \ P).card + ∑ B ∈ F \ P, (above F B).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ (F \ P).card + ∑ _B ∈ F \ P, b :=
              Nat.add_le_add_left (Finset.sum_le_sum fun B hB => hbF B (Finset.mem_sdiff.mp hB).1) _
          _ = (F \ P).card + (F \ P).card * b := by rw [Finset.sum_const, smul_eq_mul]
          _ = (b + 1) * (F \ P).card := by ring
          _ ≤ (b + 1) * E.card := Nat.mul_le_mul_left _ (Finset.card_le_card hFP_sub)
      have hFsplit : wedgeCount F s =
          (∑ A ∈ F.filter (fun A => A ∈ bad), ((below F A).card).choose s) +
          (∑ A ∈ F.filter (fun A => A ∉ bad), ((below F A).card).choose s) := by
        unfold wedgeCount
        exact (Finset.sum_filter_add_sum_filter_not F (fun A => A ∈ bad) _).symm
      rw [hFsplit, add_comm]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ A ∈ F.filter (fun A => A ∉ bad), ((below F A).card).choose s
            = ∑ A ∈ F.filter (fun A => A ∉ bad), ((below P A).card).choose s := by
              refine Finset.sum_congr rfl fun A hA => ?_
              have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
              have hnbad : A ∉ bad := (Finset.mem_filter.mp hA).2
              congr 2
              ext B
              simp only [below, Finset.mem_filter]
              constructor
              · rintro ⟨hBF, hBA⟩
                refine ⟨?_, hBA⟩
                by_contra hBnP
                apply hnbad
                refine Finset.mem_union_right _ ?_
                exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBF, hBnP⟩,
                  Finset.mem_filter.mpr ⟨hAF, hBA⟩⟩
              · rintro ⟨hBP, hBA⟩
                exact ⟨(Finset.mem_filter.mp hBP).1, hBA⟩
          _ ≤ ∑ A ∈ P, ((below P A).card).choose s := by
              refine Finset.sum_le_sum_of_subset fun A hA => ?_
              have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
              have hnbad : A ∉ bad := (Finset.mem_filter.mp hA).2
              by_contra hAnP
              exact hnbad (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hAF, hAnP⟩))
      · calc ∑ A ∈ F.filter (fun A => A ∈ bad), ((below F A).card).choose s
            ≤ ∑ _A ∈ F.filter (fun A => A ∈ bad), a.choose s :=
              Finset.sum_le_sum fun A hA => Nat.choose_le_choose s (haF A (Finset.mem_filter.mp hA).1)
          _ = (F.filter (fun A => A ∈ bad)).card * a.choose s := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ bad.card * a.choose s :=
              Nat.mul_le_mul_right _ (Finset.card_le_card fun A hA => (Finset.mem_filter.mp hA).2)
          _ ≤ ((b + 1) * E.card) * a.choose s := Nat.mul_le_mul_right _ hbad_card
          _ = a.choose s * (b + 1) * E.card := by ring
    -- Bound wedgeCount P s using choose_mul_le and master_comb_ineq
    have hP_wedge : a * wedgeCount P s ≤ a.choose s * ∑ A ∈ P, (below P A).card := by
      unfold wedgeCount
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      rw [mul_comm (a.choose s)]
      exact choose_mul_le hs (haP A hA)
    have hP_master := master_comb_ineq P haP hbP
    have hP_exp : (a + b) * wedgeCount P s ≤ a.choose s * b * (expandFam P).card := by
      have hmul : a * ((a + b) * wedgeCount P s) ≤ a * (a.choose s * b * (expandFam P).card) := by
        calc a * ((a + b) * wedgeCount P s)
            = (a + b) * (a * wedgeCount P s) := by ring
          _ ≤ (a + b) * (a.choose s * ∑ A ∈ P, (below P A).card) :=
              Nat.mul_le_mul_left _ hP_wedge
          _ = a.choose s * ((a + b) * ∑ A ∈ P, (below P A).card) := by ring
          _ ≤ a.choose s * (a * b * (expandFam P).card) := Nat.mul_le_mul_left _ hP_master
          _ = a * (a.choose s * b * (expandFam P).card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    -- Every Y ∈ expandFam P is in the middle band and has above-degree ≤ L
    have hexp_mid : ∀ Y ∈ expandFam P, n < 4 * Y.card ∧ 4 * Y.card < 3 * n := by
      intro Y hY
      simp only [expandFam, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product] at hY
      rcases hY with hYP | ⟨⟨x, A, B⟩, ⟨⟨_, hAP, hBP⟩, hAx, hxB⟩, rfl⟩
      · exact (Finset.mem_filter.mp hYP).2
      · have hAmid := (Finset.mem_filter.mp hAP).2
        have hBmid := (Finset.mem_filter.mp hBP).2
        have hAY := Finset.card_lt_card (relComp_props hAx hxB).1
        have hYB := Finset.card_lt_card (relComp_props hAx hxB).2.1
        omega
    have hbl := bonferroni_lubell (expandFam P) hexp_mid (expandFam_above_le P haP hbP) h4L_lt
    -- Convert to final real bound
    have h1_sub_pos : 0 < 1 - (4 * (L : ℝ)) / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast h4L_lt
    have h1_sub_ge : (1 / 2 : ℝ) ≤ 1 - (4 * (L : ℝ)) / (n : ℝ) := by
      have h8L : (8 * (L : ℝ)) < (n : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN2) (by exact_mod_cast hn2)
      have : (4 * (L : ℝ)) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    have hexp_ratio : ((expandFam P).card : ℝ) / (n.choose (n / 2) : ℝ) ≤
        1 / (1 - (4 * (L : ℝ)) / (n : ℝ)) := by
      rw [le_div_iff₀ h1_sub_pos, mul_comm]; exact hbl
    have hP_ratio : (wedgeCount P s : ℝ) / (n.choose (n / 2) : ℝ) ≤ cstar + ε / 2 := by
      have hP_R : ((a + b : ℕ) : ℝ) * (wedgeCount P s : ℝ) ≤
          (a.choose s : ℝ) * (b : ℝ) * ((expandFam P).card : ℝ) := by
        exact_mod_cast hP_exp
      have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hP_le1 : (wedgeCount P s : ℝ) / (n.choose (n / 2) : ℝ) ≤
          cstar * (((expandFam P).card : ℝ) / (n.choose (n / 2) : ℝ)) := by
        simp only [cstar]
        rw [div_mul_div_comm, div_le_div_iff₀ hch_pos (mul_pos hab_pos hch_pos)]
        nlinarith
      have hP_le2 : cstar * (1 / (1 - (4 * (L : ℝ)) / (n : ℝ))) ≤ cstar + ε / 2 := by
        have hgap : cstar * (1 / (1 - (4 * (L : ℝ)) / (n : ℝ))) - cstar =
            cstar * ((4 * (L : ℝ)) / (n : ℝ)) / (1 - (4 * (L : ℝ)) / (n : ℝ)) := by
          have hne : 1 - (4 * (L : ℝ)) / (n : ℝ) ≠ 0 := ne_of_gt h1_sub_pos
          rw [mul_one_div, sub_eq_iff_eq_add, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]
          ring
        rw [← sub_le_iff_le_add', hgap, div_le_iff₀ h1_sub_pos]
        have hN2_bound : 16 * (L : ℝ) * (cstar + 1) / ε < (n : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN2) (by exact_mod_cast hn2)
        have hmul : 16 * (L : ℝ) * (cstar + 1) < ε * (n : ℝ) := by
          have := (div_lt_iff₀ hε).mp hN2_bound; linarith
        have h4 : cstar * ((4 * (L : ℝ)) / (n : ℝ)) ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          nlinarith
        nlinarith
      exact hP_le1.trans ((mul_le_mul_of_nonneg_left hexp_ratio hcstar_nonneg).trans hP_le2)
    have hE_ratio : ((a.choose s * (b + 1) : ℕ) : ℝ) * ((E.card : ℝ) / (n.choose (n / 2) : ℝ)) ≤
        ε / 2 := by
      have h1 := hN1 n hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hM_le : ((a.choose s * (b + 1) : ℕ) : ℝ) ≤ M := by simp [M]
      calc ((a.choose s * (b + 1) : ℕ) : ℝ) * ((E.card : ℝ) / (n.choose (n / 2) : ℝ))
          ≤ M * (ε / (2 * M)) := mul_le_mul hM_le (le_of_lt h1) (by positivity) (le_of_lt hM_pos)
        _ = ε / 2 := by field_simp [ne_of_gt hM_pos]
    have hdropR : (wedgeCount F s : ℝ) / (n.choose (n / 2) : ℝ) ≤
        (wedgeCount P s : ℝ) / (n.choose (n / 2) : ℝ) +
        ((a.choose s * (b + 1) : ℕ) : ℝ) * ((E.card : ℝ) / (n.choose (n / 2) : ℝ)) := by
      have hd : (wedgeCount F s : ℝ) ≤
          (wedgeCount P s : ℝ) + ((a.choose s * (b + 1) : ℕ) : ℝ) * (E.card : ℝ) := by
        exact_mod_cast hdrop
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hd (le_of_lt hch_pos)
    linarith
  -- Transfer bound from every avoiding F to extremalCount = sSup
  set S_vals : Set ℕ := {v : ℕ | ∃ F : Family n, Avoids F k l ∧ wedgeCount F s = v}
  have hS_ne : S_vals.Nonempty := ⟨0, ∅, fun A hA => (Finset.notMem_empty A hA).elim, by simp [wedgeCount]⟩
  have hS_fin : S_vals.Finite := by
    refine Set.Finite.subset (Set.Finite.image (fun F : Family n => wedgeCount F s) Set.finite_univ) ?_
    rintro v ⟨F, _, rfl⟩
    exact ⟨F, Set.mem_univ _, rfl⟩
  have hmem_sup : extremalCount n k l s ∈ S_vals := Nat.sSup_mem hS_ne hS_fin.bddAbove
  rcases hmem_sup with ⟨F_max, hF_max, hF_eq⟩
  have hmax_bound := hF_bound F_max hF_max
  rw [hab_eq, ← hF_eq]
  exact hmax_bound

/-! ### Section 4: Binomial Ratio Limits and Block-Recursion Lower Bound -/

lemma mul_choose_pred {m t : ℕ} (ht : t < m) :
    m * (m - 1).choose t = (m - t) * m.choose t := by
  have h1 : (m - 1).choose t * t.factorial * (m - 1 - t).factorial = (m - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : m.choose t * t.factorial * (m - t).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac1 : m * (m - 1).factorial = m.factorial := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.factorial_succ]
  have hfac2 : (m - t) * (m - 1 - t).factorial = (m - t).factorial := by
    have heq : m - t = (m - 1 - t) + 1 := by omega
    conv_rhs => rw [heq, Nat.factorial_succ, ← heq]
  have hpos : 0 < t.factorial * (m - 1 - t).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hbig : m * (m - 1).choose t * (t.factorial * (m - 1 - t).factorial) =
      (m - t) * m.choose t * (t.factorial * (m - 1 - t).factorial) := by
    calc m * (m - 1).choose t * (t.factorial * (m - 1 - t).factorial)
        = m * ((m - 1).choose t * t.factorial * (m - 1 - t).factorial) := by ring
      _ = m * (m - 1).factorial := by rw [h1]
      _ = m.factorial := hfac1
      _ = m.choose t * t.factorial * (m - t).factorial := h2.symm
      _ = m.choose t * t.factorial * ((m - t) * (m - 1 - t).factorial) := by rw [hfac2]
      _ = (m - t) * m.choose t * (t.factorial * (m - 1 - t).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hbig

lemma tendsto_div_linear_half (c : ℕ) (d : ℤ) :
    Tendsto (fun n : ℕ =>
      (((n - c) - ((n / 2 : ℤ) + d).toNat : ℕ) : ℝ) / ((n - c : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * (c : ℝ) + 4 * |d| + 10) ((2 * (c : ℝ) + 2 * |d| + 4) / ε))
  refine ⟨N, fun n hn => ?_⟩
  have hn_big : 4 * (c : ℝ) + 4 * |d| + 10 < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) (by exact_mod_cast hn)
  have hε_big : (2 * (c : ℝ) + 2 * |d| + 4) / ε < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) (by exact_mod_cast hn)
  have hd_nn : (0 : ℝ) ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg d
  have hnc_pos : 0 < n - c := by
    have : (c : ℝ) < (n : ℝ) := by linarith
    have : c < n := by exact_mod_cast this
    omega
  have hhalf_ge : (0 : ℤ) ≤ (n / 2 : ℤ) + d := by
    have h1 : (2 * |d| : ℝ) < (n : ℝ) := by linarith [abs_nonneg (d : ℝ)]
    have h2 : 2 * |d| < (n : ℤ) := by exact_mod_cast h1
    have h3 : -|d| ≤ d := neg_abs_le d
    omega
  set t : ℕ := ((n / 2 : ℤ) + d).toNat
  have ht_eq : (t : ℤ) = (n / 2 : ℤ) + d := Int.toNat_of_nonneg hhalf_ge
  have ht_lt : t < n - c := by
    have h1 : (4 * (c : ℝ) + 4 * |d| + 10 : ℝ) < (n : ℝ) := hn_big
    have h2 : 4 * (c : ℤ) + 4 * |d| + 10 < (n : ℤ) := by exact_mod_cast h1
    have h3 : d ≤ |d| := le_abs_self d
    omega
  have hncR_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) := Nat.cast_pos.mpr hnc_pos
  have hnum : (((n - c) - t : ℕ) : ℝ) / ((n - c : ℕ) : ℝ) - 1 / 2 =
      ((n : ℝ) - (c : ℝ) - 2 * (t : ℝ)) / (2 * ((n - c : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (le_of_lt ht_lt), Nat.cast_sub (by omega : c ≤ n)]
    have hne : (n : ℝ) - (c : ℝ) ≠ 0 := by
      have : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
      linarith
    field_simp [hne]
    ring
  rw [Real.dist_eq, hnum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n - c : ℕ) : ℝ))]
  have hdiff_bound : |(n : ℝ) - (c : ℝ) - 2 * (t : ℝ)| ≤ (c : ℝ) + 2 * |(d : ℝ)| + 1 := by
    have hdiv : (n : ℤ) - 2 * (n / 2 : ℤ) = (n : ℤ) % 2 := by omega
    have hmod0 : (0 : ℤ) ≤ (n : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
    have hmod1 : (n : ℤ) % 2 ≤ 1 := by omega
    have htR : (t : ℝ) = ((n / 2 : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast ht_eq
    have h2div : (n : ℝ) - 2 * ((n / 2 : ℤ) : ℝ) = ((n % 2 : ℤ) : ℝ) := by exact_mod_cast hdiv
    have h0R : (0 : ℝ) ≤ ((n % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
    have h1R : ((n % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hmod1
    have hrew : (n : ℝ) - (c : ℝ) - 2 * (t : ℝ) = (((n % 2 : ℤ) : ℝ) - (c : ℝ)) - 2 * (d : ℝ) := by
      linarith
    rw [hrew]
    have hle1 : |(((n % 2 : ℤ) : ℝ) - (c : ℝ)) - 2 * (d : ℝ)| ≤
        |((n % 2 : ℤ) : ℝ) - (c : ℝ)| + |2 * (d : ℝ)| := abs_sub _ _
    have hle2 : |((n % 2 : ℤ) : ℝ) - (c : ℝ)| ≤ (c : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hle3 : |2 * (d : ℝ)| = 2 * |(d : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hden_ge : (n : ℝ) ≤ 2 * ((n - c : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : c ≤ n)]
    linarith
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n - c : ℕ) : ℝ))]
  have hmul : (2 * (c : ℝ) + 2 * |(d : ℝ)| + 4) < ε * (n : ℝ) := by
    have h1 : (2 * (c : ℝ) + 2 * |(d : ℝ)| + 4) / ε < (n : ℝ) := by
      simpa [Int.cast_abs] using hε_big
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  nlinarith [abs_nonneg (d : ℝ)]

lemma tendsto_choose_step_up (k : ℤ) :
    Tendsto (fun n : ℕ =>
      (n.choose ((n / 2 : ℤ) + (k + 1)).toNat : ℝ) /
      (n.choose ((n / 2 : ℤ) + k).toNat : ℝ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ =>
      ((n - ((n / 2 : ℤ) + k).toNat : ℕ) : ℝ) / ((((n / 2 : ℤ) + k).toNat + 1 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have h1 := tendsto_div_linear_half 0 k
    have h2 : Tendsto (fun n : ℕ =>
        ((((n / 2 : ℤ) + k).toNat + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hadd := hsub.add hinv
      have hlim_eq : (1 : ℝ) - 1 / 2 + 0 = 1 / 2 := by norm_num
      rw [hlim_eq] at hadd
      refine hadd.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * |k| + 10)
      refine ⟨N, fun n hn => ?_⟩
      have hn_big : 4 * |k| + 10 < (n : ℤ) := by
        have : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        have : (4 * |k| + 10 : ℤ) < (N : ℤ) := by exact_mod_cast hN
        omega
      have ht_nonneg : (0 : ℤ) ≤ (n / 2 : ℤ) + k := by
        have : -|k| ≤ k := neg_abs_le k; omega
      have ht_le : ((n / 2 : ℤ) + k).toNat ≤ n := by
        have : (((n / 2 : ℤ) + k).toNat : ℤ) = (n / 2 : ℤ) + k := Int.toNat_of_nonneg ht_nonneg
        have : k ≤ |k| := le_abs_self k
        omega
      have hk_nn : 0 ≤ |k| := abs_nonneg k
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.sub_zero, Nat.cast_sub ht_le, Nat.cast_add, Nat.cast_one]
      field_simp [hn_ne]
      ring
    have hdiv := h1.div h2 (by norm_num)
    have h12 : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [h12] at hdiv
    refine hdiv.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply, Nat.sub_zero]
    field_simp [hn_ne]
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * |k| + 10)
  refine ⟨N, fun n hn => ?_⟩
  have hn_big : 4 * |k| + 10 < (n : ℤ) := by
    have : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have : (4 * |k| + 10 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    omega
  have hk1 : -|k| ≤ k := neg_abs_le k
  have hk2 : k ≤ |k| := le_abs_self k
  set t : ℕ := ((n / 2 : ℤ) + k).toNat
  have ht_eq : (t : ℤ) = (n / 2 : ℤ) + k := Int.toNat_of_nonneg (by omega)
  have ht1_eq : ((n / 2 : ℤ) + (k + 1)).toNat = t + 1 := by omega
  have ht_lt : t < n := by omega
  rw [ht1_eq]
  have hch_nat : n.choose (t + 1) * (t + 1) = n.choose t * (n - t) := by
    have := Nat.choose_succ_right_eq n t
    linarith
  have hchR : (n.choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
      (n.choose t : ℝ) * ((n - t : ℕ) : ℝ) := by exact_mod_cast hch_nat
  have hne1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  have hne2 : (n.choose t : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt ht_lt)))
  rw [div_eq_div_iff hne1 hne2]
  linarith

lemma tendsto_choose_shift_zero (d : ℤ) :
    Tendsto (fun n : ℕ =>
      (n.choose ((n / 2 : ℤ) + d).toNat : ℝ) / (n.choose (n / 2) : ℝ)) atTop (𝓝 1) := by
  induction d using Int.induction_on with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    have hpos : (n.choose (n / 2) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2)))
    have hto : ((n / 2 : ℤ) + 0).toNat = n / 2 := by omega
    rw [hto, div_self hpos]
  | succ k ih =>
    have hmul := ih.mul (tendsto_choose_step_up k)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (k : ℤ) + 10)
    refine ⟨N, fun n hn => ?_⟩
    have ht_le : ((n / 2 : ℤ) + (k : ℤ)).toNat ≤ n := by
      have h1 : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have h2 : (4 * (k : ℤ) + 10) < (N : ℤ) := by exact_mod_cast hN
      omega
    have hne : (n.choose ((n / 2 : ℤ) + (k : ℤ)).toNat : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos ht_le))
    field_simp [hne]
  | pred k ih =>
    have hdiv := ih.div (tendsto_choose_step_up (-(k : ℤ) - 1)) (by norm_num)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (k : ℤ) + 14)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h2 : (4 * (k : ℤ) + 14) < (N : ℤ) := by exact_mod_cast hN
    have ht1 : ((n / 2 : ℤ) + (-(k : ℤ) - 1)).toNat ≤ n := by omega
    have ht2 : ((n / 2 : ℤ) + (-(k : ℤ) - 1 + 1)).toNat ≤ n := by omega
    have heq : (-(k : ℤ) - 1 + 1) = -(k : ℤ) := by ring
    have hne1 : (n.choose ((n / 2 : ℤ) + (-(k : ℤ) - 1)).toNat : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos ht1))
    have hne2 : (n.choose ((n / 2 : ℤ) + (-(k : ℤ))).toNat : ℝ) ≠ 0 := by
      rw [← heq]; exact ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos ht2))
    simp only [Pi.div_apply]
    rw [heq]
    field_simp [hne1, hne2]

lemma tendsto_choose_shift (c : ℕ) (d : ℤ) :
    Tendsto (fun n : ℕ =>
      ((n - c).choose ((n / 2 : ℤ) + d).toNat : ℝ) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ c)) := by
  induction c with
  | zero =>
    simpa using tendsto_choose_shift_zero d
  | succ c ih =>
    have hmul := ih.mul (tendsto_div_linear_half c d)
    rw [pow_succ]
    refine hmul.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (c : ℤ) + 4 * |d| + 14)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h2 : (4 * (c : ℤ) + 4 * |d| + 14) < (N : ℤ) := by exact_mod_cast hN
    have hd1 : -|d| ≤ d := neg_abs_le d
    have hd2 : d ≤ |d| := le_abs_self d
    set t : ℕ := ((n / 2 : ℤ) + d).toNat
    have ht_eq : (t : ℤ) = (n / 2 : ℤ) + d := Int.toNat_of_nonneg (by omega)
    have ht_lt : t < n - c := by omega
    have hsub : n - (c + 1) = (n - c) - 1 := by omega
    have hpred := mul_choose_pred ht_lt
    have hpredR : ((n - c : ℕ) : ℝ) * (((n - c) - 1).choose t : ℝ) =
        (((n - c) - t : ℕ) : ℝ) * ((n - c).choose t : ℝ) := by exact_mod_cast hpred
    have hne_nc : ((n - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_ch : (n.choose (n / 2) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2)))
    rw [hsub]
    field_simp [hne_nc, hne_ch]
    linarith

def block (r n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => j * r ≤ i.val ∧ i.val < (j + 1) * r

lemma card_block {r n j : ℕ} (h : (j + 1) * r ≤ n) : (block r n j).card = r := by
  unfold block
  rw [card_filter_Ico_fin (Nat.mul_le_mul_right r (Nat.le_succ j)) h]
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

lemma disjoint_block {r n i j : ℕ} (h : i ≠ j) : Disjoint (block r n i) (block r n j) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : (i + 1) * r ≤ j * r := Nat.mul_le_mul_right r hlt
    omega
  · have : (j + 1) * r ≤ i * r := Nat.mul_le_mul_right r hgt
    omega

def layerU (a r n j : ℕ) : Family n :=
  Finset.univ.filter fun S : Finset (Fin n) =>
    S.card = n / 2 ∧
    (∀ i < j, (S ∩ block r n i).card ≠ a - 1 ∧ (S ∩ block r n i).card ≠ a) ∧
    (S ∩ block r n j).card = a - 1

def layerV (a r n j : ℕ) : Family n :=
  Finset.univ.filter fun T : Finset (Fin n) =>
    T.card = n / 2 + 1 ∧
    (∀ i < j, (T ∩ block r n i).card ≠ a - 1 ∧ (T ∩ block r n i).card ≠ a) ∧
    (T ∩ block r n j).card = a

def blockFam (a r J n : ℕ) : Family n :=
  ((Finset.range J).biUnion (layerU a r n)) ∪ ((Finset.range J).biUnion (layerV a r n))

lemma card_insert_inter_eq_or_succ {n : ℕ} (S B : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) :
    (insert x S ∩ B).card = (S ∩ B).card ∨ (insert x S ∩ B).card = (S ∩ B).card + 1 := by
  by_cases hxB : x ∈ B
  · right
    have heq : insert x S ∩ B = insert x (S ∩ B) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
    rw [heq, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_inter.mp h).1)]
  · left
    have heq : insert x S ∩ B = S ∩ B := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
    rw [heq]

lemma blockFam_avoids_and_wedge {a b s J n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 0 < s)
    (hn : J * (a + b - 1) ≤ n) :
    let r := a + b - 1
    Avoids (blockFam a r J n) (a + 1) (b + 1) ∧
    wedgeCount (blockFam a r J n) s = a.choose s * ∑ j ∈ Finset.range J, (layerV a r n j).card := by
  intro r
  set F := blockFam a r J n
  have hr_eq : r + 1 = a + b := by omega
  -- Helper: characterize strict containments inside F
  have hcomp_char : ∀ {S T : Finset (Fin n)}, S ∈ F → T ∈ F → S ⊂ T →
      ∃ j < J, S ∈ layerU a r n j ∧ T ∈ layerV a r n j ∧
        ∃ x ∈ block r n j, x ∉ S ∧ T = insert x S := by
    intro S T hSF hTF hST
    have hcard_lt : S.card < T.card := Finset.card_lt_card hST
    have hS_cases : (∃ i < J, S ∈ layerU a r n i) ∨ (∃ i < J, S ∈ layerV a r n i) := by
      simpa [F, blockFam, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] using hSF
    have hT_cases : (∃ j < J, T ∈ layerU a r n j) ∨ (∃ j < J, T ∈ layerV a r n j) := by
      simpa [F, blockFam, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] using hTF
    have hSU : ∃ i < J, S ∈ layerU a r n i := by
      rcases hS_cases with h | ⟨i, _, hiV⟩
      · exact h
      · have hSc : S.card = n / 2 + 1 := (Finset.mem_filter.mp hiV).2.1
        rcases hT_cases with ⟨j, _, hjU⟩ | ⟨j, _, hjV⟩
        · have hTc : T.card = n / 2 := (Finset.mem_filter.mp hjU).2.1; omega
        · have hTc : T.card = n / 2 + 1 := (Finset.mem_filter.mp hjV).2.1; omega
    have hTV : ∃ j < J, T ∈ layerV a r n j := by
      rcases hT_cases with ⟨j, _, hjU⟩ | h
      · have hTc : T.card = n / 2 := (Finset.mem_filter.mp hjU).2.1
        rcases hSU with ⟨i, _, hiU⟩
        have hSc : S.card = n / 2 := (Finset.mem_filter.mp hiU).2.1
        omega
      · exact h
    rcases hSU with ⟨i, hiJ, hiU⟩
    rcases hTV with ⟨j, hjJ, hjV⟩
    have hSc : S.card = n / 2 := (Finset.mem_filter.mp hiU).2.1
    have hTc : T.card = n / 2 + 1 := (Finset.mem_filter.mp hjV).2.1
    have hsdiff_card : (T \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST.1]; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hxT : x ∈ T := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
    have hTins : T = insert x S := by
      ext y
      by_cases hy : y ∈ S
      · simp [hy, hST.1 hy]
      · constructor
        · intro hyT
          have : y ∈ ({x} : Finset (Fin n)) := hx_eq ▸ Finset.mem_sdiff.mpr ⟨hyT, hy⟩
          simp [Finset.mem_singleton.mp this]
        · intro hyins
          rcases Finset.mem_insert.mp hyins with rfl | hyS
          · exact hxT
          · exact (hy hyS).elim
    -- Show i = j
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        have hSi : (S ∩ block r n i).card = a - 1 := (Finset.mem_filter.mp hiU).2.2.2
        have hTi_bad := (Finset.mem_filter.mp hjV).2.2.1 i hlt
        have hstep := card_insert_inter_eq_or_succ S (block r n i) x hxS
        rw [← hTins, hSi] at hstep
        rcases hstep with h1 | h2
        · exact hTi_bad.1 h1
        · exact hTi_bad.2 (by omega)
      · exact heq
      · exfalso
        have hTj : (T ∩ block r n j).card = a := (Finset.mem_filter.mp hjV).2.2.2
        have hSj_bad := (Finset.mem_filter.mp hiU).2.2.1 j hgt
        have hstep := card_insert_inter_eq_or_succ S (block r n j) x hxS
        rw [← hTins, hTj] at hstep
        rcases hstep with h1 | h2
        · exact hSj_bad.2 h1.symm
        · exact hSj_bad.1 (by omega)
    subst hij
    have hxB : x ∈ block r n i := by
      by_contra hxn
      have hSi : (S ∩ block r n i).card = a - 1 := (Finset.mem_filter.mp hiU).2.2.2
      have hTi : (T ∩ block r n i).card = a := (Finset.mem_filter.mp hjV).2.2.2
      have heq : T ∩ block r n i = S ∩ block r n i := by
        rw [hTins]; ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
      have hceq : (T ∩ block r n i).card = (S ∩ block r n i).card := congrArg Finset.card heq
      omega
    exact ⟨i, hiJ, hiU, hjV, x, hxB, hxS, hTins⟩
  -- Compute below and above for every element of F
  have hU_deg : ∀ j < J, ∀ S ∈ layerU a r n j,
      (below F S).card = 0 ∧ (above F S).card = b := by
    intro j hjJ S hSU
    have hSF : S ∈ F := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, hSU⟩)
    have hbel : below F S = ∅ := by
      ext A
      simp only [below, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hAF hAS
      rcases hcomp_char hAF hSF hAS with ⟨j', _, _, hSV, _⟩
      have h1 : S.card = n / 2 := (Finset.mem_filter.mp hSU).2.1
      have h2 : S.card = n / 2 + 1 := (Finset.mem_filter.mp hSV).2.1
      omega
    have habv : above F S = (block r n j \ S).image fun x => insert x S := by
      ext T
      simp only [above, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hTF, hST⟩
        rcases hcomp_char hSF hTF hST with ⟨j', _, hSU', _, x, hxB, hxS, rfl⟩
        have hjj' : j = j' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ((Finset.mem_filter.mp hSU').2.2.1 j hlt).1 (Finset.mem_filter.mp hSU).2.2.2
          · exact ((Finset.mem_filter.mp hSU).2.2.1 j' hgt).1 (Finset.mem_filter.mp hSU').2.2.2
        subst hjj'
        exact ⟨x, ⟨hxB, hxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hxS⟩, rfl⟩
        refine ⟨?_, Finset.ssubset_insert hxS⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩)
        rcases Finset.mem_filter.mp hSU with ⟨_, hSc, hprev, hcur⟩
        simp only [layerV, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [Finset.card_insert_of_notMem hxS, hSc], ?_, ?_⟩
        · intro i hij
          have hxni : x ∉ block r n i :=
            Finset.disjoint_right.mp (disjoint_block (ne_of_lt hij)) hxB
          have heq : insert x S ∩ block r n i = S ∩ block r n i := by
            ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
          rw [heq]; exact hprev i hij
        · have heq : insert x S ∩ block r n j = insert x (S ∩ block r n j) := by
            ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
          rw [heq, Finset.card_insert_of_notMem (fun h => hxS (Finset.mem_inter.mp h).1), hcur]
          omega
    have hcard_abv : (above F S).card = b := by
      rw [habv, Finset.card_image_of_injOn]
      · rw [Finset.card_sdiff]
        have hBj : (block r n j).card = r :=
          card_block (le_trans (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjJ)) hn)
        have hcur : (S ∩ block r n j).card = a - 1 := (Finset.mem_filter.mp hSU).2.2.2
        rw [hBj, hcur]; omega
      · intro x1 hx1 x2 hx2 heq
        dsimp only at heq
        have hx1n : x1 ∉ S := (Finset.mem_sdiff.mp hx1).2
        have : x1 ∈ insert x2 S := heq ▸ Finset.mem_insert_self x1 S
        rcases Finset.mem_insert.mp this with rfl | hmem
        · rfl
        · exact (hx1n hmem).elim
    exact ⟨by rw [hbel]; rfl, hcard_abv⟩
  have hV_deg : ∀ j < J, ∀ T ∈ layerV a r n j,
      (below F T).card = a ∧ (above F T).card = 0 := by
    intro j hjJ T hTV
    have hTF : T ∈ F := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, hTV⟩)
    have habv : above F T = ∅ := by
      ext B
      simp only [above, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hBF hTB
      rcases hcomp_char hTF hBF hTB with ⟨j', _, hTU, _, _⟩
      have h1 : T.card = n / 2 := (Finset.mem_filter.mp hTU).2.1
      have h2 : T.card = n / 2 + 1 := (Finset.mem_filter.mp hTV).2.1
      omega
    have hbel : below F T = (T ∩ block r n j).image fun x => T.erase x := by
      ext S
      simp only [below, Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨hSF, hST⟩
        rcases hcomp_char hSF hTF hST with ⟨j', _, _, hTV', x, hxB, hxS, hTins⟩
        have hjj' : j = j' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ((Finset.mem_filter.mp hTV').2.2.1 j hlt).2 (Finset.mem_filter.mp hTV).2.2.2
          · exact ((Finset.mem_filter.mp hTV).2.2.1 j' hgt).2 (Finset.mem_filter.mp hTV').2.2.2
        subst hjj'
        refine ⟨x, ⟨hTins ▸ Finset.mem_insert_self x S, hxB⟩, ?_⟩
        rw [hTins, Finset.erase_insert hxS]
      · rintro ⟨x, ⟨hxT, hxB⟩, rfl⟩
        refine ⟨?_, Finset.erase_ssubset hxT⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩)
        rcases Finset.mem_filter.mp hTV with ⟨_, hTc, hprev, hcur⟩
        simp only [layerU, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [Finset.card_erase_of_mem hxT, hTc]; omega, ?_, ?_⟩
        · intro i hij
          have hxni : x ∉ block r n i :=
            Finset.disjoint_right.mp (disjoint_block (ne_of_lt hij)) hxB
          have heq : T.erase x ∩ block r n i = T ∩ block r n i := by
            ext y; simp only [Finset.mem_inter, Finset.mem_erase]; aesop
          rw [heq]; exact hprev i hij
        · have heq : T.erase x ∩ block r n j = (T ∩ block r n j).erase x := by
            ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxT, hxB⟩), hcur]
    have hcard_bel : (below F T).card = a := by
      rw [hbel, Finset.card_image_of_injOn]
      · exact (Finset.mem_filter.mp hTV).2.2.2
      · intro x1 hx1 x2 hx2 heq
        dsimp only at heq
        have hx1T : x1 ∈ T := (Finset.mem_inter.mp hx1).1
        by_contra hne
        have : x1 ∈ T.erase x2 := Finset.mem_erase.mpr ⟨hne, hx1T⟩
        rw [← heq] at this
        exact (Finset.mem_erase.mp this).1 rfl
    exact ⟨hcard_bel, by rw [habv]; rfl⟩
  -- Prove Avoids
  have havoids : Avoids F (a + 1) (b + 1) := by
    intro A hAF
    rcases Finset.mem_union.mp hAF with hU | hV
    · rcases Finset.mem_biUnion.mp hU with ⟨j, hj, hjU⟩
      rcases hU_deg j (Finset.mem_range.mp hj) A hjU with ⟨h1, h2⟩
      omega
    · rcases Finset.mem_biUnion.mp hV with ⟨j, hj, hjV⟩
      rcases hV_deg j (Finset.mem_range.mp hj) A hjV with ⟨h1, h2⟩
      omega
  -- Prove wedgeCount
  have hdisj_UV : Disjoint ((Finset.range J).biUnion (layerU a r n))
      ((Finset.range J).biUnion (layerV a r n)) := by
    rw [Finset.disjoint_left]
    intro A hU hV
    rcases Finset.mem_biUnion.mp hU with ⟨i, _, hiU⟩
    rcases Finset.mem_biUnion.mp hV with ⟨j, _, hjV⟩
    have h1 : A.card = n / 2 := (Finset.mem_filter.mp hiU).2.1
    have h2 : A.card = n / 2 + 1 := (Finset.mem_filter.mp hjV).2.1
    omega
  have hdisj_V : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint (layerV a r n) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((Finset.mem_filter.mp h2).2.2.1 i hlt).2 (Finset.mem_filter.mp h1).2.2.2
    · exact ((Finset.mem_filter.mp h1).2.2.1 j hgt).2 (Finset.mem_filter.mp h2).2.2.2
  have hwedge : wedgeCount F s = a.choose s * ∑ j ∈ Finset.range J, (layerV a r n j).card := by
    unfold wedgeCount
    have hsum_uv : ∑ A ∈ F, ((below F A).card).choose s =
        (∑ A ∈ (Finset.range J).biUnion (layerU a r n), ((below F A).card).choose s) +
        (∑ A ∈ (Finset.range J).biUnion (layerV a r n), ((below F A).card).choose s) :=
      Finset.sum_union hdisj_UV
    rw [hsum_uv]
    have hU_zero : ∑ A ∈ (Finset.range J).biUnion (layerU a r n), ((below F A).card).choose s = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      rcases Finset.mem_biUnion.mp hA with ⟨j, hj, hjU⟩
      rw [(hU_deg j (Finset.mem_range.mp hj) A hjU).1, Nat.choose_eq_zero_of_lt hs]
    rw [hU_zero, zero_add, Finset.sum_biUnion hdisj_V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjJ : j < J := Finset.mem_range.mp hj
    trans ∑ _T ∈ layerV a r n j, a.choose s
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [(hV_deg j hjJ T hT).1]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨havoids, hwedge⟩

/-- Prefix patterns in Fin ((j + 1) * r) that first hit {a-1, a} at block j with value a. -/
def goodPatterns (a r j : ℕ) : Finset (Finset (Fin ((j + 1) * r))) :=
  Finset.univ.filter fun A : Finset (Fin ((j + 1) * r)) =>
    (∀ i < j, (A ∩ block r ((j + 1) * r) i).card ≠ a - 1 ∧
      (A ∩ block r ((j + 1) * r) i).card ≠ a) ∧
    (A ∩ block r ((j + 1) * r) j).card = a

/-- Prefix patterns in Fin (j * r) that avoid {a-1, a} on all j blocks. -/
def avoidPatterns (a r j : ℕ) : Finset (Finset (Fin (j * r))) :=
  Finset.univ.filter fun A : Finset (Fin (j * r)) =>
    ∀ i < j, (A ∩ block r (j * r) i).card ≠ a - 1 ∧ (A ∩ block r (j * r) i).card ≠ a

lemma card_avoid_one_block {a r : ℕ} (ha : 1 ≤ a) :
    (Finset.univ.filter fun B : Finset (Fin r) => B.card ≠ a - 1 ∧ B.card ≠ a).card =
      2 ^ r - r.choose (a - 1) - r.choose a := by
  set S1 := Finset.univ.filter fun B : Finset (Fin r) => B.card = a - 1
  set S2 := Finset.univ.filter fun B : Finset (Fin r) => B.card = a
  set G := Finset.univ.filter fun B : Finset (Fin r) => B.card ≠ a - 1 ∧ B.card ≠ a
  have hS1 : S1.card = r.choose (a - 1) := by
    have : S1 = Finset.powersetCard (a - 1) (Finset.univ : Finset (Fin r)) := by
      ext B; simp [S1, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hS2 : S2.card = r.choose a := by
    have : S2 = Finset.powersetCard a (Finset.univ : Finset (Fin r)) := by
      ext B; simp [S2, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro B h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hdisjG : Disjoint G (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro B hG hU
    have h1 := (Finset.mem_filter.mp hG).2
    rcases Finset.mem_union.mp hU with h | h
    · exact h1.1 (Finset.mem_filter.mp h).2
    · exact h1.2 (Finset.mem_filter.mp h).2
  have hunion : G ∪ (S1 ∪ S2) = Finset.univ := by
    ext B
    simp only [Finset.mem_union, G, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : B.card = a - 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : B.card = a
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisjG, Finset.card_union_of_disjoint hdisj12,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hS1, hS2] at htot
  omega

/-- Split Finset (Fin (m + r)) into Finset (Fin m) × Finset (Fin r). -/
def splitFinset (m r : ℕ) : Finset (Fin (m + r)) ≃ Finset (Fin m) × Finset (Fin r) where
  toFun A :=
    (Finset.univ.filter fun i : Fin m => Fin.castAdd r i ∈ A,
     Finset.univ.filter fun j : Fin r => Fin.natAdd m j ∈ A)
  invFun p :=
    (p.1.image (Fin.castAdd r)) ∪ (p.2.image (Fin.natAdd m))
  left_inv A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    · intro hx
      by_cases h : x.val < m
      · exact Or.inl ⟨⟨x.val, h⟩, by convert hx; exact Fin.ext rfl, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨x.val - m, by omega⟩, by convert hx; exact Fin.ext (by simp; omega),
          Fin.ext (by simp; omega)⟩
  right_inv p := by
    rcases p with ⟨A, B⟩
    ext x
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨i, hi, heq⟩ | ⟨j, _, heq⟩)
        · exact (Fin.castAdd_injective m r heq) ▸ hi
        · exfalso; have := congrArg Fin.val heq; simp at this; omega
      · intro hx; exact Or.inl ⟨x, hx, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨i, _, heq⟩ | ⟨j, hj, heq⟩)
        · exfalso; have := congrArg Fin.val heq; simp at this; omega
        · exact (Fin.natAdd_injective r m heq) ▸ hj
      · intro hx; exact Or.inr ⟨x, hx, rfl⟩

lemma splitFinset_inter_old {r j : ℕ} (A : Finset (Fin (j * r + r))) {i : ℕ} (hi : i < j) :
    (A ∩ block r (j * r + r) i).card = ((splitFinset (j * r) r A).1 ∩ block r (j * r) i).card := by
  refine Finset.card_bij (fun x hx => ⟨x.val, lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.2
      (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hi))⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
    rcases (Finset.mem_filter.mp hxB).2 with ⟨h1, h2⟩
    simp only [splitFinset, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, block]
    exact ⟨by convert hxA; exact Fin.ext rfl, h1, h2⟩
  · intro x1 _ x2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
    rcases (Finset.mem_filter.mp hyB).2 with ⟨h1, h2⟩
    simp only [splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hyA
    refine ⟨Fin.castAdd r y, Finset.mem_inter.mpr ⟨hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩,
      Fin.ext rfl⟩

lemma splitFinset_inter_last {r j : ℕ} (A : Finset (Fin (j * r + r))) :
    (A ∩ block r (j * r + r) j).card = (splitFinset (j * r) r A).2.card := by
  refine Finset.card_bij (fun x hx => ⟨x.val - j * r, by
      have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      have : (j + 1) * r = j * r + r := by ring
      omega⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
    have h := (Finset.mem_filter.mp hxB).2
    simp only [splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    convert hxA
    exact Fin.ext (by simp; omega)
  · intro x1 hx1 x2 hx2 heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
    have hv := congrArg Fin.val heq
    simp at hv
    exact Fin.ext (by omega)
  · intro y hy
    simp only [splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨Fin.natAdd (j * r) y, Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩,
      Fin.ext (by simp)⟩
    · simp
    · simp only [Fin.val_natAdd]
      have h1 : (j + 1) * r = j * r + r := by ring
      have h2 : y.val < r := y.isLt
      omega

lemma card_avoidPatterns {a r : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    (avoidPatterns a r j).card = (2 ^ r - r.choose (a - 1) - r.choose a) ^ j := by
  induction j with
  | zero =>
    have h1 : avoidPatterns a r 0 = {∅} := by
      ext A
      simp only [avoidPatterns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact Fin.elim0 (by simpa using x)
      · intro _ i hi; omega
    rw [h1, Finset.card_singleton, pow_zero]
  | succ j ih =>
    have hmul_eq : (j + 1) * r = j * r + r := by ring
    set G1 := Finset.univ.filter fun B : Finset (Fin r) => B.card ≠ a - 1 ∧ B.card ≠ a
    have hcard : (avoidPatterns a r (j + 1)).card = (avoidPatterns a r j ×ˢ G1).card := by
      refine Finset.card_bij (fun A _ => splitFinset (j * r) r (A.map (finCongr hmul_eq).toEmbedding)) ?_ ?_ ?_
      · intro A hA
        set A' := A.map (finCongr hmul_eq).toEmbedding
        have hA' : ∀ i < j + 1, (A' ∩ block r (j * r + r) i).card ≠ a - 1 ∧
            (A' ∩ block r (j * r + r) i).card ≠ a := by
          intro i hi
          have heq : (A' ∩ block r (j * r + r) i).card = (A ∩ block r ((j + 1) * r) i).card := by
            refine Finset.card_bij (fun x _ => (finCongr hmul_eq).symm x) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxA', hxB⟩
              rcases Finset.mem_map.mp hxA' with ⟨y, hyA, rfl⟩
              simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Finset.mem_inter,
                block, Finset.mem_filter, Finset.mem_univ, true_and] at hxB ⊢
              exact ⟨hyA, hxB⟩
            · intro x1 _ x2 _ h; exact (finCongr hmul_eq).symm.injective h
            · intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
              refine ⟨(finCongr hmul_eq) y, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hyA, rfl⟩, ?_⟩,
                (finCongr hmul_eq).symm_apply_apply y⟩
              simpa [block] using hyB
          rw [heq]; exact (Finset.mem_filter.mp hA).2 i hi
        simp only [Finset.mem_product, avoidPatterns, G1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [← splitFinset_inter_old A' hi]; exact hA' i (Nat.lt_succ_of_lt hi)
        · rw [← splitFinset_inter_last A']; exact hA' j (Nat.lt_succ_self j)
      · intro A1 _ A2 _ heq
        have h1 := (splitFinset (j * r) r).injective heq
        exact Finset.map_injective _ h1
      · intro ⟨P, Q⟩ hPQ
        simp only [Finset.mem_product, avoidPatterns, G1, Finset.mem_filter, Finset.mem_univ, true_and] at hPQ
        set A' := (splitFinset (j * r) r).symm (P, Q)
        set A := A'.map (finCongr hmul_eq).symm.toEmbedding
        have hmapA : A.map (finCongr hmul_eq).toEmbedding = A' := by
          ext x; simp [A]
        refine ⟨A, ?_, by rw [hmapA]; exact (splitFinset (j * r) r).apply_symm_apply (P, Q)⟩
        simp only [avoidPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        have heq : (A ∩ block r ((j + 1) * r) i).card = (A' ∩ block r (j * r + r) i).card := by
          refine Finset.card_bij (fun x _ => (finCongr hmul_eq) x) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
            rcases Finset.mem_map.mp hxA with ⟨y, hyA', rfl⟩
            simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply, Finset.mem_inter,
              block, Finset.mem_filter, Finset.mem_univ, true_and] at hxB ⊢
            exact ⟨hyA', hxB⟩
          · intro x1 _ x2 _ h; exact (finCongr hmul_eq).injective h
          · intro y hy
            rcases Finset.mem_inter.mp hy with ⟨hyA', hyB⟩
            refine ⟨(finCongr hmul_eq).symm y, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hyA', rfl⟩, ?_⟩,
              (finCongr hmul_eq).apply_symm_apply y⟩
            simpa [block] using hyB
        rw [heq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hij
        · rw [splitFinset_inter_old A' hlt, (splitFinset (j * r) r).apply_symm_apply (P, Q)]
          exact hPQ.1 i hlt
        · rw [hij, splitFinset_inter_last A', (splitFinset (j * r) r).apply_symm_apply (P, Q)]
          exact hPQ.2
    rw [hcard, Finset.card_product, ih, card_avoid_one_block ha, pow_succ]

lemma card_goodPatterns {a r : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    (goodPatterns a r j).card = (2 ^ r - r.choose (a - 1) - r.choose a) ^ j * r.choose a := by
  have hmul_eq : (j + 1) * r = j * r + r := by ring
  set G2 := Finset.univ.filter fun B : Finset (Fin r) => B.card = a
  have hG2 : G2.card = r.choose a := by
    have : G2 = Finset.powersetCard a (Finset.univ : Finset (Fin r)) := by
      ext B; simp [G2, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard : (goodPatterns a r j).card = (avoidPatterns a r j ×ˢ G2).card := by
    refine Finset.card_bij (fun A _ => splitFinset (j * r) r (A.map (finCongr hmul_eq).toEmbedding)) ?_ ?_ ?_
    · intro A hA
      set A' := A.map (finCongr hmul_eq).toEmbedding
      have hcard_i : ∀ i : ℕ, (A' ∩ block r (j * r + r) i).card = (A ∩ block r ((j + 1) * r) i).card := by
        intro i
        refine Finset.card_bij (fun x _ => (finCongr hmul_eq).symm x) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxA', hxB⟩
          rcases Finset.mem_map.mp hxA' with ⟨y, hyA, rfl⟩
          simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Finset.mem_inter,
            block, Finset.mem_filter, Finset.mem_univ, true_and] at hxB ⊢
          exact ⟨hyA, hxB⟩
        · intro x1 _ x2 _ h; exact (finCongr hmul_eq).symm.injective h
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
          refine ⟨(finCongr hmul_eq) y, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hyA, rfl⟩, ?_⟩,
            (finCongr hmul_eq).symm_apply_apply y⟩
          simpa [block] using hyB
      rcases (Finset.mem_filter.mp hA).2 with ⟨hprev, hcur⟩
      simp only [Finset.mem_product, avoidPatterns, G2, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [← splitFinset_inter_old A' hi, hcard_i i]; exact hprev i hi
      · rw [← splitFinset_inter_last A', hcard_i j]; exact hcur
    · intro A1 _ A2 _ heq
      exact Finset.map_injective _ ((splitFinset (j * r) r).injective heq)
    · intro ⟨P, Q⟩ hPQ
      simp only [Finset.mem_product, avoidPatterns, G2, Finset.mem_filter, Finset.mem_univ, true_and] at hPQ
      set A' := (splitFinset (j * r) r).symm (P, Q)
      set A := A'.map (finCongr hmul_eq).symm.toEmbedding
      have hmapA : A.map (finCongr hmul_eq).toEmbedding = A' := by ext x; simp [A]
      refine ⟨A, ?_, by rw [hmapA]; exact (splitFinset (j * r) r).apply_symm_apply (P, Q)⟩
      have hcard_i : ∀ i : ℕ, (A ∩ block r ((j + 1) * r) i).card = (A' ∩ block r (j * r + r) i).card := by
        intro i
        refine Finset.card_bij (fun x _ => (finCongr hmul_eq) x) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
          rcases Finset.mem_map.mp hxA with ⟨y, hyA', rfl⟩
          simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply, Finset.mem_inter,
            block, Finset.mem_filter, Finset.mem_univ, true_and] at hxB ⊢
          exact ⟨hyA', hxB⟩
        · intro x1 _ x2 _ h; exact (finCongr hmul_eq).injective h
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyA', hyB⟩
          refine ⟨(finCongr hmul_eq).symm y, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hyA', rfl⟩, ?_⟩,
            (finCongr hmul_eq).apply_symm_apply y⟩
          simpa [block] using hyB
      simp only [goodPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [hcard_i i, splitFinset_inter_old A' hi, (splitFinset (j * r) r).apply_symm_apply (P, Q)]
        exact hPQ.1 i hi
      · rw [hcard_i j, splitFinset_inter_last A', (splitFinset (j * r) r).apply_symm_apply (P, Q)]
        exact hPQ.2
  rw [hcard, Finset.card_product, card_avoidPatterns ha j, hG2]

lemma card_layerV_eq_sum {a r j n : ℕ} (hm : (j + 1) * r ≤ n / 2) :
    (layerV a r n j).card =
      ∑ A ∈ goodPatterns a r j, (n - (j + 1) * r).choose (n / 2 + 1 - A.card) := by
  set m := (j + 1) * r
  have hmn : m ≤ n := le_trans hm (Nat.div_le_self n 2)
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
  -- Map T ∈ layerV a r n j to splitFinset m (n - m) (T mapped via finCongr hadd.symm)
  set Fsplit := (goodPatterns a r j).sigma fun A =>
    Finset.powersetCard (n / 2 + 1 - A.card) (Finset.univ : Finset (Fin (n - m)))
  have hcard_sig : Fsplit.card =
      ∑ A ∈ goodPatterns a r j, (n - m).choose (n / 2 + 1 - A.card) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_sig]
  refine Finset.card_bij (fun T _ =>
      let p := splitFinset m (n - m) (T.map (finCongr hadd.symm).toEmbedding)
      ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro T hT
    set T' := T.map (finCongr hadd.symm).toEmbedding
    set p := splitFinset m (n - m) T'
    have hT'_card : T'.card = n / 2 + 1 := by
      rw [Finset.card_map]; exact (Finset.mem_filter.mp hT).2.1
    have hp_sum : p.1.card + p.2.card = T'.card := by
      have hinv := (splitFinset m (n - m)).left_inv T'
      conv_rhs => rw [← hinv]
      change p.1.card + p.2.card = ((p.1.image (Fin.castAdd (n - m))) ∪ (p.2.image (Fin.natAdd m))).card
      have hdisj : Disjoint (p.1.image (Fin.castAdd (n - m))) (p.2.image (Fin.natAdd m)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
        have := congrArg Fin.val heq; simp at this; omega
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective m (n - m)),
        Finset.card_image_of_injective _ (Fin.natAdd_injective (n - m) m)]
    have hcard_i : ∀ i ≤ j, (p.1 ∩ block r m i).card = (T ∩ block r n i).card := by
      intro i hi
      have him : (i + 1) * r ≤ m := Nat.mul_le_mul_right r (Nat.succ_le_succ hi)
      refine Finset.card_bij (fun x _ => Fin.castLE hmn x) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxp1, hxB⟩
        simp only [p, splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
          T', Finset.mem_map] at hxp1
        rcases hxp1 with ⟨y, hyT, hyx⟩
        have hy_eq : y = Fin.castLE hmn x := Fin.ext (by have := congrArg Fin.val hyx; simpa using this)
        subst hy_eq
        refine Finset.mem_inter.mpr ⟨hyT, ?_⟩
        simpa [block] using hxB
      · intro x1 _ x2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyT, hyB⟩
        have hlt : y.val < m := lt_of_lt_of_le (Finset.mem_filter.mp hyB).2.2 him
        refine ⟨⟨y.val, hlt⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, Fin.ext rfl⟩
        · simp only [p, splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            T', Finset.mem_map]
          exact ⟨y, hyT, Fin.ext rfl⟩
        · simpa [block] using hyB
    rcases (Finset.mem_filter.mp hT).2 with ⟨_, hprev, hcur⟩
    have hp1_le : p.1.card ≤ n / 2 + 1 := by omega
    simp only [Fsplit, Finset.mem_sigma, goodPatterns, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_powersetCard, Finset.subset_univ]
    refine ⟨⟨fun i hi => ?_, ?_⟩, by omega⟩
    · rw [hcard_i i (le_of_lt hi)]; exact hprev i hi
    · rw [hcard_i j le_rfl]; exact hcur
  · intro T1 _ T2 _ heq
    have hp1 : (splitFinset m (n - m) (T1.map (finCongr hadd.symm).toEmbedding)).1 =
        (splitFinset m (n - m) (T2.map (finCongr hadd.symm).toEmbedding)).1 :=
      congrArg Sigma.fst heq
    have hp2 : (splitFinset m (n - m) (T1.map (finCongr hadd.symm).toEmbedding)).2 =
        (splitFinset m (n - m) (T2.map (finCongr hadd.symm).toEmbedding)).2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hp : splitFinset m (n - m) (T1.map (finCongr hadd.symm).toEmbedding) =
        splitFinset m (n - m) (T2.map (finCongr hadd.symm).toEmbedding) := Prod.ext hp1 hp2
    exact Finset.map_injective _ ((splitFinset m (n - m)).injective hp)
  · intro ⟨A, B⟩ hAB
    simp only [Fsplit, Finset.mem_sigma, goodPatterns, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_powersetCard, Finset.subset_univ] at hAB
    rcases hAB with ⟨⟨hprev, hcur⟩, hBcard⟩
    set T' := (splitFinset m (n - m)).symm (A, B)
    set T := T'.map (finCongr hadd).toEmbedding
    have hmapT : T.map (finCongr hadd.symm).toEmbedding = T' := by ext x; simp [T]
    have hsp : splitFinset m (n - m) T' = (A, B) := (splitFinset m (n - m)).apply_symm_apply (A, B)
    refine ⟨T, ?_, by dsimp only; rw [hmapT, hsp]⟩
    have hA_le : A.card ≤ m := by simpa using A.card_le_univ
    have hTcard : T.card = n / 2 + 1 := by
      rw [Finset.card_map]
      have hdisj : Disjoint (A.image (Fin.castAdd (n - m))) (B.image (Fin.natAdd m)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
        have := congrArg Fin.val heq; simp at this; omega
      change ((A.image (Fin.castAdd (n - m))) ∪ (B.image (Fin.natAdd m))).card = n / 2 + 1
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective m (n - m)),
        Finset.card_image_of_injective _ (Fin.natAdd_injective (n - m) m), hBcard]
      omega
    have hcard_i : ∀ i ≤ j, (T ∩ block r n i).card = (A ∩ block r m i).card := by
      intro i hi
      have him : (i + 1) * r ≤ m := Nat.mul_le_mul_right r (Nat.succ_le_succ hi)
      refine Finset.card_bij (fun y hy => ⟨y.val, lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.2 him⟩) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyT, hyB⟩
        have hyA : ⟨y.val, lt_of_lt_of_le (Finset.mem_filter.mp hyB).2.2 him⟩ ∈ A := by
          rcases Finset.mem_map.mp hyT with ⟨z, hzT', rfl⟩
          have hz_eq : z = Fin.castAdd (n - m) ⟨(finCongr hadd z).val, lt_of_lt_of_le (Finset.mem_filter.mp hyB).2.2 him⟩ :=
            Fin.ext (by simp)
          have hmem : Fin.castAdd (n - m) ⟨(finCongr hadd z).val, lt_of_lt_of_le (Finset.mem_filter.mp hyB).2.2 him⟩ ∈ T' :=
            hz_eq ▸ hzT'
          have : ⟨(finCongr hadd z).val, lt_of_lt_of_le (Finset.mem_filter.mp hyB).2.2 him⟩ ∈ (splitFinset m (n - m) T').1 := by
            simp only [splitFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmem
          rwa [hsp] at this
        refine Finset.mem_inter.mpr ⟨hyA, ?_⟩
        simpa [block] using hyB
      · intro y1 _ y2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        refine ⟨Fin.castLE hmn x, Finset.mem_inter.mpr ⟨?_, ?_⟩, Fin.ext rfl⟩
        · refine Finset.mem_map.mpr ⟨Fin.castAdd (n - m) x, ?_, Fin.ext rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA)
        · simpa [block] using hxB
    simp only [layerV, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hTcard, fun i hi => ?_, ?_⟩
    · rw [hcard_i i (le_of_lt hi)]; exact hprev i hi
    · rw [hcard_i j le_rfl]; exact hcur

/-- Asymptotic lower bound on extremalCount n k l s / choose(n, n/2). -/
lemma lower_bound_eventually {k l s : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : 0 < s) (hsk : s ≤ k - 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((k - 1).choose s : ℝ) * ((l - 1 : ℕ) : ℝ) / ((k + l - 2 : ℕ) : ℝ) - ε ≤
        (extremalCount n k l s : ℝ) / (n.choose (n / 2) : ℝ) := by
  set a : ℕ := k - 1
  set b : ℕ := l - 1
  set r : ℕ := a + b - 1
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have har : a ≤ r := by omega
  have hab_eq : k + l - 2 = a + b := by omega
  have hka : k = a + 1 := by omega
  have hlb : l = b + 1 := by omega
  set cstar : ℝ := (a.choose s : ℝ) * (b : ℝ) / ((a + b : ℕ) : ℝ)
  -- Binomial identity: (a + b) * r.choose a = b * (r.choose (a - 1) + r.choose a)
  have hbinom_id : (a + b) * r.choose a = b * (r.choose (a - 1) + r.choose a) := by
    have hsum : r.choose (a - 1) + r.choose a = (a + b).choose a := by
      have hr' : a + b = r + 1 := by omega
      rw [hr']
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [ha', Nat.succ_sub_one]
      exact (Nat.choose_succ_succ r a').symm
    rw [hsum]
    have h1 := mul_choose_pred (m := a + b) (t := a) (by omega)
    have hsub1 : a + b - 1 = r := rfl
    have hsub2 : a + b - a = b := by omega
    rw [hsub1, hsub2] at h1
    exact h1
  set q : ℝ := ((2 ^ r - r.choose (a - 1) - r.choose a : ℕ) : ℝ) / ((2 : ℝ) ^ r)
  have hsum_le_2r : r.choose (a - 1) + r.choose a ≤ 2 ^ r := by
    have hdisj : Disjoint
        (Finset.univ.filter fun B : Finset (Fin r) => B.card = a - 1)
        (Finset.univ.filter fun B : Finset (Fin r) => B.card = a) := by
      rw [Finset.disjoint_left]; intro B h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hsub := Finset.card_le_univ
      ((Finset.univ.filter fun B : Finset (Fin r) => B.card = a - 1) ∪
       (Finset.univ.filter fun B : Finset (Fin r) => B.card = a))
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_finset, Fintype.card_fin] at hsub
    have hs1 : (Finset.univ.filter fun B : Finset (Fin r) => B.card = a - 1).card = r.choose (a - 1) := by
      have : (Finset.univ.filter fun B : Finset (Fin r) => B.card = a - 1) =
          Finset.powersetCard (a - 1) (Finset.univ : Finset (Fin r)) := by
        ext B; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hs2 : (Finset.univ.filter fun B : Finset (Fin r) => B.card = a).card = r.choose a := by
      have : (Finset.univ.filter fun B : Finset (Fin r) => B.card = a) =
          Finset.powersetCard a (Finset.univ : Finset (Fin r)) := by
        ext B; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hs1, hs2] at hsub
    exact hsub
  have hsum_pos : 0 < r.choose (a - 1) + r.choose a :=
    Nat.add_pos_right _ (Nat.choose_pos har)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    simp only [q]
    rw [div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
    have hlt : 2 ^ r - r.choose (a - 1) - r.choose a < 2 ^ r := by omega
    exact_mod_cast hlt
  have h1_sub_q : 1 - q = ((r.choose (a - 1) + r.choose a : ℕ) : ℝ) / ((2 : ℝ) ^ r) := by
    simp only [q]
    have h2pos : (2 : ℝ) ^ r ≠ 0 := by positivity
    rw [sub_div' h2pos]
    congr 1
    have : (2 ^ r - r.choose (a - 1) - r.choose a) + (r.choose (a - 1) + r.choose a) = 2 ^ r := by omega
    have hR : ((2 ^ r - r.choose (a - 1) - r.choose a : ℕ) : ℝ) +
        ((r.choose (a - 1) + r.choose a : ℕ) : ℝ) = (2 : ℝ) ^ r := by exact_mod_cast this
    linarith
  -- Choose J large enough that cstar * q ^ J < ε / 2
  have hq_tend : Tendsto (fun J : ℕ => cstar * q ^ J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul cstar
  rw [Metric.tendsto_atTop] at hq_tend
  obtain ⟨J0, hJ0⟩ := hq_tend (ε / 2) (by linarith)
  set J : ℕ := max J0 1
  have hqJ : cstar * q ^ J < ε / 2 := by
    have h1 := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  -- Show limit of (wedgeCount (blockFam a r J n) s) / choose(n, n/2) equals cstar * (1 - q ^ J)
  have hlim_layerV : ∀ j < J,
      Tendsto (fun n : ℕ => ((layerV a r n j).card : ℝ) / (n.choose (n / 2) : ℝ))
        atTop (𝓝 (q ^ j * ((r.choose a : ℝ) / ((2 : ℝ) ^ r)))) := by
    intro j _
    have hterm_lim : ∀ A ∈ goodPatterns a r j,
        Tendsto (fun n : ℕ =>
          ((n - (j + 1) * r).choose (n / 2 + 1 - A.card) : ℝ) / (n.choose (n / 2) : ℝ))
          atTop (𝓝 ((1 / 2 : ℝ) ^ ((j + 1) * r))) := by
      intro A _
      refine (tendsto_choose_shift ((j + 1) * r) (1 - (A.card : ℤ))).congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨2 * (A.card + 2), fun n hn => ?_⟩
      have heq : ((n / 2 : ℤ) + (1 - (A.card : ℤ))).toNat = n / 2 + 1 - A.card := by omega
      rw [heq]
    have hsum_lim := tendsto_finsetSum (goodPatterns a r j) hterm_lim
    have hconst_eq : ∑ _A ∈ goodPatterns a r j, (1 / 2 : ℝ) ^ ((j + 1) * r) =
        q ^ j * ((r.choose a : ℝ) / ((2 : ℝ) ^ r)) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_goodPatterns ha1 j]
      simp only [q, one_div, inv_pow, div_pow]
      have hpow_split : ((2 : ℝ) ^ ((j + 1) * r)) = ((2 : ℝ) ^ r) ^ j * (2 : ℝ) ^ r := by
        rw [← pow_mul, mul_comm r j, ← pow_add]; congr 1; ring
      rw [hpow_split]
      push_cast
      ring
    rw [hconst_eq] at hsum_lim
    refine hsum_lim.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨2 * ((j + 1) * r + 1), fun n hn => ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, card_layerV_eq_sum (by omega)]
  have hlim_sum : Tendsto (fun n : ℕ =>
      (a.choose s : ℝ) * ∑ j ∈ Finset.range J, ((layerV a r n j).card : ℝ) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 (cstar * (1 - q ^ J))) := by
    have h1 := (tendsto_finsetSum (Finset.range J) fun j hj =>
      hlim_layerV j (Finset.mem_range.mp hj)).const_mul (a.choose s : ℝ)
    have hlim_eq : (a.choose s : ℝ) * ∑ j ∈ Finset.range J, (q ^ j * ((r.choose a : ℝ) / ((2 : ℝ) ^ r))) =
        cstar * (1 - q ^ J) := by
      rw [← Finset.sum_mul, geom_sum_eq (ne_of_lt hq_lt_one)]
      have h1mq_ne : 1 - q ≠ 0 := by linarith
      have hq1_eq : (q ^ J - 1) / (q - 1) = (1 - q ^ J) / (1 - q) := by
        rw [div_eq_div_iff (by linarith) h1mq_ne]; ring
      have hratio_eq : ((r.choose a : ℝ) / ((2 : ℝ) ^ r)) / (1 - q) =
          (b : ℝ) / ((a + b : ℕ) : ℝ) := by
        rw [h1_sub_q]
        have h2pos : (2 : ℝ) ^ r ≠ 0 := by positivity
        have hsum_posR : ((r.choose (a - 1) + r.choose a : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr hsum_pos)
        have hab_posR : ((a + b : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hbinomR : ((a + b : ℕ) : ℝ) * (r.choose a : ℝ) =
            (b : ℝ) * ((r.choose (a - 1) + r.choose a : ℕ) : ℝ) := by exact_mod_cast hbinom_id
        rw [div_div_div_cancel_right₀ h2pos, div_eq_div_iff hsum_posR hab_posR]
        linarith
      rw [hq1_eq]
      calc (a.choose s : ℝ) * ((1 - q ^ J) / (1 - q) * ((r.choose a : ℝ) / ((2 : ℝ) ^ r)))
          = (a.choose s : ℝ) * (((r.choose a : ℝ) / ((2 : ℝ) ^ r)) / (1 - q)) * (1 - q ^ J) := by ring
        _ = (a.choose s : ℝ) * ((b : ℝ) / ((a + b : ℕ) : ℝ)) * (1 - q ^ J) := by rw [hratio_eq]
        _ = cstar * (1 - q ^ J) := by simp only [cstar]; ring
    rwa [hlim_eq] at h1
  rw [Metric.tendsto_atTop] at hlim_sum
  obtain ⟨N1, hN1⟩ := hlim_sum (ε / 2) (by linarith)
  rw [Filter.eventually_atTop]
  refine ⟨max N1 (J * r), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnr : J * r ≤ n := le_trans (le_max_right _ _) hn
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  rcases blockFam_avoids_and_wedge (J := J) (n := n) ha1 hb1 hs hnr with ⟨hav, hwc⟩
  have hav_kl : Avoids (blockFam a r J n) k l := by rwa [hka, hlb]
  -- extremalCount ≥ wedgeCount (blockFam a r J n) s
  set S_vals : Set ℕ := {v : ℕ | ∃ F : Family n, Avoids F k l ∧ wedgeCount F s = v}
  have hS_fin : S_vals.Finite := by
    refine Set.Finite.subset (Set.Finite.image (fun F : Family n => wedgeCount F s) Set.finite_univ) ?_
    rintro v ⟨F, _, rfl⟩
    exact ⟨F, Set.mem_univ _, rfl⟩
  have hle_ext : wedgeCount (blockFam a r J n) s ≤ extremalCount n k l s :=
    le_csSup hS_fin.bddAbove ⟨blockFam a r J n, hav_kl, rfl⟩
  have hclose := hN1 n hn1
  rw [Real.dist_eq, abs_lt] at hclose
  have hwc_ratio : (wedgeCount (blockFam a r J n) s : ℝ) / (n.choose (n / 2) : ℝ) =
      (a.choose s : ℝ) * ∑ j ∈ Finset.range J, ((layerV a r n j).card : ℝ) / (n.choose (n / 2) : ℝ) := by
    rw [hwc, Nat.cast_mul, Nat.cast_sum, ← Finset.sum_div, mul_div_assoc]
  rw [hab_eq]
  have h1 : cstar - ε ≤ (wedgeCount (blockFam a r J n) s : ℝ) / (n.choose (n / 2) : ℝ) := by
    rw [hwc_ratio]
    linarith
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_ext) (le_of_lt hch_pos))

/-! ### Section 5: Main Theorem -/

theorem main_proof :
    ∀ k l s : ℕ, 0 < l → 0 < s → s ≤ k - 1 →
      Tendsto (fun n : ℕ =>
        (extremalCount n k l s : ℝ) / (n.choose (n / 2) : ℝ)) atTop
        (𝓝 (((k - 1).choose s : ℝ) * (↑(l - 1) : ℝ) / (↑(k + l - 2) : ℝ))) := by
  intro k l s hl hs hsk
  have hk2 : 2 ≤ k := by omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with hl1 | hl2
  · have hl1' : l = 1 := hl1.symm
    subst hl1'
    -- Case l = 1: every avoiding family is an antichain, so extremalCount = 0
    have hzero : ∀ n : ℕ, extremalCount n k 1 s = 0 := by
      intro n
      have hS_eq : {v : ℕ | ∃ F : Family n, Avoids F k 1 ∧ wedgeCount F s = v} = {0} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨F, hF, rfl⟩
          unfold wedgeCount
          refine Finset.sum_eq_zero fun A hA => ?_
          have hbel_empty : below F A = ∅ := by
            ext B
            simp only [below, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hBF hBA
            have hab := (hF B hBF).2
            have hpos : 0 < (above F B).card :=
              Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hBA⟩⟩
            omega
          rw [hbel_empty, Finset.card_empty, Nat.choose_eq_zero_of_lt hs]
        · rintro rfl
          exact ⟨∅, fun A hA => (Finset.notMem_empty A hA).elim, by simp [wedgeCount]⟩
      unfold extremalCount
      rw [hS_eq, csSup_singleton]
    have hrhs : (((k - 1).choose s : ℝ) * (((1 - 1 : ℕ) : ℝ)) / (((k + 1 - 2 : ℕ) : ℝ))) = 0 := by
      simp
    rw [hrhs]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [hzero n]
    simp
  · -- Case l ≥ 2: combine upper_bound_eventually and lower_bound_eventually
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hup := upper_bound_eventually hk2 hl2 hs hsk (half_pos hε)
    have hlo := lower_bound_eventually hk2 hl2 hs hsk (half_pos hε)
    rw [Filter.eventually_atTop] at hup hlo
    obtain ⟨N1, hN1⟩ := hup
    obtain ⟨N2, hN2⟩ := hlo
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end OMA.P_arxiv_1804_01606

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01606.main :=
  OMA.P_arxiv_1804_01606.main_proof
