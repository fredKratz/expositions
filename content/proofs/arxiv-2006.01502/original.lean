import OMAStatements.S_arxiv_2006_01502
import Mathlib

/-!
Disproof of Conjecture 5.6 of Eliahou and Revuelta at n = 4.

S(3) = 13, so the conjecture at n = 4 says: every A in N+ of length 14 with sum at most 56
has sdeg(Â) ≥ 4. The sequence

  A = (1, 1, 6, 1, 1, 1, 6, 1, 1, 1, 7, 1, 1, 1)   (length 14, sum 30)

has the 25 block sums Â = [1, 30] minus {4, 5, 14, 23, 24}, and Â is the union of the three
sumfree sets
  {2, 6, 7, 10, 11, 25, 26, 29, 30}, {1, 3, 8, 12, 18, 22, 28}, {9, 13, 15, 16, 17, 19, 20, 21, 27},
so sdeg(Â) = 3. All finite checks are by `decide`.

S(3) = 13: [1, 13] = {1,4,10,13} ∪ {2,3,11,12} ∪ {5,...,9}, and [1, 14] has no sumfree
3-colouring, which is certified by a depth-first search `allBad` run by the kernel, with a
soundness lemma `allBad_sound`.
-/

namespace OMA.Arxiv200601502Disproof

open OMA.S_arxiv_2006_01502

/-- `f` restricted to [1,k] is a sumfree 3-colouring: no x + y = z inside [1,k] monochromatic. -/
def goodP (k : ℕ) (f : ℕ → Fin 3) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ k → ¬ (f x = f y ∧ f y = f (x + y))

def ext (f : ℕ → Fin 3) (k : ℕ) (a : Fin 3) : ℕ → Fin 3 := fun x => if x = k + 1 then a else f x

/-- No x + y = k + 1 with x, y ≥ 1 is monochromatic under `f`. -/
def newB (k : ℕ) (f : ℕ → Fin 3) : Bool :=
  (List.range (k + 1)).all fun x => !(decide (1 ≤ x) && f x == f (k + 1 - x) && f x == f (k + 1))

/-- `allBad m k f = true` certifies that no extension of `f|[1,k]` is good on [1,k+m]. -/
def allBad : ℕ → ℕ → (ℕ → Fin 3) → Bool
  | 0, _, _ => false
  | m + 1, k, f =>
      (!newB k (ext f k 0) || allBad m (k + 1) (ext f k 0)) &&
      (!newB k (ext f k 1) || allBad m (k + 1) (ext f k 1)) &&
      (!newB k (ext f k 2) || allBad m (k + 1) (ext f k 2))

theorem newB_false {k : ℕ} {f : ℕ → Fin 3} (h : newB k f = false) :
    ∃ x, 1 ≤ x ∧ x ≤ k ∧ f x = f (k + 1 - x) ∧ f x = f (k + 1) := by
  unfold newB at h
  rw [List.all_eq_false] at h
  obtain ⟨x, hx, hb⟩ := h
  simp only [List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at hx hb
  have hb' : 1 ≤ x ∧ f x = f (k + 1 - x) ∧ f x = f (k + 1) := by
    by_contra hc; apply hb; tauto
  exact ⟨x, hb'.1, by omega, hb'.2.1, hb'.2.2⟩

theorem allBad_sound : ∀ m k (f g : ℕ → Fin 3), allBad m k f = true →
    (∀ x, 1 ≤ x → x ≤ k → g x = f x) → ¬ goodP (k + m) g := by
  intro m
  induction m with
  | zero => intro k f g hb; simp [allBad] at hb
  | succ m ih =>
    intro k f g hb hg H
    have key : ∀ a : Fin 3, g (k + 1) = a →
        (!newB k (ext f k a) || allBad m (k + 1) (ext f k a)) = true → False := by
      intro a ha hb'
      have hag : ∀ x, 1 ≤ x → x ≤ k + 1 → g x = ext f k a x := by
        intro x hx1 hx2
        unfold ext
        by_cases hxk : x = k + 1
        · subst hxk; simp [ha]
        · simp only [hxk, if_false]; exact hg x hx1 (by omega)
      rcases Bool.or_eq_true _ _ ▸ hb' with hn | hr
      · have hn' : newB k (ext f k a) = false := by simpa using hn
        obtain ⟨x, h1, h2, e1, e2⟩ := newB_false hn'
        refine H x (k + 1 - x) h1 (by omega) (by omega) ⟨?_, ?_⟩
        · rw [hag x h1 (by omega), hag (k + 1 - x) (by omega) (by omega)]; exact e1
        · rw [show x + (k + 1 - x) = k + 1 by omega, hag (k + 1 - x) (by omega) (by omega),
            hag (k + 1) (by omega) le_rfl, ← e1, e2]
      · refine ih (k + 1) (ext f k a) g hr hag ?_
        rw [show k + 1 + m = k + (m + 1) by omega]; exact H
    simp only [allBad, Bool.and_eq_true] at hb
    obtain ⟨⟨h0, h1⟩, h2⟩ := hb
    have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hcases (g (k + 1)) with ha | ha | ha
    · exact key 0 ha h0
    · exact key 1 ha h1
    · exact key 2 ha h2

theorem allBad14 : allBad 14 0 (fun _ => 0) = true := by decide +kernel

theorem no_good14 (g : ℕ → Fin 3) : ¬ goodP 14 g :=
  allBad_sound 14 0 (fun _ => 0) g allBad14 (fun x h1 h2 => by omega)

theorem sumFree_coe {s : Finset ℕ} (h : ∀ x ∈ s, ∀ y ∈ s, x + y ∉ s) : SumFree (s : Set ℕ) := by
  intro x hx y hy hxy
  exact h x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) (Finset.mem_coe.1 hxy)

/-- [1, N] has no cover by three sumfree sets once N ≥ 14. -/
theorem not_cover_ge14 {N : ℕ} (hN : 14 ≤ N) : ¬ CoverableBy (Set.Icc 1 N) 3 := by
  classical
  rintro ⟨C, hC, hcov⟩
  let g : ℕ → Fin 3 := fun x => if x ∈ C 0 then 0 else if x ∈ C 1 then 1 else 2
  have hg : ∀ z, 1 ≤ z → z ≤ 14 → z ∈ C (g z) := by
    intro z h1 h2
    have hz := hcov ⟨h1, by omega⟩
    rw [Set.mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    simp only [g]
    by_cases h0 : z ∈ C 0
    · simp [h0]
    · by_cases h1' : z ∈ C 1
      · simp [h0, h1']
      · simp only [h0, h1', if_false]
        have : i = 2 := by
          fin_cases i
          · exact absurd hi h0
          · exact absurd hi h1'
          · rfl
        subst this; exact hi
  apply no_good14 g
  intro x y hx hy hs ⟨e1, e2⟩
  have mx := hg x hx (by omega)
  have my := hg y hy (by omega)
  have ms := hg (x + y) (by omega) hs
  rw [e1, e2] at mx
  rw [e2] at my
  exact (hC (g (x + y))).2 x mx y my ms

def P0 : Finset ℕ := {1, 4, 10, 13}
def P1 : Finset ℕ := {2, 3, 11, 12}
def P2 : Finset ℕ := {5, 6, 7, 8, 9}

theorem cover13 : CoverableBy (Set.Icc 1 13) 3 := by
  refine ⟨![(P0 : Set ℕ), (P1 : Set ℕ), (P2 : Set ℕ)], ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨fun x hx => ?_, sumFree_coe (by decide)⟩
      have : 1 ≤ x ∧ x ≤ 13 := by
        have h : ∀ x ∈ P0, 1 ≤ x ∧ x ≤ 13 := by decide
        exact h x (Finset.mem_coe.1 hx)
      exact this
    · refine ⟨fun x hx => ?_, sumFree_coe (by decide)⟩
      have : 1 ≤ x ∧ x ≤ 13 := by
        have h : ∀ x ∈ P1, 1 ≤ x ∧ x ≤ 13 := by decide
        exact h x (Finset.mem_coe.1 hx)
      exact this
    · refine ⟨fun x hx => ?_, sumFree_coe (by decide)⟩
      have : 1 ≤ x ∧ x ≤ 13 := by
        have h : ∀ x ∈ P2, 1 ≤ x ∧ x ≤ 13 := by decide
        exact h x (Finset.mem_coe.1 hx)
      exact this
  · rintro x ⟨h1, h2⟩
    have h : ∀ x < 14, 1 ≤ x → x ∈ P0 ∨ x ∈ P1 ∨ x ∈ P2 := by decide
    rw [Set.mem_iUnion]
    rcases h x (by omega) h1 with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

theorem schur3 : schur 3 = 13 := by
  unfold schur
  apply IsGreatest.csSup_eq
  refine ⟨cover13, ?_⟩
  intro N hN
  by_contra h
  exact not_cover_ge14 (by omega) hN

def A : List ℕ := [1, 1, 6, 1, 1, 1, 6, 1, 1, 1, 7, 1, 1, 1]
def D0 : Finset ℕ := {2, 6, 7, 10, 11, 25, 26, 29, 30}
def D1 : Finset ℕ := {1, 3, 8, 12, 18, 22, 28}
def D2 : Finset ℕ := {9, 13, 15, 16, 17, 19, 20, 21, 27}

theorem sub_blocks {D : Finset ℕ}
    (h : ∀ s ∈ D, ∃ i < 15, ∃ j < 15, i < j ∧ j ≤ A.length ∧ ((A.take j).drop i).sum = s) :
    (D : Set ℕ) ⊆ blockSums A := by
  intro s hs
  obtain ⟨i, -, j, -, hij, hj, e⟩ := h s (Finset.mem_coe.1 hs)
  exact ⟨i, j, hij, hj, e.symm⟩

theorem coverA : CoverableBy (blockSums A) 3 := by
  refine ⟨![(D0 : Set ℕ), (D1 : Set ℕ), (D2 : Set ℕ)], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨sub_blocks (by decide), sumFree_coe (by decide)⟩
    · exact ⟨sub_blocks (by decide), sumFree_coe (by decide)⟩
    · exact ⟨sub_blocks (by decide), sumFree_coe (by decide)⟩
  · rintro s ⟨i, j, hij, hj, rfl⟩
    have hlen : A.length = 14 := by decide
    have h : ∀ i < 15, ∀ j < 15, i < j →
        ((A.take j).drop i).sum ∈ D0 ∨ ((A.take j).drop i).sum ∈ D1 ∨
          ((A.take j).drop i).sum ∈ D2 := by decide
    rw [Set.mem_iUnion]
    rcases h i (by omega) j (by omega) hij with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

end OMA.Arxiv200601502Disproof

open OMA.Arxiv200601502Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_01502.main) := by
  intro h
  refine h 4 (by norm_num) A (by decide) ?_ (by decide) coverA
  rw [schur3]; decide
