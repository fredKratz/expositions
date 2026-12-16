import OMAStatements.S_oeis_a384616

/-!
# The maximum linear arrangement of a two-row ladder

Credit: @arcstone09. Center the ranks at half the number of vertices.
A checkerboard labeling attains the degree-weighted upper bound by placing
the four closest ranks at the four corners. A related 8-by-8 argument appears
in published solutions to 2026 AIME I, problem 11.
-/

namespace LadderProof
open OMA.S_oeis_a384616 Finset

/-- The sum of the first m odd numbers is m². -/
private theorem sum_odd (m : ℕ) : (∑ i : Fin m, (2 * (i.val : ℤ) + 1)) = (m:ℤ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private def dist {n : ℕ} (p : Placement n) (r : Bool) (j : Fin (n+1)) : ℤ :=
  |label p r j - ((n : ℤ)+1)|

private def colDist {n : ℕ} (p : Placement n) (j : Fin (n+1)) : ℤ :=
  dist p false j + dist p true j

private def upper {n : ℕ} (p : Placement n) : ℤ :=
  (∑ j, colDist p j) + ∑ j : Fin n, (colDist p j.castSucc + colDist p j.succ)

private theorem upper_eq {n : ℕ} (p : Placement n) : upper p =
    3*(∑ j, colDist p j) - colDist p 0 - colDist p (Fin.last n) := by
  have ha := Fin.sum_univ_castSucc (colDist p)
  have hb := Fin.sum_univ_succ (colDist p)
  unfold upper
  rw [Finset.sum_add_distrib]
  linarith

private theorem centered (a b c : ℤ) : |a-b| ≤ |a-c|+|b-c| := by
  calc |a-b| = |(a-c)+(c-b)| := by congr 1; ring
       _ ≤ |a-c|+|c-b| := abs_add_le _ _
       _ = _ := by rw [abs_sub_comm c b]

private theorem score_le {n : ℕ} (p : Placement n) : score n p ≤ upper p := by
  unfold score upper
  apply add_le_add
  · exact Finset.sum_le_sum fun j _ => centered _ _ _
  · apply Finset.sum_le_sum; intro j _
    have h₀ := centered (label p false j.castSucc) (label p false j.succ) ((n:ℤ)+1)
    have h₁ := centered (label p true j.castSucc) (label p true j.succ) ((n:ℤ)+1)
    unfold colDist dist
    linarith

/-- Every placement uses exactly the same multiset of distances to the center. -/
private theorem same_total {n : ℕ} (p q : Placement n) :
    (∑ j, colDist p j) = ∑ j, colDist q j := by
  let f (x : Fin ((n+1)+(n+1))) : ℤ := |(x.val:ℤ) - ((n:ℤ)+1)|
  have h := (p.sum_comp f).trans (q.sum_comp f).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool] at h
  simp only [colDist, Finset.sum_add_distrib]
  change _ + _ = _ + _
  first | exact h | exact (add_comm _ _).trans (h.trans (add_comm _ _))

private theorem four_abs {a b c d : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ |a|+|b|+|c|+|d| := by
  simp only [abs, max_def]
  split_ifs <;> omega

private theorem corner_min (k : ℕ) (p : Placement (k+1)) :
    4 ≤ colDist p 0 + colDist p (Fin.last (k+1)) := by
  let f (v : Bool × Fin ((k+1)+1)) : ℤ := ((p v).val:ℤ) - ((k:ℤ)+1+1)
  have hinj : Function.Injective f := by
    intro a b h; apply p.injective; apply Fin.ext
    dsimp [f] at h; omega
  have hz : (0 : Fin ((k+1)+1)) ≠ Fin.last (k+1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have bound := @four_abs (f (false,0)) (f (true,0))
    (f (false,Fin.last (k+1))) (f (true,Fin.last (k+1)))
    (hinj.ne (by simp)) (hinj.ne (by simp [hz])) (hinj.ne (by simp))
    (hinj.ne (by simp)) (hinj.ne (by simp [hz])) (hinj.ne (by simp))
  simpa only [colDist, dist, label, f, Nat.cast_succ, add_assoc] using bound

/-- Alternate which row receives the small label, moving along the ladder. -/
private def alternate {m : ℕ} : (Bool × Fin m) ≃ (Bool × Fin m) where
  toFun v := (if v.2.val % 2 = 0 then v.1 else !v.1, v.2)
  invFun v := (if v.2.val % 2 = 0 then v.1 else !v.1, v.2)
  left_inv := by rintro ⟨r,j⟩; dsimp; split <;> simp_all
  right_inv := by rintro ⟨r,j⟩; dsimp; split <;> simp_all

private def halves (m : ℕ) : (Bool × Fin m) ≃ (Fin m ⊕ Fin m) where
  toFun v := if v.1 then Sum.inr v.2 else Sum.inl v.2.rev
  invFun x := match x with
    | Sum.inr j => (true,j)
    | Sum.inl j => (false,j.rev)
  left_inv := by rintro ⟨r,j⟩; cases r <;> simp
  right_inv := by rintro (j|j) <;> simp

private def order (k : ℕ) : Equiv.Perm (Fin ((k+1)+1)) :=
  Equiv.swap 1 (Fin.last (k+1))

private def optimal (k : ℕ) : Placement (k+1) :=
  alternate.trans (((Equiv.refl Bool).prodCongr (order k)).trans
    ((halves ((k+1)+1)).trans finSumFinEquiv))

private def low (k : ℕ) (j : Fin ((k+1)+1)) : ℤ :=
  (k:ℤ)+1-((order k j).val:ℤ)
private def high (k : ℕ) (j : Fin ((k+1)+1)) : ℤ :=
  (k:ℤ)+2+((order k j).val:ℤ)

private theorem low_side (k : ℕ) (j : Fin ((k+1)+1)) : low k j ≤ (k:ℤ)+2 := by
  unfold low; omega
private theorem high_side (k : ℕ) (j : Fin ((k+1)+1)) : (k:ℤ)+2 ≤ high k j := by
  unfold high; omega

private theorem ranks (k : ℕ) (j : Fin ((k+1)+1)) :
    label (optimal k) false j = (if j.val % 2 = 0 then low k j else high k j) ∧
    label (optimal k) true j = (if j.val % 2 = 0 then high k j else low k j) := by
  have hj := (order k j).isLt
  by_cases e : j.val % 2 = 0 <;>
    simp [label, optimal, alternate, halves, e, low, high, Fin.rev] <;> omega

private theorem opt_col (k : ℕ) (j : Fin ((k+1)+1)) :
    colDist (optimal k) j = 2*((order k j).val:ℤ)+1 := by
  obtain ⟨hf,ht⟩ := ranks k j
  unfold colDist dist
  rw [hf,ht]
  simp only [Nat.cast_succ]
  have hl : low k j - ((k:ℤ)+1+1) ≤ 0 := by unfold low; omega
  have hh : 0 ≤ high k j - ((k:ℤ)+1+1) := by unfold high; omega
  split_ifs <;> rw [abs_of_nonpos hl, abs_of_nonneg hh] <;> unfold low high <;> ring

private theorem opt_total (k : ℕ) : (∑ j, colDist (optimal k) j) = ((k:ℤ)+2)^2 := by
  simp only [opt_col]
  have h := Equiv.sum_comp (order k) (fun j : Fin ((k+1)+1) => 2*(j.val:ℤ)+1)
  rw [h, sum_odd]
  push_cast
  ring

end LadderProof

namespace LadderProof
open OMA.S_oeis_a384616 Finset

private theorem exact_cross (x y c : ℤ) (h : (x ≤ c ∧ c ≤ y) ∨ (y ≤ c ∧ c ≤ x)) :
    |x-y| = |x-c|+|y-c| := by
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · rw [abs_of_nonpos (by omega : x-y ≤ 0),abs_of_nonpos (by omega : x-c ≤ 0),
        abs_of_nonneg (by omega : 0 ≤ y-c)]; omega
  · rw [abs_of_nonneg (by omega : 0 ≤ x-y),abs_of_nonneg (by omega : 0 ≤ x-c),
        abs_of_nonpos (by omega : y-c ≤ 0)]; omega

private theorem opt_rung (k : ℕ) (j : Fin ((k+1)+1)) :
    |label (optimal k) false j - label (optimal k) true j| = colDist (optimal k) j := by
  unfold colDist dist
  apply exact_cross
  obtain ⟨hf,ht⟩ := ranks k j
  rw [hf,ht]
  have hl := low_side k j
  have hh := high_side k j
  split_ifs <;> simp only [Nat.cast_succ] <;> omega

private theorem opt_rail (k : ℕ) (r : Bool) (j : Fin (k+1)) :
    |label (optimal k) r j.castSucc - label (optimal k) r j.succ| =
      dist (optimal k) r j.castSucc + dist (optimal k) r j.succ := by
  unfold dist
  apply exact_cross
  have hl₀ := low_side k j.castSucc
  have hh₀ := high_side k j.castSucc
  have hl₁ := low_side k j.succ
  have hh₁ := high_side k j.succ
  cases r
  · rw [(ranks k _).1, (ranks k _).1]
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
    split_ifs <;> omega
  · rw [(ranks k _).2, (ranks k _).2]
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
    split_ifs <;> omega

private theorem opt_corners (k : ℕ) :
    colDist (optimal k) 0 + colDist (optimal k) (Fin.last (k+1)) = 4 := by
  have h₀ : (0 : Fin ((k+1)+1)) ≠ 1 := by
    intro e; have hh := congrArg Fin.val e; simp at hh
  have h₁ : (0 : Fin ((k+1)+1)) ≠ Fin.last (k+1) := by
    intro e; have := congrArg Fin.val e; simp at this
  rw [opt_col,opt_col]
  simp [order,Equiv.swap_apply_of_ne_of_ne h₀ h₁]

private theorem optimal_score (k : ℕ) : score (k+1) (optimal k) = 3*((k:ℤ)+2)^2-4 := by
  have he : score (k+1) (optimal k) = upper (optimal k) := by
    unfold score upper
    simp only [opt_rung, opt_rail, colDist]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl; intro j _; ring
  rw [he,upper_eq,opt_total]
  linarith [opt_corners k]

end LadderProof

theorem OMA.solution : type_of% @OMA.S_oeis_a384616.main := by
  intro k
  refine ⟨⟨LadderProof.optimal k, LadderProof.optimal_score k⟩, ?_⟩
  rintro z ⟨p,rfl⟩
  have h := LadderProof.score_le p
  rw [LadderProof.upper_eq, LadderProof.same_total p (LadderProof.optimal k),
    LadderProof.opt_total] at h
  linarith [LadderProof.corner_min k p]
