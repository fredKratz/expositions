import OMAStatements.S_mo_214492
import Mathlib

/-!
Disproof. The character ring of the group SmallGroup(32,27) (rank 14: eight linear characters
`0..7` forming an elementary abelian group, and six characters of degree two `8..13`), with the
duality the identity (all characters are real) and `t` a table automorphism of order two that
swaps `12` and `13`. The universal grading is by the Klein four group (the central characters);
the class of `12` is `{12, 13}`, and `b_12 b_13 = b_2 + b_3 + b_4 + b_5`, where `t` swaps
`2` with `4` and `3` with `5`.
-/

namespace OMA.P_mo_214492

open OMA.S_mo_214492

/-- Bit masks: bit `k` of entry `(i, j)` is the coefficient of `b_k` in `b_i b_j`. -/
def maskL : List (List ℕ) :=
  [[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192],
   [2, 1, 8, 4, 32, 16, 128, 64, 256, 512, 1024, 2048, 4096, 8192],
   [4, 8, 1, 2, 64, 128, 16, 32, 256, 512, 2048, 1024, 8192, 4096],
   [8, 4, 2, 1, 128, 64, 32, 16, 256, 512, 2048, 1024, 8192, 4096],
   [16, 32, 64, 128, 1, 2, 4, 8, 512, 256, 1024, 2048, 8192, 4096],
   [32, 16, 128, 64, 2, 1, 8, 4, 512, 256, 1024, 2048, 8192, 4096],
   [64, 128, 16, 32, 4, 8, 1, 2, 512, 256, 2048, 1024, 4096, 8192],
   [128, 64, 32, 16, 8, 4, 2, 1, 512, 256, 2048, 1024, 4096, 8192],
   [256, 256, 256, 256, 512, 512, 512, 512, 15, 240, 12288, 12288, 3072, 3072],
   [512, 512, 512, 512, 256, 256, 256, 256, 240, 15, 12288, 12288, 3072, 3072],
   [1024, 1024, 2048, 2048, 1024, 1024, 2048, 2048, 12288, 12288, 51, 204, 768, 768],
   [2048, 2048, 1024, 1024, 2048, 2048, 1024, 1024, 12288, 12288, 204, 51, 768, 768],
   [4096, 4096, 8192, 8192, 8192, 8192, 4096, 4096, 3072, 3072, 768, 768, 195, 60],
   [8192, 8192, 4096, 4096, 4096, 4096, 8192, 8192, 3072, 3072, 768, 768, 60, 195]]

/-- The structure constants on natural numbers. -/
def Nn (i j k : ℕ) : ℕ := (((maskL.getD i []).getD j 0) >>> k) % 2

/-- The structure constants. -/
def N (i j k : Fin 14) : ℕ := Nn i.val j.val k.val

/-- The second involution on natural numbers. -/
def tn (i : ℕ) : ℕ := [0, 1, 4, 5, 2, 3, 6, 7, 10, 11, 8, 9, 13, 12].getD i 0

/-- The second involution. -/
def t : Fin 14 → Fin 14 := ![0, 1, 4, 5, 2, 3, 6, 7, 10, 11, 8, 9, 13, 12]

/-- The grading by the Klein four group, written with xor on `0..3`. -/
def ph (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3].getD i 0

/-- The grading on the index set. -/
def phi (i : Fin 14) : ℕ := ph i.val

/-- Explicit sum over `0..13`. -/
def S (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13

theorem sum_eq (f : ℕ → ℕ) : ∑ m : Fin 14, f m.val = S f := by
  rw [Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, S]
  omega

/-- Check over `0..13`. -/
def all14 (p : ℕ → Bool) : Bool := (List.range 14).all p

theorem all14_spec {p : ℕ → Bool} (h : all14 p = true) (i : Fin 14) : p i.val = true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem t_val : ∀ i : Fin 14, (t i).val = tn i.val := by decide +kernel

theorem t_t : ∀ i : Fin 14, t (t i) = i := by decide +kernel

theorem c_comm : all14 (fun i => all14 fun j => all14 fun k =>
    decide (Nn i j k = Nn j i k)) = true := by decide +kernel

/-- The associativity check for a fixed first index. -/
def assocRow (i : ℕ) : Bool := all14 fun j => all14 fun k => all14 fun l =>
    decide (S (fun m => Nn i j m * Nn m k l) = S (fun m => Nn j k m * Nn i m l))


theorem c_assoc (i : Fin 14) : assocRow i.val = true := by
  fin_cases i <;> decide +kernel

theorem c_unit : all14 (fun i => all14 fun k =>
    decide (Nn 0 i k = if i = k then 1 else 0)) = true := by decide +kernel

theorem c_dual : all14 (fun i => all14 fun j =>
    decide (Nn i j 0 = if i = j then 1 else 0)) = true := by decide +kernel

theorem c_t : all14 (fun i => all14 fun j => all14 fun k =>
    decide (Nn (tn i) (tn j) (tn k) = Nn i j k)) = true := by decide +kernel

theorem c_graded : all14 (fun i => all14 fun j => all14 fun k =>
    decide (Nn i j k ≠ 0 → ph k = ph i ^^^ ph j)) = true := by decide +kernel

theorem c_final : all14 (fun i => all14 fun k =>
    decide (ph i = 3 → Nn i (tn i) k ≠ 0 → tn k = k → False)) = true := by decide +kernel

theorem N_comm (i j k : Fin 14) : N i j k = N j i k :=
  of_decide_eq_true (all14_spec (all14_spec (all14_spec c_comm i) j) k)

theorem based : IsCommBasedRing N (0 : Fin 14) id where
  comm := N_comm
  assoc := by
    intro i j k l
    have h := of_decide_eq_true
      (all14_spec (all14_spec (all14_spec (c_assoc i) j) k) l)
    have h1 := sum_eq (fun m => Nn i.val j.val m * Nn m k.val l.val)
    have h2 := sum_eq (fun m => Nn j.val k.val m * Nn i.val m l.val)
    simp only [N]
    exact h1.trans (h.trans h2.symm)
  unit := by
    intro i k
    have h := of_decide_eq_true (all14_spec (all14_spec c_unit i) k)
    simp only [Fin.ext_iff]
    exact h
  bar_bar := fun _ => rfl
  bar_mul := fun i j k => N_comm i j k
  dual := by
    intro i j
    have h := of_decide_eq_true (all14_spec (all14_spec c_dual i) j)
    simp only [id, Fin.ext_iff]
    exact h

theorem tinv : IsBasisInvolution N t := by
  refine ⟨t_t, ?_⟩
  intro i j k
  have h := of_decide_eq_true (all14_spec (all14_spec (all14_spec c_t i) j) k)
  simp only [N, t_val]
  exact h

theorem graded (i j k : Fin 14) : N i j k ≠ 0 → phi k = phi i ^^^ phi j :=
  of_decide_eq_true (all14_spec (all14_spec (all14_spec c_graded i) j) k)

theorem coeff_phi : ∀ (l : List (Fin 14)) (k : Fin 14), prodCoeff N 0 l k ≠ 0 →
    phi k = l.foldr (fun r a => phi r ^^^ a) 0 := by
  intro l
  induction l with
  | nil =>
    intro k hk
    simp only [prodCoeff] at hk
    have : k = 0 := by
      by_contra h
      exact hk (if_neg h)
    subst this
    rfl
  | cons r rs ih =>
    intro k hk
    simp only [prodCoeff] at hk
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 : prodCoeff N 0 rs m ≠ 0 := left_ne_zero_of_mul hm
    have h2 : N r m k ≠ 0 := right_ne_zero_of_mul hm
    rw [List.foldr_cons, ← ih m h1]
    exact graded r m k h2

theorem rel_phi : ∀ i j : Fin 14, Rel N 0 i j → phi i = phi j := by
  intro i j h
  induction h with
  | rel a b hab =>
    obtain ⟨l, h1, h2⟩ := hab
    rw [coeff_phi l a h1, coeff_phi l b h2]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem final (i k : Fin 14) (h1 : phi i = phi 12) (h2 : N i (t i) k ≠ 0) (h3 : t k = k) :
    False := by
  have h := of_decide_eq_true (all14_spec (all14_spec c_final i) k)
  refine h h1 ?_ ?_
  · simpa only [N, t_val] using h2
  · have := congrArg Fin.val h3
    rw [t_val] at this
    exact this

theorem two (a b k m : Fin 14) (h1 : N b 0 m ≠ 0) (h2 : N a m k ≠ 0) :
    prodCoeff N 0 [a, b] k ≠ 0 := by
  simp only [prodCoeff]
  intro h
  rw [Finset.sum_eq_zero_iff] at h
  have h3 := h m (Finset.mem_univ m)
  rcases Nat.mul_eq_zero.mp h3 with h4 | h4
  · rw [Finset.sum_eq_zero_iff] at h4
    have h5 := h4 0 (Finset.mem_univ _)
    rw [if_pos rfl, one_mul] at h5
    exact h1 h5
  · exact h2 h4

theorem hyp : Rel N 0 (t 12) (id 12) := by
  refine Relation.EqvGen.rel _ _ ⟨[8, 10], ?_, ?_⟩
  · exact two 8 10 _ 10 (by decide +kernel) (by decide +kernel)
  · exact two 8 10 _ 10 (by decide +kernel) (by decide +kernel)

end OMA.P_mo_214492

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214492.main) := by
  intro h
  obtain ⟨i, k, hrel, hN, hk⟩ :=
    h (Fin 14) OMA.P_mo_214492.N 0 id OMA.P_mo_214492.t OMA.P_mo_214492.based
      OMA.P_mo_214492.tinv 12 OMA.P_mo_214492.hyp
  exact OMA.P_mo_214492.final i k (OMA.P_mo_214492.rel_phi i 12 hrel) hN hk
