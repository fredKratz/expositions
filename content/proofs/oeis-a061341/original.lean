import OMAStatements.S_oeis_a061341

/-!
# The last digits occurring in A061341

Credit: Robert Leshner (@rleshner).

The key decimal factorization is 9·3138³ = 27|8|1|0|0|216|64|8.
Write 3138 = t b and set a = 3 t³ b. In the expansion of (a·10^m+b)³ the
middle coefficients are (3 t² b)³ and 9·3138³. Choosing m large enough
separates all four coefficients with zero cube blocks as needed. The choices
(t,b,m) = (2,1569,13) and (6,523,15) give counterexamples to the two claims.
For a root ending in 7 use t b = 50005, t = 365, b = 137, m = 24;
here 9·50005³ = 1|125|3375|3375|1|125. A root ending in 8 arises from
t b = 3138 with t = 1. Together with small terms from the published table
these examples exhaust the possible nonzero final digits.
-/
namespace OMA.S_oeis_a061341

-- The root and its cube decomposition for each last digit, in order from 1 to 9.
private def a : Fin 9 → ℕ × List ℕ :=
  ![⟨6001, [6,1,0,2,0,1,2,0,0,1]⟩,
    ⟨22, [1,0,4,2]⟩,
    ⟨338904000000000000523, [338904,56484,0,0,0,3,2,1,0,0,6,4,2,0,0,0,0,0,0,523]⟩,
    ⟨50024, [5,1,2,0,0,2,4,24]⟩,
    ⟨50015, [5,1,5,15,15]⟩,
    ⟨1006, [1,0,1,2,1,0,2,6]⟩,
    ⟨19985748375000000000000000000000137,
      [19985748375,54755475] ++ List.replicate 8 0 ++ [1,5,15,15,1,5] ++ List.replicate 17 0 ++ [137]⟩,
    ⟨9414000000003138, [9414,9414,3,2,1,0,0,6,4,2,0,3138]⟩,
    ⟨376560000000001569, [37656,18828,0,3,2,1,0,0,6,4,2,0,0,0,1569]⟩]

private theorem b (i : Fin 9) : member (a i).1 ∧ (a i).1 % 10 = i.val + 1 := by
  have h : ∀ j : Fin 9, (a j).1 % 10 = j.val + 1 ∧
      2 ≤ (a j).2.length ∧
      (a j).2.flatMap (fun r => decimal (r^3)) = decimal ((a j).1^3) := by
    decide +kernel
  obtain ⟨e, f⟩ := h i
  exact ⟨⟨by rw [e]; omega, (a i).2, f⟩, e⟩

/-- The roots ending in nine and three that refute the two claims. -/
theorem c : member 376560000000001569 ∧ member 338904000000000000523 :=
  ⟨(b 8).1, (b 2).1⟩

end OMA.S_oeis_a061341

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061341.main) := by
  intro h
  have g := (h _ OMA.S_oeis_a061341.c.1).1
  exact (by decide : 376560000000001569 % 10 ∉ ({1,2,3,4,5,6,8} : Finset ℕ)) g

