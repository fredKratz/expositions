import OMAStatements.S_oeis_a361892

-- Problem: A361892: a(n) = S(7,2*n-1)/S(1,2*n-1), where S(r,n) = Sum_{k = 0..floor(n/2)} ( binomial(n,k) - binomial(n,k-1) )^r.
-- Upstream: formal-conjectures statements/oeis-a361892.lean:0 (declaration OMA.S_oeis_a361892.main)
-- Credit: @Medrov
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- GammaAPI.lean
section
namespace BallotGamma

open Finset Polynomial

/-- Product of normalized unit factors in the factorial of p*a. -/
def unitFactorial (p H a : ℕ) : ZMod (p^H) :=
  ∏ i ∈ range a, ∏ j ∈ Ico 1 p, (1 + (p : ZMod (p^H)) * i * (j : ZMod (p^H))⁻¹)

/-- A single integral polynomial simultaneously represents unit factorials and their inverses. -/
def Approximation (p H : ℕ) : Prop :=
  ∃ Q : ℤ[X], ∀ a : ℕ,
    ((1 + (p : ℤ)^3 * Q.eval (a:ℤ) : ℤ) : ZMod (p^H)) = unitFactorial p H a ∧
    ((1 + (p : ℤ)^3 * Q.eval (-(a:ℤ)) : ℤ) : ZMod (p^H)) * unitFactorial p H a = 1

end BallotGamma
end

-- DiscreteProduct.lean
section
/-! Polynomial interpolation for the strictly nested sums in the expansion of
a product of unit factorial terms. The interpolation uses Newton's binomial
basis and the hockey-stick identity. -/
namespace A361892Discrete

open Finset Polynomial

/-- Total degree of the strictly nested sum corresponding to a word. -/
def order : List ℕ → ℕ
  | [] => 0
  | d :: ds => order ds + d + 1

/-- Strictly nested power sums, with the outermost power first. -/
def nested : List ℕ → ℕ → ℤ
  | [], _ => 1
  | d :: ds, n => ∑ i ∈ range n, (i : ℤ)^d * nested ds i

private inductive Newton (D : ℕ) : (ℕ → ℤ) → Prop
  | basis (k : ℕ) (hk : k ≤ D) : Newton D (fun n : ℕ => (n.choose k : ℤ))
  | add {f g : ℕ → ℤ} (hf : Newton D f) (hg : Newton D g) :
      Newton D (fun n => f n + g n)
  | scale (z : ℤ) {f : ℕ → ℤ} (hf : Newton D f) :
      Newton D (fun n => z * f n)

private theorem times_one {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    Newton (D+1) (fun n : ℕ => (n : ℤ) * f n) := by
  induction hf with
  | basis k hk =>
    have he (n : ℕ) : (n : ℤ) * n.choose k =
        k * (n.choose k : ℤ) + ((k : ℤ)+1) * n.choose (k+1) := by
      have h := Nat.add_one_mul_choose_eq n k
      rw [Nat.choose_succ_succ] at h
      have hz : ((n : ℤ)+1) * n.choose k =
          ((n.choose k : ℤ) + n.choose (k+1)) * ((k : ℤ)+1) := by exact_mod_cast h
      linear_combination hz
    simpa only [he] using
      Newton.add (Newton.scale (k : ℤ) (Newton.basis k (show k ≤ D+1 by omega)))
        (Newton.scale ((k : ℤ)+1) (Newton.basis (k+1) (show k+1 ≤ D+1 by omega)))
  | add _ _ ih₁ ih₂ => simpa only [mul_add] using Newton.add ih₁ ih₂
  | scale z _ ih => simpa only [mul_left_comm] using Newton.scale z ih

private theorem times_power {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) (d : ℕ) :
    Newton (D+d) (fun n : ℕ => (n : ℤ)^d * f n) := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    convert times_one ih using 1
    · omega
    · funext n
      simp only [pow_succ]
      ring

private theorem prefix_sum {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    Newton (D+1) (fun n : ℕ => ∑ i ∈ range n, f i) := by
  induction hf with
  | basis k hk =>
    have hockey (n : ℕ) : (∑ i ∈ range n, (i.choose k : ℤ)) = n.choose (k+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
    simpa only [hockey] using Newton.basis (k+1) (show k+1 ≤ D+1 by omega)
  | add _ _ ih₁ ih₂ => simpa only [sum_add_distrib] using Newton.add ih₁ ih₂
  | scale z _ ih => simpa only [← mul_sum] using Newton.scale z ih

private theorem nested_newton (ds : List ℕ) : Newton (order ds) (nested ds) := by
  induction ds with
  | nil => simpa only [order, nested, Nat.choose_zero_right, Nat.cast_one]
      using Newton.basis 0 (show 0 ≤ 0 by decide)
  | cons d ds ih => exact prefix_sum (times_power ih d)

private theorem interpolation {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    ∃ P : ℤ[X], P.natDegree ≤ D ∧
      ∀ n : ℕ, P.eval (n : ℤ) = (D.factorial : ℤ) * f n := by
  induction hf with
  | basis k hk =>
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hk
    refine ⟨C (c : ℤ) * descPochhammer ℤ k, ?_, ?_⟩
    · calc
        _ ≤ (C (c : ℤ)).natDegree + (descPochhammer ℤ k).natDegree := natDegree_mul_le
        _ ≤ D := by simpa [descPochhammer_natDegree] using hk
    · intro n
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, hc]
      push_cast
      ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P, hP, eP⟩ := ih₁
    obtain ⟨Q, hQ, eQ⟩ := ih₂
    refine ⟨P+Q, (natDegree_add_le _ _).trans (max_le hP hQ), ?_⟩
    intro n
    simp only [eval_add, eP, eQ, mul_add]
  | scale z _ ih =>
    obtain ⟨P, hP, eP⟩ := ih
    refine ⟨C z * P, ?_, ?_⟩
    · calc
        _ ≤ (C z).natDegree + P.natDegree := natDegree_mul_le
        _ ≤ D := by simpa using hP
    · intro n
      rw [eval_mul, eval_C, eP]
      ring

/-- A single factorial clears the coefficients of the nested sum, regardless
of its depth. Each integration adds one to the total degree. -/
theorem nested_interpolation (ds : List ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ order ds ∧
      ∀ n : ℕ, P.eval (n : ℤ) = ((order ds).factorial : ℤ) * nested ds n :=
  interpolation (nested_newton ds)

theorem order_eq (w : List ℕ) : order w = w.sum + w.length := by
  induction w with
  | nil => rfl
  | cons d w iw => simp only [order, iw, List.sum_cons, List.length_cons]; omega

private def weight (w : List ℕ) : ℕ := (w.map (max 3)).sum

private def wordValue (p H : ℕ) (t : ℕ → ℤ) (w : List ℕ) (n : ℕ) : ZMod (p^H) :=
  (p : ZMod (p^H))^(weight w) * (((w.map t).prod : ℤ) : ZMod (p^H)) * (nested w n : ℤ)

private theorem word_polynomial {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ) (w : List ℕ)
    (hw : padicValNat p (order w).factorial + 3 ≤ weight w) :
    ∃ Q : ℤ[X], ∀ n : ℕ, wordValue p H t w n =
      (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) := by
  let D := (order w).factorial
  let v := D.factorization p
  let u := D / p^v
  have hD : D ≠ 0 := Nat.factorial_ne_zero _
  have hu : p^v * u = D := Nat.ordProj_mul_ordCompl_eq_self D p
  have hc : u.Coprime (p^H) := (Nat.coprime_ordCompl hp hD).symm.pow_right H
  have e : v+3 ≤ weight w := by
    simpa [v, D, Nat.factorization_def _ hp] using hw
  let a := weight w - (v+3)
  have he : weight w = 3+a+v := by dsimp [a]; omega
  obtain ⟨P, _, ev⟩ := nested_interpolation w
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective ((u : ZMod (p^H))⁻¹)
  refine ⟨C ((p : ℤ)^a * (w.map t).prod * y) * P, ?_⟩
  intro n
  have heval : ((P.eval (n : ℤ) : ℤ) : ZMod (p^H)) =
      (p : ZMod (p^H))^v * u * (nested w n : ℤ) := by
    rw [ev n]
    change (((D : ℤ) * nested w n : ℤ) : ZMod (p^H)) = _
    rw [← hu]
    push_cast
    rfl
  have hi := ZMod.mul_inv_of_unit (u : ZMod (p^H)) ((ZMod.isUnit_iff_coprime _ _).2 hc)
  simp only [wordValue, eval_mul, eval_C, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    hy, heval, he, pow_add]
  linear_combination -((p : ZMod (p^H))^3*(p : ZMod (p^H))^a*
    (p : ZMod (p^H))^v*((w.map t).prod : ℤ)*(nested w n : ℤ))*hi

private def layers (p H : ℕ) (t : ℕ → ℤ) : ℕ → List ℕ → ℕ → ZMod (p^H)
  | 0,w,n => wordValue p H t w n
  | s+1,w,n => ∑ d ∈ Ico 1 p, layers p H t s (w ++ [d]) n

private theorem layers_polynomial {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] → padicValNat p (order w).factorial + 3 ≤ weight w)
    (s : ℕ) (w : List ℕ) (hs : s ≠ 0 ∨ w ≠ []) :
    ∃ Q : ℤ[X], ∀ n : ℕ, layers p H t s w n =
      (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) := by
  induction s generalizing w with
  | zero => exact word_polynomial hp t w (hb w (hs.resolve_left (by simp)))
  | succ s ih =>
    classical
    have hd (d : ℕ) := ih (w++[d]) (Or.inr (by simp))
    choose Q hQ using hd
    refine ⟨∑ d ∈ Ico 1 p, Q d, ?_⟩
    intro n
    simp only [layers, hQ, eval_finsetSum, Int.cast_sum, mul_sum]

private def factorTerm (p H : ℕ) (t : ℕ → ℤ) (d : ℕ) (n : ℕ) : ZMod (p^H) :=
  (p : ZMod (p^H))^(max 3 d) * (t d : ℤ) * (n : ZMod (p^H))^d

private theorem cons_step {p H : ℕ} (t : ℕ → ℤ) (s d : ℕ) (w : List ℕ) (n : ℕ) :
    layers p H t s (d::w) (n+1) =
      layers p H t s (d::w) n + factorTerm p H t d n * layers p H t s w n := by
  induction s generalizing w with
  | zero =>
    simp only [layers, wordValue, nested, sum_range_succ, weight, List.map_cons, List.sum_cons,
      List.prod_cons, pow_add, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      factorTerm]
    ring
  | succ s ih =>
    simp only [layers, List.cons_append, ih, sum_add_distrib, mul_sum]

private theorem layer_step {p H : ℕ} (t : ℕ → ℤ) (s n : ℕ) :
    layers p H t (s+1) [] (n+1) = layers p H t (s+1) [] n +
      (∑ d ∈ Ico 1 p, factorTerm p H t d n) * layers p H t s [] n := by
  simp only [layers, List.nil_append, cons_step, sum_add_distrib, sum_mul]

private theorem layer_at_zero {p H : ℕ} (t : ℕ → ℤ) (s : ℕ) (w : List ℕ)
    (hw : w ≠ [] ∨ s ≠ 0) : layers p H t s w 0 = 0 := by
  induction s generalizing w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons d ds => simp [layers, wordValue, nested]
  | succ s ih => simp [layers, fun d => ih (w++[d]) (Or.inl (by simp))]

private theorem weight_length (w : List ℕ) : w.length ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons d w ih =>
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem layer_vanish {p H : ℕ} (t : ℕ → ℤ) (s : ℕ) (w : List ℕ) (n : ℕ)
    (hw : H ≤ s + w.length) : layers p H t s w n = 0 := by
  induction s generalizing w with
  | zero =>
    have h : H ≤ weight w := by simpa using hw.trans (by simpa using weight_length w)
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
    simp only [layers, wordValue, ha, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  | succ s ih =>
    apply sum_eq_zero
    intro d hd
    apply ih
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

private theorem positive_product {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] → padicValNat p (order w).factorial + 3 ≤ weight w)
    (B : ZMod (p^H) → ZMod (p^H))
    (hB : ∀ n : ℕ, B n = 1 + ∑ d ∈ Ico 1 p, factorTerm p H t d n) :
    ∃ Q : ℤ[X], ∀ n : ℕ,
      1 + (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) =
        ∏ i ∈ range n, B (i : ZMod (p^H)) := by
  classical
  let L (j n : ℕ) := layers p H t j [] n
  let total (n : ℕ) := ∑ j ∈ range (H+1), L j n
  have hL (n : ℕ) : L 0 n = 1 := by simp [L, layers, wordValue, nested, weight]
  have dec (n : ℕ) : total n = 1 + ∑ j ∈ range H, L (j+1) n := by
    dsimp only [total]
    rw [sum_range_succ', hL, add_comm]
  have low (n : ℕ) : total n = ∑ j ∈ range H, L j n := by
    dsimp only [total]
    rw [sum_range_succ, show L H n = 0 by exact layer_vanish t H [] n (by simp), add_zero]
  have step (n : ℕ) : total (n+1) = B n * total n := by
    calc
      total (n+1) = 1 + ∑ j ∈ range H, (L (j+1) n +
          (∑ d ∈ Ico 1 p, factorTerm p H t d n) * L j n) := by
        rw [dec]
        exact congrArg (1+·) (sum_congr rfl fun j _ => layer_step t j n)
      _ = total n + (∑ d ∈ Ico 1 p, factorTerm p H t d n) * total n := by
        rw [sum_add_distrib, ← mul_sum, ← add_assoc, ← dec n, ← low n]
      _ = B n * total n := by rw [hB]; ring
  have total_eq (n : ℕ) : total n = ∏ i ∈ range n, B (i : ZMod (p^H)) := by
    induction n with
    | zero =>
      rw [dec]
      simp only [range_zero, prod_empty, add_eq_left]
      exact sum_eq_zero (fun j _ => layer_at_zero t (j+1) [] (Or.inr (by omega)))
    | succ n ih =>
      rw [step, ih, prod_range_succ, mul_comm]
  have repr (j : ℕ) := layers_polynomial (H := H) hp t hb (j+1) [] (Or.inl (by omega))
  choose Q hQ using repr
  refine ⟨∑ j ∈ range H, Q j, ?_⟩
  intro n
  rw [← total_eq n, dec]
  simp only [eval_finsetSum, Int.cast_sum, mul_sum, L, hQ]

/-- The finite product and its reflected inverse have the same integral
polynomial representative. The two arithmetic inputs describe the coefficients
of the single factor and the valuation bound for the factorial of a word. -/
theorem reflected_product {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] →
      padicValNat p (w.sum+w.length).factorial + 3 ≤ (w.map (max 3)).sum)
    (B : ZMod (p^H) → ZMod (p^H))
    (hB : ∀ n : ℕ, B n = 1 + ∑ d ∈ Ico 1 p,
      (p : ZMod (p^H))^(max 3 d) * (t d : ℤ) * (n : ZMod (p^H))^d)
    (href : ∀ z : ZMod (p^H), B (-1-z) = B z) :
    ∃ Q : ℤ[X], ∀ a : ℕ,
      ((1+(p : ℤ)^3 * Q.eval (a:ℤ) : ℤ) : ZMod (p^H)) =
        ∏ i ∈ range a, B (i : ZMod (p^H)) ∧
      ((1+(p : ℤ)^3 * Q.eval (-(a:ℤ)) : ℤ) : ZMod (p^H)) *
        (∏ i ∈ range a, B (i : ZMod (p^H))) = 1 := by
  let _ : NeZero (p^H) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨Q, hQ⟩ := positive_product hp t (fun w hw => by
    simpa only [order_eq, weight] using hb w hw) B hB
  let A (z : ZMod (p^H)) := 1+(p : ZMod (p^H))^3*(Q.map (Int.castRingHom _)).eval z
  have ev (z : ℤ) : ((1+(p : ℤ)^3 * Q.eval z : ℤ) : ZMod (p^H)) = A (z : ZMod (p^H)) := by
    dsimp [A]
    rw [show (z : ZMod (p^H)) = (Int.castRingHom _) z by rfl, eval_map_apply]
    push_cast
    rfl
  have pos (a : ℕ) : A (a : ZMod (p^H)) = ∏ i ∈ range a, B (i : ZMod (p^H)) := by
    have ea := ev (a : ℤ)
    rw [Int.cast_natCast] at ea
    push_cast at ea
    exact ea.symm.trans (hQ a)
  have step (z : ZMod (p^H)) : A (z+1) = A z * B z := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [← Nat.cast_succ, pos, pos, prod_range_succ]
  have neg (a : ℕ) : A (-(a : ZMod (p^H))) * (∏ i ∈ range a, B (i : ZMod (p^H))) = 1 := by
    induction a with
    | zero =>
      have h := pos 0
      rw [Nat.cast_zero, neg_zero, prod_range_zero, mul_one]
      rw [Nat.cast_zero, prod_range_zero] at h
      exact h
    | succ a ih =>
      have eqA := step (-1-(a : ZMod (p^H)))
      rw [href, show -1-(a : ZMod (p^H))+1 = -a by ring] at eqA
      rw [Nat.cast_succ, show -((a : ZMod (p^H))+1) = -1-a by ring, prod_range_succ]
      calc
        _ = (A (-1-(a : ZMod (p^H))) * B a) * ∏ i ∈ range a, B (i : ZMod (p^H)) := by ring
        _ = 1 := by rw [← eqA]; exact ih
  refine ⟨Q, fun a => ⟨?_, ?_⟩⟩
  · rw [ev, Int.cast_natCast]
    exact pos a
  · rw [ev, Int.cast_neg, Int.cast_natCast]
    exact neg a

end A361892Discrete
end

-- BlockPolynomial.lean
section
namespace BallotBlock

open Finset Polynomial

noncomputable section

def block (p H : ℕ) : (ZMod (p^H))[X] :=
  ∏ j ∈ Ico 1 p, (1 + C ((p : ZMod (p^H)) * (j : ZMod (p^H))⁻¹) * X)

private def G (p : ℕ) : ℤ[X] := ∏ j ∈ Ico 1 p, (X + C (j : ℤ))

private def den (p H : ℕ) : ZMod (p^H) := ∏ j ∈ Ico 1 p, (j : ZMod (p^H))⁻¹

private theorem reflect_product {R : Type*} [CommRing R] {p : ℕ}
    (hp : Odd p) (x : R) :
    (∏ j ∈ Ico 1 p, (-(p : R)-x+j)) = ∏ j ∈ Ico 1 p, (x+j) := by
  have he : Even (p-1) := by obtain ⟨k,h⟩ := hp; exact ⟨k,by omega⟩
  calc
    _ = ∏ j ∈ Ico 1 p, -(x+((p-j : ℕ) : R)) := by
      apply prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (mem_Ico.1 hj).2.le]; ring
    _ = ∏ j ∈ Ico 1 p, (x+((p-j : ℕ) : R)) := by
      rw [prod_neg,Nat.card_Ico,he.neg_one_pow,one_mul]
    _ = _ := by simpa using Finset.prod_Ico_reflect (fun j : ℕ => x+(j : R)) 1 (Nat.le_succ p)

private theorem G_quadratic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ) ∣ (G p).coeff 2 := by
  have := Fact.mk hp
  have hnear : (∏ j ∈ range p, (X+C (j : ZMod p))) = ∏ x : ZMod p, (X+C x) := by
    exact prod_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val) (by simp)
      (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  have hall : (∏ x : ZMod p, (X+C x)) = ∏ x : ZMod p, (X-C x) := by
    calc
      _ = ∏ x : ZMod p, (X-C ((Equiv.neg (ZMod p)) x)) := by
        apply prod_congr rfl
        intro x _
        change X+C x = X-C (-x)
        rw [map_neg,sub_neg_eq_add]
      _ = _ := Equiv.prod_comp (Equiv.neg (ZMod p)) (fun x => X-C x)
  have hr : (X^p-X : (ZMod p)[X]).roots = univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmon : (X^p-X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    simpa using hp.one_lt
  have hpoly := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic hmon
  rw [hr] at hpoly
  change (X^p-X : (ZMod p)[X]) = ∏ x : ZMod p, (X-C x) at hpoly
  rw [← hall,← hnear,range_eq_Ico,prod_eq_prod_Ico_succ_bot hp.pos] at hpoly
  have hh : X*(G p).map (Int.castRingHom (ZMod p)) = X^p-X := by
    simpa [G,Polynomial.map_prod] using hpoly.symm
  have hcf := congrArg (fun f : (ZMod p)[X] => f.coeff (2+1)) hh
  simp only [coeff_X_mul,coeff_map,coeff_sub,coeff_X_pow,coeff_X] at hcf
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  simpa [show 2+1 ≠ p by omega,show p ≠ 2+1 by omega] using hcf

private theorem taylor3 (f : ℤ[X]) (x : ℤ) :
    f.eval x = f.coeff 0 + x*f.coeff 1 + x^2*f.coeff 2 + x^3*f.divX.divX.divX.eval x := by
  have aux (g : ℤ[X]) : g.eval x = g.divX.eval x*x+g.coeff 0 := by
    simpa using congrArg (Polynomial.eval x) (divX_mul_X_add g).symm
  have h₀ := aux f
  have h₁ := aux f.divX
  have h₂ := aux f.divX.divX
  simp only [coeff_divX] at h₁ h₂
  linear_combination h₀+x*h₁+x^2*h₂

private theorem G_linear {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ)^2 ∣ (G p).coeff 1 := by
  have hr := reflect_product (R := ℤ) (hp.odd_of_ne_two (by omega)) 0
  have he : (G p).eval (-(p : ℤ)) = (G p).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    simpa [G,eval_prod] using hr
  obtain ⟨c,hc⟩ := G_quadratic hp h5
  have ht := taylor3 (G p) (-(p : ℤ))
  rw [he,hc] at ht
  refine ⟨c - (G p).divX.divX.divX.eval (-(p : ℤ)),?_⟩
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  linear_combination ht

private theorem G_scaled {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (d : ℕ) (hd : 0 < d) :
    (p : ℤ)^(max 3 d) ∣ (p : ℤ)^d*(G p).coeff d := by
  rcases (by omega : d=1 ∨ d=2 ∨ 3 ≤ d) with rfl|rfl|hd'
  · obtain ⟨c,hc⟩ := G_linear hp h5
    exact ⟨c,by rw [hc]; norm_num; ring⟩
  · obtain ⟨c,hc⟩ := G_quadratic hp h5
    exact ⟨c,by rw [hc]; norm_num; ring⟩
  · rw [max_eq_right hd']; exact dvd_mul_right _ _

private theorem inv_mul {p H j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 p) :
    (j : ZMod (p^H))⁻¹*(j : ZMod (p^H))=1 := by
  rw [mul_comm]
  exact ZMod.coe_mul_inv_eq_one j <| Nat.Coprime.pow_right H
    (Nat.coprime_of_lt_prime (by have := (mem_Ico.1 hj).1; omega) (mem_Ico.1 hj).2 hp).symm

private def scale (p H : ℕ) : ℤ[X] →+* (ZMod (p^H))[X] :=
  eval₂RingHom (C.comp (Int.castRingHom _)) (C (p : ZMod (p^H)) * X)

private theorem scale_C (p H : ℕ) (a : ℤ) : scale p H (C a) = C (a : ZMod (p^H)) := by
  simp [scale]

private theorem scale_X (p H : ℕ) : scale p H X = C (p : ZMod (p^H))*X := by
  simp [scale]

private theorem block_G {p H : ℕ} (hp : p.Prime) :
    block p H = C (den p H) * scale p H (G p) := by
  simp only [block,den,G,map_prod,map_add,scale_C,scale_X, Int.cast_natCast,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hu : (C (j : ZMod (p^H))⁻¹ : (ZMod (p^H))[X])*C (j : ZMod (p^H)) = 1 := by
    rw [← map_mul,inv_mul hp hj,map_one]
  rw [map_mul,mul_add,hu]
  ring

private theorem G_degree {p : ℕ} (hp : 0 < p) : (G p).natDegree < p := by
  have h : (G p).natDegree ≤ (Ico 1 p).card := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Ico 1 p, 1 := Finset.sum_le_sum (fun j _ => (natDegree_X_add_C (j : ℤ)).le)
      _ = _ := by simp
  rw [Nat.card_Ico] at h
  omega

theorem block_expansion {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (_hH : 0 < H) :
    ∃ t : ℕ → ℤ, block p H = 1 + ∑ d ∈ Ico 1 p,
      C (((p : ℤ)^(max 3 d) * t d : ℤ) : ZMod (p^H)) * X^d := by
  classical
  have : NeZero (p^H) := ⟨pow_ne_zero H hp.ne_zero⟩
  let q (d : ℕ) := if hd : 0 < d then Classical.choose (G_scaled hp h5 d hd) else 0
  let D := den p H
  refine ⟨fun d => (D.val : ℤ)*q d,?_⟩
  have hc (d : ℕ) (hd : 0 < d) : (p : ℤ)^d * (G p).coeff d = (p : ℤ)^(max 3 d)*q d := by
    simpa [q,hd] using Classical.choose_spec (G_scaled hp h5 d hd)
  have hc0 : D*((G p).coeff 0 : ZMod (p^H)) = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [G,eval_prod,eval_add,eval_X,eval_C,zero_add,Int.cast_prod,Int.cast_natCast,D,den,
      ← Finset.prod_mul_distrib]
    exact prod_eq_one (fun j hj => inv_mul hp hj)
  rw [block_G hp]
  nth_rw 1 [(G p).as_sum_range_C_mul_X_pow' (G_degree hp.pos)]
  rw [map_sum,Finset.mul_sum,range_eq_Ico,sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [map_mul,scale_C,scale_X,map_pow,pow_zero,mul_one]
  rw [← map_mul,hc0,map_one]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have he := congrArg (Int.castRingHom (ZMod (p^H))) (hc d (mem_Ico.1 hd).1)
  change (((p : ℤ)^d*(G p).coeff d : ℤ) : ZMod (p^H)) =
    (((p : ℤ)^(max 3 d)*q d : ℤ) : ZMod (p^H)) at he
  push_cast at he ⊢
  rw [ZMod.natCast_zmod_val]
  rw [mul_pow,← C_pow,show (p : ZMod (p^H))^(max 3 d)*(D*q d) =
      D*((p : ZMod (p^H))^d*(G p).coeff d) by rw [mul_left_comm,← he]]
  simp only [map_mul]
  ring

/-- An integral lift with constant coefficient exactly one and the prescribed divisibility. -/
theorem exists_integer_lift {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H) :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod (p^H))) = block p H ∧ F.coeff 0 = 1 ∧
      ∀ d : ℕ, 0 < d → (p : ℤ)^(max 3 d) ∣ F.coeff d := by
  obtain ⟨t,ht⟩ := block_expansion hp h5 hH
  let F : ℤ[X] := 1 + ∑ d ∈ Ico 1 p, C ((p : ℤ)^(max 3 d)*t d) * X^d
  refine ⟨F,?_,?_,?_⟩
  · rw [ht]; simp [F,Polynomial.map_sum]
  · simp [F,finsetSum_coeff]
  · intro d hd
    have hcoeff : F.coeff d = (if d ∈ Ico 1 p then (p : ℤ)^(max 3 d)*t d else 0) := by
      simp only [F,coeff_add,coeff_one,finsetSum_coeff,coeff_C_mul_X_pow]
      simp [hd.ne']
    by_cases hi : d ∈ Ico 1 p
    · refine ⟨t d,?_⟩
      simp [hcoeff,hi]
    · simp [hcoeff,hi]

theorem block_reflect {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (x : ZMod (p^H)) :
    (block p H).eval (-1-x) = (block p H).eval x := by
  have eval_block (y : ZMod (p^H)) : (block p H).eval y =
      den p H*∏ j ∈ Ico 1 p, ((p : ZMod (p^H))*y+j) := by
    rw [block_G hp,eval_mul,eval_C]
    congr 1
    simp [G,map_prod,scale_X,eval_prod]
  rw [eval_block,eval_block,show (p : ZMod (p^H))*(-1-x) = -(p : ZMod (p^H))-p*x by ring,
    reflect_product (hp.odd_of_ne_two (by omega))]

theorem word_factorial {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ds : List ℕ) (hne : ds ≠ []) :
    padicValNat p (ds.sum+ds.length).factorial + max 3 (2*ds.length) ≤ (ds.map (max 3)).sum := by
  have := Fact.mk hp
  have wbound (ls : List ℕ) : ls.sum + 9*ls.length ≤ 4*(ls.map (max 3)).sum := by
    induction ls with
    | nil => simp
    | cons d ls ih =>
      simp only [List.sum_cons,List.length_cons,List.map_cons]
      omega
  have hl : 0 < ds.length := List.length_pos_iff.mpr hne
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := ds.sum+ds.length) (by omega)
  have hfour := Nat.mul_le_mul_right (padicValNat p (ds.sum+ds.length).factorial)
    (by omega : 4 ≤ p-1)
  rcases ds with _|⟨d,ds⟩
  · contradiction
  cases ds with
  | nil =>
    simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
      add_zero,zero_add] at hfour hv ⊢
    change padicValNat p (d+1).factorial + 3 ≤ max 3 d
    obtain h|h := le_total d 3
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]
      by_cases h' : d=3 <;> omega
  | cons e ds =>
    have h := wbound (d::e::ds)
    have hlen : 2 ≤ (d::e::ds).length := by simp
    omega

end
end BallotBlock
end

-- GammaFinite.lean
section
namespace BallotGamma

open Finset Polynomial

theorem approximation {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H) :
    Approximation p H := by
  obtain ⟨t, ht⟩ := BallotBlock.block_expansion hp h5 hH
  let B (x : ZMod (p^H)) := (BallotBlock.block p H).eval x
  have eB (n : ℕ) : B n = 1 + ∑ d ∈ Ico 1 p, (p : ZMod (p^H))^(max 3 d) *
      (t d : ℤ) * (n : ZMod (p^H))^d := by
    simp only [B, ht, eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have eU (a : ℕ) : ∏ i ∈ range a, B (i : ZMod (p^H)) = unitFactorial p H a := by
    unfold unitFactorial
    apply prod_congr rfl
    intro i hi
    simp only [B, BallotBlock.block, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X]
    congr 1
    funext j
    ring
  obtain ⟨Q, hQ⟩ := A361892Discrete.reflected_product hp t (fun ds hds => by
    have h := BallotBlock.word_factorial hp h5 ds hds
    omega) B eB (BallotBlock.block_reflect hp h5)
  exact ⟨Q, fun a => by simpa only [eU] using hQ a⟩

end BallotGamma
end

-- Factor.lean
section
namespace BallotGamma
open Polynomial

def atZ {R : Type*} [CommRing R] (q : ℤ[X]) (x : R) : R :=
  q.eval₂ (Int.castRingHom R) x

@[simp] theorem hom_atZ {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : ℤ[X]) (x : R) : f (atZ q x) = atZ q (f x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [atZ, eval₂_add, map_add] using congrArg₂ (·+·) hp hq
  | monomial n a => simp [atZ]

@[simp] theorem atZ_int (q : ℤ[X]) (x : ℤ) : atZ q x = q.eval x := by
  induction q using Polynomial.induction_on' <;> simp_all [atZ]

/-- Remove the common factor d from a product of three terms in 1+dR. -/
def triple {R : Type*} [CommRing R] (d x y z : R) :=
  x+y+z + d*(x*y+x*z+y*z) + d^2*x*y*z

theorem triple_eq {R : Type*} [CommRing R] (d x y z : R) :
    (1+d*x)*(1+d*y)*(1+d*z) = 1 + d * triple d x y z := by unfold triple; ring

def defect {R : Type*} [CommRing R] (d : ℤ) (q : ℤ[X]) (a b : R) : R :=
  triple (d:R) (atZ q a) (atZ q (-b)) (atZ q (b-a)) -
    triple (d:R) (atZ q (-a)) (atZ q b) (atZ q (a-b))

@[simp] theorem hom_defect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℤ) (q : ℤ[X]) (a b : R) :
    f (defect d q a b) = defect d q (f a) (f b) := by simp [defect, triple]

private theorem three_roots (f : (ℤ[X])[X]) (hb : f.eval 0 = 0)
    (hab : f.eval (X : ℤ[X]) = 0) (ha : f.map (evalRingHom (0:ℤ)) = 0) :
    C (X : ℤ[X]) * X * (C (X : ℤ[X]) - X) ∣ f := by
  obtain ⟨u,hu⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero f).trans hb)
  obtain ⟨v,hv⟩ : X - C (X : ℤ[X]) ∣ u := by
    apply dvd_iff_isRoot.2
    rw [hu, eval_mul, eval_X, mul_eq_zero] at hab
    exact hab.resolve_left X_ne_zero
  obtain ⟨w,hw⟩ : C (X : ℤ[X]) ∣ v := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro i
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have maple : v.map (evalRingHom (0:ℤ)) = 0 := by
      rw [hu,hv] at ha
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, coe_evalRingHom, eval_X, C_0, sub_zero] at ha
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left X_ne_zero)).resolve_left X_ne_zero
    have hi := congrArg (fun z : ℤ[X] => z.coeff i) maple
    simpa only [coeff_map, coe_evalRingHom, coeff_zero] using hi
  exact ⟨-w, by rw [hu, hv, hw]; ring⟩

/-- The factor a*b*(a-b) is an identity over the integers, including the third
factor when a is highly divisible by p. The returned quotient is polynomial in b. -/
theorem integer_defect (d : ℤ) (q : ℤ[X]) (a : ℤ) :
    ∃ W : ℤ[X], ∀ b : ℤ, defect d q a b = a*b*(a-b)*W.eval b := by
  let g : (ℤ[X])[X] := defect d q (C (X : ℤ[X])) X
  have evalG (b : ℤ[X]) : g.eval b = defect d q (X : ℤ[X]) b := by
    change (evalRingHom b) (defect d q _ _) = _
    simp
  have h0 : g.eval 0 = 0 := by rw [evalG]; simp [defect, triple]; ring
  have hx : g.eval (X:ℤ[X]) = 0 := by rw [evalG]; simp [defect, triple]; ring
  have ha : g.map (evalRingHom (0:ℤ)) = 0 := by
    change (mapRingHom (evalRingHom (0:ℤ))) (defect d q _ _) = 0
    rw [hom_defect]
    simp [defect, triple]
    ring
  obtain ⟨w,hw⟩ := three_roots g h0 hx ha
  refine ⟨w.map (evalRingHom a), fun b => ?_⟩
  let f := (evalRingHom b).comp (mapRingHom (evalRingHom a))
  have hh := congrArg f hw
  change f (defect d q _ _) = f _ at hh
  rw [hom_defect, map_mul, map_mul, map_mul, map_sub] at hh
  simpa [f] using hh

/-- Symmetrization or antisymmetrization uses only division by two. -/
theorem parity_parts (Q : ℤ[X]) :
    ∃ E O : ℤ[X], ∀ t : ℤ,
      Q.eval t + Q.eval (-t) = 2 * E.eval (t^2) ∧
      Q.eval t - Q.eval (-t) = 2 * t * O.eval (t^2) := by
  induction Q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨a,b,h⟩ := hq
    obtain ⟨c,d,h'⟩ := hr
    refine ⟨a+c,b+d,fun t => ?_⟩
    simp only [eval_add]
    exact ⟨by linear_combination (h t).1 + (h' t).1,by linear_combination (h t).2 + (h' t).2⟩
  | monomial n a =>
    rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · refine ⟨monomial j a, 0, fun t => ?_⟩
      simp only [eval_monomial, eval_zero, pow_add, mul_zero]
      rw [show (-t)^j * (-t)^j = t^(j+j) by rw [← pow_add, ← two_mul, pow_mul, pow_mul]; simp]
      rw [← two_mul, pow_mul]
      constructor <;> ring
    · refine ⟨0,monomial j a,fun t => ?_⟩
      simp only [eval_monomial, eval_zero, pow_succ, pow_mul]
      simp
      ring

end BallotGamma
end

-- RatioLemma.lean
section
namespace BallotGamma
open Polynomial Finset

private noncomputable def deviation (d : ℤ) (q : ℤ[X]) (a b c : ℤ[X]) : ℤ[X] :=
  triple (C d) (atZ q a) (atZ q b) (atZ q c)

private theorem eval_deviation (d : ℤ) (q : ℤ[X]) (a b c : ℤ[X]) (k : ℤ) :
    (deviation d q a b c).eval k = triple d (q.eval (a.eval k)) (q.eval (b.eval k))
      (q.eval (c.eval k)) := by
  change (evalRingHom k) (triple (C d) (atZ q a) (atZ q b) (atZ q c)) = _
  simp only [triple, map_add, map_mul, map_pow, hom_atZ, atZ_int, coe_evalRingHom, eval_C]

private noncomputable def halfInverse (H : ℕ) (s : ℤ) (J : ℤ[X]) : ℤ[X] :=
  C s * ∑ i ∈ range H, (-C s * (J-1))^i

private theorem half_inv {p H : ℕ} (s : ℤ) (hs : (2 : ZMod (p^H)) * (s:ℤ) = 1)
    (J : ℤ[X]) (k : ℤ) (hn : (((J.eval k : ℤ) : ZMod (p^H)) - 1)^H = 0) :
    (((J.eval k : ℤ) : ZMod (p^H))+1) * (((halfInverse H s J).eval k : ℤ) : ZMod (p^H)) = 1 := by
  let x : ZMod (p^H) := (J.eval k : ℤ)
  let y : ZMod (p^H) := -(s:ℤ)*(x-1)
  have hy : y^H = 0 := by
    change ((-(s:ZMod (p^H)))*(x-1))^H=0
    rw [mul_pow, show (x-1)^H=0 from hn, mul_zero]
  have inv : (x+1)*(s:ℤ) = 1-y := by
    dsimp [y]
    linear_combination hs
  change (x+1)*_ = 1
  simp only [halfInverse, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_neg, eval_sub,
    eval_one, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_sub, Int.cast_one]
  change (x+1)*((s:ℤ)*∑ i ∈ range H, y^i) = 1
  rw [← mul_assoc, inv, mul_comm, geom_sum_mul_neg, hy, sub_zero]

private theorem integer_half {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H) :
    ∃ s : ℤ, (2 : ZMod (p^H))*(s:ℤ)=1 := by
  have hu : IsUnit (2 : ZMod (p^H)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp hH).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u,hu⟩ := hu
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective (↑(u⁻¹) : ZMod (p^H))
  exact ⟨s, by rw [hs, ← hu, ← Units.val_mul, mul_inv_cancel]; rfl⟩

/-- Finite polynomial form of the Jacobsthal relative congruence. -/
theorem ratio_polynomials {p H M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H)
    (ha : Approximation p H) :
    ∃ J W : ℤ[X], ∀ k ≤ 2*M,
      let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z * unitFactorial p H k * unitFactorial p H (2*M-k) = unitFactorial p H (2*M)) ∧
        (z^7-1 = (p : ZMod (p^H))^3 * (2*M:ℕ) * k * (2*M-k:ℕ) *
          ((W.eval (k:ℤ) : ℤ) : ZMod (p^H))) ∧
        (z = ((J.eval ((2*M-k:ℕ):ℤ) : ℤ) : ZMod (p^H))) := by
  obtain ⟨q,hq⟩ := ha
  let a : ℤ := 2*M
  let d : ℤ := (p:ℤ)^3
  let T : ℤ[X] := deviation d q (C a) (-X) (X-C a)
  let S : ℤ[X] := deviation d q (-C a) X (C a-X)
  let J : ℤ[X] := 1+C d*T
  let I : ℤ[X] := 1+C d*S
  obtain ⟨W,hW⟩ := integer_defect d q a
  obtain ⟨s,hs⟩ := integer_half hp h5 hH
  let V : ℤ[X] := J * halfInverse H s J * (1+J+J^2+J^3+J^4+J^5+J^6)
  refine ⟨J,W*V,fun k hk => ?_⟩
  let b : ℤ := k
  let c : ℕ := 2*M-k
  have hcz : (c:ℤ)=a-b := by dsimp [a,b,c]; omega
  let f (u : ℤ) : ℤ := 1+d*q.eval u
  have hJ (u : ℤ) : J.eval u = f a * f (-u) * f (u-a) := by
    simp only [J,T,eval_add,eval_one,eval_mul,eval_C,eval_deviation,eval_neg,eval_X,eval_sub]
    exact (triple_eq ..).symm
  have hI (u : ℤ) : I.eval u = f (-a) * f u * f (a-u) := by
    simp only [I,S,eval_add,eval_one,eval_mul,eval_C,eval_neg,eval_deviation,eval_X,eval_sub]
    exact (triple_eq ..).symm
  let j : ZMod (p^H) := (J.eval b : ℤ)
  let j' : ZMod (p^H) := (I.eval b : ℤ)
  let h (u : ℕ) : ZMod (p^H) := unitFactorial p H u
  have hu (u : ℕ) : ((f (u:ℤ):ℤ):ZMod (p^H)) = h u := (hq u).1
  have hi (u : ℕ) : ((f (-(u:ℤ)):ℤ):ZMod (p^H)) * h u = 1 := (hq u).2
  have hab : a = ((2*M:ℕ):ℤ) := by simp [a]
  have hnegc : b-a=-(c:ℤ) := by omega
  have hj : j = h (2*M) * ((f (-(k:ℤ)):ℤ):ZMod (p^H)) * ((f (-(c:ℤ)):ℤ):ZMod (p^H)) := by
    dsimp only [j]; rw [hJ,hnegc,hab,Int.cast_mul,Int.cast_mul,hu]
  have hji : j' = ((f (-((2*M:ℕ):ℤ)):ℤ):ZMod (p^H)) * h k * h c := by
    dsimp only [j']; rw [hI,←hcz,hab,Int.cast_mul,Int.cast_mul,hu,hu]
  have hbase : j * h k * h c = h (2*M) := by
    rw [hj]
    calc
      _ = h (2*M) * (((f (-(k:ℤ)):ℤ):ZMod (p^H)) * h k) * (((f (-(c:ℤ)):ℤ):ZMod (p^H)) * h c) := by ring
      _ = _ := by rw [hi,hi,mul_one,mul_one]
  have hinv : j' * j=1 := by
    rw [hji]
    calc
      _ = ((f (-((2*M:ℕ):ℤ)):ℤ):ZMod (p^H)) * (j * h k * h c) := by ring
      _ = 1 := by rw [hbase,hi]
  have hsub : j - j' = (d:ZMod (p^H)) * (a:ZMod (p^H)) * (b:ZMod (p^H)) * ((a-b:ℤ):ZMod (p^H)) * ((W.eval b:ℤ):ZMod (p^H)) := by
    have hz : J.eval b - I.eval b = d * (a*b*(a-b)*W.eval b) := by
      rw [← hW b]; simp only [J,I,T,S,eval_add,eval_one,eval_mul,eval_C,eval_deviation,
        eval_neg,eval_X,eval_sub,defect,atZ_int,Int.cast_id]; ring
    have hcast := congrArg (Int.castRingHom (ZMod (p^H))) hz
    simp only [map_sub,map_mul,Int.coe_castRingHom] at hcast
    dsimp only [j,j']; push_cast; linear_combination hcast
  have hn : (j-1)^H=0 := by
    have hdev : j-1 = (p:ZMod (p^H))^3*(T.eval b:ℤ) := by
      simp only [j,J,d,eval_add,eval_one,eval_mul,eval_C,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_pow,Int.cast_natCast]; ring
    rw [hdev, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    have hp0 : (p:ZMod (p^H))^H=0 := by exact_mod_cast ZMod.natCast_self (p^H)
    rw [hp0,zero_pow (by decide : 3 ≠ 0),zero_mul]
  let v : ZMod (p^H) := ((halfInverse H s J).eval b : ℤ)
  have hv : (j+1)*v=1 := half_inv s hs J b hn
  have hj7 : j^7-1 = (j-j')*j*v*(1+j+j^2+j^3+j^4+j^5+j^6) := by
    have hprod : (j-j')*j=(j-1)*(j+1) := by linear_combination -hinv
    rw [hprod,mul_assoc (j-1),hv,mul_one]; ring
  refine ⟨hbase,?_,?_⟩
  · change j^7-1 = _
    rw [hj7,hsub]
    simp only [eval_mul,Int.cast_mul]
    change _ = (p:ZMod (p^H))^3 * ((2*M:ℕ):ZMod (p^H)) * (k:ZMod (p^H)) * (c:ZMod (p^H)) * (((W.eval b:ℤ):ZMod (p^H))*((V.eval b:ℤ):ZMod (p^H)))
    rw [← Int.cast_natCast (R:=ZMod (p^H)) (2*M),←hab,← Int.cast_natCast (R:=ZMod (p^H)) c,hcz]
    have hV : ((V.eval b:ℤ):ZMod (p^H)) = j*v*(1+j+j^2+j^3+j^4+j^5+j^6) := by
      simp only [V,eval_mul,eval_add,eval_one,eval_pow,Int.cast_mul,Int.cast_add,
        Int.cast_one,Int.cast_pow]; rfl
    rw [hV]; dsimp only [d,b]; push_cast; ring
  · change ((J.eval b:ℤ):ZMod (p^H)) = ((J.eval (c:ℤ):ℤ):ZMod (p^H))
    rw [hJ,hJ,hcz,show -(a-b)=b-a by ring,show a-b-a= -b by ring]
    push_cast; ring

end BallotGamma
end

-- Reduction.lean
section
namespace BallotSeven

open Finset OMA.S_oeis_a361892

def upper (N k : ℕ) : ℤ := (2 * N - 1).choose k
def lower (N k : ℕ) : ℤ :=
  if k = 0 then 0 else ((2 * N - 1).choose (k-1) : ℤ)
def center (N : ℕ) : ℤ := upper N (N-1)
def delta (N k : ℕ) : ℤ := upper N k - lower N k
def addend (N k : ℕ) : ℤ := upper N k + lower N k

def correction (N : ℕ) : ℤ :=
  ∑ k ∈ range N, addend N k ^ 2 *
    (21 * delta N k ^ 5 + 35 * addend N k ^ 2 * delta N k ^ 3 + 7 * addend N k ^ 4 * delta N k)

theorem addend_eq_choose (N k : ℕ) (h : 0 < N) :
    addend N k = ((2 * N).choose k : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  cases k with
  | zero => simp [addend, upper, lower]
  | succ k =>
    have hs : 2 * (n + 1) = (2*n+1)+1 := by omega
    have hpasc := Nat.choose_succ_succ (2*n+1) k
    have htop : 2*(n+1)-1 = 2*n+1 := by omega
    unfold addend upper lower
    rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, htop, hs, hpasc, Nat.cast_add]
    ring

private theorem telescopes (f : ℕ → ℤ) (e : ℕ) (he : 0 < e) (m : ℕ) :
    (∑ k ∈ range (m+1), ((f k)^e - (if k = 0 then 0 else f (k-1))^e)) = f m ^ e := by
  induction m with
  | zero => simp [Nat.ne_of_gt he]
  | succ m ih => rw [sum_range_succ, ih]; simp

theorem S_one (N : ℕ) (h : 0 < N) : S 1 (2*N-1) = center N := by
  have hl : (2*N-1)/2 = N-1 := by omega
  simpa [S, hl, center, upper] using telescopes (upper N) 1 (by decide) (N-1)

theorem center_pos (N : ℕ) (h : 0 < N) : 0 < center N := by
  dsimp [center, upper]
  exact_mod_cast Nat.choose_pos (show N - 1 ≤ 2 * N - 1 by omega)

theorem seventh_decomposition (N : ℕ) (h : 0 < N) :
    S 7 (2*N-1) = 64 * center N ^ 7 - correction N := by
  have hl : (2*N-1)/2 + 1 = N := by omega
  have ht := telescopes (upper N) 7 (by decide) (N-1)
  rw [show N-1+1=N by omega] at ht
  unfold S
  rw [hl]
  change (∑ k ∈ range N, delta N k ^ 7) = _
  have hx (k : ℕ) : delta N k ^ 7 =
      64 * (upper N k ^ 7 - lower N k ^ 7) -
        addend N k ^ 2 * (21 * delta N k ^ 5 + 35 * addend N k ^ 2 * delta N k ^ 3 + 7 * addend N k ^ 4 * delta N k) := by
    unfold delta addend
    ring
  simp_rw [hx]
  rw [sum_sub_distrib, ← mul_sum]
  change 64 * (∑ k ∈ range N, (upper N k ^ 7 - (if k = 0 then 0 else upper N (k-1)) ^ 7)) - correction N = _
  rw [ht]
  rfl

end BallotSeven
end

-- References.lean
section
/-!
Arithmetic inputs for the normalized ballot numbers.
- Central binomial scaling: Epoch Research, adapted by Wentao Li and Matt Gaiser.
  https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a003162.lean
- Integer divisibility of septic ballot sums: @tchayen.
  https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a361891.lean
-/
-- Problem: A003162. Credit: @MattGaiser for the OMA adaptation.
-- The q = 1 divisibility is Guo and Lian, arXiv:1806.02685, (1.4).
-- The original cubic ballot identity is due to Miana, Ohtsuka and Romero.
-- Arithmetic and cubic certificates below from Wentao Li, commit
-- 41f7b2ba762827a74f1651e76a2ad6d77be6a021 of VictorLiwentao/lean-oeis-proofs,
-- LeanOeisProofs/NewFormalization/A003161.lean. The published arithmetic sections
-- are included here to keep the proof independent of external Lean imports.

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Wentao Li.
Authors: Wentao Li

The original statements and Wentao Li's contributions are licensed under Apache 2.0.
The binomial helper and its refinement are adapted from Epoch Research's
LeanOpenProblems-results; their provenance is recorded at the relevant sections
and in the accompanying SOURCE.md. No new license is asserted for those portions.
-/

section
/-!
## Binomial scaling helper from Epoch Research

Adapted from `kazan` and its supporting lemmas in Epoch Research's A141057 solution:
https://github.com/epoch-research/LeanOpenProblems-results/blob/fd09021e79869476ef83cda231312f1a2a89c8d7/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_a141057_supercongruence_conjecture/Submission/Spec.lean

The original source identifies the run as Claude Opus 4.8. Compatibility changes
and integration: Wentao Li. The source supplies this shared helper, while the
A003161 and A003162 target proofs are developed here.
-/

namespace B02R2EpochKazan

open Nat Finset

lemma isUnit_unit_mul {M:Type*}[CommMonoid M](u:Mˣ)(x:M): IsUnit ((u:M)*x) ↔ IsUnit x := by
  constructor
  · intro h; have hx : x = (↑u⁻¹) * ((u:M)*x) := by rw [← mul_assoc]; simp
    rw [hx]; exact (u⁻¹).isUnit.mul h
  · exact fun h => u.isUnit.mul h

lemma US_zero (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) (c : ZMod m) (g : ZMod m → ZMod m)
    (hg : ∀ x : ZMod m, IsUnit x → g ((u:ZMod m) * x) = c * g x)
    (hc : IsUnit (c - 1)) :
    ∑ x : ZMod m, (if IsUnit x then g x else 0) = 0 := by
  set F : ZMod m → ZMod m := fun x => if IsUnit x then g x else 0 with hF
  have htoperm : ∀ x, (MulAction.toPerm u) x = (u:ZMod m) * x := fun x => rfl
  have hreind : ∑ x : ZMod m, F ((u:ZMod m) * x) = ∑ x : ZMod m, F x := by
    have h := Equiv.sum_comp (MulAction.toPerm u) F
    simpa only [htoperm] using h
  have hterm : ∀ x : ZMod m, F ((u:ZMod m) * x) = c * F x := by
    intro x
    by_cases hx : IsUnit x
    · have hux : IsUnit ((u:ZMod m) * x) := u.isUnit.mul hx
      simp only [hF, hx, hux, ite_true]
      exact hg x hx
    · have hux : ¬ IsUnit ((u:ZMod m)*x) := fun h => hx ((isUnit_unit_mul u x).mp h)
      simp only [hF, hx, hux, ite_false, mul_zero]
  have e1 : ∑ x, F ((u:ZMod m)*x) = ∑ x, c * F x := Finset.sum_congr rfl (fun x _ => hterm x)
  have heq : ∑ x, c * F x = ∑ x, F x := by rw [← e1, hreind]
  rw [← Finset.mul_sum] at heq
  have key : (c - 1) * (∑ x, F x) = 0 := by linear_combination heq
  rcases hc with ⟨w, hw⟩
  have hw2 : (w:ZMod m) * (∑ x, F x) = 0 := by rw [hw]; exact key
  have h2 := congrArg (fun t => (↑w⁻¹ : ZMod m) * t) hw2
  simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h2
  exact h2

lemma zmod_mul_inv (m:ℕ)(u:(ZMod m)ˣ)(x:ZMod m)(hx:IsUnit x):
    ((u:ZMod m)*x)⁻¹ = (u:ZMod m)⁻¹ * x⁻¹ := by
  obtain ⟨v, rfl⟩ := hx
  rw [← Units.val_mul u v, ZMod.inv_coe_unit (u*v), ZMod.inv_coe_unit u, ZMod.inv_coe_unit v,
      mul_inv_rev, Units.val_mul]
  ring

lemma US_inv (m:ℕ)[NeZero m](hu2:IsUnit (2:ZMod m)) :
    ∑ x:ZMod m, (if IsUnit x then x⁻¹ else 0) = 0 := by
  set u := hu2.unit with hu
  have huv : (u:ZMod m) = 2 := hu2.unit_spec
  have hmul : (u:ZMod m)⁻¹ * (u:ZMod m) = 1 := by rw [ZMod.inv_coe_unit]; exact u.inv_mul
  have hinvunit : IsUnit ((u:ZMod m)⁻¹) := by rw [ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
  apply US_zero m u ((u:ZMod m)⁻¹) (fun x => x⁻¹)
  · intro x hx; exact zmod_mul_inv m u x hx
  · have hfac : (u:ZMod m)⁻¹ - 1 = (u:ZMod m)⁻¹ * (1 - (u:ZMod m)) := by
      rw [mul_sub, mul_one, hmul]
    rw [hfac]
    refine hinvunit.mul ?_
    rw [huv, show (1:ZMod m) - 2 = -1 by ring]; exact isUnit_one.neg

lemma US_inv2 (m:ℕ)[NeZero m](hu2:IsUnit (2:ZMod m))(hu3:IsUnit (3:ZMod m)) :
    ∑ x:ZMod m, (if IsUnit x then x⁻¹*x⁻¹ else 0) = 0 := by
  set u := hu2.unit with hu
  have huv : (u:ZMod m) = 2 := hu2.unit_spec
  have hmul : (u:ZMod m)⁻¹ * (u:ZMod m) = 1 := by rw [ZMod.inv_coe_unit]; exact u.inv_mul
  have hinvunit : IsUnit ((u:ZMod m)⁻¹) := by rw [ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
  apply US_zero m u ((u:ZMod m)⁻¹*(u:ZMod m)⁻¹) (fun x => x⁻¹*x⁻¹)
  · intro x hx; rw [zmod_mul_inv m u x hx]; ring
  · have hfac : (u:ZMod m)⁻¹*(u:ZMod m)⁻¹ - 1
        = ((u:ZMod m)⁻¹ - 1) * ((u:ZMod m)⁻¹ + 1) := by ring
    rw [hfac]
    refine IsUnit.mul ?_ ?_
    · have h1 : (u:ZMod m)⁻¹ - 1 = (u:ZMod m)⁻¹ * (1 - (u:ZMod m)) := by
        rw [mul_sub, mul_one, hmul]
      rw [h1]; refine hinvunit.mul ?_
      rw [huv, show (1:ZMod m) - 2 = -1 by ring]; exact isUnit_one.neg
    · have h1 : (u:ZMod m)⁻¹ + 1 = (u:ZMod m)⁻¹ * (1 + (u:ZMod m)) := by
        rw [mul_add, mul_one, hmul]
      rw [h1]; refine hinvunit.mul ?_
      rw [huv, show (1:ZMod m) + 2 = 3 by ring]; exact hu3

lemma sum_block {R : Type*} [AddCommMonoid R] (L n : ℕ) (F : ℕ → R) :
    ∑ a ∈ Finset.range (L * n), F a
      = ∑ c ∈ Finset.range L, ∑ r ∈ Finset.range n, F (c * n + r) := by
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun a => (a / n, a % n)) (fun x => x.1 * n + x.2)
  · intro a ha
    simp only [Finset.mem_range] at ha
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ha), Nat.mod_lt _ hn⟩
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_range]
    calc x.1 * n + x.2 < x.1 * n + n := by omega
      _ = (x.1 + 1) * n := by ring
      _ ≤ L * n := Nat.mul_le_mul_right n hx.1
  · intro a ha; exact Nat.div_add_mod' a n
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have hn : 0 < n := by omega
    have h1 : (x.1 * n + x.2) / n = x.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx.2, zero_add]
    have h2 : (x.1 * n + x.2) % n = x.2 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.2]
    exact Prod.ext h1 h2
  · intro a ha; exact congrArg F (Nat.div_add_mod' a n).symm

lemma sum_zmod_eq_sum_range (n:ℕ)[NeZero n](H:ZMod n → ZMod n):
    ∑ x : ZMod n, H x = ∑ r ∈ Finset.range n, H (r:ZMod n) := by
  apply Finset.sum_nbij' (fun x => ZMod.val x) (fun r => (r:ZMod n))
  · intro x _; simp only [Finset.mem_range]; exact ZMod.val_lt x
  · intro r _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro r hr; simp only [Finset.mem_range] at hr; exact ZMod.val_natCast_of_lt hr
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma RED (p s N : ℕ) [NeZero (p^s)] (hp : p.Prime) (hs : 1 ≤ s) (hdvd : p^s ∣ N)
    (g : ZMod (p^s) → ZMod (p^s)) :
    ∑ a ∈ (Finset.range N).filter (fun a => ¬ p ∣ a), g (a : ZMod (p^s))
      = ((N/p^s : ℕ) : ZMod (p^s)) * ∑ x : ZMod (p^s), (if IsUnit x then g x else 0) := by
  have hmpos : 0 < p^s := Nat.pos_of_ne_zero (NeZero.ne (p^s))
  have hpm : p ∣ p^s := dvd_pow_self p (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [Finset.sum_filter, hq, mul_comm (p^s) q, sum_block q (p^s)]
  have hNdiv : (q * p^s) / p^s = q := Nat.mul_div_cancel q hmpos
  rw [hNdiv]
  have hinner : ∀ c, ∑ r ∈ Finset.range (p^s),
        (if ¬p∣(c*(p^s)+r) then g ((c*(p^s)+r : ℕ):ZMod (p^s)) else 0)
      = ∑ x : ZMod (p^s), (if IsUnit x then g x else 0) := by
    intro c
    rw [sum_zmod_eq_sum_range (p^s) (fun x => if IsUnit x then g x else 0)]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_range] at hr
    have hcast : ((c*(p^s)+r : ℕ) : ZMod (p^s)) = (r:ZMod (p^s)) := by
      have hz : ((p^s : ℕ) : ZMod (p^s)) = 0 := ZMod.natCast_self _
      rw [Nat.cast_add, Nat.cast_mul, hz, mul_zero, zero_add]
    have hdiv : (p ∣ (c*(p^s)+r)) ↔ (p ∣ r) := Nat.dvd_add_right (hpm.mul_left c)
    have hunit : IsUnit ((r:ZMod (p^s))) ↔ ¬ p ∣ r := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd
    rw [hcast, if_congr (not_congr hdiv) rfl rfl, if_congr hunit.symm rfl rfl]
  rw [Finset.sum_congr rfl (fun c _ => hinner c), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]

noncomputable def gg (p M : ℕ) : ℕ := ∏ j ∈ (Finset.Icc 1 (M * p)).filter (fun j => ¬ p ∣ j), j

lemma prod_Icc_id_eq_fac : ∀ n : ℕ, ∏ j ∈ Finset.Icc 1 n, j = n ! := by
  intro n; induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

lemma fac_split (p M : ℕ) (hp : 0 < p) : (M * p)! = gg p M * p ^ M * M ! := by
  unfold gg
  have hsplit : (M * p)! = (∏ j ∈ Finset.Icc 1 (M * p), j) := (prod_Icc_id_eq_fac _).symm
  rw [hsplit, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (M * p)) (fun j => ¬ p ∣ j)]
  have hdvd : (∏ j ∈ (Finset.Icc 1 (M * p)).filter (fun j => ¬ ¬ p ∣ j), j) = p ^ M * M ! := by
    have himg : (Finset.Icc 1 (M * p)).filter (fun j => ¬ ¬ p ∣ j)
        = (Finset.Icc 1 M).image (fun i => p * i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, not_not]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        obtain ⟨i, rfl⟩ := hd
        refine ⟨i, ⟨?_, ?_⟩, by ring⟩
        · rcases Nat.eq_zero_or_pos i with h | h
          · simp [h] at h1
          · exact h
        · refine Nat.le_of_mul_le_mul_right ?_ hp
          rw [mul_comm i p]; exact h2
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact Nat.mul_le_mul_right p h2⟩, ⟨i, rfl⟩⟩
    rw [himg, Finset.prod_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp h)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, prod_Icc_id_eq_fac]
    congr 1
    rw [Nat.card_Icc]; simp
  rw [hdvd]; ring

-- F3: the gg ratio identity
lemma F3 (p A B : ℕ) (hp : 0 < p) (hBA : B ≤ A) :
    Nat.choose (A*p) (B*p) * gg p B * gg p (A-B) = Nat.choose A B * gg p A := by
  set L := A - B with hL
  have hAL : A = B + L := by omega
  have hLp : A*p - B*p = L*p := by rw [hL, Nat.sub_mul]
  -- (Ap)! identity
  have h1 : Nat.choose (A*p) (B*p) * (B*p)! * (A*p - B*p)! = (A*p)! :=
    Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hBA)
  rw [hLp] at h1
  -- A! identity
  have h2 : Nat.choose A B * B ! * (A-B)! = A ! :=
    Nat.choose_mul_factorial_mul_factorial hBA
  rw [← hL] at h2
  -- expand factorials
  rw [fac_split p B hp, fac_split p L hp, fac_split p A hp] at h1
  -- h1 : choose(Ap)(Bp) * (gg B * p^B * B!) * (gg L * p^L * L!) = gg A * p^A * A!
  -- substitute A! = choose A B * B! * L!
  rw [← h2] at h1
  -- p^A = p^B * p^L  (A = B+L)
  have hpow : p^A = p^B * p^L := by rw [hAL, pow_add]
  rw [hpow] at h1
  -- now cancel by casting to ℤ
  have hKn : 0 < p^B * p^L * (B ! * L !) := by positivity
  have hK : (0:ℤ) < ((p^B * p^L * (B ! * L !) : ℕ):ℤ) := by exact_mod_cast hKn
  have h1z : ((Nat.choose (A*p) (B*p) * gg p B * gg p L : ℕ):ℤ)
        * ((p^B * p^L * (B ! * L !) : ℕ):ℤ)
      = ((Nat.choose A B * gg p A : ℕ):ℤ) * ((p^B * p^L * (B ! * L !) : ℕ):ℤ) := by
    have h1z' := congrArg (Nat.cast : ℕ → ℤ) h1
    push_cast at h1z' ⊢
    linear_combination h1z'
  have := mul_right_cancel₀ (ne_of_gt hK) h1z
  exact_mod_cast this

lemma gg_add (p B L : ℕ) :
    gg p (B + L) = gg p B * ∏ a ∈ (Finset.Icc 1 (L * p)).filter (fun a => ¬ p ∣ a), (B * p + a) := by
  unfold gg
  have hexp : (B+L)*p = B*p + L*p := by ring
  have e1 : Finset.Icc 1 (B*p) = Finset.Ioc 0 (B*p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have e2 : Finset.Icc 1 ((B+L)*p) = Finset.Ioc 0 ((B+L)*p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : Finset.Icc 1 ((B+L)*p) = Finset.Icc 1 (B*p) ∪ Finset.Ioc (B*p) ((B+L)*p) := by
    rw [e1, e2, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by nlinarith)]
  have hdisj : Disjoint (Finset.Icc 1 (B*p)) (Finset.Ioc (B*p) ((B+L)*p)) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
  rw [hsplit, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  congr 1
  refine Finset.prod_nbij' (fun j => j - B*p) (fun a => B*p + a) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd; apply hj.2
    have hje : B*p + (j - B*p) = j := by omega
    rw [← hje]; exact (dvd_mul_left p B).add hd
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd; exact ha.2 ((Nat.dvd_add_right (dvd_mul_left p B)).mp hd)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ioc] at hj; omega
  · intro a ha; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ioc] at hj; omega

lemma isUnit_two_zmod (p s:ℕ)[NeZero (p^s)](hp:p.Prime)(hp5:5≤p) : IsUnit (2:ZMod (p^s)) := by
  have h2 : ((2:ℕ):ZMod (p^s)) = 2 := by norm_num
  rw [← h2, ZMod.isUnit_iff_coprime]
  exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right s

lemma isUnit_three_zmod (p s:ℕ)[NeZero (p^s)](hp:p.Prime)(hp5:5≤p) : IsUnit (3:ZMod (p^s)) := by
  have h3 : ((3:ℕ):ZMod (p^s)) = 3 := by norm_num
  rw [← h3, ZMod.isUnit_iff_coprime]
  exact ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_right s

lemma sumAinv (p s N : ℕ) [NeZero (p^s)] (hp : p.Prime) (hp5:5≤p) (hs : 1 ≤ s) (hdvd : p^s ∣ N) :
    ∑ a ∈ (Finset.range N).filter (fun a => ¬ p ∣ a), ((a : ZMod (p^s)))⁻¹ = 0 := by
  rw [RED p s N hp hs hdvd (fun x => x⁻¹), US_inv (p^s) (isUnit_two_zmod p s hp hp5), mul_zero]

lemma sumAinv2 (p s N : ℕ) [NeZero (p^s)] (hp : p.Prime) (hp5:5≤p) (hs : 1 ≤ s) (hdvd : p^s ∣ N) :
    ∑ a ∈ (Finset.range N).filter (fun a => ¬ p ∣ a), ((a : ZMod (p^s)))⁻¹ * ((a : ZMod (p^s)))⁻¹ = 0 := by
  rw [RED p s N hp hs hdvd (fun x => x⁻¹*x⁻¹),
      US_inv2 (p^s) (isUnit_two_zmod p s hp hp5) (isUnit_three_zmod p s hp hp5), mul_zero]

-- generalized product inverse for two units
lemma zmod_mul_inv' (m:ℕ)(a b:ZMod m)(ha:IsUnit a)(hb:IsUnit b): (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  obtain ⟨u,rfl⟩ := ha; obtain ⟨v,rfl⟩ := hb
  rw [← Units.val_mul, ZMod.inv_coe_unit (u*v), ZMod.inv_coe_unit u, ZMod.inv_coe_unit v,
      mul_inv_rev, Units.val_mul]; ring

-- product of inverses = inverse of product, for units
lemma prod_zmod_inv (m:ℕ)(t:Finset ℕ)(f:ℕ→ZMod m)(hf:∀a∈t, IsUnit (f a)):
    (∏ a ∈ t, f a)⁻¹ = ∏ a ∈ t, (f a)⁻¹ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.prod_insert ha₀, Finset.prod_insert ha₀,
        zmod_mul_inv' m _ _ (hf a₀ (Finset.mem_insert_self _ _))
          (Finset.prod_induction f IsUnit (fun _ _ => IsUnit.mul) isUnit_one
            (fun a ha => hf a (Finset.mem_insert_of_mem ha))),
        ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))]

-- key2: (∑ x)^2 = ∑ x^2 + 2 * ∑_{pairs} ∏ x
lemma key2 {R:Type*}[CommRing R](s:Finset ℕ)(x:ℕ→R):
    (∑ a ∈ s, x a)^2 = ∑ a ∈ s, (x a)^2 + 2 * ∑ t ∈ s.powersetCard 2, ∏ a ∈ t, x a := by
  classical
  induction s using Finset.induction with
  | empty => rw [show (∅:Finset ℕ).powersetCard 2 = ∅ by rw [Finset.powersetCard_eq_empty]; norm_num]; simp
  | insert a₀ s ha₀ ih =>
    have hinj : ∀ c ∈ s.powersetCard 1, ∀ d ∈ s.powersetCard 1,
        insert a₀ c = insert a₀ d → c = d := by
      intro c hc d hd hcd
      have hc' : a₀ ∉ c := fun h => ha₀ ((Finset.mem_powersetCard.mp hc).1 h)
      have hd' : a₀ ∉ d := fun h => ha₀ ((Finset.mem_powersetCard.mp hd).1 h)
      rw [← Finset.erase_insert hc', ← Finset.erase_insert hd', hcd]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a₀)) := by
      rw [Finset.disjoint_left]; intro c hc hc2
      simp only [Finset.mem_image] at hc2
      obtain ⟨d, hd, rfl⟩ := hc2
      have hsub := (Finset.mem_powersetCard.mp hc).1
      exact ha₀ (hsub (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀,
        Finset.powersetCard_succ_insert ha₀, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∀ c ∈ s.powersetCard 1, ∏ a ∈ insert a₀ c, x a = x a₀ * ∏ a ∈ c, x a := by
      intro c hc
      have : a₀ ∉ c := fun h => ha₀ ((Finset.mem_powersetCard.mp hc).1 h)
      rw [Finset.prod_insert this]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hpc1 : ∑ c ∈ s.powersetCard 1, ∏ a ∈ c, x a = ∑ c ∈ s, x c := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      apply Finset.sum_congr rfl; intro c _; simp
    rw [hpc1]
    linear_combination ih

lemma zmod_unit_mul_inv (m:ℕ)(b:ZMod m)(hb:IsUnit b): b*b⁻¹=1 := by
  obtain ⟨u,rfl⟩ := hb; rw [ZMod.inv_coe_unit]; exact u.mul_inv

lemma prod_compl_eq (m:ℕ)(𝒜 t:Finset ℕ)(f:ℕ→ZMod m)(ht:t⊆𝒜)
    (hunit:∀a∈t, IsUnit (f a)) :
    ∏ a ∈ 𝒜 \ t, f a = (∏ a ∈ 𝒜, f a) * (∏ a ∈ t, f a)⁻¹ := by
  have hB : IsUnit (∏ a ∈ t, f a) :=
    Finset.prod_induction f IsUnit (fun _ _ => IsUnit.mul) isUnit_one hunit
  have hkey := Finset.prod_sdiff ht (f := f)
  calc ∏ a ∈ 𝒜 \ t, f a
      = (∏ a ∈ 𝒜 \ t, f a) * ((∏ a ∈ t, f a) * (∏ a ∈ t, f a)⁻¹) := by
        rw [zmod_unit_mul_inv m _ hB, mul_one]
    _ = (∏ a ∈ 𝒜, f a) * (∏ a ∈ t, f a)⁻¹ := by rw [← mul_assoc, hkey]

-- FACT-T2 : p^s ∣ e2
lemma dvd_e2 (p s L : ℕ) [NeZero (p^s)] (hp:p.Prime)(hp5:5≤p)(hs:1≤ s)(hdvd:p^s ∣ L*p) :
    (p:ℤ)^s ∣ ∑ t ∈ ((Finset.range (L*p)).filter (fun a => ¬ p ∣ a)).powersetCard 2,
        ∏ a ∈ ((Finset.range (L*p)).filter (fun a => ¬ p ∣ a)) \ t, (a:ℤ) := by
  set 𝒜 := (Finset.range (L*p)).filter (fun a => ¬ p ∣ a) with h𝒜
  have hunitA : ∀ a ∈ 𝒜, IsUnit ((a:ZMod (p^s))) := by
    intro a ha
    rw [h𝒜, Finset.mem_filter, Finset.mem_range] at ha
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr ha.2
  rw [show ((p:ℤ)^s) = ((p^s:ℕ):ℤ) by push_cast; ring,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  -- reduce each term
  set D₀ := ∏ a ∈ 𝒜, ((a:ZMod (p^s))) with hD₀
  have hstep : ∀ t ∈ 𝒜.powersetCard 2, ∏ a ∈ 𝒜 \ t, ((a:ZMod (p^s)))
      = D₀ * ∏ a ∈ t, ((a:ZMod (p^s)))⁻¹ := by
    intro t ht
    have hts : t ⊆ 𝒜 := (Finset.mem_powersetCard.mp ht).1
    rw [prod_compl_eq (p^s) 𝒜 t _ hts (fun a ha => hunitA a (hts ha)),
        prod_zmod_inv (p^s) t _ (fun a ha => hunitA a (hts ha))]
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  -- now show ∑_t ∏_{a∈t}(↑a)⁻¹ = 0
  have hdoubling : (2:ZMod (p^s)) * ∑ t ∈ 𝒜.powersetCard 2, ∏ a ∈ t, ((a:ZMod (p^s)))⁻¹ = 0 := by
    have hk := key2 𝒜 (fun a => ((a:ZMod (p^s)))⁻¹)
    have hS1 : ∑ a ∈ 𝒜, ((a:ZMod (p^s)))⁻¹ = 0 := sumAinv p s (L*p) hp hp5 hs hdvd
    have hS2 : ∑ a ∈ 𝒜, (((a:ZMod (p^s)))⁻¹)^2 = 0 := by
      have := sumAinv2 p s (L*p) hp hp5 hs hdvd
      rw [← this]; apply Finset.sum_congr rfl; intro a _; rw [sq]
    rw [hS1, hS2] at hk
    linear_combination -hk
  have h2u : IsUnit (2:ZMod (p^s)) := isUnit_two_zmod p s hp hp5
  rcases h2u with ⟨w, hw⟩
  have : (w:ZMod (p^s)) * ∑ t ∈ 𝒜.powersetCard 2, ∏ a ∈ t, ((a:ZMod (p^s)))⁻¹ = 0 := by
    rw [hw]; exact hdoubling
  have h3 := congrArg (fun z => (↑w⁻¹:ZMod (p^s)) * z) this
  simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h3
  rw [h3, mul_zero]

lemma neg_zmod_inv (m:ℕ)(y:ZMod m)(hy:IsUnit y): (-y)⁻¹ = -(y⁻¹) := by
  have h1 : (-y) * (-(y⁻¹)) = 1 := by rw [neg_mul_neg]; exact zmod_unit_mul_inv m y hy
  have hu : IsUnit (-y) := hy.neg
  calc (-y)⁻¹ = (-y)⁻¹ * ((-y)*(-(y⁻¹))) := by rw [h1, mul_one]
    _ = ((-y)⁻¹ * (-y)) * (-(y⁻¹)) := by ring
    _ = 1 * (-(y⁻¹)) := by rw [mul_comm ((-y)⁻¹) (-y), zmod_unit_mul_inv m _ hu]
    _ = -(y⁻¹) := by rw [one_mul]

lemma dvd_T1 (p s L : ℕ) [NeZero (p^s)] (hp:p.Prime)(hp5:5≤p)(hs:1≤ s)(hdvd:p^s ∣ L*p) :
    (p:ℤ)^(2*s) ∣ ∑ c ∈ ((Finset.range (L*p)).filter (fun a => ¬ p ∣ a)),
        ∏ a ∈ ((Finset.range (L*p)).filter (fun a => ¬ p ∣ a)).erase c, (a:ℤ) := by
  set 𝒜 := (Finset.range (L*p)).filter (fun a => ¬ p ∣ a) with h𝒜
  set Lp := L*p with hLp
  have hmem : ∀ c, c ∈ 𝒜 ↔ (c < Lp ∧ ¬ p ∣ c) := by
    intro c; rw [h𝒜, Finset.mem_filter, Finset.mem_range]
  have hpLp : p ∣ Lp := dvd_mul_left p L
  have hge1 : ∀ c ∈ 𝒜, 1 ≤ c := by
    intro c hc; rw [hmem] at hc
    rcases Nat.eq_zero_or_pos c with h|h
    · exact absurd (h ▸ dvd_zero p) hc.2
    · exact h
  have hunitA : ∀ a ∈ 𝒜, IsUnit ((a:ZMod (p^s))) := by
    intro a ha
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr ((hmem a).mp ha).2
  have hσmem : ∀ c ∈ 𝒜, Lp - c ∈ 𝒜 := by
    intro c hc
    have hc1 := hge1 c hc
    rw [hmem] at hc ⊢
    refine ⟨by omega, ?_⟩
    intro hd
    have hcle : c ≤ Lp := by omega
    have hdc : p ∣ c := by
      have := Nat.dvd_sub hpLp hd
      rwa [Nat.sub_sub_self hcle] at this
    exact hc.2 hdc
  have hσne : ∀ c ∈ 𝒜, Lp - c ≠ c := by
    intro c hc heq
    have hc1 := hge1 c hc
    rw [hmem] at hc
    have h2c : 2 * c = Lp := by omega
    have hpc : p ∣ 2 * c := h2c ▸ hpLp
    rcases (hp.dvd_mul.mp hpc) with h | h
    · rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at h; omega
    · exact hc.2 h
  have hset : ∀ c, (𝒜.erase c).erase (Lp-c) = 𝒜 \ {c, Lp - c} := by
    intro c; ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hset2 : ∀ c, (𝒜.erase (Lp-c)).erase c = 𝒜 \ {c, Lp - c} := by
    intro c; ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  set T1 := ∑ c ∈ 𝒜, ∏ a ∈ 𝒜.erase c, (a:ℤ) with hT1
  set U := ∑ c ∈ 𝒜, ∏ a ∈ 𝒜 \ {c, Lp - c}, (a:ℤ) with hU
  have hsplit : ∀ c ∈ 𝒜, ∏ a ∈ 𝒜.erase c, (a:ℤ)
      = ((Lp - c : ℕ):ℤ) * ∏ a ∈ 𝒜 \ {c, Lp - c}, (a:ℤ) := by
    intro c hc
    have hσc : Lp - c ∈ 𝒜.erase c := Finset.mem_erase.mpr ⟨hσne c hc, hσmem c hc⟩
    rw [← Finset.mul_prod_erase (𝒜.erase c) (fun a => (a:ℤ)) hσc, hset c]
  have hsplit2 : ∀ c ∈ 𝒜, ∏ a ∈ 𝒜.erase (Lp-c), (a:ℤ)
      = (c:ℤ) * ∏ a ∈ 𝒜 \ {c, Lp - c}, (a:ℤ) := by
    intro c hc
    have hcmem : c ∈ 𝒜.erase (Lp-c) := Finset.mem_erase.mpr ⟨(hσne c hc).symm, hc⟩
    rw [← Finset.mul_prod_erase (𝒜.erase (Lp-c)) (fun a => (a:ℤ)) hcmem, hset2 c]
  have hrei : ∑ c ∈ 𝒜, ∏ a ∈ 𝒜.erase (Lp - c), (a:ℤ) = T1 := by
    rw [hT1]
    refine Finset.sum_nbij' (fun c => Lp - c) (fun c => Lp - c) hσmem hσmem ?_ ?_ ?_
    · intro c hc; have := hge1 c hc; rw [hmem] at hc; omega
    · intro c hc; have := hge1 c hc; rw [hmem] at hc; omega
    · intro c hc; rfl
  have h2T1 : 2 * T1 = (Lp:ℤ) * U := by
    have hsum : 2 * T1 = ∑ c ∈ 𝒜, (∏ a ∈ 𝒜.erase c, (a:ℤ) + ∏ a ∈ 𝒜.erase (Lp-c), (a:ℤ)) := by
      rw [Finset.sum_add_distrib, ← hT1, hrei]; ring
    rw [hsum, hU, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hsplit c hc, hsplit2 c hc, ← add_mul]
    have hc1 := hge1 c hc
    have hcle : c ≤ Lp := by rw [hmem] at hc; omega
    have hcast : ((Lp - c : ℕ):ℤ) + (c:ℤ) = (Lp:ℤ) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast]
  -- p^s ∣ U
  have hpU : (p:ℤ)^s ∣ U := by
    rw [show ((p:ℤ)^s)=((p^s:ℕ):ℤ) by push_cast;ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hU]
    push_cast
    set D₀ := ∏ a ∈ 𝒜, ((a:ZMod (p^s))) with hD₀
    have hLpzero : ((Lp:ℕ):ZMod (p^s)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact hdvd
    have hstepU : ∀ c ∈ 𝒜, ∏ a ∈ 𝒜 \ {c, Lp - c}, ((a:ZMod (p^s)))
        = - (D₀ * (((c:ZMod (p^s)))⁻¹ * ((c:ZMod (p^s)))⁻¹)) := by
      intro c hc
      have hpair : ({c, Lp - c} : Finset ℕ) ⊆ 𝒜 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [hc, hσmem c hc]
      have hunits : ∀ a ∈ ({c, Lp-c}:Finset ℕ), IsUnit ((a:ZMod (p^s))) :=
        fun a ha => hunitA a (hpair ha)
      rw [prod_compl_eq (p^s) 𝒜 _ (fun a => (a:ZMod (p^s))) hpair hunits,
          Finset.prod_pair (hσne c hc).symm]
      have hcle : c ≤ Lp := by have := hge1 c hc; rw [hmem] at hc; omega
      have hnegc : ((Lp - c : ℕ):ZMod (p^s)) = -((c:ZMod (p^s))) := by
        rw [Nat.cast_sub hcle, hLpzero, zero_sub]
      rw [hnegc, zmod_mul_inv' (p^s) _ _ (hunitA c hc) ((hunitA c hc).neg),
          neg_zmod_inv (p^s) _ (hunitA c hc)]
      ring
    rw [Finset.sum_congr rfl hstepU, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have : ∑ c ∈ 𝒜, ((c:ZMod (p^s)))⁻¹ * ((c:ZMod (p^s)))⁻¹ = 0 :=
      sumAinv2 p s Lp hp hp5 hs hdvd
    rw [this, mul_zero, neg_zero]
  -- combine
  have hpLpZ : (p:ℤ)^s ∣ (Lp:ℤ) := by
    rw [show ((p:ℤ)^s)=((p^s:ℕ):ℤ) by push_cast;ring]; exact_mod_cast hdvd
  have hpow2 : (p:ℤ)^(2*s) ∣ 2 * T1 := by
    rw [h2T1, two_mul, pow_add]
    exact mul_dvd_mul hpLpZ hpU
  -- divide out the 2
  have hcop : Nat.Coprime (p^(2*s)) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega))
  have hcopZ : IsCoprime ((p:ℤ)^(2*s)) (2:ℤ) := by
    have := (Nat.isCoprime_iff_coprime).mpr hcop
    push_cast at this; exact this
  exact hcopZ.dvd_of_dvd_mul_left hpow2
lemma prod_const_add_expand (s:Finset ℕ)(y:ℤ):
    ∏ a ∈ s, (y + (a:ℤ))
      = ∑ k ∈ Finset.range (s.card+1), y^k * ∑ t ∈ s.powersetCard k, ∏ a ∈ s\t, (a:ℤ) := by
  rw [Finset.prod_add (fun _ : ℕ => y) (fun a : ℕ => (a:ℤ)) s, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

lemma dvd_Delta (p L B : ℕ) (hp:p.Prime)(hp5:5≤p) :
    (p:ℤ)^(3 + 3*min (padicValNat p B) (padicValNat p L)) ∣
      (∏ a ∈ (Finset.range (L*p)).filter (fun a => ¬ p ∣ a), ((B*p:ℤ) + (a:ℤ))
       - ∏ a ∈ (Finset.range (L*p)).filter (fun a => ¬ p ∣ a), (a:ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · subst hB0; simp
  set 𝒜 := (Finset.range (L*p)).filter (fun a => ¬ p ∣ a) with h𝒜
  set vB := padicValNat p B with hvB
  set vL := padicValNat p L with hvL
  set w := min vB vL with hw
  set s := vL + 1 with hs
  have : NeZero (p^s) := ⟨pow_ne_zero s hp.pos.ne'⟩
  have hdvdLp : p^s ∣ L*p := by
    rcases Nat.eq_zero_or_pos L with hL0|hLpos
    · subst hL0; simp
    · have hval : padicValNat p (L*p) = s := by
        rw [padicValNat.mul (by omega) (by omega), hs, hvL, padicValNat.self hp.one_lt]
      rw [← hval]; exact pow_padicValNat_dvd
  have hpB : (p:ℤ)^vB ∣ (B:ℤ) := by rw [hvB]; exact_mod_cast pow_padicValNat_dvd
  have hpBP : (p:ℤ)^(vB+1) ∣ (B*p:ℤ) := by
    rw [pow_succ]; exact mul_dvd_mul hpB (dvd_refl _)
  have hpBP3 : (p:ℤ)^(3*(vB+1)) ∣ (B*p:ℤ)^3 := by
    rw [mul_comm 3 (vB+1), pow_mul]; exact pow_dvd_pow_of_dvd hpBP 3
  have hpc1eq : (∑ t ∈ 𝒜.powersetCard 1, ∏ a ∈ 𝒜\t, (a:ℤ))
      = ∑ c ∈ 𝒜, ∏ a ∈ 𝒜.erase c, (a:ℤ) := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    apply Finset.sum_congr rfl; intro c _; rw [Finset.erase_eq]; rfl
  have hpF1 : (p:ℤ)^(2*s) ∣ (∑ t ∈ 𝒜.powersetCard 1, ∏ a ∈ 𝒜\t, (a:ℤ)) := by
    rw [hpc1eq]; exact dvd_T1 p s L hp hp5 (by omega) hdvdLp
  have hpF2 : (p:ℤ)^s ∣ (∑ t ∈ 𝒜.powersetCard 2, ∏ a ∈ 𝒜\t, (a:ℤ)) :=
    dvd_e2 p s L hp hp5 (by omega) hdvdLp
  rw [prod_const_add_expand 𝒜 (B*p:ℤ), Finset.sum_range_succ']
  have hF0 : (B*p:ℤ)^0 * (∑ t ∈ 𝒜.powersetCard 0, ∏ a ∈ 𝒜\t, (a:ℤ)) = ∏ a ∈ 𝒜, (a:ℤ) := by
    rw [pow_zero, one_mul]; simp [Finset.powersetCard_zero]
  rw [hF0, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k _
  have hmul : ∀ (A C : ℕ) (x y : ℤ), (p:ℤ)^A ∣ x → (p:ℤ)^C ∣ y →
      (3+3*w) ≤ A + C → (p:ℤ)^(3+3*w) ∣ x * y := by
    intro A C x y hx hy hle
    have h1 : (p:ℤ)^(A+C) ∣ x*y := by rw [pow_add]; exact mul_dvd_mul hx hy
    exact dvd_trans (pow_dvd_pow (p:ℤ) hle) h1
  obtain _ | _ | k := k
  · rw [show (0:ℕ)+1 = 1 by rfl, pow_one]
    exact hmul (vB+1) (2*s) _ _ hpBP hpF1 (by omega)
  · rw [show (1:ℕ)+1 = 2 by rfl]
    refine hmul (2*(vB+1)) s _ _ ?_ hpF2 (by omega)
    rw [mul_comm 2 (vB+1), pow_mul]; exact pow_dvd_pow_of_dvd hpBP 2
  · refine hmul (3*(vB+1)) 0 _ _ ?_ (one_dvd _) (by omega)
    exact dvd_trans hpBP3 (pow_dvd_pow _ (by omega))

lemma kazan (p A B : ℕ) (hp:p.Prime)(hp5:5≤p)(hBA:B≤A) :
    (p:ℤ)^(padicValNat p (A.choose B) + (3 + 3*min (padicValNat p B) (padicValNat p (A-B))))
      ∣ ((A*p).choose (B*p) : ℤ) - (A.choose B : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set L := A - B with hL
  have hAe : A = B + L := by omega
  set 𝒜 := (Finset.range (L*p)).filter (fun a => ¬ p ∣ a) with h𝒜
  have hpLp : p ∣ L*p := dvd_mul_left p L
  have hIR : (Finset.Icc 1 (L*p)).filter (fun a => ¬p∣a) = 𝒜 := by
    rw [h𝒜]; ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1,h2⟩,hd⟩
      refine ⟨?_,hd⟩
      rcases lt_or_eq_of_le h2 with h|h
      · exact h
      · exact absurd (h ▸ hpLp) hd
    · rintro ⟨h1,hd⟩
      refine ⟨⟨?_,by omega⟩,hd⟩
      rcases Nat.eq_zero_or_pos x with h|h
      · exact absurd (h ▸ dvd_zero p) hd
      · exact h
  -- ℕ identities
  have hF3 := F3 p A B hp.pos hBA
  have hF2 := gg_add p B L
  rw [← hAe] at hF2
  -- gg L = ∏_𝒜 (nat)
  have hggL : gg p L = ∏ a ∈ 𝒜, a := by unfold gg; rw [hIR]
  have hggP : (∏ a ∈ (Finset.Icc 1 (L*p)).filter (fun a=>¬p∣a), (B*p+a))
      = ∏ a ∈ 𝒜, (B*p + a) := by rw [hIR]
  rw [← hL] at hF3
  -- cancel gg B in ℤ
  set c := ((A*p).choose (B*p) : ℤ) with hc
  set d := (A.choose B : ℤ) with hd
  set D₀ := ∏ a ∈ 𝒜, (a:ℤ) with hD₀
  set P := ∏ a ∈ 𝒜, ((B:ℤ)*p + (a:ℤ)) with hP
  have hggBpos : 0 < gg p B := by
    rw [gg]; apply Finset.prod_pos; intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi; omega
  -- from F3 & F2 : c * ggL = d * P'  (cancel ggB)
  have hcD0 : c * D₀ = d * P := by
    have hF3z : c * (gg p B : ℤ) * (gg p L : ℤ) = d * (gg p A : ℤ) := by
      rw [hc, hd]; exact_mod_cast hF3
    have hF2z : (gg p A : ℤ) = (gg p B : ℤ) * P := by
      have h2 : (gg p A : ℤ) = (gg p B : ℤ) * ∏ a ∈ 𝒜, ((B*p + a : ℕ):ℤ) := by
        rw [hIR] at hF2; exact_mod_cast hF2
      rw [h2, hP]; push_cast; rfl
    rw [hF2z] at hF3z
    have hggLz : (gg p L : ℤ) = D₀ := by rw [hggL, hD₀]; push_cast; rfl
    rw [hggLz] at hF3z
    -- hF3z : c * ggB * D₀ = d * (ggB * P)
    have hggBne : (gg p B : ℤ) ≠ 0 := by exact_mod_cast hggBpos.ne'
    have hcancel : (gg p B : ℤ) * (c * D₀) = (gg p B : ℤ) * (d * P) := by
      ring_nf; ring_nf at hF3z; linarith [hF3z]
    exact mul_left_cancel₀ hggBne hcancel
  -- Δ divisibility
  have hΔ : (p:ℤ)^(3 + 3*min (padicValNat p B) (padicValNat p L)) ∣ (P - D₀) := by
    have := dvd_Delta p L B hp hp5
    rw [← h𝒜] at this
    -- this : ... ∣ (∏_𝒜 (B*p+a) - ∏_𝒜 a) = P - D₀
    exact this
  -- p^vd ∣ d
  have hvd : (p:ℤ)^(padicValNat p (A.choose B)) ∣ d := by
    rw [hd]; exact_mod_cast pow_padicValNat_dvd
  -- (c-d)*D₀ = d*(P-D₀)
  have hkey : (c - d) * D₀ = d * (P - D₀) := by
    have := hcD0; ring_nf; ring_nf at this; linarith [this]
  -- p^N ∣ d*(P-D₀)
  have hNdvd : (p:ℤ)^(padicValNat p (A.choose B) + (3 + 3*min (padicValNat p B) (padicValNat p L)))
      ∣ d * (P - D₀) := by rw [pow_add]; exact mul_dvd_mul hvd hΔ
  rw [← hkey] at hNdvd
  -- cancel D₀ (coprime to p)
  have hcopD0 : IsCoprime ((p:ℤ)^(padicValNat p (A.choose B) + (3 + 3*min (padicValNat p B) (padicValNat p L)))) D₀ := by
    apply IsCoprime.pow_left
    rw [hD₀]
    apply IsCoprime.prod_right
    intro a ha
    rw [h𝒜, Finset.mem_filter, Finset.mem_range] at ha
    exact Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr ha.2)
  have := hcopD0.dvd_of_dvd_mul_right hNdvd
  rw [hL] at this ⊢
  exact this



end B02R2EpochKazan
end


/-! The seventh-power block and its degree-specific coefficients extend the proof
of A361889 by @Medrov. https://github.com/lefttosolve2/open-math-agents/pull/50874 -/

namespace OMA.S_oeis_a361892

open Polynomial Finset

noncomputable section

/-!
## Proof of OEIS A361891: `S 1 n ∣ S 7 n`

We prove a stronger general theorem: for all `n m : ℕ` with `m ≤ n` and all `a b : ℕ`
with `1 ≤ a` and `1 ≤ b`,
`(n.choose m : ℤ) ∣ ∑ k ∈ Icc 1 m, (C(n, k)^a * C(n, k - 1)^b - C(n, k)^b * C(n, k - 1)^a)`.

The proof lifts to `q`-binomial coefficients in `ℤ[X]`, where `qBinom n m` factors into a
squarefree product of cyclotomic polynomials `∏_{2 ≤ d ≤ n, n % d < m % d} Φ_d(X)`.
At any primitive `d`-th root of unity `ζ ∈ ℂ` with `n % d < m % d`, the `q`-Lucas theorem
splits the sequence `k ↦ qBinom n k (ζ)` into palindromic blocks separated by zeros, forcing
every antisymmetric adjacent-pair sum up to `m` to vanish at `ζ`. Thus `Φ_d(X)` divides the
polynomial sum in `ℚ[X]` for each such `d`; coprimality of distinct cyclotomic polynomials
and monicity of `qBinom n m` yield divisibility in `ℤ[X]`. Evaluating at `X = 1` gives the
integer divisibility, from which `S 1 n ∣ S r n` follows for every odd `r` (in particular `r = 7`).
-/

private def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      simp [qBinom, qBinom_eq_zero_of_lt h1, qBinom_eq_zero_of_lt h2]

private lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

private lemma eval_one_qBinom : ∀ n k : ℕ, (qBinom n k).eval 1 = (n.choose k : ℤ)
  | n, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
      simp only [qBinom, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        eval_one_qBinom n (k + 1), eval_one_qBinom n k, Nat.choose_succ_succ, Nat.cast_add]
      ring

private def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

private def qFact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qInt (i + 1)

private lemma qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  simp only [qInt, sum_range_add, Finset.mul_sum, pow_add]

private lemma eval_one_qInt (n : ℕ) : (qInt n).eval 1 = (n : ℤ) := by
  simp [qInt]

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 := by
  intro h
  have h1 : (qFact n).eval 1 = 0 := by rw [h, eval_zero]
  have h2 : (qFact n).eval 1 = ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) := by
    simp [qFact, eval_prod, eval_one_qInt]
  rw [h2] at h1
  have hpos : (0 : ℤ) < ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) :=
    Finset.prod_pos fun i _ => by positivity
  omega

private lemma qFact_mul_qBinom :
    ∀ n k : ℕ, k ≤ n → qFact k * qFact (n - k) * qBinom n k = qFact n
  | n, 0, _ => by simp [qFact, qBinom]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hkn : k = n := by omega
        subst hkn
        simp [qBinom_self, qFact]
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := qFact_mul_qBinom n (k + 1) hk1
        have ih2 := qFact_mul_qBinom n k hk0
        rw [hsub1]
        have hfk : qFact (k + 1) = qFact k * qInt (k + 1) := by
          simp [qFact, prod_range_succ]
        have hfnk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          rw [hsub2, qFact, prod_range_succ, ← qFact]
        have hfn1 : qFact (n + 1) = qFact n * qInt (n + 1) := by
          simp [qFact, prod_range_succ]
        have hadd : qInt (n - k) + X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          rw [← qInt_add]
          congr 1
          omega
        calc qFact (k + 1) * qFact (n - k) * qBinom (n + 1) (k + 1)
            = qFact (k + 1) * qFact (n - k) * qBinom n (k + 1) +
                X ^ (n - k) * (qFact (k + 1) * qFact (n - k) * qBinom n k) := by
                  simp only [qBinom]; ring
          _ = qInt (n - k) * (qFact (k + 1) * qFact (n - (k + 1)) * qBinom n (k + 1)) +
                X ^ (n - k) * qInt (k + 1) * (qFact k * qFact (n - k) * qBinom n k) := by
                  conv_lhs =>
                    arg 1; rw [hfnk]
                  conv_lhs =>
                    arg 2; rw [hfk]
                  ring
          _ = (qInt (n - k) + X ^ (n - k) * qInt (k + 1)) * qFact n := by
                  rw [ih1, ih2]; ring
          _ = qFact (n + 1) := by rw [hadd, hfn1]; ring

private lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qFact_mul_qBinom n (n - k) (Nat.sub_le n k)
  have h2 := qFact_mul_qBinom n k hk
  rw [Nat.sub_sub_self hk] at h1
  have h3 : (qFact k * qFact (n - k)) * qBinom n (n - k) =
      (qFact k * qFact (n - k)) * qBinom n k := by
    calc (qFact k * qFact (n - k)) * qBinom n (n - k)
        = qFact (n - k) * qFact k * qBinom n (n - k) := by ring
      _ = qFact n := h1
      _ = (qFact k * qFact (n - k)) * qBinom n k := h2.symm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k))) h3

private lemma qInt_eq_prod_cyclotomic (n : ℕ) (hn : 0 < n) :
    qInt n = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ :=
  (prod_cyclotomic_eq_geom_sum hn ℤ).symm

private lemma div_succ_eq (N d : ℕ) (hd : 0 < d) :
    (N + 1) / d = N / d + if d ∣ N + 1 then 1 else 0 := by
  by_cases h : d ∣ N + 1
  · rw [if_pos h]
    rcases h with ⟨q, hq⟩
    rcases q with _ | q
    · simp at hq
    · have h1 : (N + 1) / d = q + 1 := by rw [hq, Nat.mul_div_cancel_left (q + 1) hd]
      have h2 : N = d * q + (d - 1) := by
        have : d * (q + 1) = d * q + d := by ring
        omega
      have h3 : N / d = q := by
        rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
      omega
  · rw [if_neg h]
    have hmod : (N + 1) % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have h1 := Nat.div_add_mod N d
    have h2 := Nat.div_add_mod (N + 1) d
    have hlt1 := Nat.mod_lt N hd
    have hlt2 := Nat.mod_lt (N + 1) hd
    have hdiv : N / d = (N + 1) / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : d * (N / d + 1) ≤ d * ((N + 1) / d) := Nat.mul_le_mul_left d hlt
        rw [mul_add, mul_one] at hle
        omega
      · have hle : d * ((N + 1) / d + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d hgt
        rw [mul_add, mul_one] at hle
        omega
    omega

private lemma qFact_eq_prod_cyclotomic :
    ∀ N : ℕ, qFact N = ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d)
  | 0 => by simp [qFact]
  | N + 1 => by
      have ih := qFact_eq_prod_cyclotomic N
      rw [qFact, prod_range_succ, ← qFact, ih, qInt_eq_prod_cyclotomic (N + 1) (Nat.succ_pos N)]
      have hsub : (N + 1).divisors.erase 1 = (Icc 2 (N + 1)).filter (fun d => d ∣ N + 1) := by
        ext d
        simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hd1, hdvd, _⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos N)
          have hdle : d ≤ N + 1 := Nat.le_of_dvd (Nat.succ_pos N) hdvd
          exact ⟨⟨by omega, hdle⟩, hdvd⟩
        · rintro ⟨⟨hd2, _⟩, hdvd⟩
          exact ⟨by omega, hdvd, Nat.succ_ne_zero N⟩
      rw [hsub]
      have hext : ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d) =
          ∏ d ∈ Icc 2 (N + 1), cyclotomic d ℤ ^ (N / d) := by
        refine Finset.prod_subset (Icc_subset_Icc_right (Nat.le_succ N)) ?_
        intro d hd hnot
        simp only [mem_Icc] at hd hnot
        have hd_eq : d = N + 1 := by omega
        subst hd_eq
        rw [Nat.div_eq_of_lt (Nat.lt_succ_self N), pow_zero]
      rw [hext]
      have hfilt : ∏ d ∈ (Icc 2 (N + 1)).filter (fun d => d ∣ N + 1), cyclotomic d ℤ =
          ∏ d ∈ Icc 2 (N + 1), cyclotomic d ℤ ^ (if d ∣ N + 1 then 1 else 0) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Icc 2 (N + 1)) (fun d => d ∣ N + 1)]
        have h1 : ∏ d ∈ (Icc 2 (N + 1)).filter (fun d => d ∣ N + 1),
            cyclotomic d ℤ ^ (if d ∣ N + 1 then 1 else 0) =
            ∏ d ∈ (Icc 2 (N + 1)).filter (fun d => d ∣ N + 1), cyclotomic d ℤ := by
          refine Finset.prod_congr rfl fun d hd => ?_
          simp [(mem_filter.mp hd).2]
        have h2 : ∏ d ∈ (Icc 2 (N + 1)).filter (fun d => ¬ d ∣ N + 1),
            cyclotomic d ℤ ^ (if d ∣ N + 1 then 1 else 0) = 1 := by
          refine Finset.prod_eq_one fun d hd => ?_
          simp [(mem_filter.mp hd).2]
        rw [h1, h2, mul_one]
      rw [hfilt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [← pow_add, ← div_succ_eq N d (by have := (mem_Icc.mp hd).1; omega)]

private lemma div_sub_add_eq (n m d : ℕ) (hm : m ≤ n) (hd : 0 < d) :
    n / d = m / d + (n - m) / d + if n % d < m % d then 1 else 0 := by
  have hm1 := Nat.div_add_mod m d
  have hr1 := Nat.div_add_mod (n - m) d
  have hn1 := Nat.div_add_mod n d
  have hmlt := Nat.mod_lt m hd
  have hrlt := Nat.mod_lt (n - m) hd
  have hnlt := Nat.mod_lt n hd
  by_cases hlt : m % d + (n - m) % d < d
  · have hdiv : n / d = m / d + (n - m) / d := by
      have hsum : d * (m / d + (n - m) / d) + (m % d + (n - m) % d) = n := by
        rw [mul_add]; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : d * (n / d + 1) ≤ d * (m / d + (n - m) / d) := Nat.mul_le_mul_left d h1
        rw [mul_add, mul_one] at hle
        omega
      · have hle : d * (m / d + (n - m) / d + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d h2
        rw [mul_add, mul_one] at hle
        omega
    have hmod : n % d = m % d + (n - m) % d := by
      rw [hdiv, mul_add] at hn1; omega
    rw [if_neg (by omega), add_zero, hdiv]
  · have hdiv : n / d = m / d + (n - m) / d + 1 := by
      have hsum : d * (m / d + (n - m) / d + 1) + (m % d + (n - m) % d - d) = n := by
        rw [mul_add, mul_add, mul_one]; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : d * (n / d + 1) ≤ d * (m / d + (n - m) / d + 1) := Nat.mul_le_mul_left d h1
        rw [mul_add, mul_one] at hle
        omega
      · have hle : d * (m / d + (n - m) / d + 1 + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d h2
        rw [mul_add, mul_one] at hle
        omega
    have hmod : n % d = m % d + (n - m) % d - d := by
      rw [hdiv, mul_add, mul_add, mul_one] at hn1; omega
    rw [if_pos (by omega), hdiv]

private lemma qBinom_eq_prod_cyclotomic (n m : ℕ) (hm : m ≤ n) :
    qBinom n m = ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
  have hext : ∀ k : ℕ, k ≤ n →
      qFact k = ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (k / d) := by
    intro k hk
    rw [qFact_eq_prod_cyclotomic k]
    refine Finset.prod_subset (Icc_subset_Icc_right hk) ?_
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    rw [Nat.div_eq_of_lt (by omega : k < d), pow_zero]
  have h1 : qFact m * qFact (n - m) *
      ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ = qFact n := by
    rw [hext m hm, hext (n - m) (Nat.sub_le n m), qFact_eq_prod_cyclotomic n]
    have hfilt : ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ =
        ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (if n % d < m % d then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Icc 2 n) (fun d => n % d < m % d)]
      have ha : ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d),
          cyclotomic d ℤ ^ (if n % d < m % d then 1 else 0) =
          ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
        refine Finset.prod_congr rfl fun d hd => ?_
        simp [(mem_filter.mp hd).2]
      have hb : ∏ d ∈ (Icc 2 n).filter (fun d => ¬ n % d < m % d),
          cyclotomic d ℤ ^ (if n % d < m % d then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun d hd => ?_
        simp [(mem_filter.mp hd).2]
      rw [ha, hb, mul_one]
    rw [hfilt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [← pow_add, ← pow_add, ← div_sub_add_eq n m d hm (by have := (mem_Icc.mp hd).1; omega)]
  have h2 := qFact_mul_qBinom n m hm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero m) (qFact_ne_zero (n - m))) (h2.trans h1.symm)

private lemma qBinom_monic (n m : ℕ) (hm : m ≤ n) : (qBinom n m).Monic := by
  rw [qBinom_eq_prod_cyclotomic n m hm]
  exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ

private lemma nat_tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma coeff_prod_qBinom (ζ : ℂ) :
    ∀ n k : ℕ,
      (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k =
        ζ ^ (k * (k - 1) / 2) * (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  | 0, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom, coeff_one]
  | n + 1, 0 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero,
        add_zero, coeff_prod_qBinom ζ n 0]
      simp [qBinom]
  | n + 1, k + 1 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, coeff_prod_qBinom ζ n (k + 1)]
      have hmul : ((∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))) * (C (ζ ^ n) * X)).coeff (k + 1) =
          ζ ^ n * (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k := by
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm]
      rw [hmul, coeff_prod_qBinom ζ n k]
      simp only [qBinom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
      by_cases hkn : k ≤ n
      · have htri : n + k * (k - 1) / 2 = (k + 1) * k / 2 + (n - k) := by
          have := nat_tri_succ k
          omega
        rw [Nat.add_sub_cancel]
        calc ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ n * (ζ ^ (k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k))
            = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ (n + k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [pow_add]; ring
          _ = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ ((k + 1) * k / 2 + (n - k)) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [htri]
          _ = ζ ^ ((k + 1) * k / 2) *
                (eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
                  ζ ^ (n - k) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k)) := by
                rw [pow_add]; ring
      · have hlt1 : n < k := by omega
        have hlt2 : n < k + 1 := by omega
        simp [qBinom_eq_zero_of_lt hlt1, qBinom_eq_zero_of_lt hlt2]

private lemma prod_one_add_pow_X {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∏ i ∈ range d, (1 + C (ζ ^ i) * (X : ℂ[X])) = 1 - (-X) ^ d := by
  apply Polynomial.funext
  intro z
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_neg]
  have h1 := hζ.pow_sub_pow_eq_prod_sub_mul (x := (1 : ℂ)) (y := -z) hd
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_nbij (fun i => ζ ^ i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact hζ.injOn_pow hi hj hij
  · intro μ hμ
    rw [Finset.mem_coe, mem_nthRootsFinset hd] at hμ
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨i, Finset.mem_coe.mpr (mem_range.mpr hi), rfl⟩
  · intro i _
    ring

private lemma prod_blocks_eq {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∀ q : ℕ, ∏ i ∈ range (q * d), (1 + C (ζ ^ i) * (X : ℂ[X])) = (1 - (-X) ^ d) ^ q
  | 0 => by simp
  | q + 1 => by
      rw [Nat.add_mul, one_mul, prod_range_add, prod_blocks_eq hd hζ q, pow_succ]
      congr 1
      have hshift : ∀ r : ℕ, ζ ^ (q * d + r) = ζ ^ r := by
        intro r
        rw [pow_add, mul_comm q d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      simp_rw [hshift]
      exact prod_one_add_pow_X hd hζ

private lemma two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (m - 1), by rw [ht]; ring⟩
  · rcases m with _ | m
    · simp
    · exact ⟨(m + 1) * t, by rw [Nat.add_sub_cancel]; nlinarith⟩

private lemma tri_add_eq (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + a * b + b * (b - 1) / 2 := by
  obtain ⟨x, hx⟩ := two_dvd_mul_pred (a + b)
  obtain ⟨y, hy⟩ := two_dvd_mul_pred a
  obtain ⟨z, hz⟩ := two_dvd_mul_pred b
  have h1 : (a + b) * (a + b - 1) / 2 = x := by rw [hx, Nat.mul_div_cancel_left x (by omega)]
  have h2 : a * (a - 1) / 2 = y := by rw [hy, Nat.mul_div_cancel_left y (by omega)]
  have h3 : b * (b - 1) / 2 = z := by rw [hz, Nat.mul_div_cancel_left z (by omega)]
  rw [h1, h2, h3]
  rcases a with _ | a
  · simp at hx hy ⊢; omega
  · rcases b with _ | b
    · rw [add_zero] at hx; simp at hz ⊢; omega
    · have hprod : (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1) =
          (a + 1) * (a + 1 - 1) + 2 * ((a + 1) * (b + 1)) + (b + 1) * (b + 1 - 1) := by
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
      omega

private lemma tri_div_mod (k d : ℕ) :
    k * (k - 1) / 2 = (k / d * d) * (k / d * d - 1) / 2 + (k / d * d) * (k % d) +
      (k % d) * (k % d - 1) / 2 := by
  have hk : k / d * d + k % d = k := by
    rw [mul_comm, Nat.div_add_mod]
  conv_lhs => rw [← hk]
  exact tri_add_eq (k / d * d) (k % d)

private lemma pow_tri_div_mod {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (k : ℕ) :
    ζ ^ (k * (k - 1) / 2) =
      (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) := by
  rw [tri_div_mod k d, pow_add, pow_add]
  have hmid : ζ ^ (k / d * d * (k % d)) = 1 := by
    rw [show k / d * d * (k % d) = d * (k / d * (k % d)) by ring, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hmid, mul_one]
  congr 1
  set q := k / d
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htpos : 0 < t := by omega
    have hneg : ζ ^ t = -1 := by
      have hsq : (ζ ^ t) ^ 2 = 1 := by
        rw [← pow_mul, show t * 2 = d by omega, hζ.pow_eq_one]
      have hne : ζ ^ t ≠ 1 := hζ.pow_ne_one_of_pos_of_lt htpos.ne' (by omega)
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · exact h
    have hexp : q * d * (q * d - 1) / 2 = t * (q * (q * d - 1)) := by
      have : q * d * (q * d - 1) = 2 * (t * (q * (q * d - 1))) := by
        rw [show d = 2 * t by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hneg]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hpar : Even (q * (q * d - 1)) ↔ Even ((d - 1) * q) := by
        have hodd1 : Odd (q * d - 1) := by
          refine ⟨q * t - 1, ?_⟩
          have h1 : 1 ≤ q * t := Nat.mul_pos (Nat.pos_of_ne_zero hq0) htpos
          have h2 : q * d = 2 * (q * t) := by rw [show d = 2 * t by omega]; ring
          omega
        have hodd2 : Odd (d - 1) := ⟨t - 1, by omega⟩
        simp [Nat.even_mul, Nat.not_even_iff_odd.mpr hodd1, Nat.not_even_iff_odd.mpr hodd2]
      by_cases hev : Even ((d - 1) * q)
      · rw [Even.neg_one_pow (hpar.mpr hev), Even.neg_one_pow hev]
      · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun h => hev (hpar.mp h))),
            Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
  · have h2 : 2 ∣ q * (q * d - 1) := by
      rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨s * (q * d - 1), by rw [hs]; ring⟩
      · have hqd_odd : Odd (q * d) := Odd.mul ⟨s, hs⟩ ⟨t, ht⟩
        obtain ⟨u, hu⟩ := hqd_odd
        refine ⟨q * u, ?_⟩
        rw [hu, Nat.add_sub_cancel]
        ring
    obtain ⟨m, hm⟩ := h2
    have hexp : q * d * (q * d - 1) / 2 = d * m := by
      have : q * d * (q * d - 1) = 2 * (d * m) := by
        calc q * d * (q * d - 1) = d * (q * (q * d - 1)) := by ring
          _ = d * (2 * m) := by rw [hm]
          _ = 2 * (d * m) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hζ.pow_eq_one, one_pow]
    have hev : Even ((d - 1) * q) := by
      refine ⟨t * q, ?_⟩
      rw [ht, Nat.add_sub_cancel]
      ring
    rw [Even.neg_one_pow hev]

private lemma qLucas {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (n k : ℕ) :
    (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ =
      ((n / d).choose (k / d) : ℂ) * (qBinom (n % d) (k % d)).eval₂ (Int.castRingHom ℂ) ζ := by
  have hd0 : 0 < d := by omega
  set P := ∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))
  set Q := ∏ r ∈ range (n % d), (1 + C (ζ ^ r) * (X : ℂ[X]))
  have hP : P = (1 - (-X) ^ d) ^ (n / d) * Q := by
    have hn : n = n / d * d + n % d := by
      rw [mul_comm, Nat.div_add_mod]
    conv_lhs => rw [show P = ∏ i ∈ range (n / d * d + n % d), (1 + C (ζ ^ i) * (X : ℂ[X])) by
      rw [← hn]]
    rw [prod_range_add, prod_blocks_eq hd0 hζ (n / d)]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have : ζ ^ (n / d * d + r) = ζ ^ r := by
      rw [pow_add, mul_comm (n / d) d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [this]
  have hpow : (1 - (-X : ℂ[X]) ^ d) ^ (n / d) =
      ∑ j ∈ range (n / d + 1),
        C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) := by
    have hbase : (1 - (-X : ℂ[X]) ^ d) = C ((-1 : ℂ) ^ (d - 1)) * X ^ d + 1 := by
      have hneg : (-X : ℂ[X]) ^ d = C ((-1 : ℂ) ^ d) * X ^ d := by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      have hsign : -((-1 : ℂ) ^ d) = (-1 : ℂ) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
        ring
      rw [hneg, sub_eq_add_neg, add_comm, ← neg_mul, ← map_neg, hsign]
    rw [hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, ← pow_mul, mul_comm d j]
    rw [show C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) =
      C (((n / d).choose j : ℂ)) * C ((-1 : ℂ) ^ ((d - 1) * j)) by rw [map_mul]]
    simp only [C_eq_natCast]
    ring
  have hcoeff : P.coeff k =
      ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d) := by
    rw [hP, hpow, Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ j ∈ range (n / d + 1),
        (C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) * Q).coeff k =
          if j = k / d then
            ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d)
          else 0 := by
      intro j _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hkdm : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
      split_ifs with hle hjeq hjeq
      · subst hjeq
        have : k - k / d * d = k % d := by omega
        rw [this]
      · have hgt : n % d < k - j * d := by
          have hmlt := Nat.mod_lt k hd0
          have hnlt := Nat.mod_lt n hd0
          have hjlt : j < k / d := by
            by_contra hge
            have h1 : (k / d + 1) * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, one_mul] at h1
            omega
          have h2 : (j + 1) * d ≤ k / d * d := Nat.mul_le_mul_right d hjlt
          rw [Nat.add_mul, one_mul] at h2
          omega
        have hQ0 : Q.coeff (k - j * d) = 0 := by
          rw [coeff_prod_qBinom ζ (n % d) (k - j * d), qBinom_eq_zero_of_lt hgt, eval₂_zero,
            mul_zero]
        rw [hQ0, mul_zero]
      · subst hjeq
        omega
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hgt : n / d < k / d := by
        simp only [mem_range] at hmem; omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  rw [coeff_prod_qBinom ζ n k, coeff_prod_qBinom ζ (n % d) (k % d)] at hcoeff
  rw [pow_tri_div_mod hd hζ k] at hcoeff
  have hunit : (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (hζ.ne_zero (by omega))
  have hcoeff' :
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) =
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        (((n / d).choose (k / d) : ℂ) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := by
    calc _ = ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) *
            (ζ ^ ((k % d) * (k % d - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := hcoeff
      _ = _ := by ring
  exact mul_left_cancel₀ hunit hcoeff'

private def qAntiSum (n m a b : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 1 m, (qBinom n k ^ a * qBinom n (k - 1) ^ b - qBinom n k ^ b * qBinom n (k - 1) ^ a)

private lemma eval_qAntiSum_eq_zero {ζ : ℂ} {d n m a b : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (hmod : n % d < m % d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (qAntiSum n m a b).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  have hd0 : 0 < d := by omega
  let c : ℕ → ℂ := fun k => (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  let bb : ℕ → ℂ := fun r => (qBinom (n % d) r).eval₂ (Int.castRingHom ℂ) ζ
  let g : ℂ → ℂ → ℂ := fun x y => x ^ a * y ^ b - x ^ b * y ^ a
  have hg0l : ∀ y : ℂ, g 0 y = 0 := by
    intro y; simp [g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
  have hg0r : ∀ x : ℂ, g x 0 = 0 := by
    intro x; simp [g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
  have hgsym : ∀ x y : ℂ, g y x = -g x y := by intro x y; simp [g]; ring
  have hEval : (qAntiSum n m a b).eval₂ (Int.castRingHom ℂ) ζ =
      ∑ k ∈ Icc 1 m, g (c k) (c (k - 1)) := by
    simp only [qAntiSum, eval₂_finsetSum, eval₂_sub, eval₂_mul, eval₂_pow, c, g]
  rw [hEval]
  have hbb_zero : ∀ r : ℕ, n % d < r → bb r = 0 := fun r hr => by
    simp [bb, qBinom_eq_zero_of_lt hr]
  have hbb_symm : ∀ r : ℕ, r ≤ n % d → bb (n % d - r) = bb r := fun r hr => by
    simp [bb, qBinom_symm (n % d) r hr]
  have hc : ∀ k : ℕ, c k = ((n / d).choose (k / d) : ℂ) * bb (k % d) :=
    fun k => qLucas hd hζ n k
  have hterm_zero : ∀ k ∈ Icc 1 m, ¬ (1 ≤ k % d ∧ k % d ≤ n % d) → g (c k) (c (k - 1)) = 0 := by
    intro k hk hnot
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    by_cases h0 : k % d = 0
    · have hkm1 : (k - 1) % d = d - 1 := by
        have hkdiv : d ∣ k := Nat.dvd_of_mod_eq_zero h0
        rcases hkdiv with ⟨q, hq⟩
        rcases q with _ | q
        · omega
        · have hkm : k - 1 = d * q + (d - 1) := by
            have : d * (q + 1) = d * q + d := by ring
            omega
          rw [hkm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      have hlt : n % d < (k - 1) % d := by
        have := Nat.mod_lt m hd0
        omega
      rw [hc (k - 1), hbb_zero _ hlt, mul_zero, hg0r]
    · have hgt : n % d < k % d := by omega
      rw [hc k, hbb_zero _ hgt, mul_zero, hg0l]
  have hfilt : ∑ k ∈ Icc 1 m, g (c k) (c (k - 1)) =
      ∑ k ∈ (Icc 1 m).filter (fun k => 1 ≤ k % d ∧ k % d ≤ n % d), g (c k) (c (k - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 m) (fun k => 1 ≤ k % d ∧ k % d ≤ n % d)]
    have hrest : ∑ k ∈ (Icc 1 m).filter (fun k => ¬ (1 ≤ k % d ∧ k % d ≤ n % d)),
        g (c k) (c (k - 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => hterm_zero k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    rw [hrest, add_zero]
  rw [hfilt]
  have hbij : ∑ k ∈ (Icc 1 m).filter (fun k => 1 ≤ k % d ∧ k % d ≤ n % d), g (c k) (c (k - 1)) =
      ∑ p ∈ (range (m / d + 1)) ×ˢ (Icc 1 (n % d)),
        g (c (p.1 * d + p.2)) (c (p.1 * d + p.2 - 1)) := by
    refine Finset.sum_nbij (fun k => (k / d, k % d)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      simp only [mem_product, mem_range, mem_Icc]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2), hk.2⟩
    · intro k₁ _ k₂ _ heq
      have hq : k₁ / d = k₂ / d := congr_arg Prod.fst heq
      have hr : k₁ % d = k₂ % d := congr_arg Prod.snd heq
      rw [← Nat.div_add_mod k₁ d, ← Nat.div_add_mod k₂ d, hq, hr]
    · rintro ⟨j, r⟩ hp
      simp only [Finset.mem_coe, mem_product, mem_range, mem_Icc] at hp
      refine ⟨j * d + r, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_Icc]
        have hrlt : r < d := by have := Nat.mod_lt n hd0; omega
        have hrmod : (j * d + r) % d = r := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
        have hle : j * d + r ≤ m := by
          have hm1 : m / d * d + m % d = m := by rw [mul_comm, Nat.div_add_mod]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hp.1) with hlt | rfl
          · have h1 : (j + 1) * d ≤ m / d * d := Nat.mul_le_mul_right d hlt
            rw [Nat.add_mul, one_mul] at h1
            omega
          · omega
        exact ⟨⟨by omega, hle⟩, by rw [hrmod]; exact hp.2⟩
      · have hrlt : r < d := by have := Nat.mod_lt n hd0; omega
        ext
        · simp [mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt hrlt]
        · simp [mul_comm, Nat.mod_eq_of_lt hrlt]
    · intro k _
      have hk : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
      simp [hk]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hinner : ∀ r ∈ Icc 1 (n % d),
      g (c (j * d + r)) (c (j * d + r - 1)) =
        g (((n / d).choose j : ℂ) * bb r) (((n / d).choose j : ℂ) * bb (r - 1)) := by
    intro r hr
    simp only [mem_Icc] at hr
    have hrlt : r < d := by have := Nat.mod_lt n hd0; omega
    have hrm1lt : r - 1 < d := by omega
    have h1 : (j * d + r) / d = j := by
      rw [mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt hrlt, add_zero]
    have h2 : (j * d + r) % d = r := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    have hsub : j * d + r - 1 = j * d + (r - 1) := by omega
    have h3 : (j * d + r - 1) / d = j := by
      rw [hsub, mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt hrm1lt, add_zero]
    have h4 : (j * d + r - 1) % d = r - 1 := by
      rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm1lt]
    rw [hc, hc, h1, h2, h3, h4]
  rw [Finset.sum_congr rfl hinner]
  set S_in := ∑ r ∈ Icc 1 (n % d),
    g (((n / d).choose j : ℂ) * bb r) (((n / d).choose j : ℂ) * bb (r - 1))
  have hneg : S_in = -S_in := by
    have hrev : S_in = ∑ r ∈ Icc 1 (n % d),
        g (((n / d).choose j : ℂ) * bb (n % d + 1 - r))
          (((n / d).choose j : ℂ) * bb (n % d + 1 - r - 1)) := by
      symm
      refine Finset.sum_nbij (fun r => n % d + 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_coe, mem_Icc] at hr₁ hr₂; dsimp only at heq; omega
      · intro r hr
        simp only [Finset.mem_coe, mem_Icc] at hr
        exact ⟨n % d + 1 - r, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r _; rfl
    conv_lhs => rw [hrev]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mem_Icc] at hr
    have h1 : bb (n % d + 1 - r) = bb (r - 1) := by
      have : n % d + 1 - r = n % d - (r - 1) := by omega
      rw [this, hbb_symm (r - 1) (by omega)]
    have h2 : bb (n % d + 1 - r - 1) = bb r := by
      have : n % d + 1 - r - 1 = n % d - r := by omega
      rw [this, hbb_symm r hr.2]
    rw [h1, h2, hgsym]
  have h2 : S_in + S_in = 0 := by
    calc S_in + S_in = S_in + (-S_in) := by rw [← hneg]
      _ = 0 := add_neg_cancel S_in
  have : (2 : ℂ) * S_in = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

private lemma monic_dvd_of_map_rat_dvd {g f : ℤ[X]} (hg : g.Monic)
    (hdvd : g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) : g ∣ f := by
  set r := f %ₘ g
  have hdiv : r + g * (f /ₘ g) = f := modByMonic_add_div f g
  have hr0 : r = 0 := by
    by_contra hrne
    have hmap : r.map (Int.castRingHom ℚ) +
        g.map (Int.castRingHom ℚ) * (f /ₘ g).map (Int.castRingHom ℚ) =
        f.map (Int.castRingHom ℚ) := by
      simpa [Polynomial.map_add, Polynomial.map_mul] using
        congr_arg (Polynomial.map (Int.castRingHom ℚ)) hdiv
    have hrdvd : g.map (Int.castRingHom ℚ) ∣ r.map (Int.castRingHom ℚ) := by
      have : r.map (Int.castRingHom ℚ) =
          f.map (Int.castRingHom ℚ) -
            g.map (Int.castRingHom ℚ) * (f /ₘ g).map (Int.castRingHom ℚ) :=
        eq_sub_of_add_eq hmap
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    have hrq0 : r.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h
      exact hrne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
    have hdeg_le : (g.map (Int.castRingHom ℚ)).natDegree ≤ (r.map (Int.castRingHom ℚ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hrdvd hrq0
    have hdeg_g : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
    have hdeg_r : (r.map (Int.castRingHom ℚ)).natDegree = r.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective r
    by_cases hg1 : g = 1
    · subst hg1; simp [r] at hrne
    · have hlt : r.natDegree < g.natDegree := Polynomial.natDegree_modByMonic_lt f hg hg1
      omega
  refine ⟨f /ₘ g, ?_⟩
  rw [hr0, zero_add] at hdiv
  exact hdiv.symm

private lemma choose_dvd_antiSum (n m a b : ℕ) (hm : m ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (n.choose m : ℤ) ∣
      ∑ k ∈ Icc 1 m,
        ((n.choose k : ℤ) ^ a * (n.choose (k - 1) : ℤ) ^ b -
          (n.choose k : ℤ) ^ b * (n.choose (k - 1) : ℤ) ^ a) := by
  have hpoly : qBinom n m ∣ qAntiSum n m a b := by
    apply monic_dvd_of_map_rat_dvd (qBinom_monic n m hm)
    rw [qBinom_eq_prod_cyclotomic n m hm, Polynomial.map_prod]
    simp_rw [map_cyclotomic_int]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ _ d₂ _ hne
      exact cyclotomic.isCoprime_rat hne
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      have hd2 : 2 ≤ d := hd.1.1
      have hd0 : 0 < d := by omega
      have hζ := Complex.isPrimitiveRoot_exp d (by omega)
      rw [cyclotomic_eq_minpoly_rat hζ hd0]
      apply minpoly.dvd ℚ
      have hzero := eval_qAntiSum_eq_zero hd2 hζ hd.2 ha hb
      rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        ext x; simp
      rw [hcomp]
      exact hzero
  obtain ⟨Q, hQ⟩ := hpoly
  refine ⟨Q.eval 1, ?_⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  simp only [eval_mul, eval_one_qBinom] at hev
  rw [← hev]
  simp only [qAntiSum, eval_finsetSum, eval_sub, eval_mul, eval_pow, eval_one_qBinom]

private lemma S_one_eq (n : ℕ) : S 1 n = (n.choose (n / 2) : ℤ) := by
  have hgen : ∀ m : ℕ,
      (∑ k ∈ range (m + 1),
        ((n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ))) =
      (n.choose m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      simp
  simpa [S] using hgen (n / 2)

private lemma sum_pow_telescope (n m r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ range (m + 1),
      ((n.choose k : ℤ) ^ r - (if k = 0 then (0 : ℤ) else (n.choose (k - 1) : ℤ)) ^ r)) =
    (n.choose m : ℤ) ^ r := by
  induction m with
  | zero =>
    simp [zero_pow (by omega : r ≠ 0)]
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp

lemma denominator_divides_seventh : ∀ n : ℕ, S 1 n ∣ S 7 n := by
  intro n
  rw [S_one_eq n]
  set m := n / 2
  have hm : m ≤ n := Nat.div_le_self n 2
  let f : ℕ → ℤ := fun k => (n.choose k : ℤ)
  let g : ℕ → ℤ := fun k => if k = 0 then 0 else (n.choose (k - 1) : ℤ)
  have hexp : ∀ k : ℕ,
      (f k - g k) ^ 7 =
        (f k ^ 7 - g k ^ 7) - 7 * (f k ^ 6 * g k - f k * g k ^ 6) +
          21 * (f k ^ 5 * g k ^ 2 - f k ^ 2 * g k ^ 5) -
          35 * (f k ^ 4 * g k ^ 3 - f k ^ 3 * g k ^ 4) := by
    intro k; ring
  have hS7 : S 7 n =
      (∑ k ∈ range (m + 1), (f k ^ 7 - g k ^ 7)) -
        7 * (∑ k ∈ range (m + 1), (f k ^ 6 * g k - f k * g k ^ 6)) +
        21 * (∑ k ∈ range (m + 1), (f k ^ 5 * g k ^ 2 - f k ^ 2 * g k ^ 5)) -
        35 * (∑ k ∈ range (m + 1), (f k ^ 4 * g k ^ 3 - f k ^ 3 * g k ^ 4)) := by
    change ∑ k ∈ range (m + 1), (f k - g k) ^ 7 = _
    simp_rw [hexp]
    simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [hS7]
  have hshift : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (∑ k ∈ range (m + 1), (f k ^ a * g k ^ b - f k ^ b * g k ^ a)) =
        ∑ k ∈ Icc 1 m,
          ((n.choose k : ℤ) ^ a * (n.choose (k - 1) : ℤ) ^ b -
            (n.choose k : ℤ) ^ b * (n.choose (k - 1) : ℤ) ^ a) := by
    intro a b ha hb
    have hsplit : range (m + 1) = insert 0 (Icc 1 m) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : f 0 ^ a * g 0 ^ b - f 0 ^ b * g 0 ^ a = 0 := by
      simp [g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    simp [f, g, hk0]
  have htel : (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1), (f k ^ 7 - g k ^ 7) := by
    rw [sum_pow_telescope n m 7 (by omega)]
    exact dvd_pow_self _ (by omega)
  have hd61 : (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1), (f k ^ 6 * g k - f k * g k ^ 6) := by
    have h61 := choose_dvd_antiSum n m 6 1 hm (by omega) (by omega)
    rw [← hshift 6 1 (by omega) (by omega)] at h61
    simpa only [pow_one] using h61
  have hd52 : (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1), (f k ^ 5 * g k ^ 2 - f k ^ 2 * g k ^ 5) := by
    rw [hshift 5 2 (by omega) (by omega)]
    exact choose_dvd_antiSum n m 5 2 hm (by omega) (by omega)
  have hd43 : (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1), (f k ^ 4 * g k ^ 3 - f k ^ 3 * g k ^ 4) := by
    rw [hshift 4 3 (by omega) (by omega)]
    exact choose_dvd_antiSum n m 4 3 hm (by omega) (by omega)
  exact dvd_sub
    (dvd_add (dvd_sub htel (dvd_mul_of_dvd_right hd61 7)) (dvd_mul_of_dvd_right hd52 21))
    (dvd_mul_of_dvd_right hd43 35)

end

end OMA.S_oeis_a361892
end

-- Scale.lean
section
/-!
The exact factorial quotient identity `B02R2EpochKazan.F3` and its block
factorization `gg_add` are from Epoch Research, adapted by Wentao Li and
Matt Gaiser in the Apache-2.0 proof of A003162.
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a003162.lean
-/

namespace BallotScale

open Finset BallotSeven BallotGamma B02R2EpochKazan

private def base (p H : ℕ) : ZMod (p^H) := ∏ j ∈ Ico 1 p, (j : ZMod (p^H))

private theorem prime_coprime {p j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 p) :
    j.Coprime p := (Nat.coprime_of_lt_prime (by have := (mem_Ico.1 hj).1; omega) (mem_Ico.1 hj).2 hp).symm

private theorem base_unit {p H : ℕ} (hp : p.Prime) : IsUnit (base p H) := by
  apply IsUnit.prod_iff.2
  intro j hj
  exact (ZMod.isUnit_iff_coprime j _).2 ((prime_coprime hp hj).pow_right H)

private theorem gg_cast {p H : ℕ} (hp : p.Prime) (a : ℕ) :
    (gg p a : ZMod (p^H)) = (base p H)^a * unitFactorial p H a := by
  have hs : (Icc 1 p).filter (fun j => ¬ p ∣ j) = Ico 1 p := by
    ext j
    simp only [mem_filter,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨hj,hjp⟩,hn⟩
      exact ⟨hj, lt_of_le_of_ne hjp (fun h => hn (h ▸ dvd_refl p))⟩
    · rintro ⟨hj,hjp⟩
      exact ⟨⟨hj,hjp.le⟩,Nat.not_dvd_of_pos_of_lt hj hjp⟩
  induction a with
  | zero => simp [gg,unitFactorial]
  | succ a ih =>
    have hblock : ∏ j ∈ Ico 1 p, (((a*p+j : ℕ) : ZMod (p^H))) =
        base p H*∏ j ∈ Ico 1 p, (1+(p : ZMod (p^H))*a*(j : ZMod (p^H))⁻¹) := by
      rw [base,← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have hu := ZMod.coe_mul_inv_eq_one j ((prime_coprime hp hj).pow_right H)
      push_cast
      linear_combination -((p : ZMod (p^H))*a)*hu
    rw [gg_add p a 1,one_mul,hs,Nat.cast_mul,Nat.cast_prod,hblock,ih,pow_succ]
    simp only [unitFactorial,prod_range_succ]
    ring

private theorem normalized {p H A B x y : ℕ} (hp : p.Prime) (hBA : B ≤ A)
    (hxy : x*gg p B*gg p (A-B) = y*gg p A) :
    (x : ZMod (p^H))*unitFactorial p H B*unitFactorial p H (A-B) =
      (y : ZMod (p^H))*unitFactorial p H A := by
  have h := congrArg (Nat.cast : ℕ → ZMod (p^H)) hxy
  push_cast at h
  simp only [gg_cast hp] at h
  apply ((base_unit (H := H) hp).pow A).mul_left_cancel
  have hb : (base p H)^B*(base p H)^(A-B)=(base p H)^A := by
    rw [← pow_add, Nat.add_sub_of_le hBA]
  calc
    _ = (x : ZMod (p^H))*((base p H)^B*unitFactorial p H B)*
        ((base p H)^(A-B)*unitFactorial p H (A-B)) := by
        rw [← hb]
        ring
    _ = _ := by rw [h]; ring

private theorem natural_scaled {p A B x y t : ℕ} (hp : 0 < p) (hA : 0 < A) (hBA : B ≤ A)
    (hx : (p*A)*x=(p*t)*(p*A).choose (p*B)) (hy : A*y=t*A.choose B) :
    x*gg p B*gg p (A-B)=y*gg p A := by
  have hc : (p*A).choose (p*B)*gg p B*gg p (A-B) = A.choose B*gg p A := by
    simpa only [mul_comm p A,mul_comm p B] using F3 p A B hp hBA
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hA)
  calc
    _ = ((p*A)*x)*gg p B*gg p (A-B) := by ring
    _ = (p*t)*((p*A).choose (p*B)*gg p B*gg p (A-B)) := by rw [hx]; ring
    _ = p*(t*A.choose B)*gg p A := by rw [hc]; ring
    _ = _ := by rw [← hy]; ring

private def prev (a b : ℕ) : ℕ := if b=0 then 0 else (a-1).choose (b-1)

private theorem upper_mul {a : ℕ} (ha : 0 < a) (b : ℕ) :
    a*(a-1).choose b=(a-b)*a.choose b := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ a by omega),mul_comm] using
    Nat.choose_mul_succ_eq (a-1) b

private theorem prev_mul {a : ℕ} (ha : 0 < a) (b : ℕ) :
    a*prev a b=b*a.choose b := by
  cases b with
  | zero => simp [prev]
  | succ b =>
    simpa only [prev,if_neg (Nat.succ_ne_zero b),Nat.succ_sub_one,
      Nat.sub_add_cancel (show 1 ≤ a by omega),mul_comm (b+1)] using
        Nat.add_one_mul_choose_eq (a-1) b

theorem upper_lower_scale {p H M k : ℕ} (hp : p.Prime) (hk : k < 2*M)
    (ik ic : ZMod (p^H)) (hik : ik*unitFactorial p H k=1)
    (hic : ic*unitFactorial p H (2*M-k)=1) :
    (upper (p*M) (p*k) : ZMod (p^H)) =
        (unitFactorial p H (2*M)*ik*ic)*(upper M k : ZMod (p^H)) ∧
    (lower (p*M) (p*k) : ZMod (p^H)) =
        (unitFactorial p H (2*M)*ik*ic)*(lower M k : ZMod (p^H)) := by
  let a := 2*M
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le k) hk
  have hpa := Nat.mul_pos hp.pos ha
  have hBA : k ≤ a := hk.le
  have htop : 2*(p*M)=p*a := by dsimp [a]; ring
  have aux (x y t : ℕ) (hx : (p*a)*x=(p*t)*(p*a).choose (p*k)) (hy : a*y=t*a.choose k) :
      (x : ZMod (p^H))=(unitFactorial p H a*ik*ic)*(y : ZMod (p^H)) := by
    have h := normalized (H := H) hp hBA (natural_scaled hp.pos ha hBA hx hy)
    calc
      _ = (x : ZMod (p^H))*(ik*unitFactorial p H k)*(ic*unitFactorial p H (a-k)) := by
        rw [hik,hic,mul_one,mul_one]
      _ = ((x : ZMod (p^H))*unitFactorial p H k*unitFactorial p H (a-k))*ik*ic := by ring
      _ = _ := by rw [h]; ring
  constructor
  · simp only [upper,Int.cast_natCast,htop]
    apply aux _ _ (a-k) _ (upper_mul ha k)
    rw [Nat.mul_sub]; exact upper_mul hpa _
  · have h := aux (prev (p*a) (p*k)) (prev a k) k (prev_mul hpa _) (prev_mul ha _)
    by_cases hz : k=0
    · simp [hz,lower]
    · have hpz := Nat.mul_ne_zero hp.ne_zero hz
      simpa only [prev,lower,if_neg hz,if_neg hpz,Int.cast_natCast,htop] using h

end BallotScale
end

-- ShellAPI.lean
section
namespace BallotSeven

open Polynomial Finset

def E (M k : ℕ) : ℤ :=
  addend M k ^ 2 * (21 * delta M k ^ 5 + 35 * addend M k ^ 2 * delta M k ^ 3 + 7 * addend M k ^ 4 * delta M k)

/-- Integral polynomial dependence of a scaled term and of the intervening unit block. -/
def ShellPolynomials (p H M : ℕ) : Prop :=
  ∃ P Q : ℤ[X], ∀ k < M,
    let t : ℤ := (M:ℤ) - k
    let x : ℤ := 2*(M:ℤ) - 1 - 2*k
    (E (p*M) (p*k) - E M k ≡
      (p:ℤ)^3 * M * k * (2*(M:ℤ)-k) * P.eval (t^2) * E M k [ZMOD (p:ℤ)^H]) ∧
    ((∑ i ∈ Ico 1 p, E (p*M) (p*k+i)) ≡
      (p:ℤ)^3 * (M:ℤ)^2 * upper M k ^ 7 * x * Q.eval (x^2) [ZMOD (p:ℤ)^H])

end BallotSeven
end

-- MultipleShell.lean
section
namespace BallotSeven

open Polynomial BallotGamma

def scales (p H M : ℕ) (J : ℤ[X]) (k : ℕ) : Prop :=
  (upper (p*M) (p*k) : ZMod (p^H)) = ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * upper M k ∧
  (lower (p*M) (p*k) : ZMod (p^H)) = ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * lower M k

theorem scales_from_unit {p H M : ℕ} (J : ℤ[X]) (ha : Approximation p H)
    (hr : ∀ k ≤ 2*M, ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * unitFactorial p H k *
      unitFactorial p H (2*M-k) = unitFactorial p H (2*M))
    (hs : ∀ k < 2*M, ∀ i j : ZMod (p^H),
      i * unitFactorial p H k = 1 → j * unitFactorial p H (2*M-k) = 1 →
      ((upper (p*M) (p*k) : ZMod (p^H)) = (unitFactorial p H (2*M)*i*j)*(upper M k : ℤ) ∧
       (lower (p*M) (p*k) : ZMod (p^H)) = (unitFactorial p H (2*M)*i*j)*(lower M k : ℤ))) :
    ∀ k < 2*M, scales p H M J k := by
  obtain ⟨Q, hQ⟩ := ha
  let inv (k : ℕ) : ZMod (p^H) := ((1+(p:ℤ)^3*Q.eval (-(k:ℤ)) : ℤ) : ZMod (p^H))
  intro k hk
  have h1 := (hQ k).2
  have h2 := (hQ (2*M-k)).2
  have he : unitFactorial p H (2*M) * inv k * inv (2*M-k) =
      ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) := by
    change inv k * unitFactorial p H k = 1 at h1
    change inv (2*M-k) * unitFactorial p H (2*M-k) = 1 at h2
    rw [← hr k hk.le]
    calc
      _ = ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * (inv k * unitFactorial p H k) *
          (inv (2*M-k) * unitFactorial p H (2*M-k)) := by ring
      _ = _ := by rw [h1,h2]; ring
  simpa only [he, scales] using hs k hk (inv k) (inv (2*M-k)) h1 h2

private theorem scale_value {p H M k : ℕ} {J : ℤ[X]} (h : scales p H M J k) :
    (E (p*M) (p*k) : ZMod (p^H)) =
      ((J.eval (k:ℤ) : ℤ) : ZMod (p^H))^7 * (E M k : ℤ) := by
  unfold E addend delta
  push_cast
  rw [h.1,h.2]
  ring

theorem multiple_shell {p H M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (J W : ℤ[X])
    (hS : ∀ k < 2*M, scales p H M J k)
    (hW : ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z^7-1 = (p:ZMod (p^H))^3 * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧
      (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H)))):
    ∃ P : ℤ[X], ∀ k < M,
      E (p*M) (p*k) - E M k ≡
        (p:ℤ)^3 * M * k * (2*(M:ℤ)-k) * P.eval (((M:ℤ)-k)^2) * E M k
        [ZMOD (p:ℤ)^H] := by
  obtain ⟨A, _, hA⟩ := BallotGamma.parity_parts (W.comp (C (M:ℤ)-X))
  refine ⟨C (2:ℤ)*A, ?_⟩
  intro k hk
  let d := 2*M-k
  let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
  let K : ZMod (p^H) := (p:ZMod (p^H))^3 * M * k * d
  have hkle : k ≤ 2*M := by omega
  have hdle : d ≤ 2*M := Nat.sub_le _ _
  have hd : 2*M-d=k := by dsimp [d]; omega
  have hdz : (d:ℤ)=2*(M:ℤ)-k := by dsimp [d]; push_cast [Nat.cast_sub hkle]; ring
  have ha := (hW k hkle).1
  have ha' : z^7-1 = 2*K*((W.eval (k:ℤ):ℤ):ZMod (p^H)) := by
    change z^7-1 = (p:ZMod (p^H))^3 * (2*M:ℕ) * k * d * _ at ha
    push_cast at ha
    dsimp only [K]
    linear_combination ha
  have hb := (hW d hdle).1
  have hz := (hW k hkle).2
  change z = ((J.eval (d:ℤ):ℤ):ZMod (p^H)) at hz
  have hb' : z^7-1 = 2*K*((W.eval (d:ℤ):ℤ):ZMod (p^H)) := by
    change ((J.eval (d:ℤ):ℤ):ZMod (p^H))^7-1 =
      (p:ZMod (p^H))^3*(2*M:ℕ)*d*(2*M-d:ℕ)*_ at hb
    rw [hd, ← hz] at hb
    push_cast at hb
    dsimp only [K]
    linear_combination hb
  have h2 : IsUnit (2 : ZMod (p^H)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p^H)).2
      ((hp.odd_of_ne_two (by omega)).coprime_two_left.pow_right H)
  have hs : z^7-1 = K*(((W.eval (k:ℤ):ℤ):ZMod (p^H)) + ((W.eval (d:ℤ):ℤ):ZMod (p^H))) := by
    apply h2.mul_left_cancel
    linear_combination ha'+hb'
  have ep : W.eval (k:ℤ) + W.eval (d:ℤ) =
      (C (2:ℤ)*A).eval (((M:ℤ)-k)^2) := by
    have e := (hA ((M:ℤ)-k)).1
    simp only [eval_comp,eval_sub,eval_C,eval_X] at e
    rw [show (M:ℤ)-(M-k)=k by ring, show (M:ℤ)- -(M-k)=(d:ℤ) by rw [hdz]; ring] at e
    simpa only [eval_mul,eval_C] using e
  have epr := congrArg (Int.castRingHom (ZMod (p^H))) ep
  change ((W.eval (k:ℤ) + W.eval (d:ℤ) : ℤ) : ZMod (p^H)) = _ at epr
  rw [Int.cast_add] at epr
  rw [epr] at hs
  have he := scale_value (hS k (by omega))
  change (E (p*M) (p*k) : ZMod (p^H)) = z^7*(E M k : ℤ) at he
  rw [show (p:ℤ)^H=((p^H:ℕ):ℤ) by norm_cast, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  dsimp only [K] at hs
  have hdR : (d : ZMod (p^H)) = 2*(M : ZMod (p^H))-k := by
    dsimp only [d]
    rw [Nat.cast_sub hkle, Nat.cast_mul, Nat.cast_ofNat]
  rw [hdR] at hs
  linear_combination he + (E M k : ZMod (p^H))*hs

end BallotSeven
end

-- UnitShell.lean
section
namespace BallotSeven

open Finset Polynomial

noncomputable section

private abbrev unitEval (p H k : ℕ) : ℤ[X] →+* ZMod (p^H) :=
  (Int.castRingHom (ZMod (p^H))).comp (evalRingHom (k:ℤ))

@[simp] private theorem unitEval_C (p H k : ℕ) (a : ℤ) : unitEval p H k (C a) = a := by
  simp [unitEval]

@[simp] private theorem unitEval_X (p H k : ℕ) : unitEval p H k X = k := by
  simp [unitEval]

private def invPoly (p H i : ℕ) : ℤ[X] :=
  (C (p:ℤ)*X+C (i:ℤ)) ^ (Nat.totient (p^H)-1)

private def jump (p H M i : ℕ) : ℤ[X] :=
  C (2*(p:ℤ)*M)*invPoly p H i - 1

private def pathPoly (p H M s : ℕ) : ℤ[X] :=
  ∏ j ∈ range s, jump p H M (j+1)

private def piecePoly (p H M i : ℕ) : ℤ[X] :=
  let z := invPoly p H i
  let t := C (2*(p:ℤ)*M)*z
  4*z^2*(21*(t-2)^5 + 35*t^2*(t-2)^3 + 7*t^4*(t-2)) * (pathPoly p H M (i-1))^7

private def allPieces (p H M : ℕ) : ℤ[X] := ∑ i ∈ Ico 1 p, piecePoly p H M i

private theorem invPoly_spec (p H k i : ℕ) (hp : p.Prime) (hi : i ∈ Ico 1 p) :
    (((p*k+i:ℕ):ZMod (p^H))) * unitEval p H k (invPoly p H i) = 1 := by
  have hpos := Nat.totient_pos.mpr (pow_pos hp.pos H)
  have hn : (p*k+i).Coprime p := by
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact (Nat.coprime_of_lt_prime (by omega) hb hp).symm
  have hpow := Nat.ModEq.pow_totient (hn.pow_right H)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hpow
  unfold invPoly
  simp only [map_pow, map_add, map_mul, unitEval_C, unitEval_X, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  rw [← pow_succ', show (p^H).totient-1+1=(p^H).totient by omega]
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcast

private theorem pair_sum_recurrence (A j : ℕ) (hA : 0<A) :
    ((j+1:ℕ):ℤ) * (upper A (j+1)+upper A j) = 2*(A:ℤ)*upper A j := by
  have h := Nat.add_one_mul_choose_eq (2*A-1) j
  rw [Nat.choose_succ_succ, show 2*A-1+1=2*A by omega] at h
  have q := congrArg (fun x:ℕ => (x:ℤ)) h
  unfold upper
  push_cast at q ⊢
  linear_combination -q

private theorem adjacent (p H M k j : ℕ) (hp : p.Prime) (hM : 0<M) (hj : j+1<p) :
    let a := (upper (p*M) (p*k+(j+1)) : ZMod (p^H))
    let b := (upper (p*M) (p*k+j) : ZMod (p^H))
    let z := unitEval p H k (invPoly p H (j+1))
    a+b = 2*(p:ZMod (p^H))*M*z*b := by
  dsimp only
  have hh := congrArg (fun z:ℤ => (z:ZMod (p^H)))
    (pair_sum_recurrence (p*M) (p*k+j) (Nat.mul_pos hp.pos hM))
  push_cast at hh
  rw [show p*k+j+1=p*k+(j+1) by omega] at hh
  have hi := invPoly_spec p H k (j+1) hp (mem_Ico.mpr ⟨by omega,hj⟩)
  push_cast at hi
  let a : ZMod (p^H) := upper (p*M) (p*k+(j+1))
  let b : ZMod (p^H) := upper (p*M) (p*k+j)
  let z := unitEval p H k (invPoly p H (j+1))
  change a+b=2*(p:ZMod (p^H))*M*z*b
  change ((p:ZMod (p^H))*k+j+1)*(a+b)=2*((p:ZMod (p^H))*M)*b at hh
  change ((p:ZMod (p^H))*k+(j+1))*z=1 at hi
  linear_combination z*hh-(a+b)*hi

private theorem path_spec (p H M k s : ℕ) (hp : p.Prime) (hM : 0<M) (hs : s<p) :
    (upper (p*M) (p*k+s) : ZMod (p^H)) =
      unitEval p H k (pathPoly p H M s) * (upper (p*M) (p*k) : ZMod (p^H)) := by
  induction s with
  | zero => simp [pathPoly]
  | succ s ih =>
    have h := adjacent p H M k s hp hM hs
    dsimp only at h
    have hi := ih (by omega : s<p)
    have he : pathPoly p H M (s+1) = pathPoly p H M s * jump p H M (s+1) := prod_range_succ _ _
    rw [he, map_mul, jump]
    simp only [map_sub, map_mul, map_one, unitEval_C, Int.cast_ofNat, Int.cast_natCast]
    rw [hi] at h
    linear_combination h

private theorem single_piece (p H M k i : ℕ) (hp : p.Prime) (hM : 0<M) (hi : i ∈ Ico 1 p) :
    (E (p*M) (p*k+i) : ZMod (p^H)) =
      (p:ZMod (p^H))^2*M^2*(upper (p*M) (p*k) : ZMod (p^H))^7 *
        unitEval p H k (piecePoly p H M i) := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  let a : ZMod (p^H) := upper (p*M) (p*k+(j+1))
  let b : ZMod (p^H) := upper (p*M) (p*k+j)
  let u : ZMod (p^H) := upper (p*M) (p*k)
  let z := unitEval p H k (invPoly p H (j+1))
  let v := unitEval p H k (pathPoly p H M j)
  have hpv : b=v*u := path_spec p H M k j hp hM (by omega)
  have hab : a+b=2*(p:ZMod (p^H))*M*z*b := adjacent p H M k j hp hM h2
  have hd : a-b=(2*(p:ZMod (p^H))*M*z-2)*b := by linear_combination hab
  have hor : lower (p*M) (p*k+(j+1)) = upper (p*M) (p*k+j) := by
    simp [lower,upper,show p*k+(j+1)-1=p*k+j by omega]
  unfold E addend delta
  rw [hor]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  unfold piecePoly
  simp only [Nat.succ_sub_one, map_mul,map_pow,map_add,map_sub,map_ofNat,unitEval_C,
    Int.cast_natCast]
  let t := 2*(p:ZMod (p^H))*M*z
  change (a+b)^2*(21*(a-b)^5 + 35*(a+b)^2*(a-b)^3 + 7*(a+b)^4*(a-b)) =
    (p:ZMod (p^H))^2*M^2*u^7*(4*z^2*(21*(t-2)^5 + 35*t^2*(t-2)^3 + 7*t^4*(t-2))*v^7)
  change a+b = t*b at hab
  change a-b = (t-2)*b at hd
  rw [hab,hd,hpv]
  unfold t
  ring

private abbrev reducePoly (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))

@[simp] private theorem reducePoly_C (p : ℕ) (z : ℤ) : reducePoly p (C z) = C (z:ZMod p) := by
  simp [reducePoly]

@[simp] private theorem reducePoly_X (p : ℕ) : reducePoly p X = X := by simp [reducePoly]

private theorem reduce_inv (p H i : ℕ) :
    reducePoly p (invPoly p H i) = (C (i:ZMod p))^((p^H).totient-1) := by
  simp [invPoly]

private theorem reduce_path (p H M s : ℕ) :
    reducePoly p (pathPoly p H M s) = (-1)^s := by
  simp [pathPoly,jump]

private theorem reduce_piece (p H M i : ℕ) :
    reducePoly p (piecePoly p H M i) = -2688 *
      ((C (i:ZMod p))^((p^H).totient-1))^2 * ((-1)^(i-1))^7 := by
  simp only [piecePoly,map_mul,map_pow,map_add,map_sub,map_ofNat,reducePoly_C,reduce_inv,reduce_path]
  simp
  ring

private theorem sign_pair {R : Type*} [CommRing R] (p i : ℕ) (ho : Odd p)
    (h1 : 1 ≤ i) (h2 : i < p) : (-1:R)^(p-i-1) = -((-1:R)^(i-1)) := by
  obtain ⟨d,hd⟩ := ho
  rcases Nat.even_or_odd' (i-1) with ⟨e,he|he⟩
  · rw [he, show p-i-1 = 2*(d-e-1)+1 by omega, pow_succ, pow_mul, pow_mul]
    norm_num
  · rw [he, show p-i-1 = 2*(d-e-1) by omega, pow_succ, pow_mul, pow_mul]
    norm_num

private theorem pieces_divisible (p H M : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    C (p:ℤ) ∣ allPieces p H M := by
  let : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) := reducePoly p (piecePoly p H M i)
  have pair (i : ℕ) (hi : i ∈ Ico 1 p) : f (p-i) = -f i := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    dsimp only [f]
    rw [reduce_piece,reduce_piece,sign_pair p i (hp.odd_of_ne_two (by omega)) h₁ h₂,
      Nat.cast_sub h₂.le, ZMod.natCast_self,zero_sub,map_neg]
    have hh (z : (ZMod p)[X]) (e : ℕ) : ((-z)^e)^2=(z^e)^2 := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm e 2,pow_mul,pow_mul,neg_sq]
    rw [hh (C (i:ZMod p))]
    ring
  have href : ∑ i ∈ Ico 1 p, f (p-i) = ∑ i ∈ Ico 1 p, f i := by
    simpa using Finset.sum_Ico_reflect f 1 (Nat.le_succ p)
  rw [sum_congr rfl pair, sum_neg_distrib] at href
  have h20 : (2:ZMod p) ≠ 0 := by
    have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).1 hh)
  have h2poly : (2:(ZMod p)[X]) ≠ 0 := by
    intro he
    apply h20
    have hh := congrArg (fun q:(ZMod p)[X] => q.eval 0) he
    simpa using hh
  have hz : reducePoly p (allPieces p H M) = 0 := by
    rw [allPieces,map_sum]
    change ∑ i ∈ Ico 1 p, f i = 0
    exact (mul_eq_zero.mp (show (2:(ZMod p)[X])*(∑ i ∈ Ico 1 p, f i)=0 by
      linear_combination -href)).resolve_left h2poly
  apply (C_dvd_iff_dvd_coeff _ _).2
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  have e := congrArg (fun q : (ZMod p)[X] => q.coeff i) hz
  simpa [reducePoly] using e

private def Eblock (p M k : ℕ) : ℤ := ∑ i ∈ Ico 1 p, E (p*M) (p*k+i)

private theorem reflect_E (N t : ℕ) (ht : 0<t) (ht' : t<2*N) :
    E N (2*N-t) = - E N t := by
  have a : upper N (2*N-t) = lower N t := by
    unfold upper lower
    rw [if_neg (by omega : t≠0), Nat.choose_symm_of_eq_add
      (show 2*N-1=2*N-t+(t-1) by omega)]
  have b : lower N (2*N-t) = upper N t := by
    unfold upper lower
    rw [if_neg (by omega : 2*N-t≠0),Nat.choose_symm_of_eq_add
      (show 2*N-1=(2*N-t-1)+t by omega)]
  unfold E addend delta
  rw [a,b]
  ring

private theorem reflect_block (p M k : ℕ) (hk : k<2*M) :
    Eblock p M (2*M-1-k) = - Eblock p M k := by
  unfold Eblock
  have reflect : (∑ i ∈ Ico 1 p, E (p*M) (p*(2*M-1-k)+(p-i))) =
      ∑ i ∈ Ico 1 p, E (p*M) (p*(2*M-1-k)+i) := by
    simpa using sum_Ico_reflect (fun i => E (p*M) (p*(2*M-1-k)+i)) 1 (Nat.le_succ p)
  rw [← reflect, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have h := congrArg (fun t : ℕ => p*t) (show (2*M-1-k)+k+1=2*M by omega)
  change p*((2*M-1-k)+k+1)=p*(2*M) at h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,show p*(2*M)=2*(p*M) by ring] at h
  have hsum : p*(2*M-1-k)+(p-i)=2*(p*M)-(p*k+i) := by omega
  simpa only [Nat.add_sub_cancel,hsum] using reflect_E (p*M) (p*k+i) (by omega) (by omega)

private theorem general_block (p H M : ℕ) (hp : p.Prime) (h5 : 5≤p) (hM : 0<M)
    (J : ℤ[X]) (hJ : ∀ k<2*M, (upper (p*M) (p*k):ZMod (p^H)) =
      ((J.eval (k:ℤ):ℤ):ZMod (p^H))*(upper M k:ZMod (p^H))) :
    ∃ V : ℤ[X], ∀ k<2*M, (Eblock p M k:ZMod (p^H)) =
      (p:ZMod (p^H))^3*M^2*(upper M k:ZMod (p^H))^7*unitEval p H k V := by
  obtain ⟨v,hv⟩ := pieces_divisible p H M hp h5
  refine ⟨J^7*v,fun k hk => ?_⟩
  have h : (Eblock p M k : ZMod (p^H)) = (p:ZMod (p^H))^2*M^2*
      (upper (p*M) (p*k):ZMod (p^H))^7*unitEval p H k (allPieces p H M) := by
    unfold Eblock allPieces
    rw [Int.cast_sum,map_sum,mul_sum]
    exact sum_congr rfl (fun i hi => single_piece p H M k i hp hM hi)
  rw [h,hv,map_mul,unitEval_C,hJ k hk,map_mul,map_pow]
  rw [show unitEval p H k J = ((J.eval (k:ℤ):ℤ):ZMod (p^H)) from rfl, Int.cast_natCast]
  ring

private theorem intEval_cast {R : Type*} [CommRing R] (q : ℤ[X]) (a : ℤ) :
    ((q.eval a : ℤ) : R) = BallotGamma.atZ q (a:R) := by
  simpa only [BallotGamma.atZ_int, Int.coe_castRingHom] using
    BallotGamma.hom_atZ (Int.castRingHom R) q a

/-- The unit-index block is represented by an odd polynomial in 2M-1-2k,
with the full factor p³M² present before the central binomial weight. -/
theorem unit_shell (p H M : ℕ) (hp : p.Prime) (h5 : 5≤p) (_hH : 0<H) (hM : 0<M)
    (J : ℤ[X]) (hJ : ∀ k<2*M, (upper (p*M) (p*k):ZMod (p^H)) =
      ((J.eval (k:ℤ):ℤ):ZMod (p^H))*(upper M k:ZMod (p^H))) :
    ∃ Q : ℤ[X], ∀ k<M, let x : ℤ := 2*(M:ℤ)-1-2*k
      (∑ i ∈ Ico 1 p, E (p*M) (p*k+i)) ≡
        (p:ℤ)^3*(M:ℤ)^2*upper M k^7*x*Q.eval (x^2) [ZMOD (p:ℤ)^H] := by
  obtain ⟨V,hV⟩ := general_block p H M hp h5 hM J hJ
  obtain ⟨w,hw⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=H)
  let A : ℤ := (w:ℤ)+1
  have hhalf : (2:ZMod (p^H))*(A:ZMod (p^H))=1 := by
    have q := congrArg (fun b:ℕ => (b:ZMod (p^H))) (show 2*(w+1)=p^H+1 by omega)
    rw [Nat.cast_add, ZMod.natCast_self,zero_add,Nat.cast_one] at q
    simpa [A] using q
  let c : ℤ := 2*(M:ℤ)-1
  let V' := V.comp (C A * (C c-X))
  obtain ⟨_,Q,hQ⟩ := BallotGamma.parity_parts V'
  refine ⟨Q,fun k hk => ?_⟩
  let x : ℤ := 2*(M:ℤ)-1-2*k
  let k' := 2*M-1-k
  have hk' : k'<2*M := by dsimp [k']; omega
  have hkc : (k':ℤ) = c-k := by
    dsimp [k',c]
    rw [Nat.cast_sub (by omega : k≤2*M-1), Nat.cast_sub (by omega : 1≤2*M)]
    push_cast
    ring
  have hu : upper M k' = upper M k := by
    unfold upper k'
    rw [Nat.choose_symm (by omega : k≤2*M-1)]
  let T : ZMod (p^H) := (p:ZMod (p^H))^3 * M^2 * (upper M k:ZMod (p^H))^7
  have left : (Eblock p M k:ZMod (p^H)) = T*BallotGamma.atZ V (k:ZMod (p^H)) := by
    have h := hV k (by omega)
    change (Eblock p M k:ZMod (p^H)) = T*((V.eval (k:ℤ):ℤ):ZMod (p^H)) at h
    simpa only [intEval_cast,Int.cast_natCast] using h
  have right : -(Eblock p M k:ZMod (p^H)) = T*BallotGamma.atZ V (k':ZMod (p^H)) := by
    have h := hV k' hk'
    rw [hu, show Eblock p M k' = -Eblock p M k from reflect_block p M k (by omega),
      Int.cast_neg] at h
    change -(Eblock p M k:ZMod (p^H)) = T*((V.eval (k':ℤ):ℤ):ZMod (p^H)) at h
    simpa only [intEval_cast,Int.cast_natCast] using h
  have harg1 : ((A*(c-x):ℤ):ZMod (p^H)) = (k:ZMod (p^H)) := by
    rw [show c-x=2*k by dsimp [c,x]; ring]
    push_cast
    linear_combination (k:ZMod (p^H))*hhalf
  have harg2 : ((A*(c- -x):ℤ):ZMod (p^H)) = (k':ZMod (p^H)) := by
    rw [show c- -x=2*(k':ℤ) by rw [hkc]; dsimp [c,x]; ring]
    push_cast
    linear_combination (k':ZMod (p^H))*hhalf
  have hodd : BallotGamma.atZ V (k:ZMod (p^H)) - BallotGamma.atZ V (k':ZMod (p^H)) =
      2*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)) := by
    have h := congrArg (fun b:ℤ => (b:ZMod (p^H))) (hQ x).2
    simp only [V',eval_comp,eval_mul,eval_C,eval_sub,eval_X] at h
    rw [Int.cast_sub,intEval_cast,intEval_cast,harg1,harg2] at h
    simpa only [Int.cast_mul,Int.cast_ofNat] using h
  have he : 2*(Eblock p M k:ZMod (p^H)) = 2*(T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H))) := by
    linear_combination left-right+T*hodd
  have un : (Eblock p M k:ZMod (p^H)) = T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)) := by
    calc
      _ = (A:ZMod (p^H))*(2*(Eblock p M k:ZMod (p^H))) := by linear_combination -(Eblock p M k:ZMod (p^H))*hhalf
      _ = _ := by rw [he]; linear_combination (T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)))*hhalf
  change Eblock p M k ≡ (p:ℤ)^3*(M:ℤ)^2*upper M k^7*x*Q.eval (x^2) [ZMOD (p:ℤ)^H]
  rw [← Nat.cast_pow (α:=ℤ), ← ZMod.intCast_eq_intCast_iff]
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,T] using un

end
end BallotSeven
end

-- Valuation.lean
section
namespace BallotSeven

open OMA.S_oeis_a361892

def full (N : ℕ) : ℕ := (2*N).choose N

theorem full_twice_center (N : ℕ) (hN : 0 < N) : (full N : ℤ) = 2 * center N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold full center upper
  have he : 2 * (n+1) = (2*n+1)+1 := by omega
  rw [he]
  change (((2*n+1+1).choose (n+1) : ℕ) : ℤ) = 2 * ((2*n+1).choose n : ℤ)
  rw [Nat.choose_succ_succ (2*n+1) n, Nat.choose_symm_half, Nat.cast_add]
  ring

theorem integer_witness (N : ℕ) (hN : 0 < N) :
    ∃ u : ℤ, a N = (u : ℚ) ∧ 2 * S 7 (2*N-1) = (full N : ℤ)*u := by
  obtain ⟨u,hu⟩ := denominator_divides_seventh (2*N-1)
  rw [S_one N hN] at hu
  have hn : (center N : ℚ) ≠ 0 := by exact_mod_cast (center_pos N hN).ne'
  refine ⟨u, ?_, ?_⟩
  · rw [a, S_one N hN, hu, Int.cast_mul]
    exact mul_div_cancel_left₀ _ hn
  · rw [hu, full_twice_center N hN]
    ring

theorem relative_central (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hr : 0 < r) :
    (p : ℤ) ^ (3*r + padicValNat p (full (n*p^(r-1)))) ∣
      (full (n*p^r) : ℤ) - full (n*p^(r-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let M := n*p^(r-1)
  have hM : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hv : r-1 ≤ padicValNat p M :=
    (padicValNat_dvd_iff_le hM.ne').mp (dvd_mul_left _ _)
  have hJ := B02R2EpochKazan.kazan p (2*M) M hp hp5 (by omega)
  rw [show 2*M-M=M by omega, min_self] at hJ
  have hidx : n*p^r = M*p := by dsimp [M]; rw [Nat.mul_assoc, ← pow_succ]; congr 2; omega
  have le : 3*r + padicValNat p ((2*M).choose M) ≤
      padicValNat p ((2*M).choose M) + (3 + 3*padicValNat p M) := by omega
  have hd := dvd_trans (pow_dvd_pow (p : ℤ) le) hJ
  change (p:ℤ) ^ (3*r + padicValNat p (full M)) ∣ (full (n*p^r):ℤ) - full M
  rw [hidx]
  simpa only [full, Nat.mul_assoc] using hd

/-- A positive integer produces exactly v_p(n) factors of p in a product. -/
private theorem peel (p s n : ℕ) (hp : p.Prime) (hn : 0 < n) (x : ℤ) :
    (p : ℤ) ^ (s + padicValNat p n) ∣ (n : ℤ) * x ↔ (p : ℤ)^s ∣ x := by
  let : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p n
  obtain ⟨q,hq⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have hcop : ¬ p ∣ q := by
    rintro ⟨u,hu⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn.ne'
    exact ⟨u, by conv_lhs => rw [hq, hu]
                 rw [pow_succ, Nat.mul_assoc]⟩
  have hqz : (n : ℤ) = (p : ℤ)^t * q := by exact_mod_cast hq
  have hnz : (p : ℤ)^t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hc : IsCoprime ((p : ℤ)^s) (q : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hcop)).pow_left
  change (p : ℤ)^(s+t) ∣ (n : ℤ)*x ↔ _
  rw [Nat.add_comm s t, pow_add, hqz, mul_assoc, mul_dvd_mul_iff_left hnz]
  constructor
  · exact hc.dvd_of_dvd_mul_left
  · exact fun h => dvd_mul_of_dvd_right h _

/-- The only remaining estimate concerns an unnormalized integer numerator.
Its exponent includes the carries in doubling the smaller index in base p. -/
def NumeratorGain : Prop :=
  ∀ p n r : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < r →
    (p : ℤ) ^ (3*r + padicValNat p (full (n*p^(r-1)))) ∣
      2 * (S 7 (2*(n*p^r)-1) - S 7 (2*(n*p^(r-1))-1))

theorem gain_step_iff (p n r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 0 < n) (hr : 0 < r) :
    (∃ z : ℤ, a (n*p^r) - a (n*p^(r-1)) = (p : ℚ)^(3*r)*z) ↔
    (p : ℤ)^(3*r + padicValNat p (full (n*p^(r-1)))) ∣
      2 * (S 7 (2*(n*p^r)-1) - S 7 (2*(n*p^(r-1))-1)) := by
  let N := n*p^r
  let M := n*p^(r-1)
  have hN : 0 < N := Nat.mul_pos hn (pow_pos hp.pos _)
  have hM : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  obtain ⟨u, hua, hus⟩ := integer_witness N hN
  obtain ⟨v, hva, hvs⟩ := integer_witness M hM
  have hC := relative_central p n r hp h5 hn hr
  let q : ℤ := (p : ℤ)^(3*r + padicValNat p (full M))
  have hdiff : q ∣ ((full N : ℤ)-full M)*u := dvd_mul_of_dvd_left hC u
  have key : 2 * (S 7 (2*N-1) - S 7 (2*M-1)) =
      ((full N : ℤ)-full M)*u + full M * (u-v) := by linear_combination hus - hvs
  have hf : 0 < full M := Nat.choose_pos (by omega : M ≤ 2*M)
  change (∃ z : ℤ, a N-a M = (p:ℚ)^(3*r)*z) ↔
    q ∣ 2 * (S 7 (2*N-1) - S 7 (2*M-1))
  rw [hua, hva, key, dvd_add_right hdiff]
  change _ ↔ (p:ℤ)^(3*r + padicValNat p (full M)) ∣ (full M : ℤ)*(u-v)
  rw [peel p (3*r) (full M) hp hf]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z, by exact_mod_cast hz⟩

theorem exact_gain : (type_of% @OMA.S_oeis_a361892.main) ↔ NumeratorGain := by
  exact ⟨fun h p n r hp h5 hn hr => (gain_step_iff p n r hp h5 hn hr).1 (h p hp h5 n r hn hr),
    fun h p hp h5 n r hn hr => (gain_step_iff p n r hp h5 hn hr).2 (h p n r hp h5 hn hr)⟩

end BallotSeven
end

-- Weighted.lean
section
/-!
The q-binomial polynomial, its cyclotomic factorization, and the proof of q-Lucas
below are due to @tchayen, originally submitted for A361888:
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a361888.lean
The passage from cyclotomic divisibility to integer divisibility also follows that
proof. The proof here includes both boundary terms and an even q-integer weight.
-/

namespace BallotSevenWeighted

open Polynomial Finset

noncomputable section

private def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      simp [qBinom, qBinom_eq_zero_of_lt h1, qBinom_eq_zero_of_lt h2]

private lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

private lemma eval_one_qBinom : ∀ n k : ℕ, (qBinom n k).eval 1 = (n.choose k : ℤ)
  | n, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
      simp only [qBinom, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        eval_one_qBinom n (k + 1), eval_one_qBinom n k, Nat.choose_succ_succ, Nat.cast_add]
      ring

private def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

private def qFact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qInt (i + 1)

private lemma qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  simp only [qInt, sum_range_add, Finset.mul_sum, pow_add]

private lemma eval_one_qInt (n : ℕ) : (qInt n).eval 1 = (n : ℤ) := by
  simp [qInt]

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 := by
  intro h
  have h1 : (qFact n).eval 1 = 0 := by rw [h, eval_zero]
  have h2 : (qFact n).eval 1 = ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) := by
    simp [qFact, eval_prod, eval_one_qInt]
  rw [h2] at h1
  have hpos : (0 : ℤ) < ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) :=
    Finset.prod_pos fun i _ => by positivity
  omega

private lemma qFact_mul_qBinom :
    ∀ n k : ℕ, k ≤ n → qFact k * qFact (n - k) * qBinom n k = qFact n
  | n, 0, _ => by simp [qFact, qBinom]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hkn : k = n := by omega
        subst hkn
        simp [qBinom_self, qFact]
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := qFact_mul_qBinom n (k + 1) hk1
        have ih2 := qFact_mul_qBinom n k hk0
        rw [hsub1]
        have hfk : qFact (k + 1) = qFact k * qInt (k + 1) := by
          simp [qFact, prod_range_succ]
        have hfnk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          rw [hsub2, qFact, prod_range_succ, ← qFact]
        have hfn1 : qFact (n + 1) = qFact n * qInt (n + 1) := by
          simp [qFact, prod_range_succ]
        have hadd : qInt (n - k) + X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          rw [← qInt_add]
          congr 1
          omega
        calc qFact (k + 1) * qFact (n - k) * qBinom (n + 1) (k + 1)
            = qFact (k + 1) * qFact (n - k) * qBinom n (k + 1) +
                X ^ (n - k) * (qFact (k + 1) * qFact (n - k) * qBinom n k) := by
                  simp only [qBinom]; ring
          _ = qInt (n - k) * (qFact (k + 1) * qFact (n - (k + 1)) * qBinom n (k + 1)) +
                X ^ (n - k) * qInt (k + 1) * (qFact k * qFact (n - k) * qBinom n k) := by
                  conv_lhs =>
                    arg 1; rw [hfnk]
                  conv_lhs =>
                    arg 2; rw [hfk]
                  ring
          _ = (qInt (n - k) + X ^ (n - k) * qInt (k + 1)) * qFact n := by
                  rw [ih1, ih2]; ring
          _ = qFact (n + 1) := by rw [hadd, hfn1]; ring

private lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qFact_mul_qBinom n (n - k) (Nat.sub_le n k)
  have h2 := qFact_mul_qBinom n k hk
  rw [Nat.sub_sub_self hk] at h1
  have h3 : (qFact k * qFact (n - k)) * qBinom n (n - k) =
      (qFact k * qFact (n - k)) * qBinom n k := by
    calc (qFact k * qFact (n - k)) * qBinom n (n - k)
        = qFact (n - k) * qFact k * qBinom n (n - k) := by ring
      _ = qFact n := h1
      _ = (qFact k * qFact (n - k)) * qBinom n k := h2.symm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k))) h3

private lemma qInt_eq_prod_cyclotomic (n : ℕ) (hn : 0 < n) :
    qInt n = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ :=
  (prod_cyclotomic_eq_geom_sum hn ℤ).symm

private lemma qFact_eq_prod_cyclotomic (N : ℕ) :
    qFact N = ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d) := by
  unfold qFact
  calc
    _ = ∏ j ∈ range N, ∏ d ∈ Icc 2 N, if d ∣ j + 1 then cyclotomic d ℤ else 1 := by
      refine prod_congr rfl fun j hj => ?_
      rw [qInt_eq_prod_cyclotomic _ (Nat.succ_pos _), ← prod_filter]
      congr 1
      ext d
      simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd1, hdvd, _⟩
        have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos j)
        have hle := Nat.le_of_dvd (Nat.succ_pos j) hdvd
        exact ⟨⟨by omega, hle.trans (mem_range.mp hj)⟩, hdvd⟩
      · rintro ⟨⟨hd, _⟩, hdvd⟩
        exact ⟨by omega, hdvd, Nat.succ_ne_zero j⟩
    _ = _ := by
      rw [prod_comm]
      refine prod_congr rfl fun d _ => ?_
      rw [← prod_filter, prod_const, Nat.card_multiples]

private lemma div_sub_add_eq (n m d : ℕ) (hm : m ≤ n) (hd : 0 < d) :
    n / d = m / d + (n - m) / d + if n % d < m % d then 1 else 0 := by
  have hdiv := Nat.add_div (a := m) (b := n - m) hd
  have hmod := Nat.add_mod m (n - m) d
  rw [Nat.add_sub_of_le hm] at hdiv hmod
  have hleft := Nat.mod_lt m hd
  have hright := Nat.mod_lt (n - m) hd
  by_cases h : d ≤ m % d + (n - m) % d
  · have hsmall : m % d + (n - m) % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsmall] at hmod
    simpa [h, show n % d < m % d by omega] using hdiv
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)] at hmod
    simpa [h, show ¬ n % d < m % d by omega] using hdiv
private lemma qBinom_eq_prod_cyclotomic (n m : ℕ) (hm : m ≤ n) :
    qBinom n m = ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
  have hext : ∀ k : ℕ, k ≤ n →
      qFact k = ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (k / d) := by
    intro k hk
    rw [qFact_eq_prod_cyclotomic k]
    refine Finset.prod_subset (Icc_subset_Icc_right hk) ?_
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    rw [Nat.div_eq_of_lt (by omega : k < d), pow_zero]
  have h1 : qFact m * qFact (n - m) *
      ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ = qFact n := by
    rw [hext m hm, hext (n - m) (Nat.sub_le n m), qFact_eq_prod_cyclotomic n]
    have hfilt : ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ =
        ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (if n % d < m % d then 1 else 0) := by
      rw [prod_filter]
      refine prod_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [hfilt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [← pow_add, ← pow_add, ← div_sub_add_eq n m d hm (by have := (mem_Icc.mp hd).1; omega)]
  have h2 := qFact_mul_qBinom n m hm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero m) (qFact_ne_zero (n - m))) (h2.trans h1.symm)

private lemma qBinom_monic (n m : ℕ) (hm : m ≤ n) : (qBinom n m).Monic := by
  rw [qBinom_eq_prod_cyclotomic n m hm]
  exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ

private lemma nat_tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma coeff_prod_qBinom (ζ : ℂ) :
    ∀ n k : ℕ,
      (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k =
        ζ ^ (k * (k - 1) / 2) * (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  | 0, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom, coeff_one]
  | n + 1, 0 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero,
        add_zero, coeff_prod_qBinom ζ n 0]
      simp [qBinom]
  | n + 1, k + 1 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, coeff_prod_qBinom ζ n (k + 1)]
      have hmul : ((∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))) * (C (ζ ^ n) * X)).coeff (k + 1) =
          ζ ^ n * (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k := by
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm]
      rw [hmul, coeff_prod_qBinom ζ n k]
      simp only [qBinom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
      by_cases hkn : k ≤ n
      · have htri : n + k * (k - 1) / 2 = (k + 1) * k / 2 + (n - k) := by
          have := nat_tri_succ k
          omega
        rw [Nat.add_sub_cancel]
        calc ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ n * (ζ ^ (k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k))
            = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ (n + k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [pow_add]; ring
          _ = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ ((k + 1) * k / 2 + (n - k)) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [htri]
          _ = ζ ^ ((k + 1) * k / 2) *
                (eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
                  ζ ^ (n - k) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k)) := by
                rw [pow_add]; ring
      · have hlt1 : n < k := by omega
        have hlt2 : n < k + 1 := by omega
        simp [qBinom_eq_zero_of_lt hlt1, qBinom_eq_zero_of_lt hlt2]

private lemma prod_one_add_pow_X {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∏ i ∈ range d, (1 + C (ζ ^ i) * (X : ℂ[X])) = 1 - (-X) ^ d := by
  apply Polynomial.funext
  intro z
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_neg]
  have h1 := hζ.pow_sub_pow_eq_prod_sub_mul (x := (1 : ℂ)) (y := -z) hd
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_nbij (fun i => ζ ^ i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact hζ.injOn_pow hi hj hij
  · intro μ hμ
    rw [Finset.mem_coe, mem_nthRootsFinset hd] at hμ
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨i, Finset.mem_coe.mpr (mem_range.mpr hi), rfl⟩
  · intro i _
    ring

private lemma prod_blocks_eq {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∀ q : ℕ, ∏ i ∈ range (q * d), (1 + C (ζ ^ i) * (X : ℂ[X])) = (1 - (-X) ^ d) ^ q
  | 0 => by simp
  | q + 1 => by
      rw [Nat.add_mul, one_mul, prod_range_add, prod_blocks_eq hd hζ q, pow_succ]
      congr 1
      have hshift : ∀ r : ℕ, ζ ^ (q * d + r) = ζ ^ r := by
        intro r
        rw [pow_add, mul_comm q d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      simp_rw [hshift]
      exact prod_one_add_pow_X hd hζ

private lemma two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (m - 1), by rw [ht]; ring⟩
  · rcases m with _ | m
    · simp
    · exact ⟨(m + 1) * t, by rw [Nat.add_sub_cancel]; nlinarith⟩

private lemma tri_add_eq (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + a * b + b * (b - 1) / 2 := by
  obtain ⟨x, hx⟩ := two_dvd_mul_pred (a + b)
  obtain ⟨y, hy⟩ := two_dvd_mul_pred a
  obtain ⟨z, hz⟩ := two_dvd_mul_pred b
  have h1 : (a + b) * (a + b - 1) / 2 = x := by rw [hx, Nat.mul_div_cancel_left x (by omega)]
  have h2 : a * (a - 1) / 2 = y := by rw [hy, Nat.mul_div_cancel_left y (by omega)]
  have h3 : b * (b - 1) / 2 = z := by rw [hz, Nat.mul_div_cancel_left z (by omega)]
  rw [h1, h2, h3]
  rcases a with _ | a
  · simp at hx hy ⊢; omega
  · rcases b with _ | b
    · rw [add_zero] at hx; simp at hz ⊢; omega
    · have hprod : (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1) =
          (a + 1) * (a + 1 - 1) + 2 * ((a + 1) * (b + 1)) + (b + 1) * (b + 1 - 1) := by
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
      omega

private lemma tri_div_mod (k d : ℕ) :
    k * (k - 1) / 2 = (k / d * d) * (k / d * d - 1) / 2 + (k / d * d) * (k % d) +
      (k % d) * (k % d - 1) / 2 := by
  have hk : k / d * d + k % d = k := by
    rw [mul_comm, Nat.div_add_mod]
  conv_lhs => rw [← hk]
  exact tri_add_eq (k / d * d) (k % d)

private lemma pow_tri_div_mod {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (k : ℕ) :
    ζ ^ (k * (k - 1) / 2) =
      (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) := by
  rw [tri_div_mod k d, pow_add, pow_add]
  have hmid : ζ ^ (k / d * d * (k % d)) = 1 := by
    rw [show k / d * d * (k % d) = d * (k / d * (k % d)) by ring, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hmid, mul_one]
  congr 1
  set q := k / d
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htpos : 0 < t := by omega
    have hneg : ζ ^ t = -1 := by
      have hsq : (ζ ^ t) ^ 2 = 1 := by
        rw [← pow_mul, show t * 2 = d by omega, hζ.pow_eq_one]
      have hne : ζ ^ t ≠ 1 := hζ.pow_ne_one_of_pos_of_lt htpos.ne' (by omega)
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · exact h
    have hexp : q * d * (q * d - 1) / 2 = t * (q * (q * d - 1)) := by
      have : q * d * (q * d - 1) = 2 * (t * (q * (q * d - 1))) := by
        rw [show d = 2 * t by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hneg]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hpar : Even (q * (q * d - 1)) ↔ Even ((d - 1) * q) := by
        have hodd1 : Odd (q * d - 1) := by
          refine ⟨q * t - 1, ?_⟩
          have h1 : 1 ≤ q * t := Nat.mul_pos (Nat.pos_of_ne_zero hq0) htpos
          have h2 : q * d = 2 * (q * t) := by rw [show d = 2 * t by omega]; ring
          omega
        have hodd2 : Odd (d - 1) := ⟨t - 1, by omega⟩
        simp [Nat.even_mul, Nat.not_even_iff_odd.mpr hodd1, Nat.not_even_iff_odd.mpr hodd2]
      by_cases hev : Even ((d - 1) * q)
      · rw [Even.neg_one_pow (hpar.mpr hev), Even.neg_one_pow hev]
      · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun h => hev (hpar.mp h))),
            Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
  · have h2 : 2 ∣ q * (q * d - 1) := by
      rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨s * (q * d - 1), by rw [hs]; ring⟩
      · have hqd_odd : Odd (q * d) := Odd.mul ⟨s, hs⟩ ⟨t, ht⟩
        obtain ⟨u, hu⟩ := hqd_odd
        refine ⟨q * u, ?_⟩
        rw [hu, Nat.add_sub_cancel]
        ring
    obtain ⟨m, hm⟩ := h2
    have hexp : q * d * (q * d - 1) / 2 = d * m := by
      have : q * d * (q * d - 1) = 2 * (d * m) := by
        calc q * d * (q * d - 1) = d * (q * (q * d - 1)) := by ring
          _ = d * (2 * m) := by rw [hm]
          _ = 2 * (d * m) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hζ.pow_eq_one, one_pow]
    have hev : Even ((d - 1) * q) := by
      refine ⟨t * q, ?_⟩
      rw [ht, Nat.add_sub_cancel]
      ring
    rw [Even.neg_one_pow hev]

private lemma qLucas {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (n k : ℕ) :
    (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ =
      ((n / d).choose (k / d) : ℂ) * (qBinom (n % d) (k % d)).eval₂ (Int.castRingHom ℂ) ζ := by
  have hd0 : 0 < d := by omega
  set P := ∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))
  set Q := ∏ r ∈ range (n % d), (1 + C (ζ ^ r) * (X : ℂ[X]))
  have hP : P = (1 - (-X) ^ d) ^ (n / d) * Q := by
    have hn : n = n / d * d + n % d := by
      rw [mul_comm, Nat.div_add_mod]
    conv_lhs => rw [show P = ∏ i ∈ range (n / d * d + n % d), (1 + C (ζ ^ i) * (X : ℂ[X])) by
      rw [← hn]]
    rw [prod_range_add, prod_blocks_eq hd0 hζ (n / d)]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have : ζ ^ (n / d * d + r) = ζ ^ r := by
      rw [pow_add, mul_comm (n / d) d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [this]
  have hpow : (1 - (-X : ℂ[X]) ^ d) ^ (n / d) =
      ∑ j ∈ range (n / d + 1),
        C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) := by
    have hbase : (1 - (-X : ℂ[X]) ^ d) = C ((-1 : ℂ) ^ (d - 1)) * X ^ d + 1 := by
      have hneg : (-X : ℂ[X]) ^ d = C ((-1 : ℂ) ^ d) * X ^ d := by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      have hsign : -((-1 : ℂ) ^ d) = (-1 : ℂ) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
        ring
      rw [hneg, sub_eq_add_neg, add_comm, ← neg_mul, ← map_neg, hsign]
    rw [hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, ← pow_mul, mul_comm d j]
    rw [show C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) =
      C (((n / d).choose j : ℂ)) * C ((-1 : ℂ) ^ ((d - 1) * j)) by rw [map_mul]]
    simp only [C_eq_natCast]
    ring
  have hcoeff : P.coeff k =
      ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d) := by
    rw [hP, hpow, Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ j ∈ range (n / d + 1),
        (C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) * Q).coeff k =
          if j = k / d then
            ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d)
          else 0 := by
      intro j _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hkdm : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
      split_ifs with hle hjeq hjeq
      · subst hjeq
        have : k - k / d * d = k % d := by omega
        rw [this]
      · have hgt : n % d < k - j * d := by
          have hmlt := Nat.mod_lt k hd0
          have hnlt := Nat.mod_lt n hd0
          have hjlt : j < k / d := by
            by_contra hge
            have h1 : (k / d + 1) * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, one_mul] at h1
            omega
          have h2 : (j + 1) * d ≤ k / d * d := Nat.mul_le_mul_right d hjlt
          rw [Nat.add_mul, one_mul] at h2
          omega
        have hQ0 : Q.coeff (k - j * d) = 0 := by
          rw [coeff_prod_qBinom ζ (n % d) (k - j * d), qBinom_eq_zero_of_lt hgt, eval₂_zero,
            mul_zero]
        rw [hQ0, mul_zero]
      · subst hjeq
        omega
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hgt : n / d < k / d := by
        simp only [mem_range] at hmem; omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  rw [coeff_prod_qBinom ζ n k, coeff_prod_qBinom ζ (n % d) (k % d)] at hcoeff
  rw [pow_tri_div_mod hd hζ k] at hcoeff
  have hunit : (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (hζ.ne_zero (by omega))
  have hcoeff' :
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) =
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        (((n / d).choose (k / d) : ℂ) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := by
    calc _ = ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) *
            (ζ ^ ((k % d) * (k % d - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := hcoeff
      _ = _ := by ring
  exact mul_left_cancel₀ hunit hcoeff'

private lemma monic_dvd_of_map_rat_dvd {g f : ℤ[X]} (hg : g.Monic)
    (hdvd : g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) : g ∣ f := by
  apply (modByMonic_eq_zero_iff_dvd hg).mp
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_zero, map_modByMonic _ hg]
  exact (modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hdvd

private def qWeighted (n m h a b : ℕ) : ℤ[X] :=
  ∑ k ∈ range (m+1),
    (qInt (n+1-k) - qInt k)^(2*h) *
      (qBinom n k ^ a * (if k=0 then 0 else qBinom n (k-1)) ^ b -
       qBinom n k ^ b * (if k=0 then 0 else qBinom n (k-1)) ^ a)

private lemma qInt_blocks {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d)
    (j r : ℕ) : (qInt (j*d+r)).eval₂ (Int.castRingHom ℂ) ζ =
      (qInt r).eval₂ (Int.castRingHom ℂ) ζ := by
  have h (t : ℕ) : (qInt t).eval₂ (Int.castRingHom ℂ) ζ * (ζ-1) = ζ^t-1 := by
    simpa [qInt, eval₂_finsetSum] using (geom_sum_mul ζ t)
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hζ.ne_one hd))
  rw [h,h,pow_add,mul_comm j d,pow_mul,hζ.pow_eq_one,one_pow,one_mul]

private lemma weighted_zero {ζ : ℂ} {d n m h a b : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (hm : m ≤ n) (hg : n % d < m % d) :
    (qWeighted n m h a b).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  have hd0 : 0 < d := by omega
  let s := n % d
  have hs : s+1 < d := by have := Nat.mod_lt m hd0; dsimp [s]; omega
  let qi (u : ℕ) := (qInt u).eval₂ (Int.castRingHom ℂ) ζ
  let c (k : ℕ) := (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  let bb (r : ℕ) := (qBinom s r).eval₂ (Int.castRingHom ℂ) ζ
  let bp (r : ℕ) := if r=0 then (0 : ℂ) else bb (r-1)
  let coeff (j : ℕ) : ℂ := (n/d).choose j
  let anti (x y : ℂ) := x^a*y^b - x^b*y^a
  let z (j r : ℕ) := (qi (s+1-r)-qi r)^(2*h) * anti (coeff j*bb r) (coeff j*bp r)
  have hd_k (k : ℕ) : k/d*d + k%d = k := by rw [mul_comm, Nat.div_add_mod]
  have hc (k : ℕ) : c k = coeff (k/d)*bb (k%d) := qLucas hd hζ n k
  have hbb₀ (r : ℕ) (hr : s < r) : bb r = 0 := by simp [bb,qBinom_eq_zero_of_lt hr]
  have hbb (r : ℕ) (hr : r ≤ s) : bb (s-r) = bb r := by simp [bb,qBinom_symm s r hr]
  have hb (k : ℕ) : (if k=0 then 0 else c (k-1)) = coeff (k/d)*bp (k%d) := by
    by_cases hk : k=0
    · simp [hk,bp]
    rw [if_neg hk]
    by_cases hr : k%d=0
    · rw [hr,show bp 0 = 0 by simp [bp],mul_zero,hc]
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hr
      obtain _|q := q
      · simp_all
      · have hkm : k-1 = d*q+(d-1) := by rw [hq,Nat.mul_succ]; omega
        rw [hkm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d-1<d),hbb₀ (d-1) (by omega),
          mul_zero]
    · have hsub : k-1=d*(k/d)+(k%d-1) := by have := Nat.div_add_mod k d; omega
      have hlt : k%d-1<d := by have := Nat.mod_lt k hd0; omega
      rw [hc,hsub,Nat.mul_add_div hd0,Nat.div_eq_of_lt hlt,add_zero,Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
      simp [bp,hr]
  have hweight (k : ℕ) (hk : k ≤ m) (hr : k%d ≤ s+1) :
      qi (n+1-k) - qi k = qi (s+1-k%d) - qi (k%d) := by
    have hdiv : k/d ≤ n/d := Nat.div_le_div_right (hk.trans hm)
    have hdle := Nat.mul_le_mul_right d hdiv
    have htop : n+1-k = (n/d-k/d)*d+(s+1-k%d) := by
      rw [Nat.sub_mul]
      have hN : n/d*d+s=n := hd_k n
      have hk' := hd_k k
      omega
    have hup : qi (n+1-k) = qi (s+1-k%d) := htop ▸ qInt_blocks hd hζ _ _
    have hdown : qi k = qi (k%d) := by conv_lhs => rw [← hd_k k]; exact qInt_blocks hd hζ _ _
    rw [hup,hdown]
  have hEval : (qWeighted n m h a b).eval₂ (Int.castRingHom ℂ) ζ =
      ∑ k ∈ range (m+1), (qi (n+1-k)-qi k)^(2*h)*anti (c k) (if k=0 then 0 else c (k-1)) := by
    simp only [qWeighted, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_sub]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=0 <;> simp [hk,qi,c,anti]
  rw [hEval]
  have hf : (∑ k ∈ range (m+1), (qi (n+1-k)-qi k)^(2*h)*
      anti (c k) (if k=0 then 0 else c (k-1))) =
      ∑ k ∈ (range (m+1)).filter (fun k => k%d ≤ s+1), z (k/d) (k%d) := by
    rw [sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hb,hc]
    by_cases hr : k%d ≤ s+1
    · rw [if_pos hr,hweight k (by have := mem_range.1 hk; omega) hr]
    · have hr0 : k%d ≠ 0 := by omega
      have h00 : anti 0 0 = 0 := by unfold anti; ring
      simp [hr,hbb₀ (k%d) (by omega), bp, hr0, hbb₀ (k%d-1) (by omega),h00]
  rw [hf]
  have hbij : (∑ k ∈ (range (m+1)).filter (fun k => k%d ≤ s+1), z (k/d) (k%d)) =
      ∑ p ∈ range (m/d+1) ×ˢ range (s+2), z p.1 p.2 := by
    refine Finset.sum_nbij (fun k => (k/d,k%d)) ?_ ?_ ?_ (by intro k _; rfl)
    · intro k hk
      simp only [mem_filter,mem_range] at hk
      simp only [mem_product,mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ m)),by omega⟩
    · intro k₁ _ k₂ _ heq
      have hq := congr_arg Prod.fst heq
      have hr := congr_arg Prod.snd heq
      change k₁/d=k₂/d at hq
      change k₁%d=k₂%d at hr
      calc k₁ = k₁/d*d+k₁%d := (hd_k k₁).symm
           _ = k₂ := by rw [hq,hr,hd_k]
    · rintro ⟨j,r⟩ hjr
      simp only [Finset.mem_coe,mem_product,mem_range] at hjr
      have hr : r < d := by omega
      have hq : (j*d+r)/d=j := by rw [mul_comm,Nat.mul_add_div hd0,Nat.div_eq_of_lt hr,add_zero]
      have hrem : (j*d+r)%d=r := by rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
      have hle : j*d+r ≤ m := by
        have hM := hd_k m
        have hsm : s < m%d := hg
        obtain hj|hj := lt_or_eq_of_le (show j ≤ m/d by omega)
        · have hh := Nat.mul_le_mul_right d (show j+1 ≤ m/d by omega)
          rw [Nat.add_mul,one_mul] at hh
          omega
        · subst j; omega
      exact ⟨j*d+r,by simp [mem_range,hrem]; omega,
        by change ((j*d+r)/d,(j*d+r)%d)=(j,r); rw [hq,hrem]⟩
  rw [hbij,Finset.sum_product]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsym (r : ℕ) (hr : r ≤ s+1) : bb (s+1-r) = bp r := by
    by_cases h0 : r=0
    · simp [h0,bp,hbb₀ (s+1) (by omega)]
    · rw [show s+1-r=s-(r-1) by omega,hbb (r-1) (by omega)]
      simp [bp,h0]
  have hz (r : ℕ) (hr : r ∈ range (s+2)) : z j (s+1-r) = -z j r := by
    have hr' := mem_range.1 hr
    have hi : s+1-(s+1-r)=r := by omega
    have hp : bp (s+1-r) = bb r := by rw [← hsym (s+1-r) (by omega),hi]
    dsimp only [z]
    rw [hi,hsym r (by omega),hp,show qi r-qi (s+1-r) = -(qi (s+1-r)-qi r) by ring,
      pow_mul,pow_mul,neg_sq]
    unfold anti
    ring
  have href : (∑ r ∈ range (s+2), z j (s+1-r)) = ∑ r ∈ range (s+2), z j r := by
    simpa using Finset.sum_range_reflect (z j) (s+2)
  rw [Finset.sum_congr rfl hz, Finset.sum_neg_distrib] at href
  exact CharZero.neg_eq_self_iff.1 href

theorem choose_dvd_weighted (n m h a b : ℕ) (hm : m ≤ n) :
    (n.choose m : ℤ) ∣ ∑ k ∈ range (m+1), ((n : ℤ)+1-2*k)^(2*h) *
      ((n.choose k : ℤ)^a*(if k=0 then 0 else (n.choose (k-1) : ℤ))^b -
       (n.choose k : ℤ)^b*(if k=0 then 0 else (n.choose (k-1) : ℤ))^a) := by
  have hpoly : qBinom n m ∣ qWeighted n m h a b := by
    apply monic_dvd_of_map_rat_dvd (qBinom_monic n m hm)
    rw [qBinom_eq_prod_cyclotomic n m hm, Polynomial.map_prod]
    simp_rw [map_cyclotomic_int]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ _ d₂ _ hne
      exact cyclotomic.isCoprime_rat hne
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      have hd0 : 0 < d := by omega
      have hζ := Complex.isPrimitiveRoot_exp d (by omega)
      rw [cyclotomic_eq_minpoly_rat hζ hd0]
      apply minpoly.dvd ℚ
      rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        ext x; simp
      rw [hcomp]
      exact weighted_zero hd.1.1 hζ hm hd.2
  obtain ⟨Q,hQ⟩ := hpoly
  refine ⟨Q.eval 1,?_⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  rw [eval_mul,eval_one_qBinom] at hev
  rw [← hev]
  simp only [qWeighted,eval_finsetSum,eval_mul,eval_pow,eval_sub,eval_one_qBinom,eval_one_qInt]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range.1 hk
  rw [Nat.cast_sub (show k ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1-2*k = (n : ℤ)+1-k-k by ring]
  by_cases h0 : k=0 <;> simp [h0,eval_one_qBinom]

end
end BallotSevenWeighted
end

-- Moments.lean
section
/-!
Odd polynomial moments of the seventh power of a binomial row. The degree-five
argument was developed for A361889 in open-math-agents PR 50874. This module
uses the four antisymmetric monomial differences of degree seven. The only hypothesis
is divisibility for the weighted antisymmetric monomials in adjacent binomial
coefficients. Both transfers below use Pascal's rule and polynomial identities.
Source for the degree-five argument: Codex, A361889,
https://github.com/lefttosolve2/open-math-agents/pull/50874 .
-/

namespace BallotSevenMoments

open Finset

def leftCoeff (n k : ℕ) : ℤ := n.choose k

def rightCoeff (n k : ℕ) : ℤ :=
  if k = 0 then 0 else (n.choose (k-1) : ℤ)

def displacement (n k : ℕ) : ℤ := (n : ℤ) + 1 - 2*k

/-- The single input about divisibility of a weighted antisymmetric sum. -/
def WeightedDivisibility : Prop :=
  ∀ n m h a b : ℕ, m ≤ n → (n.choose m : ℤ) ∣
    ∑ k ∈ range (m+1), displacement n k ^ (2*h) *
      (leftCoeff n k ^ a * rightCoeff n k ^ b - leftCoeff n k ^ b * rightCoeff n k ^ a)

def center (M : ℕ) : ℤ := (2*M-1).choose (M-1)

def evenMoment (M d : ℕ) : ℤ :=
  ∑ k ∈ range M, ((M:ℤ)-k)^d * ((2*M).choose k : ℤ)^7

def oddMoment (M d : ℕ) : ℤ :=
  ∑ k ∈ range M, (2*(M:ℤ)-1-2*k)^d * ((2*M-1).choose k : ℤ)^7

private theorem pascal (n k : ℕ) :
    ((n+1).choose k : ℤ) = leftCoeff n k + rightCoeff n k := by
  cases k with
  | zero => simp [leftCoeff, rightCoeff]
  | succ k => simp [leftCoeff, rightCoeff, Nat.choose_succ_succ, add_comm]

theorem drift (n k : ℕ) :
    displacement n k * ((n+1).choose k:ℤ) =
      ((n:ℤ)+1) * (leftCoeff n k - rightCoeff n k) := by
  have h : (k:ℤ) * (n+1).choose k = ((n:ℤ)+1)*rightCoeff n k := by
    cases k with
    | zero => simp [rightCoeff]
    | succ k =>
      simp only [rightCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ]
      have e := congrArg (fun x : ℕ => (x:ℤ)) (Nat.add_one_mul_choose_eq n k)
      push_cast at e
      linear_combination -e
  rw [pascal] at h ⊢
  unfold displacement
  linear_combination -2*h

/-- A homogeneous antisymmetric polynomial of degree seven is a linear combination
of the four monomial differences with exponent pairs (7,0), (6,1), (5,2), and (4,3). -/
private theorem polynomial_seventh (H : WeightedDivisibility) (n m h s : ℕ)
    (hm : m ≤ n) (hs : s=1 ∨ s=3 ∨ s=5 ∨ s=7) :
    (n.choose m : ℤ) ∣
      ∑ k ∈ range (m+1), displacement n k ^ (2*h) *
        ((leftCoeff n k-rightCoeff n k)^s * (leftCoeff n k+rightCoeff n k)^(7-s)) := by
  let c₁ : ℤ := if s=1 then 5 else if s=3 then 1 else if s=5 then -3 else -7
  let c₂ : ℤ := if s=1 then 9 else if s=3 then -3 else if s=5 then 1 else 21
  let c₃ : ℤ := if s=1 then 5 else if s=3 then -3 else if s=5 then 5 else -35
  let term (a b k : ℕ) : ℤ := displacement n k ^ (2*h) *
      (leftCoeff n k ^ a * rightCoeff n k ^ b - leftCoeff n k ^ b * rightCoeff n k ^ a)
  have expand (k : ℕ) : displacement n k ^ (2*h) *
        ((leftCoeff n k-rightCoeff n k)^s * (leftCoeff n k+rightCoeff n k)^(7-s)) =
        term 7 0 k + c₁ * term 6 1 k + c₂ * term 5 2 k + c₃ * term 4 3 k := by
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num [term,c₁,c₂,c₃] <;> ring
  simp_rw [expand]
  simp only [sum_add_distrib, ← mul_sum]
  exact dvd_add (dvd_add (dvd_add (H n m h 7 0 hm)
    (dvd_mul_of_dvd_right (H n m h 6 1 hm) c₁))
    (dvd_mul_of_dvd_right (H n m h 5 2 hm) c₂))
    (dvd_mul_of_dvd_right (H n m h 4 3 hm) c₃)

private theorem move_powers (x b l r u c : ℤ) (s h : ℕ) (hs : s ≤ 7)
    (hb : b=l+r) (hx : x*b=u*(l-r)) :
    c^(2*h) * (x^(2*h+s)*b^7) =
      u^s * ((c*x)^(2*h) * ((l-r)^s * (l+r)^(7-s))) := by
  have hseven : b^7 = b^s * b^(7-s) := by rw [← pow_add, show s+(7-s)=7 by omega]
  calc
    _ = (c*x)^(2*h) * (x*b)^s * b^(7-s) := by
      rw [hseven,pow_add,mul_pow,mul_pow]; ring
    _ = _ := by rw [hx,hb,mul_pow u (l-r) s]; ring

private theorem even_piece (H : WeightedDivisibility) (M s h : ℕ)
    (hM : 0 < M) (hs : s=1 ∨ s=3 ∨ s=5 ∨ s=7) :
    center M * (M:ℤ)^s ∣ (2:ℤ)^(2*h) * evenMoment M (2*h+s) := by
  let n := 2*M-1
  have hn : n+1=2*M := by dsimp [n]; omega
  have hnz : (n:ℤ)+1=2*M := by exact_mod_cast hn
  have hc (k : ℕ) : displacement n k = 2*((M:ℤ)-k) := by
    unfold displacement
    rw [hnz]
    ring
  have hb (k : ℕ) : ((2*M).choose k : ℤ) = leftCoeff n k + rightCoeff n k := hn ▸ pascal n k
  have hx (k : ℕ) : ((M:ℤ)-k) * ((2*M).choose k : ℤ) =
      (M:ℤ) * (leftCoeff n k - rightCoeff n k) := by
    have e := drift n k
    rw [hn, hnz, hc] at e
    linarith only [e]
  have hsum : (2:ℤ)^(2*h) * evenMoment M (2*h+s) = (M:ℤ)^s *
      ∑ k ∈ range ((M-1)+1), displacement n k ^ (2*h) *
        ((leftCoeff n k-rightCoeff n k)^s * (leftCoeff n k+rightCoeff n k)^(7-s)) := by
    unfold evenMoment
    rw [show M-1+1=M by omega, mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hc]
    exact move_powers _ _ _ _ _ _ _ _ (by rcases hs with h|h|h|h <;> omega) (hb k) (hx k)
  rw [hsum]
  obtain ⟨q,hq⟩ := polynomial_seventh H n (M-1) h s (by dsimp [n]; omega) hs
  refine ⟨q, ?_⟩
  rw [hq]
  change (M:ℤ)^s * (center M*q) = _
  ring

/-- The power of two is absent for moments d ≤ 7. It is a unit at every odd prime. -/
theorem even_row_moment (H : WeightedDivisibility) (M d : ℕ) (hM : 0 < M) (hd : Odd d) :
    center M * (M:ℤ)^(min d 7) ∣ (2:ℤ)^(d-min d 7) * evenMoment M d := by
  obtain ⟨a,ha⟩ := hd
  let s := min d 7
  have hs : s=1 ∨ s=3 ∨ s=5 ∨ s=7 := by dsimp [s]; omega
  have he : 2*((d-s)/2) = d-s := by rcases hs with h|h|h|h <;> omega
  have he' : 2*((d-s)/2)+s = d := by dsimp [s] at *; omega
  have e := even_piece H M s ((d-s)/2) hM hs
  rwa [he',he] at e

/-- For the odd row, the full factor M times the central binomial coefficient divides
every odd moment. -/
theorem odd_row_moment (H : WeightedDivisibility) (M d : ℕ) (hM : 0 < M) (hd : Odd d) :
    (M:ℤ) * center M ∣ oddMoment M d := by
  obtain ⟨h,rfl⟩ := hd
  let n := 2*M-2
  have hn : n+1=2*M-1 := by dsimp [n]; omega
  have hnz : (n:ℤ)+1=2*(M:ℤ)-1 := by
    dsimp [n]
    rw [Nat.cast_sub (show 2≤2*M by omega)]
    push_cast
    ring
  have hc (k : ℕ) : displacement n k = 2*(M:ℤ)-1-2*k := by simp [displacement,hnz]
  have hcentral : (2*(M:ℤ)-1) * (n.choose (M-1):ℤ) = (M:ℤ)*center M := by
    have e := Nat.choose_mul_succ_eq n (M-1)
    rw [show n+1-(M-1)=M by dsimp [n]; omega] at e
    have q := congrArg (fun x:ℕ => (x:ℤ)) e
    push_cast at q
    rw [hn,hnz] at q
    unfold center
    linear_combination q
  have hs : oddMoment M (2*h+1) = (2*(M:ℤ)-1) *
      ∑ k ∈ range ((M-1)+1), displacement n k ^ (2*h) *
        ((leftCoeff n k-rightCoeff n k)^1 * (leftCoeff n k+rightCoeff n k)^(7-1)) := by
    unfold oddMoment
    rw [show M-1+1=M by omega, mul_sum]
    apply sum_congr rfl
    intro k _
    have hrow := pascal n k
    rw [hn] at hrow
    have e := drift n k
    rw [hn,hnz] at e
    have hp := move_powers (displacement n k) _ _ _ _ 1 1 h (by decide) hrow e
    simpa only [one_pow,one_mul,pow_one,hc] using hp
  rw [hs, ← hcentral]
  exact mul_dvd_mul_left _ (polynomial_seventh H n (M-1) h 1 (by dsimp [n]; omega) (Or.inl rfl))

end BallotSevenMoments
end

-- FromShell.lean
section
namespace BallotSeven

open Finset Polynomial OMA.S_oeis_a361892

private theorem weightedInput : BallotSevenMoments.WeightedDivisibility :=
  BallotSevenWeighted.choose_dvd_weighted

private def scaledKernel (M k : ℕ) : ℤ := (M:ℤ)*k*(2*(M:ℤ)-k)*E M k

private theorem scaledKernel_identity (M k : ℕ) (hM : 0 < M) :
    (M:ℤ)^4 * scaledKernel M k =
      ((2*M).choose k:ℤ)^7 *
        (7*(M:ℤ)^6*((M:ℤ)-k) + 28*(M:ℤ)^4*((M:ℤ)-k)^3 -
         14*(M:ℤ)^2*((M:ℤ)-k)^5 - 21*((M:ℤ)-k)^7) := by
  let t : ℤ := (M:ℤ)-k
  let B : ℤ := addend M k
  have hn : 2*M-1+1=2*M := by omega
  have hnz : ((2*M-1:ℕ):ℤ)+1=2*(M:ℤ) := by exact_mod_cast hn
  have hba : B = ((2*M).choose k:ℤ) := addend_eq_choose M k hM
  have hdel : (M:ℤ)*delta M k = t*B := by
    have e := BallotSevenMoments.drift (2*M-1) k
    unfold BallotSevenMoments.displacement at e
    rw [hn,hnz,← hba] at e
    change (2*(M:ℤ)-2*k)*B = 2*(M:ℤ)*delta M k at e
    dsimp [t]
    linarith only [e]
  have ep : (M:ℤ)^5 * E M k = B^7 * (21*t^5+35*(M:ℤ)^2*t^3+7*(M:ℤ)^4*t) := by
    calc
      _ = 21*((M:ℤ)*delta M k)^5*B^2 +
          35*(M:ℤ)^2*((M:ℤ)*delta M k)^3*B^4 +
          7*(M:ℤ)^4*((M:ℤ)*delta M k)*B^6 := by
        unfold E B
        ring
      _ = _ := by rw [hdel]; ring
  rw [← hba]
  change (M:ℤ)^4 * scaledKernel M k =
    B^7 * (7*(M:ℤ)^6*t+28*(M:ℤ)^4*t^3-14*(M:ℤ)^2*t^5-21*t^7)
  calc
    _ = ((M:ℤ)^2-t^2)*((M:ℤ)^5*E M k) := by unfold scaledKernel t; ring
    _ = _ := by rw [ep]; ring

private theorem supply_even (M j h : ℕ) (hM : 0 < M) (hj : Odd j) (hj7 : j ≤ 7) :
    center M * (M:ℤ)^7 ∣
      (M:ℤ)^(7-j) * ((2:ℤ)^(2*h)*BallotSevenMoments.evenMoment M (2*h+j)) := by
  have hod : Odd (2*h+j) := by
    obtain ⟨v,hv⟩ := hj
    exact ⟨h+v,by omega⟩
  let d := 2*h+j
  let s := min d 7
  have hs : j ≤ s := by dsimp [s,d]; omega
  have hd : d-s ≤ 2*h := by dsimp [s,d]; omega
  have hn := BallotSevenMoments.even_row_moment weightedInput M d hM hod
  change center M * (M:ℤ)^s ∣ (2:ℤ)^(d-s) * BallotSevenMoments.evenMoment M d at hn
  have hsdiv : center M * (M:ℤ)^j ∣ center M * (M:ℤ)^s :=
    mul_dvd_mul_left _ (pow_dvd_pow _ hs)
  have hbase : center M*(M:ℤ)^j ∣ (2:ℤ)^(2*h)*BallotSevenMoments.evenMoment M d :=
    dvd_trans (dvd_trans hsdiv hn) (mul_dvd_mul_right (pow_dvd_pow _ hd) _)
  have hl := mul_dvd_mul_left ((M:ℤ)^(7-j)) hbase
  have hprod : center M * (M:ℤ)^7 = (M:ℤ)^(7-j) * (center M * (M:ℤ)^j) := by
    calc
      _ = center M * ((M:ℤ)^j * (M:ℤ)^(7-j)) := by
        rw [← pow_add, show j+(7-j)=7 by omega]
      _ = _ := by ring
  rw [hprod]
  exact hl

private theorem scaled_monomial (M h : ℕ) (hM : 0 < M) :
    center M * (M:ℤ)^3 ∣ (2:ℤ)^(2*h) *
      ∑ k ∈ range M, scaledKernel M k * (((M:ℤ)-k)^2)^h := by
  let V := BallotSevenMoments.evenMoment M
  let T : ℤ := (2:ℤ)^(2*h)
  let W : ℤ := ∑ k ∈ range M, scaledKernel M k * (((M:ℤ)-k)^2)^h
  have hsum : (M:ℤ)^4 * W =
      7*(M:ℤ)^6*V (2*h+1) + 28*(M:ℤ)^4*V (2*h+3) -
      14*(M:ℤ)^2*V (2*h+5) - 21*V (2*h+7) := by
    unfold W V BallotSevenMoments.evenMoment
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc, scaledKernel_identity M k hM, ← pow_mul, pow_add, pow_add, pow_add, pow_add]
    ring
  have h1 := supply_even M 1 h hM ⟨0,rfl⟩ (by decide)
  have h3 := supply_even M 3 h hM ⟨1,rfl⟩ (by decide)
  have h5 := supply_even M 5 h hM ⟨2,rfl⟩ (by decide)
  have h7 := supply_even M 7 h hM ⟨3,rfl⟩ (by decide)
  change center M*(M:ℤ)^7 ∣ (M:ℤ)^6*(T*V (2*h+1)) at h1
  change center M*(M:ℤ)^7 ∣ (M:ℤ)^4*(T*V (2*h+3)) at h3
  change center M*(M:ℤ)^7 ∣ (M:ℤ)^2*(T*V (2*h+5)) at h5
  change center M*(M:ℤ)^7 ∣ (M:ℤ)^0*(T*V (2*h+7)) at h7
  simp only [pow_zero, one_mul] at h7
  obtain ⟨q1,hq1⟩ := h1
  obtain ⟨q3,hq3⟩ := h3
  obtain ⟨q5,hq5⟩ := h5
  obtain ⟨q7,hq7⟩ := h7
  refine ⟨7*q1+28*q3-14*q5-21*q7,?_⟩
  change T*W = _
  apply mul_left_cancel₀ (pow_ne_zero 4 (show (M:ℤ) ≠ 0 by exact_mod_cast hM.ne'))
  linear_combination T*hsum+7*hq1+28*hq3-14*hq5-21*hq7

private theorem polynomial_moments (D : ℤ) (N : ℕ) (f x : ℕ → ℤ)
    (hf : ∀ h : ℕ, D ∣ ∑ k ∈ range N, f k*(x k)^h) (P : ℤ[X]) :
    D ∣ ∑ k ∈ range N, f k*P.eval (x k) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => simp only [eval_add, mul_add, sum_add_distrib]; exact dvd_add hA hB
  | monomial h c =>
    simp only [eval_monomial]
    have he : (∑ k ∈ range N, f k*(c*x k^h)) = c * ∑ k ∈ range N, f k*x k^h := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [he]
    exact dvd_mul_of_dvd_right (hf h) c

private theorem odd_two_coprime (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    IsCoprime (p : ℤ) (2:ℤ) := by
  have hh : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hh)

private theorem multiple_poly (p H M : ℕ) (hp : p.Prime) (h5 : 5≤p) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^3 * ((M:ℤ)^3*center M)) (P : ℤ[X]) :
    (p:ℤ)^H ∣ ∑ k ∈ range M, ((p:ℤ)^3*scaledKernel M k)*P.eval (((M:ℤ)-k)^2) := by
  apply polynomial_moments
  intro h
  have hbase := scaled_monomial M h hM
  rw [mul_comm (center M)] at hbase
  have a := dvd_trans hD (mul_dvd_mul_left ((p:ℤ)^3) hbase)
  have hc := ((odd_two_coprime p hp h5).pow_left (m:=H)).pow_right (n:=2*h)
  apply hc.dvd_of_dvd_mul_left
  convert a using 1
  simp only [mul_assoc, ← mul_sum]
  ring

private theorem units_poly (p H M : ℕ) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^3 * ((M:ℤ)^3*center M)) (Q : ℤ[X]) :
    (p:ℤ)^H ∣ ∑ k ∈ range M,
      ((p:ℤ)^3*(M:ℤ)^2*upper M k^7*(2*(M:ℤ)-1-2*k))*Q.eval ((2*(M:ℤ)-1-2*k)^2) := by
  apply polynomial_moments
  intro h
  have he := BallotSevenMoments.odd_row_moment weightedInput M (2*h+1) hM ⟨h,rfl⟩
  change (M:ℤ)*center M ∣ BallotSevenMoments.oddMoment M (2*h+1) at he
  obtain ⟨u,hu⟩ := he
  apply dvd_trans hD
  refine ⟨u,?_⟩
  calc
    _ = (p:ℤ)^3*(M:ℤ)^2 * BallotSevenMoments.oddMoment M (2*h+1) := by
      unfold BallotSevenMoments.oddMoment upper
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [← pow_mul, pow_succ]
      ring
    _ = _ := by rw [hu]; ring

private theorem group_blocks (f : ℕ → ℤ) (p M : ℕ) :
    (∑ v ∈ range (p*M), f v) = ∑ k ∈ range M, ∑ i ∈ range p, f (p*k+i) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

private theorem correction_shell (p H M : ℕ) (hp : p.Prime) (h5 : 5≤p) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^3 * ((M:ℤ)^3*center M))
    (sh : ShellPolynomials p H M) :
    (p:ℤ)^H ∣ correction (p*M) - correction M := by
  obtain ⟨P,Q,hPQ⟩ := sh
  let A (k:ℕ) : ℤ := (p:ℤ)^3*scaledKernel M k*P.eval (((M:ℤ)-k)^2)
  let B (k:ℕ) : ℤ := (p:ℤ)^3*(M:ℤ)^2*upper M k^7*(2*(M:ℤ)-1-2*k)*
      Q.eval ((2*(M:ℤ)-1-2*k)^2)
  have a : (p:ℤ)^H ∣ ∑ k ∈ range M, A k := multiple_poly p H M hp h5 hM hD P
  have b : (p:ℤ)^H ∣ ∑ k ∈ range M, B k := units_poly p H M hM hD Q
  have bu (k : ℕ) (hk : k ∈ range M) : (p:ℤ)^H ∣
      ((∑ i ∈ range p, E (p*M) (p*k+i))-E M k) - (A k + B k) := by
    obtain ⟨hm,hu⟩ := hPQ k (mem_range.mp hk)
    have hb : (∑ i ∈ Ico 1 p, E (p*M) (p*k+i)) =
        (∑ i ∈ range p, E (p*M) (p*k+i)) - E (p*M) (p*k) := by
      rw [sum_Ico_eq_sub _ (by omega : 1≤p)]
      simp
    rw [hb] at hu
    have hq := Int.modEq_iff_dvd.mp (hm.add hu).symm
    convert hq using 1
    unfold A B scaledKernel
    ring
  have allk := Finset.dvd_sum bu
  have hab := dvd_add allk (dvd_add a b)
  change (p:ℤ)^H ∣ (∑ v ∈ range (p*M), E (p*M) v) - ∑ k ∈ range M, E M k
  rw [group_blocks]
  simpa only [sum_sub_distrib, sum_add_distrib, sub_add_cancel] using hab

private theorem modulus_supply (p n r : ℕ) (hp : p.Prime) (h5 : 5≤p) (hn : 0<n) (hr : 0<r) :
    let M := n*p^(r-1)
    (p:ℤ) ^ (3*r + padicValNat p (full M)) ∣ (p:ℤ)^3 * ((M:ℤ)^3 * center M) := by
  let : Fact p.Prime := ⟨hp⟩
  let M := n*p^(r-1)
  have hM : 0<M := Nat.mul_pos hn (pow_pos hp.pos _)
  let v := padicValNat p (full M)
  have hf : (p:ℤ)^v ∣ (full M:ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=full M))
  rw [full_twice_center M hM] at hf
  have hcen := ((odd_two_coprime p hp h5).pow_left (m:=v)).dvd_of_dvd_mul_left hf
  have hd : (p:ℤ)^(3*r) ∣ (p:ℤ)^3*(M:ℤ)^3 := by
    refine ⟨(n:ℤ)^3,?_⟩
    change (p:ℤ)^3 * ((n*p^(r-1):ℕ):ℤ)^3 = _
    push_cast
    have hx : 3*r=3+((r-1)*3) := by omega
    rw [hx,pow_add,pow_mul,mul_pow]
    ring
  change (p:ℤ)^(3*r+v) ∣ _
  rw [pow_add, ← mul_assoc]
  exact mul_dvd_mul hd hcen

/-- Reduction of the numerator gain, including all carries in the central binomial
coefficient, to the two polynomial block congruences. -/
theorem numeratorGain_of_shell
    (hShell : ∀ p H M : ℕ, p.Prime → 5≤p → 0<H → 0<M → ShellPolynomials p H M) :
    NumeratorGain := by
  intro p n r hp h5 hn hr
  let M := n*p^(r-1)
  let N := n*p^r
  let H := 3*r+padicValNat p (full M)
  have hM : 0<M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hN : 0<N := Nat.mul_pos hn (pow_pos hp.pos _)
  have hH : 0<H := by dsimp [H]; omega
  have hnidx : N=p*M := by
    dsimp [N,M]
    rw [show r=(r-1)+1 from by omega] at ⊢
    rw [pow_succ]
    have hv : (r-1+1)-1=r-1 := by omega
    rw [hv]
    ring
  have hc := correction_shell p H M hp h5 hM (modulus_supply p n r hp h5 hn hr)
    (hShell p H M hp h5 hH hM)
  rw [← hnidx] at hc
  have hj := relative_central p n r hp h5 hn hr
  change (p:ℤ)^H ∣ (full N:ℤ) - full M at hj
  rw [full_twice_center N hN, full_twice_center M hM] at hj
  obtain ⟨z,hz⟩ := hj
  obtain ⟨u,hu⟩ := hc
  let T : ℤ := center N^6 + center N^5*center M + center N^4*center M^2 +
      center N^3*center M^3+center N^2*center M^4+center N*center M^5+center M^6
  refine ⟨64*T*z-2*u,?_⟩
  change 2*(S 7 (2*N-1)-S 7 (2*M-1)) = (p:ℤ)^H*_
  rw [seventh_decomposition N hN, seventh_decomposition M hM]
  dsimp [T] at *
  linear_combination 64*(center N^6 + center N^5*center M + center N^4*center M^2 +
      center N^3*center M^3+center N^2*center M^4+center N*center M^5+center M^6)*hz-2*hu

theorem official_of_shell
    (hShell : ∀ p H M : ℕ, p.Prime → 5≤p → 0<H → 0<M → ShellPolynomials p H M) :
    (type_of% @OMA.S_oeis_a361892.main) := exact_gain.2 (numeratorGain_of_shell hShell)

end BallotSeven
end

-- AssembleShell.lean
section
namespace BallotSeven

/-- The polynomial block congruences at every precision. -/
theorem shell_polynomials (p H M : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H)
    (hM : 0 < M) : ShellPolynomials p H M := by
  have ha := BallotGamma.approximation hp h5 hH
  obtain ⟨J, W, hJW⟩ := BallotGamma.ratio_polynomials (M := M) hp h5 hH ha
  have scaled := scales_from_unit J ha (fun k h => (hJW k h).1)
    (fun k h i j hi hj => BallotScale.upper_lower_scale hp h i j hi hj)
  obtain ⟨P, hP⟩ := multiple_shell hp h5 J W scaled (fun k h => (hJW k h).2)
  obtain ⟨Q, hQ⟩ := unit_shell p H M hp h5 hH hM J (fun k h => (scaled k h).1)
  exact ⟨P, Q, fun k h => ⟨hP k h, hQ k h⟩⟩

end BallotSeven

theorem OMA.solution : type_of% @OMA.S_oeis_a361892.main :=
  BallotSeven.official_of_shell BallotSeven.shell_polynomials
end
