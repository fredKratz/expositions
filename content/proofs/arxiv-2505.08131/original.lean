import OMAStatements.S_arxiv_2505_08131

/-!
Whole-root construction for the minimally tough graph conjecture.

Credit: Morteza Hasanvand, On the existence of minimally tough graphs
having large minimum degrees, arXiv:2505.08131v1, Section 4,
https://arxiv.org/html/2505.08131v1, DOI 10.48550/arXiv.2505.08131
(preprint; refereed status unverified), for the conjecture and the
motivation to use two independent twins. Formal target: @max-otc, PR69121.
The complete-uniform-intersection family, convex packing argument and
Lean implementation here are our new work. No external Lean code pasted.
Public Mathlib graph, cardinality, binomial and infimum APIs are used.

For k>=6, let H be the intersection graph of all k-subsets of a ground
set with k(k+1)-1 points; replace each vertex by two independent twins.
Writing V=choose(k(k+1)-1,k), its toughness is (V-k)/k and its minimum
degree is at least V-2. Every cut is covered, including partial twins.
The edge-critical witness uses k-1 disjoint blocks outside the union
of the two adjacent base sets, leaving exactly one edge after deletion.
The margin (minimum degree-1)/toughness >= k handles the target's ceiling.
-/

-- Own source component: ToughBinomial
open scoped BigOperators

namespace ToughBinomial

lemma pascal_growth (m k a : ℕ) :
    m.choose (k + 1) + a * m.choose k ≤ (m + a).choose (k + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show m + (a + 1) = (m + a) + 1 by omega,
      Nat.choose_succ_succ']
    have hmono := Nat.choose_le_choose k (Nat.le_add_right m a)
    nlinarith

lemma convex_two (k x y : ℕ) :
    (k + x).choose k + (k + y).choose k ≤ (k + x + y).choose k + 1 := by
  cases k with
  | zero => simp
  | succ k =>
    induction y with
    | zero => simp
    | succ y ih =>
      have hl : k + 1 + (y + 1) = (k + 1 + y) + 1 := by omega
      have hr : k + 1 + x + (y + 1) = (k + 1 + x + y) + 1 := by omega
      rw [hl, hr, Nat.choose_succ_succ' (k + 1 + y) k,
        Nat.choose_succ_succ' (k + 1 + x + y) k]
      have hmono := Nat.choose_le_choose k
        (show k + 1 + y ≤ k + 1 + x + y by omega)
      omega

lemma convex_sum {ι : Type*} [DecidableEq ι] (A : Finset ι) (x : ι → ℕ) (k : ℕ) :
    (∑ i ∈ A, (k + x i).choose k) + 1 ≤
      (k + ∑ i ∈ A, x i).choose k + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have hconv := convex_two k (x i) (∑ j ∈ A, x j)
    simp only [Nat.add_assoc] at hconv
    omega

lemma quadratic_margin (r j : ℝ) (hr : 6 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 1) :
    0 ≤ 2 * j * (r ^ 2 - 1) - (r + 1) ^ 2 - 2 * r * j ^ 2 := by
  have h1 : 0 ≤ r - 1 - j := by linarith
  have h2 : 0 ≤ r * (j - 1) + 1 := by nlinarith
  have hp := mul_nonneg h1 h2
  have hb := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 6 by linarith)
  nlinarith

lemma quadratic_ratio (r j : ℝ) (hr : 6 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 1) :
    ((r + 1 - j) / (r + 1)) ^ 2 ≤ 1 - (2 * j + 1) / (2 * r) := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r + 1 ≠ 0 := by linarith
  have hden : 0 < 2 * r * (r + 1) ^ 2 := by positivity
  have heq : (1 - (2 * j + 1) / (2 * r) - ((r + 1 - j) / (r + 1)) ^ 2) *
      (2 * r * (r + 1) ^ 2) =
      2 * j * (r ^ 2 - 1) - (r + 1) ^ 2 - 2 * r * j ^ 2 := by
    field_simp [hr0, hr1]
    ring
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [heq]
  exact quadratic_margin r j hr hj hjr

lemma degree_binomial_bound (k : ℕ) (hk : 2 ≤ k) :
    2 * (k * k - 1).choose k ≤ (k * k - 1 + k).choose k := by
  let m := k * k - 1
  have hk0 : 0 < k := by omega
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hm : m - (k - 1) = k * (k - 1) := by
    dsimp [m]
    rw [Nat.sub_sub, show 1 + (k - 1) = k by omega]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hidentity := Nat.choose_succ_right_eq m (k - 1)
  rw [hpred, hm] at hidentity
  have heq : m.choose k = (k - 1) * m.choose (k - 1) := by
    apply Nat.mul_left_cancel hk0
    nlinarith [hidentity]
  have hpas := pascal_growth m (k - 1) k
  rw [hpred] at hpas
  have hmul : m.choose k ≤ k * m.choose (k - 1) := by
    rw [heq]
    exact Nat.mul_le_mul_right _ (Nat.sub_le k 1)
  change 2 * m.choose k ≤ (m + k).choose k
  omega

end ToughBinomial


-- Own source component: ToughArith
namespace ToughArith

lemma choose_pair (b n k : ℕ) (hk : 2 ≤ k) (hbn : b ≤ n) :
    b.choose k * n.choose 2 ≤ b.choose 2 * n.choose k := by
  have hb := Nat.choose_mul (n := b) hk
  have hn := Nat.choose_mul (n := n) hk
  have hm := Nat.choose_le_choose (k - 2) (Nat.sub_le_sub_right hbn 2)
  apply Nat.le_of_mul_le_mul_right (c := k.choose 2) ?_ (Nat.choose_pos hk)
  calc
    b.choose k * n.choose 2 * k.choose 2 =
      b.choose 2 * (b - 2).choose (k - 2) * n.choose 2 := by
      calc
        _ = (b.choose k*k.choose 2)*n.choose 2 := by ring
        _ = _ := by rw [hb]
    _ ≤ b.choose 2 * (n - 2).choose (k - 2) * n.choose 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = b.choose 2 * n.choose k * k.choose 2 := by
      calc
        _ = b.choose 2*(n.choose 2*(n-2).choose (k-2)) := by ring
        _ = _ := by rw [← hn]; ring

lemma choose_two_cast (n : ℕ) (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := Nat.choose_succ_right_eq n 1
  norm_num only [Nat.choose_one_right] at h
  have hc := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hc
  rw [Nat.cast_sub hn] at hc
  norm_num at hc
  nlinarith

lemma choose_square_ratio (b n k : ℕ) (hk : 2 ≤ k) (hbn : b ≤ n)
    (hn : 2 ≤ n) :
    (b.choose k : ℝ) * (n : ℝ)^2 ≤ (b : ℝ)^2 * (n.choose k : ℝ) := by
  by_cases hb : b < 2
  · have hbk : b < k := by omega
    rw [Nat.choose_eq_zero_of_lt hbk, Nat.cast_zero, zero_mul]
    positivity
  have hb1 : 1 ≤ b := by omega
  have hn1 : 1 ≤ n := by omega
  have hp := choose_pair b n k hk hbn
  have hpr : (b.choose k : ℝ) * (n.choose 2 : ℝ) ≤
      (b.choose 2 : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hp
  have hc := mul_le_mul_of_nonneg_left hpr (show (0:ℝ) ≤ 2 by norm_num)
  have hbt := choose_two_cast b hb1
  have hnt := choose_two_cast n hn1
  have hpair : (b.choose k : ℝ) * ((n : ℝ) * (n - 1)) ≤
      ((b : ℝ) * (b - 1)) * (n.choose k : ℝ) := by
    calc
      _ = 2*((b.choose k : ℝ)*(n.choose 2 : ℝ)) := by rw [← hnt]; ring
      _ ≤ 2*((b.choose 2 : ℝ)*(n.choose k : ℝ)) := hc
      _ = _ := by rw [← hbt]; ring
  have hnon : 0 ≤ (b : ℝ) * ((n : ℝ) - b) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hbn))
  have haux := mul_nonneg hnon (show 0 ≤ (n.choose k : ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpair (show 0 ≤ (n : ℝ) by positivity)
  have hnreal : 0 < (n : ℝ) - 1 := by
    have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hres : ((b : ℝ)^2 * (n.choose k : ℝ) -
      (b.choose k : ℝ) * (n : ℝ)^2) * ((n : ℝ) - 1) ≥ 0 := by nlinarith
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hnreal).mp hres)

lemma partition_cut (V B c r d z : ℝ)
    (hr : 0 < r) (hV : r ≤ V) (hc : 1 ≤ c) (hcr : c ≤ r)
    (hd : 0 < d) (hdc : d ≤ 2*c - 1)
    (hz : z ≤ 2*(B+c-1))
    (hB : 2*r*B ≤ (2*r-2*c+1)*V) :
    (V-r)/r ≤ (2*V-z)/d := by
  apply (div_le_div_iff₀ hr hd).mpr
  have hprod := mul_le_mul_of_nonneg_left hdc (sub_nonneg.mpr hV)
  have hzmul := mul_le_mul_of_nonneg_left hz (le_of_lt hr)
  nlinarith

lemma singleton_cut (V c r d z : ℝ)
    (hr : 0 < r) (hV : r ≤ V) (hcr : c ≤ r)
    (hd : 0 < d) (hdc : d ≤ 2*c) (hz : z ≤ 2*c) :
    (V-r)/r ≤ (2*V-z)/d := by
  apply (div_le_div_iff₀ hr hd).mpr
  have hprod := mul_le_mul_of_nonneg_left hdc (sub_nonneg.mpr hV)
  have hzmul := mul_le_mul_of_nonneg_left hz (le_of_lt hr)
  have hvc := mul_nonneg (sub_nonneg.mpr hcr) (le_trans (le_of_lt hr) hV)
  nlinarith

end ToughArith


-- Own source component: ToughPackEstimate
open scoped BigOperators
namespace ToughPackEstimate

lemma packing_bound {ι : Type*} [Fintype ι] (b : ι → ℕ) (N k : ℕ)
    (hc : 0 < Fintype.card ι) (hb : ∀ i, k ≤ b i) (hN : ∑ i, b i ≤ N) :
    ∑ i, (b i).choose k ≤ (N-k*(Fintype.card ι-1)).choose k + Fintype.card ι-1 := by
  classical
  let x : ι → ℕ := fun i => b i-k
  have hsplit : ∑ i, b i = Fintype.card ι*k + ∑ i, x i := by
    calc
      ∑ i, b i = ∑ i, (k+x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Nat.add_sub_of_le (hb i)).symm
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hc1 : Fintype.card ι-1+1 = Fintype.card ι := by omega
  have hceq : k*(Fintype.card ι-1)+k=k*Fintype.card ι := by
    calc
      _ = k*(Fintype.card ι-1+1) := by ring
      _ = _ := by rw [hc1]
  have ht : k+∑ i, x i ≤ N-k*(Fintype.card ι-1) := by
    apply Nat.le_sub_of_add_le
    nlinarith [hceq]
  have hmono := Nat.choose_le_choose k ht
  have hconv := ToughBinomial.convex_sum (Finset.univ : Finset ι) x k
  have hs : (∑ i, (k+x i).choose k) = ∑ i, (b i).choose k := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show k+x i=b i from Nat.add_sub_of_le (hb i)]
  rw [hs, Finset.card_univ] at hconv
  omega

lemma big_block_bound (k c : ℕ) (hk : 6 ≤ k) (hc : 2 ≤ c) (hck : c ≤ k) :
    2*(k : ℝ)*((k*(k+1)-1-k*(c-1)).choose k : ℝ) ≤
      (2*k-2*c+1)*( (k*(k+1)-1).choose k : ℝ) := by
  let n := k*(k+1)-1
  let b := n-k*(c-1)
  have hk2 : 2 ≤ k := by omega
  have hnNat : n+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
  have hkn : 2 ≤ n := by nlinarith [hnNat]
  have hcb : b ≤ n := Nat.sub_le _ _
  have hpair := ToughArith.choose_square_ratio b n k hk2 hcb hkn
  have hn : (n:ℝ) = k*(k+1)-1 := by
    dsimp [n]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k*(k+1))]
    push_cast
    ring
  have hcn : k*(c-1) ≤ n := by
    have hcp : c-1+1=c := by omega
    have hcmul : k*(c-1)+k=k*c := by
      calc
        _ = k*(c-1+1) := by ring
        _ = _ := by rw [hcp]
    have hcm : k*c≤k*k := Nat.mul_le_mul_left k hck
    nlinarith [hnNat,hcmul,hcm]
  have hb : (b:ℝ) = (n:ℝ)-k*((c:ℝ)-1) := by
    dsimp [b]
    rw [Nat.cast_sub hcn, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ c)]
    norm_num
  have hkr : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hckr : (c:ℝ) ≤ k := by exact_mod_cast hck
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hbr : (0:ℝ) ≤ b := by positivity
  have hden : (0:ℝ) < k+1 := by positivity
  have hfrac : (b:ℝ)/(n:ℝ) ≤ ((k:ℝ)+2-c)/(k+1) := by
    apply (div_le_div_iff₀ hnr hden).mpr
    rw [hb,hn]
    nlinarith
  have htarget : (0:ℝ) ≤ ((k:ℝ)+2-c)/(k+1) :=
    div_nonneg (by linarith) (le_of_lt hden)
  have hsq : ((b:ℝ)/(n:ℝ))^2 ≤ (((k:ℝ)+2-c)/(k+1))^2 := by
    have hfrac0 : (0:ℝ) ≤ (b:ℝ)/(n:ℝ) := div_nonneg hbr (le_of_lt hnr)
    exact (sq_le_sq₀ hfrac0 htarget).mpr hfrac
  have hquad := ToughBinomial.quadratic_ratio (k:ℝ) ((c:ℝ)-1) hkr (by linarith) (by linarith)
  have hquad' : (((k:ℝ)+2-c)/(k+1))^2 ≤ 1-(2*c-1)/(2*k) := by
    convert hquad using 1 <;> ring
  have hnorm : (b.choose k : ℝ) ≤ ((b:ℝ)/(n:ℝ))^2*(n.choose k : ℝ) := by
    calc
      (b.choose k : ℝ) ≤ (b:ℝ)^2*(n.choose k : ℝ)/(n:ℝ)^2 :=
        (le_div_iff₀ (by positivity)).mpr hpair
      _ = _ := by field_simp
  have hbound : (b.choose k : ℝ) ≤ (1-(2*c-1)/(2*k))*(n.choose k : ℝ) :=
    hnorm.trans (mul_le_mul_of_nonneg_right (hsq.trans hquad') (by positivity))
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  have hclear := mul_le_mul_of_nonneg_left hbound (show (0:ℝ) ≤ 2*k by positivity)
  have heq : 2*(k:ℝ)*(1-(2*c-1)/(2*k)) = 2*k-2*c+1 := by field_simp [hk0]; ring
  change 2*(k:ℝ)*(b.choose k : ℝ) ≤ (2*k-2*c+1)*(n.choose k : ℝ)
  rw [← mul_assoc,heq] at hclear
  exact hclear

end ToughPackEstimate


-- Own source component: ToughBlowup
open scoped BigOperators

namespace ToughBlowup

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

lemma lift_positive_walk (π : G →g H) (hsurj : Function.Surjective π)
    (hcomplete : ∀ {v w : α}, H.Adj (π v) (π w) → G.Adj v w)
    {a b : β} (p : H.Walk a b) :
    0 < p.length → ∀ v w : α, π v = a → π w = b → G.Reachable v w := by
  induction p with
  | nil =>
    intro hp
    simp [SimpleGraph.Walk.length] at hp
  | @cons a b c hab p ih =>
    intro hp v w hv hw
    by_cases hnil : p.length = 0
    · have hbc : b = c := SimpleGraph.Walk.eq_of_length_eq_zero hnil
      apply SimpleGraph.Adj.reachable
      apply hcomplete
      simpa only [hv, hw, ← hbc] using hab
    · obtain ⟨z, hz⟩ := hsurj b
      have hvz : G.Adj v z := hcomplete (by simpa only [hv, hz] using hab)
      exact hvz.reachable.trans (ih (Nat.pos_of_ne_zero hnil) z w hz hw)

lemma reachable_of_projection_ne (π : G →g H) (hsurj : Function.Surjective π)
    (hcomplete : ∀ {v w : α}, H.Adj (π v) (π w) → G.Adj v w)
    (v w : α) (hc : H.connectedComponentMk (π v) = H.connectedComponentMk (π w))
    (hne : π v ≠ π w) : G.Reachable v w := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hc
  have hp : 0 < p.length := Nat.pos_of_ne_zero (fun hz =>
    hne (SimpleGraph.Walk.eq_of_length_eq_zero hz))
  exact lift_positive_walk π hsurj hcomplete p hp v w rfl rfl

lemma reachable_of_nonsingleton (π : G →g H) (hsurj : Function.Surjective π)
    (hcomplete : ∀ {v w : α}, H.Adj (π v) (π w) → G.Adj v w)
    (C : H.ConnectedComponent) (hC : ¬ C.supp.Subsingleton)
    (v w : α) (hv : π v ∈ C.supp) (hw : π w ∈ C.supp) : G.Reachable v w := by
  classical
  by_cases heq : π v = π w
  · have hex : ∃ b ∈ C.supp, b ≠ π v := by
      by_contra hn
      push_neg at hn
      apply hC
      intro a ha b hb
      exact (hn a ha).trans (hn b hb).symm
    obtain ⟨b, hb, hne⟩ := hex
    obtain ⟨z, hz⟩ := hsurj b
    have hzc : H.connectedComponentMk (π z) = C := by
      simpa only [hz, SimpleGraph.ConnectedComponent.mem_supp_iff] using hb
    have hvz : π v ≠ π z := by
      intro h
      exact hne (hz.symm.trans h.symm)
    have hzw : π z ≠ π w := by
      intro h
      exact hne (hz.symm.trans (h.trans heq.symm))
    exact (reachable_of_projection_ne π hsurj hcomplete v z (hv.trans hzc.symm) hvz).trans
      (reachable_of_projection_ne π hsurj hcomplete z w (hzc.trans hw.symm) hzw)
  · exact reachable_of_projection_ne π hsurj hcomplete v w (hv.trans hw.symm) heq

lemma component_count_bound [Finite α] [Finite β]
    (π : G →g H) (hsurj : Function.Surjective π)
    (hcomplete : ∀ {v w : α}, H.Adj (π v) (π w) → G.Adj v w)
    (tag : α → Fin 2) (hjoint : Function.Injective (fun v => (π v, tag v))) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent +
      Nat.card {C : H.ConnectedComponent // C.supp.Subsingleton} := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hex : ∀ C : G.ConnectedComponent, ∃ v : α, G.connectedComponentMk v = C :=
    fun C => C.exists_rep
  choose rep hrep using hex
  let base : G.ConnectedComponent → H.ConnectedComponent :=
    fun C => H.connectedComponentMk (π (rep C))
  let single : H.ConnectedComponent → Prop := fun C => C.supp.Subsingleton
  let label : G.ConnectedComponent → H.ConnectedComponent × Fin 2 :=
    fun C => (base C, if single (base C) then tag (rep C) else 0)
  have hinj : Function.Injective label := by
    intro C D hCD
    have hb : base C = base D := congrArg Prod.fst hCD
    by_cases hs : single (base C)
    · have hv : π (rep C) ∈ (base C).supp := rfl
      have hw : π (rep D) ∈ (base C).supp := hb.symm
      have hproj : π (rep C) = π (rep D) := hs hv hw
      have hsD : single (base D) := hb ▸ hs
      have htag : tag (rep C) = tag (rep D) := by
        have h := congrArg Prod.snd hCD
        simpa only [label, if_pos hs, if_pos hsD] using h
      have hvertices := hjoint (Prod.ext hproj htag)
      calc
        C = G.connectedComponentMk (rep C) := (hrep C).symm
        _ = G.connectedComponentMk (rep D) := congrArg G.connectedComponentMk hvertices
        _ = D := hrep D
    · have hr := reachable_of_nonsingleton π hsurj hcomplete (base C) hs
        (rep C) (rep D) (by rfl) hb.symm
      calc
        C = G.connectedComponentMk (rep C) := (hrep C).symm
        _ = G.connectedComponentMk (rep D) := SimpleGraph.ConnectedComponent.sound hr
        _ = D := hrep D
  let I : Finset H.ConnectedComponent := Finset.univ.filter single
  let Q : Finset (H.ConnectedComponent × Fin 2) :=
    (Finset.univ ×ˢ {0}) ∪ (I ×ˢ {1})
  have hlabel : (Finset.univ.image label) ⊆ Q := by
    intro x hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    by_cases hs : single (base C)
    · have htwo : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases htwo (tag (rep C)) with h0 | h1
      · apply Finset.mem_union_left
        simp [label, hs, h0]
      · apply Finset.mem_union_right
        simp [label, hs, h1, I]
    · apply Finset.mem_union_left
      simp only [label, if_neg hs, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, and_self]
  have hdisj : Disjoint (Finset.univ ×ˢ ({0} : Finset (Fin 2))) (I ×ˢ {1}) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0 := Finset.mem_singleton.mp (Finset.mem_product.mp hx).2
    have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp hy).2
    have hbad : (0 : Fin 2) = 1 := h0.symm.trans h1
    norm_num at hbad
  have hQ : Q.card = Fintype.card H.ConnectedComponent + I.card := by
    dsimp only [Q]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
    simp
  have hI : I.card = Nat.card {C : H.ConnectedComponent // C.supp.Subsingleton} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbound := Finset.card_le_card hlabel
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hQ, hI] at hbound
  simpa only [Nat.card_eq_fintype_card] using hbound

end ToughBlowup


-- Own source component: ToughTwins
namespace ToughTwins

variable {β : Type*}

def twins (H : SimpleGraph β) : SimpleGraph (β × Fin 2) := H.comap Prod.fst

def active (P : Set (β × Fin 2)) : Set β := {a | ∃ i : Fin 2, (a, i) ∈ P}

def projection (H : SimpleGraph β) (P : Set (β × Fin 2)) :
    (twins H).induce P →g H.induce (active P) where
  toFun v := ⟨v.val.1, ⟨v.val.2, v.prop⟩⟩
  map_rel' h := h

lemma projection_surjective (H : SimpleGraph β) (P : Set (β × Fin 2)) :
    Function.Surjective (projection H P) := by
  intro a
  obtain ⟨i, hi⟩ := a.prop
  refine ⟨⟨(a.val, i), hi⟩, ?_⟩
  exact Subtype.ext rfl

lemma projection_tag_injective (H : SimpleGraph β) (P : Set (β × Fin 2)) :
    Function.Injective (fun v : P => ((projection H P) v, v.val.2)) := by
  intro v w h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (congrArg Prod.fst h)
  · exact congrArg (fun p : (active P) × Fin 2 => p.2) h

lemma partial_component_bound [Finite β] (H : SimpleGraph β) (P : Set (β × Fin 2)) :
    Nat.card ((twins H).induce P).ConnectedComponent ≤
      Nat.card (H.induce (active P)).ConnectedComponent +
      Nat.card {C : (H.induce (active P)).ConnectedComponent // C.supp.Subsingleton} := by
  exact ToughBlowup.component_count_bound (projection H P) (projection_surjective H P)
    (fun h => h) (fun v => v.val.2) (projection_tag_injective H P)

lemma surviving_vertex_bound [Finite β] (H : SimpleGraph β) (P : Set (β × Fin 2)) :
    Nat.card P ≤ 2 * Nat.card (active P) := by
  have h := Nat.card_le_card_of_injective _ (projection_tag_injective H P)
  simpa only [Nat.card_prod, Nat.card_fin, Nat.mul_comm] using h

lemma degree_twins [Fintype β] (H : SimpleGraph β) [DecidableRel H.Adj]
    [DecidableRel (twins H).Adj] (v : β × Fin 2) :
    (twins H).degree v = 2 * H.degree v.1 := by
  classical
  have heq : (twins H).neighborFinset v = H.neighborFinset v.1 ×ˢ Finset.univ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,
      Finset.mem_product, Finset.mem_univ, and_true]
    change H.Adj v.1 w.1 ↔ H.Adj v.1 w.1
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_product,
    Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin]
  omega

abbrev KSet (n k : ℕ) := {A : Finset (Fin n) // A.card = k}

def baseGraph (n k : ℕ) : SimpleGraph (KSet n k) where
  Adj A B := A ≠ B ∧ ¬ Disjoint A.val B.val
  symm := ⟨fun A B h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

lemma card_KSet (n k : ℕ) : Fintype.card (KSet n k) = n.choose k := by
  simpa only [KSet, Fintype.card_fin] using
    (Fintype.card_finset_len (α := Fin n) k)

def groundSize (k : ℕ) : ℕ := k * (k + 1) - 1

def family (k : ℕ) : SimpleGraph (KSet (groundSize k) k × Fin 2) :=
  twins (baseGraph (groundSize k) k)

lemma family_vertex_card (k : ℕ) :
    Fintype.card (KSet (groundSize k) k × Fin 2) = 2 * (groundSize k).choose k := by
  rw [Fintype.card_prod, card_KSet, Fintype.card_fin, Nat.mul_comm]

end ToughTwins


-- Own source component: ToughGround
open scoped BigOperators

namespace ToughGround

variable {β Ω : Type*} [Fintype β] [Fintype Ω]
    (H : SimpleGraph β) (A : β → Finset Ω)

noncomputable def members (C : H.ConnectedComponent) : Finset β := by
  classical
  exact Finset.univ.filter fun v => H.connectedComponentMk v = C

noncomputable def ground (C : H.ConnectedComponent) : Finset Ω := by
  classical
  exact (members H C).biUnion A

lemma mem_members (C : H.ConnectedComponent) (v : β) :
    v ∈ members H C ↔ H.connectedComponentMk v = C := by
  classical
  simp [members]

lemma mem_ground (C : H.ConnectedComponent) (x : Ω) :
    x ∈ ground H A C ↔ ∃ v, H.connectedComponentMk v = C ∧ x ∈ A v := by
  classical
  simp only [ground, Finset.mem_biUnion, mem_members]

lemma members_nonempty (C : H.ConnectedComponent) : (members H C).Nonempty := by
  obtain ⟨v, hv⟩ := C.exists_rep
  exact ⟨v, (mem_members H C v).mpr hv⟩

lemma subset_ground {C : H.ConnectedComponent} {v : β}
    (hv : v ∈ members H C) : A v ⊆ ground H A C := by
  intro x hx
  exact (mem_ground H A C x).mpr ⟨v, (mem_members H C v).mp hv, hx⟩

lemma ground_large (k : ℕ) (hsize : ∀ v, (A v).card = k)
    (C : H.ConnectedComponent) : k ≤ (ground H A C).card := by
  obtain ⟨v, hv⟩ := members_nonempty H C
  simpa only [hsize v] using Finset.card_le_card (subset_ground H A hv)

lemma grounds_disjoint
    (hintersect : ∀ {v w : β}, v ≠ w → ¬ Disjoint (A v) (A w) → H.Adj v w)
    {C D : H.ConnectedComponent} (hne : C ≠ D) :
    Disjoint (ground H A C) (ground H A D) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, hvx⟩ := (mem_ground H A C x).mp hx
  obtain ⟨w, hw, hwx⟩ := (mem_ground H A D x).mp hy
  by_cases heq : v = w
  · exact hne (hv.symm.trans (by simpa only [heq] using hw))
  · have hnd : ¬ Disjoint (A v) (A w) := by
      intro hd
      exact Finset.disjoint_left.mp hd hvx hwx
    have hcomp := SimpleGraph.ConnectedComponent.sound (hintersect heq hnd).reachable
    exact hne (hv.symm.trans (hcomp.trans hw))

lemma member_card_le_choose (k : ℕ) (hsize : ∀ v, (A v).card = k)
    (hinj : Function.Injective A) (C : H.ConnectedComponent) :
    (members H C).card ≤ (ground H A C).card.choose k := by
  classical
  have hsub : (members H C).image A ⊆ (ground H A C).powersetCard k := by
    intro B hB
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_powersetCard.mpr ⟨subset_ground H A hv, hsize v⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard] at hc
  exact hc

variable [Fintype H.ConnectedComponent] [DecidableEq β]

lemma members_pairwise :
    (↑(Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
      (members H) := by
  classical
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hne (((mem_members H C v).mp hv).symm.trans ((mem_members H D v).mp hw))

lemma members_cover :
    (Finset.univ : Finset H.ConnectedComponent).biUnion (members H) = Finset.univ := by
  classical
  ext v
  constructor
  · intro h
    exact Finset.mem_univ _
  · intro h
    exact Finset.mem_biUnion.mpr
      ⟨H.connectedComponentMk v, Finset.mem_univ _, (mem_members H _ v).mpr rfl⟩

lemma sum_member_cards :
    (∑ C : H.ConnectedComponent, (members H C).card) = Fintype.card β := by
  classical
  rw [← Finset.card_biUnion (members_pairwise H), members_cover H, Finset.card_univ]

lemma sum_ground_cards_le
    (hintersect : ∀ {v w : β}, v ≠ w → ¬ Disjoint (A v) (A w) → H.Adj v w) :
    (∑ C : H.ConnectedComponent, (ground H A C).card) ≤ Fintype.card Ω := by
  classical
  have hd : (↑(Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
      (ground H A) := fun C hC D hD hne => grounds_disjoint H A hintersect hne
  rw [← Finset.card_biUnion hd]
  simpa only [Finset.card_univ] using
    Finset.card_le_card (Finset.subset_univ
      ((Finset.univ : Finset H.ConnectedComponent).biUnion (ground H A)))

lemma card_members_single (C : H.ConnectedComponent) (hC : C.supp.Subsingleton) :
    (members H C).card = 1 := by
  have hpos : 0 < (members H C).card := Finset.card_pos.mpr (members_nonempty H C)
  have hle : (members H C).card ≤ 1 := Finset.card_le_one.mpr (by
    intro v hv w hw
    exact hC ((mem_members H C v).mp hv) ((mem_members H C w).mp hw))
  omega

lemma cardinal_of_all_single (hs : ∀ C : H.ConnectedComponent, C.supp.Subsingleton) :
    Fintype.card β = Fintype.card H.ConnectedComponent := by
  rw [← sum_member_cards H]
  calc
    (∑ C : H.ConnectedComponent, (members H C).card) = ∑ _C : H.ConnectedComponent, 1 :=
      Finset.sum_congr rfl (fun C _ => card_members_single H C (hs C))
    _ = _ := by simp

lemma family_card_le_sum_choose (k : ℕ) (hsize : ∀ v, (A v).card = k)
    (hinj : Function.Injective A) :
    Fintype.card β ≤ ∑ C : H.ConnectedComponent, (ground H A C).card.choose k := by
  rw [← sum_member_cards H]
  exact Finset.sum_le_sum fun C _ => member_card_le_choose H A k hsize hinj C

end ToughGround


-- Own source component: ToughSparse
namespace ToughSparse

variable {α : Type*}

lemma bot_components [Finite α] :
    Nat.card (⊥ : SimpleGraph α).ConnectedComponent = Nat.card α := by
  apply Nat.card_congr
  exact (Equiv.ofBijective (⊥ : SimpleGraph α).connectedComponentMk ⟨
    fun a b h => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h),
    fun C => C.exists_rep⟩).symm

lemma reachable_single_edge (G : SimpleGraph α) (a b : α)
    (hG : ∀ v w, G.Adj v w ↔ (v = a ∧ w = b) ∨ (v = b ∧ w = a))
    {v w : α} (h : G.Reachable v w) :
    v = w ∨ ((v = a ∨ v = b) ∧ (w = a ∨ w = b)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | @cons v z w hvz p ih =>
    rcases (hG v z).mp hvz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with h | ⟨hz, hw⟩
      · exact Or.inr ⟨Or.inl rfl, Or.inr h.symm⟩
      · exact Or.inr ⟨Or.inl rfl, hw⟩
    · rcases ih with h | ⟨hz, hw⟩
      · exact Or.inr ⟨Or.inr rfl, Or.inl h.symm⟩
      · exact Or.inr ⟨Or.inr rfl, hw⟩

lemma single_edge_components [Fintype α] (G : SimpleGraph α) (a b : α) (hab : a ≠ b)
    (hG : ∀ v w, G.Adj v w ↔ (v = a ∧ w = b) ∨ (v = b ∧ w = a)) :
    Nat.card G.ConnectedComponent + 1 = Fintype.card α := by
  classical
  let f : {v : α // v ≠ a} → G.ConnectedComponent := fun v => G.connectedComponentMk v.val
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      apply Subtype.ext
      rcases reachable_single_edge G a b hG (SimpleGraph.ConnectedComponent.exact h) with
        heq | ⟨hv, hw⟩
      · exact heq
      · rcases hv with hv | hv
        · exact (v.prop hv).elim
        · rcases hw with hw | hw
          · exact (w.prop hw).elim
          · exact hv.trans hw.symm
    · intro C
      obtain ⟨v, hv⟩ := C.exists_rep
      by_cases hva : v = a
      · refine ⟨⟨b, hab.symm⟩, ?_⟩
        have hr : G.Reachable b a := ((hG b a).mpr (Or.inr ⟨rfl,rfl⟩)).reachable
        have haC : G.connectedComponentMk a=C := by rw [← hva]; exact hv
        exact (SimpleGraph.ConnectedComponent.sound hr).trans haC
      · exact ⟨⟨v, hva⟩, hv⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  have hcomp := Fintype.card_subtype_compl (fun v : α => v = a)
  have heq : Fintype.card {v : α // v = a} = 1 := by simp
  rw [Nat.card_eq_fintype_card] at hc
  rw [← hc, hcomp, heq]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

end ToughSparse


-- Own source component: ToughPacking
namespace ToughPacking

lemma disjoint_blocks {Ω : Type*} [DecidableEq Ω] (U : Finset Ω) (k r : ℕ)
    (hk : 0 < k) (hsize : k*r ≤ U.card) :
    ∃ F : Finset (Finset Ω), F.card = r ∧
      (∀ A ∈ F, A ⊆ U ∧ A.card = k) ∧
      (↑F : Set (Finset Ω)).PairwiseDisjoint id := by
  induction r generalizing U with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    have hku : k ≤ U.card := by nlinarith
    obtain ⟨A, hAU, hAk⟩ := Finset.exists_subset_card_eq hku
    have hd : k*r ≤ (U \ A).card := by
      rw [Finset.card_sdiff_of_subset hAU, hAk]
      apply Nat.le_sub_of_add_le
      nlinarith
    obtain ⟨F, hF, hFU, hdisj⟩ := ih (U \ A) hd
    have hAF : A ∉ F := by
      intro h
      have hsub := (hFU A h).1
      have hAempty : A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
      rw [hAempty, Finset.card_empty] at hAk
      omega
    refine ⟨insert A F, by simp [hAF, hF], ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ⟨hAU, hAk⟩
      · exact ⟨(hFU B hB).1.trans Finset.sdiff_subset, (hFU B hB).2⟩
    · intro B hB C hC hBC
      rcases Finset.mem_insert.mp hB with hBA | hBF
      · subst B
        rcases Finset.mem_insert.mp hC with hCA | hCF
        · exact (hBC hCA.symm).elim
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          exact (Finset.mem_sdiff.mp ((hFU C hCF).1 hy)).2 hx
      · rcases Finset.mem_insert.mp hC with hCA | hCF
        · subst C
          apply Finset.disjoint_left.mpr
          intro x hx hy
          exact (Finset.mem_sdiff.mp ((hFU B hBF).1 hx)).2 hy
        · exact hdisj hBF hCF hBC


end ToughPacking


-- Own source component: ToughMeasure
namespace ToughMeasure

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def count (G : SimpleGraph α) (P : Finset α) : ℕ :=
  Nat.card (G.induce (P : Set α)).ConnectedComponent

noncomputable def ratios (G : SimpleGraph α) : Set ℝ :=
  {x | ∃ P : Finset α, 2 ≤ count G P ∧
    x = ((Fintype.card α - P.card : ℕ) : ℝ) / (count G P : ℝ)}

noncomputable def tau (G : SimpleGraph α) : ℝ := sInf (ratios G)

lemma bdd_ratios (G : SimpleGraph α) : BddBelow (ratios G) := by
  refine ⟨0, ?_⟩
  rintro x ⟨P, hP, rfl⟩
  positivity

lemma tau_le (G : SimpleGraph α) (P : Finset α) (hP : 2 ≤ count G P) :
    tau G ≤ ((Fintype.card α - P.card : ℕ) : ℝ) / (count G P : ℝ) :=
  csInf_le (bdd_ratios G) ⟨P,hP,rfl⟩

lemma le_tau (G : SimpleGraph α) (t : ℝ) (hne : (ratios G).Nonempty)
    (h : ∀ P : Finset α, 2 ≤ count G P →
      t ≤ ((Fintype.card α-P.card : ℕ):ℝ)/(count G P : ℝ)) : t ≤ tau G := by
  apply le_csInf hne
  rintro x ⟨P,hP,rfl⟩
  exact h P hP

lemma count_iso {G : SimpleGraph α} {H : SimpleGraph β} [DecidableEq β] (e : G ≃g H) (P : Finset α) :
    count H (P.image e) = count G P := by
  classical
  have hbij : Set.BijOn e (P : Set α) ((P.image e : Finset β) : Set β) := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro v hv
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨v,hv,rfl⟩
  exact (Nat.card_congr (e.induce hbij).connectedComponentEquiv).symm

lemma ratios_subset {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    ratios G ⊆ ratios H := by
  classical
  rintro x ⟨P,hP,rfl⟩
  refine ⟨P.image e, ?_, ?_⟩
  · rw [count_iso e]
    exact hP
  · rw [count_iso e, Finset.card_image_of_injective _ e.injective,
      Fintype.card_congr e.toEquiv]

lemma ratios_iso {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    ratios G = ratios H :=
  Set.Subset.antisymm (ratios_subset e) (ratios_subset e.symm)

lemma tau_iso {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) : tau G = tau H := by
  unfold tau
  rw [ratios_iso e]

lemma count_bot (P : Finset α) : count (⊥ : SimpleGraph α) P = P.card := by
  classical
  have heq : (⊥ : SimpleGraph α).induce (P:Set α) = ⊥ := by ext v w; rfl
  unfold count
  rw [heq, ToughSparse.bot_components, Nat.card_eq_fintype_card]
  exact Fintype.card_coe P

lemma canonical_eq (n : ℕ) (G : SimpleGraph (Fin n)) :
    sInf {r : ℝ | ∃ S : Finset (Fin n),
      2 ≤ Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent ∧
      r = (S.card : ℝ)/(Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent : ℝ)} =
      tau G := by
  classical
  have hset (S : Finset (Fin n)) :
      ((Finset.univ \ S : Finset (Fin n)) : Set (Fin n))=(S : Set (Fin n))ᶜ := by
    ext v
    simp
  have hcard (S : Finset (Fin n)) : (Finset.univ \ S).card=n-S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hcount (S : Finset (Fin n)) : count G (Finset.univ \ S)=
      Nat.card (G.induce ((S:Set (Fin n))ᶜ)).ConnectedComponent :=
    congrArg (fun T : Set (Fin n) => Nat.card (G.induce T).ConnectedComponent) (hset S)
  unfold tau ratios
  congr 1
  ext x
  constructor
  · rintro ⟨S,hS,rfl⟩
    refine ⟨Finset.univ \ S, ?_, ?_⟩
    · rw [hcount]
      exact hS
    · rw [hcount,hcard,Fintype.card_fin]
      have hSle : S.card≤n := by simpa only [Fintype.card_fin] using S.card_le_univ
      rw [show n-(n-S.card)=S.card by omega]
  · rintro ⟨P,hP,rfl⟩
    have hcompl : ((Finset.univ \ P : Finset (Fin n)) : Set (Fin n))ᶜ=(P:Set (Fin n)) := by
      rw [hset,compl_compl]
    have hcP : Nat.card (G.induce
        (((Finset.univ \ P : Finset (Fin n)):Set (Fin n))ᶜ)).ConnectedComponent=count G P :=
      congrArg (fun T : Set (Fin n) => Nat.card (G.induce T).ConnectedComponent) hcompl
    refine ⟨Finset.univ \ P, ?_, ?_⟩
    · rw [hcP]
      exact hP
    · rw [hcP,hcard,Fintype.card_fin]

end ToughMeasure


-- Own source component: ToughDegree
namespace ToughDegree
open ToughTwins

lemma disjoint_card (n k : ℕ) (A : KSet n k) :
    Fintype.card {B : KSet n k // Disjoint A.val B.val} = (n-k).choose k := by
  classical
  let f : {B : KSet n k // Disjoint A.val B.val} → ↥((A.valᶜ).powersetCard k) :=
    fun B => ⟨B.val.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_compl_iff_disjoint_left.mpr B.prop, B.val.prop⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro B C h
      have he : B.val.val=C.val.val :=
        congrArg (fun D : ↥((A.valᶜ).powersetCard k) => D.val) h
      exact Subtype.ext (Subtype.ext he)
    · intro B
      have hb := Finset.mem_powersetCard.mp B.prop
      exact ⟨⟨⟨B.val,hb.2⟩, Finset.subset_compl_iff_disjoint_left.mp hb.1⟩, Subtype.ext rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_compl, A.prop, Fintype.card_fin]

lemma base_neighbor_card (n k : ℕ) (hk : 0<k) (A : KSet n k) :
    Nat.card ((baseGraph n k).neighborSet A)=n.choose k-((n-k).choose k+1) := by
  classical
  let D : Finset (KSet n k) := Finset.univ.filter (fun B => Disjoint A.val B.val)
  have hD : D.card=(n-k).choose k := by
    rw [← Fintype.card_subtype]
    exact disjoint_card n k A
  have hAA : ¬Disjoint A.val A.val := by
    intro h
    have he : A.val=∅ := (Finset.disjoint_self_iff_empty _).mp h
    have hc := A.prop
    rw [he,Finset.card_empty] at hc
    omega
  have hAnD : A∉D := by simpa only [D,Finset.mem_filter,Finset.mem_univ,true_and] using hAA
  let N := Finset.univ \ insert A D
  have hN : ∀ B, B∈N ↔ (baseGraph n k).Adj A B := by
    intro B
    simp only [N,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,D,
      Finset.mem_filter,true_and,not_or]
    change (B≠A ∧ ¬Disjoint A.val B.val) ↔ (A≠B ∧ ¬Disjoint A.val B.val)
    constructor
    · intro h; exact ⟨h.1.symm,h.2⟩
    · intro h; exact ⟨h.1.symm,h.2⟩
  let e : (baseGraph n k).neighborSet A ≃ ↥N :=
    { toFun := fun B => ⟨B.val,(hN B.val).mpr B.prop⟩
      invFun := fun B => ⟨B.val,(hN B.val).mp B.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card ((baseGraph n k).neighborSet A)=Nat.card ↥N := Nat.card_congr e
    _ = N.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe N
    _ = _ := by
      dsimp only [N]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_insert_of_notMem hAnD,Finset.card_univ,card_KSet,hD]

lemma twins_neighbor_card {β : Type*} [Finite β] (H : SimpleGraph β) (v : β×Fin 2) :
    Nat.card ((twins H).neighborSet v)=2*Nat.card (H.neighborSet v.1) := by
  let e : (twins H).neighborSet v ≃ (H.neighborSet v.1) × Fin 2 :=
    { toFun := fun w => (⟨w.val.1,w.prop⟩,w.val.2)
      invFun := fun w => ⟨(w.1.val,w.2),w.1.prop⟩
      left_inv := fun w => Subtype.ext (Prod.eta _)
      right_inv := fun w => Prod.ext (Subtype.ext rfl) rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fin,Nat.mul_comm]

lemma large_choose (k : ℕ) (hk : 2≤k) : k<(groundSize k).choose k := by
  have hn : groundSize k+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
  have hkn : k+1≤groundSize k := by nlinarith [hn]
  have hchoose := Nat.choose_le_choose k hkn
  rw [Nat.choose_succ_self_right] at hchoose
  omega

lemma family_neighbor_lower (k : ℕ) (hk : 2≤k)
    (v : KSet (groundSize k) k × Fin 2) :
    (groundSize k).choose k-2 ≤ Nat.card ((family k).neighborSet v) := by
  have hg : groundSize k+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
  have hm0 : k*k-1+1=k*k := Nat.sub_add_cancel (by nlinarith)
  have hn : groundSize k=k*k-1+k := by nlinarith [hg,hm0]
  have hm : groundSize k-k=k*k-1 := by omega
  have hb := ToughBinomial.degree_binomial_bound k hk
  rw [←hn,←hm] at hb
  change (groundSize k).choose k-2 ≤ Nat.card ((twins (baseGraph (groundSize k) k)).neighborSet v)
  rw [twins_neighbor_card,base_neighbor_card _ _ (by omega)]
  have hV := large_choose k hk
  omega

end ToughDegree


-- Own source component: ToughBanks
namespace ToughBanks
open ToughTwins

lemma kset_blocks (n k r : ℕ) (U : Finset (Fin n)) (hk : 0<k) (hU : k*r ≤ U.card) :
    ∃ F : Finset (KSet n k), F.card=r ∧ (∀ C∈F, C.val⊆U) ∧
      (↑F : Set (KSet n k)).PairwiseDisjoint (fun C => C.val) := by
  classical
  obtain ⟨D,hD,hDU,hdisj⟩ := ToughPacking.disjoint_blocks U k r hk hU
  let f : ↥D ↪ KSet n k := ⟨fun C => ⟨C.val,(hDU C.val C.prop).2⟩,
    fun C E h => Subtype.ext (congrArg (fun B : KSet n k => B.val) h)⟩
  let F := Finset.univ.map f
  refine ⟨F,?_,?_,?_⟩
  · simp [F,hD]
  · intro C hC
    obtain ⟨E,hE,rfl⟩ := Finset.mem_map.mp hC
    exact (hDU E.val E.prop).1
  · intro C hC E hE hCE
    obtain ⟨C',hC',rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨E',hE',rfl⟩ := Finset.mem_map.mp hE
    exact hdisj C'.prop E'.prop (fun h => hCE (congrArg f (Subtype.ext h)))

lemma independent_blocks (n k : ℕ) (F : Finset (KSet n k))
    (hF : (↑F : Set (KSet n k)).PairwiseDisjoint (fun C => C.val)) :
    ∀ C∈F, ∀ D∈F, ¬(baseGraph n k).Adj C D := by
  intro C hC D hD hCD
  exact hCD.2 (hF hC hD hCD.1)

lemma disjoint_ne (n k : ℕ) (hk : 0<k) {C D : KSet n k} (h : Disjoint C.val D.val) :
    C ≠ D := by
  intro heq
  have hempty : C.val=∅ := (Finset.disjoint_self_iff_empty _).mp (by simpa only [heq] using h)
  have hc := C.prop
  rw [hempty,Finset.card_empty] at hc
  omega

lemma upper_bank (k : ℕ) (hk : 2≤k) :
    ∃ F : Finset (KSet (groundSize k) k), F.card=k ∧
      (∀ C∈F, ∀ D∈F, ¬(baseGraph (groundSize k) k).Adj C D) := by
  classical
  have hg : groundSize k+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
  have hn : k*k ≤ (Finset.univ : Finset (Fin (groundSize k))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    nlinarith [hg]
  obtain ⟨F,hcard,hsub,hF⟩ := kset_blocks (groundSize k) k k Finset.univ (by omega) hn
  exact ⟨F,hcard,independent_blocks _ _ F hF⟩

lemma edge_bank (k : ℕ) (hk : 2≤k) (A B : KSet (groundSize k) k)
    (hAB : (baseGraph (groundSize k) k).Adj A B) :
    ∃ I : Finset (KSet (groundSize k) k), I.card=k ∧ A∈I ∧ B∉I ∧
      (∀ C∈I, ∀ D∈I, ¬(baseGraph (groundSize k) k).Adj C D) ∧
      (∀ C∈I, (baseGraph (groundSize k) k).Adj C B ↔ C=A) := by
  classical
  let U := (A.val∪B.val)ᶜ
  have hinter : 0<(A.val∩B.val).card := by
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hAB.2
    exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  have hunion := Finset.card_union_add_card_inter A.val B.val
  rw [A.prop,B.prop] at hunion
  have huCard : (A.val∪B.val).card ≤ groundSize k := by
    simpa only [Fintype.card_fin] using (A.val∪B.val).card_le_univ
  have hU : k*(k-1) ≤ U.card := by
    dsimp [U]
    rw [Finset.card_compl,Fintype.card_fin]
    have hk1 : k-1+1=k := by omega
    have hg : groundSize k+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
    have hrem : groundSize k-(A.val∪B.val).card+(A.val∪B.val).card=groundSize k :=
      Nat.sub_add_cancel huCard
    have hkmul : k*(k-1)+k=k*k := by
      calc
        _ = k*(k-1+1) := by ring
        _ = _ := by rw [hk1]
    nlinarith [hg,hrem,hkmul]
  obtain ⟨F,hcard,hsub,hF⟩ := kset_blocks (groundSize k) k (k-1) U (by omega) hU
  have hdisA : ∀ C∈F, Disjoint A.val C.val := by
    intro C hC
    apply Finset.disjoint_left.mpr
    intro x hxA hxC
    have hxU := hsub C hC hxC
    have hnot := Finset.mem_compl.mp hxU
    exact hnot (Finset.mem_union_left _ hxA)
  have hdisB : ∀ C∈F, Disjoint B.val C.val := by
    intro C hC
    apply Finset.disjoint_left.mpr
    intro x hxB hxC
    have hnot := Finset.mem_compl.mp (hsub C hC hxC)
    exact hnot (Finset.mem_union_right _ hxB)
  have hAnF : A∉F := by
    intro hA
    exact disjoint_ne _ _ (by omega) (hdisA A hA) rfl
  have hBnF : B∉F := by
    intro hB
    exact disjoint_ne _ _ (by omega) (hdisB B hB) rfl
  let I := insert A F
  have hIcard : I.card=k := by simp [I,hAnF,hcard]; omega
  have hI : ∀ C∈I, ∀ D∈I, ¬(baseGraph (groundSize k) k).Adj C D := by
    intro C hCI D hDI hCD
    rcases Finset.mem_insert.mp hCI with hCA | hCF
    · subst C
      rcases Finset.mem_insert.mp hDI with hDA | hDF
      · subst D
        exact hCD.1 rfl
      · exact hCD.2 (hdisA D hDF)
    · rcases Finset.mem_insert.mp hDI with hDA | hDF
      · subst D
        exact hCD.2 (hdisA C hCF).symm
      · exact (independent_blocks _ _ F hF) C hCF D hDF hCD
  refine ⟨I,hIcard,Finset.mem_insert_self _ _,?_,hI,?_⟩
  · simpa only [I,Finset.mem_insert,not_or] using And.intro hAB.1.symm hBnF
  · intro C hC
    constructor
    · intro hCB
      rcases Finset.mem_insert.mp hC with rfl | hC
      · rfl
      · exact (hCB.2 (hdisB C hC).symm).elim
    · intro hCA
      simpa only [hCA] using hAB

end ToughBanks


-- Own source component: ToughWitness
namespace ToughWitness
open ToughTwins
variable {β : Type*} [Fintype β] [DecidableEq β]

lemma independent_count (H : SimpleGraph β) (F : Finset β)
    (hF : ∀ a ∈ F, ∀ b ∈ F, ¬H.Adj a b) :
    ToughMeasure.count (twins H) (F ×ˢ (Finset.univ : Finset (Fin 2))) = 2*F.card := by
  classical
  let P := F ×ˢ (Finset.univ : Finset (Fin 2))
  have heq : (twins H).induce (P : Set (β × Fin 2)) = ⊥ := by
    ext v w
    change H.Adj v.val.1 w.val.1 ↔ False
    exact iff_false_intro (hF _ (Finset.mem_product.mp v.prop).1
      _ (Finset.mem_product.mp w.prop).1)
  unfold ToughMeasure.count
  rw [heq, ToughSparse.bot_components, Nat.card_eq_fintype_card]
  have hcardP : Fintype.card (P : Set (β × Fin 2))=P.card := Fintype.card_coe P
  rw [hcardP]
  simp [P, Finset.card_product, Nat.mul_comm]

lemma star_deleted_count (H : SimpleGraph β) (I : Finset β) (a b : β)
    (ha : a ∈ I) (hb : b ∉ I)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬H.Adj u v)
    (hB : ∀ u ∈ I, H.Adj u b ↔ u = a) (i j : Fin 2) :
    let P := insert (b,j) (I ×ˢ (Finset.univ : Finset (Fin 2)))
    ToughMeasure.count ((twins H).deleteEdges {s((a,i),(b,j))}) P = 2*I.card ∧
      P.card = 2*I.card+1 := by
  classical
  dsimp only
  let P := insert (b,j) (I ×ˢ (Finset.univ : Finset (Fin 2)))
  change ToughMeasure.count ((twins H).deleteEdges {s((a,i),(b,j))}) P=2*I.card ∧
    P.card=2*I.card+1
  let o : Fin 2 := if i=0 then 1 else 0
  have hoi : o ≠ i := by dsimp [o]; fin_cases i <;> decide
  have htwo : ∀ z : Fin 2, z ≠ i → z=o := by dsimp [o]; fin_cases i <;> decide
  have hab : a ≠ b := fun he => hb (he ▸ ha)
  have hpA : (a,o) ∈ P := Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
  have hpB : (b,j) ∈ P := Finset.mem_insert_self _ _
  let A : P := ⟨(a,o),hpA⟩
  let B : P := ⟨(b,j),hpB⟩
  let J := ((twins H).deleteEdges {s((a,i),(b,j))}).induce (P : Set (β×Fin 2))
  have hAB : A ≠ B := fun h => hab (congrArg (fun v : P => v.val.1) h)
  have hstar : ∀ v w : P, (twins H).Adj v.val w.val ↔
      (v.val.1=a ∧ w.val=(b,j)) ∨ (v.val=(b,j) ∧ w.val.1=a) := by
    intro v w
    rcases Finset.mem_insert.mp v.prop with hv | hv <;>
      rcases Finset.mem_insert.mp w.prop with hw | hw
    · rw [hv,hw]
      change H.Adj b b ↔ (b=a ∧ (b,j)=(b,j)) ∨ ((b,j)=(b,j) ∧ b=a)
      simp [hab.symm]
    · have hwI := (Finset.mem_product.mp hw).1
      rw [hv]
      change H.Adj b w.val.1 ↔ (b=a ∧ w.val=(b,j)) ∨ ((b,j)=(b,j) ∧ w.val.1=a)
      simp only [hab.symm, false_and, true_and, false_or]
      exact (H.adj_comm b w.val.1).trans (hB _ hwI)
    · have hvI := (Finset.mem_product.mp hv).1
      rw [hw]
      change H.Adj v.val.1 b ↔ (v.val.1=a ∧ (b,j)=(b,j)) ∨ (v.val=(b,j) ∧ b=a)
      simp only [hab.symm, and_false, or_false, and_true]
      exact hB _ hvI
    · have hvI := (Finset.mem_product.mp hv).1
      have hwI := (Finset.mem_product.mp hw).1
      have hvne : v.val ≠ (b,j) := fun he => hb (by simpa only [he] using hvI)
      have hwne : w.val ≠ (b,j) := fun he => hb (by simpa only [he] using hwI)
      change H.Adj v.val.1 w.val.1 ↔ _
      simp only [hvne,hwne,and_false,false_and,or_self,iff_false]
      exact hI _ hvI _ hwI
  have hJ : ∀ v w : P, J.Adj v w ↔ (v=A ∧ w=B) ∨ (v=B ∧ w=A) := by
    intro v w
    change (((twins H).deleteEdges {s((a,i),(b,j))}).Adj v.val w.val) ↔ _
    rw [SimpleGraph.deleteEdges_adj,hstar v w]
    constructor
    · rintro ⟨h,hne⟩
      rcases h with ⟨hv,hw⟩ | ⟨hv,hw⟩
      · have htag : v.val.2 ≠ i := by
          intro hi
          have he : v.val=(a,i) := Prod.ext hv hi
          exact hne (by simp only [he,hw,Set.mem_singleton_iff])
        exact Or.inl ⟨Subtype.ext (Prod.ext hv (htwo _ htag)), Subtype.ext hw⟩
      · have htag : w.val.2 ≠ i := by
          intro hi
          have he : w.val=(a,i) := Prod.ext hw hi
          exact hne (by simp only [he,hv,Sym2.eq_swap,Set.mem_singleton_iff])
        exact Or.inr ⟨Subtype.ext hv,Subtype.ext (Prod.ext hw (htwo _ htag))⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
        simp only [A,B,Set.mem_singleton_iff,Sym2.eq_iff,Prod.mk.injEq]
        tauto
      · refine ⟨Or.inr ⟨rfl,rfl⟩,?_⟩
        simp only [A,B,Set.mem_singleton_iff,Sym2.eq_iff,Prod.mk.injEq]
        tauto
  have hc := ToughSparse.single_edge_components J A B hAB hJ
  have hnot : (b,j) ∉ I ×ˢ (Finset.univ : Finset (Fin 2)) := by simp [hb]
  have hcard : P.card=2*I.card+1 := by simp [P,hnot,Finset.card_product,Nat.mul_comm]
  have hc' : ToughMeasure.count ((twins H).deleteEdges {s((a,i),(b,j))}) P+1=P.card := by
    change Nat.card J.ConnectedComponent+1=P.card
    exact hc.trans (Fintype.card_coe P)
  exact ⟨by omega,hcard⟩

end ToughWitness


-- Own source component: ToughCut
open scoped BigOperators
namespace ToughCut

lemma from_component_data {β Ω : Type*} [Fintype β] [Fintype Ω]
    (H : SimpleGraph β) (A : β → Finset Ω) (k d z : ℕ) (hk : 6 ≤ k)
    (hn : Fintype.card Ω = k*(k+1)-1)
    (hsize : ∀ v, (A v).card = k) (hinj : Function.Injective A)
    (hintersect : ∀ {v w : β}, v ≠ w → ¬ Disjoint (A v) (A w) → H.Adj v w)
    (hd : 2 ≤ d)
    (hdc : d ≤ Nat.card H.ConnectedComponent +
      Nat.card {C : H.ConnectedComponent // C.supp.Subsingleton})
    (hz : z ≤ 2*Fintype.card β)
    (hV : k ≤ (k*(k+1)-1).choose k) :
    (((k*(k+1)-1).choose k : ℝ)-k)/k ≤
      (2*((k*(k+1)-1).choose k : ℝ)-z)/d := by
  classical
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let c := Fintype.card H.ConnectedComponent
  let s := Fintype.card {C : H.ConnectedComponent // C.supp.Subsingleton}
  let V := (k*(k+1)-1).choose k
  let b : H.ConnectedComponent → ℕ := fun C => (ToughGround.ground H A C).card
  have hsb : s ≤ c := Fintype.card_subtype_le _
  have hdc' : d ≤ c+s := by simpa only [Nat.card_eq_fintype_card] using hdc
  have hcpos : 0 < c := by omega
  have hb : ∀ C, k ≤ b C := ToughGround.ground_large H A k hsize
  have hsum : ∑ C, b C ≤ k*(k+1)-1 := by
    simpa only [hn] using ToughGround.sum_ground_cards_le H A hintersect
  have hkc : k*c ≤ k*(k+1)-1 := by
    calc
      k*c = ∑ _C : H.ConnectedComponent, k := by simp [c, Nat.mul_comm]
      _ ≤ ∑ C, b C := Finset.sum_le_sum (fun C _ => hb C)
      _ ≤ _ := hsum
  have hck : c ≤ k := by
    by_contra h
    have hcle : k+1 ≤ c := by omega
    have hmult := Nat.mul_le_mul_left k hcle
    have hn0 : k*(k+1)-1+1=k*(k+1) := Nat.sub_add_cancel (by nlinarith)
    nlinarith [hn0]
  have hr : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hVr : (k:ℝ) ≤ V := by exact_mod_cast hV
  have hcr : (c:ℝ) ≤ k := by exact_mod_cast hck
  have hdr : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  by_cases hs : ∀ C : H.ConnectedComponent, C.supp.Subsingleton
  · have hcard : Fintype.card β = c := ToughGround.cardinal_of_all_single H hs
    have hdz : d ≤ 2*c := by omega
    have hzz : z ≤ 2*c := by simpa only [hcard] using hz
    exact ToughArith.singleton_cut (V:ℝ) c k d z hr hVr hcr hdr
      (by exact_mod_cast hdz) (by exact_mod_cast hzz)
  · have hslt : s < c := by
      push_neg at hs
      obtain ⟨C,hC⟩ := hs
      exact Fintype.card_subtype_lt hC.not_subsingleton
    have hc2 : 2 ≤ c := by omega
    have hdz : d ≤ 2*c-1 := by omega
    have hfamily := ToughGround.family_card_le_sum_choose H A k hsize hinj
    have hpack := ToughPackEstimate.packing_bound b (k*(k+1)-1) k hcpos hb hsum
    let B := (k*(k+1)-1-k*(c-1)).choose k
    have hcard : Fintype.card β ≤ B+c-1 := hfamily.trans hpack
    have hzz : z ≤ 2*(B+c-1) := hz.trans (Nat.mul_le_mul_left 2 hcard)
    have hzR : (z:ℝ) ≤ 2*((B:ℝ)+c-1) := by
      have hh : (z:ℝ) ≤ 2*((B+c-1:ℕ):ℝ) := by exact_mod_cast hzz
      rw [Nat.cast_sub (by omega : 1 ≤ B+c), Nat.cast_add, Nat.cast_one] at hh
      exact hh
    have hdR : (d:ℝ) ≤ 2*(c:ℝ)-1 := by
      have hh : (d:ℝ) ≤ ((2*c-1:ℕ):ℝ) := by exact_mod_cast hdz
      rw [Nat.cast_sub (by omega : 1 ≤ 2*c), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hh
      exact hh
    have hbig := ToughPackEstimate.big_block_bound k c hk hc2 hck
    exact ToughArith.partition_cut (V:ℝ) B c k d z hr hVr
      (by exact_mod_cast (show 1≤c by omega)) hcr hdr hdR hzR hbig

lemma family_cut (k : ℕ) (hk : 6 ≤ k)
    (hV : k ≤ (ToughTwins.groundSize k).choose k)
    (P : Finset (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2))
    (hd : 2 ≤ ToughMeasure.count (ToughTwins.family k) P) :
    (((ToughTwins.groundSize k).choose k : ℝ)-k)/k ≤
      ((Fintype.card (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2)-P.card : ℕ):ℝ)/
        (ToughMeasure.count (ToughTwins.family k) P : ℝ) := by
  classical
  let T := ToughTwins.active (P : Set (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2))
  let H := (ToughTwins.baseGraph (ToughTwins.groundSize k) k).induce T
  let A : T → Finset (Fin (ToughTwins.groundSize k)) := fun v => v.val.val
  have hsize : ∀ v, (A v).card = k := fun v => v.val.prop
  have hinj : Function.Injective A := fun v w h => Subtype.ext (Subtype.ext h)
  have hintersect : ∀ {v w : T}, v ≠ w → ¬ Disjoint (A v) (A w) → H.Adj v w := by
    intro v w hvw hnd
    exact ⟨fun h => hvw (Subtype.ext h), hnd⟩
  have hdc := ToughTwins.partial_component_bound
    (ToughTwins.baseGraph (ToughTwins.groundSize k) k) (P:Set _)
  have hz := ToughTwins.surviving_vertex_bound
    (ToughTwins.baseGraph (ToughTwins.groundSize k) k) (P:Set _)
  have hz' : P.card ≤ 2*Fintype.card T := by
    have hPcard : Nat.card (P : Set (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2)) = P.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe P
    rw [hPcard,Nat.card_eq_fintype_card] at hz
    exact hz
  have hlower := from_component_data H A k (ToughMeasure.count (ToughTwins.family k) P)
    P.card hk (Fintype.card_fin (ToughTwins.groundSize k)) hsize hinj hintersect hd hdc hz' hV
  have hPcard : P.card ≤ Fintype.card (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2) :=
    P.card_le_univ
  rw [Nat.cast_sub hPcard, ToughTwins.family_vertex_card, Nat.cast_mul, Nat.cast_ofNat]
  exact hlower

end ToughCut


-- Own source component: ToughFamily
namespace ToughFamily
open ToughTwins ToughMeasure

lemma tau_exact (k : ℕ) (hk : 6≤k) :
    tau (family k)=(((groundSize k).choose k : ℝ)-k)/k := by
  classical
  have hV := ToughDegree.large_choose k (by omega)
  obtain ⟨I,hI,hind⟩ := ToughBanks.upper_bank k (by omega)
  let P := I ×ˢ (Finset.univ : Finset (Fin 2))
  have hP : P.card=2*k := by simp [P,Finset.card_product,hI,Nat.mul_comm]
  have hd : count (family k) P=2*k := by
    exact (ToughWitness.independent_count (baseGraph (groundSize k) k) I hind).trans (by rw [hI])
  have hd2 : 2≤count (family k) P := by rw [hd]; omega
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k≠0 by omega)
  have hratio : ((Fintype.card (KSet (groundSize k) k × Fin 2)-P.card:ℕ):ℝ)/
      (count (family k) P : ℝ)=(((groundSize k).choose k : ℝ)-k)/k := by
    rw [family_vertex_card,hP,hd,Nat.cast_sub (by omega : 2*k≤2*(groundSize k).choose k)]
    push_cast
    field_simp
  apply le_antisymm
  · exact (tau_le (family k) P hd2).trans_eq hratio
  · apply le_tau (family k) _ ⟨_,P,hd2,rfl⟩
    intro Q hQ
    exact ToughCut.family_cut k hk (Nat.le_of_lt hV) Q hQ

lemma edge_critical (k : ℕ) (hk : 6≤k)
    (v w : KSet (groundSize k) k × Fin 2) (hvw : (family k).Adj v w) :
    tau ((family k).deleteEdges {s(v,w)}) < tau (family k) := by
  classical
  obtain ⟨I,hI,ha,hb,hind,hB⟩ := ToughBanks.edge_bank k (by omega) v.1 w.1 hvw
  let P := insert (w.1,w.2) (I ×ˢ (Finset.univ : Finset (Fin 2)))
  have hwit := ToughWitness.star_deleted_count (baseGraph (groundSize k) k) I v.1 w.1
    ha hb hind hB v.2 w.2
  have hd : count ((family k).deleteEdges {s(v,w)}) P=2*k := by
    simpa only [family,hI,Prod.eta] using hwit.1
  have hP : P.card=2*k+1 := by simpa only [hI] using hwit.2
  have hd2 : 2≤count ((family k).deleteEdges {s(v,w)}) P := by rw [hd]; omega
  have hupper := tau_le ((family k).deleteEdges {s(v,w)}) P hd2
  apply hupper.trans_lt
  rw [tau_exact k hk,hd,Nat.cast_sub P.card_le_univ,family_vertex_card,hP]
  push_cast
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  apply (div_lt_div_iff₀ (by positivity : (0:ℝ)<2*k) hkR).mpr
  nlinarith

lemma not_complete (k : ℕ) (hk : 6≤k) : family k ≠ ⊤ := by
  classical
  have hcard : 0<Fintype.card (KSet (groundSize k) k) := by
    rw [card_KSet]
    have h := ToughDegree.large_choose k (by omega)
    omega
  obtain ⟨A⟩ := Fintype.card_pos_iff.mp hcard
  intro htop
  have h : (family k).Adj (A,0) (A,1) := by rw [htop]; simp
  exact h.1 rfl

lemma tau_pos (k : ℕ) (hk : 6≤k) : 0<tau (family k) := by
  rw [tau_exact k hk]
  apply div_pos
  · exact sub_pos.mpr (by exact_mod_cast (ToughDegree.large_choose k (by omega)))
  · exact_mod_cast (show 0<k by omega)

lemma minDegree_lower (k : ℕ) (hk : 6≤k) [DecidableRel (family k).Adj] :
    (groundSize k).choose k-2 ≤ (family k).minDegree := by
  classical
  have hcard : 0<Fintype.card (KSet (groundSize k) k) := by
    rw [card_KSet]
    have h := ToughDegree.large_choose k (by omega)
    omega
  letI : Nonempty (KSet (groundSize k) k) := Fintype.card_pos_iff.mp hcard
  apply SimpleGraph.le_minDegree_of_forall_le_degree (family k) _
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact ToughDegree.family_neighbor_lower k (by omega) v

end ToughFamily


-- Own source component: ToughTransport
namespace ToughTransport
variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

noncomputable def deleteIso (e : G ≃g H) (a b : α) :
    G.deleteEdges {s(a,b)} ≃g H.deleteEdges {s(e a,e b)} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro v w
    have hsym : s(e v,e w)=s(e a,e b) ↔ s(v,w)=s(a,b) := by
      constructor
      · intro h
        apply Sym2.map.injective e.injective
        exact h
      · intro h
        exact congrArg (Sym2.map e) h
    change (H.deleteEdges {s(e a,e b)}).Adj (e v) (e w) ↔
      (G.deleteEdges {s(a,b)}).Adj v w
    rw [SimpleGraph.deleteEdges_adj,SimpleGraph.deleteEdges_adj,
      e.map_adj_iff,Set.mem_singleton_iff,Set.mem_singleton_iff,hsym]

lemma not_top (e : G ≃g H) (hG : G≠⊤) : H≠⊤ := by
  intro hH
  apply hG
  ext v w
  rw [SimpleGraph.top_adj]
  constructor
  · exact SimpleGraph.Adj.ne
  · intro hvw
    have htop : (⊤ : SimpleGraph β).Adj (e v) (e w) :=
      fun he => hvw (e.injective he)
    have heq := congrArg (fun J : SimpleGraph β => J.Adj (e v) (e w)) hH
    exact e.map_adj_iff.mp (Eq.mpr heq htop)

end ToughTransport


-- Own source component: ToughRoot
namespace ToughRoot

noncomputable def finTau {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset (Fin n),
    2 ≤ Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent ∧
    r = (S.card : ℝ)/(Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent : ℝ)}

def Mini {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G≠⊤ ∧ 0<finTau G ∧ ∀ e∈G.edgeSet, finTau (G.deleteEdges {e})<finTau G

lemma finTau_eq {n : ℕ} (G : SimpleGraph (Fin n)) : finTau G=ToughMeasure.tau G :=
  ToughMeasure.canonical_eq n G

lemma family_minimal (k : ℕ) (hk : 6≤k) :
    Mini ((ToughTwins.family k).overFin (rfl :
      Fintype.card (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2)=_)) := by
  classical
  let G := ToughTwins.family k
  let H := G.overFin (rfl : Fintype.card (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2)=_)
  let e : G ≃g H := G.overFinIso rfl
  change Mini H
  refine ⟨ToughTransport.not_top e (ToughFamily.not_complete k hk),?_,?_⟩
  · rw [finTau_eq,← ToughMeasure.tau_iso e]
    exact ToughFamily.tau_pos k hk
  · intro edge
    refine Sym2.inductionOn edge (fun v w => ?_)
    intro hvw
    have hvw' : H.Adj v w := by simpa only [SimpleGraph.mem_edgeSet] using hvw
    have hab : G.Adj (e.symm v) (e.symm w) := by
      exact e.symm.map_adj_iff.mpr hvw'
    have hcrit := ToughFamily.edge_critical k hk (e.symm v) (e.symm w) hab
    have hdel := ToughMeasure.tau_iso (ToughTransport.deleteIso e (e.symm v) (e.symm w))
    simp only [e.apply_symm_apply] at hdel
    rw [finTau_eq,finTau_eq,← ToughMeasure.tau_iso e,← hdel]
    exact hcrit

lemma no_constant : ¬∃ c : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Mini G → (G.minDegree : ℤ)≤⌈c*finTau G⌉ := by
  classical
  rintro ⟨c,hc⟩
  obtain ⟨m,hm⟩ := exists_nat_gt c
  let k := m+6
  have hk : 6≤k := by omega
  have hck : c<(k:ℝ) := by dsimp [k]; push_cast; linarith
  let G := ToughTwins.family k
  let H := G.overFin (rfl : Fintype.card (ToughTwins.KSet (ToughTwins.groundSize k) k × Fin 2)=_)
  let e : G ≃g H := G.overFinIso rfl
  have hmin : Mini H := family_minimal k hk
  have hbound := hc _ H hmin
  have ht : 0<finTau H := hmin.2.1
  have htau : finTau H=(((ToughTwins.groundSize k).choose k : ℝ)-k)/k := by
    rw [finTau_eq,← ToughMeasure.tau_iso e]
    exact ToughFamily.tau_exact k hk
  let V := (ToughTwins.groundSize k).choose k
  have hdegree : V-2≤H.minDegree := by
    rw [← e.minDegree_eq]
    exact ToughFamily.minDegree_lower k hk
  have hV : k<V := ToughDegree.large_choose k (by omega)
  have hdegreeR : (V:ℝ)≤(H.minDegree:ℝ)+2 := by
    exact_mod_cast (show V≤H.minDegree+2 by omega)
  have hkR : (6:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (k:ℝ)≠0 := by linarith
  have hprod : c*finTau H < (H.minDegree:ℝ)-1 := by
    calc
      c*finTau H < (k:ℝ)*finTau H := mul_lt_mul_of_pos_right hck ht
      _ = (V:ℝ)-k := by rw [htau]; dsimp [V]; field_simp
      _ ≤ _ := by linarith
  have hceil : ⌈c*finTau H⌉≤(H.minDegree:ℤ)-1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact le_of_lt hprod
  omega

end ToughRoot


theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08131.main := by
  exact ToughRoot.no_constant

