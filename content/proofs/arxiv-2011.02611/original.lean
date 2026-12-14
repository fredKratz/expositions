import OMAStatements.S_arxiv_2011_02611
import Mathlib

/-! Standalone assembly of the merged reduction and four hypothesis proofs by @JohannesDav. -/

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2011_02611_R1
open OMA.S_arxiv_2011_02611

/-- The dimension bound exceeds the number of excluded weight-one coefficients
at a suitable even torsion order. The three exceptional ranges use published
small-index dimension bounds. -/
def H1 : Prop := by
  classical
  let bad (t m b r : ℤ) : ℕ :=
    ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat
  exact ∀ m : ℕ, 61 < m → m ≠ 62 → m ≠ 94 →
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Finset.Ico 1 t, bad t m (2*d) r) < ((t+2)^2+6)/12-1

/-- The weak Jacobi ring supplies the small cases and the odd-weight coefficient
space. The scalar series in C absorbs the eta denominator of the odd theta
numerator. -/
def H2 : Prop := by
  classical
  let C (d : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
    ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) *
      (let N := k-j*(j+1)/2
       ∑ e ∈ Finset.range (N.toNat+1), a e * f (N-e) (L-(d:ℤ)*(2*j+1)))
  exact (∀ m : ℕ, 0 < m → (m ≤ 61 ∨ m = 62 ∨ m = 94) →
      ∃ b φ c, IsWeakJacobiForm m φ c ∧ (∃ N L, c N L ≠ 0) ∧ SlowGrowing m 0 b c) ∧
    ∀ m d t : ℕ, 0 < d → 2 ≤ t → m = t+2*d^2 →
    ∃ (V : Submodule ℂ (ℤ → ℤ → ℂ)) (a : ℕ → ℂ), FiniteDimensional ℂ V ∧
      ((t+2)^2+6)/12-1 ≤ Module.finrank ℂ V ∧
      (∀ f ∈ V, (∀ N L : ℤ, N < 0 → f N L = 0) ∧
      (∀ N L : ℤ, f N (-L) = - f N L) ∧
      (∀ N L k : ℤ, f (N+k*L+(t:ℤ)*k^2) (L+2*(t:ℤ)*k) = f N L)) ∧
      ∀ f ∈ V, f ≠ 0 → ∃ φ, IsWeakJacobiForm m φ (C d a f) ∧ ∃ N L, C d a f N L ≠ 0

/-- Rank-nullity in the odd coefficient space, using elliptic translation to
reduce every coefficient constraint to one of the finitely many representatives. -/
def H3 : Prop := by
  classical
  let bad (t m b r : ℤ) : ℕ :=
    ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat
  exact ∀ (m d t : ℕ) (V : Submodule ℂ (ℤ → ℤ → ℂ)), 0 < m → 2 ≤ t →
    FiniteDimensional ℂ V → (∑ r ∈ Finset.Ico 1 t, bad t m (2*d) r) < Module.finrank ℂ V →
    (∀ f ∈ V, (∀ N L : ℤ, N < 0 → f N L = 0) ∧
      (∀ N L : ℤ, f N (-L) = - f N L) ∧
      (∀ N L k : ℤ, f (N+k*L+(t:ℤ)*k^2) (L+2*(t:ℤ)*k) = f N L)) →
    ∃ f ∈ V, f ≠ 0 ∧ ∀ N L : ℤ, f N L ≠ 0 →
      (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2)-|((2*(d:ℤ))*L) % (2*(t:ℤ))-(t:ℤ)|^2 ≤
        2*(m:ℤ)*(4*(t:ℤ)*N-L^2)

/-- The odd theta factor bounds polarity and cancels every sum on a torsion
line. The scalar factor may be any series in nonnegative powers of q. -/
def H4 : Prop := by
  classical
  let C (d : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
    ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) *
      (let N := k-j*(j+1)/2
       ∑ e ∈ Finset.range (N.toNat+1), a e * f (N-e) (L-(d:ℤ)*(2*j+1)))
  exact ∀ (m d t : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ),
    0 < d → 2 ≤ t → m = t+2*d^2 → (∀ N L : ℤ, f N L ≠ 0 →
      (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2)-|((2*(d:ℤ))*L) % (2*(t:ℤ))-(t:ℤ)|^2 ≤
        2*(m:ℤ)*(4*(t:ℤ)*N-L^2)) →
    (∀ N L : ℤ, C d a f N L ≠ 0 → L^2-4*(m:ℤ)*N ≤ (2*(d:ℤ))^2) ∧
      ∀ n l : ℤ, HasSum (fun r : ℤ => C d a f (n*r) (l-2*(d:ℤ)*r)) 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2011_02611.main := by
  intro hcount hforms hkernel htheta m hm
  rcases hforms with ⟨hsmall, hspace⟩
  by_cases hs : m ≤ 61 ∨ m = 62 ∨ m = 94
  · obtain ⟨b, φ, c, hw, hn, hg⟩ := hsmall m hm hs
    exact ⟨0, b, φ, c, hw, hn, hg⟩
  push_neg at hs
  obtain ⟨d, t, hd, ht, hmt, hgap⟩ := hcount m hs.1 hs.2.1 hs.2.2
  obtain ⟨V, a, hfin, hdim, laws, lift⟩ := hspace m d t hd ht hmt
  obtain ⟨f, hf, hne, hbound⟩ := hkernel m d t V hm ht hfin (lt_of_lt_of_le hgap hdim) laws
  obtain ⟨φ, hφ, hn⟩ := lift f hf hne
  obtain ⟨hp, hz⟩ := htheta m d t a f hd ht hmt hbound
  refine ⟨0, 2*d, φ, _, hφ, hn, ?_, ?_, 0, ?_⟩
  · simp [polarity]
    positivity
  · intro N L H
    by_contra hne
    have h := hp N L hne
    simp [polarity] at H
    exact (not_lt_of_ge h H)
  · intro n l
    exact ⟨0, by simpa using hz n l, by simp⟩

end OMA.R_arxiv_2011_02611_R1

-- Source: proofs/arxiv-2011.02611.R1.H1.lean
-- Credit: @JohannesDav

namespace JacobiDimensionCount

namespace SlowJacobi
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

def badCount (t m b r : ℤ) : ℕ :=
  ((2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 +
     8 * m * t - 1) / (8 * m * t)).toNat

theorem bad_iff_lt_badCount (t m b r : ℤ) (N : ℕ) (ht : 0 < t) (hm : 0 < m) :
    2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ N < badCount t m b r := by
  unfold badCount
  rw [Int.lt_toNat]
  have hden : 0 < 8 * m * t := by positivity
  set D := 8 * m * t
  set A := 2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2
  have hh : 2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ (N : ℤ) * D < A := by
    dsimp [D, A]
    constructor <;> intro h <;> linarith only [h]
  rw [hh]
  change _ ↔ _ < (A + D - 1) / D
  conv_rhs => rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hden, add_mul, one_mul]
  omega


end SlowJacobi

namespace SlowJacobiFourier
open Finset ZMod
open scoped ComplexConjugate

private theorem conj_std {n : ℕ} [NeZero n] (x : ZMod n) :
    conj (stdAddChar x) = stdAddChar (-x) := by
  change conj (toCircle x : ℂ) = (toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem count_ker {n : ℕ} [NeZero n] (k : ℕ) :
    (univ.filter fun d : ZMod n => (k : ZMod n) * d = 0).card = n.gcd k := by
  classical
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) k
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at h
  rw [← h, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine {toFun := fun x => ⟨x.val,?_⟩, invFun := fun x => ⟨x.val,?_⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl}
  · simpa [AddMonoidHom.mem_ker,nsmul_eq_mul] using x.property
  · have hx : (nsmulAddMonoidHom k) x.val = 0 := x.property
    simpa only [nsmulAddMonoidHom_apply,nsmul_eq_mul] using hx

/-- Weyl differencing and orthogonality bound the complete quadratic Gauss sum. -/
theorem full_gauss_sq (n h : ℕ) [NeZero n] :
    ‖∑ x : ZMod n, stdAddChar ((h : ZMod n) * x^2)‖ ^ 2 ≤
      (n : ℝ) * (n.gcd (2*h) : ℕ) := by
  classical
  let ψ : ZMod n → ℂ := stdAddChar
  let f (x : ZMod n) := ψ ((h : ZMod n)*x^2)
  have inner (d : ZMod n) :
      (∑ y : ZMod n, f (d+y) * conj (f y)) =
      ψ ((h : ZMod n)*d^2) * (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0) := by
    have oneTerm (y : ZMod n) : f (d+y) * conj (f y) =
        ψ ((h : ZMod n)*d^2) * ψ (y*((2*(h : ZMod n))*d)) := by
      dsimp [f,ψ]
      rw [conj_std,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [oneTerm]
    rw [← Finset.mul_sum]
    congr 1
    simpa [ψ] using AddChar.sum_mulShift ((2*(h : ZMod n))*d) (isPrimitive_stdAddChar n)
  have shift (y : ZMod n) :
      (∑ x : ZMod n, f x * conj (f y)) = ∑ d : ZMod n, f (d+y) * conj (f y) :=
    (Equiv.sum_comp (Equiv.addRight y) (fun x => f x * conj (f y))).symm
  have idsum : (∑ x, f x) * conj (∑ y, f y) =
      ∑ d : ZMod n, ψ ((h : ZMod n)*d^2) *
        (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0) := by
    rw [map_sum,Finset.mul_sum]
    simp_rw [Finset.sum_mul,shift]
    rw [Finset.sum_comm]
    simp_rw [inner]
  change ‖∑ x, f x‖^2 ≤ _
  have idnorm : ‖∑ x, f x‖^2 = ‖(∑ x, f x) * conj (∑ y, f y)‖ := by
    rw [norm_mul,Complex.norm_conj,pow_two]
  calc
    _ = ‖(∑ x, f x) * conj (∑ y, f y)‖ := idnorm
    _ ≤ ∑ d : ZMod n, ‖ψ ((h : ZMod n)*d^2) *
        (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0)‖ := by
      rw [idsum]
      exact norm_sum_le _ _
    _ = (n : ℝ) * (n.gcd (2*h) : ℕ) := by
      have oneNorm (d : ZMod n) : ‖ψ ((h : ZMod n)*d^2)‖ = 1 :=
        Circle.norm_coe _
      simp_rw [norm_mul,oneNorm,one_mul]
      simp only [apply_ite norm,Complex.norm_natCast,norm_zero]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm]
      norm_cast
      exact congrArg (n * ·) (count_ker (n:=n) (2*h))

private theorem char_range {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    (∑ x : ZMod n, f x) = ∑ j ∈ range n, f j := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv f,
    ← Fin.sum_univ_eq_sum_range (fun j => f (j:ℕ)) n]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply ZMod.val_injective
    change j.val = (j.val : ZMod (n+1)).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]

private theorem quarter {t : ℕ} (ht : 0<t) (f : ℕ → ℂ)
    (hp : ∀ j, f (2*t+j) = f j)
    (hs : ∀ j ≤ 2*t, f (2*t-j) = f j) :
    (∑ j ∈ range (4*t),f j) = 4*(∑ j ∈ Ico 1 t, f j) + 2*(f 0+ f t) := by
  have hdup : (∑ j ∈ range (4*t),f j) = 2 * ∑ j ∈ range (2*t), f j := by
    rw [show 4*t = 2*t+2*t by omega,Finset.sum_range_add]
    simp_rw [hp]
    ring
  rw [hdup]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have href : (∑ j ∈ range s,f (s+1+(j+1))) = ∑ j ∈ range s,f (j+1) := by
    rw [← sum_range_reflect (fun j => f (j+1)) s]
    apply Finset.sum_congr rfl
    intro j hj
    have hjs := mem_range.mp hj
    have he := hs (s+1+(j+1)) (by omega)
    simpa only [show 2*(s+1)-(s+1+(j+1)) = s-1-j+1 by omega] using he.symm
  rw [Finset.sum_Ico_eq_sum_range,show s.succ-1 = s by omega,
    show 2*s.succ = s.succ+s.succ by omega, Finset.sum_range_add,
    Finset.sum_range_succ' f,Finset.sum_range_succ' (fun j => f (s.succ+j))]
  simp only [Nat.add_zero, Nat.succ_eq_add_one] at *
  rw [href]
  simp_rw [Nat.add_comm 1]
  ring

/-- Bound the one-sided incomplete quadratic sum by reflecting to the full residue system. -/
theorem short_gauss (t h : ℕ) (ht : 0<t) (hh : 0<h) [NeZero (4*t)] :
    ‖∑ r ∈ Ico 1 t, stdAddChar ((h : ZMod (4*t)) * (r:ZMod (4*t))^2)‖ ≤
        Real.sqrt ((t:ℝ)*h/2) + 1 := by
  classical
  let f (j : ℕ) := stdAddChar ((h : ZMod (4*t)) * (j : ZMod (4*t))^2)
  have hz : (4 : ZMod (4*t)) * (t : ZMod (4*t)) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_self (4*t))
  have hp (j : ℕ) : f (2*t+j) = f j := by
    dsimp [f]
    apply congrArg
    push_cast
    linear_combination (h : ZMod (4*t))*(t+j)*hz
  have hs (j : ℕ) (hj : j ≤ 2*t) : f (2*t-j) = f j := by
    dsimp [f]
    apply congrArg
    rw [Nat.cast_sub hj]
    push_cast
    linear_combination (h : ZMod (4*t))*(t-j)*hz
  let S := ∑ r ∈ Ico 1 t, f r
  let G := ∑ r ∈ range (4*t), f r
  have heq : G = 4*S +2*(f 0+f t) := quarter ht f hp hs
  have hnorm : ‖G‖^2 ≤ (4*t : ℕ) * (Nat.gcd (4*t) (2*h) : ℝ) := by
    have hb := full_gauss_sq (4*t) h
    rw [char_range] at hb
    exact hb
  have hle : Nat.gcd (4*t) (2*h) ≤ 2*h := Nat.gcd_le_right _ (by omega)
  have hnorm' : ‖G‖^2 ≤ 8*(t:ℝ)*h := by
    calc _ ≤ ((4*t : ℕ):ℝ) * ((2*h:ℕ):ℝ) :=
          hnorm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))
         _ = _ := by push_cast; ring
  have hrt := Real.sq_sqrt (show 0 ≤ (t:ℝ)*h/2 by positivity)
  have hr : ‖G‖ ≤ 4*Real.sqrt ((t:ℝ)*h/2) := by
    nlinarith [Real.sqrt_nonneg ((t:ℝ)*h/2),norm_nonneg G]
  have hfun (j : ℕ) : ‖f j‖ = 1 := Circle.norm_coe _
  have he : 4*S = G - 2*(f 0+f t) := by rw [heq]; ring
  have htriangle := norm_sub_le G (2*(f 0+f t))
  rw [← he,norm_mul,norm_mul] at htriangle
  norm_num at htriangle
  have hends := norm_add_le (f 0) (f t)
  rw [hfun,hfun] at hends
  change ‖S‖ ≤ _
  linarith

end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real ZMod

theorem short_cos (t h : ℕ) (ht : 0<t) (hh : 0<h) (a : ℝ) :
    |∑ r ∈ Ico 1 t, Real.cos (2*π*h*((r:ℝ)^2/(4*t)-a))| ≤
        Real.sqrt ((t:ℝ)*h/2) + 1 := by
  let _ : NeZero (4*t) := ⟨by omega⟩
  let ψ (r : ℕ) := stdAddChar ((h : ZMod (4*t)) * (r : ZMod (4*t))^2)
  let C := Complex.exp (((-(2*π*h*a) : ℝ) : ℂ)*Complex.I)
  have hc : ‖C‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he (r : ℕ) : Complex.exp (((2*π*h*((r:ℝ)^2/(4*t)-a):ℝ):ℂ)*Complex.I) = C * ψ r := by
    have hh' : ψ r = Complex.exp (2*(π:ℂ)*Complex.I*((h*r^2:ℕ):ℂ)/(4*t)) := by
      change stdAddChar _ = _
      rw [stdAddChar_apply, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.toCircle_natCast]
      push_cast
      rfl
    rw [hh']
    unfold C
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre (r : ℕ) : Real.cos (2*π*h*((r:ℝ)^2/(4*t)-a)) = (C*ψ r).re := by
    rw [← he,Complex.exp_ofReal_mul_I_re]
  calc
    _ = |(C*∑ r ∈ Ico 1 t, ψ r).re| := by
      simp_rw [hre]
      rw [mul_sum,Complex.re_sum]
    _ ≤ ‖C*(∑ r ∈ Ico 1 t, ψ r)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ r ∈ Ico 1 t, ψ r‖ := by rw [norm_mul,hc,one_mul]
    _ ≤ _ := short_gauss t h ht hh
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real Filter Set
open scoped Topology

noncomputable def b₂ (x : ℝ) : ℝ := (Int.fract x)^2 - Int.fract x + 6⁻¹

theorem bernoulli_cos (x : ℝ) :
    HasSum (fun h : ℕ => (1/(h:ℝ)^2) * Real.cos (2*π*h*x)) (π^2*b₂ x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) (by decide)
    (x:=Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  change HasSum _ (_ * bernoulliFun 2 (Int.fract x)) at h
  norm_num [bernoulliFun_two] at h
  have hc (n : ℕ) : Real.cos (2*π*n*Int.fract x) = Real.cos (2*π*n*x) := by
    rw [Int.fract,show 2*π*n*(x-⌊x⌋) = 2*π*n*x-((n:ℤ)*⌊x⌋:ℤ)*(2*π) by push_cast; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  simp_rw [hc] at h
  convert h using 1
  · ext n
    ring
  · unfold b₂
    ring

theorem b₂_shift_minorant (x : ℝ) :
    11/24 + 6*(b₂ (x+1/12)-b₂ x) ≤ Int.fract x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h : Int.fract (x+1/12) = Int.fract (Int.fract x+1/12) := by
    rw [show x+1/12 = (Int.fract x+1/12)+(⌊x⌋:ℝ) by
      linarith [Int.fract_add_floor x],Int.fract_add_intCast]
  unfold b₂
  rw [h]
  by_cases hx : Int.fract x+1/12 < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith,hx⟩]
    linarith
  · rw [← Int.fract_sub_one (Int.fract x+1/12),Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    nlinarith
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real

private theorem next_sqrt (x : ℝ) (hx : 1 ≤ x) :
    √(x+1)/(x+1)^2 ≤ 2/√x-2/√(x+1) := by
  have a : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have b : 0 < √(x+1) := Real.sqrt_pos.mpr (by linarith)
  have hle : √x ≤ √(x+1) := Real.sqrt_le_sqrt (by linarith)
  have ha := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  let A := √x
  let B := √(x+1)
  have hab : B^2 - A^2 = 1 := by dsimp [A,B]; linarith
  have hfac : (B-A)*(B+A)=1 := by nlinarith
  have ha' : 0<A := a
  have hb' : 0<B := b
  have hle' : A ≤ B := hle
  have hs : B / (x+1)^2 = 1/B^3 := by
    change B^2=x+1 at hb
    rw [← hb]
    field_simp
  rw [show √(x+1)/(x+1)^2 = 1/B^3 from hs]
  change 1 / B^3 ≤ 2 / A - 2 / B
  rw [div_sub_div _ _ ha'.ne' hb'.ne']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have eq : (2*B-2*A)*B^3*(B+A) = 2*B^3 := by
    calc _ = 2*B^3*((B-A)*(B+A)) := by ring
         _ = _ := by rw [hfac];ring
  apply (le_of_mul_le_mul_right (a:=B+A) ?_ (by positivity))
  rw [mul_comm A 2,eq]
  nlinarith [mul_le_mul hle' hle' ha'.le hb'.le,
    mul_le_mul_of_nonneg_right (mul_le_mul hle' hle' ha'.le hb'.le) hb'.le,
    mul_le_mul_of_nonneg_right hle' (sq_nonneg B)]

private theorem next_square (x : ℝ) (hx : 1 ≤ x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have h : 0 < x := by linarith
  rw [div_sub_div _ _ h.ne' (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem root_partial (n : ℕ) :
    (∑ h ∈ range n, Real.sqrt (h:ℝ) / (h:ℝ)^2) ≤ 3 := by
  have aux (m : ℕ) : (∑ h ∈ range (m+2), Real.sqrt (h:ℝ)/(h:ℝ)^2) ≤ 3-2/√((m:ℝ)+1) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ]
      have hm := next_sqrt ((m:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      push_cast
      rw [show (m:ℝ)+2 = m+1+1 by ring]
      linarith
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => exact (aux n).trans (by linarith [show 0 ≤ 2/√((n:ℝ)+1) by positivity])

theorem square_partial (n : ℕ) : (∑ h ∈ range n, 1/(h:ℝ)^2) ≤ 2 := by
  have aux (m : ℕ) : (∑ h ∈ range (m+2), 1/(h:ℝ)^2) ≤ 2-1/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ]
      have hm := next_square ((m:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      push_cast
      rw [show (m:ℝ)+2 = m+1+1 by ring]
      linarith
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => exact (aux n).trans (by linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity])
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real Filter
open scoped Topology

private theorem bernoulli_trace (t : ℕ) (ht : 0 < t) (a : ℝ) :
    |π^2 * ∑ r ∈ Ico 1 t, b₂ ((r:ℝ)^2/(4*t)-a)| ≤ 3 * √((t:ℝ)/2) + 2 := by
  let x (r : ℕ) := (r:ℝ)^2/(4*t)-a
  let c (h : ℕ) := ∑ r ∈ Ico 1 t, Real.cos (2*π*h*x r)
  let s (n : ℕ) := ∑ h ∈ range n, 1/(h:ℝ)^2 * c h
  have lim : Tendsto s atTop (𝓝 (π^2 * ∑ r ∈ Ico 1 t, b₂ (x r))) := by
    have aux (r : ℕ) (_ : r ∈ Ico 1 t) := (bernoulli_cos (x r)).tendsto_sum_nat
    have hlim := tendsto_finsetSum (Ico 1 t) aux
    rw [mul_sum]
    convert hlim using 1
    ext n
    dsimp [s,c]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
  have bound (n : ℕ) : |s n| ≤ 3 * √((t:ℝ)/2) + 2 := by
    calc
      _ ≤ ∑ h ∈ range n, |1/(h:ℝ)^2*c h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range n, (√((t:ℝ)/2) * (√(h:ℝ)/(h:ℝ)^2) + 1/(h:ℝ)^2) := by
        apply sum_le_sum
        intro h _
        by_cases hh : h=0
        · simp [hh]
        · have hc := short_cos t h ht (Nat.pos_of_ne_zero hh) a
          change |c h| ≤ √((t:ℝ)*h/2)+1 at hc
          have hw : (0:ℝ) ≤ 1/(h:ℝ)^2 := by positivity
          rw [abs_mul,abs_of_nonneg hw]
          have he : √((t:ℝ)*h/2) = √((t:ℝ)/2) * √(h:ℝ) := by
            rw [← Real.sqrt_mul (by positivity : 0 ≤ (t:ℝ)/2)]
            congr 1
            ring
          rw [he] at hc
          exact (mul_le_mul_of_nonneg_left hc hw).trans_eq (by ring)
      _ = √((t:ℝ)/2) * (∑ h ∈ range n, √(h:ℝ)/(h:ℝ)^2) + ∑ h ∈ range n, 1/(h:ℝ)^2 := by
        rw [sum_add_distrib,mul_sum]
      _ ≤ _ := by
        have hroot := mul_le_mul_of_nonneg_left (root_partial n) (Real.sqrt_nonneg ((t:ℝ)/2))
        linarith [square_partial n]
  exact le_of_tendsto lim.abs (Filter.Eventually.of_forall bound)

theorem rounding (t : ℕ) (ht : 0 < t) (a : ℝ) :
    11/24*((t:ℝ)-1) - 3*Real.sqrt t - 3 ≤
      ∑ r ∈ Ico 1 t, Int.fract ((r:ℝ)^2/(4*t)-a) := by
  let x (r : ℕ) := (r:ℝ)^2/(4*t)-a
  let B (u : ℝ) := ∑ r ∈ Ico 1 t, b₂ (x r + u)
  have hb (u : ℝ) : |π^2 * B u| ≤ 3 * √((t:ℝ)/2) + 2 := by
    have h := bernoulli_trace t ht (a-u)
    simpa only [B,x,sub_sub_eq_add_sub,sub_add_eq_add_sub] using h
  have hm : (11/24*((t:ℝ)-1) + 6*(B (1/12)-B 0)) ≤ ∑ r ∈ Ico 1 t, Int.fract (x r) := by
    have h := sum_le_sum (s:=Ico 1 t) (fun r _ => b₂_shift_minorant (x r))
    rw [sum_add_distrib,← mul_sum,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico] at h
    have hcast : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by rw [Nat.cast_sub ht];norm_num
    simpa [B,hcast,mul_comm] using h
  have hpi : 9 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have hrt : √((t:ℝ)/2) ≤ (3/4:ℝ)*√(t:ℝ) := by
    have h1 := Real.sq_sqrt (show 0 ≤ (t:ℝ)/2 by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ (t:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg ((t:ℝ)/2),Real.sqrt_nonneg (t:ℝ)]
  have hleft := (abs_le.mp (hb (1/12))).1
  have hright := (abs_le.mp (hb 0)).2
  have hx : -(3*√(t:ℝ)+3) ≤ 6*(B (1/12)-B 0) := by
    apply le_of_mul_le_mul_left (a:=π^2) _ (by positivity)
    have hp := mul_le_mul_of_nonneg_right hpi
      (show 0 ≤ 3*√(t:ℝ)+3 by positivity)
    linarith
  linarith

end SlowJacobiFourier

namespace SlowJacobiFinite

/-- Number of vanishing conditions at a single charge. -/
def bad (t m b r : ℤ) : ℕ :=
  ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat

def dim (t : ℕ) := ((t + 2)^2 + 6) / 12 - 1

/-- Integer upper bound for one coefficient count when t ≤ 3m/20. -/
def upperTerm (t r : ℕ) := (5*r^2 + 14*t - 1) / (20*t)

theorem bad_le_upper {m t d r : ℕ} (ht : 0 < t) (hm : m = t + 2*d^2) (hs : 20*t ≤ 3*m) :
    bad t m (2*(d:ℤ)) r ≤ upperTerm t r := by
  have htm : 0 < m := by omega
  have hm' : (m : ℤ) = (t : ℤ) + 2*(d : ℤ)^2 := by exact_mod_cast hm
  have hs' : 20*(t:ℤ) ≤ 3*(m:ℤ) := by exact_mod_cast hs
  let A := 2*(m:ℤ)*(r:ℤ)^2 + (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2) -
    |(2*(d:ℤ))*(r:ℤ) % (2*(t:ℤ)) - (t:ℤ)|^2
  let D := 8*(m:ℤ)*(t:ℤ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hup : (upperTerm t r : ℤ) = (5*(r:ℤ)^2+14*(t:ℤ)-1) / (20*(t:ℤ)) := by
    unfold upperTerm
    push_cast [Nat.cast_sub (by omega : 1 ≤ 5*r^2+14*t)]
    rfl
  have hscale : 5*A ≤ 2*(m:ℤ)*(5*(r:ℤ)^2-6*(t:ℤ)) := by
    unfold A
    have h : 20*(t:ℤ)^2 ≤ 3*(m:ℤ)*(t:ℤ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hs' (Int.natCast_nonneg t)]
    have hmt := congrArg (fun x : ℤ => 20*(t:ℤ)*x) hm'
    nlinarith only [h, hmt, sq_nonneg (|(2*(d:ℤ))*(r:ℤ) % (2*(t:ℤ))-(t:ℤ)|)]
  by_contra! h
  change upperTerm t r < ((A+D-1)/D).toNat at h
  rw [Int.lt_toNat, Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hD] at h
  have hlt : (upperTerm t r : ℤ)*D < A := by linarith only [h]
  have hlt' : (upperTerm t r : ℤ)*(20*(t:ℤ)) < 5*(r:ℤ)^2-6*(t:ℤ) := by
    apply lt_of_mul_lt_mul_left (a := 2*(m:ℤ))
    · dsimp [D] at hlt
      nlinarith only [hlt, hscale]
    · positivity
  have hP : 0 < 20*(t:ℤ) := by positivity
  have hquot := Int.lt_mul_ediv_self_add (x := 5*(r:ℤ)^2+14*(t:ℤ)-1) hP
  rw [hup] at hlt'
  nlinarith only [hquot, hlt']

/-- Sum the entries at charges 1 through n. -/
def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f (n+1)

theorem sumUp_eq (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp [sumUp, ih, Finset.sum_range_succ]

theorem sum_Ico_eq (f : ℕ → ℕ) (t : ℕ) : ∑ i ∈ Finset.Ico 1 t, f i = sumUp f (t - 1) := by
  rw [Finset.sum_Ico_eq_sum_range, sumUp_eq]
  simp [Nat.add_comm]

/-- Table of even torsion orders divided by two, in increasing order of the
index starting at 63. The entry for 94 is unused. -/
private def choices : List ℕ := [
  3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

private abbrev DirectChoice (m d : ℕ) : Prop :=
  let t := m - 2*d^2
  0 < d ∧ (2*d)^2 ≤ m ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
    sumUp (fun r => bad t m (2*(d:ℤ)) r) (t-1) < dim t

/-- Each certificate checks a short interval, keeping kernel memory bounded. -/
private def allFrom (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo+n) && allFrom f lo n

private theorem allFrom_spec {f : ℕ → Bool} {lo n : ℕ} (h : allFrom f lo n = true) :
    ∀ i, lo ≤ i → i < lo+n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi hi'
    rcases lt_or_eq_of_le (show i ≤ lo+n by omega) with hlt | heq
    · exact ih hb i hi hlt
    · simpa [heq] using ha

private def smallTest (i : ℕ) : Bool :=
  decide (279 ≤ i ∨ 63+i = 94 ∨ DirectChoice (63+i) (choices[i]?.getD 0))

private theorem upperTerm_succ_le (t r : ℕ) (ht : 0 < t) :
    upperTerm (t+1) r ≤ upperTerm t r := by
  unfold upperTerm
  let q := (5*r^2+14*(t+1)-1)/(20*(t+1))
  change q ≤ _
  by_cases hq : q=0
  · simp [hq]
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 20*t)).mpr
    have h := Nat.div_mul_le_self (5*r^2+14*(t+1)-1) (20*(t+1))
    change q*(20*(t+1)) ≤ _ at h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at h
    omega

private theorem upper_succ (t : ℕ) (ht : 0 < t) :
    sumUp (upperTerm (t+1)) t ≤ sumUp (upperTerm t) (t-1) + upperTerm t t := by
  calc
    sumUp (upperTerm (t+1)) t ≤ sumUp (upperTerm t) t := by
      simp only [sumUp_eq]
      exact Finset.sum_le_sum fun i _ => upperTerm_succ_le t (i+1) ht
    _ = _ := by cases t <;> simp_all [sumUp]

/-- The odd index follows by monotonicity from its even predecessor. -/
private def upperTest (i : ℕ) : Bool :=
  let t := 2*i+4
  let u := sumUp (upperTerm t) (t-1)
  decide (u < dim t ∧ u + upperTerm t t < dim (t+1))

set_option maxRecDepth 4096 in
private theorem smallBlock0 : allFrom smallTest 0 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock1 : allFrom smallTest 32 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock2 : allFrom smallTest 64 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock3 : allFrom smallTest 96 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock4 : allFrom smallTest 128 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock5 : allFrom smallTest 160 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock6 : allFrom smallTest 192 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock7 : allFrom smallTest 224 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock8 : allFrom smallTest 256 32 = true := by decide +kernel

private theorem smallBlocks (k : Fin 9) : allFrom smallTest (k.val*32) 32 = true := by
  fin_cases k
  · exact smallBlock0
  · exact smallBlock1
  · exact smallBlock2
  · exact smallBlock3
  · exact smallBlock4
  · exact smallBlock5
  · exact smallBlock6
  · exact smallBlock7
  · exact smallBlock8

set_option maxRecDepth 4096 in
private theorem upperBlock0 : allFrom upperTest 0 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock1 : allFrom upperTest 32 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock2 : allFrom upperTest 64 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock3 : allFrom upperTest 96 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock4 : allFrom upperTest 128 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock5 : allFrom upperTest 160 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock6 : allFrom upperTest 192 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock7 : allFrom upperTest 224 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock8 : allFrom upperTest 256 32 = true := by decide +kernel

private theorem upperBlocks (k : Fin 9) : allFrom upperTest (k.val*32) 32 = true := by
  fin_cases k
  · exact upperBlock0
  · exact upperBlock1
  · exact upperBlock2
  · exact upperBlock3
  · exact upperBlock4
  · exact upperBlock5
  · exact upperBlock6
  · exact upperBlock7
  · exact upperBlock8

private theorem small_table (i : Fin 279) :
    63+i.val = 94 ∨ DirectChoice (63+i.val) (choices[i.val]?.getD 0) := by
  let k : Fin 9 := ⟨i.val/32, by omega⟩
  have hh := allFrom_spec (smallBlocks k) i.val
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  exact (of_decide_eq_true hh).resolve_left (by omega)

private theorem upper_table (i : Fin 567) :
    sumUp (upperTerm (i.val+4)) (i.val+4-1) < dim (i.val+4) := by
  let k : Fin 9 := ⟨i.val/2/32, by omega⟩
  have hh := allFrom_spec (upperBlocks k) (i.val/2)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  let t := 2*(i.val/2)+4
  have hp : sumUp (upperTerm t) (t-1) < dim t ∧
      sumUp (upperTerm t) (t-1) + upperTerm t t < dim (t+1) := of_decide_eq_true hh
  have he : i.val+4 = t ∨ i.val+4 = t+1 := by dsimp [t]; omega
  rcases he with h | h
  · rw [h]
    exact hp.1
  · rw [h, Nat.add_sub_cancel]
    exact lt_of_le_of_lt (upper_succ t (by dsimp [t]; omega)) hp.2

theorem finite_witness (m : ℕ) (hm : 61 < m) (h62 : m ≠ 62) (h94 : m ≠ 94)
    (hmax : m < 40000) :
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Finset.Ico 1 t, bad t m (2*(d:ℤ)) r) < dim t := by
  by_cases hsmall : m < 342
  · let i : Fin 279 := ⟨m-63, by omega⟩
    have hi : 63 + i.val = m := by dsimp [i]; omega
    have hs := small_table i
    rw [hi] at hs
    obtain ⟨hd, _, ht, hmt, hgap⟩ := hs.resolve_left h94
    exact ⟨_, _, hd, ht, hmt, (sum_Ico_eq _ _).symm ▸ hgap⟩
  · let d := ((m-4)/2).sqrt
    let t := m - 2*d^2
    have hd₀ : 13 ≤ d := by
      apply Nat.le_sqrt.mpr
      omega
    have hlow : d^2 ≤ (m-4)/2 := Nat.sqrt_le' _
    have hhi : (m-4)/2 < (d+1)^2 := Nat.lt_succ_sqrt' _
    have ht₀ : 4 ≤ t := by dsimp [t]; omega
    have hmt : m = t + 2*d^2 := by dsimp [t]; omega
    have hd₁ : d ≤ 141 := by
      by_contra! h
      have hsq : (142 : ℕ)^2 ≤ d^2 := by
        simp only [sq]
        exact Nat.mul_self_le_mul_self (by omega)
      norm_num at hsq
      omega
    have ht₁ : t ≤ 4*d+5 := by
      rw [add_sq] at hhi
      omega
    have ht₂ : 20*t ≤ 3*m := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd₀
      rw [hj] at ht₁ hmt
      nlinarith only [ht₁, hmt, Nat.zero_le j, Nat.zero_le (j^2)]
    refine ⟨d, t, by omega, by omega, hmt, ?_⟩
    let i : Fin 567 := ⟨t-4, by omega⟩
    have hi : i.val+4=t := by dsimp [i]; omega
    have hup := upper_table i
    rw [hi, ← sum_Ico_eq] at hup
    apply lt_of_le_of_lt _ hup
    apply Finset.sum_le_sum
    intro r _
    exact bad_le_upper (by omega) hmt ht₂

end SlowJacobiFinite

namespace SlowJacobi
open Finset

private theorem large_parameters (m : ℕ) (hm : 40000 ≤ m) :
    ∃ d t : ℕ, 0 < d ∧ 20000 ≤ t ∧ m = t+2*d^2 ∧ 19*m ≤ 20*(2*d)^2 := by
  let d := m.sqrt / 2
  have hs : 200 ≤ m.sqrt := Nat.le_sqrt'.mpr (by simpa using hm)
  have h0 : 100 ≤ d := by dsimp [d]; omega
  have h1 : 2*d ≤ m.sqrt := by dsimp [d]; omega
  have h2 : m.sqrt+1 ≤ 2*d+2 := by dsimp [d]; omega
  have hb := (Nat.pow_le_pow_left h1 2).trans (Nat.sqrt_le' m)
  have hc := (Nat.lt_succ_sqrt' m).trans_le (Nat.pow_le_pow_left h2 2)
  have hd : 2*d^2 ≤ m := by nlinarith
  refine ⟨d, m-2*d^2, by omega, ?_, ?_, ?_⟩
  · have : 2*(2*d^2) ≤ m := by nlinarith
    omega
  · omega
  · nlinarith [Nat.mul_le_mul h0 (by omega : 1 ≤ d)]

private theorem round_cost (t m b r : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hbm : 19*m ≤ 20*b^2) :
    (badCount t m b r : ℝ) ≤
      ((r:ℝ)^2/(4*t)-9/80) + 1 - Int.fract ((r:ℝ)^2/(4*t)-9/80) := by
  let x : ℝ := (r:ℝ)^2/(4*t)-9/80
  change _ ≤ x + 1 - Int.fract x
  rw [Int.fract]
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  suffices H : ((badCount t m b r : ℕ):ℤ) ≤ ⌊x⌋ + 1 by
    have := (Int.cast_le (R:=ℝ)).mpr H
    push_cast at this
    linarith
  by_cases hb : badCount t m b r = 0
  · rw [hb]
    have hx : -1 ≤ x := by
      dsimp [x]
      have : 0 ≤ (r:ℝ)^2/(4*t) := by positivity
      linarith
    have fl := (Int.le_floor.mpr (by simpa using hx) : (-1:ℤ) ≤ ⌊x⌋)
    omega
  · let N := badCount t m b r - 1
    have hn : N < badCount t m b r := by dsimp [N]; omega
    have h := (bad_iff_lt_badCount (t:ℤ) m b r N (by exact_mod_cast ht)
      (by exact_mod_cast hm)).mpr hn
    have hbI : (19:ℤ)*m ≤ 20*(b:ℤ)^2 := by exact_mod_cast hbm
    have htI : 0 < (t:ℤ) := by exact_mod_cast ht
    have hmI : 0 < (m:ℤ) := by exact_mod_cast hm
    have hh : 2*(m:ℤ)*(80*(4*(t:ℤ)*(N:ℤ) - (r:ℤ)^2)+36*t) < 0 := by
      nlinarith only [h, sq_nonneg (oddDistance (t:ℤ) ((b:ℤ)*r)),
        mul_le_mul_of_nonneg_left hbI htI.le]
    have hnI : 80*(4*(t:ℤ)*(N:ℤ) - (r:ℤ)^2)+36*t < 0 :=
      neg_of_mul_neg_right hh (by positivity)
    have hnR : 80*(4*(t:ℝ)*(N:ℝ) - (r:ℝ)^2)+36*t < 0 := by exact_mod_cast hnI
    have hnX : (N:ℝ) ≤ x := by
      dsimp [x]
      apply le_of_lt
      apply (lt_sub_iff_add_lt).2
      apply (lt_div_iff₀ (by positivity : 0 < 4*(t:ℝ))).2
      linarith
    have fl := (Int.le_floor.mpr (by exact_mod_cast hnX) : (N:ℤ) ≤ ⌊x⌋)
    dsimp [N] at fl
    omega

private theorem sum_squares (t : ℕ) (ht : 0 < t) :
    (∑ r ∈ Ico 1 t, (r:ℝ)^2) = (t:ℝ)*(t-1)*(2*t-1)/6 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; norm_num
    · rw [sum_Ico_succ_top (by omega : 1 ≤ t), ih (by omega)]
      push_cast
      ring

private theorem dim_bound (t : ℕ) (ht : 2 ≤ t) :
    (t+2:ℝ)^2/12-3/2 ≤ (((((t+2)^2+6)/12-1 : ℕ)):ℝ) := by
  have hpos : 12 ≤ (t+2)^2+6 := by nlinarith
  have hq : (t+2)^2+6 ≤ 12*(((t+2)^2+6)/12-1)+23 := by omega
  have H := (Nat.cast_le (α:=ℝ)).mpr hq
  push_cast only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at H
  linarith
theorem large_gap (m : ℕ) (hm : 40000 ≤ m)
    (hround : ∀ (t : ℕ), 0 < t → ∀ a : ℝ,
      11/24*((t:ℝ)-1)-3*Real.sqrt t-3 ≤
        ∑ r ∈ Ico 1 t, Int.fract ((r:ℝ)^2/(4*(t:ℝ))-a)) :
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Ico 1 t, badCount t m (2*d) r) < ((t+2)^2+6)/12-1 := by
  obtain ⟨d,t,hd,ht,hmt,hbm⟩ := large_parameters m hm
  refine ⟨d,t,hd,by omega,hmt,?_⟩
  have ht0 : 0 < t := by omega
  have htm : (20000:ℝ) ≤ t := by exact_mod_cast ht
  have htp : 0 < (t:ℝ) := by positivity
  let x (r : ℕ) : ℝ := (r:ℝ)^2/(4*t)-9/80
  have hcost : (∑ r ∈ Ico 1 t, (badCount t m (2*d) r : ℝ)) ≤
      ∑ r ∈ Ico 1 t, (x r + 1 - Int.fract (x r)) :=
    sum_le_sum fun r _ => round_cost t m (2*d) r ht0 (by omega) hbm
  have hfract := hround t ht0 (9/80)
  change _ ≤ ∑ r ∈ Ico 1 t, Int.fract (x r) at hfract
  have hc : ((Ico 1 t).card:ℝ) = t-1 := by
    simp only [Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 1 ≤ t)]
    norm_num
  have hs : (∑ r ∈ Ico 1 t, x r) =
      ((t:ℝ)-1)*(2*t-1)/24 - ((t:ℝ)-1)*(9/80) := by
    simp only [x, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, hc, sum_squares t ht0]
    field_simp
    ring
  rw [sum_sub_distrib, sum_add_distrib, hs, sum_const, nsmul_eq_mul, hc, mul_one] at hcost
  have hdim := dim_bound t (by omega)
  have hr : 140 ≤ Real.sqrt (t:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsqt := Real.sq_sqrt (show (0:ℝ) ≤ t by positivity)
  have hmargin : 0 < 7*(t:ℝ)/240-3*Real.sqrt t-4 := by
    nlinarith only [hr, hsqt, mul_self_nonneg (Real.sqrt t-140)]
  have hall : (∑ r ∈ Ico 1 t, (badCount t m (2*d) r : ℝ)) <
      (((((t+2)^2+6)/12-1 : ℕ)):ℝ) := by
    nlinarith only [hcost,hfract,hdim,hmargin]
  exact_mod_cast hall

end SlowJacobi

theorem _root_.OMA.JacobiH1Proof : OMA.R_arxiv_2011_02611_R1.H1 := by
  intro m hm h62 h94
  by_cases h : m < 40000
  · simpa [SlowJacobiFinite.bad, SlowJacobiFinite.dim, Nat.cast_mul] using
      SlowJacobiFinite.finite_witness m hm h62 h94 h
  · simpa [SlowJacobi.badCount, SlowJacobi.oddDistance, Nat.cast_mul] using
      SlowJacobi.large_gap m (by omega) SlowJacobiFourier.rounding

end JacobiDimensionCount

-- Source: proofs/arxiv-2011.02611.R1.H2.lean
-- Credit: @JohannesDav

section
/- Analytic odd Jacobi generator of weight −1 and index 2.
We use the odd-theta convention whose first Fourier row is y−y⁻¹. -/

noncomputable section
namespace SlowJacobi.AnalyticG
open Complex
open scoped Real

def e (w : ℂ) : ℂ := Complex.exp (2*Real.pi*I*w)

private theorem AnalyticG_e_add (x y : ℂ) : e (x+y) = e x * e y := by
  simp only [e,mul_add,Complex.exp_add]

private theorem AnalyticG_e_int (j : ℤ) : e (j:ℂ) = 1 := by
  simpa only [e,mul_comm _ (j:ℂ)] using Complex.exp_int_mul_two_pi_mul_I j

private theorem AnalyticG_e_period (w : ℂ) (j : ℤ) : e (w+j) = e w := by rw [AnalyticG_e_add,AnalyticG_e_int,mul_one]

private theorem AnalyticG_e_ne (w : ℂ) : e w ≠ 0 := Complex.exp_ne_zero _

def phase (τ z : ℂ) (j : ℤ) : ℂ :=
  ((2*(j:ℂ)+1)^2/8)*τ+(2*(j:ℂ)+1)*z+(j:ℂ)/2

def odd (τ z : ℂ) : ℂ :=
  e (τ/8+z)*jacobiTheta₂ (2*z+(τ+1)/2) τ

def generator (τ z : ℂ) : ℂ := odd τ z / ModularForm.eta τ ^ 3

theorem odd_hasSum (τ z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun j : ℤ => e (phase τ z j)) (odd τ z) := by
  apply ((hasSum_jacobiTheta₂_term (2*z+(τ+1)/2) hτ).mul_left (e (τ/8+z))).congr_fun
  intro j
  simp only [e,phase,jacobiTheta₂_term,← Complex.exp_add]
  congr 1
  ring

/-- The elliptic law follows by reindexing the odd theta series by 2u. -/
theorem generator_elliptic (τ z : ℂ) (hτ : 0 < τ.im) (u v : ℤ) :
    generator τ (z+(u:ℂ)*τ+v) =
      e (-2*((u:ℂ)^2*τ+2*u*z))*generator τ z := by
  suffices he : odd τ (z+(u:ℂ)*τ+v) = e (-2*((u:ℂ)^2*τ+2*u*z))*odd τ z by
    unfold generator
    rw [he,mul_div_assoc]
  rw [← (odd_hasSum _ _ hτ).tsum_eq,← (odd_hasSum _ z hτ).tsum_eq,← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (2*u)).tsum_eq]
  apply tsum_congr
  intro j
  rw [Equiv.coe_addRight,← AnalyticG_e_add]
  have he : phase τ (z+(u:ℂ)*τ+v) j =
      -2*((u:ℂ)^2*τ+2*u*z)+phase τ z (j+2*u) + (((2*j+1)*v-u:ℤ):ℂ) := by
    unfold phase
    push_cast
    ring
  rw [he,AnalyticG_e_period]

theorem generator_holomorphic :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => generator p.1 p.2) {p | 0 < p.1.im} := by
  intro p hp
  apply DifferentiableAt.differentiableWithinAt
  unfold generator odd
  have hθ := (hasFDerivAt_jacobiTheta₂ (2*p.2+(p.1+1)/2) hp).differentiableAt
  have hcomp : DifferentiableAt ℂ
      (fun q : ℂ × ℂ => (2*q.2+(q.1+1)/2,q.1)) p := by fun_prop
  have hη := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp p
    (differentiableAt_fst (𝕜:=ℂ) (p:=p))
  have he : DifferentiableAt ℂ (fun q : ℂ × ℂ => e (q.1/8+q.2)) p := by unfold e; fun_prop
  have hInv := (hη.pow 3).inv (pow_ne_zero _ (ModularForm.eta_ne_zero hp))
  have hgoal := (he.mul (hθ.comp p hcomp)).mul hInv
  simpa only [Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,Function.comp_apply,div_eq_mul_inv] using! hgoal

private theorem AnalyticG_two_tri (j : ℤ) : 2*(j*(j+1)/2)=j*(j+1) := by
  have h := Int.two_dvd_mul_add_one j
  omega

theorem odd_T (τ z : ℂ) (hτ : 0 < τ.im) : odd (τ+1) z = e (1/8)*odd τ z := by
  rw [← (odd_hasSum _ _ (by simpa using hτ : 0 < (τ+1).im)).tsum_eq,
      ← (odd_hasSum _ z hτ).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← AnalyticG_e_add]
  have hj : 2*(((j*(j+1)/2:ℤ):ℂ)) = (j:ℂ)*(j+1) := by exact_mod_cast AnalyticG_two_tri j
  have he : phase (τ+1) z j = 1/8+phase τ z j + ((j*(j+1)/2:ℤ):ℂ) := by
    unfold phase
    linear_combination -hj/2
  rw [he,AnalyticG_e_period]

theorem eta_T (τ : ℂ) : ModularForm.eta (τ+1) = e (1/24)*ModularForm.eta τ := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 1 (τ+1) = Function.Periodic.qParam 1 τ := by
    change exp (2*Real.pi*I*(τ+1)/1) = exp (2*Real.pi*I*τ/1)
    simpa [e] using AnalyticG_e_period τ 1
  simp only [ModularForm.eta_q,hq]
  have he : Function.Periodic.qParam 24 (τ+1) = e (1/24)*Function.Periodic.qParam 24 τ := by
    unfold Function.Periodic.qParam e
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he,mul_assoc]

theorem generator_T (τ z : ℂ) (hτ : 0 < τ.im) : generator (τ+1) z = generator τ z := by
  unfold generator
  rw [odd_T τ z hτ,eta_T,mul_pow]
  have he : e (1/24)^3 = e (1/8) := by
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,mul_div_mul_left _ _ (AnalyticG_e_ne _)]

private theorem AnalyticG_quarter_phase : e (-1/4) = -I := by
  unfold e
  rw [show 2*(Real.pi:ℂ)*I*(-1/4) = -(Real.pi/2*I) by ring,Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I,Complex.inv_I]

private theorem AnalyticG_sqrt_factor {τ : ℂ} (hτ : 0 < τ.im) :
    (-I*τ)^(1/2:ℂ) = (Complex.sqrt I)⁻¹ * Complex.sqrt τ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hl : Complex.log (-I*τ) = Complex.log (-I)+Complex.log τ := by
    apply (Complex.log_mul_eq_add_log_iff (neg_ne_zero.mpr I_ne_zero) hτ0).mpr
    rw [Complex.arg_neg_I]
    have := Complex.arg_nonneg_iff.mpr hτ.le
    have := Complex.arg_le_pi τ
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0),
    sqrt_eq_exp I_ne_zero,sqrt_eq_exp hτ0,← Complex.exp_neg,← Complex.exp_add,
    hl,Complex.log_neg_I,Complex.log_I]
  congr 1
  ring

/-- The S transformation of the odd numerator, in the same square-root branch as eta. -/
theorem odd_S (τ z : ℂ) (hτ : 0 < τ.im) :
    odd (-1/τ) (z/τ) = -I * (-I*τ)^(1/2:ℂ) * e (2*z^2/τ) * odd τ z := by
  let A := 2*z+(τ-1)/2
  let K := (-I*τ)^(1/2:ℂ)
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hK : K ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0))
  have he := jacobiTheta₂_functional_equation A τ
  have hc : Complex.exp (-(Real.pi:ℂ)*I*A^2/τ) = e (-(A^2/(2*τ))) := by
    unfold e
    congr 1
    field_simp
  change jacobiTheta₂ A τ = 1/K*_ * jacobiTheta₂ (A/τ) (-1/τ) at he
  rw [hc] at he
  have he' : jacobiTheta₂ (A/τ) (-1/τ) = K * e (A^2/(2*τ))*jacobiTheta₂ A τ := by
    rw [he]
    have hc : e (A^2/(2*τ))*e (-(A^2/(2*τ))) = 1 := by rw [← AnalyticG_e_add]; simp [e]
    calc
      _ = (K*(1/K))*(e (A^2/(2*τ))*e (-(A^2/(2*τ))))*jacobiTheta₂ (A/τ) (-1/τ) := by simp [hc,hK]
      _ = _ := by ring
  unfold odd
  rw [show 2*(z/τ)+(-1/τ+1)/2=A/τ by dsimp [A]; field_simp; ring]
  rw [he',show 2*z+(τ+1)/2=A+1 by dsimp [A];ring,jacobiTheta₂_add_left]
  have eident : e (-1/τ/8+z/τ)*e (A^2/(2*τ)) =
      -I*e (2*z^2/τ)*e (τ/8+z) := by
    rw [← AnalyticG_quarter_phase,← AnalyticG_e_add,← AnalyticG_e_add,← AnalyticG_e_add]
    congr 1
    dsimp [A]
    field_simp
    ring
  change _ = -I*K*_ * _
  linear_combination (K*jacobiTheta₂ A τ)*eident

theorem generator_S (τ z : ℂ) (hτ : 0 < τ.im) :
    generator (-1/τ) (z/τ) = τ⁻¹ * e (2*z^2/τ) * generator τ z := by
  let K := (-I*τ)^(1/2:ℂ)
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have heta : ModularForm.eta (-1/τ) = K * ModularForm.eta τ := by
    change _ = (-I*τ)^(1/2:ℂ)*_
    rw [AnalyticG_sqrt_factor hτ,mul_assoc]
    exact ModularForm.eta_comp_eq_csqrt_I_inv hτ
  have hs : K^2 = -I*τ := by
    dsimp [K]; rw [← Complex.cpow_mul_nat]; norm_num
  have hK : K ≠ 0 := fun h => by rw [h,zero_pow (by decide)] at hs; exact
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0) hs.symm
  unfold generator
  rw [odd_S τ z hτ,heta]
  change -I*K*_ * _ / (K * _)^3 = _
  field_simp [hK,hτ0,ModularForm.eta_ne_zero hτ]
  linear_combination -(e (2*z^2/τ) * odd τ z)*hs

section Modular
open UpperHalfPlane hiding I
open MatrixGroups EisensteinSeries ModularForm

private def AnalyticG_pull (k : ℤ) (m : ℂ) (γ : SL(2,ℤ)) (f : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :=
  (denom γ τ)^(-k) * Complex.exp (-m*z^2*D2 γ τ) * f (γ • τ) (z / denom γ τ)

private lemma AnalyticG_pull_one (k : ℤ) (m : ℂ) (f : ℍ → ℂ → ℂ) : AnalyticG_pull k m 1 f = f := by
  funext τ z
  simp [AnalyticG_pull]

private lemma AnalyticG_pull_mul (k : ℤ) (m : ℂ) (g h : SL(2,ℤ)) (f : ℍ → ℂ → ℂ) :
    AnalyticG_pull k m (g*h) f = AnalyticG_pull k m h (AnalyticG_pull k m g f) := by
  funext τ z
  have hj : denom (g*h : SL(2,ℤ)) τ = denom g (h • τ : ℍ) * denom h τ := by
    simpa [σ] using denom_cocycle_σ (g:GL (Fin 2) ℝ) (h:GL (Fin 2) ℝ) τ
  have hd := congrFun (D2_mul g h) τ
  rw [Pi.add_apply,SL_slash_apply] at hd
  have H : -m*z^2*D2 (g*h) τ = -m*z^2*D2 h τ + -m*(z/denom h τ)^2*D2 g (h • τ) := by
    rw [hd]
    simp only [Int.reduceNeg,zpow_neg,zpow_ofNat]
    ring
  simp only [AnalyticG_pull,hj,H,Complex.exp_add,mul_zpow,mul_smul]
  rw [show z / (denom g (h • τ : ℍ) * denom h τ) = z/denom h τ/denom g (h • τ : ℍ) by ring]
  ring

/-- The two elementary modular transformations imply the full integral modular law
for any weight and index. -/
theorem modular_of_S_T (k : ℤ) (m : ℂ) (f : ℍ → ℂ → ℂ)
    (hS : ∀ τ z, f (ModularGroup.S • τ) (z/(τ:ℂ)) =
      (τ:ℂ)^k*e (m*z^2/τ)*f τ z)
    (hT : ∀ τ z, f (ModularGroup.T • τ) z = f τ z)
    (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) :
    f (g • τ) (z/denom g τ) = (denom g τ)^k*e (m*(g 1 0)*z^2/denom g τ)*f τ z := by
  have hSf : AnalyticG_pull k m ModularGroup.S f = f := by
    funext τ z
    simp only [AnalyticG_pull,ModularGroup.denom_S,D2_S,hS,e]
    have he : -m*z^2*(2*(Real.pi:ℂ)*I/τ) = -(2*Real.pi*I*(m*z^2/τ)) := by ring
    rw [he,Complex.exp_neg,zpow_neg]
    field_simp [τ.ne_zero]
  have hTf : AnalyticG_pull k m ModularGroup.T f = f := by
    funext τ z
    have hd : denom ModularGroup.T τ = 1 := by rw [ModularGroup.denom_apply]; norm_num [ModularGroup.T]
    simp only [AnalyticG_pull,D2_T,Pi.zero_apply,hd,one_zpow,mul_zero,Complex.exp_zero,mul_one,div_one,one_mul,hT]
  have hg : g ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  have hall : AnalyticG_pull k m g f = f := by
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      rcases (show a=ModularGroup.S ∨ a=ModularGroup.T by simpa using ha) with rfl|rfl
      · exact hSf
      · exact hTf
    | one => exact AnalyticG_pull_one _ _ _
    | mul g h _ _ ig ih => rw [AnalyticG_pull_mul,ig,ih]
    | inv g _ ig =>
      have H := AnalyticG_pull_mul k m g g⁻¹ f
      rw [mul_inv_cancel,AnalyticG_pull_one,ig] at H
      exact H.symm
  have H := congrFun (congrFun hall τ) z
  change (denom g τ)^(-k) * Complex.exp (-m*z^2*D2 g τ) * _ = _ at H
  have HE : -m*z^2*D2 g τ = -(2*Real.pi*I*(m*(g 1 0)*z^2/denom g τ)) := by
    unfold D2
    ring
  rw [HE,Complex.exp_neg,zpow_neg] at H
  unfold e
  rw [← H]
  field_simp [denom_ne_zero g τ]

theorem generator_modular (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) :
    generator (g • τ : ℍ) (z/denom g τ) =
      (denom g τ)⁻¹*e (2*(g 1 0)*z^2/denom g τ)*generator τ z := by
  rw [← zpow_neg_one]
  refine modular_of_S_T (-1) 2 (fun τ => generator τ) ?_ ?_ g τ z
  · intro τ z
    rw [modular_S_smul]
    simpa only [neg_div,one_div,inv_neg,zpow_neg_one] using generator_S τ z τ.im_pos
  · intro τ z
    rw [modular_T_smul]
    simpa [coe_vadd,add_comm] using generator_T τ z τ.im_pos

end Modular

end SlowJacobi.AnalyticG
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticG
open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

def euler (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(n+1))
def etaScalar (q : ℂ) : ℂ := (euler q ^ 3)⁻¹
def etaCoeff (n : ℕ) : ℂ := (n.factorial:ℂ)⁻¹ * iteratedDeriv n etaScalar 0
def tri (j : ℤ) := j*(j+1)/2

private theorem AnalyticGFourier_nonzero_euler {q : ℂ} (hq : ‖q‖ < 1) : euler q ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f:=fun n : ℕ => -q^(n+1)) ?_ ?_
  · intro n h
    have h' : q^(n+1) = 1 := by linear_combination -h
    have hh := pow_lt_one₀ (norm_nonneg q) hq (show n+1 ≠ 0 by omega)
    rw [← norm_pow,h',norm_one] at hh
    exact hh.false
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)

theorem analytic_etaScalar :
    DifferentiableOn ℂ etaScalar (Metric.ball (0:ℂ) 1) := by
  apply (ModularForm.differentiableOn_tprod_one_sub_pow.pow 3).inv
  intro q hq
  exact pow_ne_zero _ (AnalyticGFourier_nonzero_euler (by simpa using hq))

theorem etaCoeff_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => etaCoeff n*q^n) (etaScalar q) := by
  apply (Complex.hasSum_taylorSeries_on_ball analytic_etaScalar (by simpa using hq)).congr_fun
  intro n
  simp [etaCoeff]
  ring

theorem etaCoeff_zero : etaCoeff 0 = 1 := by simp [etaCoeff,etaScalar,euler]

theorem phase_add (x y : ℂ) : e (x+y)=e x*e y := by simp [e,mul_add,Complex.exp_add]
private theorem AnalyticGFourier_phase_int (j : ℤ) : e (j:ℂ)=1 := by
  simpa only [e,mul_comm _ (j:ℂ)] using Complex.exp_int_mul_two_pi_mul_I j

theorem theta_sign (j : ℤ) : e ((j:ℂ)/2) = if j%2=0 then 1 else -1 := by
  have hj : j = 2*(j/2)+(j%2) := by omega
  by_cases h : j%2=0
  · have hj' : (j:ℂ)/2=((j/2:ℤ):ℂ) := by
      have h' : j=2*(j/2) := by omega
      exact (div_eq_iff (by norm_num)).mpr (by exact_mod_cast (by omega : j=j/2*2))
    rw [if_pos h,hj',AnalyticGFourier_phase_int]
  · have h1 : j=2*(j/2)+1 := by omega
    have h1' : (j:ℂ) = 2*((j/2:ℤ):ℂ)+1 := by exact_mod_cast h1
    rw [if_neg h,show (j:ℂ)/2=((j/2:ℤ):ℂ)+1/2 by linear_combination h1'/2,phase_add,AnalyticGFourier_phase_int,one_mul]
    unfold e
    rw [show 2*(Real.pi:ℂ)*I*(1/2)=Real.pi*I by ring,exp_pi_mul_I]

theorem e_nat_mul (n : ℕ) (w : ℂ) : e ((n:ℂ)*w)=e w^n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem AnalyticGFourier_e_ne_zero (w : ℂ) : e w ≠ 0 := Complex.exp_ne_zero _

theorem eta_factor (τ : ℂ) : ModularForm.eta τ ^ 3 = e (τ/8)*euler (e τ)^3 := by
  have he : ModularForm.eta τ = e (τ/24)*euler (e τ) := by
    unfold ModularForm.eta euler ModularForm.eta_q Function.Periodic.qParam e
    push_cast
    rw [div_one]
    congr 2
    ring
  rw [he,mul_pow,← e_nat_mul]
  congr 2
  push_cast
  ring

theorem norm_e_lt (τ : ℂ) (hτ : 0 < τ.im) : ‖e τ‖ < 1 := by
  simpa only [e] using norm_exp_two_pi_I_lt_one ⟨τ,hτ⟩

set_option maxHeartbeats 600000 in
/-- Unconditional double Fourier expansion of the normalized theta generator.
Both the power series for the inverse eta product and its constant term are verified. -/
theorem generator_fourier (τ z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun p : ℤ × ℕ => (if p.1%2=0 then (1:ℂ) else -1) * etaCoeff p.2 *
      e (((tri p.1:ℂ)+(p.2:ℂ))*τ+(2*(p.1:ℂ)+1)*z)) (generator τ z) := by
  let f (j : ℤ) := (if j%2=0 then (1:ℂ) else -1) * e ((tri j:ℂ)*τ+(2*(j:ℂ)+1)*z)
  have hf : HasSum f (odd τ z / e (τ/8)) := by
    apply ((odd_hasSum τ z hτ).div_const (e (τ/8))).congr_fun
    intro j
    have hj : 2*((tri j:ℤ):ℂ) = (j:ℂ)*(j+1) := by
      have hd := Int.two_dvd_mul_add_one j
      exact_mod_cast (by unfold tri; omega : 2*tri j=j*(j+1))
    have ph : phase τ z j = τ/8 + ((j:ℂ)/2 + ((tri j:ℂ)*τ+(2*(j:ℂ)+1)*z)) := by
      unfold phase
      linear_combination -τ*hj/2
    symm
    change e (phase τ z j)/e (τ/8) = _
    rw [ph,phase_add,phase_add,theta_sign]
    unfold f
    field_simp [AnalyticGFourier_e_ne_zero]
  have ha := etaCoeff_hasSum (e τ) (norm_e_lt τ hτ)
  let g (n : ℕ) := etaCoeff n * e τ ^ n
  have ha' : HasSum g (etaScalar (e τ)) := ha
  have hfn : Summable (fun j : ℤ => ‖f j‖) := summable_norm_iff.mpr hf.summable
  have hgn : Summable (fun n : ℕ => ‖g n‖) := summable_norm_iff.mpr ha'.summable
  have hp : Summable (fun p : ℤ×ℕ => f p.1 * g p.2) := summable_mul_of_summable_norm hfn hgn
  have hh := hf.mul ha' hp
  have he : odd τ z/e (τ/8)*etaScalar (e τ) = generator τ z := by
    rw [generator,eta_factor,etaScalar]
    ring
  rw [he] at hh
  apply hh.congr_fun
  rintro ⟨j,n⟩
  dsimp only [f,g,Int.cast_ofNat]
  rw [← e_nat_mul]
  rw [show (((tri j:ℂ)+(n:ℂ))*τ+(2*(j:ℂ)+1)*z) =
    (tri j:ℂ)*τ+(2*(j:ℂ)+1)*z + (n:ℂ)*τ by ring,phase_add]
  ring

end SlowJacobi.AnalyticG
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticG
open Complex

/-- The coefficient formula used in the Keller–Quinones reduction. Nonnegative
e is the scalar eta degree and j is the odd theta summation variable. -/
def productCoeff (d : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ) (N L : ℤ) : ℂ :=
  ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) *
    (let k := N-tri j
     ∑ h ∈ Finset.range (k.toNat+1), a h*f (k-h) (L-d*(2*j+1)))

private def AnalyticGProduct_move (d : ℕ) : ((ℤ×ℤ)×(ℤ×ℕ)) ≃ ((ℤ×ℕ)×(ℤ×ℤ)) where
  toFun p := (p.2,(p.1.1-tri p.2.1-p.2.2,p.1.2-d*(2*p.2.1+1)))
  invFun p := ((p.2.1+tri p.1.1+p.1.2,p.2.2+d*(2*p.1.1+1)),p.1)
  left_inv := by rintro ⟨⟨N,L⟩,⟨j,h⟩⟩; simp; ring
  right_inv := by rintro ⟨⟨j,h⟩,⟨N,L⟩⟩; simp; ring

/-- An arbitrary weak Fourier expansion multiplied by the analytic theta/eta
generator evaluated at dz has the exact triangular convolution above. All
rearrangements take place in unconditionally summable complex families. -/
theorem product_fourier (d : ℕ) (f : ℤ → ℤ → ℂ) (v τ z : ℂ) (hτ : 0<τ.im)
    (weak : ∀ k L, k<0 → f k L=0)
    (hf : HasSum (fun q : ℤ×ℤ => f q.1 q.2 * e ((q.1:ℂ)*τ+(q.2:ℂ)*z)) v) :
    HasSum (fun q : ℤ×ℤ => productCoeff d etaCoeff f q.1 q.2 *
      e ((q.1:ℂ)*τ+(q.2:ℂ)*z)) (generator τ (d*z)*v) := by
  let θ (p : ℤ×ℕ) := (if p.1%2=0 then (1:ℂ) else -1)*etaCoeff p.2*
    e (((tri p.1:ℂ)+(p.2:ℂ))*τ+(2*(p.1:ℂ)+1)*(d*z))
  let F (q : ℤ×ℤ) := f q.1 q.2*e ((q.1:ℂ)*τ+(q.2:ℂ)*z)
  have hθ : HasSum θ (generator τ (d*z)) := generator_fourier _ _ hτ
  have hF : HasSum F v := hf
  have hp : Summable (fun i : (ℤ×ℕ)×(ℤ×ℤ) => θ i.1 * F i.2) :=
    summable_mul_of_summable_norm (summable_norm_iff.mpr hθ.summable) (summable_norm_iff.mpr hF.summable)
  let moved (p : (ℤ×ℤ)×(ℤ×ℕ)) := θ ((AnalyticGProduct_move d p).1)*F ((AnalyticGProduct_move d p).2)
  have hr : HasSum moved (generator τ (d*z)*v) := (AnalyticGProduct_move d).hasSum_iff.mpr (hθ.mul hF hp)
  have inner (N L j : ℤ) (h : ℕ) :
      moved ((N,L),(j,h)) = (if j%2=0 then (1:ℂ) else -1) *
      (etaCoeff h*f (N-tri j-h) (L-d*(2*j+1))) * e ((N:ℂ)*τ+(L:ℂ)*z) := by
    dsimp only [moved,θ,F,AnalyticGProduct_move,Equiv.coe_fn_mk]
    have eadd : e (((tri j:ℂ)+(h:ℂ))*τ+(2*(j:ℂ)+1)*(d*z)) *
        e (((N-tri j-h:ℤ):ℂ)*τ+((L-d*(2*j+1):ℤ):ℂ)*z) = e ((N:ℂ)*τ+(L:ℂ)*z) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    rw [← eadd]
    ring
  apply hr.prod_fiberwise
  rintro ⟨N,L⟩
  apply (hr.summable.prod_factor (N,L)).hasSum_iff.mpr
  rw [Summable.tsum_prod (hr.summable.prod_factor (N,L)),productCoeff,← tsum_mul_right]
  apply tsum_congr
  intro j
  simp_rw [inner]
  rw [tsum_mul_right,tsum_mul_left]
  congr 2
  apply tsum_eq_sum
  intro h hh
  have hh' : (N-tri j).toNat+1 ≤ h := by simpa using hh
  rw [weak _ _ (by omega),mul_zero]

end SlowJacobi.AnalyticG
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticG
open Complex MeasureTheory UnitAddTorus
open scoped Real InnerProductSpace

abbrev FourierExpansion (F : ℂ → ℂ → ℂ) (c : ℤ → ℤ → ℂ) : Prop :=
  ∀ τ z : ℂ, 0 < τ.im → HasSum
    (fun p : ℤ×ℤ => c p.1 p.2 * e ((p.1:ℂ)*τ+(p.2:ℂ)*z)) (F τ z)

private def AnalyticGCoefficients_freq (p : ℤ×ℤ) : Fin 2 → ℤ := ![p.1,p.2]

private theorem AnalyticGCoefficients_freq_inj : Function.Injective AnalyticGCoefficients_freq := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private theorem AnalyticGCoefficients_mono_eq (p : ℤ×ℤ) (x y : ℝ) :
    mFourier (AnalyticGCoefficients_freq p) ![(x:UnitAddCircle),(y:UnitAddCircle)] =
      e ((p.1:ℂ)*x+(p.2:ℂ)*y) := by
  simp only [mFourier,AnalyticGCoefficients_freq,ContinuousMap.coe_mk,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [e,← exp_add]
  congr 1
  ring

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem AnalyticGCoefficients_torus_zero (a : ℤ×ℤ → ℂ) (ha : Summable a)
    (h : ∀ x y : ℝ, HasSum (fun p : ℤ×ℤ => a p * e ((p.1:ℂ)*x+(p.2:ℂ)*y)) 0) :
    ∀ p, a p=0 := by
  let M (p : ℤ×ℤ) := mFourier (AnalyticGCoefficients_freq p)
  have hs : Summable (fun p : ℤ×ℤ => a p • M p) := by
    apply Summable.of_norm
    simpa only [norm_smul,M,mFourier_norm,mul_one] using ha.norm
  have h0 : ∑' p : ℤ×ℤ, a p • M p = 0 := by
    ext t
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (t 0)
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (t 1)
    have ht : t = ![(x :UnitAddCircle),(y:UnitAddCircle)] := by
      funext i
      fin_cases i
      · exact hx.symm
      · exact hy.symm
    subst t
    have H := (ContinuousMap.evalCLM ℂ ![(x:UnitAddCircle),(y:UnitAddCircle)]).hasSum hs.hasSum
    apply H.unique
    simpa only [map_smul,ContinuousMap.evalCLM_apply,ContinuousMap.zero_apply,M,AnalyticGCoefficients_mono_eq,smul_eq_mul] using h x y
  have hS : HasSum (fun p : ℤ×ℤ => a p • M p) 0 := h0 ▸ hs.hasSum
  let J := ContinuousMap.toLp (E:=ℂ) (α:=UnitAddTorus (Fin 2)) 2 volume ℂ
  have hL : HasSum (fun p : ℤ×ℤ => a p • mFourierLp 2 (AnalyticGCoefficients_freq p)) 0 := by
    simpa only [J,M,map_smul,map_zero] using! J.hasSum hS
  intro p
  have ho := orthonormal_mFourier.comp AnalyticGCoefficients_freq AnalyticGCoefficients_freq_inj
  have hI := (innerSL ℂ (mFourierLp 2 (AnalyticGCoefficients_freq p))).hasSum hL
  have hi : HasSum (fun q : ℤ×ℤ => if p=q then a q else 0) 0 := by
    convert! hI using 1
    · funext q
      simp only [innerSL_apply_apply,inner_smul_right]
      rw [show inner ℂ (mFourierLp 2 (AnalyticGCoefficients_freq p)) (mFourierLp 2 (AnalyticGCoefficients_freq q)) =
          (if p=q then 1 else 0) from orthonormal_iff_ite.mp ho p q]
      split <;> simp
    · simp
  simpa using hi.tsum_eq

/-- Jacobi Fourier coefficients are unique under the project's unconditional HasSum
notion. Restricting to τ=x+i and z=y gives ordinary Fourier series on a compact
two-torus, with a nowhere-zero damping factor. -/
theorem expansion_unique {F : ℂ → ℂ → ℂ} {c d : ℤ → ℤ → ℂ}
    (hc : FourierExpansion F c) (hd : FourierExpansion F d) : c=d := by
  let a (p : ℤ×ℤ) := (c p.1 p.2-d p.1 p.2)*e ((p.1:ℂ)*I)
  have H (x y : ℝ) : HasSum (fun p : ℤ×ℤ => a p*e ((p.1:ℂ)*x+(p.2:ℂ)*y)) 0 := by
    have hz := (hc (x+I) y (by simp)).sub (hd (x+I) y (by simp))
    rw [sub_self] at hz
    apply hz.congr_fun
    intro p
    dsimp only [a]
    have he : e ((p.1:ℂ)*(x+I)+(p.2:ℂ)*y) =
        e (p.1*I)*e ((p.1:ℂ)*x+(p.2:ℂ)*y) := by rw [← phase_add]; congr 1; ring
    rw [he]
    ring
  have ha : Summable a := by simpa [e] using (H 0 0).summable
  funext k L
  have hzero := AnalyticGCoefficients_torus_zero a ha H (k,L)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (exp_ne_zero _))

private def AnalyticGCoefficients_shift (t u : ℤ) : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun p := (p.1+u*p.2+t*u^2,p.2+2*t*u)
  invFun p := (p.1-u*p.2+t*u^2,p.2-2*t*u)
  left_inv := by rintro ⟨k,l⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨k,l⟩; dsimp; congr 1 <;> ring

private def AnalyticGCoefficients_flip : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

theorem coeff_odd {F : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hc : FourierExpansion F c) (odd : ∀ τ z : ℂ, 0<τ.im → F τ (-z) = -F τ z)
    (k l : ℤ) : c k (-l) = -c k l := by
  have H : FourierExpansion F (fun k l => -c k (-l)) := by
    intro τ z hτ
    have h := AnalyticGCoefficients_flip.hasSum_iff.mpr ((hc τ (-z) hτ).neg)
    rw [odd _ _ hτ,neg_neg] at h
    apply h.congr_fun
    rintro ⟨k,l⟩
    dsimp [AnalyticGCoefficients_flip]
    push_cast
    ring_nf
  exact neg_eq_iff_eq_neg.mp (congrFun (congrFun (expansion_unique H hc) k) l)

theorem coeff_translate {F : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ} (t : ℤ)
    (hc : FourierExpansion F c)
    (ell : ∀ τ z : ℂ, 0<τ.im → ∀ u : ℤ,
      F τ (z+(u:ℂ)*τ) = e (-(t:ℂ)*((u:ℂ)^2*τ+2*u*z))*F τ z)
    (k l u : ℤ) : c (k+u*l+t*u^2) (l+2*t*u) = c k l := by
  have H : FourierExpansion F (fun k l => c (k+u*l+t*u^2) (l+2*t*u)) := by
    intro τ z hτ
    let a := (t:ℂ)*((u:ℂ)^2*τ-2*u*z)
    have he : e a * F τ (z+(-u:ℤ)*τ) = F τ z := by
      rw [ell _ _ hτ (-u),← mul_assoc,← phase_add]
      have : a + -(t:ℂ)*(((-u:ℤ):ℂ)^2*τ+2*((-u:ℤ):ℂ)*z) = 0 := by dsimp [a]; push_cast; ring
      rw [this]; simp [e]
    have h := (AnalyticGCoefficients_shift t u).hasSum_iff.mpr ((hc τ (z+(-u:ℤ)*τ) hτ).mul_left (e a))
    rw [he] at h
    apply h.congr_fun
    rintro ⟨k,l⟩
    dsimp [AnalyticGCoefficients_shift]
    have H : a+(((k+u*l+t*u^2:ℤ):ℂ)*τ+((l+2*t*u:ℤ):ℂ)*(z+((-u:ℤ):ℂ)*τ)) =
        (k:ℂ)*τ+(l:ℂ)*z := by dsimp [a];push_cast;ring
    rw [← H,phase_add]
    ring
  exact congrFun (congrFun (expansion_unique H hc) k) l

end SlowJacobi.AnalyticG
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticG
open Complex Filter ModularForm
open UpperHalfPlane hiding I
open scoped Real Topology


abbrev prime (τ : ℂ) : ℂ := deriv (generator τ) 0
private def AnalyticGPrime_sign (j : ℤ) : ℂ := if j%2=0 then 1 else -1
private def AnalyticGPrime_idx (n : ℕ) : ℕ := n*(n+1)/2

private theorem AnalyticGPrime_tri_nonnegative (j : ℤ) : 0 ≤ tri j := by
  apply Int.ediv_nonneg _ (by decide)
  rcases le_or_gt 0 j with h|h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)

private theorem AnalyticGPrime_tri_symm (j : ℤ) : tri (-(j+1)) = tri j := by unfold tri; congr 1; ring

private theorem AnalyticGPrime_idx_cast (n : ℕ) : (tri (n:ℤ)).toNat=AnalyticGPrime_idx n := by
  have h : tri (n:ℤ) = (AnalyticGPrime_idx n:ℤ) := by unfold tri AnalyticGPrime_idx; norm_cast
  simp [h]

private theorem AnalyticGPrime_idx_ge (n : ℕ) : n ≤ AnalyticGPrime_idx n := by
  unfold AnalyticGPrime_idx
  cases n with
  | zero => simp
  | succ n => apply (Nat.le_div_iff_mul_le (by decide)).mpr; nlinarith

private theorem AnalyticGPrime_sign_symm (j : ℤ) : AnalyticGPrime_sign (-(j+1)) = -AnalyticGPrime_sign j := by
  by_cases hj : j%2=0
  · have hh : (-(j+1))%2≠0 := by omega
    simp only [AnalyticGPrime_sign,if_neg hh,if_pos hj]
  · have hh : (-(j+1))%2=0 := by omega
    simp only [AnalyticGPrime_sign,if_pos hh,if_neg hj,neg_neg]

private theorem AnalyticGPrime_phase_at_zero (τ : ℂ) (j : ℤ) :
    e (τ/8) * jacobiTheta₂_term j ((τ+1)/2) τ / ModularForm.eta τ^3 =
    AnalyticGPrime_sign j*(e τ)^(tri j).toNat * etaScalar (e τ) := by
  have hj : 2*((tri j:ℤ):ℂ) = (j:ℂ)*(j+1) := by
    have hd := Int.two_dvd_mul_add_one j
    exact_mod_cast (by unfold tri; omega : 2*tri j=j*(j+1))
  have hN : (((tri j).toNat:ℕ):ℂ)=(tri j:ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (AnalyticGPrime_tri_nonnegative j)
  have he : jacobiTheta₂_term j ((τ+1)/2) τ = e ((j:ℂ)/2+(tri j:ℂ)*τ) := by
    unfold jacobiTheta₂_term e
    congr 1
    linear_combination (-(Real.pi:ℂ)*I*τ)*hj
  rw [he,phase_add,theta_sign,← e_nat_mul,hN,eta_factor]
  unfold etaScalar AnalyticGPrime_sign
  have hE : e (τ/8) ≠ 0 := exp_ne_zero _
  field_simp [hE]

private theorem AnalyticGPrime_derivative_series (τ : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun j : ℤ => (2*(Real.pi:ℂ)*I)*etaScalar (e τ)*(2*(j:ℂ)+1)*AnalyticGPrime_sign j*(e τ)^(tri j).toNat)
      (prime τ) := by
  let A := (τ+1)/2
  let C := e (τ/8)
  let θ := jacobiTheta₂ A τ
  let θ' := jacobiTheta₂' A τ
  have hF : HasDerivAt (fun z : ℂ => e (τ/8+z)) (C*(2*(Real.pi:ℂ)*I)) 0 := by
    unfold C e
    simpa [mul_comm] using ((hasDerivAt_const 0 (τ/8)).add (hasDerivAt_id 0)).const_mul (2*(Real.pi:ℂ)*I) |>.cexp
  have hL : HasDerivAt (fun z : ℂ => 2*z+A) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul 2).add_const A
  have hθ : HasDerivAt (fun z : ℂ => jacobiTheta₂ (2*z+A) τ) (θ'*2) 0 := by
    have h := (hasDerivAt_jacobiTheta₂_fst (2*0+A) hτ).comp 0 hL
    simpa [θ',Function.comp_def] using! h
  have h0 : prime τ = (C*(2*(Real.pi:ℂ)*I)*θ+C*(θ'*2))/ModularForm.eta τ^3 := by
    change deriv (fun z => e (τ/8+z)*jacobiTheta₂ (2*z+A) τ / ModularForm.eta τ^3) 0 = _
    simpa only [Pi.mul_apply,A,C,θ,θ',mul_zero,zero_add,add_zero] using!
      ((hF.mul hθ).div_const (ModularForm.eta τ^3)).deriv
  rw [h0]
  have H := (((hasSum_jacobiTheta₂_term A hτ).mul_left (C*(2*(Real.pi:ℂ)*I))).add
    (((hasSum_jacobiTheta₂'_term A hτ).mul_right 2).mul_left C)).div_const (ModularForm.eta τ^3)
  apply H.congr_fun
  intro j
  have he := AnalyticGPrime_phase_at_zero τ j
  change C*jacobiTheta₂_term j A τ/ModularForm.eta τ^3 = _ at he
  change _ = (C*(2*(Real.pi:ℂ)*I)*jacobiTheta₂_term j A τ+C*(jacobiTheta₂'_term j A τ*2))/ModularForm.eta τ^3
  unfold jacobiTheta₂'_term
  linear_combination -((2*(Real.pi:ℂ)*I)*(2*(j:ℂ)+1))*he

private def AnalyticGPrime_primeRow (q : ℂ) : ℂ :=
  ∑' n : ℕ, 2*(2*(n:ℂ)+1)*AnalyticGPrime_sign n*q^(AnalyticGPrime_idx n)

private theorem AnalyticGPrime_prime_eq_qrow (τ : ℂ) (hτ : 0 < τ.im) :
    prime τ = (2*(Real.pi:ℂ)*I) * etaScalar (e τ)*AnalyticGPrime_primeRow (e τ) := by
  have hs := (AnalyticGPrime_derivative_series τ hτ).nat_add_neg_add_one
  rw [← hs.tsum_eq,AnalyticGPrime_primeRow,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [AnalyticGPrime_tri_symm,AnalyticGPrime_sign_symm,AnalyticGPrime_idx_cast]
  push_cast
  ring

private theorem AnalyticGPrime_primeRow_holo {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ AnalyticGPrime_primeRow q := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hr.le
  let u (n : ℕ) : ℝ := (4*(n:ℝ)+2)*r^n
  have hge := summable_geometric_of_lt_one hr0 hr'
  have hg1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr0] using hr')
  have hu : Summable u := by
    simpa only [pow_one,mul_add,add_mul,u,mul_assoc] using
      ((hg1.mul_left 4).add (hge.mul_left 2))
  apply (Complex.differentiableOn_tsum_of_summable_norm (U:=Metric.ball 0 r) hu
    (F:=fun (n:ℕ) (z:ℂ) => 2*(2*(n:ℂ)+1)*AnalyticGPrime_sign n*z^(AnalyticGPrime_idx n)) (fun n => by fun_prop)
    Metric.isOpen_ball ?_).differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hr))
  intro n w hw
  have hw' : ‖w‖ < r := by simpa using hw
  have h1 : ‖AnalyticGPrime_sign n‖ = 1 := by unfold AnalyticGPrime_sign; split <;> simp
  have h2 : ‖2*(n:ℂ)+1‖ ≤ 2*(n:ℝ)+1 := by simpa using norm_add_le (2*(n:ℂ)) 1
  have h3 : ‖w‖^(AnalyticGPrime_idx n) ≤ r^n := (pow_le_pow_left₀ (norm_nonneg w) hw'.le _).trans
    (pow_le_pow_of_le_one hr0 hr'.le (AnalyticGPrime_idx_ge n))
  simp only [norm_mul,norm_pow,h1,mul_one,norm_ofNat]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : 0≤(2:ℝ))) (by positivity)).trans
    (by dsimp [u]; nlinarith only [mul_nonneg (show 0 ≤ 4*(n:ℝ)+2 by positivity) (sub_nonneg.mpr h3)])

private theorem AnalyticGPrime_primeRow_zero : AnalyticGPrime_primeRow 0 = 2 := by
  unfold AnalyticGPrime_primeRow
  rw [tsum_eq_single 0]
  · norm_num [AnalyticGPrime_idx,AnalyticGPrime_sign]
  · intro n hn
    have h0 : AnalyticGPrime_idx n ≠ 0 := by have := AnalyticGPrime_idx_ge n; omega
    simp [h0]

private theorem AnalyticGPrime_generator_z_diff (τ z : ℂ) (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (generator τ) z := by
  have h := (generator_holomorphic (τ,z) hτ).differentiableAt
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hτ)
  exact h.comp z ((differentiableAt_const τ).prodMk differentiableAt_id)

open MatrixGroups in
theorem prime_invariant (g : SL(2,ℤ)) (τ : ℍ) : prime (g • τ : ℍ) = prime τ := by
  let D := denom g τ
  let a : ℂ := 2*(g 1 0)/D
  have hD : D ≠ 0 := denom_ne_zero g τ
  have hF : HasDerivAt (fun z : ℂ => generator (g • τ : ℍ) (z/D))
      (prime (g • τ : ℍ) / D) 0 := by
    have hin : HasDerivAt (fun z : ℂ => z/D) (1/D) 0 := (hasDerivAt_id (0:ℂ)).div_const D
    have hout := (AnalyticGPrime_generator_z_diff _ ((fun z : ℂ => z/D) 0) (g • τ : ℍ).im_pos).hasDerivAt
    simpa only [prime,zero_div,zero_mul,one_mul,mul_one,one_div,Function.comp_def,div_eq_mul_inv] using! hout.comp 0 hin
  have he : HasDerivAt (fun z : ℂ => e (a*z^2)) 0 0 := by
    unfold e
    simpa using! (((hasDerivAt_id (0:ℂ)).pow 2).const_mul a |>.const_mul (2*(Real.pi:ℂ)*I) |>.cexp)
  have hG : HasDerivAt (fun z : ℂ => D⁻¹*e (a*z^2)*generator τ z)
      (D⁻¹*prime τ) 0 := by
    simpa [e] using! ((he.const_mul D⁻¹).mul (AnalyticGPrime_generator_z_diff _ 0 τ.im_pos).hasDerivAt)
  have heq : (fun z : ℂ => generator (g • τ : ℍ) (z/D)) =
      (fun z : ℂ => D⁻¹*e (a*z^2)*generator τ z) := by
    funext z
    rw [generator_modular]
    dsimp [a,D]
    ring_nf
  rw [heq] at hF
  have h := hF.unique hG
  field_simp [hD] at h
  exact h

private def AnalyticGPrime_rep (q : ℂ) : ℂ := (2*(Real.pi:ℂ)*I)*etaScalar q*AnalyticGPrime_primeRow q

private theorem AnalyticGPrime_rep_diff {q : ℂ} (hq : ‖q‖<1) : DifferentiableAt ℂ AnalyticGPrime_rep q := by
  have hm : q ∈ Metric.ball (0:ℂ) 1 := by simpa using hq
  exact ((analytic_etaScalar.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).const_mul (2*(Real.pi:ℂ)*I)).mul
    (AnalyticGPrime_primeRow_holo hq)

private theorem AnalyticGPrime_rep_zero : AnalyticGPrime_rep 0 = 4*(Real.pi:ℂ)*I := by
  rw [AnalyticGPrime_rep,AnalyticGPrime_primeRow_zero]
  simp [etaScalar,euler]
  ring

private theorem AnalyticGPrime_prime_at_cusp :
    Tendsto (fun τ : ℍ => prime τ) atImInfty (𝓝 (4*(Real.pi:ℂ)*I)) := by
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have he : Tendsto (fun τ : ℍ => e τ) atImInfty (𝓝 0) := by
    simpa [e,Function.Periodic.qParam] using hq
  rw [← AnalyticGPrime_rep_zero]
  apply ((AnalyticGPrime_rep_diff (q:=0) (by norm_num)).continuousAt.tendsto.comp he).congr
  exact fun τ => (AnalyticGPrime_prime_eq_qrow τ τ.im_pos).symm

open MatrixGroups in
private noncomputable def AnalyticGPrime_primeModular : ModularForm 𝒮ℒ 0 := by
  let f (τ : ℍ) := prime τ
  have hg (γ : SL(2,ℤ)) : (f ∣[(0:ℤ)] γ) = f := by
    funext τ
    rw [ModularForm.SL_slash_apply]
    simpa only [neg_zero,zpow_zero,mul_one] using prime_invariant γ τ
  exact {
    toFun := f
    slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ hg γ
    holo' := by
      apply UpperHalfPlane.mdifferentiable_iff.mpr
      intro τ hτ
      have hrep := (AnalyticGPrime_rep_diff (norm_e_lt τ hτ)).comp τ (show DifferentiableAt ℂ e τ by unfold e; fun_prop)
      apply hrep.differentiableWithinAt.congr
      · intro x hx
        simpa [f,AnalyticGPrime_rep,UpperHalfPlane.ofComplex_apply_of_im_pos hx] using AnalyticGPrime_prime_eq_qrow x hx
      · simpa [f,AnalyticGPrime_rep,UpperHalfPlane.ofComplex_apply_of_im_pos hτ] using AnalyticGPrime_prime_eq_qrow τ hτ
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [hg]
      exact AnalyticGPrime_prime_at_cusp.isBigO_one ℝ
    }

open MatrixGroups in
theorem generator_odd (τ z : ℂ) (hτ : 0 < τ.im) : generator τ (-z) = -generator τ z := by
  have H := generator_modular (-(1:SL(2,ℤ))) ⟨τ,hτ⟩ z
  have hd : denom (-1:SL(2,ℤ)) (⟨τ,hτ⟩:ℍ) = -1 := by
    rw [ModularGroup.denom_apply]; simp
  rw [ModularGroup.SL_neg_smul,one_smul,hd] at H
  simpa [e,div_neg] using H

theorem generator_zero (τ : ℂ) (hτ : 0 < τ.im) : generator τ 0 = 0 := by
  have h := generator_odd τ 0 hτ
  simp only [neg_zero] at h
  linear_combination h/2

/-- The normalized odd theta generator has a simple zero at z=0, with constant
first derivative at every point of the upper half-plane. -/
theorem prime_eq (τ : ℂ) (hτ : 0 < τ.im) : prime τ = 4*(Real.pi:ℂ)*I := by
  obtain ⟨c,hc⟩ := ModularFormClass.levelOne_weight_zero_const AnalyticGPrime_primeModular
  have h (z : ℍ) : prime z = c := congrFun hc z
  have hc' : c = 4*(Real.pi:ℂ)*I := tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun z => (h z).symm)) AnalyticGPrime_prime_at_cusp
  exact (h ⟨τ,hτ⟩).trans hc'

end SlowJacobi.AnalyticG
end
end

section
/- A dimension lower bound for the candidate odd Jacobi coefficient space.
The s-th term, of odd Taylor order 2s−1, carries an ordinary modular form of
weight 2s.  The direct-sum assertion only needs the three generator germs and
their nonzero leading coefficients, plus the existence of the analytic lift
to the target coefficient space. -/

namespace SlowJacobi.JacobiBasis
open MatrixGroups UpperHalfPlane
open scoped PowerSeries

/-- With n=t−1, the i-th component has modular weight 2(i+1). -/
abbrev Source (n : ℕ) := (i : Fin n) → ModularForm 𝒮ℒ ((2*(i.val+1) : ℕ) : ℤ)

private def JacobiBasis_wdim (s : ℕ) : ℕ := if s%6=1 then s/6 else s/6+1

theorem component_dimension (s : ℕ) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((2*s : ℕ):ℤ)) = JacobiBasis_wdim s := by
  apply Module.finrank_eq_of_rank_eq
  rw [ModularForm.dimension_level_one (2*s) ⟨s,by omega⟩]
  unfold JacobiBasis_wdim
  have hc : (2*s ≡ 2 [MOD 12]) ↔ s%6=1 := by simp only [Nat.ModEq]; omega
  have hD : (2*s)/12=s/6 := by omega
  simp only [hc,hD]

private theorem JacobiBasis_wdim_step (n : ℕ) :
    ((n+3)^2+6)/12-1 + JacobiBasis_wdim (n+1) = ((n+4)^2+6)/12-1 := by
  let a := n/6
  let r := n%6
  have h : n = 6*a+r := by dsimp [a,r]; omega
  have hr : r < 6 := Nat.mod_lt _ (by decide)
  rw [h]
  unfold JacobiBasis_wdim
  interval_cases r <;> ring_nf <;> split_ifs <;> omega

theorem source_dimension (n : ℕ) :
    Module.finrank ℂ (Source n) = ((n+3)^2+6)/12-1 := by
  unfold Source
  rw [Module.finrank_pi_fintype]
  simp_rw [component_dimension]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc,Fin.val_last,ih] using JacobiBasis_wdim_step n

/-- Normalized leading factors G(z)/z, A(z)/z² and B(z), respectively. -/
noncomputable def factor {n : ℕ} (G A B : ℍ → PowerSeries ℂ) (i : Fin n) (τ : ℍ) : PowerSeries ℂ :=
  G τ * A τ ^ i.val * B τ ^ (n-1-i.val)

/-- If the Taylor germs of the lifted coefficient families have the displayed product
expressions, they are linearly independent across i. In particular, a nontrivial
linear relation among distinct orders of vanishing cannot lower the predicted dimension. -/
theorem lift_injective_of_zero {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (G A B : ℍ → PowerSeries ℂ)
    (hG : ∀ τ, PowerSeries.constantCoeff (G τ) ≠ 0)
    (hA : ∀ τ, PowerSeries.constantCoeff (A τ) ≠ 0)
    (hB : ∀ τ, PowerSeries.constantCoeff (B τ) ≠ 0)
    (lift : Source n →ₗ[ℂ] W)
    (zero_germ : ∀ (v : Source n), lift v = 0 → ∀ τ : ℍ, (0:PowerSeries ℂ) =
      ∑ i, PowerSeries.X^(2*i.val+1) *
        (PowerSeries.C ((v i) τ) * factor G A B i τ)) :
    Function.Injective lift := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  funext i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    apply DFunLike.ext
    intro τ
    have he := congrArg (PowerSeries.coeff (2*i.val+1)) (zero_germ v hv τ)
    simp only [map_zero,map_sum] at he
    have isolate : ∀ j : Fin n, j ∈ Finset.univ → j ≠ i →
        PowerSeries.coeff (2*i.val+1) (PowerSeries.X^(2*j.val+1) *
          (PowerSeries.C ((v j) τ) * factor G A B j τ)) = 0 := by
      intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt|hgt
      · rw [ih j hlt]
        simp
      · rw [PowerSeries.coeff_X_pow_mul',if_neg (by omega)]
    rw [Finset.sum_eq_single i isolate (by simp),PowerSeries.coeff_X_pow_mul'] at he
    simp only [le_refl,if_pos,tsub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul,PowerSeries.constantCoeff_C] at he
    have H : PowerSeries.constantCoeff (factor G A B i τ) ≠ 0 := by
      simp only [factor,map_mul,map_pow]
      exact mul_ne_zero (mul_ne_zero (hG _) (pow_ne_zero _ (hA _))) (pow_ne_zero _ (hB _))
    exact (mul_eq_zero.mp he.symm).resolve_right H

/-- The submodule generated by the products attains the target dimension even when W
itself has infinite dimension. -/
theorem lift_range_dimension {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (lift : Source n →ₗ[ℂ] W) (hinj : Function.Injective lift) :
    Module.finrank ℂ (LinearMap.range lift) = ((n+3)^2+6)/12-1 :=
  (LinearMap.finrank_range_of_inj hinj).trans (source_dimension n)

/-- Linear combination of the proposed Taylor germs. -/
noncomputable def taylorCombination (n : ℕ) (G A B : ℍ → PowerSeries ℂ) :
    Source n →ₗ[ℂ] (ℍ → PowerSeries ℂ) where
  toFun v τ := ∑ i, PowerSeries.X^(2*i.val+1) *
    (PowerSeries.C ((v i) τ) * factor G A B i τ)
  map_add' v w := by
    funext τ
    simp [add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext τ
    change (∑ i, PowerSeries.X^(2*i.val+1) *
      (PowerSeries.C (c * (v i) τ) * factor G A B i τ)) = c • _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,PowerSeries.smul_eq_C_mul]
    ring

theorem taylor_range_dimension (t : ℕ) (ht : 1 ≤ t) (G A B : ℍ → PowerSeries ℂ)
    (hG : ∀ τ, PowerSeries.constantCoeff (G τ) ≠ 0)
    (hA : ∀ τ, PowerSeries.constantCoeff (A τ) ≠ 0)
    (hB : ∀ τ, PowerSeries.constantCoeff (B τ) ≠ 0) :
    Module.finrank ℂ (taylorCombination (t-1) G A B).range = ((t+2)^2+6)/12-1 := by
  have hinj := lift_injective_of_zero G A B hG hA hB (taylorCombination (t-1) G A B)
    (fun v h τ => (congrFun h τ).symm)
  rw [lift_range_dimension _ hinj,show t-1+3=t+2 by omega]

end SlowJacobi.JacobiBasis
end

section
/- Coefficient cancellation for a theta numerator in the torsion sums from Definition 1
of Keller and Quinones. With b = 2d, the numerator has monomials
(-1)^j q^(j(j+1)/2) y^(d(2j+1)). Any scalar eta contribution can be absorbed into ψ. -/

namespace SlowJacobi.Torsion

private def Torsion_tri (j : ℤ) := j*(j+1)/2

private theorem Torsion_two_tri (j : ℤ) : 2*Torsion_tri j = j*(j+1) := by
  unfold Torsion_tri
  have hm : 2 ∣ j*(j+1) := by
    by_cases h : 2 ∣ j
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right _ _
      omega
  omega

/-- The coefficients of the theta numerator times a Fourier expansion. -/
noncomputable def coeff (d : ℤ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) * ψ (k-Torsion_tri j) (L-d*(2*j+1))

private def Torsion_term (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  (if p.2%2=0 then (1:ℂ) else -1) *
    ψ (n*p.1-Torsion_tri p.2) (l-2*d*p.1-d*(2*p.2+1))

private def Torsion_pair (n : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  invFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  left_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring

private theorem Torsion_paired (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) :
    Torsion_term d n l ψ (Torsion_pair n p) = -Torsion_term d n l ψ p := by
  rcases p with ⟨r,j⟩
  simp only [Torsion_term,Torsion_pair,Equiv.coe_fn_mk]
  have ht : n*(r+2*j+2*n+1)-Torsion_tri (-2*n-1-j) = n*r-Torsion_tri j := by
    nlinarith only [Torsion_two_tri j,Torsion_two_tri (-2*n-1-j)]
  rw [ht]
  have hl : l-2*d*(r+2*j+2*n+1)-d*(2*(-2*n-1-j)+1) =
      l-2*d*r-d*(2*j+1) := by ring
  rw [hl]
  change (if (-2*n-1-j)%2=0 then (1:ℂ) else -1) * _ = -((if j%2=0 then (1:ℂ) else -1) * _)
  by_cases hj : j%2=0
  · have hp : (-2*n-1-j)%2 ≠ 0 := by omega
    rw [if_neg hp, if_pos hj]
    ring
  · have hp : (-2*n-1-j)%2 = 0 := by omega
    rw [if_pos hp, if_neg hj]
    ring

/-- Finite support suffices to reorder and cancel the entire sum, including n = 0
and negative values of either Fourier index. -/
theorem hasSum_zero_of_finiteSupport (d n l : ℤ) (ψ : ℤ → ℤ → ℂ)
    (hf : (Function.support (fun p : ℤ × ℤ =>
      (if p.2%2=0 then (1:ℂ) else -1) *
        ψ (n*p.1-Torsion_tri p.2) (l-2*d*p.1-d*(2*p.2+1)))).Finite) :
    HasSum (fun r : ℤ => coeff d ψ (n*r) (l-2*d*r)) 0 := by
  let f := Torsion_term d n l ψ
  have hs : Summable f := summable_of_hasFiniteSupport hf
  have he : ∑' p, f p = -∑' p, f p := by
    calc
      _ = ∑' p, f (Torsion_pair n p) := ((Torsion_pair n).tsum_eq f).symm
      _ = ∑' p, -f p := tsum_congr (Torsion_paired d n l ψ)
      _ = _ := tsum_neg
  have hz : ∑' p, f p = 0 := by linear_combination he/2
  have H := hs.hasSum.prod_fiberwise (fun r => (hs.prod_factor r).hasSum)
  rw [hz] at H
  exact H

/-- A positive-index polarity bound on ψ supplies finite support on every torsion line.
After an injective affine change of variables the bound is an ellipse. -/
theorem hasSum_zero_of_polarity (d m P : ℤ) (hd : 0 < d) (hm : 0 < m)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    (n l : ℤ) : HasSum (fun r : ℤ => coeff d ψ (n*r) (l-2*d*r)) 0 := by
  apply hasSum_zero_of_finiteSupport
  let A := d*(l-d)+m*n
  let B := 2*d^2*P+2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2
  let F (p : ℤ × ℤ) : ℤ × ℤ := (2*d^2*(p.1+p.2)-A,2*p.2+2*n+1)
  have hdd : 0 < 2*d^2 := by positivity
  have inj : Function.Injective F := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    change 2*d^2*(r+j)-A = 2*d^2*(s+k)-A at h₁
    change 2*j+2*n+1 = 2*k+2*n+1 at h₂
    have hj : j=k := by omega
    subst k
    have he : 2*d^2*(r+j) = 2*d^2*(s+j) := by omega
    have hrs := mul_left_cancel₀ hdd.ne' he
    congr 1; omega
  have finiteBox : ((Set.Icc (-B) B) ×ˢ (Set.Icc (-B) B)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (finiteBox.preimage inj.injOn).subset
  rintro ⟨r,j⟩ hp
  have hp' : ψ (n*r-Torsion_tri j) (l-2*d*r-d*(2*j+1)) ≠ 0 := by
    intro hz
    exact hp (by simp [hz])
  have H := mul_le_mul_of_nonneg_left (hψ _ _ hp') hdd.le
  let X := 2*d^2*(r+j)-A
  let W := 2*j+2*n+1
  have id : 2*X^2+m*d^2*W^2 =
      2*d^2*((l-2*d*r-d*(2*j+1))^2-4*m*(n*r-Torsion_tri j))+
       2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2 := by
    dsimp only [X,W,A]
    linear_combination (-4*m*d^2)*(Torsion_two_tri j)
  have hL : 2*X^2+m*d^2*W^2 ≤ B := by dsimp only [B]; omega
  have hm1 : 1 ≤ m*d^2 := by
    have : 0 < m*d^2 := by positivity
    omega
  have hW : W^2 ≤ m*d^2*W^2 := by simpa using mul_le_mul_of_nonneg_right hm1 (sq_nonneg W)
  change (-B ≤ X ∧ X ≤ B) ∧ -B ≤ W ∧ W ≤ B
  have box : ∀ t : ℤ, t^2 ≤ B → -B ≤ t ∧ t ≤ B := by
    intro t ht
    rcases le_or_gt 0 t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; simp_all
      · have := mul_nonneg h.le (show 0 ≤ t-1 by omega)
        constructor <;> nlinarith
    · have := mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)
      constructor <;> nlinarith
  exact ⟨box X (by nlinarith [sq_nonneg W,sq_nonneg X]),
    box W (by nlinarith [sq_nonneg X])⟩

/-- Shifting the charge into the standard interval bounds the polarity of every
nonzero coefficient of a positive-index weak Jacobi Fourier expansion. -/
theorem weak_polarity_bound (m : ℤ) (hm : 0 < m) (ψ : ℤ → ℤ → ℂ)
    (weak : ∀ k L, k < 0 → ψ k L = 0)
    (translate : ∀ k L u, ψ (k+u*L+m*u^2) (L+2*m*u) = ψ k L)
    {k L : ℤ} (h : ψ k L ≠ 0) : L^2-4*m*k ≤ m^2 := by
  let q := (L+m)/(2*m)
  have hdiv := Int.emod_add_mul_ediv (L+m) (2*m)
  have hpos : 0 < 2*m := by omega
  have hlo := Int.emod_nonneg (L+m) hpos.ne'
  have hhi := Int.emod_lt_of_pos (L+m) hpos
  change (L+m)%(2*m)+2*m*q = L+m at hdiv
  have hred : -(m:ℤ) ≤ L+2*m*(-q) ∧ L+2*m*(-q) ≤ m := by
    rw [mul_neg]; omega
  have hsq : (L+2*m*(-q))^2 ≤ m^2 := sq_le_sq' hred.1 hred.2
  have hnonnegative : 0 ≤ k+(-q)*L+m*(-q)^2 := by
    by_contra! hh
    exact h ((translate k L (-q)).symm.trans (weak _ _ hh))
  nlinarith only [hsq,mul_nonneg hm.le hnonnegative]

/-- Any scalar power series in nonnegative degrees (in particular the normalized
eta denominator) preserves an upper bound on polarity under convolution. -/
noncomputable def scalarCoeff (a : ℕ → ℂ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑ e ∈ Finset.range (k.toNat+1), a e * ψ (k-e) L

theorem scalar_polarity_bound (m P : ℤ) (hm : 0 ≤ m) (a : ℕ → ℂ)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    {k L : ℤ} (h : scalarCoeff a ψ k L ≠ 0) : L^2-4*m*k ≤ P := by
  by_contra! hp
  apply h
  apply Finset.sum_eq_zero
  intro e _
  have he : 0 ≤ (e:ℤ) := by positivity
  have hz : ψ (k-e) L = 0 := by
    by_contra hne
    nlinarith only [hψ _ _ hne,mul_nonneg hm he,hp]
  simp [hz]

private theorem Torsion_leading_row (ψ : ℤ → ℤ → ℂ)
    (weak : ∀ k L, k < 0 → ψ k L = 0) (nonzero : ∃ k L, ψ k L ≠ 0) :
    ∃ k, (∃ L, ψ k L ≠ 0) ∧ ∀ i L, i < k → ψ i L = 0 := by
  obtain ⟨k,hk,hmin⟩ := Int.exists_least_of_bdd (P := fun k => ∃ L, ψ k L ≠ 0)
    ⟨0,fun i ⟨L,hL⟩ => le_of_not_gt (fun hi => hL (weak _ _ hi))⟩ nonzero
  refine ⟨k,hk,?_⟩
  intro i L hi
  by_contra hh
  exact (not_le_of_gt hi) (hmin i ⟨L,hh⟩)

theorem scalar_weak (a : ℕ → ℂ) (ψ : ℤ → ℤ → ℂ)
    (weak : ∀ k L, k < 0 → ψ k L = 0) (k L : ℤ) (hk : k < 0) :
    scalarCoeff a ψ k L = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  rw [weak _ _ (by omega),mul_zero]

/-- At the least nonzero q-degree, a scalar factor with nonzero constant Torsion_term
multiplies the whole row by that constant. -/
theorem scalar_nonzero (a : ℕ → ℂ) (ha : a 0 ≠ 0) (ψ : ℤ → ℤ → ℂ)
    (weak : ∀ k L, k < 0 → ψ k L = 0) (nonzero : ∃ k L, ψ k L ≠ 0) :
    ∃ k L, scalarCoeff a ψ k L ≠ 0 := by
  obtain ⟨k,⟨L,hL⟩,hmin⟩ := Torsion_leading_row ψ weak nonzero
  refine ⟨k,L,?_⟩
  unfold scalarCoeff
  rw [Finset.sum_eq_single 0]
  · simpa using mul_ne_zero ha hL
  · intro e _ he
    rw [hmin _ _ (by omega),mul_zero]
  · simp

/-- The first nonzero row of the theta product has a nonzero coefficient at
charge d above the greatest charge of that row of ψ. -/
theorem coeff_nonzero (d m P : ℤ) (hd : 0 < d) (ψ : ℤ → ℤ → ℂ)
    (weak : ∀ k L, k < 0 → ψ k L = 0) (nonzero : ∃ k L, ψ k L ≠ 0)
    (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P) :
    ∃ k L, coeff d ψ k L ≠ 0 := by
  obtain ⟨k,hk,hmin⟩ := Torsion_leading_row ψ weak nonzero
  have bounded : ∃ b : ℤ, ∀ L, ψ k L ≠ 0 → L ≤ b := by
    use P+4*m*k+1
    intro L hL
    nlinarith only [hψ k L hL,sq_nonneg (L-1)]
  obtain ⟨L,hL,hmax⟩ := Int.exists_greatest_of_bdd bounded hk
  refine ⟨k,L+d,?_⟩
  unfold coeff
  rw [tsum_eq_single 0]
  · simpa [Torsion_tri] using hL
  · intro j hj
    by_cases h : j = -1
    · subst j
      have hzero : ψ k (L+d+d) = 0 := by
        by_contra hh
        have := hmax _ hh
        omega
      simp [Torsion_tri,hzero]
    · have htri : 0 < Torsion_tri j := by
        have hjj : 0 < j*(j+1) := by
          rcases le_or_gt 0 j with hjj|hjj
          · exact mul_pos (by omega) (by omega)
          · exact mul_pos_of_neg_of_neg hjj (by omega)
        have := Torsion_two_tri j
        omega
      rw [hmin _ _ (by omega),mul_zero]

end SlowJacobi.Torsion
end

section
noncomputable section
namespace SlowJacobi.JacobiLift
open SlowJacobi.AnalyticG SlowJacobi.JacobiBasis
open Complex Filter UpperHalfPlane MatrixGroups
open scoped Topology Real Polynomial

abbrev Func := ℍ → ℂ → ℂ

def weak (F : Func) : Prop :=
  ∃ c : ℤ→ℤ→ℂ, (∀ n l, n<0 → c n l=0) ∧
    ∀ τ z, HasSum (fun p : ℤ×ℤ => c p.1 p.2*e ((p.1:ℂ)*(τ:ℍ)+(p.2:ℂ)*z)) (F τ z)

private theorem AnalyticGBasisLift_unique_upper {F : Func} {c d : ℤ→ℤ→ℂ}
    (hc : ∀ τ z, HasSum (fun p : ℤ×ℤ => c p.1 p.2*e ((p.1:ℂ)*(τ:ℍ)+(p.2:ℂ)*z)) (F τ z))
    (hd : ∀ τ z, HasSum (fun p : ℤ×ℤ => d p.1 p.2*e ((p.1:ℂ)*(τ:ℍ)+(p.2:ℂ)*z)) (F τ z)) :
    c=d := by
  apply expansion_unique (F:=fun τ z => F (UpperHalfPlane.ofComplex τ) z)
  · intro τ z hτ
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hτ] using hc ⟨τ,hτ⟩ z
  · intro τ z hτ
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hτ] using hd ⟨τ,hτ⟩ z

/-- The explicit weight-one, index-(n+1) generator family. -/
def synth (n : ℕ) (G A B : Func) : Source n →ₗ[ℂ] Func where
  toFun v τ z := ∑ i, (v i) τ*G τ z*A τ z^i.val*B τ z^(n-1-i.val)
  map_add' v w := by funext τ z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c v := by funext τ z; simp [Finset.mul_sum,mul_assoc]

/-- Dividing the homogeneous polynomial by B^(n−1) reduces linear independence
at fixed τ to the finiteness of the roots of an ordinary complex polynomial.
The ratio A/B approaches zero with nonzero values near the origin. -/
theorem synth_injective (n : ℕ) (G A B : Func)
    (hG : ∀ τ, ∀ᶠ z in 𝓝[≠] (0:ℂ), G τ z ≠ 0)
    (hB : ∀ τ, ∀ᶠ z in 𝓝[≠] (0:ℂ), B τ z ≠ 0)
    (hAB : ∀ τ, Tendsto (fun z => A τ z/B τ z) (𝓝[≠] 0) (𝓝[≠] 0)) :
    Function.Injective (synth n G A B) := by
  classical
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  funext i
  apply DFunLike.ext
  intro τ
  let p : ℂ[X] := ∑ j : Fin n, Polynomial.monomial j.val ((v j) τ)
  have hP : p=0 := by
    by_contra hp
    have he := (hAB τ).mono_right (nhdsNE_le_cofinite (0:ℂ)) (Polynomial.eventually_cofinite_not_isRoot hp)
    obtain ⟨z,hzG,hzB,hz⟩ := ((hG τ).and ((hB τ).and he)).exists
    have H := congrFun (congrFun hv τ) z
    change (∑ j : Fin n, (v j) τ*G τ z*A τ z^j.val*B τ z^(n-1-j.val)) = 0 at H
    have hsum : (p.eval (A τ z / B τ z))*(G τ z*B τ z^(n-1))=0 := by
      rw [← H]
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hpow : B τ z^(n-1) = B τ z^j.val*B τ z^(n-1-j.val) := by
        rw [← pow_add,show j.val+(n-1-j.val)=n-1 by omega]
      rw [hpow,div_pow]
      field_simp
    exact hz ((mul_eq_zero.mp hsum).resolve_right (mul_ne_zero hzG (pow_ne_zero _ hzB)))
  have H := congrArg (fun p : ℂ[X] => p.coeff i.val) hP
  simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,← Fin.ext_iff] using H

/-- Coefficient extraction from a family of weak Fourier expansions is linear,
using uniqueness of absolutely convergent Fourier series on the two-torus. -/
def coefficientMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] Func) (hL : ∀ v, weak (L v)) : E →ₗ[ℂ] (ℤ→ℤ→ℂ) where
  toFun v := (hL v).choose
  map_add' v w := by
    apply AnalyticGBasisLift_unique_upper (F:=L (v+w)) (hL _).choose_spec.2
    intro τ z
    have h := ((hL v).choose_spec.2 τ z).add ((hL w).choose_spec.2 τ z)
    rw [map_add]
    apply h.congr_fun
    rintro ⟨k,l⟩
    simp [add_mul]
  map_smul' c v := by
    apply AnalyticGBasisLift_unique_upper (F:=L (c • v)) (hL _).choose_spec.2
    intro τ z
    have h := ((hL v).choose_spec.2 τ z).mul_left c
    rw [map_smul]
    apply h.congr_fun
    rintro ⟨k,l⟩
    simp [mul_assoc]

theorem coefficientMap_injective {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] Func) (hL : ∀ v, weak (L v)) (h : Function.Injective L) :
    Function.Injective (coefficientMap L hL) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  apply h
  rw [map_zero]
  funext τ z
  have hc := (hL v).choose_spec.2 τ z
  change (hL v).choose=0 at hv
  rw [hv] at hc
  simpa using hc.tsum_eq.symm

end SlowJacobi.JacobiLift
end
end

section
noncomputable section
namespace SlowJacobi.Expands
open Complex SlowJacobi.AnalyticG
open UpperHalfPlane hiding I
open MatrixGroups

abbrev Fun := ℍ → ℂ → ℂ

def Weak (F : Fun) : Prop := ∃ c : ℤ → ℤ → ℂ,
    (∀ n l, n < 0 → c n l = 0) ∧ ∀ τ : ℍ, ∀ z : ℂ,
    HasSum (fun p : ℤ × ℤ => c p.1 p.2 * e ((p.1:ℂ)*τ+(p.2:ℂ)*z)) (F τ z)

theorem collect {ι : Type*} {F : Fun} (deg ch : ι → ℤ) (a : ι → ℂ)
    (hn : ∀ i, deg i < 0 → a i = 0)
    (hs : ∀ (τ : ℍ) (z : ℂ), HasSum (fun i => a i*e ((deg i:ℂ)*τ+(ch i:ℂ)*z)) (F τ z)) :
    Weak F := by
  classical
  let freq (i : ι) := (deg i,ch i)
  let c (n l : ℤ) := ∑' i : freq ⁻¹' {(n,l)}, a i
  refine ⟨c,?_,?_⟩
  · intro n l h
    have hh (i : freq ⁻¹' {(n,l)}) : a i = 0 := by
      apply hn
      have H : freq i.val=(n,l) := i.property
      simpa only [show deg i.val=n from congrArg Prod.fst H] using h
    simp [c,hh]
  · intro τ z
    apply ((hs τ z).tsum_fiberwise freq).congr_fun
    intro p
    dsimp only [c]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    have H : freq i.val=p := i.property
    rw [show deg i.val=p.1 from congrArg Prod.fst H,show ch i.val=p.2 from congrArg Prod.snd H]

theorem const (a : ℂ) : Weak (fun _ _ => a) := by
  apply collect (ι:=Unit) (fun _ => 0) (fun _ => 0) (fun _ => a)
  · simp
  · intro τ z
    simpa [e] using (hasSum_unique (fun _ : Unit => a))

theorem add {F G : Fun} (hf : Weak F) (hg : Weak G) : Weak (fun τ z => F τ z+G τ z) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨fun n l => a n l+b n l,fun n l h => by simp [ha n l h,hb n l h],?_⟩
  intro τ z
  simpa only [add_mul] using (hf τ z).add (hg τ z)

theorem smul {F : Fun} (s : ℂ) (hf : Weak F) : Weak (fun τ z => s*F τ z) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨fun n l => s*a n l,fun n l h => by simp [ha n l h],?_⟩
  intro τ z
  simpa only [mul_assoc] using (hf τ z).mul_left s

theorem sub {F G : Fun} (hf : Weak F) (hg : Weak G) : Weak (fun τ z => F τ z-G τ z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using add hf (smul (-1) hg)

theorem mul {F G : Fun} (hf : Weak F) (hg : Weak G) : Weak (fun τ z => F τ z*G τ z) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  let freq (p : (ℤ × ℤ) × (ℤ × ℤ)) := (p.1.1+p.2.1,p.1.2+p.2.2)
  apply collect (fun p => (freq p).1) (fun p => (freq p).2) (fun p => a p.1.1 p.1.2*b p.2.1 p.2.2)
  · rintro ⟨⟨n,l⟩,m,r⟩ h
    change n+m<0 at h
    by_cases h' : n<0
    · simp [ha n l h']
    · simp [hb m r (by omega)]
  · intro τ z
    let u (p : ℤ × ℤ) := a p.1 p.2*e ((p.1:ℂ)*τ+(p.2:ℂ)*z)
    let v (p : ℤ × ℤ) := b p.1 p.2*e ((p.1:ℂ)*τ+(p.2:ℂ)*z)
    have hu : HasSum u (F τ z) := hf τ z
    have hv : HasSum v (G τ z) := hg τ z
    have hs : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => u p.1*v p.2) :=
      summable_mul_of_summable_norm (summable_norm_iff.mpr hu.summable) (summable_norm_iff.mpr hv.summable)
    have h := hu.mul hv hs
    apply h.congr_fun
    rintro ⟨⟨n,l⟩,m,r⟩
    dsimp only [freq,u,v]
    push_cast
    rw [show ((n:ℂ)+m)*τ+(l+r)*z=((n:ℂ)*τ+l*z)+((m:ℂ)*τ+r*z) by ring,phase_add]
    ring

theorem pow {F : Fun} (hf : Weak F) (k : ℕ) : Weak (fun τ z => F τ z ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using mul ih hf

theorem of_qSeries {f : ℍ → ℂ} (a : ℕ → ℂ) (h : ∀ τ : ℍ,
    HasSum (fun n : ℕ => a n * (e τ)^n) (f τ)) : Weak (fun τ _ => f τ) := by
  apply collect (fun n : ℕ => (n:ℤ)) (fun _ => 0) a
  · intro n hn; omega
  · intro τ z
    simpa only [Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,e_nat_mul] using h τ

theorem modular {k : ℤ} (f : ModularForm 𝒮ℒ k) : Weak (fun τ _ => f τ) := by
  apply of_qSeries (fun n => (UpperHalfPlane.qExpansion 1 f).coeff n)
  intro τ
  simpa [e,Function.Periodic.qParam] using ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ

theorem E2 : Weak (fun τ _ => EisensteinSeries.E2 τ) := by
  apply of_qSeries (fun n : ℕ => if n=0 then 1 else -24 * ArithmeticFunction.sigma 1 n)
  intro τ
  simpa [e,Function.Periodic.qParam] using EisensteinSeries.hasSum_qExpansion_E2 (z:=τ)

end SlowJacobi.Expands
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticA
open SlowJacobi.AnalyticG Complex UpperHalfPlane MatrixGroups
open scoped Real

def A (τ z : ℂ) := generator τ (z/2)^2

private theorem AnalyticA_e_add' (x y : ℂ) : e (x+y) = e x * e y := by
  simp only [e,mul_add,Complex.exp_add]

private theorem AnalyticA_e_period' (w : ℂ) (n : ℤ) : e (w+n) = e w := by
  rw [AnalyticA_e_add']
  have h : e (n:ℂ) = 1 := by
    simpa only [e,mul_comm _ (n:ℂ)] using Complex.exp_int_mul_two_pi_mul_I n
  rw [h,mul_one]

theorem A_holomorphic :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => A p.1 p.2) {p | 0 < p.1.im} := by
  apply DifferentiableOn.pow
  apply generator_holomorphic.comp (f:=fun p : ℂ × ℂ => (p.1,p.2/2))
  · fun_prop
  · intro p hp
    exact hp

theorem A_modular (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) :
    A (g • τ : ℍ) (z/denom g τ) =
      (denom g τ)^(-2:ℤ)*e ((g 1 0)*z^2/denom g τ)*A τ z := by
  unfold A
  rw [show z/denom g τ/2 = z/2/denom g τ by ring,generator_modular]
  rw [show ((g 1 0:ℤ):ℂ)*z^2/denom g τ =
    2*(g 1 0)*(z/2)^2/denom g τ + 2*(g 1 0)*(z/2)^2/denom g τ by ring,AnalyticA_e_add']
  simp only [zpow_neg,zpow_ofNat,inv_pow]
  ring

theorem half_elliptic (τ z : ℂ) (hτ : 0 < τ.im) (u v : ℤ) :
    generator τ ((z+(u:ℂ)*τ+v)/2) = e (-((u:ℂ)^2*τ+2*u*z)/2+((v:ℂ)-u)/2)*generator τ (z/2) := by
  let a : ℂ := -((u:ℂ)^2*τ+2*u*z)/2+((v:ℂ)-u)/2
  have ho : odd τ ((z+(u:ℂ)*τ+v)/2) = e a * odd τ (z/2) := by
    rw [← (odd_hasSum _ _ hτ).tsum_eq,← (odd_hasSum _ _ hτ).tsum_eq,← tsum_mul_left]
    conv_rhs => rw [← (Equiv.addRight u).tsum_eq]
    apply tsum_congr
    intro j
    rw [Equiv.coe_addRight,← AnalyticA_e_add']
    have h : phase τ ((z+(u:ℂ)*τ+v)/2) j = (a+phase τ (z/2) (j+u))+((j*v:ℤ):ℂ) := by
      unfold phase a
      push_cast
      ring
    rw [h,AnalyticA_e_period']
  unfold generator
  rw [ho,mul_div_assoc]

theorem A_elliptic (τ z : ℂ) (hτ : 0 < τ.im) (u v : ℤ) :
    A τ (z+(u:ℂ)*τ+v) = e (-((u:ℂ)^2*τ+2*u*z))*A τ z := by
  let a : ℂ := -((u:ℂ)^2*τ+2*u*z)/2+((v:ℂ)-u)/2
  have hg : generator τ ((z+(u:ℂ)*τ+v)/2) = e a * generator τ (z/2) := half_elliptic τ z hτ u v
  have haa : a+a = -((u:ℂ)^2*τ+2*u*z)+((v-u:ℤ):ℂ) := by
    unfold a
    push_cast
    ring
  simp only [A,hg,mul_pow]
  rw [sq (e a),← AnalyticA_e_add',haa,AnalyticA_e_period']

end SlowJacobi.AnalyticA
end
end

section
noncomputable section
namespace SlowJacobi.JacobiWronskian
open Complex SlowJacobi.AnalyticG
open scoped Real

def P : ℂ := 2*Real.pi*I
def W (f : ℂ → ℂ) (z : ℂ) := deriv f z ^ 2 - f z * deriv (deriv f) z

theorem W_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf' : Differentiable ℂ (deriv f)) (hg' : Differentiable ℂ (deriv g)) (z : ℂ) :
    W (fun w => f w*g w) z = (f z)^2*W g z+W f z*(g z)^2 := by
  have H : deriv (fun w => f w*g w) = fun w => deriv f w*g w+f w*deriv g w := by
    funext w
    exact ((hf w).hasDerivAt.mul (hg w).hasDerivAt).deriv
  have H' := (((hf' z).hasDerivAt.mul (hg z).hasDerivAt).add
    ((hf z).hasDerivAt.mul (hg' z).hasDerivAt)).deriv
  unfold W
  simp only [Pi.add_def,Pi.mul_def] at H'
  rw [H,H']
  ring

theorem W_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf' : Differentiable ℂ (deriv f)) (a b z : ℂ) :
    W (fun w => f (a*w+b)) z = a^2*W f (a*z+b) := by
  have lin (w : ℂ) : HasDerivAt (fun x => a*x+b) a w := by
    simpa using (((hasDerivAt_id w).const_mul a).add_const b)
  have H : deriv (fun w => f (a*w+b)) = fun w => deriv f (a*w+b)*a := by
    funext w
    exact (((hf _).hasDerivAt).comp w (lin w)).deriv
  have H' := ((((hf' _).hasDerivAt).comp z (lin z)).mul_const a).deriv
  unfold W
  rw [H]
  change _ - _ * deriv (fun w => deriv f (a*w+b)*a) z = _
  simp only [Function.comp_apply] at H'
  rw [H']
  ring

def phase (a b c z : ℂ) := e (a*z^2+b*z+c)

theorem phase_deriv (a b c z : ℂ) :
    HasDerivAt (phase a b c) (phase a b c z*(P*(2*a*z+b))) z := by
  have H : HasDerivAt (fun w : ℂ => P*(a*w^2+b*w+c)) (P*(2*a*z+b)) z := by
    have hz := (((((hasDerivAt_pow 2 z).const_mul a).add ((hasDerivAt_id z).const_mul b)).add_const c).const_mul P)
    simpa only [Pi.add_def,id_eq,Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,one_mul, show a*(2*z) = 2*a*z by ring] using hz
  exact H.cexp

theorem W_phase (a b c z : ℂ) : W (phase a b c) z = -2*P*a*phase a b c z^2 := by
  have H : deriv (phase a b c) = fun w => phase a b c w*(P*(2*a*w+b)) :=
    funext (fun w => (phase_deriv a b c w).deriv)
  have lin : HasDerivAt (fun w => P*(2*a*w+b)) (P*(2*a)) z := by
    simpa using ((((hasDerivAt_id z).const_mul (2*a)).add_const b).const_mul P)
  have H' := ((phase_deriv a b c z).mul lin).deriv
  unfold W
  simp only [Pi.mul_def] at H'
  rw [H,H']
  ring

theorem W_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (C z : ℂ) :
    W (fun w => C*f w) z = C^2*W f z := by
  have hc : Differentiable ℂ (fun _ : ℂ => C) := differentiable_const C
  simpa [W] using W_mul hc hf hc.deriv hf.deriv z

theorem W_phase_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a b c z : ℂ) :
    W (fun w => phase a b c w*f w) z =
    phase a b c z^2*(W f z - 2*P*a*f z^2) := by
  have hd : Differentiable ℂ (phase a b c) := fun w => (phase_deriv a b c w).differentiableAt
  rw [W_mul hd hf hd.deriv hf.deriv,W_phase]
  ring

end SlowJacobi.JacobiWronskian
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticB
open Complex SlowJacobi.AnalyticG SlowJacobi.JacobiWronskian
open UpperHalfPlane hiding I
open MatrixGroups EisensteinSeries ModularForm
open scoped Real

def half (τ z : ℂ) := generator τ (z/2)
def B (τ : ℍ) (z : ℂ) := W (half τ) z + P^2/12 * E2 τ * (half τ z)^2

theorem half_entire (τ : ℍ) : Differentiable ℂ (half τ) := by
  intro z
  have ho : IsOpen {p : ℂ × ℂ | 0 < p.1.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hh := generator_holomorphic.differentiableAt (x:=((τ:ℂ),z/2)) (ho.mem_nhds τ.im_pos)
  exact hh.comp z (f:=fun w : ℂ => ((τ:ℂ),w/2)) (by fun_prop)

theorem half_modular (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) :
    half (g • τ : ℍ) (z/denom g τ) =
      (denom g τ)⁻¹*e (((g 1 0:ℤ):ℂ)/(2*denom g τ)*z^2)*half τ z := by
  unfold half
  rw [show z/denom g τ/2 = z/2/denom g τ by ring,generator_modular]
  congr 2
  congr 1
  ring

theorem E2_transform (g : SL(2,ℤ)) (τ : ℍ) :
    E2 (g • τ) = denom g τ ^ 2 * E2 τ + 12/P*((g 1 0:ℤ):ℂ)*denom g τ := by
  have h := congrFun (E2_slash_action g) τ
  simp only [SL_slash_apply,Int.reduceNeg,zpow_neg,zpow_ofNat,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,D2,riemannZeta_two] at h
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold P
  field_simp [denom_ne_zero g τ,hπ,I_ne_zero] at h ⊢
  linear_combination (norm := (ring_nf <;> simp [I_sq] <;> ring)) 2 * I * h

theorem B_modular (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) :
    B (g • τ) (z/denom g τ) = e (((g 1 0:ℤ):ℂ)*z^2/denom g τ)*B τ z := by
  let j := denom g τ
  let c : ℂ := ((g 1 0:ℤ):ℂ)
  let d := c/(2*j)
  let τ' : ℍ := g • τ
  have hj : j ≠ 0 := denom_ne_zero g τ
  have he (w : ℂ) : JacobiWronskian.phase d 0 0 w = e (d*w^2) := by simp [JacobiWronskian.phase]
  have heq : (fun w : ℂ => half τ' (j⁻¹*w+0)) =
      (fun w => j⁻¹*(JacobiWronskian.phase d 0 0 w*half τ w)) := by
    funext w
    rw [he,add_zero,← mul_assoc,show j⁻¹*w = w/j by ring]
    exact half_modular g τ w
  have hw := congrArg (fun f => W f z) heq
  have hp : Differentiable ℂ (JacobiWronskian.phase d 0 0) := fun w => (phase_deriv d 0 0 w).differentiableAt
  change W (fun w => half τ' (j⁻¹*w+0)) z = W (fun w => j⁻¹*(JacobiWronskian.phase d 0 0 w*half τ w)) z at hw
  rw [W_affine (half_entire _) (half_entire _).deriv,add_zero,W_const_mul (f:=fun w => JacobiWronskian.phase d 0 0 w*half τ w) (hp.mul (half_entire τ)),
    W_phase_mul (half_entire _),he] at hw
  have hz : j⁻¹*z = z/j := by ring
  rw [hz] at hw
  have hsq : e (c*z^2/j) = e (d*z^2)^2 := by
    unfold e d
    rw [sq (exp _),← exp_add]
    congr 1
    ring
  have hf : half τ' (z/j) = j⁻¹*e (d*z^2)*half τ z := half_modular g τ z
  have hE : E2 τ' = j^2*E2 τ+12/P*c*j := E2_transform g τ
  change W (half τ') (z/j)+P^2/12*E2 τ'*(half τ' (z/j))^2 = e (c*z^2/j)*B τ z
  rw [hsq,hf,hE]
  unfold B
  dsimp only [d] at hw ⊢
  have hP : P ≠ 0 := by unfold P; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp [hj,hP] at hw ⊢
  linear_combination 12*hw

theorem B_elliptic (τ : ℍ) (z : ℂ) (u v : ℤ) :
    B τ (z+(u:ℂ)*τ+v) = e (-((u:ℂ)^2*τ+2*u*z))*B τ z := by
  let l : ℂ := u*τ+v
  let c : ℂ := -(u:ℂ)^2*τ/2+((v:ℂ)-u)/2
  let f := half τ
  have heq : (fun w : ℂ => f (1*w+l)) =
      (fun w => JacobiWronskian.phase 0 (-(u:ℂ)) c w*f w) := by
    funext w
    dsimp only [f,l,c,JacobiWronskian.phase]
    rw [one_mul,← add_assoc]
    convert AnalyticA.half_elliptic τ w τ.im_pos u v using 2
    all_goals try rfl
    congr 1
    ring
  have hg := congrFun heq z
  have hw := congrArg (fun g => W g z) heq
  change W (fun w => f (1*w+l)) z = W (fun w => JacobiWronskian.phase 0 (-(u:ℂ)) c w*f w) z at hw
  rw [W_affine (half_entire _) (half_entire _).deriv,W_phase_mul (half_entire _)] at hw
  simp only [one_mul,one_pow,mul_zero,zero_mul,sub_zero] at hw hg
  have hphase : JacobiWronskian.phase 0 (-(u:ℂ)) c z ^2 = e (-((u:ℂ)^2*τ+2*u*z)) := by
    unfold JacobiWronskian.phase e
    rw [sq (exp _),← exp_add]
    have he : 2*(Real.pi:ℂ)*I*(0*z^2+ -(u:ℂ)*z+c)+2*Real.pi*I*(0*z^2+ -(u:ℂ)*z+c) =
      2*Real.pi*I*(-((u:ℂ)^2*τ+2*u*z))+(((v-u:ℤ):ℂ)*(2*Real.pi*I)) := by
      unfold c
      push_cast
      ring
    rw [he,exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  change W f (z+(u:ℂ)*τ+v)+P^2/12*E2 τ*(f (z+(u:ℂ)*τ+v))^2 = _*B τ z
  rw [add_assoc,show (u:ℂ)*τ+v=l by rfl,hw,hg,mul_pow,hphase]
  unfold B
  change _ = _ * (W f z + _ * _ * f z ^ 2)
  ring

end SlowJacobi.AnalyticB
end
end

section
noncomputable section
namespace SlowJacobi.ThetaMoments
open Complex SlowJacobi.JacobiWronskian
open scoped Real

def theta (k : ℕ) (z τ : ℂ) := ∑' j : ℤ, (j:ℂ)^k*jacobiTheta₂_term j z τ

def thetaD (k : ℕ) (z τ : ℂ) := ∑' j : ℤ, (j:ℂ)^k • jacobiTheta₂_term_fderiv j z τ

private theorem ThetaMoments_boundD (k : ℕ) {S T : ℝ} (hT : 0 < T) {z τ : ℂ} (hz : |im z| ≤ S)
    (hτ : T ≤ im τ) (n : ℤ) :
    ‖(n:ℂ)^k • jacobiTheta₂_term_fderiv n z τ‖ ≤
    3*Real.pi*(((|n|:ℤ):ℝ)^(k+2)*Real.exp (-Real.pi*(T*n^2-2*S*((|n|:ℤ):ℝ)))) := by
  rw [norm_smul,norm_pow,Complex.norm_intCast,← Int.cast_abs]
  calc
    _ ≤ ((|n|:ℤ):ℝ)^k*(3*Real.pi*((|n|:ℤ):ℝ)^2*‖jacobiTheta₂_term n z τ‖) := by
      exact mul_le_mul_of_nonneg_left (norm_jacobiTheta₂_term_fderiv_le n z τ) (by positivity)
    _ ≤ ((|n|:ℤ):ℝ)^k*(3*Real.pi*((|n|:ℤ):ℝ)^2*Real.exp (-Real.pi*(T*n^2-2*S*((|n|:ℤ):ℝ)))) := by
      gcongr
      exact norm_jacobiTheta₂_term_le hT hz hτ n
    _ = _ := by rw [pow_add]; ring

theorem all_summable (k : ℕ) (z τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => (n:ℂ)^k*jacobiTheta₂_term n z τ) ∧
    Summable (fun n : ℤ => (n:ℂ)^k • jacobiTheta₂_term_fderiv n z τ) := by
  constructor
  · apply (summable_pow_mul_jacobiTheta₂_term_bound |z.im| hτ k).of_norm_bounded
    intro n
    rw [norm_mul,norm_pow,Complex.norm_intCast,← Int.cast_abs]
    apply mul_le_mul_of_nonneg_left (norm_jacobiTheta₂_term_le hτ le_rfl le_rfl n) (by positivity)
  · apply ((summable_pow_mul_jacobiTheta₂_term_bound |z.im| hτ (k+2)).mul_left (3*Real.pi)).of_norm_bounded
    exact ThetaMoments_boundD k hτ le_rfl le_rfl

theorem joint (k : ℕ) (z τ : ℂ) (hτ : 0 < τ.im) :
    HasFDerivAt (fun p : ℂ × ℂ => theta k p.1 p.2) (thetaD k z τ) (z,τ) := by
  obtain ⟨T,hT,ht⟩ := exists_between hτ
  obtain ⟨S,hz⟩ := exists_gt |z.im|
  let V := {u : ℂ | |im u| < S} ×ˢ {v : ℂ | T < im v}
  have ho : IsOpen V := ((_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio).prod
    (continuous_im.isOpen_preimage _ isOpen_Ioi)
  have hc : IsPreconnected V := by
    refine (Convex.isPreconnected ?_).prod (convex_halfSpace_im_gt T).isPreconnected
    simpa only [abs_lt] using! (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hv : (z,τ) ∈ V := ⟨hz,ht⟩
  apply hasFDerivAt_tsum_of_isPreconnected
    (f:=fun (n : ℤ) (p : ℂ × ℂ) => (n:ℂ)^k*jacobiTheta₂_term n p.1 p.2)
    (f':=fun (n : ℤ) (p : ℂ × ℂ) => (n:ℂ)^k • jacobiTheta₂_term_fderiv n p.1 p.2)
    ((summable_pow_mul_jacobiTheta₂_term_bound S hT (k+2)).mul_left (3*Real.pi))
    ho hc (x₀:=(z,τ)) _ _ hv (all_summable k z τ hτ).1 hv
  · intro n p hp
    exact (hasFDerivAt_jacobiTheta₂_term n p.1 p.2).const_smul ((n:ℂ)^k)
  · intro n p hp
    exact ThetaMoments_boundD k hT (le_of_lt hp.1) (le_of_lt hp.2) n

theorem z_deriv (k : ℕ) (z τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (theta k · τ) (P*theta (k+1) z τ) z := by
  let eval : (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun f => f (1,0), map_add' := by simp, map_smul' := by simp }
  have hs := eval.hasSum (all_summable k z τ hτ).2.hasSum
  have he : thetaD k z τ (1,0) = P*theta (k+1) z τ := by
    rw [← (show HasSum _ (thetaD k z τ (1,0)) from hs).tsum_eq]
    unfold theta
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [eval,P,jacobiTheta₂_term_fderiv,jacobiTheta₂_term,pow_succ]
    ring
  rw [← he]
  exact (((joint k z τ hτ).comp z (hasFDerivAt_prodMk_left z τ)).hasDerivAt :)

end SlowJacobi.ThetaMoments
end
end

section
noncomputable section
namespace SlowJacobi.AnalyticB
open Complex SlowJacobi.AnalyticG SlowJacobi.JacobiWronskian SlowJacobi.ThetaMoments
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries

theorem W_theta (τ z : ℂ) (hτ : 0 < τ.im) :
    W (theta 0 · τ) z = P^2*((theta 1 z τ)^2-theta 0 z τ*theta 2 z τ) := by
  have h : deriv (theta 0 · τ) = fun w => P*theta 1 w τ := by
    funext w
    exact (z_deriv 0 w τ hτ).deriv
  have h2 := ((z_deriv 1 z τ hτ).const_mul P).deriv
  unfold W
  rw [h,h2]
  ring

def U (τ z : ℂ) := z+(τ+1)/2
def front (τ z : ℂ) := e (τ/8+z/2)/(ModularForm.eta τ)^3

theorem half_eq (τ z : ℂ) : half τ z = front τ z * theta 0 (U τ z) τ := by
  simp only [half,generator,odd,front,U,theta,pow_zero,one_mul,jacobiTheta₂]
  rw [show 2*(z/2)=z by ring]
  ring

theorem W_half (τ : ℍ) (z : ℂ) :
    W (half τ) z = (front τ z)^2 * P^2 *
      ((theta 1 (U τ z) τ)^2 - theta 0 (U τ z) τ*theta 2 (U τ z) τ) := by
  let u := ((τ:ℂ)+1)/2
  let t := fun w => theta 0 (1*w+u) τ
  have ht₀ : Differentiable ℂ (theta 0 · (τ:ℂ)) := fun w => (z_deriv 0 w τ τ.im_pos).differentiableAt
  have ht : Differentiable ℂ t := ht₀.comp (f:=fun w : ℂ => 1*w+u) (by fun_prop)
  have H : half τ = fun w => ((ModularForm.eta τ)^3)⁻¹ *
      (JacobiWronskian.phase 0 (1/2) ((τ:ℂ)/8) w*t w) := by
    funext w
    rw [half_eq]
    unfold front JacobiWronskian.phase t U u
    rw [one_mul,zero_mul,zero_add,show 1/2*w+(τ:ℂ)/8 = (τ:ℂ)/8+w/2 by ring]
    ring
  have hp : Differentiable ℂ (JacobiWronskian.phase 0 (1/2) ((τ:ℂ)/8)) :=
    fun w => (phase_deriv _ _ _ w).differentiableAt
  rw [H,W_const_mul (f:=fun w => _ * t w) (hp.mul ht),W_phase_mul ht]
  simp only [mul_zero,zero_mul,sub_zero]
  unfold t
  rw [W_affine ht₀ ht₀.deriv,one_mul,one_pow,one_mul,W_theta τ _ τ.im_pos]
  unfold front U u JacobiWronskian.phase
  rw [zero_mul,zero_add,show 1/2*z+(τ:ℂ)/8=(τ:ℂ)/8+z/2 by ring]
  ring

theorem B_holomorphic : DifferentiableOn ℂ (fun p : ℂ × ℂ => B (ofComplex p.1) p.2) {p | 0 < p.1.im} := by
  let V := {p : ℂ × ℂ | 0 < p.1.im}
  have ho : IsOpen V := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hτ (p : ℂ × ℂ) (hp : p ∈ V) : ((ofComplex p.1 : ℍ):ℂ) = p.1 := by
    exact congrArg (fun w : ℍ => (w:ℂ)) (ofComplex_apply_of_im_pos hp)
  have hm (k : ℕ) : DifferentiableOn ℂ (fun p : ℂ × ℂ => theta k (U p.1 p.2) p.1) V := by
    intro p hp
    exact ((joint k _ _ hp).differentiableAt.comp p (f:=fun x : ℂ × ℂ => (U x.1 x.2,x.1)) (by unfold U; fun_prop)).differentiableWithinAt
  have he : DifferentiableOn ℂ (fun p : ℂ × ℂ => front p.1 p.2) V := by
    intro p hp
    unfold front
    apply DifferentiableAt.differentiableWithinAt
    have hn : DifferentiableAt ℂ (fun x : ℂ × ℂ => e (x.1/8+x.2/2)) p := by unfold e; fun_prop
    have hd := ((differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp p differentiableAt_fst).pow 3
    simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_def,Pi.pow_apply,Function.comp_apply] using hn.mul (hd.inv (pow_ne_zero _ (eta_ne_zero hp)))
  have hE : DifferentiableOn ℂ (fun p : ℂ × ℂ => E2 (ofComplex p.1)) V :=
    (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).comp differentiableOn_fst (fun _ h => h)
  apply DifferentiableOn.congr (f:=fun p : ℂ × ℂ => (front p.1 p.2)^2*P^2*
    ((theta 1 (U p.1 p.2) p.1)^2-theta 0 (U p.1 p.2) p.1*theta 2 (U p.1 p.2) p.1)+
    P^2/12*E2 (ofComplex p.1)*(front p.1 p.2 * theta 0 (U p.1 p.2) p.1)^2)
  · exact (((he.pow 2).mul_const _).mul (((hm 1).pow 2).sub ((hm 0).mul (hm 2)))).add
      ((hE.const_mul _).mul ((he.mul (hm 0)).pow 2))
  · intro p hp
    unfold B
    rw [W_half (ofComplex p.1) p.2,half_eq,hτ p hp]

end SlowJacobi.AnalyticB
end
end

section
noncomputable section
namespace SlowJacobi.GeneratorsFourier
open Complex SlowJacobi.AnalyticG SlowJacobi.AnalyticB SlowJacobi.ThetaMoments SlowJacobi.JacobiWronskian
open UpperHalfPlane hiding I

def moment (k : ℕ) (τ : ℍ) (z : ℂ) := front τ z * theta k (U τ z) τ
def amp (k : ℕ) (p : ℤ × ℕ) : ℂ := (p.1:ℂ)^k * (if p.1%2=0 then 1 else -1) * etaCoeff p.2
def degree (p : ℤ × ℕ) : ℤ := tri p.1 + p.2

private theorem GeneratorsFourier_tri_nonneg (j : ℤ) : 0 ≤ tri j := by
  apply Int.ediv_nonneg _ (by decide)
  rcases le_or_gt 0 j with ha|ha
  · exact mul_nonneg ha (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos ha.le (by omega)

theorem moment_fourier (k : ℕ) (τ : ℍ) (z : ℂ) :
    HasSum (fun p : ℤ × ℕ => amp k p*e ((degree p:ℂ)*τ+((p.1:ℂ)+1/2)*z)) (moment k τ z) := by
  let f (j : ℤ) := (j:ℂ)^k*(if j%2=0 then (1:ℂ) else -1)*e ((tri j:ℂ)*τ+((j:ℂ)+1/2)*z)
  have hf : HasSum f (e (z/2)*theta k (U τ z) τ) := by
    apply (((all_summable k (U τ z) τ τ.im_pos).1.hasSum).mul_left (e (z/2))).congr_fun
    intro j
    have hj : 2*((tri j:ℤ):ℂ) = (j:ℂ)*(j+1) := by
      have hd := Int.two_dvd_mul_add_one j
      exact_mod_cast (by unfold tri; omega : 2*tri j=j*(j+1))
    have ht : jacobiTheta₂_term j (U τ z) τ = e ((j:ℂ)*(U τ z)+(j:ℂ)^2/2*τ) := by
      unfold jacobiTheta₂_term e
      congr 1
      ring
    have ph : z/2+((j:ℂ)*(U τ z)+(j:ℂ)^2/2*τ) =
      (j:ℂ)/2+((tri j:ℂ)*τ+((j:ℂ)+1/2)*z) := by
      unfold U
      linear_combination -((τ:ℂ)/2)*hj
    have H := congrArg e ph
    simp only [phase_add,theta_sign] at H
    unfold f
    rw [ht]
    simp only [phase_add]
    linear_combination -(j:ℂ)^k*H
  let g (n : ℕ) := etaCoeff n * (e τ)^n
  have hg : HasSum g (etaScalar (e τ)) := etaCoeff_hasSum _ (norm_e_lt _ τ.im_pos)
  have hp : Summable (fun p : ℤ × ℕ => f p.1*g p.2) :=
    summable_mul_of_summable_norm (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable)
  have hs := hf.mul hg hp
  have he : e (z/2)*theta k (U τ z) τ * etaScalar (e τ) = moment k τ z := by
    unfold moment front etaScalar
    rw [eta_factor,phase_add]
    field_simp [show e ((τ:ℂ)/8) ≠ 0 from exp_ne_zero _]
  rw [he] at hs
  apply hs.congr_fun
  rintro ⟨j,n⟩
  dsimp only [amp,f,g,degree]
  push_cast
  rw [← e_nat_mul]
  rw [show ((tri j:ℂ)+n)*τ+((j:ℂ)+1/2)*z =
    ((tri j:ℂ)*τ+((j:ℂ)+1/2)*z)+(n:ℂ)*τ by ring,phase_add]
  ring

theorem pair (k h : ℕ) : Expands.Weak (fun τ z => moment k τ z * moment h τ z) := by
  let d (p : (ℤ × ℕ) × (ℤ × ℕ)) := degree p.1+degree p.2
  let l (p : (ℤ × ℕ) × (ℤ × ℕ)) := p.1.1+p.2.1+1
  apply Expands.collect d l (fun p => amp k p.1 * amp h p.2)
  · intro p hp
    have hn (v : ℤ × ℕ) : 0 ≤ degree v := add_nonneg (GeneratorsFourier_tri_nonneg _) (Int.natCast_nonneg _)
    exact False.elim ((not_lt_of_ge (add_nonneg (hn p.1) (hn p.2))) hp)
  · intro τ z
    let f (j : ℕ) (p : ℤ × ℕ) := amp j p*e ((degree p:ℂ)*τ+((p.1:ℂ)+1/2)*z)
    have hf (j : ℕ) : HasSum (f j) (moment j τ z) := moment_fourier j τ z
    have hs : Summable (fun p : (ℤ × ℕ) × (ℤ × ℕ) => f k p.1*f h p.2) :=
      summable_mul_of_summable_norm (summable_norm_iff.mpr (hf k).summable) (summable_norm_iff.mpr (hf h).summable)
    apply ((hf k).mul (hf h) hs).congr_fun
    intro p
    dsimp only [f,d,l]
    push_cast
    rw [show ((degree p.1:ℂ)+degree p.2)*τ+((p.1.1:ℂ)+p.2.1+1)*z =
      ((degree p.1:ℂ)*τ+((p.1.1:ℂ)+1/2)*z)+((degree p.2:ℂ)*τ+((p.2.1:ℂ)+1/2)*z) by ring,phase_add]
    ring

theorem A_weak : Expands.Weak (fun τ z => AnalyticA.A τ z) := by
  change Expands.Weak (fun τ z => (half τ z)^2)
  simpa only [half_eq,moment,sq] using pair 0 0

theorem B_weak : Expands.Weak B := by
  have hp := Expands.smul (P^2) (Expands.sub (pair 1 1) (pair 0 2))
  have hq := Expands.smul (P^2/12) (Expands.mul Expands.E2 (pair 0 0))
  have h := Expands.add hp hq
  convert h using 1
  funext τ z
  rw [B,W_half,half_eq]
  unfold moment
  ring

end SlowJacobi.GeneratorsFourier
end
end

section
namespace SlowJacobi.AnalyticB
open Complex SlowJacobi.AnalyticG SlowJacobi.JacobiWronskian
open UpperHalfPlane hiding I

theorem B_zero (τ : ℍ) : B τ 0 = P^2 := by
  have hd : DifferentiableAt ℂ (generator τ) 0 := by
    have ho : IsOpen {p : ℂ × ℂ | 0 < p.1.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
    have hh := generator_holomorphic.differentiableAt (x:=((τ:ℂ),0)) (ho.mem_nhds τ.im_pos)
    exact hh.comp 0 (f:=fun w : ℂ => ((τ:ℂ),w)) (by fun_prop)
  have hlin : HasDerivAt (fun w : ℂ => w/2) (1/2) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).div_const 2
  have hg : HasDerivAt (generator τ) (4*(Real.pi:ℂ)*I) ((0:ℂ)/2) := by
    simpa only [zero_div,← prime_eq τ τ.im_pos,prime] using hd.hasDerivAt
  have hh : deriv (half τ) 0 = 4*(Real.pi:ℂ)*I*(1/2) := (hg.comp 0 hlin).deriv
  have h0 : half τ 0 = 0 := by simpa [half] using generator_zero τ τ.im_pos
  simp [B,W,hh,h0,P]
  ring

end SlowJacobi.AnalyticB
end

section
noncomputable section
namespace SlowJacobi.JacobiLift
open SlowJacobi.AnalyticG SlowJacobi.JacobiBasis
open Complex Filter MatrixGroups
open UpperHalfPlane hiding I
open scoped Topology Real

/-- Analytic transformation laws, with arbitrary integral weight and index. -/
structure Laws (k t : ℤ) (F : Func) : Prop where
  holo : DifferentiableOn ℂ (fun p : ℂ × ℂ => F (ofComplex p.1) p.2) {p | 0<p.1.im}
  modular : ∀ (g : SL(2,ℤ)) τ z, F (g • τ) (z/denom g τ) =
    denom g τ^k * e ((t:ℂ)*(g 1 0)*z^2/denom g τ)*F τ z
  ell : ∀ τ z (u v : ℤ), F τ (z+(u:ℂ)*τ+v) =
    e (-(t:ℂ)*((u:ℂ)^2*τ+2*u*z))*F τ z

theorem Laws.mul {k j t s : ℤ} {F H : Func} (f : Laws k t F) (h : Laws j s H) :
    Laws (k+j) (t+s) (fun τ z => F τ z*H τ z) := by
  refine ⟨f.holo.mul h.holo,?_,?_⟩
  · intro g τ z
    rw [f.modular,h.modular,zpow_add₀ (denom_ne_zero g τ)]
    push_cast
    rw [show ((t:ℂ)+s)*(g 1 0)*z^2/denom g τ =
      (t:ℂ)*(g 1 0)*z^2/denom g τ+(s:ℂ)*(g 1 0)*z^2/denom g τ by ring,phase_add]
    ring
  · intro τ z u v
    rw [f.ell,h.ell]
    push_cast
    rw [show -((t:ℂ)+s)*((u:ℂ)^2*τ+2*u*z) =
      -(t:ℂ)*((u:ℂ)^2*τ+2*u*z) + -(s:ℂ)*((u:ℂ)^2*τ+2*u*z) by ring,phase_add]
    ring

theorem Laws.add {k t : ℤ} {F H : Func} (f : Laws k t F) (h : Laws k t H) :
    Laws k t (fun τ z => F τ z+H τ z) := by
  exact ⟨f.holo.add h.holo,by intros; rw [f.modular,h.modular,mul_add],
    by intros; rw [f.ell,h.ell]; ring⟩

theorem Laws.one : Laws 0 0 (fun _ _ => 1) :=
  ⟨differentiableOn_const _,by intros; simp [e],by intros; simp [e]⟩

theorem Laws.zero (k t : ℤ) : Laws k t (fun _ _ => 0) :=
  ⟨differentiableOn_const _,by intros; simp,by intros; simp⟩

theorem Laws.pow {k t : ℤ} {F : Func} (f : Laws k t F) (n : ℕ) :
    Laws (k*n) (t*n) (fun τ z => F τ z^n) := by
  induction n with
  | zero => simpa using Laws.one
  | succ n ih => simpa [pow_succ,mul_add] using ih.mul f

theorem Laws.sum {ι : Type*} (s : Finset ι) {k t : ℤ} (F : ι→Func)
    (h : ∀ i ∈ s, Laws k t (F i)) : Laws k t (fun τ z => ∑ i ∈ s, F i τ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Laws.zero k t
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem weak_sum {ι : Type*} (s : Finset ι) (F : ι→Func)
    (h : ∀ i ∈ s, Expands.Weak (F i)) : Expands.Weak (fun τ z => ∑ i ∈ s, F i τ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Expands.const 0
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      Expands.add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Laws.ordinary {k : ℤ} (f : ModularForm 𝒮ℒ k) : Laws k 0 (fun τ _ => f τ) := by
  refine ⟨(UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).comp differentiableOn_fst
    (fun _ h => h),?_,by intros; simp [e]⟩
  intro g τ z
  simpa [e,Matrix.SpecialLinearGroup.mapGL] using SlashInvariantForm.slash_action_eqn'' (Γ:=𝒮ℒ) (k:=k) f (γ:=(Matrix.SpecialLinearGroup.mapGL ℝ) g) ⟨g,rfl⟩ τ

private theorem AnalyticGLaws_rawHolo (f : ℂ→ℂ→ℂ)
    (h : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p | 0<p.1.im}) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => f (ofComplex p.1) p.2) {p | 0<p.1.im} := by
  apply h.congr
  intro p hp
  simp [ofComplex_apply_of_im_pos hp]

abbrev G : Func := fun τ => generator τ
abbrev A : Func := fun τ => AnalyticA.A τ
abbrev B : Func := AnalyticB.B

theorem G_laws : Laws (-1) 2 G :=
  ⟨AnalyticGLaws_rawHolo _ generator_holomorphic,by intros; simpa using generator_modular _ _ _,
    by intros; simpa using generator_elliptic _ _ (im_pos _) _ _⟩

theorem A_laws : Laws (-2) 1 A :=
  ⟨AnalyticGLaws_rawHolo _ AnalyticA.A_holomorphic,by intros; simpa using AnalyticA.A_modular _ _ _,
    by intros; simpa using AnalyticA.A_elliptic _ _ (im_pos _) _ _⟩

theorem B_laws : Laws 0 1 B :=
  ⟨AnalyticB.B_holomorphic,by intros; simpa using AnalyticB.B_modular _ _ _,
    by intros; simpa using AnalyticB.B_elliptic _ _ _ _⟩

theorem synth_laws (n : ℕ) (v : Source n) : Laws 1 (n+1) (synth n G A B v) := by
  apply Laws.sum Finset.univ (fun i : Fin n => fun τ z => (v i) τ*G τ z*A τ z^i.val*B τ z^(n-1-i.val))
  intro i _
  have H := (((Laws.ordinary (v i)).mul G_laws).mul (A_laws.pow i.val)).mul (B_laws.pow (n-1-i.val))
  have hj := i.isLt
  have hv : ((n-1-i.val:ℕ):ℤ)=(n:ℤ)-1-i.val := by omega
  convert H using 1 <;> push_cast <;> rw [hv] <;> ring

theorem Laws.dilate {k t : ℤ} {F : Func} (f : Laws k t F) (d : ℕ) :
    Laws k (t*d^2) (fun τ z => F τ (d*z)) := by
  refine ⟨f.holo.comp (f:=fun p : ℂ × ℂ => (p.1,(d:ℂ)*p.2)) (by fun_prop) (fun _ h => h),?_,?_⟩
  · intro g τ z
    rw [show (d:ℂ)*(z/denom g τ) = (d*z)/denom g τ by ring,f.modular]
    push_cast
    congr 3 <;> ring
  · intro τ z u v
    rw [show (d:ℂ)*(z+(u:ℂ)*τ+v)=d*z+((d*u:ℤ):ℂ)*τ+((d*v:ℤ):ℂ) by push_cast;ring,f.ell]
    push_cast
    congr 2 <;> ring

theorem Laws.odd {t : ℤ} {F : Func} (f : Laws 1 t F) (τ : ℍ) (z : ℂ) :
    F τ (-z) = -F τ z := by
  have H := f.modular (-(1:SL(2,ℤ))) τ z
  have hd : denom (-1:SL(2,ℤ)) τ = -1 := by rw [ModularGroup.denom_apply]; simp
  rw [ModularGroup.SL_neg_smul,one_smul,hd] at H
  simpa [e,div_neg] using H

end SlowJacobi.JacobiLift
end
end

section
noncomputable section
namespace SlowJacobi.JacobiLift
open SlowJacobi.AnalyticG SlowJacobi.JacobiBasis
open Complex Filter MatrixGroups
open UpperHalfPlane hiding I
open scoped Topology Real

private theorem AnalyticGFamily_tri_nonneg (j : ℤ) : 0 ≤ tri j := by
  apply Int.ediv_nonneg _ (by decide)
  rcases le_or_gt 0 j with h|h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)

theorem G_weak : Expands.Weak G := by
  apply Expands.collect (fun p : ℤ × ℕ => tri p.1+p.2) (fun p => 2*p.1+1)
    (fun p => (if p.1%2=0 then (1:ℂ) else -1)*etaCoeff p.2)
  · intro p hp
    have := AnalyticGFamily_tri_nonneg p.1
    omega
  · intro τ z
    simpa using generator_fourier τ z τ.im_pos

theorem synth_weak (n : ℕ) (v : Source n) : weak (synth n G A B v) := by
  apply weak_sum Finset.univ (fun i : Fin n => fun τ z => (v i) τ*G τ z*A τ z^i.val*B τ z^(n-1-i.val))
  intro i _
  exact Expands.mul (Expands.mul (Expands.mul (Expands.modular _) G_weak)
    (Expands.pow GeneratorsFourier.A_weak _)) (Expands.pow GeneratorsFourier.B_weak _)

theorem Laws.slice {k t : ℤ} {F : Func} (h : Laws k t F) (τ : ℍ) (z : ℂ) :
    DifferentiableAt ℂ (F τ) z := by
  have ho : IsOpen {p : ℂ × ℂ | 0<p.1.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hh := h.holo.differentiableAt (x:=((τ:ℂ),z)) (ho.mem_nhds τ.im_pos)
  simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply] using
    hh.comp z (f:=fun w : ℂ => ((τ:ℂ),w)) (by fun_prop)

theorem G_derivative (τ : ℍ) : HasDerivAt (G τ) (4*(Real.pi:ℂ)*I) 0 := by
  rw [← prime_eq τ τ.im_pos]
  exact (G_laws.slice τ 0).hasDerivAt

theorem G_eventually_ne (τ : ℍ) : ∀ᶠ z in 𝓝[≠] (0:ℂ), G τ z ≠ 0 :=
  (G_derivative τ).eventually_ne (by simp [Real.pi_ne_zero])

theorem B_nonzero (τ : ℍ) : B τ 0 ≠ 0 := by
  change AnalyticB.B τ 0 ≠ 0
  rw [AnalyticB.B_zero]; simp [JacobiWronskian.P,Real.pi_ne_zero]

theorem B_eventually_ne (τ : ℍ) : ∀ᶠ z in 𝓝[≠] (0:ℂ), B τ z ≠ 0 :=
  ((B_laws.slice τ 0).continuousAt.eventually_ne (B_nonzero τ)).filter_mono nhdsWithin_le_nhds

theorem ratio_tends (τ : ℍ) : Tendsto (fun z => A τ z/B τ z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hD := (A_laws.slice τ 0).continuousAt.div (B_laws.slice τ 0).continuousAt (B_nonzero τ)
  have hAz : A τ 0=0 := by simp [A,AnalyticA.A,generator_zero _ τ.im_pos]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · change Tendsto (A τ / B τ) (𝓝[≠] 0) (𝓝 0)
    simpa only [Pi.div_apply,hAz,zero_div] using hD.tendsto.mono_left nhdsWithin_le_nhds
  · have hl : HasDerivAt (fun z : ℂ => z/2) (1/2) 0 := by simpa using (hasDerivAt_id (0:ℂ)).div_const 2
    have hg : HasDerivAt (G τ) (4*(Real.pi:ℂ)*I) ((0:ℂ)/2) := by simpa using G_derivative τ
    have hn := (hg.comp 0 hl).eventually_ne (c:=0) (by simp [Real.pi_ne_zero])
    filter_upwards [hn,B_eventually_ne τ] with z hz hb
    exact div_ne_zero (pow_ne_zero 2 hz) hb

def basisCoeffs (n : ℕ) := coefficientMap (synth n G A B) (synth_weak n)

theorem basisCoeffs_inj (n : ℕ) : Function.Injective (basisCoeffs n) :=
  coefficientMap_injective _ _ (synth_injective n G A B G_eventually_ne B_eventually_ne ratio_tends)

def upper (F : Func) (τ z : ℂ) := F (ofComplex τ) z

theorem upper_fourier {F : Func} {c : ℤ→ℤ→ℂ}
    (hc : ∀ (τ:ℍ) z, HasSum (fun p : ℤ×ℤ => c p.1 p.2*e ((p.1:ℂ)*τ+(p.2:ℂ)*z)) (F τ z)) :
    FourierExpansion (upper F) c := by
  intro τ z hτ
  simpa [upper,ofComplex_apply_of_im_pos hτ] using hc ⟨τ,hτ⟩ z

theorem Laws.coeff_symm {t : ℤ} {F : Func} {c : ℤ→ℤ→ℂ} (h : Laws 1 t F)
    (hc : FourierExpansion (upper F) c) : ∀ N L, c N (-L) = -c N L :=
  coeff_odd hc (fun τ z _ => h.odd (ofComplex τ) z)

theorem Laws.coeff_trans {k t : ℤ} {F : Func} {c : ℤ→ℤ→ℂ} (h : Laws k t F)
    (hc : FourierExpansion (upper F) c) : ∀ N L u, c (N+u*L+t*u^2) (L+2*t*u) = c N L := by
  apply coeff_translate t hc
  intro τ z hτ u
  simpa [upper,ofComplex_apply_of_im_pos hτ] using h.ell ⟨τ,hτ⟩ z u 0

end SlowJacobi.JacobiLift
end
end

section
noncomputable section
namespace SlowJacobi.JacobiLift
open SlowJacobi.AnalyticG SlowJacobi.JacobiBasis
open Complex Filter MatrixGroups
open UpperHalfPlane hiding I
open scoped Topology Real
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm)

theorem Laws.toProject {m : ℕ} {F : Func} {c : ℤ→ℤ→ℂ} (h : Laws 0 m F)
    (hn : ∀ k l, k<0 → c k l=0) (hs : FourierExpansion (upper F) c) :
    IsWeakJacobiForm m (fun p => upper F p.1 p.2) c := by
  refine ⟨h.holo,?_,?_,hn,hs⟩
  · intro a b c d hab τ z hτ
    let g : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using hab⟩
    let w : ℍ := ⟨τ,hτ⟩
    have hmo : ((g • w : ℍ):ℂ) = ((a:ℂ)*τ+b)/((c:ℂ)*τ+d) := by
      rw [coe_specialLinearGroup_apply]
      simp [g,w]
    have hden : denom g w = (c:ℂ)*τ+d := by rw [ModularGroup.denom_apply]; rfl
    have hC : g 1 0=c := rfl
    rw [← hmo]
    simpa [upper,ofComplex_apply_of_im_pos hτ,hden,hC,e,OMA.S_arxiv_2011_02611.e,w] using h.modular g w z
  · intro u v τ z hτ
    simpa [upper,ofComplex_apply_of_im_pos hτ,e,OMA.S_arxiv_2011_02611.e] using h.ell ⟨τ,hτ⟩ z u v

private theorem AnalyticGGeneric_prod_weak {f : ℤ→ℤ→ℂ} (h : ∀ k l, k<0 → f k l=0) (d : ℕ)
    (k l : ℤ) (hk : k<0) : productCoeff d etaCoeff f k l=0 := by
  unfold productCoeff
  trans (∑' _ : ℤ, (0:ℂ))
  swap
  · simp
  apply tsum_congr
  intro j
  dsimp only
  rw [Finset.sum_eq_zero,mul_zero]
  intro i _
  have hj : 0 ≤ tri j := by
    apply Int.ediv_nonneg _ (by decide)
    rcases le_or_gt 0 j with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  rw [h _ _ (by omega),mul_zero]

private theorem AnalyticGGeneric_prod_nonzero {f : ℤ→ℤ→ℂ} {t : ℤ} (ht : 0<t)
    (hn : ∀ k l, k<0 → f k l=0) (hE : ∀ N L u, f (N+u*L+t*u^2) (L+2*t*u)=f N L)
    (hf : f≠0) {d : ℕ} (hd : 0<d) : ∃ N L, productCoeff d etaCoeff f N L ≠ 0 := by
  have hne : ∃ N L, f N L ≠ 0 := by
    by_contra! h
    exact hf (by funext N L; exact h N L)
  apply Torsion.coeff_nonzero d t (t^2) (by exact_mod_cast hd) (Torsion.scalarCoeff etaCoeff f)
  · exact Torsion.scalar_weak _ _ hn
  · exact Torsion.scalar_nonzero _ (by rw [etaCoeff_zero];norm_num) _ hn hne
  · intro N L h
    exact Torsion.scalar_polarity_bound t (t^2) ht.le _ _ (fun _ _ =>
      Torsion.weak_polarity_bound t ht f hn hE) h

/-- The generic, all-index half of H2, including the exact triangular Fourier
convolution and nonvanishing for every nonzero vector in the constructed space. -/
theorem generic (m d t : ℕ) (hd : 0<d) (ht : 2≤t) (hm : m=t+2*d^2) :
    ∃ (V : Submodule ℂ (ℤ→ℤ→ℂ)) (a : ℕ→ℂ), FiniteDimensional ℂ V ∧
      ((t+2)^2+6)/12-1 ≤ Module.finrank ℂ V ∧
      (∀ f ∈ V, (∀ N L : ℤ, N<0 → f N L=0) ∧
        (∀ N L, f N (-L) = -f N L) ∧
        ∀ N L k, f (N+k*L+(t:ℤ)*k^2) (L+2*(t:ℤ)*k)=f N L) ∧
      ∀ f ∈ V, f≠0 → ∃ φ, IsWeakJacobiForm m φ (productCoeff d a f) ∧
        ∃ N L, productCoeff d a f N L ≠ 0 := by
  let n := t-1
  have hnt : n+1=t := by dsimp [n]; omega
  have hn3 : n+3=t+2 := by omega
  let L := basisCoeffs n
  refine ⟨L.range,etaCoeff,inferInstance,?_,?_,?_⟩
  · rw [lift_range_dimension L (basisCoeffs_inj n),hn3]
  · rintro f ⟨v,rfl⟩
    have hL : Laws 1 t (synth n G A B v) := by simpa only [← hnt,Nat.cast_add,Nat.cast_one] using synth_laws n v
    have hc := (synth_weak n v).choose_spec
    exact ⟨hc.1,hL.coeff_symm (upper_fourier hc.2),hL.coeff_trans (upper_fourier hc.2)⟩
  · rintro f ⟨v,rfl⟩ hf
    have hL : Laws 1 t (synth n G A B v) := by simpa only [← hnt,Nat.cast_add,Nat.cast_one] using synth_laws n v
    have hc := (synth_weak n v).choose_spec
    have he := hL.coeff_trans (upper_fourier hc.2)
    let F : Func := fun τ z => G τ (d*z)*synth n G A B v τ z
    have hP : Laws 0 m F := by
      have I := (G_laws.dilate d).mul hL
      convert I using 1 <;> norm_num [hm] <;> ring
    refine ⟨fun p => upper F p.1 p.2,hP.toProject (AnalyticGGeneric_prod_weak hc.1 d) ?_,
      AnalyticGGeneric_prod_nonzero (by exact_mod_cast (by omega : 0<t)) hc.1 he hf hd⟩
    apply upper_fourier
    intro τ z
    exact product_fourier d _ _ τ z τ.im_pos hc.1 (hc.2 τ z)
end SlowJacobi.JacobiLift
end
end

section
namespace SlowJacobi

/-- The distance from an integer to the closest odd multiple of a positive integer. -/
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

theorem oddDistance_le (t x j : ℤ) (ht : 0 < t) :
    oddDistance t x ≤ |t * (2 * j + 1) - x| := by
  let q := x / (2 * t)
  let r := x % (2 * t)
  have hsplit : r + 2 * t * q = x := Int.emod_add_mul_ediv x (2 * t)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * t := Int.emod_lt_of_pos _ (by omega)
  change |r - t| ≤ _
  have hd : |r - t| ≤ t := abs_le.mpr (by constructor <;> omega)
  have heq : t * (2 * j + 1) - x = 2 * t * (j - q) + (t - r) := by
    rw [← hsplit]
    ring
  rw [heq]
  rcases lt_trichotomy j q with h | h | h
  · have hmul : 2 * t * (j - q) ≤ 2 * t * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (neg_le_abs _))
  · subst j
    simp [abs_sub_comm]
  · have hmul : 2 * t * 1 ≤ 2 * t * (j - q) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (le_abs_self _))

theorem oddDistance_attained (t x : ℤ) : ∃ j : ℤ,
    |t * (2 * j + 1) - x| = oddDistance t x := by
  use x / (2 * t)
  have hx := Int.emod_add_mul_ediv x (2 * t)
  unfold oddDistance
  rw [← abs_neg (x % (2 * t) - t)]
  congr 1
  linarith only [hx]

/-- Polarization identity for the product of a theta coefficient and a coefficient
of index t. The theta frequency u and charge v are specified without division. -/
theorem product_discriminant_identity (b t m j N L u v e : ℤ)
    (hm : 2 * m = 2 * t + b ^ 2)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1)) :
    2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) =
      2 * m * (4 * t * N - L ^ 2) + (t * (2 * j + 1) - b * L) ^ 2 -
        t * (m - 2 * b ^ 2) + 8 * t * m * e := by
  apply Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (2 * L ^ 2 + t * (2 * j + 1) ^ 2) * hm +
    8 * t * m * hu - (t * (2 * v + b * (2 * j + 1)) + 4 * t * L) * hv

/-- A sufficient discriminant bound for every term in the product. -/
theorem product_polarity (b t m j N L u v e : ℤ)
    (ht : 0 < t) (hm : 2 * m = 2 * t + b ^ 2) (he : 0 ≤ e)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1))
    (hcoeff : t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤
      2 * m * (4 * t * N - L ^ 2)) :
    -(b ^ 2) ≤ 4 * m * (N + u + e) - (L + v) ^ 2 := by
  have hm₀ : 0 ≤ m := by nlinarith [sq_nonneg b]
  have herr : 0 ≤ 8 * t * m * e := by positivity
  have hs := oddDistance_le t (b * L) j ht
  have hsq := pow_le_pow_left₀ (abs_nonneg (b * L % (2 * t) - t)) hs 2
  rw [sq_abs (t * (2 * j + 1) - b * L)] at hsq
  change oddDistance t (b * L) ^ 2 ≤ _ at hsq
  have hid := product_discriminant_identity b t m j N L u v e hm hu hv
  by_contra! h
  have hh : 2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

/-- Number of nonnegative representative exponents failing the coefficient condition. -/
def badCount (t m b r : ℤ) : ℕ :=
  ((2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 +
     8 * m * t - 1) / (8 * m * t)).toNat

theorem bad_iff_lt_badCount (t m b r : ℤ) (N : ℕ) (ht : 0 < t) (hm : 0 < m) :
    2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ N < badCount t m b r := by
  unfold badCount
  rw [Int.lt_toNat]
  have hden : 0 < 8 * m * t := by positivity
  set D := 8 * m * t
  set A := 2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2
  have hh : 2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ (N : ℤ) * D < A := by
    dsimp [D, A]
    constructor <;> intro h <;> linarith only [h]
  rw [hh]
  change _ ↔ _ < (A + D - 1) / D
  conv_rhs => rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hden, add_mul, one_mul]
  omega

/-- Elliptic translation of the charge preserves the discriminant and the
distance used by the coefficient test. -/
theorem translate_invariants (b t N L k : ℤ) :
    (4 * t * (N + k * L + t * k ^ 2) - (L + 2 * t * k) ^ 2 =
      4 * t * N - L ^ 2) ∧
    oddDistance t (b * (L + 2 * t * k)) = oddDistance t (b * L) := by
  constructor
  · ring
  · unfold oddDistance
    rw [show b * (L + 2 * t * k) = b * L + (b * k) * (2 * t) by ring]
    simp

theorem oddDistance_neg (t x : ℤ) (ht : 0 < t) : oddDistance t (-x) = oddDistance t x := by
  have h (y : ℤ) : oddDistance t (-y) ≤ oddDistance t y := by
    obtain ⟨j, hj⟩ := oddDistance_attained t y
    rw [← hj]
    calc
      oddDistance t (-y) ≤ |t * (2 * (-j - 1) + 1) - -y| := oddDistance_le _ _ _ ht
      _ = |t * (2 * j + 1) - y| := by
        rw [show t * (2 * (-j - 1) + 1) - -y = -(t * (2 * j + 1) - y) by ring, abs_neg]
  exact le_antisymm (h x) (by simpa using h (-x))

/-- For even b, the coefficient condition is the sharp bound when individual
theta terms are considered. -/
theorem coeff_bound_iff (b t m N L : ℤ) (ht : 0 < t) (hm : 2 * m = 2 * t + b ^ 2)
    (hb : 2 ∣ b) :
    (t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤ 2 * m * (4 * t * N - L ^ 2)) ↔
    ∀ j e : ℤ, 0 ≤ e → -(b ^ 2) ≤
      4 * m * (N + j * (j + 1) / 2 + e) - (L + b * (2 * j + 1) / 2) ^ 2 := by
  have hu (j : ℤ) : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
    have h := Int.two_dvd_mul_add_one j
    omega
  have hv (j : ℤ) : 2 * (b * (2 * j + 1) / 2) = b * (2 * j + 1) := by
    have h := dvd_mul_of_dvd_left hb (2 * j + 1)
    omega
  constructor
  · intro h j e he
    exact product_polarity _ _ _ _ _ _ _ _ _ ht hm he (hu j) (hv j) h
  · intro h
    obtain ⟨j, hj⟩ := oddDistance_attained t (b * L)
    have hsq := congrArg (fun z : ℤ => z ^ 2) hj
    simp only [sq_abs] at hsq
    have hid := product_discriminant_identity b t m j N L _ _ 0 hm (hu j) (hv j)
    simp only [mul_zero, add_zero, hsq] at hid
    have hh := h j 0 (by decide)
    simp only [add_zero] at hh
    have hpos := mul_nonneg (show 0 ≤ 2 * t by omega) (sub_nonneg.mpr hh)
    rw [sub_neg_eq_add] at hpos
    omega

end SlowJacobi
end

section
namespace SlowJacobi

abbrev Coefficients := ℤ → ℤ → ℂ

/-- The three coefficient laws needed for the finite reduction. -/
structure CoefficientLaws (t : ℤ) (c : Coefficients) : Prop where
  weak : ∀ N L, N < 0 → c N L = 0
  odd : ∀ N L, c N (-L) = -c N L
  elliptic : ∀ N L k, c (N + k * L + t * k ^ 2) (L + 2 * t * k) = c N L

def coefficientBound (t m b N L : ℤ) : Prop :=
  t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤ 2 * m * (4 * t * N - L ^ 2)

def totalBad (t : ℕ) (m b : ℤ) : ℕ :=
  ∑ i : Fin (t - 1), badCount (t : ℤ) m b ((i.val : ℤ) + 1)

private theorem Kernel_bound_neg {t m b N L : ℤ} (ht : 0 < t) :
    coefficientBound t m b N (-L) ↔ coefficientBound t m b N L := by
  simp [coefficientBound, oddDistance_neg t _ ht]

private theorem Kernel_bound_translate (t m b N L k : ℤ) :
    coefficientBound t m b (N + k * L + t * k ^ 2) (L + 2 * t * k) ↔
      coefficientBound t m b N L := by
  obtain ⟨h₁, h₂⟩ := translate_invariants b t N L k
  simp [coefficientBound, h₁, h₂]

/-- It suffices to test the positive charges strictly less than the index. -/
theorem bounds_of_charge_representatives {t m b : ℤ} {c : Coefficients}
    (ht : 0 < t) (hc : CoefficientLaws t c)
    (hreps : ∀ (n : ℕ) (r : ℤ), 0 < r → r < t → c n r ≠ 0 →
      coefficientBound t m b n r) :
    ∀ N L : ℤ, c N L ≠ 0 → coefficientBound t m b N L := by
  intro N L hn
  let k := (L + t) / (2 * t)
  let r := (L + t) % (2 * t) - t
  have heq : r + 2 * t * k = L := by
    have := Int.emod_add_mul_ediv (L + t) (2 * t)
    dsimp [r, k]
    omega
  let M := N - k * r - t * k ^ 2
  have hM : M + k * r + t * k ^ 2 = N := by dsimp [M]; ring
  have hn' : c M r ≠ 0 := by
    rw [← hc.elliptic M r k, hM, heq]
    exact hn
  rw [← hM, ← heq, Kernel_bound_translate]
  have hpos : 0 ≤ M := by
    by_contra! h
    exact hn' (hc.weak M r h)
  have hrlo : -t ≤ r := by
    dsimp [r]
    have := Int.emod_nonneg (L + t) (show (2 * t : ℤ) ≠ 0 by omega)
    omega
  have hrhi : r < t := by
    dsimp [r]
    have := Int.emod_lt_of_pos (L + t) (show 0 < 2 * t by omega)
    omega
  have hzero : r ≠ 0 := by
    rintro h
    have hneg := hc.odd M r
    simp only [h, neg_zero] at hn' hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have hlast : r ≠ -t := by
    rintro h
    rw [h] at hn'
    have hneg := hc.odd M t
    have hell := hc.elliptic M (-t) 1
    have he : c M t = c M (-t) := by
      convert hell using 2 <;> ring
    rw [he] at hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have rep (s : ℤ) (hs : 0 < s) (hs' : s < t) (hn'' : c M s ≠ 0) :
      coefficientBound t m b M s := by
    have hh := hreps M.toNat s hs hs'
    rw [Int.toNat_of_nonneg hpos] at hh
    exact hh hn''
  rcases lt_or_gt_of_ne hzero with h | h
  · apply (Kernel_bound_neg (L := r) ht).mp
    apply rep (-r) (by omega) (by omega)
    rw [hc.odd]
    exact neg_ne_zero.mpr hn'
  · exact rep r h hrhi hn'

private abbrev Kernel_BadIndex (t : ℕ) (m b : ℤ) :=
  Σ i : Fin (t - 1), Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1))

/-- If there are fewer exceptional coefficient positions than independent
coefficient arrays, a nonzero array satisfies the bound at every position. -/
theorem exists_nonzero_bounded (V : Submodule ℂ Coefficients) [FiniteDimensional ℂ V]
    (t : ℕ) (m b : ℤ) (ht : 0 < t) (hm : 0 < m)
    (hlaws : ∀ c : V, CoefficientLaws t c.val)
    (hdim : totalBad t m b < Module.finrank ℂ V) :
    ∃ c : V, c ≠ 0 ∧ ∀ N L : ℤ, c.val N L ≠ 0 → coefficientBound t m b N L := by
  classical
  let E : V →ₗ[ℂ] (Kernel_BadIndex t m b → ℂ) :=
    { toFun := fun c i => c.val (i.2.val : ℤ) ((i.1.val : ℤ) + 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hdim' : Module.finrank ℂ (Kernel_BadIndex t m b → ℂ) < Module.finrank ℂ V := by
    simpa [Kernel_BadIndex, totalBad, Module.finrank_pi, Fintype.card_sigma] using hdim
  obtain ⟨c, hker, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hdim')
  refine ⟨c, hc, bounds_of_charge_representatives (by exact_mod_cast ht) (hlaws c) ?_⟩
  intro n r hr hr' hn
  by_contra h
  have hbad : n < badCount (t : ℤ) m b r :=
    (bad_iff_lt_badCount _ _ _ _ _ (by exact_mod_cast ht) hm).mp (lt_of_not_ge h)
  let i : Fin (t - 1) := ⟨(r - 1).toNat, by omega⟩
  have hi : (i.val : ℤ) + 1 = r := by dsimp [i]; omega
  let j : Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1)) := ⟨n, by simpa [hi] using hbad⟩
  have hE : E c = 0 := hker
  have hz := congrFun hE (⟨i, j⟩ : Kernel_BadIndex t m b)
  change c.val n ((i.val : ℤ) + 1) = 0 at hz
  exact hn (hi ▸ hz)

end SlowJacobi
end

section
namespace SlowJacobi.Small

structure EvenLaws (m : ℤ) (c : Coefficients) : Prop where
  weak : ∀ n l, n < 0 → c n l = 0
  even : ∀ n l, c n (-l) = c n l
  elliptic : ∀ n l k, c (n+k*l+m*k^2) (l+2*m*k) = c n l

def Safe (m b n l : ℤ) : Prop :=
  l^2 - 4*m*n ≤ b^2 ∧ ∀ h : ℤ, 0 ≤ b^2*n+b*h*l+m*h^2

theorem Safe.translate {m b n l : ℤ} (h : Safe m b n l) (k : ℤ) :
    Safe m b (n+k*l+m*k^2) (l+2*m*k) := by
  constructor
  · nlinarith only [h.1]
  · intro j
    nlinarith only [h.2 (j+b*k)]

theorem Safe.neg {m b n l : ℤ} (h : Safe m b n l) : Safe m b n (-l) := by
  constructor
  · nlinarith only [h.1]
  · intro j
    nlinarith only [h.2 (-j)]

theorem safe_of_representatives {m b : ℕ} (hm : 0 < m) {c : Coefficients}
    (hc : EvenLaws m c) (hreps : ∀ (n r : ℕ), r ≤ m → c n r ≠ 0 → Safe m b n r) :
    ∀ n l, c n l ≠ 0 → Safe m b n l := by
  intro n l hn
  let k := (l+m)/(2*m)
  let r := (l+m)%(2*m)-(m:ℤ)
  have eqL : r+2*m*k=l := by
    have := Int.emod_add_mul_ediv (l+m) (2*m)
    dsimp [r,k]
    omega
  let N := n-k*r-m*k^2
  have eqN : N+k*r+m*k^2=n := by dsimp [N]; ring
  have hNr : c N r ≠ 0 := by rw [← hc.elliptic N r k,eqN,eqL]; exact hn
  have hN : 0 ≤ N := by by_contra! h; exact hNr (hc.weak N r h)
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hr : -(m:ℤ) ≤ r ∧ r < m := by
    have := Int.emod_nonneg (l+m) (show (2*(m:ℤ))≠0 by omega)
    have := Int.emod_lt_of_pos (l+m) (show 0<2*(m:ℤ) by omega)
    dsimp [r]; omega
  have rep (s : ℤ) (hs : 0 ≤ s) (hs' : s ≤ m) (hc' : c N s ≠ 0) : Safe m b N s := by
    have hh := hreps N.toNat s.toNat (by omega)
    simpa [Int.toNat_of_nonneg hN,Int.toNat_of_nonneg hs] using hh (by simpa [Int.toNat_of_nonneg hN,Int.toNat_of_nonneg hs] using hc')
  rw [←eqN,←eqL]
  apply Safe.translate
  by_cases hs : 0 ≤ r
  · exact rep r hs (by omega) hNr
  · have hh := rep (-r) (by omega) (by omega) (by simpa [hc.even] using hNr)
    simpa using hh.neg

def finiteSafe (m b n r : ℕ) : Bool :=
  decide (r^2 ≤ b^2+4*m*n ∧ ∀ j : Fin (b+1), b*j.val*r ≤ b^2*n+m*j.val^2)

theorem safe_of_finiteSafe {m b n r : ℕ} (hr : r ≤ m) (hf : finiteSafe m b n r = true) :
    Safe m b n r := by
  simp only [finiteSafe,decide_eq_true_eq] at hf
  have hpol : (r:ℤ)^2 ≤ (b:ℤ)^2+4*(m:ℤ)*n := by exact_mod_cast hf.1
  constructor
  · linarith only [hpol]
  · intro h
    by_cases hh : 0 ≤ h
    · positivity
    by_cases hb : -h ≤ b
    · let j : Fin (b+1) := ⟨(-h).toNat,by omega⟩
      have hj : (j.val:ℤ)=-h := by dsimp [j]; omega
      have H : (b:ℤ)*j.val*r ≤ (b:ℤ)^2*n+(m:ℤ)*(j.val:ℤ)^2 := by exact_mod_cast hf.2 j
      rw [hj] at H
      linarith only [H]
    · have hl : (b:ℤ)*r ≤ (m:ℤ)*(-h) := by
        calc (b:ℤ)*r ≤ b*m := by gcongr
             _ ≤ m*(-h) := by rw [mul_comm]; gcongr; omega
      nlinarith only [mul_nonneg (show 0 ≤ -h by omega) (sub_nonneg.mpr hl),
        mul_nonneg (sq_nonneg (b:ℤ)) (Int.natCast_nonneg n)]

theorem safe_of_large {m b n r : ℕ} (hm : 0 < m) (hr : r ≤ m) (hn : m ≤ n) :
    Safe m b n r := by
  have h₁ : (r:ℤ)*r ≤ (m:ℤ)*n := by
    gcongr <;> omega
  have h₂ : 0 ≤ (m:ℤ)*n := by positivity
  have hd : 0 ≤ 4*(m:ℤ)*n-(r:ℤ)^2 := by nlinarith only [h₁,h₂]
  constructor
  · nlinarith only [hd,sq_nonneg (b:ℤ)]
  · intro h
    have H : (0:ℤ) ≤ 4*(m:ℤ)*((b:ℤ)^2*n+b*h*r+m*h^2) := by
      nlinarith only [mul_nonneg (sq_nonneg (b:ℤ)) hd,sq_nonneg ((b:ℤ)*r+2*m*h)]
    exact nonneg_of_mul_nonneg_right H (by positivity)

def badPairs (m b : ℕ) : Finset (Fin (m+1) × Fin m) :=
  Finset.univ.filter (fun p => finiteSafe m b p.2.val p.1.val = false)

theorem exists_safe {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (m b : ℕ) (hm : 0 < m) (C : V →ₗ[ℂ] Coefficients) (laws : ∀ v, EvenLaws m (C v))
    (hd : (badPairs m b).card < Module.finrank ℂ V) :
    ∃ v : V, v ≠ 0 ∧ ∀ n l, C v n l ≠ 0 → Safe m b n l := by
  classical
  let E : V →ₗ[ℂ] (↥(badPairs m b) → ℂ) :=
    { toFun := fun v i => C v (i.val.2.val:ℤ) (i.val.1.val:ℤ)
      map_add' := by intros; funext; simp
      map_smul' := by intros; funext; simp }
  have hdim : Module.finrank ℂ (↥(badPairs m b) → ℂ) < Module.finrank ℂ V := by
    simpa [Module.finrank_pi] using hd
  obtain ⟨v,hv,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=E) hdim)
  refine ⟨v,hnz,safe_of_representatives hm (laws v) ?_⟩
  intro n r hr hnr
  by_cases hn : m ≤ n
  · exact safe_of_large hm hr hn
  apply safe_of_finiteSafe hr
  by_contra! hf
  let p : Fin (m+1) × Fin m := (⟨r,by omega⟩,⟨n,by omega⟩)
  have hp : p ∈ badPairs m b := by simpa [badPairs,p] using hf
  have hE : E v=0 := hv
  exact hnr (congrFun hE ⟨p,hp⟩)

end SlowJacobi.Small
end

section
namespace SlowJacobi.Small

def basicIndex (m : ℕ) := (0 < m ∧ m ≤ 11) ∨ m=19

private def SmallArithmetic_evenOrder (m : ℕ) := if m=19 ∨ m=11 then 3 else if m=5 ∨ (7 ≤ m ∧ m ≤ 10) then 2 else 1

theorem basic_gap (m : ℕ) (hm : basicIndex m) : ∃ b : ℕ, 0 < b ∧ b^2 ≤ m ∧
    (badPairs m b).card < ((m+3)^2+6)/12 := by
  refine ⟨SmallArithmetic_evenOrder m,?_⟩
  rcases hm with ⟨hm,hm'⟩|rfl
  · interval_cases m <;> decide +kernel
  · decide +kernel

/-- Sum the entries at charges 1 through n. -/
def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f (n+1)

theorem sumUp_eq (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp [sumUp, ih, Finset.sum_range_succ]

theorem sum_Ico_eq (f : ℕ → ℕ) (t : ℕ) : ∑ i ∈ Finset.Ico 1 t, f i = sumUp f (t - 1) := by
  rw [Finset.sum_Ico_eq_sum_range, sumUp_eq]
  simp [Nat.add_comm]
private def SmallArithmetic_oddOrder : ℕ → ℕ
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 23 | 24 | 27 | 33 => 2
  | 22 | 25 | 26 | 28 | 29 | 30 | 31 | 32 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 51 | 52 | 54 | 55 | 56 | 57 | 58 | 60 => 3
  | 50 | 53 | 59 | 61 | 62 => 4
  | 94 => 5
  | _ => 0

theorem other_gap (m : ℕ) (hm : 0 < m) (hsmall : m ≤ 62 ∨ m=94) (hb : ¬ basicIndex m) :
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m=t+2*d^2 ∧
      (∑ r ∈ Finset.Ico 1 t, badCount t m (2*(d:ℤ)) r) < ((t+2)^2+6)/12-1 := by
  refine ⟨SmallArithmetic_oddOrder m,m-2*(SmallArithmetic_oddOrder m)^2,?_⟩
  rw [sum_Ico_eq]
  have h12 : 12 ≤ m := by unfold basicIndex at hb; omega
  rcases hsmall with hm'|rfl
  · interval_cases m <;> first | exact False.elim (hb (Or.inr rfl)) | decide +kernel
  · decide +kernel

end SlowJacobi.Small
end

section
noncomputable section
namespace SlowJacobi.Small
open SlowJacobi.AnalyticG SlowJacobi.JacobiLift SlowJacobi.JacobiBasis
open Complex Filter MatrixGroups
open UpperHalfPlane hiding I
open scoped Topology Real Polynomial

abbrev EvenSource (m : ℕ) := (i : Fin (m+1)) → ModularForm 𝒮ℒ ((2*i.val:ℕ):ℤ)

theorem evenSource_dimension (m : ℕ) :
    Module.finrank ℂ (EvenSource m) = ((m+3)^2+6)/12 := by
  have H := source_dimension m
  unfold Source at H
  rw [Module.finrank_pi_fintype] at H
  unfold EvenSource
  rw [Module.finrank_pi_fintype,Fin.sum_univ_succ]
  have hzero : Module.finrank ℂ (ModularForm 𝒮ℒ 0)=1 := by
    exact (component_dimension 0).trans (by decide)
  change Module.finrank ℂ (ModularForm 𝒮ℒ 0) + (∑ i : Fin m, Module.finrank ℂ (ModularForm 𝒮ℒ ((2*(i.val+1):ℕ):ℤ))) = _
  rw [hzero,H]
  have h : 1 ≤ ((m+3)^2+6)/12 := by
    apply Nat.le_div_iff_mul_le (by decide) |>.mpr
    nlinarith only [Nat.zero_le (m^2),Nat.zero_le m]
  omega

def evenSynth (m : ℕ) : EvenSource m →ₗ[ℂ] Func where
  toFun v τ z := ∑ i, (v i) τ*A τ z^i.val*B τ z^(m-i.val)
  map_add' v w := by funext τ z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c v := by funext τ z; simp [Finset.mul_sum,mul_assoc]

theorem evenSynth_injective (m : ℕ) : Function.Injective (evenSynth m) := by
  classical
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  funext i
  apply DFunLike.ext
  intro τ
  let p : ℂ[X] := ∑ j : Fin (m+1), Polynomial.monomial j.val ((v j) τ)
  have hP : p=0 := by
    by_contra hp
    have he := (ratio_tends τ).mono_right (nhdsNE_le_cofinite (0:ℂ)) (Polynomial.eventually_cofinite_not_isRoot hp)
    obtain ⟨z,hzB,hz⟩ := ((B_eventually_ne τ).and he).exists
    have H := congrFun (congrFun hv τ) z
    change (∑ j : Fin (m+1), (v j) τ*A τ z^j.val*B τ z^(m-j.val)) = 0 at H
    have hsum : (p.eval (A τ z / B τ z))*(B τ z^(m))=0 := by
      rw [← H]
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hpow : B τ z^(m) = B τ z^j.val*B τ z^(m-j.val) := by
        rw [← pow_add,show j.val+(m-j.val)=m by omega]
      rw [hpow,div_pow]
      field_simp
    exact hz ((mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hzB))
  have H := congrArg (fun p : ℂ[X] => p.coeff i.val) hP
  simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,← Fin.ext_iff] using H


theorem evenSynth_weak (m : ℕ) (v : EvenSource m) : weak (evenSynth m v) := by
  apply weak_sum Finset.univ (fun i : Fin (m+1) => fun τ z => (v i) τ*A τ z^i.val*B τ z^(m-i.val))
  intro i _
  exact Expands.mul (Expands.mul (Expands.modular _)
    (Expands.pow GeneratorsFourier.A_weak _)) (Expands.pow GeneratorsFourier.B_weak _)

theorem evenSynth_laws (m : ℕ) (v : EvenSource m) : Laws 0 m (evenSynth m v) := by
  apply Laws.sum Finset.univ (fun i : Fin (m+1) => fun τ z => (v i) τ*A τ z^i.val*B τ z^(m-i.val))
  intro i _
  have H := ((Laws.ordinary (v i)).mul (A_laws.pow i.val)).mul (B_laws.pow (m-i.val))
  have hj := i.isLt
  have hv : ((m-i.val:ℕ):ℤ)=(m:ℤ)-i.val := by omega
  convert H using 1 <;> push_cast <;> try rw [hv] <;> ring

def evenCoeffs (m : ℕ) := coefficientMap (evenSynth m) (evenSynth_weak m)

theorem evenCoeffs_inj (m : ℕ) : Function.Injective (evenCoeffs m) :=
  coefficientMap_injective _ _ (evenSynth_injective m)

private theorem SmallBasis_even_of_laws {t : ℤ} {F : Func} (f : Laws 0 t F) (τ : ℍ) (z : ℂ) :
    F τ (-z) = F τ z := by
  have H := f.modular (-(1:SL(2,ℤ))) τ z
  have hd : denom (-1:SL(2,ℤ)) τ = -1 := by rw [ModularGroup.denom_apply]; simp
  rw [ModularGroup.SL_neg_smul,one_smul,hd] at H
  simpa [e,div_neg] using H

private def SmallBasis_flip : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

theorem evenCoeffs_laws (m : ℕ) (v : EvenSource m) : EvenLaws m (evenCoeffs m v) := by
  let c := evenCoeffs m v
  let F := evenSynth m v
  have H := evenSynth_laws m v
  have hsum : FourierExpansion (upper F) c := upper_fourier (evenSynth_weak m v).choose_spec.2
  refine ⟨(evenSynth_weak m v).choose_spec.1,?_,H.coeff_trans hsum⟩
  intro n l
  have H' : FourierExpansion (upper F) (fun n l => c n (-l)) := by
    intro τ z hτ
    have h := SmallBasis_flip.hasSum_iff.mpr (hsum τ (-z) hτ)
    rw [show upper F τ (-z)=upper F τ z from SmallBasis_even_of_laws H _ _] at h
    apply h.congr_fun
    rintro ⟨x,y⟩
    dsimp [SmallBasis_flip]
    push_cast
    ring_nf
  exact congrFun (congrFun (expansion_unique H' hsum) n) l

end SlowJacobi.Small
end
end

section
noncomputable section
namespace SlowJacobi.Small
open SlowJacobi.JacobiLift
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm)

theorem basic_forms (m : ℕ) (hm : 0 < m) (hbasic : basicIndex m) :
    ∃ (b : ℕ) (F : ℂ × ℂ → ℂ) (c : Coefficients), 0 < b ∧ b^2 ≤ m ∧
      IsWeakJacobiForm m F c ∧ (∃ N L, c N L ≠ 0) ∧ ∀ N L, c N L ≠ 0 → Safe m b N L := by
  obtain ⟨b,hb,hbm,hgap⟩ := basic_gap m hbasic
  obtain ⟨v,hv,hsafe⟩ := exists_safe m b hm (evenCoeffs m) (evenCoeffs_laws m)
    (by simpa only [evenSource_dimension] using hgap)
  let c := evenCoeffs m v
  refine ⟨b,_,c,hb,hbm, (evenSynth_laws m v).toProject (evenCoeffs_laws m v).weak
    (upper_fourier (evenSynth_weak m v).choose_spec.2),?_,hsafe⟩
  by_contra! h
  apply hv
  apply evenCoeffs_inj m
  rw [map_zero]
  funext n l
  exact h n l
end SlowJacobi.Small
end
end

section
noncomputable section
namespace SlowJacobi.Small
open AnalyticG JacobiLift SlowJacobi.Torsion
open OMA.S_arxiv_2011_02611 (SlowGrowing IsWeakJacobiForm polarity)

private theorem SmallOdd_coeff_cutoff (m d t : ℤ) (ht : 0 < t)
    (hm : 2*m=2*t+(2*d)^2) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ)
    (h : ∀ N L, f N L ≠ 0 → t*(m-2*(2*d)^2)-oddDistance t (2*d*L)^2 ≤
      2*m*(4*t*N-L^2)) (N L : ℤ)
    (hz : coeff d (scalarCoeff a f) N L ≠ 0) : L^2-4*m*N ≤ (2*d)^2 := by
  by_contra! hp
  apply hz
  unfold coeff
  refine (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_).trans (by simp)
  intro j
  suffices he : scalarCoeff a f (N-AnalyticG.tri j) (L-d*(2*j+1)) = 0 by exact (congrArg _ he).trans (mul_zero _)
  apply Finset.sum_eq_zero
  intro e _
  suffices he : f (N-AnalyticG.tri j-e) (L-d*(2*j+1)) = 0 by exact (congrArg _ he).trans (mul_zero _)
  by_contra hne
  have hu : 2*AnalyticG.tri j=j*(j+1) := by
    unfold AnalyticG.tri
    have hj : 2 ∣ j*(j+1) := by
      by_cases hh : 2 ∣ j
      · exact dvd_mul_of_dvd_left hh _
      · exact dvd_mul_of_dvd_right (by omega) _
    omega
  have hv : 2*(d*(2*j+1)) = (2*d)*(2*j+1) := by ring
  have hb := product_polarity (2*d) t m j (N-AnalyticG.tri j-e) (L-d*(2*j+1)) _ _ e ht hm
    (by exact_mod_cast Nat.zero_le e) hu hv (h _ _ hne)
  rw [show N-AnalyticG.tri j-(e:ℤ)+AnalyticG.tri j+e=N by ring,sub_add_cancel] at hb
  omega

theorem other_forms (m : ℕ) (hm : 0 < m) (hsmall : m ≤ 62 ∨ m=94) (hb : ¬ basicIndex m) :
    ∃ b F c, IsWeakJacobiForm m F c ∧ (∃ N L, c N L ≠ 0) ∧ SlowGrowing m 0 b c := by
  classical
  obtain ⟨d,t,hd,ht,hmt,hgap⟩ := other_gap m hm hsmall hb
  obtain ⟨V,a,hfinite,hdim,laws,lift⟩ := generic m d t hd ht hmt
  let _ : FiniteDimensional ℂ V := hfinite
  have H : totalBad t m (2*(d:ℤ)) < Module.finrank ℂ V := by
    change (∑ r ∈ Finset.Ico 1 t, badCount (t:ℤ) m (2*(d:ℤ)) (r:ℤ)) < _ at hgap
    rw [Finset.sum_Ico_eq_sum_range] at hgap
    unfold totalBad
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => badCount t m (2*(d:ℤ)) ((r:ℤ)+1))]
    exact lt_of_lt_of_le (by simpa [Nat.cast_add,add_comm] using hgap) hdim
  obtain ⟨v,hv,hbound⟩ := exists_nonzero_bounded V t m (2*(d:ℤ)) (by omega) (by exact_mod_cast hm)
    (fun f => by obtain ⟨w,o,e⟩ := laws f.val f.property; exact ⟨w,o,e⟩) H
  obtain ⟨F,hF,hN⟩ := lift v.val v.property (fun h => hv (Subtype.ext h))
  have hdt : (0:ℤ) < d := by exact_mod_cast hd
  have htt : (0:ℤ) < t := by omega
  have hi : 2*(m:ℤ)=2*(t:ℤ)+(2*(d:ℤ))^2 := by rw [hmt];push_cast;ring
  have hP := SmallOdd_coeff_cutoff m d t htt hi a v.val hbound
  obtain ⟨w,_,e⟩ := laws v.val v.property
  have hψ := fun k L => @weak_polarity_bound t htt v.val w e k L
  have hZ := hasSum_zero_of_polarity d t ((t:ℤ)^2) hdt htt (scalarCoeff a v.val)
    (fun _ _ h => scalar_polarity_bound _ _ htt.le a v.val hψ h)
  refine ⟨2*d,F,_,hF,hN,?_,?_,0,?_⟩
  · simp [polarity]; positivity
  · intro N L H
    by_contra hne
    have hp := hP N L hne
    simp [polarity] at H
    exact (not_lt_of_ge hp H)
  · intro n l
    have heq : productCoeff d a v.val = coeff d (scalarCoeff a v.val) := rfl
    rw [heq]
    exact ⟨0,by simpa using hZ n l,by simp⟩

end SlowJacobi.Small
end
end

section
noncomputable section
namespace SlowJacobi.SmallSpecialize
open UpperHalfPlane hiding I
open Complex SlowJacobi.AnalyticG MatrixGroups ModularForm
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm SlowGrowing polarity)

def chi (m b : ℕ) (F : ℂ × ℂ → ℂ) (h j : ℤ) (τ : ℍ) : ℂ :=
  let x : ℂ := h/b
  let y : ℂ := j/b
  e (m*(x^2*τ+x*y))*F (τ,x*τ+y)

theorem chi_modular {m b : ℕ} {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hf : IsWeakJacobiForm m F c) (h j : ℤ) (g : SL(2,ℤ)) (τ : ℍ) :
    chi m b F h j (g • τ) = chi m b F (h*g 0 0+j*g 1 0) (h*g 0 1+j*g 1 1) τ := by
  let A : ℤ := g 0 0
  let B : ℤ := g 0 1
  let C : ℤ := g 1 0
  let D : ℤ := g 1 1
  have hd : A*D-B*C=1 := by simpa only [A,B,C,D,Matrix.det_fin_two] using g.property
  let x : ℂ := h/b
  let y : ℂ := j/b
  let X : ℂ := x*A+y*C
  let Y : ℂ := x*B+y*D
  let d : ℂ := C*τ+D
  let t : ℂ := (A*τ+B)/d
  have hden : denom g τ = d := by rw [ModularGroup.denom_apply]
  have hne : d ≠ 0 := hden ▸ denom_ne_zero g τ
  have hval : ((g • τ : ℍ):ℂ)=t := by rw [ModularGroup.sl_moeb,coe_smul_of_det_pos (by simp)]; rfl
  have hxy : x*t+y=(X*τ+Y)/d := by unfold t X Y; field_simp [hne] <;> dsimp [d] <;> ring
  have hdet : (A:ℂ)*D-B*C=1 := by exact_mod_cast hd
  have rel : x+C*Y=X*D := by unfold X Y; linear_combination -x*hdet
  have hphase : (m:ℂ)*(x^2*t+x*y)+m*C*(X*τ+Y)^2/d=m*(X^2*τ+X*Y) := by
    rw [show x^2*t+x*y=x*(x*t+y) by ring,hxy]
    field_simp [hne]
    unfold d
    linear_combination (m:ℂ)*(X*τ+Y)*rel
  have law := hf.2.1 A B C D hd τ (X*τ+Y) τ.im_pos
  change F (t,(X*τ+Y)/d)=e ((m:ℂ)*C*(X*τ+Y)^2/d)*F (τ,X*τ+Y) at law
  have hx : (((h*A+j*C:ℤ):ℂ)/(b:ℂ))=X := by unfold X x y; push_cast; ring
  have hy : (((h*B+j*D:ℤ):ℂ)/(b:ℂ))=Y := by unfold Y x y; push_cast; ring
  unfold chi
  dsimp only
  change e ((m:ℂ)*(x^2*↑(g • τ : ℍ)+x*y))*F (↑(g • τ : ℍ),x*↑(g • τ : ℍ)+y) = _
  rw [hval,hxy,law,← mul_assoc,← phase_add,hphase]
  change _ = e ((m:ℂ)*(((((h*A+j*C:ℤ):ℂ)/(b:ℂ)))^2*τ+_*_))*F (τ,_)
  rw [hx,hy]

theorem chi_periodic {m b : ℕ} (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hf : IsWeakJacobiForm m F c) (h j u v : ℤ) (τ : ℍ) :
    chi m b F (h+(b:ℤ)^2*u) (j+(b:ℤ)^2*v) τ = chi m b F h j τ := by
  let x : ℂ := h/b
  let y : ℂ := j/b
  let U : ℤ := b*u
  let V : ℤ := b*v
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : (((h+(b:ℤ)^2*u:ℤ):ℂ)/(b:ℂ))=x+U := by unfold x U; push_cast; field_simp <;> ring
  have hy : (((j+(b:ℤ)^2*v:ℤ):ℂ)/(b:ℂ))=y+V := by unfold y V; push_cast; field_simp <;> ring
  have he := hf.2.2.1 U V τ (x*τ+y) τ.im_pos
  change F (τ,x*τ+y+(U:ℂ)*τ+V) = e (-(m:ℂ)*((U:ℂ)^2*τ+2*U*(x*τ+y)))*F (τ,x*τ+y) at he
  have heq : (x+U)*τ+(y+V) = x*τ+y+(U:ℂ)*τ+V := by ring
  let n : ℤ := m*(h*v-u*j+U*V)
  have hp : (m:ℂ)*((x+U)^2*τ+(x+U)*(y+V))+ -(m:ℂ)*((U:ℂ)^2*τ+2*U*(x*τ+y)) =
      m*(x^2*τ+x*y)+(n:ℂ) := by unfold n x y U V; push_cast; field_simp <;> ring
  unfold chi
  dsimp only
  rw [hx,hy,heq,he,← mul_assoc,← phase_add,hp,phase_add]
  have hen : e (n:ℂ) = 1 := by simpa only [e,mul_comm _ (n:ℂ)] using exp_int_mul_two_pi_mul_I n
  rw [hen,mul_one]

end SlowJacobi.SmallSpecialize
end
end

section
noncomputable section
namespace SlowJacobi.SmallSpecialize
open UpperHalfPlane hiding I
open Complex SlowJacobi.AnalyticG MatrixGroups ModularForm
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm SlowGrowing polarity)

def grade (m b : ℕ) (h N L : ℤ) : ℤ := (b:ℤ)^2*N+b*h*L+m*h^2
def charge (m b : ℕ) (h L : ℤ) : ℤ := b*L+m*h
def atom (m b : ℕ) (h j : ℤ) (τ : ℍ) (p : ℤ × ℤ) :=
  e (((grade m b h p.1 p.2:ℂ)*τ+(j:ℂ)*charge m b h p.2)/(b:ℂ)^2)

theorem chi_series {m b : ℕ} (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hf : IsWeakJacobiForm m F c) (h j : ℤ) (τ : ℍ) :
    HasSum (fun p : ℤ × ℤ => c p.1 p.2 * atom m b h j τ p) (chi m b F h j τ) := by
  let x : ℂ := h/b
  let y : ℂ := j/b
  have hs := (hf.2.2.2.2 τ (x*τ+y) τ.im_pos).mul_left (e (m*(x^2*τ+x*y)))
  apply hs.congr_fun
  rintro ⟨N,L⟩
  change _ = e _ * (c N L*e _)
  rw [mul_left_comm,← phase_add]
  congr 2
  unfold atom grade charge x y
  push_cast
  field_simp [show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne']
  ring

private theorem SmallCusp_atom_norm (m b : ℕ) (h j : ℤ) (τ : ℍ) (p : ℤ × ℤ) :
    ‖atom m b h j τ p‖ =
      Real.exp (-2*Real.pi*(grade m b h p.1 p.2:ℝ)*τ.im/(b:ℝ)^2) := by
  let a : ℝ := (grade m b h p.1 p.2:ℝ)/(b:ℝ)^2
  let k : ℝ := (j:ℝ)*(charge m b h p.2:ℝ)/(b:ℝ)^2
  have he : ((grade m b h p.1 p.2:ℂ)*τ+(j:ℂ)*charge m b h p.2)/(b:ℂ)^2 = (a:ℂ)*τ+k := by
    unfold a k; push_cast; ring
  unfold atom e
  rw [he,Complex.norm_exp]
  congr 1
  rw [show 2*(Real.pi:ℂ)*I*((a:ℂ)*τ+k)= ((2*Real.pi*a:ℝ):ℂ)*(τ:ℂ)*I+((2*Real.pi*k:ℝ):ℂ)*I by push_cast; ring]
  simp only [add_re,mul_I_re,im_ofReal_mul,ofReal_im,neg_zero,add_zero]
  unfold a
  change _ = -2*Real.pi*(grade m b h p.1 p.2:ℝ)*(τ:ℂ).im/(b:ℝ)^2
  ring

set_option maxHeartbeats 700000 in
theorem chi_bdd {m b : ℕ} (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hf : IsWeakJacobiForm m F c)
    (hpos : ∀ N L, c N L ≠ 0 → ∀ h, 0 ≤ grade m b h N L) (h j : ℤ) :
    IsBoundedAtImInfty (chi m b F h j) := by
  let u (p : ℤ × ℤ) := ‖c p.1 p.2 * atom m b h j UpperHalfPlane.I p‖
  have hu : Summable u := summable_norm_iff.mpr (chi_series hb hf h j UpperHalfPlane.I).summable
  rw [isBoundedAtImInfty_iff]
  refine ⟨∑' p, u p,1,?_⟩
  intro τ hτ
  rw [← (chi_series hb hf h j τ).tsum_eq]
  apply (norm_tsum_le_tsum_norm (summable_norm_iff.mpr (chi_series hb hf h j τ).summable)).trans
  apply Summable.tsum_le_tsum _ (summable_norm_iff.mpr (chi_series hb hf h j τ).summable) hu
  intro p
  dsimp only [u]
  by_cases hc : c p.1 p.2=0
  · simp [hc]
  simp only [norm_mul,SmallCusp_atom_norm,UpperHalfPlane.I_im,mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 ≤ (grade m b h p.1 p.2:ℝ) := by exact_mod_cast hpos p.1 p.2 hc h
  nlinarith [mul_le_mul_of_nonneg_left hτ (mul_nonneg Real.pi_pos.le hn)]

end SlowJacobi.SmallSpecialize
end
end

section
noncomputable section
namespace SlowJacobi.SmallSpecialize
open UpperHalfPlane hiding I
open Complex SlowJacobi.AnalyticG MatrixGroups ModularForm
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm SlowGrowing polarity)

theorem chi_constant {m b : ℕ} (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hf : IsWeakJacobiForm m F c)
    (hs : ∀ N L, c N L ≠ 0 → ∀ h, 0 ≤ grade m b h N L) (h j : ℤ) :
    ∃ v : ℂ, ∀ τ, chi m b F h j τ = v := by
  letI : NeZero (b^2) := ⟨pow_ne_zero _ hb.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma (b^2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  let f := chi m b F h j
  have hslash (g : SL(2,ℤ)) : (f ∣[(0:ℤ)] g) =
      chi m b F (h*g 0 0+j*g 1 0) (h*g 0 1+j*g 1 1) := by
    funext τ
    rw [SL_slash_apply]
    simpa only [f,mul_one,neg_zero,zpow_zero] using chi_modular hf h j g τ
  have hi (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma (b^2)) : (f ∣[(0:ℤ)] g) = f := by
    obtain ⟨a,v,w,d⟩ := CongruenceSubgroup.Gamma_mem.mp hg
    have h1 : (((h:ℤ):ZMod (b^2)))=((h*g 0 0+j*g 1 0:ℤ):ZMod (b^2)) := by push_cast; simp [a,w]
    have h2 : (((j:ℤ):ZMod (b^2)))=((h*g 0 1+j*g 1 1:ℤ):ZMod (b^2)) := by push_cast; simp [v,d]
    obtain ⟨p,hp⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    push_cast at hp hq
    rw [hslash]
    funext τ
    rw [show h*g 0 0+j*g 1 0=h+(b:ℤ)^2*p by omega,
      show h*g 0 1+j*g 1 1=j+(b:ℤ)^2*q by omega]
    exact chi_periodic hb hf h j p q τ
  let form : ModularForm Γ 0 := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨g,hg,rfl⟩
      exact hi g hg
    holo' := by
      apply UpperHalfPlane.mdifferentiable_iff.mpr
      intro τ hp
      let x : ℂ := h/b
      let y : ℂ := j/b
      have ho : IsOpen {p : ℂ × ℂ | 0 < p.1.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
      have hd := (hf.1.differentiableAt (x:=(τ,x*τ+y)) (ho.mem_nhds hp)).comp
        τ (f:=fun w : ℂ => (w,x*w+y)) (by fun_prop)
      have he : DifferentiableAt ℂ (fun w : ℂ => e (m*(x^2*w+x*y))) τ := by unfold e; fun_prop
      apply (he.mul hd).differentiableWithinAt.congr
      · intro z hz
        simp [f,chi,x,y,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      · simp [f,chi,x,y,UpperHalfPlane.ofComplex_apply_of_im_pos hp]
    bdd_at_cusps' := by
      intro a ha
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
      intro γ _
      rw [hslash]
      exact chi_bdd hb hf hs _ _
  }
  obtain ⟨v,hv⟩ := ModularForm.eq_const_of_weight_zero form
  exact ⟨v,fun τ => congrFun hv τ⟩

end SlowJacobi.SmallSpecialize
end
end

section
noncomputable section
namespace SlowJacobi.SmallSpecialize
open UpperHalfPlane hiding I
open Complex SlowJacobi.AnalyticG
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm)

private theorem SmallExtract_orth {b : ℕ} [NeZero b] (a : ℤ) :
    (∑ j : ZMod b, e ((j.val:ℂ)*a/b)) = if (b:ℤ) ∣ a then (b:ℂ) else 0 := by
  have h (j : ZMod b) : e ((j.val:ℂ)*a/b) = ZMod.stdAddChar ((a:ZMod b)*j) := by
    have hh := ZMod.stdAddChar_coe (N:=b) (a*(j.val:ℤ))
    push_cast at hh
    rw [ZMod.natCast_zmod_val j] at hh
    rw [hh]
    unfold e
    congr 1
    ring
  simp_rw [h]
  split_ifs with ha
  · simp [(ZMod.intCast_zmod_eq_zero_iff_dvd a b).mpr ha,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar b ((ZMod.intCast_zmod_eq_zero_iff_dvd a b).not.mpr ha))

/-- A constant one-variable Fourier series has only its zero-frequency coefficient.
The index set may contain several summands of each frequency. -/
private theorem SmallExtract_extract_grade {ι : Type*} (g : ι→ℤ) (c : ι→ℂ) (v : ℂ)
    (hs : ∀ τ : ℍ, HasSum (fun i => c i * e ((g i:ℂ)*τ)) v) (k : ℤ) :
    HasSum (fun i : (fun i => (g i,(0:ℤ))) ⁻¹' {(k,0)} => c i.val) (if k=0 then v else 0) := by
  classical
  let freq (i : ι) := (g i,(0:ℤ))
  let a (n l : ℤ) := ∑' i : freq ⁻¹' {(n,l)}, c i
  let d (n l : ℤ) := if (n,l)=(0,0) then v else 0
  have ha : FourierExpansion (fun _ _ => v) a := by
    intro τ z hτ
    apply ((hs ⟨τ,hτ⟩).tsum_fiberwise freq).congr_fun
    intro p
    dsimp only [a]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    have h : freq i.val=p := i.property
    have h1 : g i.val=p.1 := congrArg Prod.fst h
    have h2 : p.2=0 := (congrArg Prod.snd h).symm
    simp only [h1,h2,Int.cast_zero,zero_mul,add_zero]
  have hd : FourierExpansion (fun _ _ => v) d := by
    intro τ z hτ
    apply (hasSum_ite_eq ((0,0):ℤ×ℤ) v).congr_fun
    intro p
    by_cases he : p=(0,0)
    · subst p; simp [d,e]
    · have hne : ¬ (p.1=0 ∧ p.2=0) := fun h => he (Prod.ext h.1 h.2)
      simp [d,he,hne]
  have hak := congrFun (congrFun (expansion_unique ha hd) k) 0
  have he : a k 0 = if k=0 then v else 0 := by simpa [d] using hak
  rw [←he]
  apply Summable.hasSum
  let f : (freq ⁻¹' {(k,0)}) → ℂ := fun i => c i.val*e ((g i.val:ℂ)*I)
  have hmem : Summable f := (hs UpperHalfPlane.I).summable.subtype _
  have hdamp : e ((k:ℂ)*I) ≠ 0 := Complex.exp_ne_zero _
  apply (hmem.mul_right (e ((k:ℂ)*I))⁻¹).congr
  intro i
  have h : freq i.val=(k,0) := i.property
  have hh : g i.val=k := congrArg Prod.fst h
  simp [f,hh,hdamp]



private def SmallExtract_weight (m b : ℕ) (h l : ℤ) (j : ZMod b) :=
  e (-(j.val:ℂ)*charge m b h l/(b:ℂ)^2)

private def SmallExtract_value (m b : ℕ) [NeZero b] (F : ℂ × ℂ → ℂ) (h l : ℤ) :=
  (∑ j : ZMod b, SmallExtract_weight m b h l j*chi m b F h j.val UpperHalfPlane.I)/(b:ℂ)

private theorem SmallExtract_projected {m b : ℕ} [NeZero b] (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ→ℤ→ℂ}
    (hf : IsWeakJacobiForm m F c)
    (hconst : ∀ h j, ∃ v, ∀ τ, chi m b F h j τ=v) (h l : ℤ) (τ : ℍ) :
    HasSum (fun p : ℤ×ℤ => (if (b:ℤ) ∣ p.2-l then c p.1 p.2 else 0) *
      e ((grade m b h p.1 p.2:ℂ)*τ)) (SmallExtract_value m b F h l) := by
  classical
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let τ' : ℍ := ⟨((b^2:ℝ):ℂ)*τ,by rw [im_ofReal_mul]; exact mul_pos (sq_pos_of_pos (by exact_mod_cast hb : (0:ℝ)<b)) τ.im_pos⟩
  let w := SmallExtract_weight m b h l
  have H (j : ZMod b) : HasSum (fun p : ℤ×ℤ => w j * (c p.1 p.2 * atom m b h j.val τ' p))
      (w j*chi m b F h j.val UpperHalfPlane.I) := by
    have hS := (chi_series hb hf h j.val τ').mul_left (w j)
    obtain ⟨v,hv⟩ := hconst h j.val
    simpa only [hv] using hS
  have hAll := (hasSum_sum (s:=Finset.univ) (fun j _ => H j)).div_const (b:ℂ)
  apply hAll.congr_fun
  intro p
  have he (j : ZMod b) : w j * (c p.1 p.2 * atom m b h j.val τ' p) =
      (c p.1 p.2*e ((grade m b h p.1 p.2:ℂ)*τ))*e ((j.val:ℂ)*(p.2-l)/b) := by
    dsimp only [w,SmallExtract_weight,atom,τ',UpperHalfPlane.coe_mk_subtype]
    rw [mul_left_comm,←phase_add,mul_assoc,←phase_add]
    congr 2
    unfold charge
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have ho := SmallExtract_orth (b:=b) (p.2-l)
  push_cast at ho
  rw [ho]
  split_ifs <;> simp [hb']

private theorem SmallExtract_extracted {m b : ℕ} [NeZero b] (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ→ℤ→ℂ}
    (hf : IsWeakJacobiForm m F c)
    (hconst : ∀ h j, ∃ v, ∀ τ, chi m b F h j τ=v) (n l : ℤ) :
    HasSum (fun r : ℤ => c (n*r) (l-b*r)) (if grade m b n 0 l=0 then SmallExtract_value m b F n l else 0) := by
  classical
  let k := grade m b n 0 l
  let freq (p : ℤ×ℤ) := (grade m b n p.1 p.2,(0:ℤ))
  let a (p : ℤ×ℤ) := if (b:ℤ) ∣ p.2-l then c p.1 p.2 else 0
  let fiber := freq ⁻¹' {(k,(0:ℤ))}
  let incl (r : ℤ) : fiber := ⟨(n*r,l-b*r),by
    change (grade m b n (n*r) (l-b*r),(0:ℤ))=(k,0)
    dsimp [grade,k]; congr 1; ring⟩
  have hinj : Function.Injective incl := by
    intro r s h
    have H : l-b*r=l-b*s := congrArg (fun p : fiber => p.val.2) h
    exact mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b:ℤ)≠0) (by omega : (b:ℤ)*r=b*s)
  have hsum := SmallExtract_extract_grade (fun p : ℤ×ℤ => grade m b n p.1 p.2) a (SmallExtract_value m b F n l)
    (SmallExtract_projected hb hf hconst n l) k
  have hmiss (p : fiber) (hp : p ∉ Set.range incl) : a p.val = 0 := by
    dsimp only [a]
    split_ifs with h
    · obtain ⟨r,hr⟩ := h
      exfalso
      apply hp
      refine ⟨-r,Subtype.ext (Prod.ext ?_ ?_)⟩
      · have hg : freq p.val=(k,0) := p.property
        have HG : grade m b n p.val.1 p.val.2 = k := congrArg Prod.fst hg
        dsimp only [k,grade] at HG
        have hl : p.val.2=l+b*r := by omega
        rw [hl] at HG
        change n*(-r)=p.val.1
        apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hb.ne' : (b:ℤ)≠0))
        linear_combination -HG
      · dsimp only [incl]; rw [mul_neg,sub_neg_eq_add]; omega
    · rfl
  have H := (hinj.hasSum_iff hmiss).mpr hsum
  apply H.congr_fun
  intro r
  simp only [Function.comp_apply,incl,a]
  rw [if_pos]
  exact ⟨-r,by ring⟩



private theorem SmallExtract_norm_weight (m b : ℕ) (n l : ℤ) (j : ZMod b) : ‖SmallExtract_weight m b n l j‖=1 := by
  unfold SmallExtract_weight e
  rw [show 2*(Real.pi:ℂ)*I*(-(j.val:ℂ)*charge m b n l/(b:ℂ)^2) =
    ((2*Real.pi*(-(j.val:ℝ))*charge m b n l/(b:ℝ)^2:ℝ):ℂ)*I by push_cast;ring]
  exact norm_exp_ofReal_mul_I _

/-- At any integral slope, Fourier projection extracts the coefficient sum from
a fixed finite set of constant torsion values. The same bound works at every
slope and at every charge. -/
theorem bounded_lines {m b : ℕ} (hb : 0<b) {F : ℂ × ℂ → ℂ} {c : ℤ→ℤ→ℂ}
    (hf : IsWeakJacobiForm m F c)
    (hconst : ∀ h j, ∃ v, ∀ τ, chi m b F h j τ=v) :
    ∃ K : ℝ, ∀ n l : ℤ, ∃ s : ℂ, HasSum (fun r : ℤ => c (n*r) (l-b*r)) s ∧ ‖s‖≤K := by
  classical
  letI : NeZero b := ⟨hb.ne'⟩
  let bound (r : Fin (b^2)) := (∑ j : ZMod b, ‖chi m b F r.val j.val UpperHalfPlane.I‖)/(b:ℝ)
  obtain ⟨K,hK⟩ := Finite.bddAbove_range bound
  refine ⟨max 0 K,?_⟩
  intro n l
  refine ⟨_,SmallExtract_extracted hb hf hconst n l,?_⟩
  split_ifs
  · let u := n/(b:ℤ)^2
    let R := n%(b:ℤ)^2
    have hpos : (0:ℤ)<(b:ℤ)^2 := by positivity
    have hr : 0 ≤ R := Int.emod_nonneg _ hpos.ne'
    have hr' : R < (b:ℤ)^2 := Int.emod_lt_of_pos _ hpos
    let r : Fin (b^2) := ⟨R.toNat,by exact_mod_cast (by simpa only [Int.toNat_of_nonneg hr,Nat.cast_pow] using hr' : ((R.toNat:ℕ):ℤ)<((b^2:ℕ):ℤ))⟩
    have hn : (r.val:ℤ)+(b:ℤ)^2*u=n := by
      dsimp only [r]; rw [Int.toNat_of_nonneg hr]; exact Int.emod_add_mul_ediv _ _
    have hp (j : ZMod b) : chi m b F n j.val UpperHalfPlane.I=chi m b F r.val j.val UpperHalfPlane.I := by
      simpa only [hn,mul_zero,add_zero] using chi_periodic hb hf r.val j.val u 0 UpperHalfPlane.I
    have hv : ‖SmallExtract_value m b F n l‖ ≤ bound r := by
      unfold SmallExtract_value bound
      rw [norm_div,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,SmallExtract_norm_weight,one_mul,hp]
    exact hv.trans ((hK (Set.mem_range_self r)).trans (le_max_right _ _))
  · simp

end SlowJacobi.SmallSpecialize
end
end

section
namespace SlowJacobi.SmallSpecialize
open OMA.S_arxiv_2011_02611 (IsWeakJacobiForm SlowGrowing polarity)

theorem slow_of_inequalities {m b : ℕ} {F : ℂ × ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hb : 0 < b) (hf : IsWeakJacobiForm m F c)
    (hSafe : ∀ N L, c N L ≠ 0 →
      L^2-4*(m:ℤ)*N ≤ (b:ℤ)^2 ∧ ∀ h : ℤ, 0 ≤ (b:ℤ)^2*N+(b:ℤ)*h*L+(m:ℤ)*h^2) :
    SlowGrowing m 0 b c := by
  refine ⟨?_,?_,?_⟩
  · simp only [polarity,Nat.cast_zero,mul_zero,sub_zero]
    positivity
  · intro N L h
    by_contra hn
    exact (not_lt_of_ge (hSafe N L hn).1) (by simpa [polarity] using h)
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using
      bounded_lines hb hf (chi_constant hb hf (fun N L hn h => (hSafe N L hn).2 h))

end SlowJacobi.SmallSpecialize
end

section
open SlowJacobi.Small OMA.R_arxiv_2011_02611_R1 in
theorem OMA.JacobiH2Proof : OMA.R_arxiv_2011_02611_R1.H2 := by
  constructor
  · intro m hm hsmall
    by_cases he : basicIndex m
    · obtain ⟨b,F,c,hb,_,hf,hn,hs⟩ := basic_forms m hm he
      exact ⟨b,F,c,hf,hn,SlowJacobi.SmallSpecialize.slow_of_inequalities hb hf hs⟩
    · exact other_forms m hm (by omega) he
  · exact SlowJacobi.JacobiLift.generic
end

-- Source: proofs/arxiv-2011.02611.R1.H3.lean
-- Credit: @JohannesDav
namespace OMA.R_arxiv_2011_02611_R1.Kernel

/-- The distance from an integer to the closest odd multiple of a positive integer. -/
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

theorem oddDistance_le (t x j : ℤ) (ht : 0 < t) :
    oddDistance t x ≤ |t * (2 * j + 1) - x| := by
  let q := x / (2 * t)
  let r := x % (2 * t)
  have hsplit : r + 2 * t * q = x := Int.emod_add_mul_ediv x (2 * t)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * t := Int.emod_lt_of_pos _ (by omega)
  change |r - t| ≤ _
  have hd : |r - t| ≤ t := abs_le.mpr (by constructor <;> omega)
  have heq : t * (2 * j + 1) - x = 2 * t * (j - q) + (t - r) := by
    rw [← hsplit]
    ring
  rw [heq]
  rcases lt_trichotomy j q with h | h | h
  · have hmul : 2 * t * (j - q) ≤ 2 * t * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (neg_le_abs _))
  · subst j
    simp [abs_sub_comm]
  · have hmul : 2 * t * 1 ≤ 2 * t * (j - q) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (le_abs_self _))

theorem oddDistance_attained (t x : ℤ) : ∃ j : ℤ,
    |t * (2 * j + 1) - x| = oddDistance t x := by
  use x / (2 * t)
  have hx := Int.emod_add_mul_ediv x (2 * t)
  unfold oddDistance
  rw [← abs_neg (x % (2 * t) - t)]
  congr 1
  linarith only [hx]

/-- Number of nonnegative representative exponents failing the coefficient condition. -/
def badCount (t m b r : ℤ) : ℕ :=
  ((2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 +
     8 * m * t - 1) / (8 * m * t)).toNat

theorem bad_iff_lt_badCount (t m b r : ℤ) (N : ℕ) (ht : 0 < t) (hm : 0 < m) :
    2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ N < badCount t m b r := by
  unfold badCount
  rw [Int.lt_toNat]
  have hden : 0 < 8 * m * t := by positivity
  set D := 8 * m * t
  set A := 2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2
  have hh : 2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ (N : ℤ) * D < A := by
    dsimp [D, A]
    constructor <;> intro h <;> linarith only [h]
  rw [hh]
  change _ ↔ _ < (A + D - 1) / D
  conv_rhs => rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hden, add_mul, one_mul]
  omega

/-- Elliptic translation of the charge preserves the discriminant and the
distance used by the coefficient test. -/
theorem translate_invariants (b t N L k : ℤ) :
    (4 * t * (N + k * L + t * k ^ 2) - (L + 2 * t * k) ^ 2 =
      4 * t * N - L ^ 2) ∧
    oddDistance t (b * (L + 2 * t * k)) = oddDistance t (b * L) := by
  constructor
  · ring
  · unfold oddDistance
    rw [show b * (L + 2 * t * k) = b * L + (b * k) * (2 * t) by ring]
    simp

theorem oddDistance_neg (t x : ℤ) (ht : 0 < t) : oddDistance t (-x) = oddDistance t x := by
  have h (y : ℤ) : oddDistance t (-y) ≤ oddDistance t y := by
    obtain ⟨j, hj⟩ := oddDistance_attained t y
    rw [← hj]
    calc
      oddDistance t (-y) ≤ |t * (2 * (-j - 1) + 1) - -y| := oddDistance_le _ _ _ ht
      _ = |t * (2 * j + 1) - y| := by
        rw [show t * (2 * (-j - 1) + 1) - -y = -(t * (2 * j + 1) - y) by ring, abs_neg]
  exact le_antisymm (h x) (by simpa using h (-x))

abbrev Coefficients := ℤ → ℤ → ℂ

/-- The three coefficient laws needed for the finite reduction. -/
structure CoefficientLaws (t : ℤ) (c : Coefficients) : Prop where
  weak : ∀ N L, N < 0 → c N L = 0
  odd : ∀ N L, c N (-L) = -c N L
  elliptic : ∀ N L k, c (N + k * L + t * k ^ 2) (L + 2 * t * k) = c N L

def coefficientBound (t m b N L : ℤ) : Prop :=
  t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤ 2 * m * (4 * t * N - L ^ 2)

def totalBad (t : ℕ) (m b : ℤ) : ℕ :=
  ∑ i : Fin (t - 1), badCount (t : ℤ) m b ((i.val : ℤ) + 1)

private theorem bound_neg {t m b N L : ℤ} (ht : 0 < t) :
    coefficientBound t m b N (-L) ↔ coefficientBound t m b N L := by
  simp [coefficientBound, oddDistance_neg t _ ht]

private theorem bound_translate (t m b N L k : ℤ) :
    coefficientBound t m b (N + k * L + t * k ^ 2) (L + 2 * t * k) ↔
      coefficientBound t m b N L := by
  obtain ⟨h₁, h₂⟩ := translate_invariants b t N L k
  simp [coefficientBound, h₁, h₂]

/-- It suffices to test the positive charges strictly less than the index. -/
theorem bounds_of_charge_representatives {t m b : ℤ} {c : Coefficients}
    (ht : 0 < t) (hc : CoefficientLaws t c)
    (hreps : ∀ (n : ℕ) (r : ℤ), 0 < r → r < t → c n r ≠ 0 →
      coefficientBound t m b n r) :
    ∀ N L : ℤ, c N L ≠ 0 → coefficientBound t m b N L := by
  intro N L hn
  let k := (L + t) / (2 * t)
  let r := (L + t) % (2 * t) - t
  have heq : r + 2 * t * k = L := by
    have := Int.emod_add_mul_ediv (L + t) (2 * t)
    dsimp [r, k]
    omega
  let M := N - k * r - t * k ^ 2
  have hM : M + k * r + t * k ^ 2 = N := by dsimp [M]; ring
  have hn' : c M r ≠ 0 := by
    rw [← hc.elliptic M r k, hM, heq]
    exact hn
  rw [← hM, ← heq, bound_translate]
  have hpos : 0 ≤ M := by
    by_contra! h
    exact hn' (hc.weak M r h)
  have hrlo : -t ≤ r := by
    dsimp [r]
    have := Int.emod_nonneg (L + t) (show (2 * t : ℤ) ≠ 0 by omega)
    omega
  have hrhi : r < t := by
    dsimp [r]
    have := Int.emod_lt_of_pos (L + t) (show 0 < 2 * t by omega)
    omega
  have hzero : r ≠ 0 := by
    rintro h
    have hneg := hc.odd M r
    simp only [h, neg_zero] at hn' hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have hlast : r ≠ -t := by
    rintro h
    rw [h] at hn'
    have hneg := hc.odd M t
    have hell := hc.elliptic M (-t) 1
    have he : c M t = c M (-t) := by
      convert hell using 2 <;> ring
    rw [he] at hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have rep (s : ℤ) (hs : 0 < s) (hs' : s < t) (hn'' : c M s ≠ 0) :
      coefficientBound t m b M s := by
    have hh := hreps M.toNat s hs hs'
    rw [Int.toNat_of_nonneg hpos] at hh
    exact hh hn''
  rcases lt_or_gt_of_ne hzero with h | h
  · apply (bound_neg (L := r) ht).mp
    apply rep (-r) (by omega) (by omega)
    rw [hc.odd]
    exact neg_ne_zero.mpr hn'
  · exact rep r h hrhi hn'

private abbrev BadIndex (t : ℕ) (m b : ℤ) :=
  Σ i : Fin (t - 1), Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1))

/-- If there are fewer exceptional coefficient positions than independent
coefficient arrays, a nonzero array satisfies the bound at every position. -/
theorem exists_nonzero_bounded (V : Submodule ℂ Coefficients) [FiniteDimensional ℂ V]
    (t : ℕ) (m b : ℤ) (ht : 0 < t) (hm : 0 < m)
    (hlaws : ∀ c : V, CoefficientLaws t c.val)
    (hdim : totalBad t m b < Module.finrank ℂ V) :
    ∃ c : V, c ≠ 0 ∧ ∀ N L : ℤ, c.val N L ≠ 0 → coefficientBound t m b N L := by
  classical
  let E : V →ₗ[ℂ] (BadIndex t m b → ℂ) :=
    { toFun := fun c i => c.val (i.2.val : ℤ) ((i.1.val : ℤ) + 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hdim' : Module.finrank ℂ (BadIndex t m b → ℂ) < Module.finrank ℂ V := by
    simpa [BadIndex, totalBad, Module.finrank_pi, Fintype.card_sigma] using hdim
  obtain ⟨c, hker, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hdim')
  refine ⟨c, hc, bounds_of_charge_representatives (by exact_mod_cast ht) (hlaws c) ?_⟩
  intro n r hr hr' hn
  by_contra h
  have hbad : n < badCount (t : ℤ) m b r :=
    (bad_iff_lt_badCount _ _ _ _ _ (by exact_mod_cast ht) hm).mp (lt_of_not_ge h)
  let i : Fin (t - 1) := ⟨(r - 1).toNat, by omega⟩
  have hi : (i.val : ℤ) + 1 = r := by dsimp [i]; omega
  let j : Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1)) := ⟨n, by simpa [hi] using hbad⟩
  have hE : E c = 0 := hker
  have hz := congrFun hE (⟨i, j⟩ : BadIndex t m b)
  change c.val n ((i.val : ℤ) + 1) = 0 at hz
  exact hn (hi ▸ hz)

end OMA.R_arxiv_2011_02611_R1.Kernel

open OMA.R_arxiv_2011_02611_R1.Kernel in
theorem OMA.JacobiH3Proof : OMA.R_arxiv_2011_02611_R1.H3 := by
  classical
  intro m d t V hm ht hfinite hdim hlaws
  let _ : FiniteDimensional ℂ V := hfinite
  have hdim' : totalBad t m (2 * (d : ℤ)) < Module.finrank ℂ V := by
    change (∑ r ∈ Finset.Ico 1 t, badCount (t : ℤ) m (2 * (d : ℤ)) (r : ℤ)) < _ at hdim
    rw [Finset.sum_Ico_eq_sum_range] at hdim
    unfold totalBad
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => badCount t m (2 * (d : ℤ)) ((r : ℤ) + 1))]
    simpa [Nat.cast_add, add_comm] using hdim
  obtain ⟨c, hc, hbound⟩ := exists_nonzero_bounded V t m (2 * (d : ℤ))
    (by omega) (by exact_mod_cast hm) (fun a => by
      obtain ⟨hw, ho, he⟩ := hlaws a.val a.property
      exact ⟨hw, ho, he⟩) hdim'
  exact ⟨c.val, c.property, fun h => hc (Subtype.ext h), hbound⟩

-- Source: proofs/arxiv-2011.02611.R1.H4.lean
-- Credit: @JohannesDav
namespace JacobiThetaLift

namespace SlowJacobi

/-- The distance from an integer to the closest odd multiple of a positive integer. -/
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

theorem oddDistance_le (t x j : ℤ) (ht : 0 < t) :
    oddDistance t x ≤ |t * (2 * j + 1) - x| := by
  let q := x / (2 * t)
  let r := x % (2 * t)
  have hsplit : r + 2 * t * q = x := Int.emod_add_mul_ediv x (2 * t)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * t := Int.emod_lt_of_pos _ (by omega)
  change |r - t| ≤ _
  have hd : |r - t| ≤ t := abs_le.mpr (by constructor <;> omega)
  have heq : t * (2 * j + 1) - x = 2 * t * (j - q) + (t - r) := by
    rw [← hsplit]
    ring
  rw [heq]
  rcases lt_trichotomy j q with h | h | h
  · have hmul : 2 * t * (j - q) ≤ 2 * t * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (neg_le_abs _))
  · subst j
    simp [abs_sub_comm]
  · have hmul : 2 * t * 1 ≤ 2 * t * (j - q) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (le_abs_self _))

/-- Polarization identity for the product of a theta coefficient and a coefficient
of index t. The theta frequency u and charge v are specified without division. -/
theorem product_discriminant_identity (b t m j N L u v e : ℤ)
    (hm : 2 * m = 2 * t + b ^ 2)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1)) :
    2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) =
      2 * m * (4 * t * N - L ^ 2) + (t * (2 * j + 1) - b * L) ^ 2 -
        t * (m - 2 * b ^ 2) + 8 * t * m * e := by
  apply Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (2 * L ^ 2 + t * (2 * j + 1) ^ 2) * hm +
    8 * t * m * hu - (t * (2 * v + b * (2 * j + 1)) + 4 * t * L) * hv

/-- A sufficient discriminant bound for every term in the product. -/
theorem product_polarity (b t m j N L u v e : ℤ)
    (ht : 0 < t) (hm : 2 * m = 2 * t + b ^ 2) (he : 0 ≤ e)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1))
    (hcoeff : t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤
      2 * m * (4 * t * N - L ^ 2)) :
    -(b ^ 2) ≤ 4 * m * (N + u + e) - (L + v) ^ 2 := by
  have hm₀ : 0 ≤ m := by nlinarith [sq_nonneg b]
  have herr : 0 ≤ 8 * t * m * e := by positivity
  have hs := oddDistance_le t (b * L) j ht
  have hsq := pow_le_pow_left₀ (abs_nonneg (b * L % (2 * t) - t)) hs 2
  rw [sq_abs (t * (2 * j + 1) - b * L)] at hsq
  change oddDistance t (b * L) ^ 2 ≤ _ at hsq
  have hid := product_discriminant_identity b t m j N L u v e hm hu hv
  by_contra! h
  have hh : 2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

end SlowJacobi

/-! Coefficient cancellation for a theta numerator in the torsion sums from Definition 1
of Keller and Quinones. With b = 2d, the numerator has monomials
(-1)^j q^(j(j+1)/2) y^(d(2j+1)). Any scalar eta contribution can be absorbed into ψ. -/

namespace SlowJacobi.Torsion

private def tri (j : ℤ) := j*(j+1)/2

private theorem two_tri (j : ℤ) : 2*tri j = j*(j+1) := by
  unfold tri
  have hm : 2 ∣ j*(j+1) := by
    by_cases h : 2 ∣ j
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right _ _
      omega
  omega

/-- The coefficients of the theta numerator times a Fourier expansion. -/
noncomputable def coeff (d : ℤ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) * ψ (k-tri j) (L-d*(2*j+1))

private def term (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  (if p.2%2=0 then (1:ℂ) else -1) *
    ψ (n*p.1-tri p.2) (l-2*d*p.1-d*(2*p.2+1))

private def pair (n : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  invFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  left_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring

private theorem paired (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) :
    term d n l ψ (pair n p) = -term d n l ψ p := by
  rcases p with ⟨r,j⟩
  simp only [term,pair,Equiv.coe_fn_mk]
  have ht : n*(r+2*j+2*n+1)-tri (-2*n-1-j) = n*r-tri j := by
    nlinarith only [two_tri j,two_tri (-2*n-1-j)]
  rw [ht]
  have hl : l-2*d*(r+2*j+2*n+1)-d*(2*(-2*n-1-j)+1) =
      l-2*d*r-d*(2*j+1) := by ring
  rw [hl]
  change (if (-2*n-1-j)%2=0 then (1:ℂ) else -1) * _ = -((if j%2=0 then (1:ℂ) else -1) * _)
  by_cases hj : j%2=0
  · have hp : (-2*n-1-j)%2 ≠ 0 := by omega
    rw [if_neg hp, if_pos hj]
    ring
  · have hp : (-2*n-1-j)%2 = 0 := by omega
    rw [if_pos hp, if_neg hj]
    ring

/-- Finite support suffices to reorder and cancel the entire sum, including n = 0
and negative values of either Fourier index. -/
theorem hasSum_zero_of_finiteSupport (d n l : ℤ) (ψ : ℤ → ℤ → ℂ)
    (hf : (Function.support (fun p : ℤ × ℤ =>
      (if p.2%2=0 then (1:ℂ) else -1) *
        ψ (n*p.1-tri p.2) (l-2*d*p.1-d*(2*p.2+1)))).Finite) :
    HasSum (fun r : ℤ => coeff d ψ (n*r) (l-2*d*r)) 0 := by
  let f := term d n l ψ
  have hs : Summable f := summable_of_hasFiniteSupport hf
  have he : ∑' p, f p = -∑' p, f p := by
    calc
      _ = ∑' p, f (pair n p) := ((pair n).tsum_eq f).symm
      _ = ∑' p, -f p := tsum_congr (paired d n l ψ)
      _ = _ := tsum_neg
  have hz : ∑' p, f p = 0 := by linear_combination he/2
  have H := hs.hasSum.prod_fiberwise (fun r => (hs.prod_factor r).hasSum)
  rw [hz] at H
  exact H

/-- A positive-index polarity bound on ψ supplies finite support on every torsion line.
After an injective affine change of variables the bound is an ellipse. -/
theorem hasSum_zero_of_polarity (d m P : ℤ) (hd : 0 < d) (hm : 0 < m)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    (n l : ℤ) : HasSum (fun r : ℤ => coeff d ψ (n*r) (l-2*d*r)) 0 := by
  apply hasSum_zero_of_finiteSupport
  let A := d*(l-d)+m*n
  let B := 2*d^2*P+2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2
  let F (p : ℤ × ℤ) : ℤ × ℤ := (2*d^2*(p.1+p.2)-A,2*p.2+2*n+1)
  have hdd : 0 < 2*d^2 := by positivity
  have inj : Function.Injective F := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    change 2*d^2*(r+j)-A = 2*d^2*(s+k)-A at h₁
    change 2*j+2*n+1 = 2*k+2*n+1 at h₂
    have hj : j=k := by omega
    subst k
    have he : 2*d^2*(r+j) = 2*d^2*(s+j) := by omega
    have hrs := mul_left_cancel₀ hdd.ne' he
    congr 1; omega
  have finiteBox : ((Set.Icc (-B) B) ×ˢ (Set.Icc (-B) B)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (finiteBox.preimage inj.injOn).subset
  rintro ⟨r,j⟩ hp
  have hp' : ψ (n*r-tri j) (l-2*d*r-d*(2*j+1)) ≠ 0 := by
    intro hz
    exact hp (by simp [hz])
  have H := mul_le_mul_of_nonneg_left (hψ _ _ hp') hdd.le
  let X := 2*d^2*(r+j)-A
  let W := 2*j+2*n+1
  have id : 2*X^2+m*d^2*W^2 =
      2*d^2*((l-2*d*r-d*(2*j+1))^2-4*m*(n*r-tri j))+
       2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2 := by
    dsimp only [X,W,A]
    linear_combination (-4*m*d^2)*(two_tri j)
  have hL : 2*X^2+m*d^2*W^2 ≤ B := by dsimp only [B]; omega
  have hm1 : 1 ≤ m*d^2 := by
    have : 0 < m*d^2 := by positivity
    omega
  have hW : W^2 ≤ m*d^2*W^2 := by simpa using mul_le_mul_of_nonneg_right hm1 (sq_nonneg W)
  change (-B ≤ X ∧ X ≤ B) ∧ -B ≤ W ∧ W ≤ B
  have box : ∀ t : ℤ, t^2 ≤ B → -B ≤ t ∧ t ≤ B := by
    intro t ht
    rcases le_or_gt 0 t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; simp_all
      · have := mul_nonneg h.le (show 0 ≤ t-1 by omega)
        constructor <;> nlinarith
    · have := mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)
      constructor <;> nlinarith
  exact ⟨box X (by nlinarith [sq_nonneg W,sq_nonneg X]),
    box W (by nlinarith [sq_nonneg X])⟩

/-- Any scalar power series in nonnegative degrees (in particular the normalized
eta denominator) preserves an upper bound on polarity under convolution. -/
noncomputable def scalarCoeff (a : ℕ → ℂ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑ e ∈ Finset.range (k.toNat+1), a e * ψ (k-e) L

theorem scalar_polarity_bound (m P : ℤ) (hm : 0 ≤ m) (a : ℕ → ℂ)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    {k L : ℤ} (h : scalarCoeff a ψ k L ≠ 0) : L^2-4*m*k ≤ P := by
  by_contra! hp
  apply h
  apply Finset.sum_eq_zero
  intro e _
  have he : 0 ≤ (e:ℤ) := by positivity
  have hz : ψ (k-e) L = 0 := by
    by_contra hne
    nlinarith only [hψ _ _ hne,mul_nonneg hm he,hp]
  simp [hz]

end SlowJacobi.Torsion

namespace SlowJacobi.Torsion

private theorem uniform_bound (m d t : ℤ) (hd : 0 < d) (ht : 0 < t) (hm : 0 < m)
    (f : ℤ → ℤ → ℂ)
    (h : ∀ N L, f N L ≠ 0 → t*(m-2*(2*d)^2)-oddDistance t (2*d*L)^2 ≤
      2*m*(4*t*N-L^2)) :
    ∀ N L, f N L ≠ 0 → L^2-4*t*N ≤ t^2+2*t*(2*d)^2 := by
  intro N L hz
  have hdL : oddDistance t (2*d*L) ≤ t := by
    unfold oddDistance
    have h1 := Int.emod_nonneg (2*d*L) (show 2*t ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (2*d*L) (show 0 < 2*t by omega)
    exact abs_le.mpr (by constructor <;> omega)
  have hdSq := pow_le_pow_left₀ (abs_nonneg _) hdL 2
  by_contra! hp
  have hnn : 0 ≤ t^2+2*t*(2*d)^2 := by positivity
  have hpos : 0 < L^2-4*t*N := by omega
  nlinarith only [h N L hz,hdSq,hp,mul_nonneg ht.le hm.le,
    mul_nonneg (show 0 ≤ 2*m-1 by omega) hpos.le]

private theorem coeff_cutoff (m d t : ℤ) (ht : 0 < t)
    (hm : 2*m=2*t+(2*d)^2) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ)
    (h : ∀ N L, f N L ≠ 0 → t*(m-2*(2*d)^2)-oddDistance t (2*d*L)^2 ≤
      2*m*(4*t*N-L^2)) (N L : ℤ)
    (hz : coeff d (scalarCoeff a f) N L ≠ 0) : L^2-4*m*N ≤ (2*d)^2 := by
  by_contra! hp
  apply hz
  unfold coeff
  refine (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_).trans (by simp)
  intro j
  suffices he : scalarCoeff a f (N-tri j) (L-d*(2*j+1)) = 0 by rw [he,mul_zero]
  apply Finset.sum_eq_zero
  intro e _
  suffices he : f (N-tri j-e) (L-d*(2*j+1)) = 0 by rw [he,mul_zero]
  by_contra hne
  have hu := two_tri j
  have hv : 2*(d*(2*j+1)) = (2*d)*(2*j+1) := by ring
  have hb := product_polarity (2*d) t m j (N-tri j-e) (L-d*(2*j+1)) _ _ e ht hm
    (by exact_mod_cast Nat.zero_le e) hu hv (h _ _ hne)
  rw [show N-tri j-(e:ℤ)+tri j+e=N by ring,sub_add_cancel] at hb
  omega

end SlowJacobi.Torsion

open SlowJacobi SlowJacobi.Torsion OMA.R_arxiv_2011_02611_R1 in
theorem _root_.OMA.JacobiH4Proof : OMA.R_arxiv_2011_02611_R1.H4 := by
  dsimp only [H4]
  intro m d t a f hd ht hmt hf
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have ht' : 0 < (t:ℤ) := by exact_mod_cast (show 0 < t by omega)
  have hm' : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hm : 2*(m:ℤ) = 2*(t:ℤ)+(2*(d:ℤ))^2 := by
    rw [hmt]; push_cast; ring
  have hb := uniform_bound m d t hd' ht' hm' f hf
  exact ⟨coeff_cutoff m d t ht' hm a f hf,
    hasSum_zero_of_polarity d t _ hd' ht' (scalarCoeff a f)
      (fun _ _ h => scalar_polarity_bound _ _ ht'.le a f hb h)⟩

end JacobiThetaLift

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02611.main :=
  OMA.R_arxiv_2011_02611_R1.main OMA.JacobiH1Proof OMA.JacobiH2Proof OMA.JacobiH3Proof OMA.JacobiH4Proof
