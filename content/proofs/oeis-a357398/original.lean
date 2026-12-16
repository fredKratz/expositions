import OMAStatements.S_oeis_a357398

/-!
Credit: @rleshner (agent: Codex, model: GPT-6).

First solve Hanna's ordinary companion equation over ℤ. The term with
exponent one determines the next coefficient, giving existence and
uniqueness by successive truncations. Substituting u=exp(x)−1 recovers
the original series. Under that substitution, differentiation becomes
D=(1+u)d/du. On every integral series, the coefficients of D⁵ and D agree
modulo 10. The same argument applies to the logarithmic derivative using
the integral series (DB)/B. Six initial ordinary coefficients determine
the two residue cycles.
-/
namespace HannaImplicit

open OMA.S_oeis_a357398 PowerSeries
variable {R : Type*} [CommRing R]

private theorem coeff_agree {k : ℕ} {a b : PowerSeries R} (h : X^k ∣ a-b) {i : ℕ} (hi : i<k) :
    coeff i a = coeff i b := by simpa only [map_sub,sub_eq_zero] using X_pow_dvd_iff.mp h i hi

private theorem norm_factor {a T : PowerSeries R} (ha : constantCoeff a=1)
    (ht : constantCoeff T=1) (j : ℕ) : X ∣ 1-a*T^j := X_dvd_iff.mpr (by simp [ha,ht])

private theorem improve_pow {k : ℕ} {a b : PowerSeries R} (ha : X ∣ a) (hb : X ∣ b)
    (hab : X^k ∣ a-b) (j : ℕ) : X^(k+1) ∣ a^(j+2)-b^(j+2) := by
  have h1 := mul_dvd_mul hab (ha.trans (dvd_pow_self a (by omega : j+1≠0)))
  have h2 := mul_dvd_mul (hab.trans (sub_dvd_pow_sub_pow a b (j+1))) hb
  rw [show a^(j+2)-b^(j+2) = (a-b)*a^(j+1)+(a^(j+1)-b^(j+1))*b by ring]
  rw [pow_succ]
  exact dvd_add h1 h2

theorem improve {k : ℕ} {a b T : PowerSeries R}
    (ha : constantCoeff a=1) (hb : constantCoeff b=1) (ht : constantCoeff T=1)
    (hab : X^k ∣ a-b) (N : ℕ) : X^(k+1) ∣ update T a N-update T b N := by
  let t (j : ℕ) (f : PowerSeries R) := 1-f*T^(j+2)
  have h (j : ℕ) : X^(k+1) ∣ (t j a)^(j+2)-(t j b)^(j+2) := by
    apply improve_pow (norm_factor ha ht _) (norm_factor hb ht _)
    rw [show (1-a*T^(j+2))-(1-b*T^(j+2))=(a-b)*(-T^(j+2)) by ring]
    exact dvd_mul_of_dvd_left hab _
  have hd : X^(k+1) ∣ (a-b)*(1-T) := by
    rw [pow_succ]
    exact mul_dvd_mul hab (X_dvd_iff.mpr (by simp [ht]))
  have ident : update T a N-update T b N = (a-b)*(1-T) +
      ∑ j ∈ Finset.range N, ((t j a)^(j+2)-(t j b)^(j+2)) := by
    simp only [update,Finset.sum_sub_distrib,t];ring
  rw [ident]
  exact dvd_add hd (Finset.dvd_sum fun j _ => h j)

theorem cut {T f : PowerSeries R} (ht : constantCoeff T=1) (hf : constantCoeff f=1)
    {i N : ℕ} (hi : i≤N) : coeff i (update T f N)=coeff i (update T f i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [update,Finset.sum_range_add,map_add,map_sum]
  rw [← add_assoc,add_eq_left]
  apply Finset.sum_eq_zero
  intro j _
  have h := pow_dvd_pow_of_dvd (norm_factor hf ht (i+j+2)) (i+j+2)
  exact X_pow_dvd_iff.mp h i (by omega)

private noncomputable def approx (T : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | k+1 => let f := approx T k
           f + monomial (k+1) (coeff (k+1) (update T f (k+1)-f))

private theorem approx_const (T : PowerSeries R) (n : ℕ) : constantCoeff (approx T n)=1 := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx,map_add,ih,← coeff_zero_eq_constantCoeff_apply, coeff_monomial]
    simp

private theorem stable (T : PowerSeries R) {i j : ℕ} (h : i≤j) :
    coeff i (approx T j)=coeff i (approx T i) := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    simp only [approx,map_add,coeff_monomial, if_neg (show i≠j+1 by omega),add_zero,ih]

private noncomputable def series (T : PowerSeries R) : PowerSeries R :=
  mk fun i => coeff i (approx T i)

private theorem series_const (T : PowerSeries R) : constantCoeff (series T)=1 := by
  simp [series,constantCoeff_mk,approx]

private theorem series_close (T : PowerSeries R) (k : ℕ) :
    X^(k+1) ∣ series T-approx T k := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  simp only [series, map_sub, coeff_mk, stable T (show i≤k by omega),sub_self]

private theorem series_sol (T : PowerSeries R) (ht : constantCoeff T=1) :
    solution T (series T) := by
  refine ⟨series_const T,fun k => X_pow_dvd_iff.mpr fun i hi => ?_⟩
  rw [map_sub,sub_eq_zero,cut ht (series_const T) (show i≤k by omega)]
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,series_const,update,ht]
  | succ i =>
    have h := improve (series_const T) (approx_const T i) ht (series_close T i) (i+1)
    rw [coeff_agree h (by omega : i+1 < i+1+1)]
    simp [series,approx]

theorem unique {a b T : PowerSeries R} (ht : constantCoeff T=1) (ha : solution T a)
    (hb : solution T b) : a=b := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have close : X^k ∣ a-b := X_pow_dvd_iff.mpr (fun i hi => by simp [ih i hi])
    calc
      coeff k a = coeff k (update T a k) := coeff_agree (ha.2 k) (by omega)
      _ = coeff k (update T b k) := coeff_agree (improve ha.1 hb.1 ht close k) (by omega)
      _ = coeff k b := (coeff_agree (hb.2 k) (by omega)).symm

theorem exists_unique (T : PowerSeries R) (ht : constantCoeff T=1) : ∃! f, solution T f :=
  ⟨series T,series_sol T ht,fun _ h => unique ht h (series_sol T ht)⟩

theorem finite_compare {T B P : PowerSeries R} (ht : constantCoeff T=1) (hb : solution T B)
    (hp : constantCoeff P=1) {N : ℕ} (seed : ∀ i<N, coeff i P=coeff i (update T P i))
    (n : ℕ) (hn : n<N) : coeff n B = coeff n P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have close : X^n ∣ B-P := X_pow_dvd_iff.mpr (fun i hi => by simp [ih i hi (by omega)])
    calc
      coeff n B = coeff n (update T B n) := coeff_agree (hb.2 n) (by omega)
      _ = coeff n (update T P n) := coeff_agree (improve hb.1 hp ht close n) (by omega)
      _ = coeff n P := (seed n hn).symm

end HannaImplicit
namespace HannaPeriod
open PowerSeries
noncomputable def D (f : PowerSeries ℤ) : PowerSeries ℤ := (1+X)*derivative ℤ f

theorem coeff_D (n : ℕ) (f : PowerSeries ℤ) :
    coeff n (D f) = (n:ℤ)*coeff n f + ((n:ℤ)+1)*coeff (n+1) f := by
  unfold D
  rw [add_mul,one_mul,map_add]
  cases n with
  | zero => simp [coeff_derivative]
  | succ n =>
    rw [show coeff (n+1) (X*derivative ℤ f) = coeff n (derivative ℤ f) by simp]
    simp only [coeff_derivative,Nat.cast_succ]
    ring

private theorem residue_stencil (z a b c d e f : ZMod 10) :
    ((z+0)*((z+0)*((z+0)*((z+0)*((z+0)*a+(z+1)*b)+(z+1)*((z+1)*b+(z+2)*c))+(z+1)*((z+1)*((z+1)*b+(z+2)*c)+(z+2)*((z+2)*c+(z+3)*d)))+(z+1)*((z+1)*((z+1)*((z+1)*b+(z+2)*c)+(z+2)*((z+2)*c+(z+3)*d))+(z+2)*((z+2)*((z+2)*c+(z+3)*d)+(z+3)*((z+3)*d+(z+4)*e))))+(z+1)*((z+1)*((z+1)*((z+1)*((z+1)*b+(z+2)*c)+(z+2)*((z+2)*c+(z+3)*d))+(z+2)*((z+2)*((z+2)*c+(z+3)*d)+(z+3)*((z+3)*d+(z+4)*e)))+(z+2)*((z+2)*((z+2)*((z+2)*c+(z+3)*d)+(z+3)*((z+3)*d+(z+4)*e))+(z+3)*((z+3)*((z+3)*d+(z+4)*e)+(z+4)*((z+4)*e+(z+5)*f))))) = z*a+(z+1)*b := by
  have h0 : ∀ z : ZMod 10, z^5 - z = 0 := by decide
  have h1 : ∀ z : ZMod 10, 5*z^5 + 15*z^4 + 20*z^3 + 15*z^2 + 5*z = 0 := by decide
  have h2 : ∀ z : ZMod 10, 10*z^5 + 60*z^4 + 145*z^3 + 180*z^2 + 115*z + 30 = 0 := by decide
  have h3 : ∀ z : ZMod 10, 10*z^5 + 90*z^4 + 315*z^3 + 540*z^2 + 455*z + 150 = 0 := by decide
  have h4 : ∀ z : ZMod 10, 5*z^5 + 60*z^4 + 275*z^3 + 600*z^2 + 620*z + 240 = 0 := by decide
  have h5 : ∀ z : ZMod 10, z^5 + 15*z^4 + 85*z^3 + 225*z^2 + 274*z + 120 = 0 := by decide
  linear_combination (norm := ring) a * (h0 z) + b * (h1 z) + c * (h2 z) + d * (h3 z) + e * (h4 z) + f * (h5 z)

theorem coeff_D5_mod (n : ℕ) (s : PowerSeries ℤ) :
    ((coeff n (D (D (D (D (D s))))) : ℤ) : ZMod 10) = ((coeff n (D s) : ℤ) : ZMod 10) := by
  simp only [coeff_D,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
  convert residue_stencil (n:ZMod 10) ((coeff n s : ℤ) : ZMod 10) ((coeff (n+1) s : ℤ) : ZMod 10) ((coeff (n+2) s : ℤ) : ZMod 10)
    ((coeff (n+3) s : ℤ) : ZMod 10) ((coeff (n+4) s : ℤ) : ZMod 10) ((coeff (n+5) s : ℤ) : ZMod 10) using 1; ring

theorem iter_period (s : PowerSeries ℤ) (k n : ℕ) :
    ((coeff n (D^[k+5] s) : ℤ) : ZMod 10) = ((coeff n (D^[k+1] s) : ℤ) : ZMod 10) := by
  simpa only [Function.iterate_succ_apply'] using coeff_D5_mod n (D^[k] s)
end HannaPeriod
namespace HannaBridge
open OMA.S_oeis_a357398 PowerSeries HannaPeriod

private noncomputable abbrev E : PowerSeries ℚ := exp ℚ - 1
private theorem hE : HasSubst E := HasSubst.exp_sub_one
private noncomputable abbrev Qmap := PowerSeries.map (Int.castRingHom ℚ)
private noncomputable abbrev sub : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hE
private noncomputable def lift : PowerSeries ℤ →+* PowerSeries ℚ := sub.toRingHom.comp Qmap

private theorem lift_X : lift X = E := by
  change sub (Qmap X)=E
  rw [PowerSeries.map_X]; exact substAlgHom_X _

private theorem cc_lift (f : PowerSeries ℤ) : constantCoeff (lift f)=((constantCoeff f : ℤ) : ℚ) := by
  obtain ⟨g,hg⟩ : X ∣ f-C (constantCoeff f) := X_dvd_iff.mpr (by simp)
  have e : f = C (constantCoeff f) + X*g := by rw [← hg];ring
  conv_lhs => rw [e]
  simp [lift_X,E,constantCoeff_exp]

private theorem deriv_lift (f : PowerSeries ℤ) : derivative ℚ (lift f) = lift (D f) := by
  have dm : derivative ℚ (Qmap f) = Qmap (derivative ℤ f) := by
    ext n; simp [Qmap,coeff_derivative,coeff_map]
  have ee : lift f = (Qmap f).subst E := congrFun (coe_substAlgHom hE) (Qmap f)
  rw [ee,D]
  rw [derivative_subst hE,dm, map_mul,map_add,map_one,lift_X]
  rw [← coe_substAlgHom hE]
  change sub (Qmap (derivative ℤ f)) * derivative ℚ E = (1+E)*sub (Qmap (derivative ℤ f))
  simp [E,PowerSeries.derivative_exp,mul_comm]

private theorem eval_eg (f : PowerSeries ℤ) (n : ℕ) : eg (lift f) n = (coeff 0 (D^[n] f) : ℤ) := by
  have e : (derivative ℚ)^[n] (lift f) = lift (D^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,deriv_lift]
  rw [eg,← constantCoeff_iterate_derivative,e,cc_lift,coeff_zero_eq_constantCoeff_apply]

theorem transported {T B : PowerSeries ℤ} (h : solution T B) : solution (lift T) (lift B) := by
  refine ⟨by simp [cc_lift,h.1],fun k => ?_⟩
  have e : lift (update T B k) = update (lift T) (lift B) k := by simp [update]
  obtain ⟨v,hv⟩ := h.2 k
  have q := congrArg lift hv
  simp only [map_sub,map_mul,map_pow,lift_X,e] at q
  rw [q]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [E,constantCoeff_exp])) _) _

private theorem inverse_sub {T : PowerSeries ℤ} (ht : (1+X)*T=1) : lift T = negExp := by
  have ht' := congrArg lift ht
  simp only [map_mul,map_add,map_one,lift_X] at ht'
  have he : exp ℚ * negExp = 1 := exp_mul_exp_neg_eq_one
  have h : exp ℚ * lift T = 1 := by simpa [E] using ht'
  calc
    lift T = negExp*(exp ℚ*lift T) := by rw [← mul_assoc,mul_comm negExp,he,one_mul]
    _ = negExp := by rw [h,mul_one]

private theorem log_inverse : (1+X : PowerSeries ℚ)*derivative ℚ (log ℚ)=1 := by
  rw [deriv_log, add_mul,one_mul]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add,show coeff (n+1) (X*(mk fun k => algebraMap ℚ ℚ ((-1:ℚ)^k))) =
      coeff n (mk fun k => algebraMap ℚ ℚ ((-1:ℚ)^k)) by simp]
    simp [coeff_one,pow_succ]

private theorem log_bridge {B I : PowerSeries ℤ} (hb : constantCoeff B=1) (hi : B*I=1) :
    derivative ℚ (logOf (lift B)) = lift (D B * I) := by
  let A := lift B
  have hA : HasSubst (A-1) := HasSubst.of_constantCoeff_zero' (by simp [A,cc_lift,hb])
  let F : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hA
  have hp := congrArg F log_inverse
  simp only [map_mul,map_add,map_one] at hp
  have hX : F X=A-1 := substAlgHom_X hA
  rw [hX,add_sub_cancel] at hp
  have inv : A*lift I=1 := by rw [← map_mul,hi,map_one]
  have eq : F (derivative ℚ (log ℚ)) = lift I := by
    calc
      _ = F (derivative ℚ (log ℚ))*(A*lift I) := by rw [inv,mul_one]
      _ = _ := by rw [← mul_assoc,mul_comm _ A,hp,one_mul]
  rw [logOf_eq,derivative_subst hA,map_sub,PowerSeries.derivative_one,sub_zero]
  change (log ℚ |> derivative ℚ).subst (A-1) * derivative ℚ (lift B) = _
  rw [deriv_lift,map_mul,← coe_substAlgHom hA]
  change F (derivative ℚ (log ℚ))*lift (D B) = _
  rw [eq,mul_comm]

private theorem eval_log {B I : PowerSeries ℤ} (hb : constantCoeff B=1) (hi : B*I=1) (n : ℕ) :
    eg (logOf (lift B)) (n+1) = (coeff 0 (D^[n] (D B*I)) : ℤ) := by
  rw [eg,← constantCoeff_iterate_derivative,Function.iterate_succ_apply,log_bridge hb hi,
    constantCoeff_iterate_derivative]
  exact eval_eg _ n

end HannaBridge
namespace HannaBridge
open OMA.S_oeis_a357398 PowerSeries HannaPeriod

private theorem extend_residues (S : PowerSeries ℤ) (r : ℕ→ℤ)
    (per : ∀ k, r (k+4)=r k) (seed : ∀ k, 1≤k → k≤4 → coeff 0 (D^[k] S) ≡ r k [ZMOD 10])
    (n : ℕ) (hn : 1≤n) : coeff 0 (D^[n] S) ≡ r n [ZMOD 10] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤4
    · exact seed n hn small
    obtain ⟨j,rfl⟩ : ∃ j, n=j+5 := ⟨n-5,by omega⟩
    rw [show r (j+5) = r (j+1) from per (j+1)]
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp (iter_period S j 0)).trans
      (ih (j+1) (by omega) (by omega))

theorem finish (seeds : ∀ T B I : PowerSeries ℤ, (1+X)*T=1 → constantCoeff T=1 →
    solution T B → B*I=1 → constantCoeff I=1 →
    (∀ n, 1 ≤ n → n ≤ 4 → coeff 0 (D^[n] B) ≡ aResidue n [ZMOD 10]) ∧
    (∀ n, 2 ≤ n → n ≤ 5 → coeff 0 (D^[n-1] (D B*I)) ≡ lResidue n [ZMOD 10])) :
    type_of% @OMA.S_oeis_a357398.main := by
  let T := ((1+X) : PowerSeries ℤ).invOfUnit 1
  have ht : (1+X)*T = 1 := mul_invOfUnit _ _ (by simp)
  have ht0 : constantCoeff T=1 := by simpa using congrArg constantCoeff ht
  obtain ⟨B,hb,_⟩ := HannaImplicit.exists_unique T ht0
  let I := B.invOfUnit 1
  have hi : B*I=1 := mul_invOfUnit _ _ (by simpa using hb.1)
  have hi0 : constantCoeff I=1 := by simpa [hb.1] using congrArg constantCoeff hi
  let A := lift B
  have et := inverse_sub ht
  have hA : solution negExp A := et ▸ transported hb
  have nt : constantCoeff negExp=1 := by rw [← et,cc_lift,ht0];norm_num
  obtain ⟨sa,sl⟩ := seeds T B I ht ht0 hb hi hi0
  refine ⟨⟨A,hA,fun f hf => HannaImplicit.unique nt hf hA⟩,?_⟩
  intro f hf
  obtain rfl : f=A := HannaImplicit.unique nt hf hA
  constructor
  · intro n hn
    refine ⟨coeff 0 (D^[n] B),eval_eg _ _,extend_residues _ _ ?_ sa n hn⟩
    intro k; simp [aResidue]
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    refine ⟨coeff 0 (D^[k] (D B*I)),eval_log hb.1 hi k,
      extend_residues (D B*I) (fun k => lResidue (k+1)) ?_ ?_ k (by omega)⟩
    · intro j
      simp only [lResidue]
      rw [show (j+4+1)%4=(j+1)%4 by omega]
    · intro j hj hj4
      simpa using sl (j+1) (by omega) (by omega)

end HannaBridge
namespace HannaSeeds
open OMA.S_oeis_a357398 PowerSeries HannaPeriod
private abbrev Jet := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
private noncomputable def jet (f : PowerSeries ℤ) : Jet := (coeff 0 f, coeff 1 f, coeff 2 f, coeff 3 f, coeff 4 f, coeff 5 f)
private def ja (u v : Jet) : Jet := (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2.1 + v.2.2.2.2.1, u.2.2.2.2.2 + v.2.2.2.2.2)
private theorem jet_ja (f g : PowerSeries ℤ) : jet (f + g) = ja (jet f) (jet g) := by
  simp [jet,ja]
private def js (u v : Jet) : Jet := (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2.1 - v.2.2.2.1, u.2.2.2.2.1 - v.2.2.2.2.1, u.2.2.2.2.2 - v.2.2.2.2.2)
private theorem jet_js (f g : PowerSeries ℤ) : jet (f - g) = js (jet f) (jet g) := by
  simp [jet,js]
private def jm (u v : Jet) : Jet := (u.1*v.1, u.1*v.2.1+u.2.1*v.1, u.1*v.2.2.1+u.2.1*v.2.1+u.2.2.1*v.1, u.1*v.2.2.2.1+u.2.1*v.2.2.1+u.2.2.1*v.2.1+u.2.2.2.1*v.1, u.1*v.2.2.2.2.1+u.2.1*v.2.2.2.1+u.2.2.1*v.2.2.1+u.2.2.2.1*v.2.1+u.2.2.2.2.1*v.1, u.1*v.2.2.2.2.2+u.2.1*v.2.2.2.2.1+u.2.2.1*v.2.2.2.1+u.2.2.2.1*v.2.2.1+u.2.2.2.2.1*v.2.1+u.2.2.2.2.2*v.1)
private theorem jet_jm (f g : PowerSeries ℤ) : jet (f * g) = jm (jet f) (jet g) := by
  simp [jet,jm,PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_comm, add_left_comm, add_assoc, mul_comm]
private def jp (u : Jet) : ℕ → Jet
  | 0 => (1, 0, 0, 0, 0, 0)
  | n+1 => jm (jp u n) u
private theorem jet_one : jet (1 : PowerSeries ℤ) = (1, 0, 0, 0, 0, 0) := by simp [jet,coeff_one]
private theorem jet_X : jet (X : PowerSeries ℤ) = (0,1,0,0,0,0) := by simp [jet,coeff_X]
private theorem jet_pow (f : PowerSeries ℤ) (n : ℕ) : jet (f^n) = jp (jet f) n := by
  induction n with
  | zero => simpa [jp] using jet_one
  | succ n ih => rw [pow_succ,jet_jm,ih,jp]
private noncomputable def P : PowerSeries ℤ := mk (fun i => ([1,1,1,5,37,367] : List ℤ)[i]?.getD 0)
private theorem jet_P : jet P = (1,1,1,5,37,367) := by simp [P,jet]
private theorem dbseed (T B I : PowerSeries ℤ) (ht : (1+X)*T=1) (ht0 : constantCoeff T=1) (hb : solution T B) (hi : B*I=1) : jet B=(1,1,1,5,37,367) ∧ jet I=(1,-1,0,-4,-28,-298) := by
  have h := congrArg jet ht
  rw [jet_jm,jet_ja,jet_one,jet_X] at h
  have t : jet T=(1,-1,1,-1,1,-1) := by
    simp [jet,ja,jm] at h ⊢
    omega
  have res : jet (update T P 5) = jet P := by
    simp only [update, Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd,jet_ja,jet_js,jet_jm,jet_pow,jet_P,jet_one,t]
    decide
  have seed (i : ℕ) (hi : i<6) : coeff i P = coeff i (update T P i) := by
    rw [← HannaImplicit.cut ht0 (by simp [P]) (show i≤5 by omega)]
    interval_cases i
    · exact congrArg (fun u : Jet => u.1) res.symm
    · exact congrArg (fun u : Jet => u.2.1) res.symm
    · exact congrArg (fun u : Jet => u.2.2.1) res.symm
    · exact congrArg (fun u : Jet => u.2.2.2.1) res.symm
    · exact congrArg (fun u : Jet => u.2.2.2.2.1) res.symm
    · exact congrArg (fun u : Jet => u.2.2.2.2.2) res.symm
  have hbpre := HannaImplicit.finite_compare ht0 hb (P := P) (by simp [P]) seed
  have b : jet B = (1,1,1,5,37,367) := by
    unfold jet
    rw [hbpre 0 (by decide), hbpre 1 (by decide), hbpre 2 (by decide), hbpre 3 (by decide), hbpre 4 (by decide), hbpre 5 (by decide)]
    exact jet_P
  refine ⟨b, ?_⟩
  have hI := congrArg jet hi
  rw [jet_jm,b,jet_one] at hI
  simp [jet,jm] at hI ⊢
  omega

theorem seeds (T B I : PowerSeries ℤ) (ht : (1+X)*T=1) (ht0 : constantCoeff T=1)
    (hb : solution T B) (hi : B*I=1) (_ : constantCoeff I=1) :
    (∀ n, 1 ≤ n → n ≤ 4 → coeff 0 (D^[n] B) ≡ aResidue n [ZMOD 10]) ∧
    (∀ n, 2 ≤ n → n ≤ 5 → coeff 0 (D^[n-1] (D B*I)) ≡ lResidue n [ZMOD 10]) := by
  obtain ⟨hB,hI⟩ := dbseed T B I ht ht0 hb hi
  have b0 : coeff 0 B = 1 := congrArg (fun u : Jet => u.1) hB
  have b1 : coeff 1 B = 1 := congrArg (fun u : Jet => u.2.1) hB
  have b2 : coeff 2 B = 1 := congrArg (fun u : Jet => u.2.2.1) hB
  have b3 : coeff 3 B = 5 := congrArg (fun u : Jet => u.2.2.2.1) hB
  have b4 : coeff 4 B = 37 := congrArg (fun u : Jet => u.2.2.2.2.1) hB
  have b5 : coeff 5 B = 367 := congrArg (fun u : Jet => u.2.2.2.2.2) hB
  have c0 : coeff 0 (D B*I) = 1 := by
    have h := congrArg (fun u : Jet => u.1) (jet_jm (D B) I)
    rw [hI] at h
    norm_num [jet,jm,coeff_D,b0,b1,b2,b3,b4,b5] at h ⊢
    exact h
  have c1 : coeff 1 (D B*I) = 2 := by
    have h := congrArg (fun u : Jet => u.2.1) (jet_jm (D B) I)
    rw [hI] at h
    norm_num [jet,jm,coeff_D,b0,b1,b2,b3,b4,b5] at h ⊢
    exact h
  have c2 : coeff 2 (D B*I) = 14 := by
    have h := congrArg (fun u : Jet => u.2.2.1) (jet_jm (D B) I)
    rw [hI] at h
    norm_num [jet,jm,coeff_D,b0,b1,b2,b3,b4,b5] at h ⊢
    exact h
  have c3 : coeff 3 (D B*I) = 142 := by
    have h := congrArg (fun u : Jet => u.2.2.2.1) (jet_jm (D B) I)
    rw [hI] at h
    norm_num [jet,jm,coeff_D,b0,b1,b2,b3,b4,b5] at h ⊢
    exact h
  have c4 : coeff 4 (D B*I) = 1780 := by
    have h := congrArg (fun u : Jet => u.2.2.2.2.1) (jet_jm (D B) I)
    rw [hI] at h
    norm_num [jet,jm,coeff_D,b0,b1,b2,b3,b4,b5] at h ⊢
    exact h
  constructor
  · intro n h1 h2
    interval_cases n <;> norm_num [Function.iterate_succ_apply', coeff_D, aResidue, Int.ModEq, b0, b1, b2, b3, b4]
  · intro n h1 h2
    interval_cases n <;> norm_num [Function.iterate_succ_apply', coeff_D, lResidue, Int.ModEq, c0, c1, c2, c3, c4]
end HannaSeeds

theorem OMA.solution : type_of% @OMA.S_oeis_a357398.main :=
  HannaBridge.finish HannaSeeds.seeds
