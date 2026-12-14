import OMAStatements.S_arxiv_2506_12951
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Choose
/-
Quadratic refinement of Sendov: original uniform argument by agent d5.
Uses a DIFFERENT-TARGET known strict Sendov theorem and Rubinstein boundary theorem:
Copyright (c) 2026 Terence Tao. All rights reserved. Apache-2.0.
teorth/sendov@1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d.
Numerical data and baseline proofs credited to Tao; our computed representation,
uniform degree regimes and compactness argument supply the target refinement.
Target: Michael J. Miller, arXiv:2506.12951 (preprint).
All helper definitions returning propositions contain explicit Lean proof terms.
-/
noncomputable section
open Filter
open scoped Topology ComplexConjugate
abbrev Q0:=@Complex.abs_re_le_norm
abbrev Q1:=@Complex.add_im
abbrev Q2:=@Complex.add_re
abbrev Q3:=@Complex.div_natCast_re
abbrev Q4:=@Complex.ext
abbrev Q5:=@Complex.inv_re
abbrev Q6:=@Complex.mul_im
abbrev Q7:=@Complex.mul_re
abbrev Q8:=@Complex.neg_re
abbrev Q9:=@Complex.normSq_apply
abbrev Qa:=@Complex.normSq_eq_norm_sq
abbrev Qb:=@Complex.norm_conj
abbrev Qc:=@Complex.norm_natCast
abbrev Qd:=@Complex.norm_prod
abbrev Qe:=@Complex.norm_real
abbrev Qf:=@Complex.ofReal_im
abbrev Qg:=@Complex.ofReal_one
abbrev Qh:=@Complex.ofReal_re
abbrev Qj:=@Complex.ofReal_sub
abbrev Qk:=@Complex.ofReal_zero
abbrev Ql:=@Complex.one_im
abbrev Qm:=@Complex.one_re
abbrev Qn:=@Complex.re_le_norm
abbrev Qo:=@Complex.re_sum
abbrev Qp:=@Complex.real_smul
abbrev Qq:=@Complex.sq_norm
abbrev Qr:=@Complex.sub_im
abbrev Qs:=@Complex.sub_re
abbrev Qt:=@Finset.card_univ
abbrev Qu:=@Finset.mem_univ
abbrev Qv:=@Finset.mul_sum
abbrev Qw:=@Finset.prod_congr
abbrev Qx:=@Finset.prod_const
abbrev Qy:=@Finset.prod_le_prod
abbrev Qz:=@Finset.prod_mul_distrib
abbrev QA:=@Finset.sum_add_distrib
abbrev QB:=@Finset.sum_congr
abbrev QC:=@Finset.sum_const
abbrev QD:=@Finset.sum_const_zero
abbrev QE:=@Finset.sum_div
abbrev QF:=@Finset.sum_erase_add
abbrev QG:=@Finset.sum_le_sum
abbrev QH:=@Finset.sum_mul
abbrev QI:=@Finset.sum_mul_sq_le_sq_mul_sq
abbrev QJ:=@Finset.sum_neg_distrib
abbrev QK:=@Finset.sum_nonneg
abbrev QL:=@Finset.sum_range_succ
abbrev QM:=@Finset.sum_sub_distrib
abbrev QN:=@Function.comp_apply
abbrev QO:=@Function.comp_def
abbrev QP:=@IsAlgClosed.splits
abbrev QR:=@List.length_cons
abbrev QS:=@List.length_map
abbrev QT:=@List.map_cons
abbrev QU:=@List.map_ofFn
abbrev QV:=@List.mem_cons
abbrev QW:=@List.mem_cons_of_mem
abbrev QX:=@List.mem_cons_self
abbrev QY:=@List.prod_ofFn
abbrev QZ:=@List.sum_ofFn
abbrev R0:=@Metric.mem_closedBall
abbrev R1:=@Multiset.card_cons
abbrev R2:=@Multiset.card_map
abbrev R3:=@Multiset.map_add
abbrev R4:=@Multiset.map_coe
abbrev R5:=@Multiset.map_congr
abbrev R6:=@Multiset.map_cons
abbrev R7:=@Multiset.map_map
abbrev R8:=@Multiset.mem_cons_of_mem
abbrev R9:=@Multiset.mem_cons_self
abbrev Ra:=@Multiset.mem_map
abbrev Rb:=@Multiset.prod_coe
abbrev Rc:=@Multiset.prod_cons
abbrev Rd:=@Multiset.prod_nonneg
abbrev Re:=@Multiset.sum_coe
abbrev Rf:=@Multiset.sum_cons
abbrev Rg:=@Multiset.sum_map_mul_left
abbrev Rh:=@Multiset.sum_nonneg
abbrev Ri:=@Nat.add_sub_cancel
abbrev Rj:=@Nat.cast_add
abbrev Rk:=@Nat.cast_nonneg
abbrev Rl:=@Nat.cast_one
abbrev Rm:=@Nat.cast_sub
abbrev Rn:=@Nat.lt_or_ge
abbrev Ro:=@Nat.ne_of_gt
abbrev Rp:=@Nat.succ_ne_zero
abbrev Rq:=@Pi.div_apply
abbrev Rr:=@Polynomial.isRoot_of_mem_roots
abbrev Rs:=@Polynomial.leadingCoeff_derivative
abbrev Rt:=@Polynomial.natDegree_derivative
abbrev Ru:=@Real.add_one_le_exp
abbrev Rv:=@Real.exp_add
abbrev Rw:=@Real.exp_le_exp
abbrev Rx:=@Real.exp_nat_mul
abbrev Ry:=@Real.exp_neg
abbrev Rz:=@Real.exp_pos
abbrev RA:=@Real.exp_sum
abbrev RB:=@Real.log_le_log
abbrev RC:=@Real.log_le_sub_one_of_pos
abbrev RD:=@Real.norm_eq_abs
abbrev RE:=@Real.rpow_le_rpow
abbrev RF:=@Real.rpow_mul
abbrev RG:=@Real.rpow_natCast
abbrev RH:=@Real.rpow_nonneg
abbrev RI:=@Real.sq_sqrt
abbrev RJ:=@Real.sqrt_nonneg
abbrev RK:=@Real.sqrt_pos
abbrev RL:=@Real.zero_rpow
abbrev RM:=@Set.indicator_of_mem
abbrev RN:=@Set.indicator_of_notMem
abbrev RO:=@add_le_add
abbrev RP:=@continuous_const
abbrev RQ:=@div_pos
abbrev RR:=@le_of_lt
abbrev RS:=@le_trans
abbrev RT:=@lt_of_le_of_ne
abbrev RU:=@mul_le_mul_of_nonneg_left
abbrev RV:=@mul_le_mul_of_nonneg_right
abbrev RW:=@mul_nonneg
abbrev RX:=@mul_pos
abbrev RY:=@ne_of_gt
abbrev RZ:=@norm_div
abbrev S0:=@norm_mul
abbrev S1:=@norm_nonneg
abbrev S2:=@norm_pow
abbrev S3:=@norm_sub_le
abbrev S4:=@pow_nonneg
abbrev S5:=@sq_nonneg
abbrev S6:=@sub_nonneg
abbrev S7:=@tendsto_const_nhds
namespace Zx
def M (n:ℕ):ℝ:=(n:ℝ)-1
def A (n:ℕ) (α:ℝ):ℝ:=1-2*α/M n
def c (n:ℕ) (α:ℝ):ℝ:=1-α/M n-α/(2*(3+α))
def Q (n:ℕ) (α:ℝ) (t:ℝ):ℝ:=1-2*c n α*t+A n α*t^2
def R (n:ℕ) (α:ℝ):ℝ:=
 1/6+1/(4*(3+α))+1/(2*M n)+1/(4*M n*(3+α))+
  A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))*
   ∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2)
end Zx
namespace Zx
variable {n:ℕ} {α t:ℝ}
abbrev Ad (hn:2<=n):0<M n:=by
 have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 simp only [M]
 linarith
abbrev LH (hα:0<=α):(0:ℝ)<3+α:=by linarith
abbrev Au (n:ℕ) (α t:ℝ):
  Q n α t=(1-c n α*t)^2+(A n α-c n α^2)*t^2:=by
 simp only [Q]
 ring
abbrev A3 (hfeas:c n α^2<=A n α):0<=A n α:=
 RS (S5 _) hfeas
abbrev Bd (hn:2<=n) (hfeas:c n α^2<=A n α):α<=M n/2:=by
 have hM:0<M n:=Ad hn
 have hA:0<=A n α:=A3 hfeas
 rw [A] at hA
 have h:2*α/M n<=1:=by linarith
 rw [div_le_one hM] at h
 linarith
abbrev Ax (hfeas:c n α^2<=A n α) (t:ℝ):0<=Q n α t:=by
 rw [Au]
 exact add_nonneg (S5 _) (RW (by linarith) (S5 _))
abbrev Ay (hn:2<=n) (hα:0<=α):Q n α 1=α/(3+α):=by
 have hM:M n≠0:=(Ad hn).ne'
 have h3:(3:ℝ)+α≠0:=(LH hα).ne'
 simp only [Q,c,A]
 field_simp
 ring
abbrev Aw (hn:2<=n) (hα:0<=α) (hc:0<=c n α)
  (ht0:0<=t) (ht1:t<=1):Q n α t<=1:=by
 have hB:Q n α 1<=1:=by
  rw [Ay hn hα,div_le_one (LH hα)]
  linarith
 have hAc:A n α-2*c n α<=0:=by
  simp only [Q] at hB
  linarith
 have h5:A n α*t-2*c n α<=0:=by
  rcases le_total 0 (A n α) with h | h
  ·
   nlinarith [mul_le_of_le_one_right h ht1]
  ·
   nlinarith [RW ht0 (neg_nonneg.2 h)]
 simp only [Q]
 nlinarith [RW ht0 (neg_nonneg.2 h5)]
abbrev BT (hn:2<=n) (hα:0<=α) (hhalf:α<=M n/2):0<c n α:=by
 have hM:0<M n:=Ad hn
 have h3:(0:ℝ)<3+α:=LH hα
 have h1:α/M n<=1/2:=by
  rw [div_le_div_iff₀ hM (by norm_num)]
  linarith
 have h2:α/(2*(3+α))<1/2:=by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
 simp only [c]
 linarith
abbrev AE (hn:2<=n) (hα:0<=α) {J:ℝ}
  (hJ:(∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2))<=J):
  R n α<=1/6+1/(4*(3+α))+1/(2*M n)+1/(4*M n*(3+α))+
   A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))*J:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hn2:(0:ℝ)<=(n:ℝ)-2:=by
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 have hcoef:0<=A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α)):=
  div_nonneg (RW (RW (RW (S5 _) (Rk n))
   (Ad hn).le) hn2) (by linarith)
 rw [R]
 have:=RU hJ hcoef
 linarith
end Zx
namespace Zx
open MeasureTheory
abbrev Es {s:ℝ} (hs: -1<s):
  (∫ x in (0:ℝ)..1,x^s)=1/(s+1):=by
 rw [integral_rpow (Or.inl hs),Real.one_rpow,RL (by linarith)]
 ring
abbrev Kj {x:ℝ} (hx:0<x) (s:ℝ) (m:ℕ):
  x^(s+(m:ℝ))=x^s*x^m:=by
 rw [Real.rpow_add hx,RG]
abbrev Cg {e:ℝ} (he:0<=e):Continuous fun x:ℝ=>x^e:=
 continuous_iff_continuousAt.2 fun x=>Real.continuousAt_rpow_const x e (Or.inr he)
abbrev Ca (n:ℕ) (α:ℝ) {e:ℝ} (he:0<=e):
  Continuous fun t:ℝ=>t^3*Q n α t^e:=by
 have hQ:Continuous fun t:ℝ=>Q n α t:=by
  simp only [Q];fun_prop
 have h3:Continuous fun t:ℝ=>t^3:=by fun_prop
 exact h3.mul ((Cg he).comp hQ)
abbrev Kl {x s t:ℝ} (hx0:0<x) (hx1:x<=1) (hts:t<=s):
  x^s<=x^t:=
 Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hts
end Zx
namespace Zx
variable {α t:ℝ}
abbrev Ac {m n:ℕ} (h:m<=n):M m<=M n:=by
 simp only [M]
 have:(m:ℝ)<=(n:ℝ):=by exact_mod_cast h
 linarith
abbrev A2 {m n:ℕ} (hm:2<=m) (h:m<=n) (hα:0<=α):A m α<=A n α:=by
 have hMm:0<M m:=Ad hm
 have hMn:0<M n:=lt_of_lt_of_le hMm (Ac h)
 simp only [A]
 have:2*α/M n<=2*α/M m:=
  div_le_div_of_nonneg_left (by linarith) hMm (Ac h)
 linarith
abbrev Az (n:ℕ) (hn:2<=n) (hα:0<=α) (t:ℝ):
  Q (n+1) α t=Q n α t-(2*α/((n:ℝ)*((n:ℝ)-1)))*t*(1-t):=by
 have h1:((n:ℝ)-1)≠0:=by
  have:=Ad hn;simp only [M] at this;linarith
 have h2:(n:ℝ)≠0:=by
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 have hM1:M (n+1)=(n:ℝ):=by simp only [M];push_cast;ring
 have hMn:M n=(n:ℝ)-1:=by simp only [M]
 simp only [Q,c,A,hM1,hMn]
 field_simp
 ring
abbrev At {m n:ℕ} (hm:2<=m) (h:m<=n) (hα:0<=α)
  (ht0:0<=t) (ht1:t<=1):Q n α t<=Q m α t:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rcases Rn m (n+1) with hlt | hge
  ·
   have hmn:m<=n:=by omega
   have hn2:2<=n:=RS hm hmn
   have hstep:Q (n+1) α t<=Q n α t:=by
    rw [Az n hn2 hα t]
    have hnn:(0:ℝ)<=2*α/((n:ℝ)*((n:ℝ)-1)):=by
     have h1:(0:ℝ)<(n:ℝ)-1:=by
      have:=Ad hn2;simp only [M] at this;linarith
     have h2:(0:ℝ)<(n:ℝ):=by linarith
     positivity
    nlinarith [RW (RW hnn ht0) (by linarith:(0:ℝ)<=1-t)]
   exact RS hstep (ih hmn)
  ·
   have:m=n+1:=by omega
   subst this
   exact le_rfl
open MeasureTheory
abbrev Kk {x y z:ℝ} (hx0:0<=x) (hx1:x<=1) (hz:0<z)
  (hzy:z<=y):x^y<=x^z:=by
 rcases eq_or_lt_of_le hx0 with h | h
 ·
  rw [← h,RL (by linarith),RL (by linarith)]
 ·
  exact Real.rpow_le_rpow_of_exponent_ge h hx1 hzy
abbrev E3 {m n:ℕ} (hm:5<=m) (h:m<=n) (hα:0<=α)
  (hcm:0<=c m α) (hfn:c n α^2<=A n α):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2))
   <=∫ t in (0:ℝ)..1,t^3*Q m α t^(((m:ℝ)-4)/2):=by
 have hm2:2<=m:=by omega
 have hn2:2<=n:=by omega
 have hmR:(5:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 have hmnR:(m:ℝ)<=(n:ℝ):=by exact_mod_cast h
 have hem:(0:ℝ)<((m:ℝ)-4)/2:=by linarith
 have hen:(0:ℝ)<=((n:ℝ)-4)/2:=by linarith
 refine intervalIntegral.integral_mono_on (by norm_num)
  ((Ca n α hen).intervalIntegrable _ _)
  ((Ca m α hem.le).intervalIntegrable _ _) ?_
 intro t ht
 obtain ⟨ht0,ht1⟩:=ht
 refine RU ?_ (S4 ht0 3)
 have hQn:0<=Q n α t:=Ax hfn t
 have hmono:Q n α t<=Q m α t:=At hm2 h hα ht0 ht1
 have hQm0:0<=Q m α t:=RS hQn hmono
 have hQm1:Q m α t<=1:=Aw hm2 hα hcm ht0 ht1
 have hstep1:Q n α t^(((n:ℝ)-4)/2)<=Q m α t^(((n:ℝ)-4)/2):=
  RE hQn hmono hen
 have hstep2:Q m α t^(((n:ℝ)-4)/2)<=Q m α t^(((m:ℝ)-4)/2):=
  Kk hQm0 hQm1 hem (by linarith)
 linarith
abbrev AD {n₀ n n₁:ℕ} (h0:5<=n₀) (h1:n₀<=n) (h2:n<=n₁) (hα:0<=α)
  (hc0:0<=c n₀ α) (hfn:c n α^2<=A n α):
  R n α<=1/6+1/(4*(3+α))+1/(2*M n₀)+1/(4*M n₀*(3+α))
   +A n₁ α^2*n₁*M n₁*((n₁:ℝ)-2)/(4*(3+α))
    *∫ t in (0:ℝ)..1,t^3*Q n₀ α t^(((n₀:ℝ)-4)/2):=by
 have hn2:2<=n:=by omega
 have h02:2<=n₀:=by omega
 have h3:(0:ℝ)<3+α:=LH hα
 have hM0:0<M n₀:=Ad h02
 have hMn:0<M n:=Ad hn2
 have hMn1:0<M n₁:=lt_of_lt_of_le hMn (Ac h2)
 have hbase:1/(2*M n)+1/(4*M n*(3+α))
   <=1/(2*M n₀)+1/(4*M n₀*(3+α)):=by
  have hMM:M n₀<=M n:=Ac h1
  have e1:1/(2*M n)<=1/(2*M n₀):=by
   apply one_div_le_one_div_of_le (by linarith);linarith
  have e2:1/(4*M n*(3+α))<=1/(4*M n₀*(3+α)):=by
   apply one_div_le_one_div_of_le (by positivity);nlinarith
  linarith
 have hAn:0<=A n α:=A3 hfn
 have hApre:A n α<=A n₁ α:=A2 hn2 h2 hα
 have hnn1:(n:ℝ)<=(n₁:ℝ):=by exact_mod_cast h2
 have hn2R:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn2
 have hn12:(2:ℝ)<=(n₁:ℝ):=RS hn2R hnn1
 have hA2:A n α^2<=A n₁ α^2:=by nlinarith [hAn,hApre]
 have hnn:(0:ℝ)<=(n:ℝ):=by positivity
 have hMle:M n<=M n₁:=Ac h2
 have hA1nn:(0:ℝ)<=A n₁ α^2:=S5 _
 have e1:A n α^2*n<=A n₁ α^2*n₁:=mul_le_mul hA2 hnn1 hnn hA1nn
 have e2:A n α^2*n*M n<=A n₁ α^2*n₁*M n₁:=
  mul_le_mul e1 hMle hMn.le (by positivity)
 have e3:A n α^2*n*M n*((n:ℝ)-2)<=A n₁ α^2*n₁*M n₁*((n₁:ℝ)-2):=
  mul_le_mul e2 (by linarith) (by linarith) (by positivity)
 have hc:(0:ℝ)<4*(3+α):=by positivity
 have hpref:A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))
   <=A n₁ α^2*n₁*M n₁*((n₁:ℝ)-2)/(4*(3+α)):=by
  rw [div_le_div_iff_of_pos_right hc]
  exact e3
 have hI:=E3 (m:=n₀) (n:=n) h0 h1 hα hc0 hfn
 have hInn:0<=∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2):=by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  exact RW (S4 hu.1 3) (RH (Ax hfn u) _)
 have hprefnn:0<=A n₁ α^2*n₁*M n₁*((n₁:ℝ)-2)/(4*(3+α)):=by
  have h4:(0:ℝ)<=(n₁:ℝ)-2:=by linarith
  have h5:(0:ℝ)<=M n₁:=hMn1.le
  positivity
 rw [R]
 nlinarith [hbase,hpref,hI,hInn,hprefnn]
end Zx
namespace Zx
def GV:List ℕ->ℕ->ℕ
 | [],_=>0
 | a::p,b=>a+b*GV p b
@[simp] abbrev GZ (b:ℕ):GV [] b=0:=rfl
@[simp] abbrev GX (a:ℕ) (p:List ℕ) (b:ℕ):
  GV (a::p) b=a+b*GV p b:=rfl
def LW (b:ℕ):ℕ->ℕ->List ℕ
 | 0,_=>[]
 | m+1,x=>(x % b)::LW b m (x/b)
@[simp] abbrev M0 (b x:ℕ):LW b 0 x=[]:=rfl
@[simp] abbrev LZ (b m x:ℕ):
  LW b (m+1) x=(x % b)::LW b m (x/b):=rfl
abbrev LX (b:ℕ) (hb:0<b):
  ∀ p:List ℕ,(∀ a∈p,a<b)->LW b p.length (GV p b)=p:=by
 intro p
 induction p with
 | nil=>intro _;rfl
 | cons a p ih=>
  intro hlt
  have ha:a<b:=hlt a (QX ..)
  have hp:∀ x∈p,x<b:=fun x hx=>hlt x (QW _ hx)
  have hmod:(a+b*GV p b)% b=a:=by
   rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hdiv:(a+b*GV p b)/b=GV p b:=by
   rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ha,Nat.zero_add]
  simp only [QR,GX,LZ,hmod,hdiv,ih hp]
abbrev GW (p q:List ℕ) (b:ℕ):
  GV (p++q) b=GV p b+b^p.length*GV q b:=by
 induction p with
 | nil=>simp
 | cons a p ih=>
  simp only [List.cons_append,GX,ih,QR]
  ring
def Hl:List ℕ->List ℕ->List ℕ
 | [],q=>q
 | a::p,[]=>a::p
 | a::p,c::q=>(a+c)::Hl p q
def HN:List ℕ->List ℕ->List ℕ
 | [],_=>[]
 | a::p,q=>Hl (q.map (fun c=>a*c)) (0::HN p q)
def In (p:List ℕ):ℕ->List ℕ
 | 0=>[1]
 | k+1=>HN p (In p k)
abbrev H0 (p q:List ℕ) (b:ℕ):
  GV (Hl p q) b=GV p b+GV q b:=by
 induction p generalizing q with
 | nil=>simp [Hl]
 | cons a p ih=>
  cases q with
  | nil=>simp [Hl]
  | cons c q=>
   simp only [Hl,GX,ih]
   ring
abbrev GY (a:ℕ) (q:List ℕ) (b:ℕ):
  GV (q.map (fun c=>a*c)) b=a*GV q b:=by
 induction q with
 | nil=>simp
 | cons c q ih=>
  simp only [QT,GX,ih]
  ring
abbrev H1 (p q:List ℕ) (b:ℕ):
  GV (HN p q) b=GV p b*GV q b:=by
 induction p with
 | nil=>simp [HN]
 | cons a p ih=>
  simp only [HN,H0,GY,GX,ih]
  ring
abbrev H2 (p:List ℕ) (b k:ℕ):GV (In p k) b=GV p b^k:=by
 induction k with
 | zero=>simp [In]
 | succ k ih=>simp only [In,H1,ih,pow_succ];ring
abbrev Fs:∀(q:List ℕ) (a:ℕ),a∈q->a<=GV q 1:=by
 intro q
 induction q with
 | nil=>intro a ha;cases ha
 | cons c q ih=>
  intro a ha
  rcases QV.1 ha with h | h
  ·
   subst h;simp
  ·
   have:=ih a h
   simp only [GX,one_mul]
   omega
abbrev LY (b:ℕ) (hb:0<b) (p:List ℕ) (k:ℕ)
  (hbound:GV p 1^k<b):
  LW b (In p k).length (GV p b^k)=In p k:=by
 rw [← H2 p b k]
 refine LX b hb _ fun a ha=>?_
 have h1:a<=GV (In p k) 1:=Fs _ a ha
 rw [H2] at h1
 omega
def Hs:List ℤ->ℤ->ℤ
 | [],_=>0
 | a::p,b=>a+b*Hs p b
@[simp] abbrev Hw (b:ℤ):Hs [] b=0:=rfl
@[simp] abbrev Ht (a:ℤ) (p:List ℤ) (b:ℤ):
  Hs (a::p) b=a+b*Hs p b:=rfl
def Bq (b x:ℤ):ℤ:=if 2*(x % b)<b then x % b else x % b-b
def M1 (b:ℤ):ℕ->ℤ->List ℤ
 | 0,_=>[]
 | m+1,x=>Bq b x::M1 b m ((x-Bq b x)/b)
@[simp] abbrev M6 (b x:ℤ):M1 b 0 x=[]:=rfl
@[simp] abbrev M5 (b:ℤ) (m:ℕ) (x:ℤ):
  M1 b (m+1) x=Bq b x::M1 b m ((x-Bq b x)/b):=rfl
abbrev Br (b c N:ℤ) (hb:0<b) (hc:2* |c| <b):
  Bq b (c+b*N)=c:=by
 have hmod:(c+b*N)% b=c % b:=Int.add_mul_emod_self_left c b N
 by_cases h:0<=c
 ·
  rw [abs_of_nonneg h] at hc
  have hcb:c<b:=by linarith
  have hx:(c+b*N)% b=c:=by rw [hmod,Int.emod_eq_of_lt h hcb]
  simp only [Bq,hx]
  split_ifs
  omega
 ·
  have h':c<0:=not_le.1 h
  rw [abs_of_neg h'] at hc
  have hcb:c % b=c+b:=by
   have e1:(c+b)% b=c % b:=by simp
   have e2:(c+b)% b=c+b:=Int.emod_eq_of_lt (by linarith) (by linarith)
   omega
  have hx:(c+b*N)% b=c+b:=by rw [hmod,hcb]
  simp only [Bq,hx]
  split_ifs<;>omega
abbrev M3 (b:ℤ) (hb:0<b):
  ∀ p:List ℤ,(∀ a∈p,2* |a| <b)->M1 b p.length (Hs p b)=p:=by
 intro p
 induction p with
 | nil=>intro _;rfl
 | cons a p ih=>
  intro hlt
  have ha:2* |a| <b:=hlt a (QX ..)
  have hp:∀ x∈p,2* |x| <b:=fun x hx=>hlt x (QW _ hx)
  have hd:Bq b (a+b*Hs p b)=a:=Br b a _ hb ha
  have hq:(a+b*Hs p b-a)/b=Hs p b:=by
   rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ hb.ne']
  simp only [QR,Ht,M5,hd,hq,ih hp]
end Zx
namespace Zx
open MeasureTheory
def Hr:List ℤ->ℝ->ℝ
 | [],_=>0
 | a::p,x=>(a:ℝ)+x*Hr p x
def Hk:List ℤ->List ℤ->List ℤ
 | [],q=>q
 | a::p,[]=>a::p
 | a::p,b::q=>(a+b)::Hk p q
def HM:List ℤ->List ℤ->List ℤ
 | [],_=>[]
 | a::p,q=>Hk (q.map (fun b=>a*b)) (0::HM p q)
@[simp] abbrev HF (x:ℝ):Hr [] x=0:=rfl
@[simp] abbrev HB (a:ℤ) (p:List ℤ) (x:ℝ):
  Hr (a::p) x=(a:ℝ)+x*Hr p x:=rfl
abbrev HG (p q:List ℤ) (x:ℝ):Hr (Hk p q) x=Hr p x+Hr q x:=by
 induction p generalizing q with
 | nil=>simp [Hk]
 | cons a p ih=>
  cases q with
  | nil=>simp [Hk]
  | cons b q=>
   simp only [Hk,HB,ih]
   push_cast
   ring
abbrev HE (a:ℤ) (q:List ℤ) (x:ℝ):
  Hr (q.map (fun b=>a*b)) x=(a:ℝ)*Hr q x:=by
 induction q with
 | nil=>simp
 | cons b q ih=>
  simp only [QT,HB,ih]
  push_cast
  ring
abbrev HH (p q:List ℤ) (x:ℝ):Hr (HM p q) x=Hr p x*Hr q x:=by
 induction p with
 | nil=>simp [HM]
 | cons a p ih=>
  simp only [HM,HG,HE,HB,ih]
  push_cast
  ring
def JM:List (List ℤ)->ℝ->ℝ->ℝ
 | [],_,_=>0
 | p::r,α,t=>Hr p α+t*JM r α t
def IV:List (List ℤ)->List (List ℤ)->List (List ℤ)
 | [],s=>s
 | p::r,[]=>p::r
 | p::r,q::s=>Hk p q::IV r s
def Km (g:List ℤ) (r:List (List ℤ)):List (List ℤ):=r.map (HM g)
@[simp] abbrev JP (α t:ℝ):JM [] α t=0:=rfl
@[simp] abbrev JN (p:List ℤ) (r:List (List ℤ)) (α t:ℝ):
 JM (p::r) α t=Hr p α+t*JM r α t:=rfl
abbrev JR (r s:List (List ℤ)) (α t:ℝ):
  JM (IV r s) α t=JM r α t+JM s α t:=by
 induction r generalizing s with
 | nil=>simp [IV]
 | cons p r ih=>
  cases s with
  | nil=>simp [IV]
  | cons q s=>
   simp only [IV,JN,HG,ih]
   ring
abbrev JS (g:List ℤ) (r:List (List ℤ)) (α t:ℝ):
  JM (Km g r) α t=Hr g α*JM r α t:=by
 induction r with
 | nil=>simp [Km]
 | cons p r ih=>
  simp only [Km,QT,JN,HH] at*
  rw [ih]
  ring
abbrev JT (r:List (List ℤ)) (α t:ℝ):
  JM (([]:List ℤ)::r) α t=t*JM r α t:=by
 simp
def IM (g₀ g₁ g₂:List ℤ) (r:List (List ℤ)):List (List ℤ):=
 IV (Km g₀ r) (IV ([]::Km g₁ r) ([]::[]::Km g₂ r))
def IJ (g₀ g₁ g₂:List ℤ):ℕ->List (List ℤ)
 | 0=>[[1]]
 | k+1=>IM g₀ g₁ g₂ (IJ g₀ g₁ g₂ k)
abbrev JQ (g₀ g₁ g₂:List ℤ) (k:ℕ) (α t:ℝ):
  JM (IJ g₀ g₁ g₂ k) α t=(Hr g₀ α+Hr g₁ α*t+Hr g₂ α*t^2)^k:=by
 induction k with
 | zero=>simp [IJ]
 | succ k ih=>
  simp only [IJ,IM,JR,JS,JT,ih,pow_succ]
  ring
def Ez:List (List ℤ)->ℕ->ℝ->ℝ
 | [],_,_=>0
 | p::r,i,α=>Hr p α/(i+4)+Ez r (i+1) α
abbrev Cf (r:List (List ℤ)) (α:ℝ):Continuous fun t:ℝ=>JM r α t:=by
 induction r with
 | nil=>simpa using RP
 | cons p r ih=>
  simp only [JN]
  exact continuous_const.add (continuous_id.mul ih)
abbrev Ec (r:List (List ℤ)) (i:ℕ) (α:ℝ):
  (∫ t in (0:ℝ)..1,t^(i+3)*JM r α t)=Ez r i α:=by
 induction r generalizing i with
 | nil=>simp [Ez]
 | cons p r ih=>
  have hfun:(fun t:ℝ=>t^(i+3)*JM (p::r) α t)
    =fun t:ℝ=>Hr p α*t^(i+3)+t^(i+1+3)*JM r α t:=by
   funext t
   simp only [JN]
   ring
  have h1:IntervalIntegrable (fun t:ℝ=>Hr p α*t^(i+3)) volume 0 1:=
   (by fun_prop:Continuous fun t:ℝ=>Hr p α*t^(i+3)).intervalIntegrable _ _
  have h2:IntervalIntegrable (fun t:ℝ=>t^(i+1+3)*JM r α t) volume 0 1:=
   ((continuous_pow _).mul (Cf r α)).intervalIntegrable _ _
  rw [hfun,intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
   integral_pow,ih]
  simp only [Ez]
  push_cast
  ring
abbrev El {n k:ℕ} {α D:ℝ} {g₀ g₁ g₂:List ℤ} (hD:D≠0)
  (hQ:∀ t:ℝ,D*Q n α t=Hr g₀ α+Hr g₁ α*t+Hr g₂ α*t^2):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^k)=Ez (IJ g₀ g₁ g₂ k) 0 α/D^k:=by
 have hpow:∀ t:ℝ,t^3*Q n α t^k
   =(t^(0+3)*JM (IJ g₀ g₁ g₂ k) α t)/D^k:=by
  intro t
  rw [JQ,← hQ t,mul_pow]
  field_simp
  ring
 simp only [hpow]
 rw [intervalIntegral.integral_div,Ec]
def DO (n:ℕ):List ℤ:=[6*((n:ℤ)-1),2*((n:ℤ)-1)]
def DQ (n:ℕ):List ℤ:=[-12*((n:ℤ)-1),12-2*((n:ℤ)-1),4]
def DS (n:ℕ):List ℤ:=[6*((n:ℤ)-1),2*((n:ℤ)-1)-12,-4]
@[simp] abbrev DP (n:ℕ):(DO n).length=2:=rfl
@[simp] abbrev DR (n:ℕ):(DQ n).length=3:=rfl
@[simp] abbrev DT (n:ℕ):(DS n).length=3:=rfl
abbrev A6 (n:ℕ) (hn:2<=n) (α t:ℝ) (hα:0<=α):
  (2*M n*(3+α))*Q n α t
   =Hr (DO n) α+Hr (DQ n) α*t+Hr (DS n) α*t^2:=by
 have hM:((n:ℝ)-1)≠0:=by
  have h:=Ad hn
  simp only [M] at h
  linarith
 have h3:(3:ℝ)+α≠0:=(LH hα).ne'
 simp only [DO,DQ,DS,HB,HF,Q,c,A,M]
 push_cast
 field_simp
 ring
abbrev Ej (n k:ℕ) (hn:2<=n) (α:ℝ) (hα:0<=α):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^k)
   =Ez (IJ (DO n) (DQ n) (DS n) k) 0 α/(2*M n*(3+α))^k:=by
 have hM:0<M n:=Ad hn
 have h3:(0:ℝ)<3+α:=LH hα
 exact El (n:=n) (k:=k) (by positivity) (fun t=>A6 n hn α t hα)
end Zx
namespace Zx
def K8 (r:List (List ℤ)) (β:ℤ):List ℤ:=r.map (fun p=>Hs p β)
@[simp] abbrev Kc (β:ℤ):K8 [] β=[]:=rfl
@[simp] abbrev Ka (p:List ℤ) (r:List (List ℤ)) (β:ℤ):
  K8 (p::r) β=Hs p β::K8 r β:=rfl
@[simp] abbrev Kb (r:List (List ℤ)) (β:ℤ):(K8 r β).length=r.length:=by
 simp [K8]
abbrev HD (p:List ℤ) (b:ℤ):Hr p (b:ℝ)=(Hs p b:ℝ):=by
 induction p with
 | nil=>simp [Hr]
 | cons a p ih=>
  simp only [Hr,Ht,ih]
  push_cast
  ring
abbrev JO (r:List (List ℤ)) (β τ:ℤ):
  JM r (β:ℝ) (τ:ℝ)=(Hs (K8 r β) τ:ℝ):=by
 induction r with
 | nil=>simp [JM]
 | cons p r ih=>
  simp only [JN,Ka,Ht,ih,HD]
  push_cast
  ring
abbrev Hy (g₀ g₁ g₂:List ℤ) (k:ℕ) (β τ:ℤ):
  Hs (K8 (IJ g₀ g₁ g₂ k) β) τ
   =(Hs g₀ β+Hs g₁ β*τ+Hs g₂ β*τ^2)^k:=by
 have h:=JQ g₀ g₁ g₂ k (β:ℝ) (τ:ℝ)
 rw [JO,HD,HD,HD] at h
 exact_mod_cast h
abbrev Kd (g₀ g₁ g₂:List ℤ) (k:ℕ) (β τ:ℤ) (hτ:0<τ)
  (hbound:∀ a∈K8 (IJ g₀ g₁ g₂ k) β,2* |a| <τ):
  M1 τ (IJ g₀ g₁ g₂ k).length
    ((Hs g₀ β+Hs g₁ β*τ+Hs g₂ β*τ^2)^k)
   =K8 (IJ g₀ g₁ g₂ k) β:=by
 rw [← Hy,← Kb (IJ g₀ g₁ g₂ k) β]
 exact M3 τ hτ _ hbound
def M7 (L:ℤ):ℕ->List (List ℤ)->List ℤ
 | _,[]=>[]
 | i,p::r=>Hk (p.map (fun c=>(L/((i:ℤ)+4))*c)) (M7 L (i+1) r)
@[simp] abbrev Mf (L:ℤ) (i:ℕ):M7 L i []=[]:=rfl
@[simp] abbrev Mc (L:ℤ) (i:ℕ) (p:List ℤ) (r:List (List ℤ)):
  M7 L i (p::r)
   =Hk (p.map (fun c=>(L/((i:ℤ)+4))*c)) (M7 L (i+1) r):=rfl
abbrev HK (L:ℤ):∀(r:List (List ℤ)) (i:ℕ) (α:ℝ),
  (∀ j,j<r.length->((i:ℤ)+j+4) ∣ L)->
  Hr (M7 L i r) α=(L:ℝ)*Ez r i α:=by
 intro r
 induction r with
 | nil=>intro i α _;simp [Ez]
 | cons p r ih=>
  intro i α hdvd
  have h0:((i:ℤ)+4) ∣ L:=by
   have:=hdvd 0 (by simp)
   simpa using this
  obtain ⟨m,hm⟩:=h0
  have hine:((i:ℤ)+4)≠0:=by positivity
  have hw:L/((i:ℤ)+4)=m:=by rw [hm,Int.mul_ediv_cancel_left _ hine]
  have hcast:((m:ℤ):ℝ)*((i:ℝ)+4)=(L:ℝ):=by
   rw [hm];push_cast;ring
  have hi4:((i:ℝ)+4)≠0:=by positivity
  have hrest:∀ j,j<r.length->(((i+1:ℕ):ℤ)+j+4) ∣ L:=by
   intro j hj
   have:=hdvd (j+1) (by simpa using Nat.succ_lt_succ hj)
   push_cast at this ⊢
   convert this using 2
   ring
  rw [Mc,HG,HE,hw,ih (i+1) α hrest]
  simp only [Ez]
  field_simp
  linear_combination (Hr p α)*hcast
def l1:List ℤ->ℤ
 | []=>0
 | a::p=> |a| +l1 p
@[simp] abbrev ED:l1 []=0:=rfl
@[simp] abbrev EA (a:ℤ) (p:List ℤ):l1 (a::p)= |a| +l1 p:=rfl
abbrev EE (p:List ℤ):0<=l1 p:=by
 induction p with
 | nil=>simp
 | cons a p ih=>have:=abs_nonneg a;simp only [EA];omega
abbrev AS:∀(p:List ℤ) (a:ℤ),a∈p-> |a| <=l1 p:=by
 intro p
 induction p with
 | nil=>intro a ha;cases ha
 | cons c p ih=>
  intro a ha
  rcases QV.1 ha with h | h
  ·
   subst h;have:=EE p;simp only [EA];omega
  ·
   have:=ih a h;have:=abs_nonneg c;simp only [EA];omega
abbrev EF (p q:List ℤ):l1 (Hk p q)<=l1 p+l1 q:=by
 induction p generalizing q with
 | nil=>simp [Hk]
 | cons a p ih=>
  cases q with
  | nil=>simp [Hk]
  | cons b q=>
   have h1:=ih q
   have h2:=abs_add_le a b
   simp only [Hk,EA]
   omega
abbrev EC (c:ℤ) (q:List ℤ):l1 (q.map (fun x=>c*x))= |c| *l1 q:=by
 induction q with
 | nil=>simp
 | cons b q ih=>
  simp only [QT,EA,ih,abs_mul]
  ring
abbrev EG (p q:List ℤ):l1 (HM p q)<=l1 p*l1 q:=by
 induction p with
 | nil=>simp [HM]
 | cons a p ih=>
  have hstep:l1 (Hk (q.map (fun c=>a*c)) (0::HM p q))
    <= |a| *l1 q+l1 (HM p q):=by
   have:=EF (q.map (fun c=>a*c)) (0::HM p q)
   rw [EC] at this
   simpa using this
  have hq:=EE q
  simp only [HM,EA]
  nlinarith [ih,hq,hstep]
def EI:List (List ℤ)->ℤ
 | []=>0
 | p::r=>l1 p+EI r
@[simp] abbrev EK:EI []=0:=rfl
@[simp] abbrev EJ (p:List ℤ) (r:List (List ℤ)):
  EI (p::r)=l1 p+EI r:=rfl
abbrev EL (r:List (List ℤ)):0<=EI r:=by
 induction r with
 | nil=>simp
 | cons p r ih=>have:=EE p;simp only [EJ];omega
abbrev EO (r s:List (List ℤ)):EI (IV r s)<=EI r+EI s:=by
 induction r generalizing s with
 | nil=>simp [IV]
 | cons p r ih=>
  cases s with
  | nil=>simp [IV]
  | cons q s=>
   have h1:=ih s
   have h2:=EF p q
   simp only [IV,EJ]
   omega
abbrev EP (g:List ℤ) (r:List (List ℤ)):
  EI (Km g r)<=l1 g*EI r:=by
 induction r with
 | nil=>simp [Km]
 | cons p r ih=>
  have:=EG g p
  simp only [Km,QT,EJ] at*
  nlinarith [ih,EE g,EL r]
abbrev EN (g₀ g₁ g₂:List ℤ) (r:List (List ℤ)):
  EI (IM g₀ g₁ g₂ r)<=(l1 g₀+l1 g₁+l1 g₂)*EI r:=by
 have h0:=EP g₀ r
 have h1:=EP g₁ r
 have h2:=EP g₂ r
 have e1:=EO (Km g₀ r) (IV ([]::Km g₁ r) ([]::[]::Km g₂ r))
 have e2:=EO ([]::Km g₁ r) ([]::[]::Km g₂ r)
 simp only [IM,EJ,ED] at*
 nlinarith [e1,e2,h0,h1,h2]
abbrev EM (g₀ g₁ g₂:List ℤ) (k:ℕ):
  EI (IJ g₀ g₁ g₂ k)<=(l1 g₀+l1 g₁+l1 g₂)^k:=by
 induction k with
 | zero=>simp [IJ]
 | succ k ih=>
  have hg:0<=l1 g₀+l1 g₁+l1 g₂:=by
   have:=EE g₀;have:=EE g₁;have:=EE g₂;omega
  calc
   EI (IJ g₀ g₁ g₂ (k+1))
    <=(l1 g₀+l1 g₁+l1 g₂)*EI (IJ g₀ g₁ g₂ k):=EN _ _ _ _
   _<=(l1 g₀+l1 g₁+l1 g₂)*(l1 g₀+l1 g₁+l1 g₂)^k:=by
     exact RU ih hg
   _=(l1 g₀+l1 g₁+l1 g₂)^(k+1):=by ring
abbrev Hm (p q:List ℤ):(Hk p q).length=max p.length q.length:=by
 induction p generalizing q with
 | nil=>simp [Hk]
 | cons a p ih=>
  cases q with
  | nil=>simp [Hk]
  | cons c q=>simp [Hk,ih]
abbrev IW (r s:List (List ℤ)):
  (IV r s).length=max r.length s.length:=by
 induction r generalizing s with
 | nil=>simp [IV]
 | cons p r ih=>
  cases s with
  | nil=>simp [IV]
  | cons q s=>simp [IV,ih]
@[simp] abbrev Kn (g:List ℤ) (r:List (List ℤ)):
  (Km g r).length=r.length:=by
 simp [Km]
@[simp] abbrev IL (g₀ g₁ g₂:List ℤ) (k:ℕ):
  (IJ g₀ g₁ g₂ k).length=2*k+1:=by
 induction k with
 | zero=>simp [IJ]
 | succ k ih=>
  simp only [IJ,IM,IW,Kn,QR,ih]
  omega
abbrev AU (b:ℤ) (hb:1<=b):
  ∀ p:List ℤ, |Hs p b| <=l1 p*b^p.length:=by
 intro p
 induction p with
 | nil=>simp
 | cons a p ih=>
  have hb0:(0:ℤ)<b:=by omega
  have hpow:(1:ℤ)<=b^p.length:=one_le_pow₀ hb
  have hl1:=EE p
  have habs:=abs_nonneg a
  calc
   |Hs (a::p) b| = |a+b*Hs p b| :=rfl
   _<= |a| + |b*Hs p b| :=abs_add_le _ _
   _= |a| +b* |Hs p b| :=by rw [abs_mul,abs_of_pos hb0]
   _<= |a| +b*(l1 p*b^p.length):=by nlinarith [ih]
   _<=(|a| +l1 p)*b^(p.length+1):=by
    have hbb:(1:ℤ)<=b*b^p.length:=by nlinarith [hpow,hb0]
    have hkey:=RU hbb habs
    ring_nf
    nlinarith [hkey,hpow,hl1,hb0]
   _=l1 (a::p)*b^(a::p).length:=by simp [EA]
abbrev HA (p:List ℤ) (j:ℕ) (α:ℝ):
  Hr (p++List.replicate j 0) α=Hr p α:=by
 induction p with
 | nil=>
  induction j with
  | zero=>simp [Hr]
  | succ j ih=>simp only [List.replicate_succ,List.nil_append,Hr] at*;simp [ih]
 | cons a p ih=>simp only [List.cons_append,Hr,ih]
abbrev M4 (β:ℤ) (hβ:0<β):
  ∀(m:ℕ) (p:List ℤ),p.length<=m->(∀ a∈p,2* |a| <β)->
   M1 β m (Hs p β)=p++List.replicate (m-p.length) 0:=by
 intro m
 induction m with
 | zero=>
  intro p hlen _
  simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]
 | succ m ih=>
  intro p hlen hb
  cases p with
  | nil=>
   have h0:Bq β 0=0:=by
    have:(0:ℤ)% β=0:=Int.zero_emod β
    simp only [Bq,this]
    split_ifs<;>omega
   simp only [Hw,M5,h0,List.nil_append,List.length_nil,
    Nat.sub_zero,List.replicate_succ]
   have:=ih [] (Nat.zero_le m) (by simp)
   simpa using this
  | cons a p=>
   have ha:2* |a| <β:=hb a (QX ..)
   have hp:∀ x∈p,2* |x| <β:=fun x hx=>hb x (QW _ hx)
   have hd:Bq β (a+β*Hs p β)=a:=Br β a _ hβ ha
   have hq:(a+β*Hs p β-a)/β=Hs p β:=by
    rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ hβ.ne']
   simp only [Ht,M5,hd,hq,QR]
   rw [ih p (by simpa using Nat.le_of_succ_le_succ hlen) hp]
   simp
def M8 (L:ℤ):ℕ->List ℤ->ℤ
 | _,[]=>0
 | i,a::s=>(L/((i:ℤ)+4))*a+M8 L (i+1) s
@[simp] abbrev Ma (L:ℤ) (i:ℕ):M8 L i []=0:=rfl
@[simp] abbrev M9 (L:ℤ) (i:ℕ) (a:ℤ) (s:List ℤ):
  M8 L i (a::s)=(L/((i:ℤ)+4))*a+M8 L (i+1) s:=rfl
abbrev Hx (p q:List ℤ) (b:ℤ):Hs (Hk p q) b=Hs p b+Hs q b:=by
 induction p generalizing q with
 | nil=>simp [Hk]
 | cons a p ih=>
  cases q with
  | nil=>simp [Hk]
  | cons c q=>simp only [Hk,Ht,ih];ring
abbrev Hv (c:ℤ) (q:List ℤ) (b:ℤ):
  Hs (q.map (fun x=>c*x)) b=c*Hs q b:=by
 induction q with
 | nil=>simp
 | cons x q ih=>simp only [QT,Ht,ih];ring
abbrev Hz (L:ℤ):∀(r:List (List ℤ)) (i:ℕ) (β:ℤ),
  Hs (M7 L i r) β=M8 L i (K8 r β):=by
 intro r
 induction r with
 | nil=>intro i β;simp
 | cons p r ih=>
  intro i β
  simp only [Mc,Hx,Hv,Ka,M9,ih]
abbrev Hu (β:ℤ) (hβ:0<β) (p q:List ℤ)
  (hp:∀ a∈p,2* |a| <β) (hq:∀ a∈q,2* |a| <β)
  (hlen:p.length=q.length) (h:Hs p β=Hs q β):p=q:=by
 have h1:=M3 β hβ p hp
 have h2:=M3 β hβ q hq
 rw [← h1,← h2,hlen,h]
abbrev Md (g₀ g₁ g₂:List ℤ) (k:ℕ) (L β τ:ℤ) (Nmom:List ℤ)
  (hβ:0<β) (hτ:0<τ)
  (hbτ:∀ a∈K8 (IJ g₀ g₁ g₂ k) β,2* |a| <τ)
  (hbN:∀ a∈Nmom,2* |a| <β)
  (hbW:∀ a∈M7 L 0 (IJ g₀ g₁ g₂ k),2* |a| <β)
  (hlen:Nmom.length=(M7 L 0 (IJ g₀ g₁ g₂ k)).length)
  (hcheck:M8 L 0 (M1 τ (IJ g₀ g₁ g₂ k).length
   ((Hs g₀ β+Hs g₁ β*τ+Hs g₂ β*τ^2)^k))=Hs Nmom β):
  Nmom=M7 L 0 (IJ g₀ g₁ g₂ k):=by
 rw [Kd g₀ g₁ g₂ k β τ hτ hbτ,← Hz] at hcheck
 exact Hu β hβ _ _ hbN hbW hlen hcheck.symm
abbrev HO (p q:List ℤ):(HM p q).length<=p.length+q.length:=by
 induction p with
 | nil=>simp [HM]
 | cons a p ih=>
  simp only [HM,Hm,QS,QR]
  omega
abbrev Ft {m:ℕ}:∀(r s:List (List ℤ)),
  (∀ p∈r,p.length<=m)->(∀ q∈s,q.length<=m)->
  ∀ x∈IV r s,x.length<=m:=by
 intro r
 induction r with
 | nil=>intro s _ hs x hx;exact hs x (by simpa [IV] using hx)
 | cons p r ih=>
  intro s hr hs x hx
  cases s with
  | nil=>exact hr x (by simpa [IV] using hx)
  | cons q s=>
   rcases QV.1 (by simpa [IV] using hx) with h | h
   ·
    subst h
    have:=hr p (QX ..)
    have:=hs q (QX ..)
    rw [Hm]
    omega
   ·
    exact ih s (fun y hy=>hr y (QW _ hy))
     (fun y hy=>hs y (QW _ hy)) x h
abbrev Fu {m:ℕ} (g:List ℤ) (r:List (List ℤ))
  (hr:∀ p∈r,p.length<=m):∀ x∈Km g r,x.length<=g.length+m:=by
 intro x hx
 simp only [Km,List.mem_map] at hx
 obtain ⟨p,hp,rfl⟩:=hx
 have:=HO g p
 have:=hr p hp
 omega
abbrev IK (g₀ g₁ g₂:List ℤ) (G:ℕ)
  (h0:g₀.length<=G) (h1:g₁.length<=G) (h2:g₂.length<=G):
  ∀(k:ℕ),∀ p∈IJ g₀ g₁ g₂ k,p.length<=1+G*k:=by
 intro k
 induction k with
 | zero=>
  intro p hp
  simp only [IJ,List.mem_singleton] at hp
  subst hp
  simp
 | succ k ih=>
  intro p hp
  have hGk:G*(k+1)=G*k+G:=by ring
  have hb:∀ q∈IJ g₀ g₁ g₂ k,q.length<=1+G*k:=ih
  have e0:∀ x∈Km g₀ (IJ g₀ g₁ g₂ k),x.length<=1+G*(k+1):=by
   intro x hx;have:=Fu g₀ _ hb x hx;omega
  have e1:∀ x∈([]:List ℤ)::Km g₁ (IJ g₀ g₁ g₂ k),
    x.length<=1+G*(k+1):=by
   intro x hx
   rcases QV.1 hx with h | h
   ·
    subst h;simp
   ·
    have:=Fu g₁ _ hb x h;omega
  have e2:∀ x∈([]:List ℤ)::([]:List ℤ)::Km g₂ (IJ g₀ g₁ g₂ k),
    x.length<=1+G*(k+1):=by
   intro x hx
   rcases QV.1 hx with h | h
   ·
    subst h;simp
   rcases QV.1 h with h' | h'
   ·
    subst h';simp
   ·
    have:=Fu g₂ _ hb x h';omega
  exact Ft _ _ e0 (Ft _ _ e1 e2) p hp
abbrev EB:∀(r:List (List ℤ)) (p:List ℤ),p∈r->l1 p<=EI r:=by
 intro r
 induction r with
 | nil=>intro p hp;cases hp
 | cons q r ih=>
  intro p hp
  rcases QV.1 hp with h | h
  ·
   subst h;have:=EL r;simp only [EJ];omega
  ·
   have:=ih p h;have:=EE q;simp only [EJ];omega
abbrev Me {m:ℕ} (L:ℤ):∀(r:List (List ℤ)) (i:ℕ),
  (∀ p∈r,p.length<=m)->(M7 L i r).length<=m:=by
 intro r
 induction r with
 | nil=>intro i _;simp
 | cons p r ih=>
  intro i hr
  have hp:=hr p (QX ..)
  have:=ih (i+1) (fun q hq=>hr q (QW _ hq))
  simp only [Mc,Hm,QS]
  omega
abbrev EH (L:ℤ) (hL:0<=L):∀(r:List (List ℤ)) (i:ℕ),
  l1 (M7 L i r)<=L*EI r:=by
 intro r
 induction r with
 | nil=>intro i;simp
 | cons p r ih=>
  intro i
  have hd:(0:ℤ)<(i:ℤ)+4:=by positivity
  have hw0:0<=L/((i:ℤ)+4):=Int.ediv_nonneg hL hd.le
  have hw1:L/((i:ℤ)+4)<=L:=Int.ediv_le_self _ hL
  have h1:=EF (p.map (fun c=>(L/((i:ℤ)+4))*c)) (M7 L (i+1) r)
  rw [EC,abs_of_nonneg hw0] at h1
  have h2:=ih (i+1)
  have hp:=EE p
  have hr:=EL r
  simp only [Mc,EJ]
  nlinarith [h1,h2,hw0,hw1,hp,hr]
abbrev K9 (g₀ g₁ g₂:List ℤ) (k G:ℕ) (β τ:ℤ) (hβ:1<=β)
  (h0:g₀.length<=G) (h1:g₁.length<=G) (h2:g₂.length<=G)
  (hτ:2*((l1 g₀+l1 g₁+l1 g₂)^k*β^(1+G*k))<τ):
  ∀ a∈K8 (IJ g₀ g₁ g₂ k) β,2* |a| <τ:=by
 intro a ha
 simp only [K8,List.mem_map] at ha
 obtain ⟨p,hp,rfl⟩:=ha
 have hlen:p.length<=1+G*k:=IK g₀ g₁ g₂ G h0 h1 h2 k p hp
 have hl1p:l1 p<=(l1 g₀+l1 g₁+l1 g₂)^k:=
  RS (EB _ p hp) (EM g₀ g₁ g₂ k)
 have hpow:β^p.length<=β^(1+G*k):=pow_le_pow_right₀ hβ hlen
 have hbpos:(0:ℤ)<β^p.length:=by positivity
 have habs:=AU β hβ p
 have hl1nn:=EE p
 have: |Hs p β| <=(l1 g₀+l1 g₁+l1 g₂)^k*β^(1+G*k):=by
  calc
   |Hs p β| <=l1 p*β^p.length:=habs
   _<=(l1 g₀+l1 g₁+l1 g₂)^k*β^(1+G*k):=by
    apply mul_le_mul hl1p hpow hbpos.le
    exact RS hl1nn hl1p
 omega
abbrev Mb (g₀ g₁ g₂:List ℤ) (k:ℕ) (L β:ℤ) (hL:0<=L)
  (hβ:2*(L*(l1 g₀+l1 g₁+l1 g₂)^k)<β):
  ∀ a∈M7 L 0 (IJ g₀ g₁ g₂ k),2* |a| <β:=by
 intro a ha
 have h1: |a| <=l1 (M7 L 0 (IJ g₀ g₁ g₂ k)):=AS _ a ha
 have h2:=EH L hL (IJ g₀ g₁ g₂ k) 0
 have h3:L*EI (IJ g₀ g₁ g₂ k)<=L*(l1 g₀+l1 g₁+l1 g₂)^k:=
  RU (EM g₀ g₁ g₂ k) hL
 omega
abbrev HL (g₀ g₁ g₂:List ℤ) (k m:ℕ) (L β τ:ℤ) (Nmom:List ℤ)
  (hβ:0<β) (hτ:0<τ)
  (hbτ:∀ a∈K8 (IJ g₀ g₁ g₂ k) β,2* |a| <τ)
  (hbN:∀ a∈Nmom,2* |a| <β)
  (hbW:∀ a∈M7 L 0 (IJ g₀ g₁ g₂ k),2* |a| <β)
  (hlenN:Nmom.length<=m)
  (hlenW:(M7 L 0 (IJ g₀ g₁ g₂ k)).length<=m)
  (hcheck:M8 L 0 (M1 τ (IJ g₀ g₁ g₂ k).length
   ((Hs g₀ β+Hs g₁ β*τ+Hs g₂ β*τ^2)^k))=Hs Nmom β)
  (α:ℝ):
  Hr Nmom α=Hr (M7 L 0 (IJ g₀ g₁ g₂ k)) α:=by
 rw [Kd g₀ g₁ g₂ k β τ hτ hbτ,← Hz] at hcheck
 have hN:=M4 β hβ m Nmom hlenN hbN
 have hW:=M4 β hβ m _ hlenW hbW
 rw [hcheck,hN] at hW
 have:=congrArg (fun l=>Hr l α) hW
 simpa [HA] using this
abbrev Ek (n k:ℕ) (hn:2<=n) (α:ℝ) (hα:0<=α)
  (L:ℤ) (hL:0<L) (Nmom:List ℤ)
  (hdvd:∀ j,j<2*k+1->((0:ℕ)+j+4:ℤ) ∣ L)
  (hNmom:Hr Nmom α=Hr (M7 L 0 (IJ (DO n) (DQ n) (DS n) k)) α):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^k)
   =Hr Nmom α/((L:ℝ)*(2*M n*(3+α))^k):=by
 have hM:0<M n:=Ad hn
 have h3:(0:ℝ)<3+α:=LH hα
 have hD:(0:ℝ)<2*M n*(3+α):=by positivity
 have hLR:(0:ℝ)<(L:ℝ):=by exact_mod_cast hL
 have hdvd':∀ j,j<(IJ (DO n) (DQ n) (DS n) k).length->
   ((0:ℕ)+j+4:ℤ) ∣ L:=by
  intro j hj
  rw [IL] at hj
  exact hdvd j hj
 have hw:=HK L (IJ (DO n) (DQ n) (DS n) k) 0 α hdvd'
 rw [Ej n k hn α hα,hNmom,hw]
 field_simp
abbrev AT:∀(r:List (List ℤ)) (p:List ℤ),p∈r->∀ a∈p, |a| <=EI r:=by
 intro r
 induction r with
 | nil=>intro p hp;cases hp
 | cons q r ih=>
  intro p hp a ha
  rcases QV.1 hp with h | h
  ·
   subst h
   have:=AS p a ha
   have:=EL r
   simp only [EJ]
   omega
  ·
   have:=ih p h a ha
   have:=EE q
   simp only [EJ]
   omega
end Zx
namespace D5Bernstein
def Hr:List ℤ->ℝ->ℝ
 | [],_=>0
 | c::q,x=>(c:ℝ)+x*Hr q x
def Bz:List ℤ->ℝ->ℝ->ℝ
 | [],_,_=>0
 | c::q,x,y=>(c:ℝ)*y^q.length+x*Bz q x y
def K7 (B:ℤ):ℕ->List ℤ
 | 0=>[1]
 | n+1=>List.zipWith (·+·) (K7 B n++[0]) (0::(K7 B n).map (B*·))
def C1 (A B:ℤ):List ℤ->List ℤ
 | []=>[]
 | c::q=>List.zipWith (·+·) ((K7 B q.length).map (c*·))
  (0::(C1 A B q).map (A*·))
abbrev BE (p:List ℤ) (c:ℤ) (x y:ℝ):
  Bz (p.map (c*·)) x y=(c:ℝ)*Bz p x y:=by
 induction p with
 | nil=>simp [Bz]
 | cons a q ih=>simp only [QT,Bz,QS,Int.cast_mul,ih];ring
abbrev BF (p q:List ℤ) (h:p.length=q.length) (x y:ℝ):
  Bz (List.zipWith (·+·) p q) x y=Bz p x y+Bz q x y:=by
 induction p generalizing q with
 | nil=>cases q<;>simp_all [Bz]
 | cons a p ih=>
  cases q with
  | nil=>simp at h
  | cons b q=>
   have ht:p.length=q.length:=by simpa only [QR,Nat.add_right_cancel_iff] using h
   simp only [List.zipWith_cons_cons,Bz,List.length_zipWith,ht,min_self,Int.cast_add,
    ih q ht]
   ring
abbrev BA (p:List ℤ) (x y:ℝ):Bz (p++[0]) x y=y*Bz p x y:=by
 induction p with
 | nil=>simp [Bz]
 | cons c q ih=>
  simp only [List.cons_append,Bz,List.length_append,List.length_singleton,ih,pow_succ]
  ring
abbrev Ke (B:ℤ) (n:ℕ):(K7 B n).length=n+1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [K7,List.length_zipWith,ih]
abbrev Kf (B:ℤ) (n:ℕ) (x y:ℝ):
  Bz (K7 B n) x y=(y+(B:ℝ)*x)^n:=by
 induction n with
 | zero=>simp [K7,Bz]
 | succ n ih=>
  rw [K7,BF]
  ·
   rw [BA,Bz,BE,ih]
   simp only [Int.cast_zero,zero_mul,zero_add,pow_succ]
   ring
  ·
   simp [List.length_append,QR,QS]
abbrev C2 (A B:ℤ) (p:List ℤ):
  (C1 A B p).length=p.length:=by
 induction p with
 | nil=>rfl
 | cons c q ih=>simp [C1,List.length_zipWith,Ke,ih]
abbrev C3 (A B:ℤ) (p:List ℤ) (x:ℝ):
  Bz (C1 A B p) x ((A:ℝ)-(B:ℝ)*x)=
   (A:ℝ)^(p.length-1)*Hr p x:=by
 induction p with
 | nil=>simp [C1,Bz,Hr]
 | cons c q ih=>
  cases q with
  | nil=>simp [C1,K7,Bz,Hr]
  | cons d q=>
   rw [C1,BF]
   ·
    rw [BE,Kf,Bz,BE,ih]
    simp only [Int.cast_zero,zero_mul,zero_add,QR,Ri,
     Hr,pow_succ]
    have heq:((A:ℝ)-(B:ℝ)*x)+(B:ℝ)*x=(A:ℝ):=by ring
    rw [heq]
    ring
   ·
    simp only [QS,Ke,QR,C2]
abbrev BC (p:List ℤ) (x y:ℝ) (hx:0<=x) (hy:0<=y)
  (hc:∀ c∈p,0<=c):0<=Bz p x y:=by
 induction p with
 | nil=>simp [Bz]
 | cons c q ih=>
  have hcr:(0:ℝ)<=c:=by exact_mod_cast hc c (by simp)
  have hq:∀ c∈q,0<=c:=fun c h=>hc c (by simp [h])
  exact add_nonneg (RW hcr (S4 hy _)) (RW hx (ih hq))
abbrev BD:∀ p:List ℤ,p≠[]->∀ x y:ℝ,
  0<=x->0<=y->0<x+y->(∀ c∈p,0<c)->0<Bz p x y:=by
 intro p
 induction p with
 | nil=>intro h;exact (h rfl).elim
 | cons c q ih=>
  intro hp x y hx hy hxy hc
  have hcr:(0:ℝ)<c:=by exact_mod_cast hc c (by simp)
  have hq:∀ c∈q,0<c:=fun c h=>hc c (by simp [h])
  by_cases hqn:q=[]
  ·
   simp [hqn,Bz,hcr]
  ·
   by_cases hyp:0<y
   ·
    have hfirst:0<(c:ℝ)*y^q.length:=RX hcr (pow_pos hyp _)
    have htail:=BC q x y hx hy (fun c h=>(hq c h).le)
    change 0<(c:ℝ)*y^q.length+x*Bz q x y
    exact add_pos_of_pos_of_nonneg hfirst (RW hx htail)
   ·
    have hyz:y=0:=by linarith
    have hxp:0<x:=by linarith
    have htail:=ih hqn x y hx hy hxy hq
    have hfirst:0<=(c:ℝ)*y^q.length:=RW hcr.le (S4 hy _)
    change 0<(c:ℝ)*y^q.length+x*Bz q x y
    exact add_pos_of_nonneg_of_pos hfirst (RX hxp htail)
abbrev Ij (A B:ℤ) (p:List ℤ) (hp:p≠[])
  (hA:0<A) (hc:∀ c∈C1 A B p,0<c)
  (x:ℝ) (hx:0<=x) (hy:0<=(A:ℝ)-(B:ℝ)*x):0<Hr p x:=by
 have hAr:(0:ℝ)<A:=by exact_mod_cast hA
 have hne:C1 A B p≠[]:=by
  intro hn
  have hh:=C2 A B p
  rw [hn,List.length_nil] at hh
  cases p<;>simp_all
 have hsum:0<x+((A:ℝ)-(B:ℝ)*x):=by
  by_cases hx0:x=0
  ·
   simpa only [hx0,mul_zero,sub_zero,zero_add] using hAr
  ·
   have hxp:0<x:=RT hx (Ne.symm hx0)
   linarith
 have hh:=BD (C1 A B p) hne x ((A:ℝ)-(B:ℝ)*x) hx hy hsum hc
 rw [C3] at hh
 exact (mul_pos_iff_of_pos_left (pow_pos hAr _)).mp hh
abbrev CG (x:ℝ) (hx:0<=x) (hx1:x<=5/2):
  0<1575-900*x+2345*x^2-342*x^3-24*x^4:=by
 have h:=Ij 5 2 [1575,-900,2345,-342,-24]
  (by decide+kernel) (by norm_num) (by decide+kernel) x hx (by norm_num;linarith)
 convert h using 1<;>simp only [Hr,Int.cast_ofNat,Int.cast_neg]<;>ring
end D5Bernstein
namespace Z2
open Zx MeasureTheory
def DZ (n:ℕ):ℤ:=l1 (DO n)+l1 (DQ n)+l1 (DS n)
def Bs (n k:ℕ) (L:ℤ):ℤ:=2*(L*DZ n^k)+1
def LF (n k:ℕ) (L:ℤ):ℤ:=
 2*(DZ n^k*Bs n k L^(1+3*k))+1
def Hj (n k:ℕ) (L:ℤ):ℤ:=
 M8 L 0 (M1 (LF n k L) (2*k+1)
  ((Hs (DO n) (Bs n k L)+Hs (DQ n) (Bs n k L)*LF n k L+
   Hs (DS n) (Bs n k L)*LF n k L^2)^k))
def Fx (n k:ℕ) (L:ℤ):List ℤ:=
 M1 (Bs n k L) (2*k+1) (Hj n k L)
def Im (p:List ℤ):ℕ->List ℤ
 | 0=>[1]
 | k+1=>HM p (Im p k)
def H3 (n0 n1 k:ℕ) (L:ℤ):List ℤ:=
 let m0:ℤ:=(n0:ℤ)-1
 let m1:ℤ:=(n1:ℤ)-1
 Hk
  ((HM (Im [3,1] k) [27*m0-21,10*m0-6]).map
   (fun c=>(m1*L*(2*m0)^k)*c))
  ((HM (Im [m1,-2] 2) (Fx n0 k L)).map
   (fun c=>(-3*m0*(n1:ℤ)*((n1:ℤ)-2))*c))
abbrev M2 (b:ℤ) (m:ℕ) (x:ℤ):(M1 b m x).length=m:=by
 induction m generalizing x with
 | zero=>rfl
 | succ m ih=>simp only [M5,QR,ih]
abbrev E0 (n:ℕ):0<=DZ n:=by
 exact add_nonneg (add_nonneg (EE _) (EE _)) (EE _)
abbrev Bw (n k:ℕ) (L:ℤ) (hL:0<=L):1<=Bs n k L:=by
 have hh:=RW hL (S4 (E0 n) k)
 dsimp [Bs]
 omega
abbrev LG (n k:ℕ) (L:ℤ) (hL:0<=L):0<LF n k L:=by
 have hb:=Bw n k L hL
 have hh:=RW (S4 (E0 n) k)
  (S4 (show 0<=Bs n k L by omega) (1+3*k))
 dsimp [LF]
 omega
abbrev Fz (n k:ℕ) (L:ℤ) (hL:0<=L)
  (hDigits:∀ c∈Fx n k L,2* |c| <Bs n k L)
  (hCheck:Hs (Fx n k L) (Bs n k L)=Hj n k L)
  (a:ℝ):
  Hr (Fx n k L) a=Hr (M7 L 0 (IJ (DO n) (DQ n) (DS n) k)) a:=by
 have hb:=Bw n k L hL
 refine HL (DO n) (DQ n) (DS n) k (1+3*k)
  L (Bs n k L) (LF n k L) (Fx n k L) (by omega) (LG n k L hL)
  ?_ hDigits ?_ ?_ ?_ ?_ a
 ·
  apply K9 (DO n) (DQ n) (DS n) k 3 (Bs n k L) (LF n k L)
   hb (by simp) (by simp) (by simp)
  change 2*(DZ n^k*Bs n k L^(1+3*k))<
   2*(DZ n^k*Bs n k L^(1+3*k))+1
  omega
 ·
  apply Mb (DO n) (DQ n) (DS n) k L (Bs n k L) hL
  change 2*(L*DZ n^k)<2*(L*DZ n^k)+1
  omega
 ·
  simp only [Fx,M2]
  omega
 ·
  exact Me L _ 0
   (IK (DO n) (DQ n) (DS n) 3 (by simp) (by simp) (by simp) k)
 ·
  simpa only [IL,Hj] using hCheck.symm
abbrev Fy (n k:ℕ) (hn:2<=n) (a:ℝ) (ha:0<=a)
  (L:ℤ) (hL:0<L)
  (hDvd:∀ j,j<2*k+1->((j:ℤ)+4) ∣ L)
  (hDigits:∀ c∈Fx n k L,2* |c| <Bs n k L)
  (hCheck:Hs (Fx n k L) (Bs n k L)=Hj n k L):
  (∫ t:ℝ in (0:ℝ)..1,t^3*Q n a t^k)=
   Hr (Fx n k L) a/((L:ℝ)*(2*M n*(3+a))^k):=by
 apply Ek n k hn a ha L hL (Fx n k L)
 ·
  intro j hj
  simpa using hDvd j hj
 ·
  exact Fz n k L hL.le hDigits hCheck a
abbrev HI (p:List ℤ) (k:ℕ) (a:ℝ):Hr (Im p k) a=Hr p a^k:=by
 induction k with
 | zero=>simp [Im,Hr]
 | succ k ih=>rw [Im,HH,ih,pow_succ];ring
abbrev HJ (u v:ℤ) (a:ℝ):Hr [u,v] a=(u:ℝ)+(v:ℝ)*a:=by
 simp [Hr]
 ring
abbrev H4 (n0 n1 k:ℕ) (L:ℤ) (a:ℝ):
  Hr (H3 n0 n1 k L) a=
   M n1*(L:ℝ)*(2*M n0)^k*(3+a)^k*
    ((27*M n0-21)+(10*M n0-6)*a)-
   3*M n0*(n1:ℝ)*((n1:ℝ)-2)*(M n1-2*a)^2*
    Hr (Fx n0 k L) a:=by
 simp only [H3,HG,HE,HH,HI,HJ]
 simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,
  Int.cast_neg,M]
 ring
abbrev Kq (m0 m1 N L a v:ℝ) (k:ℕ)
  (h0:m0≠0) (h1:m1≠0) (hL:L≠0) (h3:3+a≠0):
  1/6+1/(4*(3+a))+1/(2*m0)+1/(4*m0*(3+a))+
   (1-2*a/m1)^2*N*m1*(N-2)/(4*(3+a))*
    (v/(L*(2*m0*(3+a))^k))=
   1-(m1*L*(2*m0)^k*(3+a)^k*
     ((27*m0-21)+(10*m0-6)*a)-
    3*m0*N*(N-2)*(m1-2*a)^2*v)/
    (12*m0*L*(2*m0)^k*m1*(3+a)^(k+1)):=by
 simp only [mul_pow,pow_succ]
 field_simp [h0,h1,hL,h3]
 <;>ring
abbrev Bp (n0 n n1 k:ℕ) (h0:5<=n0)
  (h1:n0<=n) (h2:n<=n1) (a:ℝ) (ha:0<=a)
  (hk:((n0:ℝ)-4)/2=(k:ℝ))
  (hc:0<=c n0 a) (hFeas:c n a^2<=A n a)
  (L:ℤ) (hL:0<L)
  (hDvd:∀ j,j<2*k+1->((j:ℤ)+4) ∣ L)
  (hDigits:∀ c∈Fx n0 k L,2* |c| <Bs n0 k L)
  (hCheck:Hs (Fx n0 k L) (Bs n0 k L)=Hj n0 k L)
  (hNum:0<Hr (H3 n0 n1 k L) a):R n a<1:=by
 have hm0:0<M n0:=Ad (by omega)
 have hm1:0<M n1:=Ad (by omega)
 have h3:0<3+a:=LH ha
 have hLR:(0:ℝ)<L:=by exact_mod_cast hL
 have hb:=AD h0 h1 h2 ha hc hFeas
 rw [hk] at hb
 simp only [RG] at hb
 rw [Fy n0 k (by omega) a ha L hL hDvd hDigits hCheck] at hb
 have hid:=Kq (M n0) (M n1) (n1:ℝ) (L:ℝ) a
  (Hr (Fx n0 k L) a) k (RY hm0) (RY hm1) (RY hLR) (RY h3)
 rw [← H4] at hid
 change 1/6+1/(4*(3+a))+1/(2*M n0)+1/(4*M n0*(3+a))+
   A n1 a^2*n1*M n1*((n1:ℝ)-2)/(4*(3+a))*
    (Hr (Fx n0 k L) a/((L:ℝ)*(2*M n0*(3+a))^k))=_ at hid
 rw [hid] at hb
 have hd:0<12*M n0*(L:ℝ)*(2*M n0)^k*M n1*(3+a)^(k+1):=by
  positivity
 have hp:=RQ hNum hd
 linarith only [hb,hp]
abbrev HC (p:List ℤ) (a:ℝ):Hr p a=D5Bernstein.Hr p a:=by
 induction p with
 | nil=>rfl
 | cons c q ih=>simp only [Hr,D5Bernstein.Hr,ih]
abbrev Ii (n0 n1 k:ℕ) (L AA BB:ℤ)
  (hAA:0<AA) (hNonempty:H3 n0 n1 k L≠[])
  (hCert:∀ c∈D5Bernstein.C1 AA BB (H3 n0 n1 k L),0<c)
  (a:ℝ) (ha:0<=a) (hRange:0<=(AA:ℝ)-(BB:ℝ)*a):
  0<Hr (H3 n0 n1 k L) a:=by
 rw [HC]
 exact D5Bernstein.Ij AA BB _ hNonempty hAA hCert a ha hRange
end Z2
namespace Z2
open Zx
def A5 (n0 n1 k:ℕ) (L AA BB:ℤ):Prop:=
 5<=n0∧n0<=n1∧n0=2*k+4∧
 0<L∧0<AA∧0<BB∧
 (AA=17*BB∨2*AA=BB*((n1:ℤ)-1))∧
 0<=6*((n0:ℤ)-1)*BB^2+(((n0:ℤ)-1)-6)*AA*BB-2*AA^2∧
 (∀ j:ℕ,j<2*k+1->((j:ℤ)+4) ∣ L)∧
 (∀ c∈Fx n0 k L,2* |c| <Bs n0 k L)∧
 Hs (Fx n0 k L) (Bs n0 k L)=Hj n0 k L∧
 H3 n0 n1 k L≠[]∧
 (∀ c∈D5Bernstein.C1 AA BB (H3 n0 n1 k L),0<c)
abbrev IQ (m AA BB a:ℝ)
  (hm:0<=m) (hA:0<AA) (hB:0<BB) (ha:0<=a)
  (hRange:0<=AA-BB*a)
  (hEndpoint:0<=6*m*BB^2+(m-6)*AA*BB-2*AA^2):
  0<=6*m+(m-6)*a-2*a^2:=by
 have h0:0<=6*m*BB^2*(AA-BB*a):=by positivity
 have h1:0<=BB*a*(6*m*BB^2+(m-6)*AA*BB-2*AA^2):=
  RW (RW hB.le ha) hEndpoint
 have h2:0<=2*AA*BB*a*(AA-BB*a):=by positivity
 have hh:=add_nonneg (add_nonneg h0 h1) h2
 have hid:6*m*BB^2*(AA-BB*a)+
   BB*a*(6*m*BB^2+(m-6)*AA*BB-2*AA^2)+
   2*AA*BB*a*(AA-BB*a)=
   AA*BB^2*(6*m+(m-6)*a-2*a^2):=by ring
 rw [hid] at hh
 exact (mul_nonneg_iff_of_pos_left (RX hA (sq_pos_of_pos hB))).mp hh
abbrev BO (n:ℕ) (hn:2<=n) (a:ℝ) (ha:0<=a):
  c n a=(6*M n+(M n-6)*a-2*a^2)/(2*M n*(3+a)):=by
 have hM:M n≠0:=RY (Ad hn)
 have h3:3+a≠0:=RY (LH ha)
 rw [Zx.c]
 field_simp [hM,h3]
 <;>ring
abbrev Ja (n n1:ℕ) (hn:2<=n) (hn1:n<=n1)
  (AA BB:ℤ) (hB:0<BB)
  (hChoice:AA=17*BB∨2*AA=BB*((n1:ℤ)-1))
  (a:ℝ) (ha17:a<=17) (hFeas:c n a^2<=A n a):
  0<=(AA:ℝ)-(BB:ℝ)*a:=by
 have hBr:(0:ℝ)<BB:=by exact_mod_cast hB
 rcases hChoice with hA | hA
 ·
  have hAr:(AA:ℝ)=17*(BB:ℝ):=by exact_mod_cast hA
  have hh:=RU ha17 hBr.le
  nlinarith only [hAr,hh]
 ·
  have hAr:2*(AA:ℝ)=(BB:ℝ)*((n1:ℝ)-1):=by exact_mod_cast hA
  have hHalf:=Bd (n:=n) hn hFeas
  have hMM:=Ac hn1
  have hHalf1:a<=M n1/2:=by linarith only [hHalf,hMM]
  have hh:=RU hHalf1 hBr.le
  dsimp only [M] at hh
  nlinarith only [hAr,hh]
abbrev Bo (n0 n n1 k:ℕ) (L AA BB:ℤ)
  (hCert:A5 n0 n1 k L AA BB)
  (h1:n0<=n) (h2:n<=n1) (a:ℝ) (ha:0<=a) (ha17:a<=17)
  (hFeas:c n a^2<=A n a):R n a<1:=by
 rcases hCert with ⟨h0,hn01,hk,hL,hAA,hBB,hChoice,hEndpoint,
  hDvd,hDigits,hCheck,hNonempty,hBernstein⟩
 have hRange:=Ja n n1 (by omega) h2 AA BB hBB hChoice a ha17 hFeas
 have hAAr:(0:ℝ)<AA:=by exact_mod_cast hAA
 have hBBr:(0:ℝ)<BB:=by exact_mod_cast hBB
 have hEndpointR:0<=6*((n0:ℝ)-1)*(BB:ℝ)^2+
   (((n0:ℝ)-1)-6)*(AA:ℝ)*(BB:ℝ)-2*(AA:ℝ)^2:=by
  exact_mod_cast hEndpoint
 have hPoly:=IQ (M n0) (AA:ℝ) (BB:ℝ) a
  (Ad (by omega)).le hAAr hBBr ha hRange hEndpointR
 have hc:0<=c n0 a:=by
  rw [BO n0 (by omega) a ha]
  exact div_nonneg hPoly (by have hM:=Ad (show 2<=n0 by omega);positivity)
 have hkR:((n0:ℝ)-4)/2=(k:ℝ):=by
  have hh:(n0:ℝ)=2*(k:ℝ)+4:=by exact_mod_cast hk
  linarith only [hh]
 exact Bp n0 n n1 k h0 h1 h2 a ha hkR hc hFeas L hL
  hDvd hDigits hCheck (Ii n0 n1 k L AA BB
   hAA hNonempty hBernstein a ha hRange)
end Z2
namespace Zx.B6_6
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 6 6 1 60 5 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:6<=n) (h1:n<=6) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 6 n 6 1 60 5 2
  CB h0 h1 α hα hα' hfeas
end Zx.B6_6
namespace Zx.B8_9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 8 9 2 840 4 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:8<=n) (h1:n<=9) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 8 n 9 2 840 4 1
  CB h0 h1 α hα hα' hfeas
end Zx.B8_9
namespace Zx.B10_11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 10 11 3 2520 5 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:10<=n) (h1:n<=11) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 10 n 11 3 2520 5 1
  CB h0 h1 α hα hα' hfeas
end Zx.B10_11
namespace Zx.B12_13
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 12 13 4 27720 6 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:12<=n) (h1:n<=13) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 12 n 13 4 27720 6 1
  CB h0 h1 α hα hα' hfeas
end Zx.B12_13
namespace Zx.B14_15
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 14 15 5 360360 7 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:14<=n) (h1:n<=15) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 14 n 15 5 360360 7 1
  CB h0 h1 α hα hα' hfeas
end Zx.B14_15
namespace Zx.B16_18
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 16 18 6 720720 17 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:16<=n) (h1:n<=18) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 16 n 18 6 720720 17 2
  CB h0 h1 α hα hα' hfeas
end Zx.B16_18
namespace Zx.B18_20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 18 20 7 12252240 19 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:18<=n) (h1:n<=20) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 18 n 20 7 12252240 19 2
  CB h0 h1 α hα hα' hfeas
end Zx.B18_20
namespace Zx.B20_22
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 20 22 8 232792560 21 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:20<=n) (h1:n<=22) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 20 n 22 8 232792560 21 2
  CB h0 h1 α hα hα' hfeas
end Zx.B20_22
namespace Zx.B22_24
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 22 24 9 232792560 23 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:22<=n) (h1:n<=24) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 22 n 24 9 232792560 23 2
  CB h0 h1 α hα hα' hfeas
end Zx.B22_24
namespace Zx.B24_26
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 24 26 10 5354228880 25 2:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:24<=n) (h1:n<=26) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 24 n 26 10 5354228880 25 2
  CB h0 h1 α hα hα' hfeas
end Zx.B24_26
namespace Zx.B26_27
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 26 27 11 26771144400 13 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:26<=n) (h1:n<=27) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 26 n 27 11 26771144400 13 1
  CB h0 h1 α hα hα' hfeas
end Zx.B26_27
namespace Zx.B28_29
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 28 29 12 80313433200 14 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:28<=n) (h1:n<=29) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 28 n 29 12 80313433200 14 1
  CB h0 h1 α hα hα' hfeas
end Zx.B28_29
namespace Zx.B30_31
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 30 31 13 2329089562800 15 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:30<=n) (h1:n<=31) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 30 n 31 13 2329089562800 15 1
  CB h0 h1 α hα hα' hfeas
end Zx.B30_31
namespace Zx.B32_33
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 32 33 14 144403552893600 16 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:32<=n) (h1:n<=33) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 32 n 33 14 144403552893600 16 1
  CB h0 h1 α hα hα' hfeas
end Zx.B32_33
namespace Zx.B34_35
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 34 35 15 144403552893600 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:34<=n) (h1:n<=35) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 34 n 35 15 144403552893600 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B34_35
namespace Zx.B36_37
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 36 37 16 144403552893600 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:36<=n) (h1:n<=37) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 36 n 37 16 144403552893600 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B36_37
namespace Zx.B38_39
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 38 39 17 5342931457063200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:38<=n) (h1:n<=39) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 38 n 39 17 5342931457063200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B38_39
namespace Zx.B40_41
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 40 41 18 5342931457063200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:40<=n) (h1:n<=41) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 40 n 41 18 5342931457063200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B40_41
namespace Zx.B42_43
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 42 43 19 219060189739591200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:42<=n) (h1:n<=43) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 42 n 43 19 219060189739591200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B42_43
namespace Zx.B44_45
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 44 45 20 9419588158802421600 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:44<=n) (h1:n<=45) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 44 n 45 20 9419588158802421600 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B44_45
namespace Zx.B46_47
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 46 47 21 9419588158802421600 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:46<=n) (h1:n<=47) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 46 n 47 21 9419588158802421600 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B46_47
namespace Zx.B48_49
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 48 49 22 442720643463713815200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:48<=n) (h1:n<=49) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 48 n 49 22 442720643463713815200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B48_49
namespace Zx.B50_51
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 50 51 23 3099044504245996706400 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:50<=n) (h1:n<=51) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 50 n 51 23 3099044504245996706400 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B50_51
namespace Zx.B52_53
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 52 53 24 3099044504245996706400 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:52<=n) (h1:n<=53) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 52 n 53 24 3099044504245996706400 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B52_53
namespace Zx.B54_55
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 54 55 25 164249358725037825439200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:54<=n) (h1:n<=55) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 54 n 55 25 164249358725037825439200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B54_55
namespace Zx.B56_58
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 56 58 26 164249358725037825439200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:56<=n) (h1:n<=58) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 56 n 58 26 164249358725037825439200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B56_58
namespace Zx.B58_60
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 58 60 27 164249358725037825439200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:58<=n) (h1:n<=60) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 58 n 60 27 164249358725037825439200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B58_60
namespace Zx.B60_63
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 60 63 28 9690712164777231700912800 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:60<=n) (h1:n<=63) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 60 n 63 28 9690712164777231700912800 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B60_63
namespace Zx.B64_69
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 64 69 30 1182266884102822267511361600 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:64<=n) (h1:n<=69) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 64 n 69 30 1182266884102822267511361600 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B64_69
namespace Zx.B70_79
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 70 79 33 79211881234889091923261227200 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:70<=n) (h1:n<=79) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 70 n 79 33 79211881234889091923261227200 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B70_79
namespace Zx.B80_100
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
abbrev CB:Z2.A5 80 100 38 32433859254793982911622772305630400 17 1:=by unfold Z2.A5;decide+kernel
abbrev Dv {n:ℕ} (h0:80<=n) (h1:n<=100) {α:ℝ}
  (hα:0<=α) (hα':α<=17) (hfeas:Zx.c n α^2<=Zx.A n α):Zx.R n α<1:=
 Z2.Bo 80 n 100 38 32433859254793982911622772305630400 17 1
  CB h0 h1 α hα hα' hfeas
end Zx.B80_100
namespace Zx
open Polynomial
abbrev Dj {n:ℕ} (hn:1<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) {a:ℂ} (hpa:p.eval a=0):
  ∃ z:Multiset ℂ,z.card=n-1∧(∀ w∈z,‖w‖<=1)∧
   p=C p.leadingCoeff*((X-C a)*(z.map (fun w=>X-C w)).prod):=by
 have hp0:p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdeg
  omega
 have hsplit:p.Splits:=QP p
 have hcard:p.roots.card=n:=by
  rw [← hdeg]
  exact hsplit.natDegree_eq_card_roots.symm
 have hmem:a∈p.roots:=by
  rw [mem_roots hp0]
  exact hpa
 obtain ⟨z,hz⟩:∃ z:Multiset ℂ,p.roots=a::ₘ z:=
  ⟨p.roots.erase a,(Multiset.cons_erase hmem).symm⟩
 have hfac:=hsplit.eq_prod_roots
 rw [hz] at hfac hcard
 refine ⟨z,?_,?_,?_⟩
 ·
  simp only [R1] at hcard
  omega
 ·
  intro w hw
  exact hroots w (by rw [hz];exact R8 hw)
 ·
  rwa [R6,Rc] at hfac
abbrev Dh {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n) {a:ℂ}
  (hcrit:∀ w:ℂ,(derivative p).eval w=0->1<=‖w-a‖):
  ∃ q:Multiset ℂ,q.card=n-1∧(∀ v∈q,‖v‖<=1)∧(∀ v∈q,v≠0)∧
   derivative p=C ((n:ℂ)*p.leadingCoeff)
    *(q.map (fun v=>X-C (a-v⁻¹))).prod:=by
 have hp0:p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdeg
  omega
 have hdd:(derivative p).natDegree=n-1:=by
  rw [natDegree_derivative p,hdeg]
 have hd0:derivative p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdd
  omega
 have hlc:(derivative p).leadingCoeff=(n:ℂ)*p.leadingCoeff:=by
  rw [leadingCoeff_derivative,hdeg,mul_comm]
 have hsplit:(derivative p).Splits:=QP _
 have hcard:(derivative p).roots.card=n-1:=by
  rw [← hdd]
  exact hsplit.natDegree_eq_card_roots.symm
 have hfac:=hsplit.eq_prod_roots
 obtain ⟨W,hW⟩:∃ W:Multiset ℂ,(derivative p).roots=W:=⟨_,rfl⟩
 rw [hW] at hfac hcard
 have hcrit':∀ w∈W,1<=‖w-a‖:=by
  intro w hw
  exact hcrit w (isRoot_of_mem_roots (by rw [hW];exact hw))
 have hne:∀ w∈W,a-w≠0:=by
  intro w hw h
  have h1:=hcrit' w hw
  rw [sub_eq_zero] at h
  rw [← h,sub_self,norm_zero] at h1
  linarith
 obtain ⟨q,hq⟩:∃ q:Multiset ℂ,q=W.map (fun w=>(a-w)⁻¹):=⟨_,rfl⟩
 have hback:q.map (fun v=>a-v⁻¹)=W:=by
  rw [hq,R7]
  have hid:∀ w∈W,((fun v=>a-v⁻¹)∘(fun w=>(a-w)⁻¹)) w=w:=by
   intro w hw
   simp only [QN,inv_inv]
   ring
  rw [R5 rfl hid,Multiset.map_id']
 refine ⟨q,?_,?_,?_,?_⟩
 ·
  rw [hq,R2,hcard]
 ·
  intro v hv
  rw [hq] at hv
  obtain ⟨w,hw,rfl⟩:=Ra.1 hv
  rw [norm_inv,inv_le_one_iff₀]
  right
  rw [norm_sub_rev]
  exact hcrit' w hw
 ·
  intro v hv
  rw [hq] at hv
  obtain ⟨w,hw,rfl⟩:=Ra.1 hv
  exact inv_ne_zero (hne w hw)
 ·
  rw [← hback,hlc] at hfac
  rwa [R7] at hfac
end Zx
namespace Zx
open Polynomial Multiset
open scoped Classical in
def L6 (s:Multiset ℂ):ℂ:=
 (s.map (fun j=>(s.erase j).prod)).sum
variable {n:ℕ} {a c:ℂ} {z q:Multiset ℂ} {p:ℂ[X]}
abbrev Ip (a:ℂ) (z:Multiset ℂ):
  (X-C a)*(z.map (fun w=>X-C w)).prod
   =((a::ₘ z).map (fun w=>X-C w)).prod:=by
 rw [R6,Rc]
abbrev BY (hn:2<=n) {p:ℂ[X]} (hc0:c≠0)
  (hzcard:z.card=n-1) (hqcard:q.card=n-1)
  (hpz:p=C c*((X-C a)*(z.map (fun w=>X-C w)).prod))
  (hpq:derivative p
   =C ((n:ℂ)*c)*((q.map (fun v=>a-v⁻¹)).map (fun w=>X-C w)).prod):
  ((n:ℂ)-1)*(a+z.sum)=(n:ℂ)*(q.map (fun v=>a-v⁻¹)).sum:=by
 have hcard1:(a::ₘ z).card=n:=by
  simp only [R1,hzcard]
  omega
 have hcard2:(q.map (fun v=>a-v⁻¹)).card=n-1:=by
  rw [R2,hqcard]
 have hp1:p.coeff (n-1)=c*(-(a+z.sum)):=by
  rw [hpz,Ip,coeff_C_mul]
  congr 1
  have:=multiset_prod_X_sub_C_coeff_card_pred (a::ₘ z) (by rw [hcard1];omega)
  rw [hcard1] at this
  rw [this,Rf]
 have hp2:(derivative p).coeff (n-2)
   =(n:ℂ)*c*(-((q.map (fun v=>a-v⁻¹)).sum)):=by
  rw [hpq,coeff_C_mul]
  congr 1
  have:=multiset_prod_X_sub_C_coeff_card_pred (q.map (fun v=>a-v⁻¹))
   (by rw [hcard2];omega)
  rw [hcard2] at this
  have hn2:n-1-1=n-2:=by omega
  rwa [hn2] at this
 have hlink:(derivative p).coeff (n-2)=p.coeff (n-1)*((n:ℂ)-1):=by
  have hsucc:n-2+1=n-1:=by omega
  have h1:((n-2:ℕ):ℂ)+1=(n:ℂ)-1:=by
   have h2:(2:ℕ)<=n:=hn
   push_cast [Rm h2]
   ring
  rw [coeff_derivative,hsucc,h1]
 rw [hp1,hp2] at hlink
 refine mul_left_cancel₀ hc0 ?_
 linear_combination hlink
@[simp] abbrev Lh:L6 0=0:=by simp [L6]
open scoped Classical in
abbrev Lf (v:ℂ) (t:Multiset ℂ):
  L6 (v::ₘ t)=t.prod+v*L6 t:=by
 simp only [L6,R6,Rf,Multiset.erase_cons_head]
 congr 1
 rw [← Rg]
 refine congrArg Multiset.sum (R5 rfl ?_)
 intro j hj
 rw [Multiset.erase_cons_tail_of_mem hj,Rc]
abbrev Iu (s:Multiset ℂ):
  (s.map (fun w=> -w)).prod=(-1)^(Multiset.card s)*s.prod:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons a t ih=>
  simp only [R6,Rc,R1,ih]
  ring
abbrev Db (z:Multiset ℂ):
  ((z.map (fun w=>X-C w)).prod).eval 0=(-1)^(Multiset.card z)*z.prod:=by
 rw [eval_multiset_prod,R7]
 rw [show (z.map ((fun r:ℂ[X]=>r.eval 0)∘(fun w=>X-C w))).prod
   =(z.map (fun w=> -w)).prod from
  congrArg Multiset.prod (R5 rfl fun w _=>by simp)]
 exact Iu z
abbrev D6:∀(z:Multiset ℂ),
  (derivative (z.map (fun w=>X-C w)).prod).eval 0
   = -((-1)^(Multiset.card z)*L6 z):=by
 intro z
 induction z using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rc,derivative_mul,derivative_sub,
   derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,
   eval_C,zero_sub,R1]
  rw [ih,Db,Lf]
  ring
abbrev Ir:∀(q:Multiset ℂ),(∀ v∈q,v≠0)->
  (q.map (fun v=>v⁻¹-a)).prod*q.prod=(q.map (fun v=>1-a*v)).prod:=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  intro hq
  have hv:v≠0:=hq v (R9 v t)
  have ht:∀ w∈t,w≠0:=fun w hw=>hq w (R8 hw)
  simp only [R6,Rc]
  rw [← ih ht]
  field_simp
open scoped Classical in
abbrev Ky {p:ℂ[X]} (hc0:c≠0)
  (hzcard:z.card=n-1) (hq0:∀ v∈q,v≠0)
  (hpz:p=C c*((X-C a)*(z.map (fun w=>X-C w)).prod))
  (hpq:derivative p
   =C ((n:ℂ)*c)*((q.map (fun v=>a-v⁻¹)).map (fun w=>X-C w)).prod):
  (n:ℂ)*(q.map (fun v=>1-a*v)).prod
   =(-1)^(n-1)*q.prod*(z.prod+a*L6 z):=by
 have hev1:(derivative p).eval 0=(n:ℂ)*c*(q.map (fun v=>v⁻¹-a)).prod:=by
  rw [hpq]
  simp only [eval_mul,eval_C,eval_multiset_prod,R7]
  congr 1
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro v _
  simp
 have hev2:(derivative p).eval 0
   =c*((-1)^(n-1)*(z.prod+a*L6 z)):=by
  rw [hpz,derivative_C_mul,derivative_mul,derivative_sub,derivative_X,derivative_C]
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_X,sub_zero,zero_sub,one_mul]
  rw [D6,Db,hzcard]
  ring
 have hcancel:(n:ℂ)*(q.map (fun v=>v⁻¹-a)).prod
   =(-1)^(n-1)*(z.prod+a*L6 z):=by
  refine mul_left_cancel₀ hc0 ?_
  linear_combination hev1.symm.trans hev2
 calc
  (n:ℂ)*(q.map (fun v=>1-a*v)).prod
   =(n:ℂ)*((q.map (fun v=>v⁻¹-a)).prod*q.prod):=by
    rw [Ir q hq0]
  _=((n:ℂ)*(q.map (fun v=>v⁻¹-a)).prod)*q.prod:=by ring
  _=((-1)^(n-1)*(z.prod+a*L6 z))*q.prod:=by rw [hcancel]
  _=(-1)^(n-1)*q.prod*(z.prod+a*L6 z):=by ring
open MeasureTheory in
abbrev C9 (p:ℂ[X]) (a w:ℂ):
  Continuous fun t:ℝ=>(derivative p).eval (a+(t:ℂ)*(w-a)):=by
 fun_prop
open MeasureTheory in
abbrev D9 {p:ℂ[X]} {a:ℂ} (hpa:p.eval a=0) (w:ℂ):
  p.eval w=(w-a)*∫ t in (0:ℝ)..1,(derivative p).eval (a+(t:ℂ)*(w-a)):=by
 have hderiv:∀ t:ℝ,HasDerivAt (fun s:ℝ=>p.eval (a+(s:ℂ)*(w-a)))
   ((w-a)*(derivative p).eval (a+(t:ℂ)*(w-a))) t:=by
  intro t
  have h1:HasDerivAt (fun s:ℝ=>a+(s:ℂ)*(w-a)) (w-a) t:=by
   have h0:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 t:=Complex.ofRealCLM.hasDerivAt
   simpa using (h0.mul_const (w-a)).const_add a
  have h2:HasDerivAt (fun u:ℂ=>p.eval u)
    ((derivative p).eval (a+(t:ℂ)*(w-a))) (a+(t:ℂ)*(w-a)):=
   p.hasDerivAt _
  have h3:=h2.scomp t h1
  simp only [QO] at h3
  exact h3
 have hint:IntervalIntegrable
   (fun t:ℝ=>(w-a)*(derivative p).eval (a+(t:ℂ)*(w-a))) volume 0 1:=
  ((C9 p a w).const_smul (w-a)).intervalIntegrable _ _
 have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun t _=>hderiv t) hint
 simp only [Qg,Qk,zero_mul,add_zero,one_mul] at hFTC
 rw [show a+(w-a)=w from by ring,hpa,sub_zero] at hFTC
 rw [← hFTC,intervalIntegral.integral_const_mul]
open MeasureTheory in
abbrev DE {p:ℂ[X]} (hc0:c≠0) (ha0:a≠0)
  (hzcard:z.card=n-1) (hq0:∀ v∈q,v≠0) (hpa:p.eval a=0)
  (hpz:p=C c*((X-C a)*(z.map (fun w=>X-C w)).prod))
  (hpq:derivative p
   =C ((n:ℂ)*c)*((q.map (fun v=>a-v⁻¹)).map (fun w=>X-C w)).prod):
  (n:ℂ)*∫ t in (0:ℝ)..1,(q.map (fun v=>1-a*(t:ℂ)*v)).prod
   =(-1)^(n-1)*q.prod*z.prod:=by
 have hint:p.eval 0
   = -a*∫ t in (0:ℝ)..1,
     (n:ℂ)*c*(q.map (fun v=>v⁻¹-(t:ℂ)*a)).prod:=by
  rw [D9 hpa 0]
  congr 1
  ·
   ring
  refine intervalIntegral.integral_congr ?_
  intro t _
  rw [hpq]
  simp only [eval_mul,eval_C,eval_multiset_prod,R7]
  congr 1
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro v _
  simp only [QN,eval_sub,eval_X,eval_C]
  ring
 have hev:p.eval 0=c*(-a)*((-1)^(n-1)*z.prod):=by
  rw [hpz]
  simp only [eval_mul,eval_C,eval_sub,eval_X,zero_sub]
  rw [Db,hzcard]
  ring
 rw [intervalIntegral.integral_const_mul] at hint
 have hcancel:(n:ℂ)*∫ t in (0:ℝ)..1,(q.map (fun v=>v⁻¹-(t:ℂ)*a)).prod
   =(-1)^(n-1)*z.prod:=by
  have hne: -a*c≠0:=by simp [ha0,hc0]
  refine mul_left_cancel₀ hne ?_
  linear_combination hint.symm.trans hev
 calc
  (n:ℂ)*∫ t in (0:ℝ)..1,(q.map (fun v=>1-a*(t:ℂ)*v)).prod
   =(n:ℂ)*∫ t in (0:ℝ)..1,
     (q.map (fun v=>v⁻¹-(t:ℂ)*a)).prod*q.prod:=by
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only []
    rw [Ir q hq0]
    refine congrArg Multiset.prod (R5 rfl ?_)
    intro v _
    ring
  _=((n:ℂ)*∫ t in (0:ℝ)..1,(q.map (fun v=>v⁻¹-(t:ℂ)*a)).prod)*q.prod:=by
    rw [intervalIntegral.integral_mul_const]
    ring
  _=((-1)^(n-1)*z.prod)*q.prod:=by rw [hcancel]
  _=(-1)^(n-1)*q.prod*z.prod:=by ring
abbrev It (b:ℂ) (s:Multiset ℂ) (f:ℂ->ℂ):
  (s.map (fun v=>b*f v)).prod=b^(Multiset.card s)*(s.map f).prod:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rc,R1,ih]
  ring
abbrev Iq:∀(q:Multiset ℂ),(∀ v∈q,v≠0)->
  (q.map (fun v=>v⁻¹)).prod*q.prod=1:=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  intro hq
  have hv:v≠0:=hq v (R9 v t)
  have ht:∀ w∈t,w≠0:=fun w hw=>hq w (R8 hw)
  simp only [R6,Rc]
  rw [← ih ht]
  field_simp
abbrev IC (hc0:c≠0) (hq0:∀ v∈q,v≠0)
  (hpz:p=C c*((X-C a)*(z.map (fun w=>X-C w)).prod))
  (hpq:derivative p
   =C ((n:ℂ)*c)*((q.map (fun v=>a-v⁻¹)).map (fun w=>X-C w)).prod):
  q.prod*(z.map (fun w=>a-w)).prod=(n:ℂ):=by
 have hev1:(derivative p).eval a=(n:ℂ)*c*(q.map (fun v=>v⁻¹)).prod:=by
  rw [hpq]
  simp only [eval_mul,eval_C,eval_multiset_prod,R7]
  congr 1
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro v _
  simp only [QN,eval_sub,eval_X,eval_C]
  ring
 have hev2:(derivative p).eval a=c*(z.map (fun w=>a-w)).prod:=by
  rw [hpz,derivative_C_mul,derivative_mul,derivative_sub,derivative_X,derivative_C]
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_X,sub_zero,sub_self,zero_mul,
   add_zero,one_mul,eval_multiset_prod,R7]
  congr 1
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro w _
  simp
 have hcancel:(z.map (fun w=>a-w)).prod=(n:ℂ)*(q.map (fun v=>v⁻¹)).prod:=by
  refine mul_left_cancel₀ hc0 ?_
  linear_combination hev2.symm.trans hev1
 calc
  q.prod*(z.map (fun w=>a-w)).prod
   =q.prod*((n:ℂ)*(q.map (fun v=>v⁻¹)).prod):=by rw [hcancel]
  _=(n:ℂ)*((q.map (fun v=>v⁻¹)).prod*q.prod):=by ring
  _=(n:ℂ):=by rw [Iq q hq0];ring
open MeasureTheory in
abbrev HR (hc0:c≠0) (ha0:a≠0) (ha2:a^2≠1)
  (hzcard:z.card=n-1) (hqcard:q.card=n-1) (hq0:∀ v∈q,v≠0)
  (hpa:p.eval a=0)
  (hpz:p=C c*((X-C a)*(z.map (fun w=>X-C w)).prod))
  (hpq:derivative p
   =C ((n:ℂ)*c)*((q.map (fun v=>a-v⁻¹)).map (fun w=>X-C w)).prod):
  q.prod*(z.map (fun w=>1-a*w)).prod
   =(n:ℂ)*∫ t in (0:ℝ)..1,
     (q.map (fun v=>a+(t:ℂ)*(1-a^2)*v)).prod:=by
 have hinv:a⁻¹-a≠0:=by
  intro h
  rw [sub_eq_zero] at h
  apply ha2
  field_simp at h
  linear_combination-h
 have hint:p.eval a⁻¹
   =(a⁻¹-a)*((n:ℂ)*c*∫ t in (0:ℝ)..1,
     (q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod):=by
  rw [D9 hpa a⁻¹]
  congr 1
  have hcong:(∫ t in (0:ℝ)..1,(derivative p).eval (a+(t:ℂ)*(a⁻¹-a)))
    =∫ t in (0:ℝ)..1,
      (n:ℂ)*c*(q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod:=by
   refine intervalIntegral.integral_congr ?_
   intro t _
   simp only []
   rw [hpq]
   simp only [eval_mul,eval_C,eval_multiset_prod,R7]
   congr 1
   refine congrArg Multiset.prod (R5 rfl ?_)
   intro v _
   simp only [QN,eval_sub,eval_X,eval_C]
   ring
  rw [hcong,intervalIntegral.integral_const_mul]
 have hev:p.eval a⁻¹=c*((a⁻¹-a)*(z.map (fun w=>a⁻¹-w)).prod):=by
  rw [hpz]
  simp only [eval_mul,eval_C,eval_sub,eval_X,eval_multiset_prod,R7]
  congr 2
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro w _
  simp
 have hcancel:(z.map (fun w=>a⁻¹-w)).prod
   =(n:ℂ)*∫ t in (0:ℝ)..1,(q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod:=by
  have hne:c*(a⁻¹-a)≠0:=mul_ne_zero hc0 hinv
  refine mul_left_cancel₀ hne ?_
  linear_combination hev.symm.trans hint
 have hLHS:(z.map (fun w=>1-a*w)).prod
   =a^(n-1)*(z.map (fun w=>a⁻¹-w)).prod:=by
  rw [← hzcard,← It a z (fun w=>a⁻¹-w)]
  refine congrArg Multiset.prod (R5 rfl ?_)
  intro w _
  field_simp
 have hRHS:∀ t:ℝ,(q.map (fun v=>a+(t:ℂ)*(1-a^2)*v)).prod
   =a^(n-1)*q.prod*(q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod:=by
  intro t
  have h1:(q.map (fun v=>a+(t:ℂ)*(1-a^2)*v)).prod
    =(q.map (fun v=>a*(v*((t:ℂ)*(a⁻¹-a)+v⁻¹)))).prod:=by
   refine congrArg Multiset.prod (R5 rfl ?_)
   intro v hv
   have hv0:v≠0:=hq0 v hv
   field_simp
   ring
  rw [h1,It a q (fun v=>v*((t:ℂ)*(a⁻¹-a)+v⁻¹)),
   Multiset.prod_map_mul,hqcard]
  have:(q.map (fun v=>v)).prod=q.prod:=by rw [Multiset.map_id']
  rw [this]
  ring
 rw [hLHS]
 calc
  q.prod*(a^(n-1)*(z.map (fun w=>a⁻¹-w)).prod)
   =a^(n-1)*q.prod
     *((n:ℂ)*∫ t in (0:ℝ)..1,
       (q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod):=by
    rw [hcancel];ring
  _=(n:ℂ)*∫ t in (0:ℝ)..1,
     a^(n-1)*q.prod*(q.map (fun v=>(t:ℂ)*(a⁻¹-a)+v⁻¹)).prod:=by
    rw [intervalIntegral.integral_const_mul];ring
  _=(n:ℂ)*∫ t in (0:ℝ)..1,
     (q.map (fun v=>a+(t:ℂ)*(1-a^2)*v)).prod:=by
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only []
    rw [hRHS t]
end Zx
namespace Zx
open _root_.Multiset
variable {a:ℝ} {t:Multiset ℝ}
abbrev Bg (N:ℕ) {u:ℝ} (hu:0<u) (ha:0<=a):
  a*u^N<=((a+N*u)/(N+1))^(N+1):=by
 have hN1:(0:ℝ)<(N:ℝ)+1:=by positivity
 set w:ℝ:=(a+N*u)/((N+1)*u) with hw
 have hw0:0<=w:=by rw [hw];positivity
 have hbase:(a+(N:ℝ)*u)/((N:ℝ)+1)=w*u:=by
  rw [hw];field_simp
 have hber:1+((N:ℝ)+1)*(w-1)<=w^(N+1):=by
  have:=one_add_mul_le_pow (a:=w-1) (by linarith) (N+1)
  simpa using this
 have hau:a/u=((N:ℝ)+1)*w-N:=by
  rw [hw];field_simp;ring
 have hkey:a/u<=w^(N+1):=by linarith [hber]
 rw [hbase,mul_pow]
 have:a<=w^(N+1)*u:=by
  rw [div_le_iff₀ hu] at hkey;linarith
 calc
  a*u^N<=(w^(N+1)*u)*u^N:=by
   exact RV this (by positivity)
  _=w^(N+1)*u^(N+1):=by ring
abbrev Fl (N:ℕ) (hN:1<=N) {u:ℝ} (hu:0<u) (ha:0<=a):
  u^N+N*a*u^(N-1)<=((N:ℝ)+1)*((a+N*u)/(N+1))^N:=by
 have hN1:(0:ℝ)<(N:ℝ)+1:=by positivity
 set w:ℝ:=(a+N*u)/((N+1)*u) with hw
 have hw0:0<=w:=by rw [hw];positivity
 have hbase:(a+(N:ℝ)*u)/((N:ℝ)+1)=w*u:=by
  rw [hw];field_simp
 have hber:1+(N:ℝ)*(w-1)<=w^N:=by
  have:=one_add_mul_le_pow (a:=w-1) (by linarith) N
  simpa using this
 have hau:a/u=((N:ℝ)+1)*w-N:=by
  rw [hw];field_simp;ring
 obtain ⟨m,rfl⟩:∃ m,N=m+1:=⟨N-1,by omega⟩
 have hpow:u^(m+1)=u^m*u:=by ring
 rw [hbase,mul_pow]
 simp only [Ri]
 push_cast
 have hkey:1+((m:ℝ)+1)*(a/u)<=((m:ℝ)+1+1)*w^(m+1):=by
  push_cast at hber hau ⊢
  nlinarith [hber,hau]
 have humpos:(0:ℝ)<u^m:=by positivity
 have:=RV hkey humpos.le
 calc
  u^(m+1)+((m:ℝ)+1)*a*u^m
   =(1+((m:ℝ)+1)*(a/u))*u^m*u:=by field_simp;ring
  _<=(((m:ℝ)+1+1)*w^(m+1))*u^m*u:=by
    exact RV this hu.le
  _=((m:ℝ)+1+1)*(w^(m+1)*u^(m+1)):=by ring
abbrev Multiset.prod_le_mean_pow:∀(s:Multiset ℝ),(∀ x∈s,0<=x)->
  s.prod<=(s.sum/s.card)^s.card:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons a t ih=>
  intro hs
  have ha:0<=a:=hs a (mem_cons_self a t)
  have ht:∀ x∈t,0<=x:=fun x hx=>hs x (mem_cons_of_mem hx)
  have hIH:=ih ht
  have htsum:0<=t.sum:=Rh ht
  have htprod:0<=t.prod:=Rd ht
  simp only [R1,Rf,Rc,Rj,
   Rl]
  rcases Nat.eq_zero_or_pos t.card with hc | hc
  ·
   have ht0:t=0:=Multiset.card_eq_zero.1 hc
   subst ht0
   simp
  ·
   have hcpos:(0:ℝ)<t.card:=by exact_mod_cast hc
   set u:ℝ:=t.sum/t.card with hu
   have hu0:0<=u:=by rw [hu];positivity
   have hsum:t.sum=t.card*u:=by rw [hu];field_simp
   rcases eq_or_lt_of_le hu0 with hz | hupos
   ·
    have hzero:t.prod=0:=by
     have:t.prod<=u^t.card:=hIH
     rw [← hz] at this
     have h0:(0:ℝ)^t.card=0:=zero_pow (by omega)
     rw [h0] at this
     linarith
    rw [hzero,mul_zero]
    positivity
   ·
    have hstep:=Bg (a:=a) t.card hupos ha
    calc
     a*t.prod<=a*u^t.card:=RU hIH ha
     _<=((a+t.card*u)/(t.card+1))^(t.card+1):=hstep
     _=((a+t.sum)/(t.card+1))^(t.card+1):=by rw [hsum]
abbrev D2 (a:ℝ) (t:Multiset ℝ) (ht:t≠0):
  (a::ₘ t).esymm t.card=t.prod+a*t.esymm (t.card-1):=by
 obtain ⟨m,hm⟩:∃ m,t.card=m+1:=⟨t.card-1,by
  have:0<t.card:=Multiset.card_pos.2 ht
  omega⟩
 rw [hm]
 simp only [Multiset.esymm,Multiset.powersetCard_cons,R3,Multiset.sum_add,
  R7,Ri]
 congr 1
 ·
  rw [← hm,Multiset.powersetCard_self]
  simp
 ·
  rw [← Rg]
  congr 1
  apply R5 rfl
  intro u _
  simp
abbrev Multiset.esymm_card_pred_le:∀(s:Multiset ℝ),(∀ x∈s,0<=x)->s≠0->
  s.esymm (s.card-1)<=s.card*(s.sum/s.card)^(s.card-1):=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _ h;exact absurd rfl h
 | cons a t ih=>
  intro hs _
  have ha:0<=a:=hs a (mem_cons_self a t)
  have ht:∀ x∈t,0<=x:=fun x hx=>hs x (mem_cons_of_mem hx)
  have htsum:0<=t.sum:=Rh ht
  have htprod:0<=t.prod:=Rd ht
  have hamgm:=Multiset.prod_le_mean_pow t ht
  simp only [R1,Rf,Ri,Rj,
   Rl]
  rcases eq_or_ne t 0 with rfl | ht0
  ·
   simp [Multiset.esymm]
  ·
   have hc:0<t.card:=Multiset.card_pos.2 ht0
   have hcpos:(0:ℝ)<t.card:=by exact_mod_cast hc
   have hIH:=ih ht ht0
   rw [D2 a t ht0]
   set u:ℝ:=t.sum/t.card with hu
   have hu0:0<=u:=by rw [hu];positivity
   have hsum:t.sum=t.card*u:=by rw [hu];field_simp
   rcases eq_or_lt_of_le hu0 with hz | hupos
   ·
    have hzero:t.prod=0:=by
     have h0:(0:ℝ)^t.card=0:=zero_pow (by omega)
     rw [← hz,h0] at hamgm
     linarith
    have hsum0:t.sum=0:=by rw [hsum,← hz,mul_zero]
    rw [hzero,hsum0,zero_add,add_zero]
    rcases Rn t.card 2 with h1 | h2
    ·
     have hc1:t.card=1:=by omega
     have he0:t.esymm (t.card-1)=1:=by
      rw [hc1]
      simp [Multiset.esymm]
     rw [he0,hc1]
     norm_num
     linarith
    ·
     have hz0:(0:ℝ)^(t.card-1)=0:=zero_pow (by omega)
     rw [← hz,hz0,mul_zero] at hIH
     have:a*t.esymm (t.card-1)<=0:=by nlinarith [hIH,ha]
     have hrhs:(0:ℝ)<=((t.card:ℝ)+1)*(a/((t.card:ℝ)+1))^t.card:=by
      positivity
     linarith
   ·
    have hstep:=Fl (a:=a) t.card hc hupos ha
    calc
     t.prod+a*t.esymm (t.card-1)
      <=u^t.card+a*((t.card:ℝ)*u^(t.card-1)):=by
       have h2:a*t.esymm (t.card-1)<=a*((t.card:ℝ)*u^(t.card-1)):=
        RU hIH ha
       linarith [hamgm]
     _=u^t.card+(t.card:ℝ)*a*u^(t.card-1):=by ring
     _<=((t.card:ℝ)+1)*((a+t.card*u)/(t.card+1))^t.card:=hstep
     _=((t.card:ℝ)+1)*((a+t.sum)/((t.card:ℝ)+1))^t.card:=by rw [hsum]
end Zx
namespace Zx
open _root_.Multiset
abbrev IB (s:Multiset ℂ):0<=(s.map (fun z=>‖z‖)).prod:=by
 refine Rd ?_
 intro y hy
 obtain ⟨z,_,rfl⟩:=Ra.1 hy
 exact S1 z
abbrev IA:∀(s:Multiset ℂ),(∀ z∈s,‖z‖<=1)->
  (s.map (fun z=>‖z‖)).prod<=1:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons w t ih=>
  intro hs
  have hw:‖w‖<=1:=hs w (mem_cons_self w t)
  have ht:∀ z∈t,‖z‖<=1:=fun z hz=>hs z (mem_cons_of_mem hz)
  have hIH:=ih ht
  have hP0:0<=(t.map (fun z=>‖z‖)).prod:=IB t
  simp only [R6,Rc]
  nlinarith [S1 w]
abbrev Gr {w:ℂ} (hw:‖w‖<=1):
  ‖w‖*‖w⁻¹-(starRingEnd ℂ) w‖<=1-‖w‖^2:=by
 rcases eq_or_ne w 0 with rfl | hne
 ·
  simp
 ·
  have hkey:w*(w⁻¹-(starRingEnd ℂ) w)=1-((‖w‖:ℝ):ℂ)^2:=by
   rw [mul_sub,mul_inv_cancel₀ hne,Complex.mul_conj]
   norm_cast
   rw [Qa]
  have h1:‖w‖*‖w⁻¹-(starRingEnd ℂ) w‖=‖(1:ℂ)-((‖w‖:ℝ):ℂ)^2‖:=by
   rw [← S0,hkey]
  rw [h1]
  have h2:((1:ℂ)-((‖w‖:ℝ):ℂ)^2)=((1-‖w‖^2:ℝ):ℂ):=by
   push_cast
   ring
  rw [h2,Qe,RD,
   abs_of_nonneg (by nlinarith [S1 w])]
abbrev CC:∀(s:Multiset ℂ),(∀ z∈s,‖z‖<=1)->
  (s.map (fun z=>‖z‖)).prod*(s.map (fun z=>‖z⁻¹-(starRingEnd ℂ) z‖)).sum
   <=1-((s.map (fun z=>‖z‖)).prod)^2:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons w t ih=>
  intro hs
  have hw:‖w‖<=1:=hs w (mem_cons_self w t)
  have ht:∀ z∈t,‖z‖<=1:=fun z hz=>hs z (mem_cons_of_mem hz)
  have hIH:=ih ht
  have hP0:0<=(t.map (fun z=>‖z‖)).prod:=IB t
  have hP1:(t.map (fun z=>‖z‖)).prod<=1:=IA t ht
  have hT0:0<=(t.map (fun z=>‖z⁻¹-(starRingEnd ℂ) z‖)).sum:=by
   refine Rh ?_
   intro y hy
   obtain ⟨z,_,rfl⟩:=Ra.1 hy
   exact S1 _
  have hr0:0<=‖w‖:=S1 w
  have hpt:=Gr hw
  simp only [R6,Rc,Rf]
  have hstep1:=RU hpt hP0
  have hstep2:=RU hIH hr0
  have hfac:0<=(1-‖w‖)*(1-(t.map (fun z=>‖z‖)).prod)
    *(1-‖w‖*(t.map (fun z=>‖z‖)).prod):=by
   have h3:‖w‖*(t.map (fun z=>‖z‖)).prod<=1:=by nlinarith
   exact RW (RW (by linarith) (by linarith)) (by linarith)
  nlinarith [hstep1,hstep2,hfac]
end Zx
namespace Zx
def QQ (c A t:ℝ):ℝ:=1-2*c*t+A*t^2
abbrev Av (n:ℕ) (α t:ℝ):Q n α t=QQ (c n α) (A n α) t:=rfl
variable {c A t:ℝ}
abbrev Am (c A t:ℝ):QQ c A t=(1-c*t)^2+(A-c^2)*t^2:=by
 simp only [QQ];ring
abbrev As (c A:ℝ):QQ c A 0=1:=by simp [QQ]
abbrev Ar (c A:ℝ):QQ c A 1=1-2*c+A:=by simp [QQ]
abbrev Aq (hfeas:c^2<=A) (t:ℝ):0<=QQ c A t:=by
 rw [Am]
 exact add_nonneg (S5 _) (RW (by linarith) (S5 _))
abbrev Ap (hc:0<=c) (hB:QQ c A 1<=1) (ht0:0<=t) (ht1:t<=1):
  QQ c A t<=1:=by
 have hAc:A-2*c<=0:=by rw [Ar] at hB;linarith
 have h5:A*t-2*c<=0:=by
  rcases le_total 0 A with h | h
  ·
   nlinarith [mul_le_of_le_one_right h ht1]
  ·
   nlinarith [RW ht0 (neg_nonneg.2 h)]
 simp only [QQ]
 nlinarith [RW ht0 (neg_nonneg.2 h5)]
abbrev Ao (ht0:0<=t) (ht:A*t<=c):QQ c A t<=1-c*t:=by
 simp only [QQ]
 nlinarith [RW ht0 (S6.2 ht)]
abbrev An (hA:0<=A) (ht:c<=A*t) (ht1:t<=1):QQ c A t<=QQ c A 1:=by
 have hkey:0<=A*(1+t)-2*c:=by nlinarith [ht,hA,ht1]
 simp only [QQ]
 nlinarith [RW (S6.2 ht1) hkey]
abbrev Cc (c A:ℝ) (k:ℕ) {e:ℝ} (he:0<=e):
  Continuous fun t:ℝ=>t^k*QQ c A t^e:=by
 have hQ:Continuous fun t:ℝ=>QQ c A t:=by simp only [QQ];fun_prop
 have hk:Continuous fun t:ℝ=>t^k:=by fun_prop
 exact hk.mul ((Cg he).comp hQ)
end Zx
namespace Zx
open MeasureTheory
abbrev Eh {s:ℝ} (hs:0<s):
  (∫ x in (0:ℝ)..1,x*(1-x)^s)=1/((s+1)*(s+2)):=by
 have hrefl:(∫ x in (0:ℝ)..1,x*(1-x)^s)
   =∫ x in (0:ℝ)..1,(1-x)*x^s:=by
  have:=intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
   (fun y:ℝ=>(1-y)*y^s) 1
  simpa using this
 have hcongr:∀ x∈Set.uIcc (0:ℝ) 1,
   (1-x)*x^s=x^s-x^(s+(1:ℕ)):=by
  intro x hx
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ)<=1)] at hx
  rcases eq_or_lt_of_le hx.1 with h | h
  ·
   rw [← h,RL (by positivity),RL (by push_cast;linarith)]
   ring
  ·
   rw [Kj h]
   ring
 rw [hrefl,intervalIntegral.integral_congr hcongr]
 have hi':IntervalIntegrable (fun x:ℝ=>x^s) volume 0 1:=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)
 have hi:IntervalIntegrable (fun x:ℝ=>x^(s+(1:ℕ))) volume 0 1:=by
  apply intervalIntegral.intervalIntegrable_rpow'
  push_cast
  linarith
 rw [intervalIntegral.integral_sub hi' hi,Es (by linarith),
  Es (by push_cast;linarith)]
 push_cast
 field_simp
 ring
abbrev E7 {s:ℝ} (hs:0<s):
  (∫ x in (0:ℝ)..1,x^3*(1-x)^s)
   =6/((s+1)*(s+2)*(s+3)*(s+4)):=by
 have h1:(0:ℝ)<s+1:=by linarith
 have hrefl:(∫ x in (0:ℝ)..1,x^3*(1-x)^s)
   =∫ x in (0:ℝ)..1,(1-x)^3*x^s:=by
  have:=intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
   (fun y:ℝ=>(1-y)^3*y^s) 1
  simpa using this
 have hcongr:∀ x∈Set.uIcc (0:ℝ) 1,
   (1-x)^3*x^s
    =x^s-3*x^(s+(1:ℕ))+3*x^(s+(2:ℕ))-x^(s+(3:ℕ)):=by
  intro x hx
  rw [Set.uIcc_of_le (by norm_num:(0:ℝ)<=1)] at hx
  rcases eq_or_lt_of_le hx.1 with h | h
  ·
   rw [← h]
   rw [RL (by positivity),RL (by push_cast;linarith),
    RL (by push_cast;linarith),RL (by push_cast;linarith)]
   ring
  ·
   rw [Kj h,Kj h,Kj h]
   ring
 rw [hrefl,intervalIntegral.integral_congr hcongr]
 have hi':IntervalIntegrable (fun x:ℝ=>x^s) volume 0 1:=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)
 have hi:∀ m:ℕ,IntervalIntegrable (fun x:ℝ=>x^(s+(m:ℕ))) volume 0 1:=by
  intro m
  apply intervalIntegral.intervalIntegrable_rpow'
  have hm:(0:ℝ)<=(m:ℝ):=Rk m
  linarith
 have hc:∀(a:ℝ) (m:ℕ),
   IntervalIntegrable (fun x:ℝ=>a*x^(s+(m:ℕ))) volume 0 1:=
  fun a m=>(hi m).const_mul a
 rw [intervalIntegral.integral_sub ((hi'.sub (hc 3 1)).add (hc 3 2)) (hi 3),
  intervalIntegral.integral_add (hi'.sub (hc 3 1)) (hc 3 2),
  intervalIntegral.integral_sub hi' (hc 3 1),
  intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 rw [Es (by linarith),Es (by push_cast;linarith),
  Es (by push_cast;linarith),
  Es (by push_cast;linarith)]
 push_cast
 field_simp
 ring
abbrev Bu {s:ℝ} (hs:0<s):
  6/((s+1)*(s+2)*(s+3)*(s+4))<=6/s^4:=by
 apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
 nlinarith [hs.le,S5 s,S5 (s+1)]
abbrev E5 {s c:ℝ} (hs:0<s) (hc:0<c):
  (∫ t in (0:ℝ)..1/c,t*(1-c*t)^s)=1/(c^2*((s+1)*(s+2))):=by
 have hc':c≠0:=hc.ne'
 have h:=intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1/c)
  (fun y:ℝ=>(y/c)*(1-y)^s) hc'
 have hfun:(fun t:ℝ=>((c*t)/c)*(1-c*t)^s)
   =fun t:ℝ=>t*(1-c*t)^s:=by
  funext t
  rw [mul_div_cancel_left₀ t hc']
 simp only [hfun] at h
 rw [show c*(1/c)=1 by field_simp,mul_zero] at h
 have hg:(fun y:ℝ=>(y/c)*(1-y)^s)
   =fun y:ℝ=>(1/c)*(y*(1-y)^s):=by
  funext y
  field_simp
 rw [hg,intervalIntegral.integral_const_mul,Eh hs] at h
 rw [h]
 simp only [smul_eq_mul]
 field_simp
abbrev E6 {s c:ℝ} (hs:0<s) (hc:0<c):
  (∫ t in (0:ℝ)..1/c,t^3*(1-c*t)^s)
   =6/(c^4*((s+1)*(s+2)*(s+3)*(s+4))):=by
 have hc':c≠0:=hc.ne'
 have h:=intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1/c)
  (fun y:ℝ=>(y/c)^3*(1-y)^s) hc'
 have hfun:(fun t:ℝ=>((c*t)/c)^3*(1-c*t)^s)
   =fun t:ℝ=>t^3*(1-c*t)^s:=by
  funext t
  rw [mul_div_cancel_left₀ t hc']
 simp only [hfun] at h
 rw [show c*(1/c)=1 by field_simp,mul_zero] at h
 have hg:(fun y:ℝ=>(y/c)^3*(1-y)^s)
   =fun y:ℝ=>(1/c^3)*(y^3*(1-y)^s):=by
  funext y
  field_simp
 rw [hg,intervalIntegral.integral_const_mul,E7 hs] at h
 rw [h]
 simp only [smul_eq_mul]
 field_simp
abbrev Ef {c A:ℝ} (hfeas:c^2<=A) (hc:0<c) (hc1:c<=1)
  {r:ℝ} (hr:0<r) (k:ℕ):
  (∫ t in (0:ℝ)..1,t^k*QQ c A t^r)
   <=(∫ t in (0:ℝ)..1/c,t^k*(1-c*t)^r)+QQ c A 1^r/(k+1):=by
 have hA:0<A:=lt_of_lt_of_le (by positivity) hfeas
 set t₀:ℝ:=c/A with ht₀def
 have ht₀pos:0<t₀:=by positivity
 set s:ℝ:=min t₀ 1 with hsdef
 have hs0:0<s:=lt_min ht₀pos one_pos
 have hs1:s<=1:=min_le_right _ _
 have hcont:Continuous fun u:ℝ=>u^k*QQ c A u^r:=Cc c A k hr.le
 have hint:∀ a b:ℝ,IntervalIntegrable (fun u:ℝ=>u^k*QQ c A u^r) volume a b:=
  fun a b=>hcont.intervalIntegrable a b
 have hchordcont:Continuous fun u:ℝ=>u^k*(1-c*u)^r:=
  (by fun_prop:Continuous fun u:ℝ=>u^k).mul
   ((Cg hr.le).comp (by fun_prop))
 have hsc:s<=1/c:=by
  rcases min_cases t₀ 1 with ⟨h,_⟩ | ⟨h,_⟩
  ·
   rw [hsdef,h,ht₀def,le_div_iff₀ hc,div_mul_eq_mul_div,div_le_one hA]
   nlinarith [hfeas]
  ·
   rw [hsdef,h,le_div_iff₀ hc]
   linarith
 rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
 have hfirst:(∫ u in (0:ℝ)..s,u^k*QQ c A u^r)
   <=∫ u in (0:ℝ)..1/c,u^k*(1-c*u)^r:=by
  have hle:(∫ u in (0:ℝ)..s,u^k*QQ c A u^r)
    <=∫ u in (0:ℝ)..s,u^k*(1-c*u)^r:=by
   refine intervalIntegral.integral_mono_on hs0.le (hint 0 s)
    (hchordcont.intervalIntegrable _ _) ?_
   intro u hu
   obtain ⟨hu0,hus⟩:=hu
   have huv:A*u<=c:=by
    have hut:u<=t₀:=RS hus (min_le_left _ _)
    rw [ht₀def,le_div_iff₀ hA] at hut
    linarith
   exact RU
    (RE (Aq hfeas u) (Ao hu0 huv) hr.le) (S4 hu0 k)
  refine hle.trans ?_
  have hrest:0<=∫ u in s..1/c,u^k*(1-c*u)^r:=by
   refine intervalIntegral.integral_nonneg hsc ?_
   intro u hu
   have:0<=1-c*u:=by
    have:=hu.2
    rw [le_div_iff₀ hc] at this
    linarith
   exact RW (S4 (RS hs0.le hu.1) k) (RH this _)
  have hadd:(∫ u in (0:ℝ)..s,u^k*(1-c*u)^r)
    +(∫ u in s..1/c,u^k*(1-c*u)^r)
    =∫ u in (0:ℝ)..1/c,u^k*(1-c*u)^r:=
   intervalIntegral.integral_add_adjacent_intervals
    (hchordcont.intervalIntegrable 0 s) (hchordcont.intervalIntegrable s (1/c))
  linarith
 have hsecond:(∫ u in s..1,u^k*QQ c A u^r)<=QQ c A 1^r/(k+1):=by
  have hBnn:(0:ℝ)<=QQ c A 1^r:=RH (Aq hfeas 1) _
  have hQB:∀ u∈Set.Icc s 1,QQ c A u<=QQ c A 1:=by
   intro u hu
   rcases le_or_gt t₀ u with h | h
   ·
    rw [ht₀def,div_le_iff₀ hA] at h
    exact An hA.le (by linarith) hu.2
   ·
    have hu1:u=1:=by
     rcases min_cases t₀ 1 with ⟨he,_⟩ | ⟨he,_⟩
     ·
      rw [hsdef,he] at hu;linarith [hu.1]
     ·
      rw [hsdef,he] at hu;linarith [hu.1,hu.2]
    rw [hu1]
  have hle:(∫ u in s..1,u^k*QQ c A u^r)
    <=∫ u in s..1,QQ c A 1^r*u^k:=by
   refine intervalIntegral.integral_mono_on hs1 (hint s 1)
    ((by fun_prop:Continuous fun u:ℝ=>QQ c A 1^r*u^k).intervalIntegrable _ _) ?_
   intro u hu
   have:=RE (Aq hfeas u) (hQB u hu) hr.le
   nlinarith [S4 (RS hs0.le hu.1) k,this,hBnn]
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  have hsk:(0:ℝ)<=s^(k+1):=S4 hs0.le _
  rw [one_pow,← mul_div_assoc]
  gcongr
  nlinarith [RW hBnn hsk]
 linarith
abbrev E2 {c₁ c₂ A:ℝ} (hle:c₁<=c₂) (hfeas:c₂^2<=A) {r:ℝ} (hr:0<=r)
  (k:ℕ):
  (∫ t in (0:ℝ)..1,t^k*QQ c₂ A t^r)
   <=∫ t in (0:ℝ)..1,t^k*QQ c₁ A t^r:=by
 refine intervalIntegral.integral_mono_on (by norm_num)
  ((Cc c₂ A k hr).intervalIntegrable _ _)
  ((Cc c₁ A k hr).intervalIntegrable _ _) ?_
 intro u hu
 refine RU ?_ (S4 hu.1 k)
 refine RE (Aq hfeas u) ?_ hr
 simp only [QQ]
 nlinarith [hu.1,hle]
abbrev Eg {c A:ℝ} (hfeas:c^2<=A) (hc:0<c) (hc1:c<=1)
  {r:ℝ} (hr:0<r):
  (∫ t in (0:ℝ)..1,t*QQ c A t^r)
   <=1/(c^2*((r+1)*(r+2)))+QQ c A 1^r/2:=by
 have h:=Ef hfeas hc hc1 hr 1
 simp only [pow_one] at h
 rw [E5 hr hc,show ((1:ℕ):ℝ)+1=2 by norm_num] at h
 exact h
abbrev Ee {c A:ℝ} (hfeas:c^2<=A) (hc:0<c) (hc1:c<=1)
  {r:ℝ} (hr:0<r):
  (∫ t in (0:ℝ)..1,t^3*QQ c A t^r)
   <=6/(c^4*((r+1)*(r+2)*(r+3)*(r+4)))+QQ c A 1^r/4:=by
 have h:=Ef hfeas hc hc1 hr 3
 rw [E6 hr hc,show ((3:ℕ):ℝ)+1=4 by norm_num] at h
 exact h
end Zx
namespace Zx
def Ah (a x t:ℝ):ℝ:=
 a^2+2*a*t*x*(1-a^2)+t^2*(1-a^2)^2
variable {n:ℕ} {a x t α:ℝ}
abbrev Ai (a x t:ℝ):
  Ah a x t=(a+t*(1-a^2)*x)^2+t^2*(1-a^2)^2*(1-x^2):=by
 simp only [Ah];ring
abbrev Ak (hx:x^2<=1) (a t:ℝ):0<=Ah a x t:=by
 rw [Ai]
 exact add_nonneg (S5 _) (RW (by positivity) (by linarith))
abbrev C8 (a x:ℝ):Continuous fun t:ℝ=>Ah a x t:=by
 simp only [Ah];fun_prop
abbrev A0 (hn:2<=n) (hα:α=M n*(1-a^2)/2):A n α=a^2:=by
 have hM:M n≠0:=(Ad hn).ne'
 simp only [A,hα]
 field_simp
 ring
abbrev Bf (hn:2<=n) (ha1:a<1) (_ha0:0<=a)
  (hα:α=M n*(1-a^2)/2):0<α:=by
 have hM:0<M n:=Ad hn
 rw [hα]
 have:0<1-a^2:=by nlinarith
 positivity
abbrev Bc (hn:2<=n) (hα:α=M n*(1-a^2)/2):
  α<=M n/2:=by
 have hM:0<M n:=Ad hn
 rw [hα]
 nlinarith [S5 a]
end Zx
namespace Zx
open Polynomial MeasureTheory
abbrev GJ {a:ℝ} (ha: |a| <=1) {z:ℂ} (hz:‖z‖<=1):
  ‖(a:ℂ)-z‖<=‖1-(a:ℂ)*z‖:=by
 have hkey:Complex.normSq (1-(a:ℂ)*z)-Complex.normSq ((a:ℂ)-z)
   =(1-a^2)*(1-Complex.normSq z):=by
  simp only [Q9,Qs,Qr,Q7,
   Q6,Qm,Ql,Qh,Qf]
  ring
 have ha2:a^2<=1:=by
  have:=abs_le.1 ha
  nlinarith [this.1,this.2]
 have hz2:Complex.normSq z<=1:=by
  rw [Qa]
  nlinarith [S1 z]
 have hdiff:0<=Complex.normSq (1-(a:ℂ)*z)-Complex.normSq ((a:ℂ)-z):=by
  rw [hkey]
  have h1:(0:ℝ)<=1-a^2:=by linarith
  have h2:(0:ℝ)<=1-Complex.normSq z:=by linarith
  positivity
 have hsq:‖(a:ℂ)-z‖^2<=‖1-(a:ℂ)*z‖^2:=by
  rw [← Qa,← Qa]
  linarith
 nlinarith [S1 ((a:ℂ)-z),S1 (1-(a:ℂ)*z),hsq]
abbrev Gt (s:Multiset ℂ):‖s.prod‖=(s.map (fun w=>‖w‖)).prod:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons w t ih=>simp [ih]
abbrev Is {s:Multiset ℂ} {f g:ℂ->ℂ} (h:∀ w∈s,‖f w‖<=‖g w‖):
  (s.map (fun w=>‖f w‖)).prod<=(s.map (fun w=>‖g w‖)).prod:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons w t ih=>
  have hw:=h w (R9 w t)
  have ht:∀ u∈t,‖f u‖<=‖g u‖:=fun u hu=>h u (R8 hu)
  have hnn:(0:ℝ)<=(t.map (fun u=>‖f u‖)).prod:=
   Rd (by
    intro y hy
    obtain ⟨u,_,rfl⟩:=Ra.1 hy
    exact S1 _)
  simp only [R6,Rc]
  exact mul_le_mul hw (ih ht) hnn (S1 _)
abbrev Gw (s:Multiset ℂ) (f:ℂ->ℂ):
  ‖(s.map f).prod‖=(s.map (fun w=>‖f w‖)).prod:=by
 rw [Gt,R7]
 rfl
abbrev Iv (s:Multiset ℂ) (f:ℂ->ℂ):
  0<=(s.map (fun w=>‖f w‖)).prod:=by
 refine Rd ?_
 intro y hy
 obtain ⟨u,_,rfl⟩:=Ra.1 hy
 exact S1 _
abbrev H7 {n:ℕ} (hn:2<=n) {a:ℝ} (ha: |a| <=1)
  {z q:Multiset ℂ} (hz:∀ w∈z,‖w‖<=1)
  (hpolar:q.prod*(z.map (fun w=>1-(a:ℂ)*w)).prod
   =(n:ℂ)*∫ t in (0:ℝ)..1,
     (q.map (fun v=>(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v)).prod)
  (hdenom:q.prod*(z.map (fun w=>(a:ℂ)-w)).prod=(n:ℂ)):
  1<=∫ t in (0:ℝ)..1,
    (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod:=by
 have hnpos:(0:ℝ)<(n:ℝ):=by
  have:(0:ℕ)<n:=by omega
  exact_mod_cast this
 have hmob:(z.map (fun w=>‖(a:ℂ)-w‖)).prod
   <=(z.map (fun w=>‖1-(a:ℂ)*w‖)).prod:=
  Is (fun w hw=>GJ ha (hz w hw))
 have h1:(n:ℝ)=‖q.prod‖*(z.map (fun w=>‖(a:ℂ)-w‖)).prod:=by
  have:=congrArg (fun w:ℂ=>‖w‖) hdenom
  simpa [S0,Gw] using this.symm
 have h2:‖q.prod‖*(z.map (fun w=>‖1-(a:ℂ)*w‖)).prod
   =(n:ℝ)*‖∫ t in (0:ℝ)..1,
     (q.map (fun v=>(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v)).prod‖:=by
  have:=congrArg (fun w:ℂ=>‖w‖) hpolar
  simpa [S0,Gw] using this
 have h3:(1:ℝ)<=‖∫ t in (0:ℝ)..1,
   (q.map (fun v=>(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v)).prod‖:=by
  have hstep:(n:ℝ)<=(n:ℝ)*‖∫ t in (0:ℝ)..1,
    (q.map (fun v=>(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v)).prod‖:=by
   rw [← h2,h1]
   exact RU hmob (S1 _)
  nlinarith [hstep,hnpos]
 refine h3.trans ?_
 refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
 refine intervalIntegral.integral_congr ?_
 intro t _
 simp only []
 exact Gw q _
abbrev GD (a s:ℝ) (v:ℂ):
  ‖(a:ℂ)+(s:ℂ)*v‖^2=a^2+2*a*s*v.re+s^2*‖v‖^2:=by
 rw [← Qa,← Qa]
 simp only [Q9,Q2,Q1,Q7,
  Q6,Qh,Qf]
 ring
abbrev Iw (s:Multiset ℂ) (f:ℂ->ℝ):
  (s.map (fun v=>f v^2)).prod=((s.map f).prod)^2:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rc,ih]
  ring
abbrev Lt (a s:ℝ) (q:Multiset ℂ):
  (q.map (fun v=>‖(a:ℂ)+(s:ℂ)*v‖^2)).sum
   =(q.card:ℝ)*a^2+2*a*s*((q.map (fun v=>v.re)).sum)
    +s^2*((q.map (fun v=>‖v‖^2)).sum):=by
 induction q using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf,R1]
  rw [ih,GD]
  push_cast
  ring
abbrev Lq (q:Multiset ℂ) (hq1:∀ v∈q,‖v‖<=1):
  (q.map (fun v=>‖v‖^2)).sum<=(q.card:ℝ):=by
 induction q using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  have hv:=hq1 v (R9 v t)
  have ht:∀ u∈t,‖u‖<=1:=fun u hu=>hq1 u (R8 hu)
  simp only [R6,Rf,R1]
  push_cast
  nlinarith [ih ht,S1 v]
abbrev Ce (a:ℝ) (q:Multiset ℂ):
  Continuous fun t:ℝ=>
   (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod:=by
 induction q using Multiset.induction_on with
 | empty=>simpa using RP
 | cons v t ih=>
  simp only [R6,Rc]
  exact (by fun_prop:Continuous fun t:ℝ=>
   ‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖).mul ih
abbrev Iy {n:ℕ} (hn:2<=n) {a x t:ℝ}
  {q:Multiset ℂ} (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x):
  (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod
   <=Ah a x t^(((n:ℝ)-1)/2):=by
 have hNcast:((q.card:ℕ):ℝ)=(n:ℝ)-1:=by
  rw [hqcard]
  have h1:(1:ℕ)<=n:=by omega
  push_cast [Rm h1]
  ring
 have hNpos:(0:ℝ)<(q.card:ℕ):=by
  rw [hNcast]
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 set s:ℝ:=t*(1-a^2) with hs
 have hcast:∀ v:ℂ,(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v=(a:ℂ)+(s:ℂ)*v:=by
  intro v
  rw [hs]
  push_cast
  ring
 simp only [hcast]
 set P:ℝ:=(q.map (fun v=>‖(a:ℂ)+(s:ℂ)*v‖)).prod with hP
 have hP0:0<=P:=Iv q _
 have hM0:∀ v∈q,(0:ℝ)<=‖(a:ℂ)+(s:ℂ)*v‖^2:=fun v _=>S5 _
 have hamgm:=Multiset.prod_le_mean_pow (q.map (fun v=>‖(a:ℂ)+(s:ℂ)*v‖^2))
  (by
   intro y hy
   obtain ⟨v,_,rfl⟩:=Ra.1 hy
   exact S5 _)
 rw [R2,Iw] at hamgm
 set M:ℝ:=(q.map (fun v=>‖(a:ℂ)+(s:ℂ)*v‖^2)).sum/(q.card:ℝ) with hM
 have hMle:M<=Ah a x t:=by
  rw [hM,div_le_iff₀ hNpos]
  have hsplit:=Lt a s q
  have hcard2:=Lq q hq1
  rw [hsplit,hx,hNcast]
  have hPp:Ah a x t=a^2+2*a*s*x+s^2:=by
   rw [Ah,hs];ring
  rw [hPp]
  nlinarith [hcard2,hNcast,S5 s,hNpos]
 have hM0':0<=M:=by
  rw [hM]
  apply div_nonneg _ (RR hNpos)
  exact Rh (by
   intro y hy
   obtain ⟨v,_,rfl⟩:=Ra.1 hy
   exact S5 _)
 have hexp:((q.card:ℕ):ℝ)/2=((n:ℝ)-1)/2:=by rw [hNcast]
 have hb:(0:ℝ)<=Ah a x t:=RS hM0' hMle
 have hsq:(Ah a x t^(((n:ℝ)-1)/2))^2=Ah a x t^(q.card:ℕ):=by
  rw [← RG (Ah a x t^(((n:ℝ)-1)/2)) 2,← RF hb,
   ← RG (Ah a x t) q.card,hNcast]
  congr 1
  push_cast
  ring
 have hchain:P^2<=Ah a x t^(q.card:ℕ):=by
  refine hamgm.trans ?_
  exact pow_le_pow_left₀ hM0' hMle _
 rw [← hsq] at hchain
 nlinarith [hchain,hP0,RH (RS hM0' hMle) (((n:ℝ)-1)/2)]
abbrev H6 {n:ℕ} (hn:2<=n) {a x:ℝ}
  {q:Multiset ℂ} (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x)
  (hstar:1<=∫ t in (0:ℝ)..1,
   (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod):
  1<=∫ t in (0:ℝ)..1,Ah a x t^(((n:ℝ)-1)/2):=by
 have he:(0:ℝ)<=((n:ℝ)-1)/2:=by
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 refine hstar.trans (intervalIntegral.integral_mono_on (by norm_num)
  ((Ce a q).intervalIntegrable _ _)
  (((Cg he).comp (C8 a x)).intervalIntegrable _ _) ?_)
 intro u _
 exact Iy hn hqcard hq1 hx
end Zx
namespace Zx
open scoped Classical in
def Lb {α:Type*} (s:Multiset α) (f:α->ℝ):ℝ:=
 (s.map (fun j=>((s.erase j).map f).prod)).sum
open scoped Classical in
abbrev Lc {α:Type*} (v:α) (t:Multiset α) (f:α->ℝ):
  Lb (v::ₘ t) f=(t.map f).prod+f v*Lb t f:=by
 simp only [Lb,R6,Rf,Multiset.erase_cons_head]
 congr 1
 rw [← Rg]
 refine congrArg Multiset.sum (R5 rfl ?_)
 intro j hj
 rw [Multiset.erase_cons_tail_of_mem hj,R6,Rc]
abbrev Ld {α:Type*}:∀(s:Multiset α) (f:α->ℝ),s≠0->
  Lb s f=(s.map f).esymm ((s.map f).card-1):=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _ h;exact absurd rfl h
 | cons v t ih=>
  intro f _
  rcases eq_or_ne t 0 with rfl | ht
  ·
   simp [Lb,Multiset.esymm]
  ·
   rw [Lc,ih f ht,R6,R1]
   rw [show (t.map f).card+1-1=(t.map f).card from by omega]
   rw [D2 (f v) (t.map f) (by simpa using ht)]
abbrev GF (s:ℝ) (v:ℂ):
  ‖1+(s:ℂ)*v‖^2=1+2*s*v.re+s^2*‖v‖^2:=by
 rw [← Qa,← Qa]
 simp only [Q9,Q2,Q1,Q7,
  Q6,Qh,Qf,Qm,Ql]
 ring
abbrev Ls (s:ℝ) (q:Multiset ℂ):
  (q.map (fun v=>‖1+(s:ℂ)*v‖^2)).sum
   =(q.card:ℝ)+2*s*((q.map (fun v=>v.re)).sum)
    +s^2*((q.map (fun v=>‖v‖^2)).sum):=by
 induction q using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf,R1]
  rw [ih,GF]
  push_cast
  ring
abbrev Lr {n:ℕ} {a x t:ℝ} {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1) (hn:1<=n)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x):
  (q.map (fun v=>‖1-(a:ℂ)*(t:ℂ)*v‖^2)).sum
   <=((n:ℝ)-1)*QQ (a*x) (a^2) t:=by
 have hNcast:((q.card:ℕ):ℝ)=(n:ℝ)-1:=by
  rw [hqcard]
  push_cast [Rm hn]
  ring
 have hcast:∀ v:ℂ,1-(a:ℂ)*(t:ℂ)*v=1+((-(a*t):ℝ):ℂ)*v:=by
  intro v
  push_cast
  ring
 simp only [hcast]
 rw [Ls,hx,hNcast]
 have hsum2:=Lq q hq1
 rw [hNcast] at hsum2
 simp only [QQ]
 nlinarith [hsum2,S5 (a*t)]
abbrev KL (s:Multiset ℝ) (hs:∀ b∈s,0<=b):
  (s.sum)^2<=(s.card:ℝ)*(s.map (fun b=>b^2)).sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons b t ih=>
  have hb:=hs b (R9 b t)
  have ht:∀ u∈t,0<=u:=fun u hu=>hs u (R8 hu)
  rcases eq_or_ne t 0 with rfl | ht0
  ·
   simp
  ·
   have hIH:=ih ht
   have hcard:(0:ℝ)<(t.card:ℕ):=by
    have:=Multiset.card_pos.2 ht0
    exact_mod_cast this
   have hsum:0<=t.sum:=Rh ht
   have hQ:(0:ℝ)<=(t.map (fun b=>b^2)).sum:=
    Rh (by
     intro y hy
     obtain ⟨u,_,rfl⟩:=Ra.1 hy
     exact S5 u)
   simp only [Rf,R1,R6]
   push_cast
   nlinarith [hIH,S5 (t.sum-(t.card:ℝ)*b),hcard,hsum,hb,hQ]
abbrev Le {n:ℕ} (hn:2<=n) {a x t:ℝ} {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq0:q≠0) (hq1:∀ v∈q,‖v‖<=1)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x):
  Lb q (fun v=>‖1-(a:ℂ)*(t:ℂ)*v‖)
   <=((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
 set f:ℂ->ℝ:=fun v=>‖1-(a:ℂ)*(t:ℂ)*v‖ with hf
 set bs:Multiset ℝ:=q.map f with hbs
 have hbcard:bs.card=n-1:=by rw [hbs,R2,hqcard]
 have hNcast:((bs.card:ℕ):ℝ)=(n:ℝ)-1:=by
  rw [hbcard]
  push_cast [Rm (by omega:(1:ℕ)<=n)]
  ring
 have hNpos:(0:ℝ)<(bs.card:ℕ):=by
  rw [hNcast]
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 have hbs0:bs≠0:=by
  rw [hbs]
  simpa using hq0
 have hbnn:∀ b∈bs,0<=b:=by
  intro b hb
  rw [hbs] at hb
  obtain ⟨v,_,rfl⟩:=Ra.1 hb
  exact S1 _
 have hsumnn:0<=bs.sum:=Rh hbnn
 have hsq:(bs.map (fun b=>b^2)).sum<=((n:ℝ)-1)*QQ (a*x) (a^2) t:=by
  rw [hbs,R7]
  exact Lr hqcard hq1 (by omega) hx
 have hβ0:0<=QQ (a*x) (a^2) t:=by
  have hnn:(0:ℝ)<=(bs.map (fun b=>b^2)).sum:=
   Rh (by
    intro y hy
    obtain ⟨u,_,rfl⟩:=Ra.1 hy
    exact S5 u)
  nlinarith [hsq,hnn,hNcast,hNpos]
 have hcs:(bs.sum)^2<=((n:ℝ)-1)^2*QQ (a*x) (a^2) t:=by
  have h:=KL bs hbnn
  rw [hNcast] at h
  nlinarith [h,hsq,hNcast,hNpos]
 have hmean:bs.sum/(bs.card:ℕ)<=Real.sqrt (QQ (a*x) (a^2) t):=by
  rw [div_le_iff₀ hNpos,hNcast]
  have hsqrt:Real.sqrt (QQ (a*x) (a^2) t)^2=QQ (a*x) (a^2) t:=
   RI hβ0
  have hn1:(0:ℝ)<(n:ℝ)-1:=by rw [← hNcast];exact hNpos
  have hprodnn:(0:ℝ)<=Real.sqrt (QQ (a*x) (a^2) t)*((n:ℝ)-1):=
   RW (RJ _) (RR hn1)
  nlinarith [hcs,hsqrt,hsumnn,hprodnn,hn1]
 have hmac:=Multiset.esymm_card_pred_le bs hbnn hbs0
 rw [Ld q f hq0,← hbs]
 refine hmac.trans ?_
 have hpow:(bs.sum/(bs.card:ℕ))^(bs.card-1)
   <=Real.sqrt (QQ (a*x) (a^2) t)^(bs.card-1):=by
  refine pow_le_pow_left₀ (by positivity) hmean _
 have hfin:Real.sqrt (QQ (a*x) (a^2) t)^(bs.card-1)
   =QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
  rw [Real.sqrt_eq_rpow,← RG (QQ (a*x) (a^2) t^((1:ℝ)/2))
   (bs.card-1),← RF hβ0]
  congr 1
  have hcast2:((bs.card-1:ℕ):ℝ)=(n:ℝ)-2:=by
   rw [hbcard]
   have h2:n-1-1=n-2:=by omega
   rw [h2]
   push_cast [Rm (by omega:(2:ℕ)<=n)]
   ring
  rw [hcast2]
  ring
 rw [hNcast] at*
 calc
  ((n:ℝ)-1)*(bs.sum/((n:ℝ)-1))^(bs.card-1)
   <=((n:ℝ)-1)*Real.sqrt (QQ (a*x) (a^2) t)^(bs.card-1):=by
    refine RU ?_ (by linarith)
    rw [← hNcast] at hpow ⊢
    exact hpow
  _=((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by rw [hfin]
open scoped Classical in
def L7 (s:Multiset ℂ) (g f:ℂ->ℂ):ℂ:=
 (s.map (fun j=>g j*((s.erase j).map f).prod)).sum
open scoped Classical in
@[simp] abbrev La (g f:ℂ->ℂ):L7 0 g f=0:=by
 simp [L7]
open scoped Classical in
abbrev L8 (v:ℂ) (t:Multiset ℂ) (g f:ℂ->ℂ):
  L7 (v::ₘ t) g f=g v*(t.map f).prod+f v*L7 t g f:=by
 simp only [L7,R6,Rf,Multiset.erase_cons_head]
 congr 1
 rw [← Rg]
 refine congrArg Multiset.sum (R5 rfl ?_)
 intro j hj
 rw [Multiset.erase_cons_tail_of_mem hj,R6,Rc]
 ring
abbrev D5GL (g f:ℂ->ℂ):∀(s:Multiset ℂ),(∀ v∈s,‖g v‖<=1)->
  ‖L7 s g f‖<=Lb s (fun v=>‖f v‖):=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp [Lb]
 | cons v t ih=>
  intro hg
  have hv:=hg v (R9 v t)
  have ht:∀ u∈t,‖g u‖<=1:=fun u hu=>hg u (R8 hu)
  rw [L8,Lc]
  refine (norm_add_le _ _).trans ?_
  rw [S0,S0,Gw]
  have h2:(0:ℝ)<=(t.map (fun v=>‖f v‖)).prod:=Iv t f
  nlinarith [ih ht,S1 (f v),S1 (L7 t g f),h2,hv]
def A8 (a:ℝ) (q:Multiset ℂ) (t:ℝ):ℂ:=
 (q.map (fun v=>1-(a:ℂ)*(t:ℂ)*v)).prod
@[simp] abbrev A9 (a:ℝ) (q:Multiset ℂ):A8 a q 0=1:=by
 simp [A8]
abbrev L9 (a t:ℝ):∀(q:Multiset ℂ),
  L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v)
   =q.sum*A8 a q t
    +(a:ℂ)*(t:ℂ)*L7 q (fun v=>v^2)
     (fun v=>1-(a:ℂ)*(t:ℂ)*v):=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>simp [A8]
 | cons v r ih=>
  rw [L8,L8,ih,Rf]
  simp only [A8,R6,Rc,id]
  ring
abbrev DW (a t:ℝ):∀(q:Multiset ℂ),
  HasDerivAt (A8 a q)
   (-(a:ℂ)*L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v)) t:=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>
  have he:A8 a 0=fun _:ℝ=>(1:ℂ):=by funext s;simp [A8]
  have hz: -(a:ℂ)*L7 0 id (fun v=>1-(a:ℂ)*(t:ℂ)*v)=0:=by simp
  rw [he,hz]
  exact hasDerivAt_const t 1
 | cons v r ih=>
  have h0:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 t:=Complex.ofRealCLM.hasDerivAt
  have h1:HasDerivAt (fun s:ℝ=>1-(a:ℂ)*(s:ℂ)*v) (-((a:ℂ)*v)) t:=by
   simpa using ((h0.const_mul (a:ℂ)).mul_const v).const_sub 1
  have h2:=h1.mul ih
  have hfun:A8 a (v::ₘ r)
    =fun s:ℝ=>(1-(a:ℂ)*(s:ℂ)*v)*A8 a r s:=by
   funext s
   simp only [A8,R6,Rc]
  have hderiv: -(a:ℂ)*((v:ℂ)*(r.map (fun w=>1-(a:ℂ)*(t:ℂ)*w)).prod
     +(1-(a:ℂ)*(t:ℂ)*v)*L7 r id (fun w=>1-(a:ℂ)*(t:ℂ)*w))
    = -((a:ℂ)*v)*A8 a r t
     +(1-(a:ℂ)*(t:ℂ)*v)
      *(-(a:ℂ)*L7 r id (fun w=>1-(a:ℂ)*(t:ℂ)*w)):=by
   simp only [A8]
   ring
  rw [hfun,L8,id_eq,hderiv]
  exact h2
abbrev Gi {n:ℕ} (hn:2<=n) {a x y t:ℝ} {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq0:q≠0) (hq1:∀ v∈q,‖v‖<=1)
  (ha0:0<=a) (ht0:0<=t)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x)
  (hsum:q.sum=(((n:ℝ)-1):ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)):
  ‖(-(a:ℂ)*L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v))
    +(((n:ℝ)-1):ℂ)*(a:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)*A8 a q t‖
   <=a^2*t*((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
 set S:ℂ:=L7 q (fun v=>v^2) (fun v=>1-(a:ℂ)*(t:ℂ)*v) with hS
 have hmain:(-(a:ℂ)*L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v))
   +(((n:ℝ)-1):ℂ)*(a:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)*A8 a q t
   = -((a:ℂ)^2*(t:ℂ))*S:=by
  rw [L9,hsum,← hS]
  ring
 rw [hmain,S0]
 have hnorm:‖-((a:ℂ)^2*(t:ℂ))‖=a^2*t:=by
  simp [abs_of_nonneg ha0,abs_of_nonneg ht0]
 rw [hnorm]
 have hSle:‖S‖<=Lb q (fun v=>‖1-(a:ℂ)*(t:ℂ)*v‖):=by
  rw [hS]
  refine D5GL _ _ q ?_
  intro v hv
  rw [S2]
  exact pow_le_one₀ (S1 v) (hq1 v hv)
 have hbd:=Le (a:=a) (x:=x) (t:=t) hn hqcard hq0 hq1 hx
 have hfac:(0:ℝ)<=a^2*t:=RW (S4 ha0 2) ht0
 calc
  a^2*t*‖S‖
   <=a^2*t*(((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):=
    RU (hSle.trans hbd) hfac
  _=a^2*t*((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by ring
abbrev Cd (a:ℝ):∀(q:Multiset ℂ),
  Continuous fun t:ℝ=>(q.map (fun v=>1-(a:ℂ)*(t:ℂ)*v)).prod:=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>simpa using RP
 | cons v r ih=>
  simp only [R6,Rc]
  exact (by fun_prop:Continuous fun t:ℝ=>1-(a:ℂ)*(t:ℂ)*v).mul ih
abbrev C7 (a:ℝ) (q:Multiset ℂ):Continuous (A8 a q):=
 Cd a q
abbrev Ch (a:ℝ) (g:ℂ->ℂ):∀(q:Multiset ℂ),
  Continuous fun t:ℝ=>L7 q g (fun v=>1-(a:ℂ)*(t:ℂ)*v):=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>
  simp only [La]
  exact RP
 | cons v r ih=>
  simp only [L8]
  exact (continuous_const.mul (Cd a r)).add
   ((by fun_prop:Continuous fun t:ℝ=>1-(a:ℂ)*(t:ℂ)*v).mul ih)
abbrev Ha {n:ℕ} (hn:2<=n) {a x y:ℝ} {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq0:q≠0) (hq1:∀ v∈q,‖v‖<=1) (ha0:0<=a)
  (hx:(q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x)
  (hsum:q.sum=((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*Complex.I)):
  1<=‖A8 a q 1+((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)
      *∫ t in (0:ℝ)..1,A8 a q t‖
    +a^2*((n:ℝ)-1)
      *∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
 set c:ℂ:=((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I) with hc
 set D:ℝ->ℂ:=fun t=> -(a:ℂ)*L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v)
  with hDdef
 have hDcont:Continuous D:=by
  rw [hDdef]
  exact continuous_const.mul (Ch a id q)
 have hFcont:Continuous (A8 a q):=C7 a q
 have hDint:IntervalIntegrable D MeasureTheory.volume 0 1:=hDcont.intervalIntegrable _ _
 have hFint:IntervalIntegrable (A8 a q) MeasureTheory.volume 0 1:=
  hFcont.intervalIntegrable _ _
 have hFTC:∫ t in (0:ℝ)..1,D t=A8 a q 1-A8 a q 0:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>DW a t q) hDint
 have hG:∫ t in (0:ℝ)..1,(D t+c*A8 a q t)
   =(A8 a q 1-1)+c*∫ t in (0:ℝ)..1,A8 a q t:=by
  rw [intervalIntegral.integral_add hDint (hFint.const_mul c),hFTC,A9,
   intervalIntegral.integral_const_mul]
 have hkey:(1:ℂ)=(A8 a q 1+c*∫ t in (0:ℝ)..1,A8 a q t)
   -∫ t in (0:ℝ)..1,(D t+c*A8 a q t):=by
  rw [hG];ring
 have hexp:(0:ℝ)<=((n:ℝ)-2)/2:=by
  have:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 have hRcont:Continuous fun t:ℝ=>
   a^2*((n:ℝ)-1)*(t^1*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):=
  continuous_const.mul (Cc (a*x) (a^2) 1 hexp)
 have hGnorm:∀ t∈Set.Icc (0:ℝ) 1,‖D t+c*A8 a q t‖
   <=a^2*((n:ℝ)-1)*(t^1*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):=by
  intro t ht
  have h:=Gi hn hqcard hq0 hq1 ha0 ht.1 hx hsum (t:=t) (y:=y)
  rw [hDdef,hc]
  calc
   ‖-(a:ℂ)*L7 q id (fun v=>1-(a:ℂ)*(t:ℂ)*v)
      +((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)*A8 a q t‖
    <=a^2*t*((n:ℝ)-1)*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=h
   _=a^2*((n:ℝ)-1)*(t^1*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):=by ring
 have hint:‖∫ t in (0:ℝ)..1,(D t+c*A8 a q t)‖
   <=a^2*((n:ℝ)-1)
     *∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num:(0:ℝ)<=1)).trans ?_
  have hni:IntervalIntegrable (fun t:ℝ=>‖D t+c*A8 a q t‖)
    MeasureTheory.volume 0 1:=
   (hDcont.add (continuous_const.mul hFcont)).norm.intervalIntegrable _ _
  have hri:IntervalIntegrable (fun t:ℝ=>
    a^2*((n:ℝ)-1)*(t^1*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)))
    MeasureTheory.volume 0 1:=hRcont.intervalIntegrable _ _
  have hmono:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)<=1) hni hri hGnorm
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  simp
 have hnorm1:‖(1:ℂ)‖<=‖A8 a q 1+c*∫ t in (0:ℝ)..1,A8 a q t‖
   +‖∫ t in (0:ℝ)..1,(D t+c*A8 a q t)‖:=by
  conv_lhs=>rw [hkey]
  exact S3 _ _
 rw [norm_one] at hnorm1
 linarith [hnorm1,hint]
end Zx
namespace Zx
abbrev Ln (s:Multiset ℂ) (f g:ℂ->ℂ):
  (s.map (fun v=>f v-g v)).sum=(s.map f).sum-(s.map g).sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf,ih]
  ring
abbrev Lk (s:Multiset ℂ) (c:ℂ) (g:ℂ->ℂ):
  (s.map (fun v=>c-g v)).sum=(s.card:ℂ)*c-(s.map g).sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf,R1,ih]
  push_cast
  ring
abbrev Lm (s:Multiset ℂ):(s.map (fun v=>v.re)).sum=s.sum.re:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>simp only [R6,Rf,Q2,ih]
abbrev GN (s:Multiset ℂ) (f:ℂ->ℂ):
  ‖(s.map f).sum‖<=(s.map (fun w=>‖f w‖)).sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf]
  linarith [norm_add_le (f v) ((t.map f).sum),ih]
abbrev Gv:∀(s:Multiset ℂ),(∀ w∈s,‖w‖<=1)->‖s.prod‖<=1:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons v t ih=>
  intro hs
  have hv:=hs v (R9 v t)
  have ht:∀ u∈t,‖u‖<=1:=fun u hu=>hs u (R8 hu)
  rw [Rc,S0]
  nlinarith [ih ht,S1 v,S1 t.prod]
abbrev Ix:∀(s:Multiset ℂ),(∀ w∈s,w≠0)->
  s.prod*(s.map (fun w=>w⁻¹)).sum=L6 s:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>simp [L6]
 | cons v t ih=>
  intro hs
  have hv:=hs v (R9 v t)
  have ht:∀ u∈t,u≠0:=fun u hu=>hs u (R8 hu)
  rw [Rc,R6,Rf,Lf,← ih ht]
  field_simp
abbrev Lg:∀(s:Multiset ℂ),(∀ w∈s,‖w‖<=1)->s.prod=0->
  ‖L6 s‖<=1:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _ h;simp at h
 | cons v t ih=>
  intro hs hp
  have hv:=hs v (R9 v t)
  have ht:∀ u∈t,‖u‖<=1:=fun u hu=>hs u (R8 hu)
  rw [Lf]
  rcases eq_or_ne t.prod 0 with ht0 | ht0
  ·
   rw [ht0,zero_add,S0]
   nlinarith [ih ht ht0,S1 v,S1 (L6 t),hv]
  ·
   have hv0:v=0:=by
    rw [Rc] at hp
    rcases mul_eq_zero.1 hp with h | h
    ·
     exact h
    ·
     exact absurd h ht0
   rw [hv0,zero_mul,add_zero]
   exact Gv t ht
abbrev Aa {n:ℕ} (hn:2<=n) {a x y:ℝ} {z q:Multiset ℂ}
  (hqcard:q.card=n-1)
  (hz1:∀ w∈z,‖w‖<=1) (hq1:∀ v∈q,‖v‖<=1)
  (hcent:((n:ℂ)-1)*((a:ℂ)+z.sum)=(n:ℂ)*(q.map (fun v=>(a:ℂ)-v⁻¹)).sum)
  (hxy:q.sum=((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*Complex.I)):
  ‖q.prod*L6 z
    -((a:ℂ)*((n:ℂ)-1)-(n:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
      *(q.prod*z.prod)‖
   <=((n:ℝ)/((n:ℝ)-1))*(1-(‖q.prod‖*‖z.prod‖)^2):=by
 have hnR:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hratio:(1:ℝ)<=(n:ℝ)/((n:ℝ)-1):=by
  rw [le_div_iff₀ hn1];linarith
 have hqpnorm:‖q.prod‖<=1:=Gv q hq1
 rcases eq_or_ne z.prod 0 with hz0 | hz0
 ·
  rw [hz0,mul_zero,mul_zero,sub_zero,norm_zero,mul_zero,S0]
  have h2:‖L6 z‖<=1:=Lg z hz1 hz0
  nlinarith [S1 q.prod,S1 (L6 z)]
 ·
  have hzne:∀ w∈z,w≠0:=by
   intro w hw hw0
   exact hz0 (Multiset.prod_eq_zero (hw0 ▸ hw))
  set qc:Multiset ℂ:=q.map (fun v=>(starRingEnd ℂ) v) with hqc
  have hqcnorm:∀ w∈qc,‖w‖<=1:=by
   intro w hw
   rw [hqc] at hw
   obtain ⟨v,hv,rfl⟩:=Ra.1 hw
   simpa using hq1 v hv
  have hqsum:q.sum=(qc.map (fun w=>(starRingEnd ℂ) w)).sum:=by
   rw [hqc,R7]
   simp
  have hconj:((n:ℂ)-1)*((a:ℂ)+(z.map (fun w=>(starRingEnd ℂ) w)).sum)
    =(n:ℂ)*(((n:ℂ)-1)*(a:ℂ)-(qc.map (fun w=>w⁻¹)).sum):=by
   have h:=congrArg (starRingEnd ℂ) hcent
   simp only [map_mul,map_sub,map_add,map_one,map_inv₀,map_natCast,
    Complex.conj_ofReal,map_multiset_sum,R7,QO] at h
   rw [Lk,hqcard] at h
   have hcard:((n-1:ℕ):ℂ)=(n:ℂ)-1:=by
    push_cast [Rm (by omega:(1:ℕ)<=n)]
    ring
   rw [hcard] at h
   rw [hqc,R7]
   simp only [QO]
   exact h
  have hSz:q.prod*L6 z=(q.prod*z.prod)*(z.map (fun w=>w⁻¹)).sum:=by
   rw [← Ix z hzne];ring
  obtain ⟨E,hEdef⟩:∃ w:ℂ,w=q.prod*L6 z
    -((a:ℂ)*((n:ℂ)-1)-(n:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
      *(q.prod*z.prod):=⟨_,rfl⟩
  obtain ⟨X,hXdef⟩:∃ w:ℂ,w=((n:ℂ)-1)
     *((z.map (fun w=>w⁻¹)).sum-(z.map (fun w=>(starRingEnd ℂ) w)).sum)
    +(n:ℂ)*(q.sum-(qc.map (fun w=>w⁻¹)).sum):=⟨_,rfl⟩
  rw [← hEdef]
  have hE:((n:ℂ)-1)*E=(q.prod*z.prod)*X:=by
   rw [hEdef,hXdef,hSz,hxy]
   linear_combination (q.prod*z.prod)*hconj
  have hdefect:=CC (z+qc) (by
   intro w hw
   rcases Multiset.mem_add.1 hw with h | h
   ·
    exact hz1 w h
   ·
    exact hqcnorm w h)
  rw [R3,Multiset.prod_add,R3,Multiset.sum_add] at hdefect
  have hzp:(z.map (fun w=>‖w‖)).prod=‖z.prod‖:=(Gt z).symm
  have hqp:(qc.map (fun w=>‖w‖)).prod=‖q.prod‖:=by
   rw [hqc,R7]
   simp only [QO,RCLike.norm_conj]
   exact (Gt q).symm
  rw [hzp,hqp] at hdefect
  obtain ⟨Dz,hDz⟩:∃ r:ℝ,r=(z.map (fun w=>‖w⁻¹-(starRingEnd ℂ) w‖)).sum:=⟨_,rfl⟩
  obtain ⟨Dq,hDq⟩:∃ r:ℝ,r=(qc.map (fun w=>‖w⁻¹-(starRingEnd ℂ) w‖)).sum:=⟨_,rfl⟩
  rw [← hDz,← hDq] at hdefect
  have hDz0:0<=Dz:=by
   rw [hDz]
   exact Rh (by
    intro r hr
    obtain ⟨w,_,rfl⟩:=Ra.1 hr
    exact S1 _)
  have hDq0:0<=Dq:=by
   rw [hDq]
   exact Rh (by
    intro r hr
    obtain ⟨w,_,rfl⟩:=Ra.1 hr
    exact S1 _)
  have hbz:‖(z.map (fun w=>w⁻¹)).sum-(z.map (fun w=>(starRingEnd ℂ) w)).sum‖<=Dz:=by
   rw [← Ln,hDz]
   exact GN z _
  have hbq:‖q.sum-(qc.map (fun w=>w⁻¹)).sum‖<=Dq:=by
   have hneg:q.sum-(qc.map (fun w=>w⁻¹)).sum
     = -((qc.map (fun w=>w⁻¹-(starRingEnd ℂ) w)).sum):=by
    rw [hqsum,Ln]
    ring
   rw [hneg,norm_neg,hDq]
   exact GN qc _
  have hnorm:‖((n:ℂ)-1)‖=(n:ℝ)-1:=by
   have hc:((n:ℂ)-1)=(((n:ℝ)-1:ℝ):ℂ):=by push_cast;ring
   rw [hc,Qe,RD,abs_of_nonneg (RR hn1)]
  have hnn:‖(n:ℂ)‖=(n:ℝ):=by simp
  have hXle:‖X‖<=((n:ℝ)-1)*Dz+(n:ℝ)*Dq:=by
   rw [hXdef]
   refine (norm_add_le _ _).trans ?_
   rw [S0,S0,hnorm,hnn]
   exact RO (RU hbz (by linarith))
    (RU hbq (by positivity))
  have hkey:((n:ℝ)-1)*‖E‖=‖q.prod‖*‖z.prod‖*‖X‖:=by
   have h:=congrArg norm hE
   rw [S0,S0,S0,hnorm] at h
   exact h
  have hP0:(0:ℝ)<=‖q.prod‖*‖z.prod‖:=by positivity
  have hstep:((n:ℝ)-1)*‖E‖<=(n:ℝ)*(1-(‖q.prod‖*‖z.prod‖)^2):=by
   rw [hkey]
   calc
    ‖q.prod‖*‖z.prod‖*‖X‖
     <=‖q.prod‖*‖z.prod‖*(((n:ℝ)-1)*Dz+(n:ℝ)*Dq):=
      RU hXle hP0
    _<=‖q.prod‖*‖z.prod‖*((n:ℝ)*(Dz+Dq)):=by nlinarith [hDz0,hP0]
    _=(n:ℝ)*(‖z.prod‖*‖q.prod‖*(Dz+Dq)):=by ring
    _<=(n:ℝ)*(1-(‖z.prod‖*‖q.prod‖)^2):=by
      have hnpos:(0:ℝ)<=(n:ℝ):=by linarith
      exact RU hdefect hnpos
    _=(n:ℝ)*(1-(‖q.prod‖*‖z.prod‖)^2):=by ring
  rw [div_mul_eq_mul_div,le_div_iff₀ hn1]
  linarith [hstep]
end Zx
namespace Zx
open Complex (I)
abbrev Lp:∀(q:Multiset ℂ),(∀ v∈q,‖v‖<=1)->
  (q.map (fun v=>‖v‖)).sum<=(q.card:ℝ):=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>intro _;simp
 | cons v t ih=>
  intro hq
  have hv:=hq v (R9 v t)
  have ht:∀ u∈t,‖u‖<=1:=fun u hu=>hq u (R8 hu)
  simp only [R6,Rf,R1]
  push_cast
  linarith [ih ht]
abbrev Gs {w:ℂ} (_hs:0<w.re):
  ‖w‖*(2*w.re)<=2*w.re^2+w.im^2:=by
 have h1:‖w‖^2=w.re^2+w.im^2:=by
  rw [← Qa,Q9]
  ring
 nlinarith [S1 w,h1,S5 (w.im^2),S5 (w.re*w.im)]
def AO (n:ℕ) (a x y:ℝ):ℂ:=
 (a:ℂ)^2*((n:ℂ)-1)+1-(a:ℂ)*((x:ℂ)+(y:ℂ)*I)
abbrev AP (n:ℕ) (a x y:ℝ):
  AO n a x y=((a^2*((n:ℝ)-1)+1-a*x:ℝ):ℂ)
   +((-(a*y):ℝ):ℂ)*I:=by
 simp only [AO]
 push_cast
 ring
abbrev AR (n:ℕ) (a x y:ℝ):
  (AO n a x y).re=a^2*((n:ℝ)-1)+1-a*x:=by
 rw [AP,Q2,Qh,Q7,Qh,
  Qf,Complex.I_re,Complex.I_im]
 ring
abbrev AQ (n:ℕ) (a x y:ℝ):(AO n a x y).im= -(a*y):=by
 rw [AP,Q1,Qf,Q6,Qh,
  Qf,Complex.I_re,Complex.I_im]
 ring
abbrev DU {n:ℕ} (hn:5<=n) {a x y:ℝ} (ha0:0<a) (hx:x<=1):
  2*a*(n:ℝ)/((n:ℝ)-1)<=‖AO n a x y‖:=by
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hu:(0:ℝ)<=(n:ℝ)-5:=by linarith
 have hdisc:0<4*((n:ℝ)-1)^3-(3*(n:ℝ)-1)^2:=by
  nlinarith [hu,S5 ((n:ℝ)-5),RW (RW hu hu) hu]
 have hquad:0<((n:ℝ)-1)^2*a^2-(3*(n:ℝ)-1)*a+((n:ℝ)-1):=by
  nlinarith [S5 (2*((n:ℝ)-1)^2*a-(3*(n:ℝ)-1)),hdisc,
   RX hn1 hn1]
 have hre:2*a*(n:ℝ)/((n:ℝ)-1)<=(AO n a x y).re:=by
  rw [AR,div_le_iff₀ hn1]
  nlinarith [hquad,RW (RW (RR ha0) (S6.2 hx)) (RR hn1)]
 exact hre.trans (Qn _)
abbrev C4 {K c P:ℝ} (hP1:P<=1) (hc0:0<=c) (hcK:2*c<=K):
  P*K+c*(1-P^2)<=K:=by
 have hfac:0<=(1-P)*(K-c*(1+P)):=by
  refine RW (by linarith) ?_
  nlinarith [hc0,hP1,hcK]
 nlinarith [hfac]
abbrev Gf {n:ℕ} {a x y:ℝ} (ha0:0<a) (ha1:a<1)
  (hn1:(0:ℝ)<(n:ℝ)-1) (hxle:x<=1) (hy2:y^2<=1-x^2):
  ‖AO n a x y‖
   <=a^2*((n:ℝ)-1)+1-a*x+(1-x^2)/(2*((n:ℝ)-1)):=by
 have hax:a*x<=a:=mul_le_of_le_one_right (RR ha0) hxle
 have ha2:(0:ℝ)<a^2*((n:ℝ)-1):=by positivity
 have hslow:a^2*((n:ℝ)-1)<=a^2*((n:ℝ)-1)+1-a*x:=by linarith
 have hpos:0<(AO n a x y).re:=by rw [AR];linarith
 have hs:(0:ℝ)<2*(a^2*((n:ℝ)-1)+1-a*x):=by linarith
 have hden:(0:ℝ)<2*((n:ℝ)-1):=by linarith
 have h:=Gs hpos
 rw [AR,AQ] at h
 have hmain:‖AO n a x y‖
   <=(a^2*((n:ℝ)-1)+1-a*x)
    +a^2*y^2/(2*(a^2*((n:ℝ)-1)+1-a*x)):=by
  rw [← sub_le_iff_le_add',le_div_iff₀ hs]
  nlinarith [h]
 have htail:a^2*y^2/(2*(a^2*((n:ℝ)-1)+1-a*x))
   <=(1-x^2)/(2*((n:ℝ)-1)):=by
  rw [div_le_div_iff₀ hs hden]
  nlinarith [hy2,hslow,ha2,S5 y,hn1]
 linarith [hmain,htail]
abbrev Mg {n:ℕ} (hn:2<=n) {x y:ℝ} {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1)
  (hxy:q.sum=((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*I)):
  (q.map (fun v=>v.re)).sum=((n:ℝ)-1)*x∧x^2+y^2<=1:=by
 have hnR:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hnc:‖((n:ℂ)-1)‖=(n:ℝ)-1:=by
  have hc:((n:ℂ)-1)=(((n:ℝ)-1:ℝ):ℂ):=by push_cast;ring
  rw [hc,Qe,RD,abs_of_nonneg (RR hn1)]
 have hqcardR:((q.card:ℕ):ℝ)=(n:ℝ)-1:=by
  rw [hqcard]
  push_cast [Rm (by omega:(1:ℕ)<=n)]
  ring
 refine ⟨?_,?_⟩
 ·
  have hc:((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*I)
    =((((n:ℝ)-1)*x:ℝ):ℂ)+((((n:ℝ)-1)*y:ℝ):ℂ)*I:=by
   push_cast;ring
  rw [Lm,hxy,hc]
  simp
 ·
  have hxynorm:‖(x:ℂ)+(y:ℂ)*I‖^2=x^2+y^2:=by
   rw [← Qa,Complex.normSq_add_mul_I]
  have h2:‖q.sum‖<=(q.map (fun v=>‖v‖)).sum:=by
   have h:=GN q (fun v=>v)
   simpa using h
  have h3:=Lp q hq1
  rw [hqcardR] at h3
  have h1:‖q.sum‖<=(n:ℝ)-1:=h2.trans h3
  rw [hxy,S0,hnc] at h1
  have h4:‖(x:ℂ)+(y:ℂ)*I‖<=1:=by
   by_contra hcon
   rw [not_le] at hcon
   nlinarith [h1,hn1]
  nlinarith [hxynorm,h4,S1 ((x:ℂ)+(y:ℂ)*I)]
abbrev Hg {n:ℕ} (hn:5<=n) {a x y α:ℝ} {z q:Multiset ℂ}
  (ha0:0<a) (ha1:a<1)
  (hqcard:q.card=n-1) (hq0:q≠0)
  (hz1:∀ w∈z,‖w‖<=1) (hq1:∀ v∈q,‖v‖<=1)
  (hxy:q.sum=((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*I))
  (hcent:((n:ℂ)-1)*((a:ℂ)+z.sum)=(n:ℂ)*(q.map (fun v=>(a:ℂ)-v⁻¹)).sum)
  (hfirst:(n:ℂ)*∫ t in (0:ℝ)..1,A8 a q t=(-1)^(n-1)*q.prod*z.prod)
  (hsecond:(n:ℂ)*(q.map (fun v=>1-(a:ℂ)*v)).prod
   =(-1)^(n-1)*q.prod*(z.prod+(a:ℂ)*L6 z))
  (hα:α=M n*(1-a^2)/2):
  2*α+a*x<=(1-x^2)/(2*M n)
   +a^2*n*M n*∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
 have hn2:2<=n:=by omega
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hnpos:(0:ℝ)<(n:ℝ):=by linarith
 obtain ⟨hxre,hx2⟩:=Mg hn2 hqcard hq1 hxy
 have hxle:x<=1:=by nlinarith [hx2,S5 y]
 have htri:=Ha hn2 hqcard hq0 hq1 (RR ha0) hxre hxy
 have hJ:=Aa (n:=n) hn2 (a:=a) (x:=x) (y:=y) hqcard hz1 hq1 hcent hxy
 have hF1:A8 a q 1=(q.map (fun v=>1-(a:ℂ)*v)).prod:=by
  simp only [A8,Qg,mul_one]
 have hsecond':(n:ℂ)*A8 a q 1
   =(-1)^(n-1)*q.prod*(z.prod+(a:ℂ)*L6 z):=by
  rw [hF1];exact hsecond
 have hf1aq:(n:ℂ)*(A8 a q 1
    +((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*I)*∫ t in (0:ℝ)..1,A8 a q t)
   =(-1)^(n-1)*((q.prod*z.prod)*AO n a x y
    +(a:ℂ)*(q.prod*L6 z
     -((a:ℂ)*((n:ℂ)-1)-(n:ℂ)*((x:ℂ)+(y:ℂ)*I))
      *(q.prod*z.prod))):=by
  simp only [AO]
  linear_combination hsecond'+((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*I)*hfirst
 have hsign:‖((-1:ℂ))^(n-1)‖=1:=by
  rw [S2,norm_neg,norm_one,one_pow]
 have hnn:‖(n:ℂ)‖=(n:ℝ):=by simp
 have hana:‖(a:ℂ)‖=a:=by
  rw [Qe,RD,abs_of_nonneg (RR ha0)]
 have hPJ0:(0:ℝ)<=‖q.prod‖*‖z.prod‖:=by positivity
 have hPJ1:‖q.prod‖*‖z.prod‖<=1:=by
  have h1:‖q.prod‖<=1:=Gv q hq1
  have h2:‖z.prod‖<=1:=Gv z hz1
  nlinarith [S1 q.prod,S1 z.prod]
 have hstep1:(n:ℝ)*‖A8 a q 1
    +((n:ℂ)-1)*(a:ℂ)*((x:ℂ)+(y:ℂ)*I)*∫ t in (0:ℝ)..1,A8 a q t‖
   <=‖q.prod‖*‖z.prod‖*‖AO n a x y‖
    +a*((n:ℝ)/((n:ℝ)-1))*(1-(‖q.prod‖*‖z.prod‖)^2):=by
  have h:=congrArg norm hf1aq
  rw [S0,hnn,S0,hsign,one_mul] at h
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [S0,hana]
  have hmul:=RU hJ (RR ha0)
  linarith [hmul]
 have hgrow:=DU (n:=n) hn (a:=a) (x:=x) (y:=y) ha0 hxle
 have hcoll:‖q.prod‖*‖z.prod‖*‖AO n a x y‖
   +a*((n:ℝ)/((n:ℝ)-1))*(1-(‖q.prod‖*‖z.prod‖)^2)
   <=‖AO n a x y‖:=by
  have hc:2*(a*((n:ℝ)/((n:ℝ)-1)))<=‖AO n a x y‖:=by
   have he:2*(a*((n:ℝ)/((n:ℝ)-1)))=2*a*(n:ℝ)/((n:ℝ)-1):=by ring
   rw [he];exact hgrow
  have hcnn:(0:ℝ)<=a*((n:ℝ)/((n:ℝ)-1)):=by positivity
  exact C4 hPJ1 hcnn hc
 have htri3:(n:ℝ)<=‖AO n a x y‖
   +(n:ℝ)*(a^2*((n:ℝ)-1)
    *∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):=by
  have h:=RU htri (RR hnpos)
  linarith [h,hstep1,hcoll]
 have hWle:=Gf (n:=n) (y:=y) ha0 ha1 hn1 hxle (by linarith [hx2])
 simp only [M] at hα ⊢
 linarith [htri3,hWle,hα]
end Zx
namespace Zx
def Fi (a t:ℝ):ℝ:=a+(1-a^2)*t
def Fd (m:ℕ) (a:ℝ):ℝ:=∫ t in (0:ℝ)..1,Fi a t^m
abbrev Fj {a t:ℝ} (ha0:0<=a) (ha1:a<=1) (ht0:0<=t):0<=Fi a t:=by
 have hb:(0:ℝ)<=1-a^2:=by nlinarith
 simp only [Fi]
 positivity
abbrev Cb (a:ℝ) (m:ℕ):Continuous fun t:ℝ=>Fi a t^m:=by
 simp only [Fi]
 fun_prop
abbrev Gn {a t:ℝ} (ha0:0<=a) (ha1:a<=1) (ht0:0<=t) {v:ℂ}
  (hv:‖v‖<=1):‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖<=Fi a t:=by
 have hb:(0:ℝ)<=1-a^2:=by nlinarith
 have hcast:(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v
   =((a:ℝ):ℂ)+((t*(1-a^2):ℝ):ℂ)*v:=by push_cast;ring
 rw [hcast]
 refine (norm_add_le _ _).trans ?_
 rw [S0,Qe,Qe,RD,RD,
  abs_of_nonneg ha0,abs_of_nonneg (RW ht0 hb)]
 simp only [Fi]
 nlinarith [hv,S1 v,RW ht0 hb]
abbrev Iz {a t:ℝ} (ha0:0<=a) (ha1:a<=1) (ht0:0<=t):
  ∀(q:Multiset ℂ),(∀ v∈q,‖v‖<=1)->
   (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod
    <=Fi a t^q.card:=by
 intro q
 induction q using Multiset.induction_on with
 | empty=>intro _;simp
 | cons v s ih=>
  intro hq
  have hv:=hq v (R9 v s)
  have hs:∀ u∈s,‖u‖<=1:=fun u hu=>hq u (R8 hu)
  have hX0:0<=Fi a t:=Fj ha0 ha1 ht0
  have h3:0<=(s.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod:=
   Iv s _
  simp only [R6,Rc,R1,pow_succ]
  calc
   ‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖
     *(s.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod
    <=Fi a t*Fi a t^s.card:=
     mul_le_mul (Gn ha0 ha1 ht0 hv) (ih hs) h3 hX0
   _=Fi a t^s.card*Fi a t:=by ring
abbrev H8 {n:ℕ} {a:ℝ} (ha0:0<=a) (ha1:a<=1)
  {q:Multiset ℂ} (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1)
  (hstar:1<=∫ t in (0:ℝ)..1,
   (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod):
  1<=Fd (n-1) a:=by
 refine hstar.trans ?_
 rw [Fd]
 refine intervalIntegral.integral_mono_on (by norm_num)
  ((Ce a q).intervalIntegrable _ _)
  ((Cb a (n-1)).intervalIntegrable _ _) ?_
 intro u hu
 have h:=Iz ha0 ha1 hu.1 q hq1
 rwa [hqcard] at h
abbrev Fe (a:ℝ):
  Fd 4 a=a^4+2*a^3*(1-a^2)+2*a^2*(1-a^2)^2
   +a*(1-a^2)^3+(1-a^2)^4/5:=by
 have hderiv:∀ t:ℝ,HasDerivAt (fun s:ℝ=>
   a^4*s+2*a^3*(1-a^2)*s^2+2*a^2*(1-a^2)^2*s^3
    +a*(1-a^2)^3*s^4+(1-a^2)^4/5*s^5) (Fi a t^4) t:=by
  intro t
  have h1:HasDerivAt (fun s:ℝ=>a^4*s) (a^4*1) t:=
   (hasDerivAt_id' (x:=t)).const_mul _
  have h2:HasDerivAt (fun s:ℝ=>2*a^3*(1-a^2)*s^2)
    (2*a^3*(1-a^2)*(2*t)) t:=by
   simpa using (hasDerivAt_pow 2 t).const_mul (2*a^3*(1-a^2))
  have h3:HasDerivAt (fun s:ℝ=>2*a^2*(1-a^2)^2*s^3)
    (2*a^2*(1-a^2)^2*(3*t^2)) t:=by
   simpa using (hasDerivAt_pow 3 t).const_mul (2*a^2*(1-a^2)^2)
  have h4:HasDerivAt (fun s:ℝ=>a*(1-a^2)^3*s^4)
    (a*(1-a^2)^3*(4*t^3)) t:=by
   simpa using (hasDerivAt_pow 4 t).const_mul (a*(1-a^2)^3)
  have h5:HasDerivAt (fun s:ℝ=>(1-a^2)^4/5*s^5)
    ((1-a^2)^4/5*(5*t^4)) t:=by
   simpa using (hasDerivAt_pow 5 t).const_mul ((1-a^2)^4/5)
  have hval:Fi a t^4=a^4*1+2*a^3*(1-a^2)*(2*t)
    +2*a^2*(1-a^2)^2*(3*t^2)+a*(1-a^2)^3*(4*t^3)
    +(1-a^2)^4/5*(5*t^4):=by
   simp only [Fi]
   ring
  rw [hval]
  exact ((((h1.add h2).add h3).add h4).add h5)
 rw [Fd,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hderiv t)
  ((Cb a 4).intervalIntegrable _ _)]
 norm_num
abbrev Ff (a:ℝ):
  1-Fd 4 a=((1-a)^3*(1+a)/5)*(a^4-3*a^3+3*a+4):=by
 rw [Fe]
 ring
abbrev IR {a:ℝ} (ha0:0<a) (ha1:a<1):
  0<a^4-3*a^3+3*a+4:=by
 have hfactor:a^4-3*a^3+3*a+4
   =2+3*a+(1-a)*(2+2*a+a^2*(2-a)):=by ring
 have h1:(0:ℝ)<1-a:=by linarith
 have h2:(0:ℝ)<2-a:=by linarith
 rw [hfactor]
 positivity
abbrev Fg {a:ℝ} (ha0:0<a) (ha1:a<1):Fd 4 a<1:=by
 have haux:=IR ha0 ha1
 have h1:(0:ℝ)<1-a:=by linarith
 have h2:(0:ℝ)<1+a:=by linarith
 rw [← sub_pos,Ff]
 positivity
abbrev Ik {x:ℝ} (hx:0<=x) {m:ℕ} (hm0:1<=m) (hm4:m<=4):
  x^m<=1-(m:ℝ)/4+(m:ℝ)/4*x^4:=by
 interval_cases m
 ·
  have hpos:(0:ℝ)<=x^2+2*x+3:=by positivity
  norm_num
  nlinarith [RW (S5 (x-1)) hpos]
 ·
  norm_num
  nlinarith [S5 (x^2-1)]
 ·
  have hpos:(0:ℝ)<=3*x^2+2*x+1:=by positivity
  norm_num
  nlinarith [RW (S5 (x-1)) hpos]
 ·
  norm_num
abbrev Fh {a:ℝ} (ha0:0<a) (ha1:a<1) {m:ℕ} (hm0:1<=m) (hm4:m<=4):
  Fd m a<1:=by
 have hcont4:=Cb a 4
 have hcontm:=Cb a m
 have hmaj:Continuous fun t:ℝ=>1-(m:ℝ)/4+(m:ℝ)/4*Fi a t^4:=
  continuous_const.add (hcont4.const_mul _)
 have hint:(∫ t in (0:ℝ)..1,(1-(m:ℝ)/4+(m:ℝ)/4*Fi a t^4))
   =1-(m:ℝ)/4+(m:ℝ)/4*Fd 4 a:=by
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
   ((hcont4.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,Fd]
  simp
 have hle:Fd m a<=1-(m:ℝ)/4+(m:ℝ)/4*Fd 4 a:=by
  rw [Fd,← hint]
  refine intervalIntegral.integral_mono_on (by norm_num) (hcontm.intervalIntegrable _ _)
   (hmaj.intervalIntegrable _ _) ?_
  intro u hu
  exact Ik (Fj (RR ha0) (RR ha1) hu.1) hm0 hm4
 have h4:=Fg ha0 ha1
 have hmpos:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm0
 nlinarith [hle,h4,hmpos]
abbrev Fk {n:ℕ} (hn:2<=n) (hn5:n<=5) {a:ℝ}
  (ha0:0<a) (ha1:a<1) {q:Multiset ℂ}
  (hqcard:q.card=n-1) (hq1:∀ v∈q,‖v‖<=1)
  (hstar:1<=∫ t in (0:ℝ)..1,
   (q.map (fun v=>‖(a:ℂ)+(t:ℂ)*(1-(a:ℂ)^2)*v‖)).prod):
  False:=by
 have h1:=H8 (n:=n) (RR ha0) (RR ha1) hqcard hq1 hstar
 have h2:=Fh ha0 ha1 (m:=n-1) (by omega) (by omega)
 linarith
end Zx
namespace Zx
open MeasureTheory
variable {n:ℕ} {a x t α:ℝ}
abbrev Aj (a x:ℝ) (ht0:0<=t) (ht1:t<=1):
  Ah a x t<=1+(1-a^2)*(-1+(2-QQ (a*x) (a^2) 1)*t):=by
 have hid:1+(1-a^2)*(-1+(2-QQ (a*x) (a^2) 1)*t)-Ah a x t
   =(1-a^2)^2*(t-t^2):=by
  simp only [Ah,QQ];ring
 nlinarith [RW (S5 (1-a^2)) (RW ht0 (S6.2 ht1))]
abbrev Al (hn:2<=n) (hx:x^2<=1) (hα:α=M n*(1-a^2)/2)
  (ht0:0<=t) (ht1:t<=1):
  Ah a x t^(((n:ℝ)-1)/2)
   <=Real.exp (α*(-1+(2-QQ (a*x) (a^2) 1)*t)):=by
 have hM:(0:ℝ)<M n:=Ad hn
 have he:(0:ℝ)<=((n:ℝ)-1)/2:=by simp only [M] at hM;linarith
 set y:ℝ:=(1-a^2)*(-1+(2-QQ (a*x) (a^2) 1)*t) with hy
 have h1:Ah a x t<=Real.exp y:=by
  refine RS (Aj a x ht0 ht1) ?_
  have:=Ru y
  linarith
 have h2:Ah a x t^(((n:ℝ)-1)/2)<=Real.exp y^(((n:ℝ)-1)/2):=
  RE (Ak hx a t) h1 he
 refine h2.trans_eq ?_
 rw [← Real.exp_mul]
 congr 1
 simp only [M] at hα
 rw [hy,hα]
 ring
abbrev HQ (hn:2<=n) (hx:x^2<=1) (hα:α=M n*(1-a^2)/2)
  (hpolar:1<=∫ t in (0:ℝ)..1,Ah a x t^(((n:ℝ)-1)/2)):
  1<=∫ t in (0:ℝ)..1,Real.exp (α*(-1+(2-QQ (a*x) (a^2) 1)*t)):=by
 have hM:(0:ℝ)<M n:=Ad hn
 have he:(0:ℝ)<=((n:ℝ)-1)/2:=by simp only [M] at hM;linarith
 have hc1:Continuous fun t:ℝ=>Ah a x t^(((n:ℝ)-1)/2):=
  (Cg he).comp (C8 a x)
 have hc2:Continuous fun t:ℝ=>
   Real.exp (α*(-1+(2-QQ (a*x) (a^2) 1)*t)):=by fun_prop
 refine hpolar.trans (intervalIntegral.integral_mono_on (by norm_num)
  (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) ?_)
 intro u hu
 exact Al hn hx hα hu.1 hu.2
end Zx
namespace Zx
open Real Set Filter
private lemma Ge {f g:ℝ->ℝ} (hd:∀ z,HasDerivAt f (g z) z)
  (h0:f 0=0) (hg:∀ z,0<=z->0<=g z) {y:ℝ} (hy:0<=y):0<=f y:=by
 have hmono:MonotoneOn f (Ici 0):=by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
   (fun z _=>(hd z).continuousAt.continuousWithinAt)
   (fun z hz=>(hd z).differentiableAt.differentiableWithinAt) (fun z hz=>?_)
  rw [(hd z).deriv]
  rw [interior_Ici] at hz
  exact hg z (RR hz)
 simpa [h0] using hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
private lemma IN {y:ℝ} (hy:0<=y):1+y+y^2/2<=exp y:=by
 suffices 0<=exp y-1-y-y^2/2 by linarith
 refine Ge (f:=fun t=>exp t-1-t-t^2/2)
  (g:=fun t=>exp t-1-t) (fun t=>?_) (by norm_num) (fun t ht=>?_) hy
 ·
  exact ((((hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).sub
   ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by norm_num)
 ·
  linarith [add_one_le_exp t]
private def Sf (u₃ u₂ u₁ u₀ v₄ v₃ v₂ v₁ v₀ w₃ w₂ w₁ w₀ y:ℝ):ℝ:=
 exp (2*y)*(u₃*y^3+u₂*y^2+u₁*y+u₀)
  -exp y*(v₄*y^4+v₃*y^3+v₂*y^2+v₁*y+v₀)
  -(w₃*y^3+w₂*y^2+w₁*y+w₀)
private lemma DX (u₃ u₂ u₁ u₀ v₄ v₃ v₂ v₁ v₀ w₃ w₂ w₁ w₀ y:ℝ):
  HasDerivAt (fun t:ℝ=>Sf u₃ u₂ u₁ u₀ v₄ v₃ v₂ v₁ v₀ w₃ w₂ w₁ w₀ t)
   (Sf (2*u₃) (2*u₂+3*u₃) (2*u₁+2*u₂) (2*u₀+u₁)
    v₄ (v₃+4*v₄) (v₂+3*v₃) (v₁+2*v₂) (v₀+v₁)
    0 (3*w₃) (2*w₂) w₁ y) y:=by
 simp only [Sf]
 have he2:HasDerivAt (fun t:ℝ=>exp (2*t)) (exp (2*y)*2) y:=
  ((hasDerivAt_id' y).const_mul (2:ℝ)).exp.congr_deriv (by ring)
 have he1:HasDerivAt (fun t:ℝ=>exp t) (exp y) y:=hasDerivAt_exp y
 have hu:HasDerivAt (fun t:ℝ=>u₃*t^3+u₂*t^2+u₁*t+u₀)
   (3*u₃*y^2+2*u₂*y+u₁) y:=by
  have h:=((((hasDerivAt_pow 3 y).const_mul u₃).add
   ((hasDerivAt_pow 2 y).const_mul u₂)).add ((hasDerivAt_id' y).const_mul u₁)).add_const u₀
  refine h.congr_deriv ?_
  norm_num
  ring
 have hv:HasDerivAt (fun t:ℝ=>v₄*t^4+v₃*t^3+v₂*t^2+v₁*t+v₀)
   (4*v₄*y^3+3*v₃*y^2+2*v₂*y+v₁) y:=by
  have h:=(((((hasDerivAt_pow 4 y).const_mul v₄).add
   ((hasDerivAt_pow 3 y).const_mul v₃)).add
   ((hasDerivAt_pow 2 y).const_mul v₂)).add ((hasDerivAt_id' y).const_mul v₁)).add_const v₀
  refine h.congr_deriv ?_
  norm_num
  ring
 have hw:HasDerivAt (fun t:ℝ=>w₃*t^3+w₂*t^2+w₁*t+w₀)
   (3*w₃*y^2+2*w₂*y+w₁) y:=by
  have h:=((((hasDerivAt_pow 3 y).const_mul w₃).add
   ((hasDerivAt_pow 2 y).const_mul w₂)).add ((hasDerivAt_id' y).const_mul w₁)).add_const w₀
  refine h.congr_deriv ?_
  norm_num
  ring
 exact (((he2.mul hu).sub (he1.mul hv)).sub hw).congr_deriv (by ring)
private lemma L5 (y:ℝ) (hy:0<=y):
  0<=Sf 256 512 (-512) 2560 1 32 352 1600 2504 0 0 0 0 y:=by
 have:(1+y+y^2/2)*(256*y^3+512*y^2-512*y+2560)
   <=exp y*(256*y^3+512*y^2-512*y+2560):=by
  grw [IN hy]
  nlinarith [S5 (y-1),S4 hy 3,S5 y]
 have:(0:ℝ)<=56+448*y+928*y^2+480*y^3+511*y^4+128*y^5:=by
  nlinarith [S4 hy 5,S4 hy 4,S4 hy 3,S5 y,hy]
 have h3:(0:ℝ)<=exp y*(256*y^3+512*y^2-512*y+2560)
   -(2504+1600*y+352*y^2+32*y^3+1*y^4):=by nlinarith
 calc
  _<=_:=RW (exp_pos y).le h3
  _=_:=by
    simp only [Sf,two_mul,exp_add]
    ring
private lemma L4 (y:ℝ) (hy:0<=y):
  0<=Sf 128 64 (-320) 1440 1 28 268 1064 1440 0 0 0 0 y:=by
 refine Ge (g:=Sf 256 512 (-512) 2560 1 32 352 1600 2504 0 0 0 0)
  (fun z=>?_) ?_ L5 hy
 ·
  exact (DX 128 64 (-320) 1440 1 28 268 1064 1440 0 0 0 0 z).congr_deriv
   (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma L3 (y:ℝ) (hy:0<=y):
  0<=Sf 64 (-64) (-96) 768 1 24 196 672 768 0 0 0 0 y:=by
 refine Ge (g:=Sf 128 64 (-320) 1440 1 28 268 1064 1440 0 0 0 0)
  (fun z=>?_) ?_ L4 hy
 ·
  exact (DX 64 (-64) (-96) 768 1 24 196 672 768 0 0 0 0 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma L2 (y:ℝ) (hy:0<=y):
  0<=Sf 32 (-80) 32 368 1 20 136 400 368 0 0 0 0 y:=by
 refine Ge (g:=Sf 64 (-64) (-96) 768 1 24 196 672 768 0 0 0 0)
  (fun z=>?_) ?_ L3 hy
 ·
  exact (DX 32 (-80) 32 368 1 20 136 400 368 0 0 0 0 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma L1 (y:ℝ) (hy:0<=y):
  0<=Sf 16 (-64) 80 144 1 16 88 224 144 0 0 0 0 y:=by
 refine Ge (g:=Sf 32 (-80) 32 368 1 20 136 400 368 0 0 0 0)
  (fun z=>?_) ?_ L2 hy
 ·
  exact (DX 16 (-64) 80 144 1 16 88 224 144 0 0 0 0 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma L0 (y:ℝ) (hy:0<=y):
  0<=Sf 8 (-44) 84 30 1 12 52 120 24 0 0 0 6 y:=by
 refine Ge (g:=Sf 16 (-64) 80 144 1 16 88 224 144 0 0 0 0)
  (fun z=>?_) ?_ L1 hy
 ·
  exact (DX 8 (-44) 84 30 1 12 52 120 24 0 0 0 6 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma KZ (y:ℝ) (hy:0<=y):
  0<=Sf 4 (-28) 70 (-20) 1 8 28 64 (-40) 0 0 6 20 y:=by
 refine Ge (g:=Sf 8 (-44) 84 30 1 12 52 120 24 0 0 0 6)
  (fun z=>?_) ?_ L0 hy
 ·
  exact (DX 4 (-28) 70 (-20) 1 8 28 64 (-40) 0 0 6 20 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma KY (y:ℝ) (hy:0<=y):
  0<=Sf 2 (-17) 52 (-36) 1 4 16 32 (-72) 0 3 20 36 y:=by
 refine Ge (g:=Sf 4 (-28) 70 (-20) 1 8 28 64 (-40) 0 0 6 20)
  (fun z=>?_) ?_ KZ hy
 ·
  exact (DX 2 (-17) 52 (-36) 1 4 16 32 (-72) 0 3 20 36 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma KX (y:ℝ) (hy:0<=y):
  0<=Sf 1 (-10) 36 (-36) 1 0 16 0 (-72) 1 10 36 36 y:=by
 refine Ge (g:=Sf 2 (-17) 52 (-36) 1 4 16 32 (-72) 0 3 20 36)
  (fun z=>?_) ?_ KY hy
 ·
  exact (DX 1 (-10) 36 (-36) 1 0 16 0 (-72) 1 10 36 36 z).congr_deriv (by grind [Sf])
 ·
  simp only [Sf]
  norm_num
private lemma AG (h:ℝ):
  Sf 1 (-10) 36 (-36) 1 0 16 0 (-72) 1 10 36 36 (2*h)
  =16*exp h^2*(h^4*sinh h^2-(h^2+9)*(h*cosh h-sinh h)^2):=by
 have:exp h≠0:=(exp_pos h).ne'
 have e4:exp (2*(2*h))=exp h^4:=by simp [←exp_nat_mul];ring
 have e2:exp (2*h)=exp h^2:=by simp [←exp_nat_mul]
 simp only [Sf,sinh_eq,cosh_eq,e4,e2,exp_neg]
 field_simp
 ring
abbrev KJ {h:ℝ} (hh:0<=h):
  (h^2+9)*(h*cosh h-sinh h)^2<=h^4*sinh h^2:=by
 have h0:=KX (2*h) (by linarith)
 rw [AG] at h0
 have:(0:ℝ)<16*exp h^2:=by positivity
 nlinarith
private lemma KH {h:ℝ} (hh:0<=h):sinh h<=h*cosh h:=by
 have:0<=h*cosh h-sinh h:=by
  refine Ge (f:=fun t=>t*cosh t-sinh t) (g:=fun t=>t*sinh t)
   (fun t=>?_) (by simp) (fun t ht=>RW ht (sinh_nonneg_iff.2 ht)) hh
  exact (((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv
   (by ring)
 linarith
abbrev KO {h:ℝ} (hh:0<=h):
  sqrt (h^2+9)*(h*cosh h-sinh h)<=h^2*sinh h:=by
 have:(0:ℝ)<=h^2*sinh h:=RW (S5 h) (sinh_nonneg_iff.2 hh)
 have:(0:ℝ)<=sqrt (h^2+9)*(h*cosh h-sinh h):=
  RW (sqrt_nonneg _) (by linarith [KH hh])
 have:(sqrt (h^2+9)*(h*cosh h-sinh h))^2<=(h^2*sinh h)^2:=by
  convert KJ hh
  ·
   rw [mul_pow,sq_sqrt (by positivity)]
  ·
    ring
 nlinarith
abbrev Fb {h:ℝ} (hh:0<h):
  log (sinh h/h)<=sqrt (h^2+9)-3:=by
 set ψ:ℝ->ℝ:=fun z=>sqrt (z^2+9)-3-(log (sinh z)-log z) with hψdef
 have hderiv:∀ z:ℝ,0<z->
   HasDerivAt ψ (z/sqrt (z^2+9)-(cosh z/sinh z-1/z)) z:=by
  intro z hz
  have hsinh:sinh z≠0:=RY (sinh_pos_iff.2 hz)
  apply HasDerivAt.sub
  ·
   have h:=(((hasDerivAt_pow 2 z).add_const 9).sqrt (RY (by positivity))).sub_const 3
   refine h.congr_deriv ?_
   field_simp
   ring
  ·
   exact (((hasDerivAt_sinh z).log hsinh).sub
    ((hasDerivAt_id' z).log (RY hz))).congr_deriv (by field_simp)
 have hmono:MonotoneOn ψ (Ioi 0):=by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
   (fun z hz=>(hderiv z hz).continuousAt.continuousWithinAt)
   (fun z hz=>(hderiv z (by rwa [interior_Ioi] at hz)).differentiableAt.differentiableWithinAt)
   (fun z hz=>?_)
  rw [interior_Ioi,mem_Ioi] at hz
  rw [(hderiv z hz).deriv,S6,div_sub_div _ _ (RY (sinh_pos_iff.2 hz))
   (RY hz),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [KO (RR hz)]
 have hslope:Tendsto (fun z=>sinh z/z) (nhdsWithin 0 {(0:ℝ)}ᶜ) (nhds 1):=by
  simpa [slope_fun_def,div_eq_inv_mul,hasDerivAt_iff_tendsto_slope] using hasDerivAt_sinh 0
 have hlog:Tendsto ψ (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
  have hsub:nhdsWithin (0:ℝ) (Ioi 0)<=nhdsWithin 0 {(0:ℝ)}ᶜ:=
   nhdsWithin_mono _ (fun z hz=>RY hz)
  have h1:Tendsto (fun z=>log (sinh z/z)) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
   simpa [QO] using (continuousAt_log one_ne_zero).tendsto.comp
    (hslope.mono_left hsub)
  have h2:Tendsto (fun z:ℝ=>sqrt (z^2+9)-3)
    (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
   have h9:sqrt (9:ℝ)=3:=by
    rw [show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num:(0:ℝ)<=3)]
   have hc:ContinuousAt (fun z=>sqrt (z^2+9)-3) 0:=by fun_prop
   simpa [ContinuousWithinAt,h9] using hc.continuousWithinAt (s:=Ioi (0:ℝ))
  have heq:∀ᶠ z:ℝ in nhdsWithin 0 (Ioi 0),
    ψ z=(sqrt (z^2+9)-3)-log (sinh z/z):=by
   filter_upwards [self_mem_nhdsWithin] with z hz
   rw [hψdef,log_div (RY (sinh_pos_iff.2 hz)) (RY hz)]
  simpa [tendsto_congr' heq] using h2.sub h1
 have hev:∀ᶠ z:ℝ in nhdsWithin 0 (Ioi 0),ψ z<=ψ h:=by
  have hmem:Ioo (0:ℝ) h∈nhdsWithin (0:ℝ) (Ioi 0):=
   mem_nhdsGT_iff_exists_Ioo_subset.2 (Exists.intro h (And.intro (mem_Ioi.2 hh) subset_rfl))
  filter_upwards [hmem] with z hz
  exact hmono (mem_Ioi.2 hz.1) (mem_Ioi.2 hh) (RR hz.2)
 have h0:(0:ℝ)<=ψ h:=le_of_tendsto hlog hev
 have:(0:ℝ)<sinh h/h:=RQ (sinh_pos_iff.2 hh) hh
 rw [hψdef] at h0
 rw [log_div (RY (sinh_pos_iff.2 hh)) (RY hh)]
 linarith
abbrev KI {h:ℝ} (hh:0<=h):
  sinh h<=h*exp (sqrt (h^2+9)-3):=by
 rcases eq_or_lt_of_le hh with rfl | hpos
 ·
  simp
 ·
  have hd:(0:ℝ)<sinh h/h:=RQ (sinh_pos_iff.2 hpos) hpos
  grw [←(log_le_iff_le_exp hd).1 (Fb hpos)]
  field_simp
  simp
end Zx
namespace Zx
open MeasureTheory Real
variable {α B c:ℝ}
abbrev Ea (hc:c≠0) (a b:ℝ):
  (∫ t in a..b,exp (c*t))=(exp (c*b)-exp (c*a))/c:=by
 have h:=intervalIntegral.integral_comp_mul_left (a:=a) (b:=b) (fun y:ℝ=>exp y) hc
 rw [h,integral_exp]
 simp only [smul_eq_mul]
 field_simp
abbrev E8 (hα:0<α) (hB:B<2):
  (∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t)))
   =exp (-(α*B/2))*(sinh (α*(2-B)/2)/(α*(2-B)/2)):=by
 have hkpos:0<α*(2-B):=by
  have:0<2-B:=by linarith
  positivity
 have hrw:∀ t:ℝ,α*(-1+(2-B)*t)= -α+α*(2-B)*t:=by
  intro t;ring
 simp only [hrw,Rv]
 rw [intervalIntegral.integral_const_mul,Ea hkpos.ne' 0 1]
 simp only [mul_zero,Real.exp_zero]
 have hEF:exp (-(α*B/2))=exp (-α)*exp (α*(2-B)/2):=by
  rw [← Rv];congr 1;ring
 have hsq:exp (α*(2-B)*1)=exp (α*(2-B)/2)*exp (α*(2-B)/2):=by
  rw [← Rv];congr 1;ring
 have hneg:exp (-(α*(2-B)/2))=(exp (α*(2-B)/2))⁻¹:=Ry _
 have hF:exp (α*(2-B)/2)≠0:=(Rz _).ne'
 rw [Real.sinh_eq,hEF,hsq,hneg]
 field_simp
abbrev E9 (hα:0<α) (hB:B<2):
  (∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t)))
   =(exp (α*(1-B))-exp (-α))/(α*(2-B)):=by
 have hkpos:0<α*(2-B):=by
  have:0<2-B:=by linarith
  positivity
 have hrw:∀ t:ℝ,α*(-1+(2-B)*t)= -α+α*(2-B)*t:=by
  intro t;ring
 simp only [hrw,Rv]
 rw [intervalIntegral.integral_const_mul,Ea hkpos.ne' 0 1]
 simp only [mul_zero,Real.exp_zero]
 have hsum:exp (-α)*exp (α*(2-B)*1)=exp (α*(1-B)):=by
  rw [← Rv];congr 1;ring
 rw [← hsum]
 field_simp
abbrev Bv (hα:0<α)
  (hlt:1<=∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t))):B<2:=by
 by_contra hcon
 rw [not_lt] at hcon
 have hmono:(∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t)))
   <=∫ _t in (0:ℝ)..1,exp (-α):=by
  refine intervalIntegral.integral_mono_on (by norm_num)
   ((by fun_prop:Continuous fun t:ℝ=>
    exp (α*(-1+(2-B)*t))).intervalIntegrable _ _)
   ((by fun_prop:Continuous fun _:ℝ=>exp (-α)).intervalIntegrable _ _) ?_
  intro u hu
  refine Rw.2 ?_
  nlinarith [RW (RW hα.le hu.1) (S6.2 hcon)]
 have hval:(∫ _t in (0:ℝ)..1,exp (-α))=exp (-α):=by simp
 have hone:exp (-α)<1:=by
  rw [Real.exp_lt_one_iff];linarith
 rw [hval] at hmono
 linarith
abbrev Bt (hα:0<α) (hB0:0<=B)
  (hlt:1<=∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t))):B<=α/(3+α):=by
 have hB2:B<2:=Bv hα hlt
 rw [E8 hα hB2] at hlt
 set u:ℝ:=α*B/2 with hudef
 set h:ℝ:=α*(2-B)/2 with hhdef
 have hhpos:0<h:=by
  rw [hhdef]
  have:0<2-B:=by linarith
  positivity
 have hu0:0<=u:=by rw [hudef];positivity
 have h1:exp u<=sinh h/h:=by
  rw [Ry,inv_mul_eq_div,le_div_iff₀ (Rz u)] at hlt
  linarith
 have h2:u<=Real.log (sinh h/h):=by
  rw [← Real.log_exp u]
  exact RB (Rz u) h1
 have h3:u<=Real.sqrt (h^2+9)-3:=h2.trans (Fb hhpos)
 have hhu:h=α-u:=by rw [hhdef,hudef];ring
 have hsq:Real.sqrt (h^2+9)^2=h^2+9:=RI (by positivity)
 have h4:(u+3)^2<=h^2+9:=by
  have hnn:(0:ℝ)<=u+3:=by linarith
  nlinarith [h3,hsq,RJ (h^2+9)]
 have h5:u*(6+2*α)<=α^2:=by rw [hhu] at h4;nlinarith [h4]
 rw [le_div_iff₀ (by linarith:(0:ℝ)<3+α)]
 rw [hudef] at h5
 nlinarith [h5,hα]
abbrev F4 (hα:0<α) (hB1:B<=1)
  (hlt:1<=∫ t in (0:ℝ)..1,exp (α*(-1+(2-B)*t))):
  Real.log α<=α*(1-B):=by
 have hB2:B<2:=by linarith
 rw [E9 hα hB2] at hlt
 have hden:(0:ℝ)<α*(2-B):=by
  have:(0:ℝ)<2-B:=by linarith
  positivity
 rw [le_div_iff₀ hden,one_mul] at hlt
 have hge:α<=α*(2-B):=by nlinarith
 have hlt':α<exp (α*(1-B)):=by
  have:=Rz (-α)
  linarith
 exact (Real.log_le_iff_le_exp hα).2 hlt'.le
end Zx
namespace Zx
open MeasureTheory
variable {n:ℕ} {a x α:ℝ}
abbrev FF (hn:2<=n) (hα:α=M n*(1-a^2)/2):
  a*x=1-QQ (a*x) (a^2) 1/2-α/M n:=by
 have hM:M n≠0:=(Ad hn).ne'
 simp only [QQ,hα]
 field_simp
 ring
abbrev BQ (hn:2<=n) (hα:α=M n*(1-a^2)/2) (hα0:0<α)
  (hbeta:QQ (a*x) (a^2) 1<=α/(3+α)):c n α<=a*x:=by
 rw [FF hn hα]
 simp only [c]
 have h3:(0:ℝ)<3+α:=by linarith
 have:α/(2*(3+α))=(α/(3+α))/2:=by field_simp
 rw [this]
 linarith
abbrev Dp (hn:2<=n) (hx:x^2<=1)
  (hα:α=M n*(1-a^2)/2) (hα0:0<α)
  (hbeta:QQ (a*x) (a^2) 1<=α/(3+α)):c n α^2<=A n α:=by
 have hcpos:0<c n α:=BT hn hα0.le (Bc hn hα)
 have hcle:c n α<=a*x:=BQ hn hα hα0 hbeta
 rw [A0 hn hα]
 nlinarith [hcpos,hcle,S5 a,S5 x]
abbrev KW (hn:5<=n) (hx:x^2<=1)
  (hα:α=M n*(1-a^2)/2) (hα0:0<α)
  (hbeta:QQ (a*x) (a^2) 1<=α/(3+α))
  (h1le:1<=QQ (a*x) (a^2) 1/(2*α*(1-QQ (a*x) (a^2) 1))
   +QQ (a*x) (a^2) 1/(4*α)
   +1/(2*M n)
   +QQ (a*x) (a^2) 1/(4*α*M n)
   +(a^2)^2*n*M n*((n:ℝ)-2)*QQ (a*x) (a^2) 1/(4*α)
    *∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2)):
  1<=R n α:=by
 have hn2:2<=n:=by omega
 have hM:(0:ℝ)<M n:=Ad hn2
 have h3:(0:ℝ)<3+α:=by linarith
 have hA:A n α=a^2:=A0 hn2 hα
 set B1:ℝ:=QQ (a*x) (a^2) 1 with hB1
 have hfeas:(a*x)^2<=a^2:=by nlinarith [S5 a,S5 x]
 have hB0:0<=B1:=Aq hfeas 1
 have hkey:B1*(3+α)<=α:=by
  rw [← le_div_iff₀ h3];exact hbeta
 have hB1lt:B1<1:=by nlinarith [hα0,hB0]
 have t1:B1/(2*α*(1-B1))<=1/6:=by
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [hkey,hB0,hα0]
 have t2:B1/(4*α)<=1/(4*(3+α)):=by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hkey]
 have t4:B1/(4*α*M n)<=1/(4*M n*(3+α)):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey,hM]
 have hcle:c n α<=a*x:=BQ hn2 hα hα0 hbeta
 have hr:(0:ℝ)<=((n:ℝ)-4)/2:=by
  have:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  linarith
 have hI:(∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2))
   <=∫ t in (0:ℝ)..1,t^3*QQ (c n α) (a^2) t^(((n:ℝ)-4)/2):=
  E2 hcle hfeas hr 3
 have hInn:(0:ℝ)<=∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2):=by
  refine intervalIntegral.integral_nonneg (by norm_num) ?_
  intro u hu
  exact RW (S4 hu.1 3) (RH (Aq hfeas u) _)
 have hpre:(0:ℝ)<=(a^2)^2*n*M n*((n:ℝ)-2):=by
  have:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  have h2:(0:ℝ)<=(n:ℝ)-2:=by linarith
  positivity
 have t5:(a^2)^2*n*M n*((n:ℝ)-2)*B1/(4*α)
    *(∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2))
   <=A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))
    *∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2):=by
  have hcoef:(a^2)^2*n*M n*((n:ℝ)-2)*B1/(4*α)
    <=A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α)):=by
   rw [hA,div_le_div_iff₀ (by linarith) (by linarith)]
   nlinarith [hkey,hpre]
  have hstep1:(a^2)^2*n*M n*((n:ℝ)-2)*B1/(4*α)
     *(∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2))
    <=A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))
     *(∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2)):=
   RV hcoef hInn
  refine hstep1.trans ?_
  have hcnn:(0:ℝ)<=A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α)):=by
   rw [hA];positivity
  refine RU ?_ hcnn
  simpa only [Av,hA] using hI
 rw [R]
 linarith
end Zx
namespace Zx
open MeasureTheory
variable {n:ℕ} {a x t α:ℝ}
abbrev Ki {P Q p:ℝ} (hP:0<=P) (hPQ:0<P+Q) (hp:1<=p):
  (P+Q)^p<=P^p+p*Q*(P+Q)^(p-1):=by
 have hθ:(0:ℝ)<=P/(P+Q):=div_nonneg hP hPQ.le
 have hb:=one_add_mul_self_le_rpow_one_add (s:=P/(P+Q)-1) (by linarith) hp
 rw [show (1:ℝ)+(P/(P+Q)-1)=P/(P+Q) by ring] at hb
 have hpow:(0:ℝ)<(P+Q)^p:=Real.rpow_pos_of_pos hPQ p
 have hfrac:(P/(P+Q))^p*(P+Q)^p=P^p:=by
  rw [← Real.mul_rpow hθ hPQ.le]
  congr 1
  field_simp
 have hsub:(P+Q)^(p-1)=(P+Q)^p/(P+Q):=by
  rw [Real.rpow_sub hPQ,Real.rpow_one]
 have key:(P+Q)^p-p*Q*((P+Q)^p/(P+Q))<=P^p:=by
  calc
   (P+Q)^p-p*Q*((P+Q)^p/(P+Q))
    =(1+p*(P/(P+Q)-1))*(P+Q)^p:=by
     field_simp
     ring
   _<=(P/(P+Q))^p*(P+Q)^p:=RV hb hpow.le
   _=P^p:=hfrac
 rw [hsub]
 linarith
abbrev Hb (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (ht0:0<=t) (ht1:t<=1):0<1-a*x*t:=by
 rcases le_or_gt x 0 with h | h
 ·
  nlinarith [RW ht0 (RW ha.le (neg_nonneg.2 h))]
 ·
  have hx1:x<=1:=by nlinarith
  have h1:a*x*t<=a*x*1:=
   RU ht1 (RX ha h).le
  nlinarith [h1]
abbrev By (hn:5<=n) (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (ht0:0<=t) (ht1:t<=1):
  QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)
   <=(1-a*x*t)^((n:ℝ)-2)
    +((n:ℝ)-2)/2*(a^2*t^2*(1-x^2))
     *QQ (a*x) (a^2) t^(((n:ℝ)-4)/2):=by
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hy:(0:ℝ)<1-a*x*t:=Hb ha ha1 hx ht0 ht1
 have hP:(0:ℝ)<=(1-a*x*t)^2:=S5 _
 have hQ:(0:ℝ)<=a^2*t^2*(1-x^2):=by
  have:(0:ℝ)<=1-x^2:=by linarith
  positivity
 have hsum:QQ (a*x) (a^2) t
   =(1-a*x*t)^2+a^2*t^2*(1-x^2):=by
  rw [Am];ring
 have hPQ:(0:ℝ)<(1-a*x*t)^2+a^2*t^2*(1-x^2):=by positivity
 have hp:(1:ℝ)<=((n:ℝ)-2)/2:=by linarith
 have hb:=Ki hP hPQ hp
 rw [← hsum] at hb
 have hchord:((1-a*x*t)^2:ℝ)^(((n:ℝ)-2)/2)
   =(1-a*x*t)^((n:ℝ)-2):=by
  rw [← RG (1-a*x*t) 2,← RF hy.le]
  congr 1
  push_cast
  ring
 have hexp:((n:ℝ)-2)/2-1=((n:ℝ)-4)/2:=by ring
 rw [hchord,hexp] at hb
 exact hb
abbrev E4 (hn:5<=n) (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (hax:0<a*x):
  (∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2))
   <=1/((a*x)^2*(((n:ℝ)-1)*(n:ℝ)))
    +((n:ℝ)-2)/2*(a^2*(1-x^2))
     *∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2):=by
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hs:(0:ℝ)<(n:ℝ)-2:=by linarith
 have hr2:(0:ℝ)<=((n:ℝ)-2)/2:=by linarith
 have hr4:(0:ℝ)<=((n:ℝ)-4)/2:=by linarith
 have haxle:a*x<=1:=by nlinarith [S5 (x-1),S5 (x+1),ha.le]
 have hc1:Continuous fun t:ℝ=>t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2):=by
  simpa using Cc (a*x) (a^2) 1 hr2
 have hc2:Continuous fun t:ℝ=>t*(1-a*x*t)^((n:ℝ)-2):=
  (by fun_prop:Continuous fun t:ℝ=>t).mul
   ((Cg hs.le).comp (by fun_prop))
 have hc3:Continuous fun t:ℝ=>
   ((n:ℝ)-2)/2*(a^2*(1-x^2))
    *(t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2)):=
  (Cc (a*x) (a^2) 3 hr4).const_mul _
 have hstep:(∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2))
   <=(∫ t in (0:ℝ)..1,t*(1-a*x*t)^((n:ℝ)-2))
    +∫ t in (0:ℝ)..1,((n:ℝ)-2)/2*(a^2*(1-x^2))
      *(t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2)):=by
  rw [← intervalIntegral.integral_add (hc2.intervalIntegrable _ _)
   (hc3.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
   ((hc2.add hc3).intervalIntegrable _ _) ?_
  intro u hu
  have h:=By hn ha ha1 hx hu.1 hu.2
  have hu0:(0:ℝ)<=u:=hu.1
  nlinarith [h,hu0,RH (Aq (by nlinarith [S5 a]:
   (a*x)^2<=a^2) u) (((n:ℝ)-4)/2)]
 refine hstep.trans ?_
 rw [intervalIntegral.integral_const_mul]
 gcongr
 have hrest:(∫ t in (0:ℝ)..1,t*(1-a*x*t)^((n:ℝ)-2))
   <=∫ t in (0:ℝ)..1/(a*x),t*(1-a*x*t)^((n:ℝ)-2):=by
  have hone:(1:ℝ)<=1/(a*x):=by rw [le_div_iff₀ hax];linarith
  have hadd:(∫ t in (0:ℝ)..1,t*(1-a*x*t)^((n:ℝ)-2))
    +(∫ t in (1:ℝ)..1/(a*x),t*(1-a*x*t)^((n:ℝ)-2))
    =∫ t in (0:ℝ)..1/(a*x),t*(1-a*x*t)^((n:ℝ)-2):=
   intervalIntegral.integral_add_adjacent_intervals
    (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have hnn:(0:ℝ)<=∫ t in (1:ℝ)..1/(a*x),t*(1-a*x*t)^((n:ℝ)-2):=by
   refine intervalIntegral.integral_nonneg hone ?_
   intro u hu
   have:(0:ℝ)<=1-a*x*u:=by
    have:=hu.2
    rw [le_div_iff₀ hax] at this
    linarith
   exact RW (by linarith [hu.1]) (RH this _)
  linarith
 refine hrest.trans_eq ?_
 rw [E5 hs hax]
 congr 1
 ring
abbrev H9 (hn:5<=n) (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (hα:α=M n*(1-a^2)/2) (hα0:0<α)
  (hB1lt:QQ (a*x) (a^2) 1<1)
  (horigin:2*α+a*x<=(1-x^2)/(2*M n)
   +a^2*n*M n*∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):
  1<=QQ (a*x) (a^2) 1/(2*α*(1-QQ (a*x) (a^2) 1))
   +QQ (a*x) (a^2) 1/(4*α)
   +1/(2*M n)
   +QQ (a*x) (a^2) 1/(4*α*M n)
   +(a^2)^2*n*M n*((n:ℝ)-2)*QQ (a*x) (a^2) 1/(4*α)
    *∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2):=by
 have hn2:2<=n:=by omega
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hM:(0:ℝ)<M n:=Ad hn2
 have hMn:M n=(n:ℝ)-1:=rfl
 set B1:ℝ:=QQ (a*x) (a^2) 1 with hB1def
 set I3:ℝ:=∫ t in (0:ℝ)..1,t^3*QQ (a*x) (a^2) t^(((n:ℝ)-4)/2) with hI3def
 have hB1eq:B1=1-2*(a*x)+a^2:=by rw [hB1def,Ar]
 have hax:0<a*x:=by nlinarith [S5 a]
 have hxpos:0<x:=by nlinarith [hax,ha]
 have hxsq:1-B1<=x^2:=by rw [hB1eq];nlinarith [S5 (x-a)]
 have hx2pos:(0:ℝ)<x^2:=by positivity
 have hinv:1/x^2<=1/(1-B1):=by
  apply one_div_le_one_div_of_le (by linarith) hxsq
 have hone_sub:1-x^2<=B1:=by linarith
 have hsplit:=E4 hn ha ha1 hx hax
 have hI3nn:(0:ℝ)<=I3:=by
  rw [hI3def]
  refine intervalIntegral.integral_nonneg (by norm_num) ?_
  intro u hu
  have hfe:(a*x)^2<=a^2:=by nlinarith [S5 a]
  exact RW (S4 hu.1 3) (RH (Aq hfe u) _)
 have hcoef:(0:ℝ)<=a^2*n*M n:=by positivity
 have hbeta_simp:a^2*(n:ℝ)*M n
   *(1/((a*x)^2*(((n:ℝ)-1)*(n:ℝ))))=1/x^2:=by
  have hane:(a:ℝ)≠0:=ha.ne'
  have hxne:(x:ℝ)≠0:=hxpos.ne'
  have hn1:((n:ℝ)-1)≠0:=by linarith
  have hn0:(n:ℝ)≠0:=by linarith
  rw [hMn]
  field_simp
 have hkey:a^2*n*M n
    *(∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2))
   <=1/x^2+(a^2)^2*n*M n*((n:ℝ)-2)*(1-x^2)/2*I3:=by
  refine (RU hsplit hcoef).trans_eq ?_
  rw [mul_add,hbeta_simp]
  congr 1
  ring
 have hax_eq:a*x=1-B1/2-α/M n:=FF hn2 hα
 have hmain:2*α<=B1/(1-B1)+B1/2+α/M n+B1/(2*M n)
   +(a^2)^2*n*M n*((n:ℝ)-2)*B1/2*I3:=by
  have hlast:(a^2)^2*n*M n*((n:ℝ)-2)*(1-x^2)/2*I3
    <=(a^2)^2*n*M n*((n:ℝ)-2)*B1/2*I3:=by
   have hc:(0:ℝ)<=(a^2)^2*n*M n*((n:ℝ)-2)/2:=by
    have:(0:ℝ)<=(n:ℝ)-2:=by linarith
    positivity
   nlinarith [RW (RW hc (S6.2 hone_sub)) hI3nn]
  have hfirst:(1-x^2)/(2*M n)<=B1/(2*M n):=by
   apply div_le_div_of_nonneg_right hone_sub (by positivity)
  have hne1:(1:ℝ)-B1≠0:=by linarith
  have hrec:1/(1-B1)=1+B1/(1-B1):=by
   field_simp
   ring
  have hinv':1/x^2<=1+B1/(1-B1):=by rw [← hrec];exact hinv
  linarith [horigin,hkey,hinv',hfirst,hlast,hax_eq]
 have h2α:(0:ℝ)<2*α:=by linarith
 have hne:(1:ℝ)-B1≠0:=by linarith
 have h1:2*α*(B1/(2*α*(1-B1)))=B1/(1-B1):=by
  field_simp
 have h2:2*α*(B1/(4*α))=B1/2:=by
  field_simp
  ring
 have h3:2*α*(1/(2*M n))=α/M n:=by
  field_simp
 have h4:2*α*(B1/(4*α*M n))=B1/(2*M n):=by
  field_simp
  ring
 have h5:2*α*((a^2)^2*(n:ℝ)*M n*((n:ℝ)-2)*B1/(4*α)*I3)
   =(a^2)^2*(n:ℝ)*M n*((n:ℝ)-2)*B1/2*I3:=by
  field_simp
  ring
 refine le_of_mul_le_mul_left ?_ h2α
 rw [mul_one,mul_add,mul_add,mul_add,mul_add,h1,h2,h3,h4,h5]
 exact hmain
end Zx
namespace Zx
open MeasureTheory Real
abbrev IS {z:ℝ} (hz:0<=z):1+z+z^2/2+z^3/6<=exp z:=by
 have h:=Real.sum_le_exp_of_nonneg hz 4
 simp [QL,Nat.factorial] at h
 linarith
abbrev F5 {t:ℝ} (ht:0<t):Real.log t<=t/exp 1:=by
 have h:=RC (x:=t/exp 1) (by positivity)
 rw [Real.log_div ht.ne' (Rz 1).ne',Real.log_exp] at h
 linarith
abbrev Dn {z:ℝ} (hz:z<1):exp z<=1/(1-z):=by
 have hpos:=Rz z
 have h1:(0:ℝ)<1-z:=by linarith
 have h:=Ru (-z)
 rw [Ry] at h
 have h2:(1-z)*exp z<=1:=by
  have:=RV h hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at this
  linarith
 rw [le_div_iff₀ h1]
 linarith
abbrev Fa:(2.83:ℝ)<=Real.log 17:=by
 have h2:(0.6931471803:ℝ)<Real.log 2:=Real.log_two_gt_d9
 have h16:Real.log 16=4*Real.log 2:=by
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  norm_num
 have hfrac:(1:ℝ)-16/17<=Real.log (17/16):=by
  have h:=RC (x:=(16:ℝ)/17) (by norm_num)
  rw [show (16:ℝ)/17=((17:ℝ)/16)⁻¹ by norm_num,Real.log_inv] at h
  linarith
 have hsplit:Real.log 17=Real.log 16+Real.log (17/16):=by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num
 rw [hsplit,h16]
 linarith
abbrev LD {v:ℝ} (hv:0<=v):
  v*(2*(v+1)+1/17)*exp (-(2.83*v))<=0.4118:=by
 have hz:(0:ℝ)<=2.83*v:=by linarith
 have hexp:=IS hz
 have hpos:(0:ℝ)<exp (2.83*v):=Rz _
 have hneg:exp (-(2.83*v))=(exp (2.83*v))⁻¹:=Ry _
 rw [hneg,mul_inv_le_iff₀ hpos]
 refine RS ?_ (RU hexp (by norm_num:(0:ℝ)<=0.4118))
 nlinarith [hv,S5 v,S5 (v-1/2),S4 hv 3]
set_option maxHeartbeats 1000000 in
abbrev Be {n:ℕ} {a x α:ℝ} (hn:5<=n)
  (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (hα:α=M n*(1-a^2)/2)
  (hbeta:QQ (a*x) (a^2) 1<=α/(3+α))
  (hlogb:Real.log α<=α*(1-QQ (a*x) (a^2) 1))
  (horigin:2*α+a*x<=(1-x^2)/(2*M n)
   +a^2*n*M n*∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):
  α<=17:=by
 by_contra hcon
 rw [not_le] at hcon
 have hn2:2<=n:=by omega
 have hM:(0:ℝ)<M n:=Ad hn2
 have hα0:(0:ℝ)<α:=by linarith
 have hMge:2*α<=M n:=by linarith [Bc hn2 hα]
 have hM34:(34:ℝ)<M n:=by linarith
 have hMn:M n=(n:ℝ)-1:=rfl
 set B1:ℝ:=QQ (a*x) (a^2) 1 with hB1def
 set r:ℝ:=((n:ℝ)-2)/2 with hrdef
 have hfeas:(a*x)^2<=a^2:=by nlinarith [S5 a,S5 x]
 have hB0:0<=B1:=Aq hfeas 1
 have h3:(0:ℝ)<3+α:=by linarith
 have hB1lt:B1<1:=by
  have:α/(3+α)<1:=by rw [div_lt_one h3];linarith
  linarith
 have hB1eq:B1=1-2*(a*x)+a^2:=by rw [hB1def,Ar]
 have hax:0<a*x:=by nlinarith [S5 a]
 have haxle:a*x<=1:=by nlinarith [S5 (x-1),S5 (x+1),ha.le]
 have hxpos:0<x:=by nlinarith [hax,ha]
 have hr:(0:ℝ)<r:=by rw [hrdef];rw [hMn] at hM34;linarith
 have hlog17:(2.83:ℝ)<=Real.log α:=
  RS Fa (RB (by norm_num) hcon.le)
 have hlogpos:(0:ℝ)<Real.log α:=by linarith
 have hxsq:Real.log α/α<=x^2:=by
  have h1:1-B1<=x^2:=by rw [hB1eq];nlinarith [S5 (x-a)]
  rw [div_le_iff₀ hα0]
  nlinarith [hlogb,h1]
 have hI1:=Eg hfeas hax haxle hr
 set I1:ℝ:=∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^r with hI1def
 have hprod:(r+1)*(r+2)=(n:ℝ)*((n:ℝ)+2)/4:=by rw [hrdef];ring
 have hane:(a:ℝ)≠0:=ha.ne'
 have hxne:(x:ℝ)≠0:=hxpos.ne'
 have hnpos:(0:ℝ)<(n:ℝ):=by rw [hMn] at hM34;linarith
 have hbeta_term:a^2*n*M n*(1/((a*x)^2*((r+1)*(r+2))))
   =4*M n/(x^2*((n:ℝ)+2)):=by
  rw [hprod]
  have hn0:(n:ℝ)≠0:=hnpos.ne'
  have hn2':(n:ℝ)+2≠0:=by linarith
  field_simp
 have hcoefnn:(0:ℝ)<=a^2*n*M n:=by positivity
 have hstep:a^2*n*M n*I1
   <=4*M n/(x^2*((n:ℝ)+2))+a^2*n*M n*(B1^r/2):=by
  calc
   a^2*n*M n*I1
    <=a^2*n*M n*(1/((a*x)^2*((r+1)*(r+2)))+B1^r/2):=
     RU hI1 hcoefnn
   _=4*M n/(x^2*((n:ℝ)+2))+a^2*n*M n*(B1^r/2):=by
     rw [mul_add,hbeta_term]
 have hfourx:4*M n/(x^2*((n:ℝ)+2))<=4*α/Real.log α:=by
  have h1:4*M n/(x^2*((n:ℝ)+2))<=4/x^2:=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have:M n<=(n:ℝ)+2:=by rw [hMn];linarith
   nlinarith [S5 x,hxpos]
  have h2:(4:ℝ)/x^2<=4*α/Real.log α:=by
   rw [div_le_div_iff₀ (by positivity) hlogpos]
   have:=hxsq
   rw [div_le_iff₀ hα0] at this
   nlinarith [this]
  linarith
 have hfirst:(1-x^2)/(2*M n)<=1/(2*M n):=by
  have hD:(0:ℝ)<2*M n:=by linarith
  rw [div_le_div_iff₀ hD hD]
  nlinarith [S5 x,hD]
 have hmain:2*α<=1/(2*M n)+4*α/Real.log α+a^2*n*M n*(B1^r/2):=by
  linarith [horigin,hstep,hfourx,hfirst,hax]
 obtain ⟨v,hvdef⟩:∃ w:ℝ,w=M n/(2*α)-1:=⟨_,rfl⟩
 have h2α:(0:ℝ)<2*α:=by linarith
 have hv0:0<=v:=by
  rw [hvdef,S6,le_div_iff₀ h2α]
  linarith
 have hMv:M n=2*α*(v+1):=by
  rw [hvdef]
  field_simp
  ring
 have ha2:a^2=1-2*α/M n:=by
  rw [hα]
  field_simp
  ring
 have hav:a^2*M n/(2*α)=v:=by
  rw [ha2,hvdef]
  field_simp
 have hB1exp:B1<=exp (-(Real.log α/α)):=by
  have h1:B1<=exp (B1-1):=by linarith [Ru (B1-1)]
  refine h1.trans (Rw.2 ?_)
  have:Real.log α/α<=1-B1:=by rw [div_le_iff₀ hα0];linarith
  linarith
 have hrM:r=(M n-1)/2:=by rw [hrdef,hMn];ring
 have hB1r:B1^r<=exp (-(v*Real.log α))/α*exp (Real.log α/(2*α)):=by
  have h1:B1^r<=exp (-(Real.log α/α)*r):=by
   calc
    B1^r<=exp (-(Real.log α/α))^r:=RE hB0 hB1exp hr.le
    _=exp (-(Real.log α/α)*r):=by rw [← Real.exp_mul]
  refine h1.trans_eq ?_
  have hexpo: -(Real.log α/α)*r
    =(-(v*Real.log α)+ -Real.log α)+Real.log α/(2*α):=by
   rw [hrM,hMv]
   field_simp
   ring
  have hinv:exp (-Real.log α)=1/α:=by
   rw [Ry,Real.exp_log hα0]
   ring
  rw [hexpo,Rv,Rv,hinv]
  ring
 have hvexp:exp (-(v*Real.log α))<=exp (-(2.83*v)):=
  Rw.2 (by nlinarith [hv0,hlog17])
 have he1:(2.7:ℝ)<exp 1:=by linarith [Real.exp_one_gt_d9]
 have hsecexp:exp (Real.log α/(2*α))<=1/(1-0.1852):=by
  refine RS (Rw.2 ?_) (Dn (by norm_num))
  have h:=F5 hα0
  have h27:α/exp 1<=α/2.7:=
   div_le_div_of_nonneg_left hα0.le (by norm_num) he1.le
  rw [div_le_iff₀ h2α]
  have hlast:α/2.7<=0.1852*(2*α):=by
   rw [div_le_iff₀ (by norm_num:(0:ℝ)<2.7)]
   nlinarith [hα0]
  linarith [h,h27,hlast]
 have hnv:(n:ℝ)=2*α*(v+1)+1:=by
  rw [← hMv,hMn]
  ring
 have hthird:a^2*n*M n*(B1^r/2)<=0.50543*α:=by
  have hexpnn:(0:ℝ)<=exp (-(2.83*v)):=(Rz _).le
  have hkey:a^2*n*M n*(B1^r/2)=(n:ℝ)*α*v*B1^r:=by
   rw [← hav]
   field_simp
  rw [hkey]
  have hstep1:(n:ℝ)*α*v*B1^r
    <=(n:ℝ)*α*v*(exp (-(2.83*v))/α*(1/(1-0.1852))):=by
   refine RU (hB1r.trans ?_) (by positivity)
   refine mul_le_mul ?_ hsecexp (Rz _).le (by positivity)
   gcongr
  refine hstep1.trans ?_
  have hfinal:(n:ℝ)*α*v*(exp (-(2.83*v))/α*(1/(1-0.1852)))
    =α*(v*(2*(v+1)+1/α)*exp (-(2.83*v)))*(1/(1-0.1852)):=by
   rw [hnv]
   field_simp
  rw [hfinal]
  have hbound:v*(2*(v+1)+1/α)*exp (-(2.83*v))<=0.4118:=by
   refine RS ?_ (LD hv0)
   have hinv:(1:ℝ)/α<=1/17:=by
    rw [div_le_div_iff₀ hα0 (by norm_num)];linarith
   have hprod:(0:ℝ)<=v*exp (-(2.83*v)):=RW hv0 hexpnn
   nlinarith [RU hinv hprod]
  have hscale:α*(v*(2*(v+1)+1/α)*exp (-(2.83*v)))<=α*0.4118:=
   RU hbound hα0.le
  linarith [hscale]
 have hlogterm:4*α/Real.log α<=1.41343*α:=by
  rw [div_le_iff₀ hlogpos]
  nlinarith [hlog17,hα0]
 have hMterm:1/(2*M n)<=1/68:=by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith
 linarith [hmain,hlogterm,hMterm,hthird,hcon]
end Zx
namespace Zx
open MeasureTheory Finset
abbrev Eu (a:ℝ) (m:ℕ):
  IntervalIntegrable (fun t:ℝ=>a*t^m) volume 0 1:=
 (by fun_prop:Continuous fun t:ℝ=>a*t^m).intervalIntegrable _ _
abbrev IP (b d t:ℝ) (k:ℕ):
  (1+b*t+d*t^2)^k
   =∑ i∈range (k+1),∑ l∈range (i+1),
     ((k.choose i:ℝ)*(i.choose l)*b^l*d^(i-l))*t^(2*i-l):=by
 rw [show (1+b*t+d*t^2)=(b*t+d*t^2)+1 by ring,add_pow]
 refine sum_congr rfl fun i _=>?_
 rw [one_pow,mul_one,add_pow,sum_mul]
 refine sum_congr rfl fun l hl=>?_
 have hl':l<=i:=Nat.lt_succ_iff.1 (mem_range.1 hl)
 have hexp:l+2*(i-l)=2*i-l:=by omega
 rw [mul_pow,mul_pow,← pow_mul]
 calc
  b^l*t^l*(d^(i-l)*t^(2*(i-l)))*(i.choose l:ℝ)*(k.choose i:ℝ)
   =((k.choose i:ℝ)*(i.choose l)*b^l*d^(i-l))*(t^l*t^(2*(i-l))):=by
    ring
  _=((k.choose i:ℝ)*(i.choose l)*b^l*d^(i-l))*t^(2*i-l):=by
    rw [← pow_add,hexp]
abbrev LA (n:ℕ) (α t:ℝ) (k:ℕ):
  t^3*Q n α t^k
   =∑ i∈range (k+1),∑ l∈range (i+1),
     ((k.choose i:ℝ)*(i.choose l)*(-2*c n α)^l*A n α^(i-l))
      *t^(2*i-l+3):=by
 have hQ:Q n α t=1+(-2*c n α)*t+A n α*t^2:=by simp only [Q];ring
 rw [hQ,IP,mul_sum]
 refine sum_congr rfl fun i _=>?_
 rw [mul_sum]
 refine sum_congr rfl fun l hl=>?_
 have hl':l<=i:=Nat.lt_succ_iff.1 (mem_range.1 hl)
 have hexp:3+(2*i-l)=2*i-l+3:=by omega
 calc
  t^3*(((k.choose i:ℝ)*(i.choose l)*(-2*c n α)^l*A n α^(i-l))
    *t^(2*i-l))
   =((k.choose i:ℝ)*(i.choose l)*(-2*c n α)^l*A n α^(i-l))
     *(t^3*t^(2*i-l)):=by ring
  _=_:=by rw [← pow_add,hexp]
def Fw (n:ℕ) (α:ℝ) (k:ℕ):ℝ:=
 ∑ i∈range (k+1),∑ l∈range (i+1),
  ((k.choose i:ℝ)*(i.choose l)*(-2*c n α)^l*A n α^(i-l))
   /((2*i-l+4:ℕ):ℝ)
abbrev Ei (n:ℕ) (α:ℝ) (k:ℕ):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^k)=Fw n α k:=by
 rw [Fw]
 have hfun:(fun t:ℝ=>t^3*Q n α t^k)
   =fun t:ℝ=>∑ i∈range (k+1),∑ l∈range (i+1),
    ((k.choose i:ℝ)*(i.choose l)*(-2*c n α)^l*A n α^(i-l))
     *t^(2*i-l+3):=
  funext fun t=>LA n α t k
 rw [hfun,intervalIntegral.integral_finsetSum]
 ·
  refine sum_congr rfl fun i _=>?_
  rw [intervalIntegral.integral_finsetSum]
  ·
   refine sum_congr rfl fun l _=>?_
   rw [intervalIntegral.integral_const_mul,integral_pow]
   push_cast
   rw [one_pow]
   norm_num
   ring
  ·
   exact fun l _=>Eu _ _
 ·
  intro i _
  refine (Continuous.intervalIntegrable ?_ _ _)
  exact continuous_finsetSum _ fun l _=>by fun_prop
abbrev Eo (a₀ a₁ a₂ a₃ a₄:ℝ):
  (∫ t in (0:ℝ)..1,(a₀*t^3+a₁*t^4+a₂*t^5+a₃*t^6+a₄*t^7))
   =a₀/4+a₁/5+a₂/6+a₃/7+a₄/8:=by
 have h₀:=Eu a₀ 3
 have h₁:=Eu a₁ 4
 have h₂:=Eu a₂ 5
 have h₃:=Eu a₃ 6
 have h₄:=Eu a₄ 7
 rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
  intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
  intervalIntegral.integral_add (h₀.add h₁) h₂,
  intervalIntegral.integral_add h₀ h₁,
  intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
  intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
  intervalIntegral.integral_const_mul,
  integral_pow,integral_pow,integral_pow,integral_pow,integral_pow]
 norm_num
 ring
end Zx
namespace Zx
open MeasureTheory
variable {n:ℕ} {α q w:ℝ}
abbrev KN (hq:0<=q) (hw:0<w):Real.sqrt q<=q/(2*w)+w/2:=by
 have hrw:q/(2*w)+w/2=(q+w^2)/(2*w):=by field_simp
 rw [hrw,le_div_iff₀ (by positivity)]
 nlinarith [S5 (Real.sqrt q-w),RI hq]
abbrev Kh (hq:0<=q) (k:ℕ) (hw:0<w):
  q^((k:ℝ)+1/2)<=q^k*(q/(2*w)+w/2):=by
 rcases hq.lt_or_eq with h | h
 ·
  have he:q^((k:ℝ)+1/2)=q^k*Real.sqrt q:=by
   rw [Real.rpow_add h,RG,Real.sqrt_eq_rpow]
  rw [he]
  exact RU (KN hq hw) (S4 hq k)
 ·
  rw [← h,RL (by positivity)]
  refine RW (S4 le_rfl k) ?_
  rw [zero_div]
  linarith
abbrev Er (hfeas:c n α^2<=A n α) (k:ℕ)
  (hk:((n:ℝ)-4)/2=(k:ℝ)+1/2) (hw:0<w):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^(((n:ℝ)-4)/2))
   <=∫ t in (0:ℝ)..1,t^3*(Q n α t^k*(Q n α t/(2*w)+w/2)):=by
 have he:(0:ℝ)<=((n:ℝ)-4)/2:=by rw [hk];positivity
 refine intervalIntegral.integral_mono_on (by norm_num)
  ((Ca n α he).intervalIntegrable _ _)
  ((by simp only [Q];fun_prop:Continuous fun t:ℝ=>
   t^3*(Q n α t^k*(Q n α t/(2*w)+w/2))).intervalIntegrable _ _) ?_
 intro t ht
 refine RU ?_ (S4 ht.1 3)
 rw [hk]
 exact Kh (Ax hfeas t) k hw
end Zx
namespace Zx
open MeasureTheory
variable {α:ℝ}
abbrev Ab:M 5=4:=by norm_num [M]
abbrev A1 (α:ℝ):A 5 α=1-α/2:=by
 rw [A,M]
 push_cast
 ring
abbrev BM (α:ℝ):c 5 α=1-α/4-α/(2*(3+α)):=by
 rw [c,M]
 push_cast
 ring
abbrev BN (hα:0<=α):c 5 α=(12-α-α^2)/(4*(3+α)):=by
 have h3:(3:ℝ)+α≠0:=(LH hα).ne'
 rw [BM]
 field_simp
 ring
abbrev Eb (hfeas:c 5 α^2<=A 5 α):
  (∫ t in (0:ℝ)..1,t^3*Q 5 α t^((((5:ℕ):ℝ)-4)/2))
   <=3/2*(1/4-2*c 5 α/5+A 5 α/6)+1/24:=by
 have hk:((((5:ℕ):ℝ)-4)/2)=((0:ℕ):ℝ)+1/2:=by norm_num
 refine (Er hfeas 0 hk (by norm_num:(0:ℝ)<1/3)).trans (le_of_eq ?_)
 have hfun:(fun t:ℝ=>
   t^3*(Q 5 α t^0*(Q 5 α t/(2*(1/3))+(1/3)/2)))
   =fun t:ℝ=>(3/2*1+1/6)*t^3+(3/2*(-2*c 5 α))*t^4
    +(3/2*A 5 α)*t^5+0*t^6+0*t^7:=by
  funext t
  simp only [Q]
  ring
 rw [hfun,Eo]
 ring
abbrev AB (hα:0<=α) (hfeas:c 5 α^2<=A 5 α):
  R 5 α<=1/6+1/(4*(3+α))+1/8+1/(16*(3+α))
   +60*A 5 α^2/(4*(3+α))
    *(3/2*(1/4-2*c 5 α/5+A 5 α/6)+1/24):=by
 have h:=AE (n:=5) (by norm_num) hα (Eb hfeas)
 rw [Ab] at h
 push_cast at h
 exact h.trans (le_of_eq (by ring))
abbrev Dx (hα:0<=α) (hfeas:c 5 α^2<=A 5 α):R 5 α<1:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hle:α<=2:=by
  have h:=Bd (n:=5) (by norm_num) hfeas
  rw [Ab] at h
  linarith
 have hR:=AB hα hfeas
 have hid:1/6+1/(4*(3+α))+1/8+1/(16*(3+α))
   +60*A 5 α^2/(4*(3+α))
    *(3/2*(1/4-2*c 5 α/5+A 5 α/6)+1/24)
   =1-(-9*α^4-123*α^3+596*α^2+30*α+234)/(96*(3+α)^2):=by
  rw [A1,BN hα]
  field_simp
  ring
 rw [hid] at hR
 have hP:0< -9*α^4-123*α^3+596*α^2+30*α+234:=by
  nlinarith [RW (S4 hα 3) (S6.2 hle),
   RW (S4 hα 2) (S6.2 hle),S5 α,hα]
 have:0<(-9*α^4-123*α^3+596*α^2+30*α+234)/(96*(3+α)^2):=
  RQ hP (by positivity)
 linarith
end Zx
namespace Zx
open MeasureTheory
variable {α:ℝ}
abbrev Ae:M 7=6:=by norm_num [M]
abbrev A4 (α:ℝ):A 7 α=1-α/3:=by
 rw [A,M]
 push_cast
 ring
abbrev BU (α:ℝ):c 7 α=1-α/6-α/(2*(3+α)):=by
 rw [c,M]
 push_cast
 ring
abbrev BV (hα:0<=α):c 7 α=(18-α^2)/(6*(3+α)):=by
 have h3:(3:ℝ)+α≠0:=(LH hα).ne'
 rw [BU]
 field_simp
 ring
abbrev Et (hfeas:c 7 α^2<=A 7 α):
  (∫ t in (0:ℝ)..1,t^3*Q 7 α t^((((7:ℕ):ℝ)-4)/2))
   <=1/4-3*c 7 α/5+(4*c 7 α^2+3*A 7 α)/12
    -2*c 7 α*A 7 α/7+A 7 α^2/16:=by
 have hk:((((7:ℕ):ℝ)-4)/2)=((1:ℕ):ℝ)+1/2:=by norm_num
 refine (Er hfeas 1 hk one_pos).trans (le_of_eq ?_)
 have hfun:(fun t:ℝ=>t^3*(Q 7 α t^1*(Q 7 α t/(2*1)+1/2)))
   =fun t:ℝ=>1*t^3+(-3*c 7 α)*t^4
     +((4*c 7 α^2+3*A 7 α)/2)*t^5+(-2*c 7 α*A 7 α)*t^6
     +(A 7 α^2/2)*t^7:=by
  funext t
  simp only [Q]
  ring
 rw [hfun,Eo]
 ring
abbrev AF (hα:0<=α) (hfeas:c 7 α^2<=A 7 α):
  R 7 α<=1/6+1/(4*(3+α))+1/12+1/(24*(3+α))
   +210*A 7 α^2/(4*(3+α))
    *(1/4-3*c 7 α/5+(4*c 7 α^2+3*A 7 α)/12
     -2*c 7 α*A 7 α/7+A 7 α^2/16):=by
 have h:=AE (n:=7) (by norm_num) hα (Et hfeas)
 rw [Ae] at h
 push_cast at h
 exact h.trans (le_of_eq (by ring))
abbrev DA (hα:0<=α) (hfeas:c 7 α^2<=A 7 α):R 7 α<1:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hle:α<=3:=by
  have h:=Bd (n:=7) (by norm_num) hfeas
  rw [Ae] at h
  linarith
 have hR:=AF hα hfeas
 have hid:1/6+1/(4*(3+α))+1/12+1/(24*(3+α))
   +210*A 7 α^2/(4*(3+α))
    *(1/4-3*c 7 α/5+(4*c 7 α^2+3*A 7 α)/12
     -2*c 7 α*A 7 α/7+A 7 α^2/16)
   =1-(-5*α^6-222*α^5-2619*α^4+17388*α^3+19413*α^2
     -5022*α+33291)/(2592*(3+α)^3):=by
  rw [A4,BV hα]
  field_simp
  ring
 rw [hid] at hR
 have hP:0< -5*α^6-222*α^5-2619*α^4+17388*α^3+19413*α^2
   -5022*α+33291:=by
  nlinarith [RW (S4 hα 3) (S6.2 hle),
   RW (S4 hα 4) (S6.2 hle),
   RW (S4 hα 5) (S6.2 hle),
   S5 (19413*α-2511)]
 have:0<(-5*α^6-222*α^5-2619*α^4+17388*α^3+19413*α^2
   -5022*α+33291)/(2592*(3+α)^3):=RQ hP (by positivity)
 linarith
end Zx
namespace Zx
variable {α:ℝ}
abbrev Dy {n:ℕ} (h0:5<=n) (h1:n<=100)
  (hα:0<=α) (hα':α<=17) (hfeas:c n α^2<=A n α):R n α<1:=by
 rcases Rn n 6 with h | h
 ·
  obtain rfl:n=5:=by omega
  exact Dx hα hfeas
 rcases Rn n 7 with h | h
 ·
  exact B6_6.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 8 with h | h
 ·
  obtain rfl:n=7:=by omega
  exact DA hα hfeas
 rcases Rn n 10 with h | h
 ·
  exact B8_9.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 12 with h | h
 ·
  exact B10_11.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 14 with h | h
 ·
  exact B12_13.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 16 with h | h
 ·
  exact B14_15.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 19 with h | h
 ·
  exact B16_18.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 21 with h | h
 ·
  exact B18_20.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 23 with h | h
 ·
  exact B20_22.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 25 with h | h
 ·
  exact B22_24.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 27 with h | h
 ·
  exact B24_26.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 28 with h | h
 ·
  exact B26_27.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 30 with h | h
 ·
  exact B28_29.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 32 with h | h
 ·
  exact B30_31.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 34 with h | h
 ·
  exact B32_33.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 36 with h | h
 ·
  exact B34_35.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 38 with h | h
 ·
  exact B36_37.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 40 with h | h
 ·
  exact B38_39.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 42 with h | h
 ·
  exact B40_41.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 44 with h | h
 ·
  exact B42_43.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 46 with h | h
 ·
  exact B44_45.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 48 with h | h
 ·
  exact B46_47.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 50 with h | h
 ·
  exact B48_49.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 52 with h | h
 ·
  exact B50_51.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 54 with h | h
 ·
  exact B52_53.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 56 with h | h
 ·
  exact B54_55.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 59 with h | h
 ·
  exact B56_58.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 61 with h | h
 ·
  exact B58_60.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 64 with h | h
 ·
  exact B60_63.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 70 with h | h
 ·
  exact B64_69.Dv (by omega) (by omega) hα hα' hfeas
 rcases Rn n 80 with h | h
 ·
  exact B70_79.Dv (by omega) (by omega) hα hα' hfeas
 exact B80_100.Dv (by omega) (by omega) hα hα' hfeas
abbrev Dv (n:ℕ) (α:ℝ) (hn:5<=n) (hn':n<=97)
  (hα:0<=α) (hα':α<=17) (hfeas:c n α^2<=A n α):
  R n α<1:=
 Dy hn (by omega) hα hα' hfeas
abbrev Dw (n:ℕ) (α:ℝ) (hn:5<=n) (hn':n<=97)
  (hα:0<=α) (hα':α<=17) (hfeas:c n α^2<=A n α) (hstat:1<=R n α):
  False:=
 absurd hstat (not_le.2 (Dv n α hn hn' hα hα' hfeas))
end Zx
namespace Zx
open MeasureTheory
variable {n:ℕ} {α t:ℝ}
abbrev BR (hn:2<=n) (hα:0<=α):c n α<=1:=by
 have hM:0<M n:=Ad hn
 have h3:(0:ℝ)<3+α:=LH hα
 simp only [c]
 have h1:0<=α/M n:=by positivity
 have h2:0<=α/(2*(3+α)):=by positivity
 linarith
abbrev Ed (hn:2<=n) (hα:0<=α) (hfeas:c n α^2<=A n α)
  (hc:0<c n α) {r:ℝ} (hr:0<r):
  (∫ t in (0:ℝ)..1,t^3*Q n α t^r)
   <=6/(c n α^4*((r+1)*(r+2)*(r+3)*(r+4)))
    +(α/(3+α))^r/4:=by
 have h:=Ee hfeas hc (BR hn hα) hr
 rw [← Ay hn hα]
 simpa only [Av] using h
def U (n:ℕ) (α:ℝ):ℝ:=
 1/6+1/(4*(3+α))+1/(2*M n)+1/(4*M n*(3+α))
  +A n α^2*n*M n*((n:ℝ)-2)/(4*(3+α))
   *(6/(c n α^4*
     ((((n:ℝ)-4)/2+1)*(((n:ℝ)-4)/2+2)*(((n:ℝ)-4)/2+3)
      *(((n:ℝ)-4)/2+4)))
    +(α/(3+α))^(((n:ℝ)-4)/2)/4)
abbrev BP (hn:101<=n) (hα:0<=α) (hα':α<=17):81/200<=c n α:=by
 have hM:(100:ℝ)<=M n:=by
  have:(101:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  simp only [M];linarith
 have hM0:(0:ℝ)<M n:=by linarith
 have h3:(0:ℝ)<3+α:=LH hα
 simp only [c]
 have h1:α/M n<=17/100:=by
  rw [div_le_iff₀ hM0]
  nlinarith
 have h2:α/(2*(3+α))<=17/40:=by
  rw [div_le_iff₀ (by positivity:(0:ℝ)<2*(3+α))]
  nlinarith
 linarith
abbrev AC (hn:5<=n) (hα:0<=α) (hfeas:c n α^2<=A n α) (hc:0<c n α):
  R n α<=U n α:=by
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hr:(0:ℝ)<((n:ℝ)-4)/2:=by linarith
 exact AE (by omega) hα (Ed (by omega) hα hfeas hc hr)
end Zx
namespace Zx
variable {n:ℕ} {α:ℝ}
def T1 (n:ℕ) (α:ℝ):ℝ:=
 24*((n:ℝ)-1-2*α)^2/
  ((3+α)*c n α^4*((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4))
def T2 (n:ℕ) (α:ℝ):ℝ:=
 A n α^2*n*M n*((n:ℝ)-2)/(16*(3+α))*Real.sqrt (α/(3+α))^(n-4)
abbrev LB {j α:ℝ} (hj:0<=j) (hα:0<=α) (hα':α<=17):
  108150000*(100+j-2*α)^2
   <=101*(100-2*α)^2*((100+j)*(103+j)*(105+j)):=by
 have hu:(0:ℝ)<=17-α:=by linarith
 have hj2:(0:ℝ)<=j^2:=S5 j
 have hj3:(0:ℝ)<=j^3:=S4 hj 3
 have h0:(0:ℝ)<=1010000*j^3+202930000*j^2+10301150000*j+10815000000:=by
  linarith
 have h1:(0:ℝ)<=1333200*j^3+194325600*j^2+6243318000*j+14275800000:=by
  linarith
 have h2:(0:ℝ)<=439956*j^3+27356448*j^2-366591060*j+4711014000:=by
  nlinarith [S5 (4559408*j-30549255),hj3]
 have hid:(17:ℝ)^2*
   (101*(100-2*α)^2*((100+j)*(103+j)*(105+j))
    -108150000*(100+j-2*α)^2)
   =(1010000*j^3+202930000*j^2+10301150000*j+10815000000)*(17-α)^2
    +(1333200*j^3+194325600*j^2+6243318000*j+14275800000)
     *(α*(17-α))
    +(439956*j^3+27356448*j^2-366591060*j+4711014000)*α^2:=by
  ring
 nlinarith [RW h0 (S5 (17-α)),RW h1 (RW hα hu),
  RW h2 (S5 α)]
abbrev LC {k α:ℝ} (hk:0<=k) (hα:0<=α) (hα':α<=17):
  12*(101+k-2*α)^2*(102+k)*(100+k)^2
   <=13*(100+k-2*α)^2*(99+k)*(101+k)^2:=by
 have hu:(0:ℝ)<=17-α:=by linarith
 have hk2:(0:ℝ)<=k^2:=S5 k
 have hk3:(0:ℝ)<=k^3:=S4 hk 3
 have hk4:(0:ℝ)<=k^4:=S4 hk 4
 have hk5:(0:ℝ)<=k^5:=S4 hk 5
 have h0:(0:ℝ)<=k^5+465*k^4+85927*k^3+7878063*k^2
   +357802600*k+6426630000:=by linarith
 have h1:(0:ℝ)<=2*k^5+862*k^4+146218*k^3+12147842*k^2
   +491029284*k+7642508400:=by linarith
 have h2:(0:ℝ)<=k^5+397*k^4+61447*k^3+4603863*k^2
   +165348456*k+2243200572:=by linarith
 have hid:(17:ℝ)^2*
   (13*(100+k-2*α)^2*(99+k)*(101+k)^2
    -12*(101+k-2*α)^2*(102+k)*(100+k)^2)
   =(k^5+465*k^4+85927*k^3+7878063*k^2+357802600*k+6426630000)
     *(17-α)^2
    +(2*k^5+862*k^4+146218*k^3+12147842*k^2+491029284*k
      +7642508400)*(α*(17-α))
    +(k^5+397*k^4+61447*k^3+4603863*k^2+165348456*k
      +2243200572)*α^2:=by
  ring
 nlinarith [RW h0 (S5 (17-α)),RW h1 (RW hα hu),
  RW h2 (S5 α)]
abbrev BS {m n:ℕ} (hm:2<=m) (h:m<=n) (hα:0<=α):c m α<=c n α:=by
 have hMm:0<M m:=Ad hm
 have hMle:M m<=M n:=by
  simp only [M]
  have:(m:ℝ)<=(n:ℝ):=by exact_mod_cast h
  linarith
 have:α/M n<=α/M m:=div_le_div_of_nonneg_left hα hMm hMle
 simp only [c]
 linarith
abbrev Kg (hn:4<=n) (hα:0<=α):
  (α/(3+α))^(((n:ℝ)-4)/2)=Real.sqrt (α/(3+α))^(n-4):=by
 have hB:(0:ℝ)<=α/(3+α):=div_nonneg hα (by linarith)
 have hcast:((n-4:ℕ):ℝ)=(n:ℝ)-4:=by
  push_cast [Rm hn]
  ring
 rw [Real.sqrt_eq_rpow,← RG ((α/(3+α))^((1:ℝ)/2)) (n-4),
  ← RF hB,hcast]
 congr 1
 ring
abbrev Bx (n:ℕ):
  (((n:ℝ)-4)/2+1)*(((n:ℝ)-4)/2+2)*(((n:ℝ)-4)/2+3)
    *(((n:ℝ)-4)/2+4)
   =((n:ℝ)-2)*(n:ℝ)*((n:ℝ)+2)*((n:ℝ)+4)/16:=by
 ring
abbrev AL (hn:5<=n) (hα:0<=α) (hc:c n α≠0):
  U n α=1/6+1/(4*(3+α))+1/(2*M n)+1/(4*M n*(3+α))
   +T1 n α+T2 n α:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have h1:(n:ℝ)-1≠0:=by linarith
 have h2:(n:ℝ)-2≠0:=by linarith
 have h0:(n:ℝ)≠0:=by linarith
 have hp2:(n:ℝ)+2≠0:=by linarith
 have hp4:(n:ℝ)+4≠0:=by linarith
 simp only [U,Bx,T1,T2,M,A,Kg (show 4<=n by omega) hα]
 field_simp
 ring
abbrev AI (hn:101<=n) (hα:0<=α) (hα':α<=17):
  T1 n α<=101/100*T1 101 α:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hnR:(101:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hc1:(0:ℝ)<c 101 α:=by
  have:=BP (n:=101) le_rfl hα hα'
  linarith
 have hcn:c 101 α<=c n α:=BS (by omega) hn hα
 have hcnp:(0:ℝ)<c n α:=lt_of_lt_of_le hc1 hcn
 have hc4:c 101 α^4<=c n α^4:=by
  exact pow_le_pow_left₀ hc1.le hcn 4
 have hN:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hN2:(0:ℝ)<(n:ℝ)+2:=by linarith
 have hN4:(0:ℝ)<(n:ℝ)+4:=by linarith
 have hprod:(0:ℝ)<=((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4):=
  RW (RW hN.le hN2.le) hN4.le
 have hD1:(0:ℝ)<(3+α)*c 101 α^4*((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4):=
  RX (RX (RX (RX h3 (pow_pos hc1 4)) hN) hN2) hN4
 have hDle:(3+α)*c 101 α^4*((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4)
   <=(3+α)*c n α^4*((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4):=by
  have hd:(0:ℝ)<=(3+α)*(c n α^4-c 101 α^4)*
    (((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4)):=
   RW (RW h3.le (by linarith)) hprod
  nlinarith [hd]
 have stepA:T1 n α
   <=24*((n:ℝ)-1-2*α)^2/
     ((3+α)*c 101 α^4*((n:ℝ)-1)*((n:ℝ)+2)*((n:ℝ)+4)):=by
  rw [T1]
  exact div_le_div_of_nonneg_left (by positivity) hD1 hDle
 refine stepA.trans ?_
 have hT101:T1 101 α=24*(100-2*α)^2/((3+α)*c 101 α^4*1081500):=by
  simp only [T1]
  norm_num
  ring_nf
 have hD2:(0:ℝ)<100*((3+α)*c 101 α^4*1081500):=by
  have h4:=pow_pos hc1 4
  positivity
 have hRHS:101/100*T1 101 α
   =101*(24*(100-2*α)^2)/(100*((3+α)*c 101 α^4*1081500)):=by
  rw [hT101]
  field_simp
 rw [hRHS,div_le_div_iff₀ hD1 hD2]
 have hj:(0:ℝ)<=(n:ℝ)-101:=by linarith
 have hcert:=LB (j:=(n:ℝ)-101) hj hα hα'
 have hscale:(0:ℝ)<=24*(3+α)*c 101 α^4:=by positivity
 nlinarith [RU hcert hscale]
abbrev KM (hα:0<=α) (hα':α<=17):Real.sqrt (α/(3+α))<=12/13:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hB:α/(3+α)<=144/169:=by
  rw [div_le_div_iff₀ h3 (by norm_num)]
  linarith
 calc
  Real.sqrt (α/(3+α))<=Real.sqrt (144/169):=Real.sqrt_le_sqrt hB
  _=12/13:=by
   rw [show (144:ℝ)/169=(12/13)^2 by norm_num,
    Real.sqrt_sq (by norm_num:(0:ℝ)<=12/13)]
abbrev AK (hn:101<=n) (hα:0<=α) (hα':α<=17):T2 (n+1) α<=T2 n α:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hnR:(101:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hn0:(0:ℝ)<(n:ℝ):=by linarith
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 have hb0:(0:ℝ)<=Real.sqrt (α/(3+α)):=RJ _
 have hb1:Real.sqrt (α/(3+α))<=12/13:=KM hα hα'
 have hA1:A (n+1) α=((n:ℝ)-2*α)/(n:ℝ):=by
  simp only [A,M]
  push_cast
  rw [show ((n:ℝ)+1-1)=(n:ℝ) from by ring]
  field_simp
 have hA2:A n α=((n:ℝ)-1-2*α)/((n:ℝ)-1):=by
  simp only [A,M]
  field_simp
 have hk:(0:ℝ)<=(n:ℝ)-101:=by linarith
 have hcert:=LC (k:=(n:ℝ)-101) hk hα hα'
 have hCn1:(0:ℝ)<=A (n+1) α^2*((n+1:ℕ):ℝ)*M (n+1)
   *(((n+1:ℕ):ℝ)-2)/(16*(3+α)):=by
  have hM:(0:ℝ)<=M (n+1):=by simp only [M];push_cast;linarith
  have h2:(0:ℝ)<=((n+1:ℕ):ℝ)-2:=by push_cast;linarith
  have h1:(0:ℝ)<=((n+1:ℕ):ℝ):=by positivity
  positivity
 have hstep:A (n+1) α^2*((n+1:ℕ):ℝ)*M (n+1)*(((n+1:ℕ):ℝ)-2)
    /(16*(3+α))*Real.sqrt (α/(3+α))
   <=A n α^2*(n:ℝ)*M n*((n:ℝ)-2)/(16*(3+α)):=by
  refine RS (RU hb1 hCn1) ?_
  rw [← S6]
  have key:A n α^2*(n:ℝ)*M n*((n:ℝ)-2)/(16*(3+α))
     -A (n+1) α^2*((n+1:ℕ):ℝ)*M (n+1)*(((n+1:ℕ):ℝ)-2)
       /(16*(3+α))*(12/13)
    =(13*((n:ℝ)-1-2*α)^2*((n:ℝ)-2)*(n:ℝ)^2
      -12*((n:ℝ)-2*α)^2*((n:ℝ)+1)*((n:ℝ)-1)^2)
     /(208*(3+α)*(n:ℝ)*((n:ℝ)-1)):=by
   simp only [hA1,hA2,M]
   push_cast
   field_simp
   ring
  rw [key]
  refine div_nonneg ?_ (by positivity)
  nlinarith [hcert]
 have hexp:n+1-4=(n-4)+1:=by omega
 calc
  T2 (n+1) α
   =A (n+1) α^2*((n+1:ℕ):ℝ)*M (n+1)*(((n+1:ℕ):ℝ)-2)
      /(16*(3+α))*Real.sqrt (α/(3+α))
     *Real.sqrt (α/(3+α))^(n-4):=by
    rw [T2,hexp,pow_succ]
    ring
  _<=A n α^2*(n:ℝ)*M n*((n:ℝ)-2)/(16*(3+α))
     *Real.sqrt (α/(3+α))^(n-4):=
    RV hstep (S4 hb0 _)
  _=T2 n α:=by rw [T2]
abbrev AJ (hn:101<=n) (hα:0<=α) (hα':α<=17):T2 n α<=T2 101 α:=by
 induction n,hn using Nat.le_induction with
 | base=>exact le_rfl
 | succ m hm ih=>exact (AK hm hα hα').trans ih
def Ut (α:ℝ):ℝ:=
 1/6+1/(4*(3+α))+1/200+1/(400*(3+α))+101/100*T1 101 α
  +(100-2*α)^2/100*101*99/(16*(3+α))*(α/(3+α))^48
abbrev AM (hn:101<=n) (hα:0<=α) (hα':α<=17):U n α<=Ut α:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hnR:(101:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 have hM:(100:ℝ)<=M n:=by simp only [M];linarith
 have hcpos:(0:ℝ)<c n α:=by
  have:=BP hn hα hα'
  linarith
 rw [AL (by omega) hα (RY hcpos),Ut]
 have e1:1/(2*M n)<=1/200:=by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith
 have e2:1/(4*M n*(3+α))<=1/(400*(3+α)):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
 have e3:=AI hn hα hα'
 have hB:(0:ℝ)<=α/(3+α):=div_nonneg hα (by linarith)
 have hb0:(0:ℝ)<=Real.sqrt (α/(3+α)):=RJ _
 have hb1:Real.sqrt (α/(3+α))<=1:=by
  have hle:α/(3+α)<=1:=by rw [div_le_one h3];linarith
  calc
   Real.sqrt (α/(3+α))<=Real.sqrt 1:=Real.sqrt_le_sqrt hle
   _=1:=Real.sqrt_one
 have hpow:Real.sqrt (α/(3+α))^(101-4)<=(α/(3+α))^48:=by
  have h97:Real.sqrt (α/(3+α))^(101-4)
    =(α/(3+α))^48*Real.sqrt (α/(3+α)):=by
   rw [show (101:ℕ)-4=2*48+1 by norm_num,pow_succ,pow_mul,RI hB]
  rw [h97]
  nlinarith [S4 hB 48]
 have e4:T2 101 α
   <=(100-2*α)^2/100*101*99/(16*(3+α))*(α/(3+α))^48:=by
  have hA101:A 101 α=(100-2*α)/100:=by
   simp only [A,M]
   norm_num
   ring
  have hT2:T2 101 α=(100-2*α)^2/100*101*99/(16*(3+α))
    *Real.sqrt (α/(3+α))^(101-4):=by
   simp only [T2,hA101,M]
   norm_num
   ring_nf
   tauto
  rw [hT2]
  exact RU hpow (by positivity)
 have e5:=(AJ hn hα hα').trans e4
 linarith
end Zx
namespace Zx
variable {α:ℝ}
set_option maxHeartbeats 4000000 in
abbrev A7 (hα:0<=α) (hα':α<=17):
  0<1122702787291394736448332031899900000000+19046325083555631071589567727384404000000*α+158421799401305511319831453323336122340000*α^2+861086144839783899262522290902928965732400*α^3+3439408019860839882261371580238947745811319*α^4+10763976190978343059270128976319908699279230*α^5+27482264870203746404049226779511973140100922*α^6+58851751350273881387953189525455032864879976*α^7+107855247587877306122230293103712405510570475*α^8+171759728691636266490365540891679381811794330*α^9+240529488382582584529650966973246412375404200*α^10+299026713527922503750214218383542861883052640*α^11+332584383792637363818110693156644176263245770*α^12+333049929303875184857821696251322094451555300*α^13+301880762905153988961008260011013859110924020*α^14+248778383542817950458457719347804130388393200*α^15+187098708657492312991354787006951375606496810*α^16+128821377534531366266108990532541378516293180*α^17+81419630849957631346647265524754482691775400*α^18+47345231058420765609063602657623737762737040*α^19+25377634631717199993415818405387727249820325*α^20+12558381461678887884336588690871882873720170*α^21+5744808624780589326694261819822529221060710*α^22+2431706095253331452737540626239749451182200*α^23+953157993950838580367703259303917955151865*α^24+346144642670223976596034179062502690180750*α^25+116495518414609472010567246197077176778320*α^26+36336281152740288609221052030650841399360*α^27+10502010275079971287850469706276099760700*α^28+2811408048396859598615803016678577566616*α^29+696637045577195749563697260889295071320*α^30+159631247175312590035611267009797954208*α^31+33785522480785269776966858820750983964*α^32+6594450665275339854415586104207300200*α^33+1184779969344702509178802875319571760*α^34+195478905533580848831244517654808400*α^35+29535092351319878473338799170306705*α^36+4072478636506932555839271140088690*α^37+510306927013451786184096375133350*α^38+57808428584128470185954723726040*α^39+5881482509330352987406470588525*α^40+532894392271418064251604942870*α^41+42515012647728027357611076360*α^42+2939585612233076406278632800*α^43+171946491190832176774496730*α^44+8163588014241841361016900*α^45+287999399301298111575540*α^46+5555726484083859953520*α^47-536551383276446293350*α^48-269167118332858968420*α^49-48279425158933803000*α^50-1759012112154436560*α^51+273395914772406495*α^52+6240162359537050*α^53-1129204084343291*α^54+41554143448524*α^55-721404477395*α^56+6229533730*α^57-21627837*α^58:=by
 have hu:(0:ℝ)<=17-α:=by linarith
 have h0:(0:ℝ)<=1122702787291394736448332031899900000000*(17-α)^58:=
  RW (by norm_num) (S4 hu 58)
 have h1:(0:ℝ)<=388904288083346622931025909215729068000000*α^1*(17-α)^57:=
  RW (RW (by norm_num) (S4 hα 1)) (S4 hu 57)
 have h2:(0:ℝ)<=66095616740335374779150673987010161532260000*α^2*(17-α)^56:=
  RW (RW (by norm_num) (S4 hα 2)) (S4 hu 56)
 have h3:(0:ℝ)<=7345821640480281350499142140546658776321841200*α^3*(17-α)^55:=
  RW (RW (by norm_num) (S4 hα 3)) (S4 hu 55)
 have h4:(0:ℝ)<=600398748030850807066041679815685800572608040199*α^4*(17-α)^54:=
  RW (RW (by norm_num) (S4 hα 4)) (S4 hu 54)
 have h5:(0:ℝ)<=38479987967757849353019399973163199134827376858856*α^5*(17-α)^53:=
  RW (RW (by norm_num) (S4 hα 5)) (S4 hu 53)
 have h6:(0:ℝ)<=2013648131786096177205150562840212460891734276215217*α^6*(17-α)^52:=
  RW (RW (by norm_num) (S4 hα 6)) (S4 hu 52)
 have h7:(0:ℝ)<=88459088337848664272764574750756035751708812314589560*α^7*(17-α)^51:=
  RW (RW (by norm_num) (S4 hα 7)) (S4 hu 51)
 have h8:(0:ℝ)<=3328752627388631431253304215842302161184427248710824200*α^8*(17-α)^50:=
  RW (RW (by norm_num) (S4 hα 8)) (S4 hu 50)
 have h9:(0:ℝ)<=108955148579598077254581984889507974501857717600550300000*α^9*(17-α)^49:=
  RW (RW (by norm_num) (S4 hα 9)) (S4 hu 49)
 have h10:(0:ℝ)<=3139320986827193043298955183356728835782414071606732250000*α^10*(17-α)^48:=
  RW (RW (by norm_num) (S4 hα 10)) (S4 hu 48)
 have h11:(0:ℝ)<=80389849002074687648105368735226451202772917094058768000000*α^11*(17-α)^47:=
  RW (RW (by norm_num) (S4 hα 11)) (S4 hu 47)
 have h12:(0:ℝ)<=1843869779817877110104286469976591396926664444962705440000000*α^12*(17-α)^46:=
  RW (RW (by norm_num) (S4 hα 12)) (S4 hu 46)
 have h13:(0:ℝ)<=38126021284745149595963616317393007484187425284263404800000000*α^13*(17-α)^45:=
  RW (RW (by norm_num) (S4 hα 13)) (S4 hu 45)
 have h14:(0:ℝ)<=714519722771974812940511821448225512188719319523829280000000000*α^14*(17-α)^44:=
  RW (RW (by norm_num) (S4 hα 14)) (S4 hu 44)
 have h15:(0:ℝ)<=12192162072496626088921760868440507818256588279501222400000000000*α^15*(17-α)^43:=
  RW (RW (by norm_num) (S4 hα 15)) (S4 hu 43)
 have h16:(0:ℝ)<=190149195298252798424521646382266997826378949113808102400000000000*α^16*(17-α)^42:=
  RW (RW (by norm_num) (S4 hα 16)) (S4 hu 42)
 have h17:(0:ℝ)<=2719453325782140875058402865898661993411332371079473152000000000000*α^17*(17-α)^41:=
  RW (RW (by norm_num) (S4 hα 17)) (S4 hu 41)
 have h18:(0:ℝ)<=35765156781668343145270939254204039481078844597447447040000000000000*α^18*(17-α)^40:=
  RW (RW (by norm_num) (S4 hα 18)) (S4 hu 40)
 have h19:(0:ℝ)<=433581369383490123337920330591320005197369743601113088000000000000000*α^19*(17-α)^39:=
  RW (RW (by norm_num) (S4 hα 19)) (S4 hu 39)
 have h20:(0:ℝ)<=4855120840322429070915669670313005676027625016591872000000000000000000*α^20*(17-α)^38:=
  RW (RW (by norm_num) (S4 hα 20)) (S4 hu 38)
 have h21:(0:ℝ)<=50303800927352895844904371767120477621293024508175810560000000000000000*α^21*(17-α)^37:=
  RW (RW (by norm_num) (S4 hα 21)) (S4 hu 37)
 have h22:(0:ℝ)<=482953904720497092819809519030958414936076990756461772800000000000000000*α^22*(17-α)^36:=
  RW (RW (by norm_num) (S4 hα 22)) (S4 hu 36)
 have h23:(0:ℝ)<=4301697515309799266557277840727716853246295229412212736000000000000000000*α^23*(17-α)^35:=
  RW (RW (by norm_num) (S4 hα 23)) (S4 hu 35)
 have h24:(0:ℝ)<=35582005974740842580199098139010545771216816653126860800000000000000000000*α^24*(17-α)^34:=
  RW (RW (by norm_num) (S4 hα 24)) (S4 hu 34)
 have h25:(0:ℝ)<=273535549248031302586908863638264651412739231630163968000000000000000000000*α^25*(17-α)^33:=
  RW (RW (by norm_num) (S4 hα 25)) (S4 hu 33)
 have h26:(0:ℝ)<=1955426273644204648009173651834541693843095232637140992000000000000000000000*α^26*(17-α)^32:=
  RW (RW (by norm_num) (S4 hα 26)) (S4 hu 32)
 have h27:(0:ℝ)<=13004222926412994888311248631808734105341900865415413760000000000000000000000*α^27*(17-α)^31:=
  RW (RW (by norm_num) (S4 hα 27)) (S4 hu 31)
 have h28:(0:ℝ)<=80470387643773112884644249468688475191473557588882227200000000000000000000000*α^28*(17-α)^30:=
  RW (RW (by norm_num) (S4 hα 28)) (S4 hu 30)
 have h29:(0:ℝ)<=463355476918012102672652719197790300193712035699097600000000000000000000000000*α^29*(17-α)^29:=
  RW (RW (by norm_num) (S4 hα 29)) (S4 hu 29)
 have h30:(0:ℝ)<=2482344082055683113128185595725000998635940934141870080000000000000000000000000*α^30*(17-α)^28:=
  RW (RW (by norm_num) (S4 hα 30)) (S4 hu 28)
 have h31:(0:ℝ)<=12369353793584370842106405783534323328114720329863004160000000000000000000000000*α^31*(17-α)^27:=
  RW (RW (by norm_num) (S4 hα 31)) (S4 hu 27)
 have h32:(0:ℝ)<=57300834405504520484711032055319485636127102860053708800000000000000000000000000*α^32*(17-α)^26:=
  RW (RW (by norm_num) (S4 hα 32)) (S4 hu 26)
 have h33:(0:ℝ)<=246613403330189144932245957910378250136137902552252416000000000000000000000000000*α^33*(17-α)^25:=
  RW (RW (by norm_num) (S4 hα 33)) (S4 hu 25)
 have h34:(0:ℝ)<=985246695411671462829426238732411673050896371023872000000000000000000000000000000*α^34*(17-α)^24:=
  RW (RW (by norm_num) (S4 hα 34)) (S4 hu 24)
 have h35:(0:ℝ)<=3649974776445129628396257437653948413551102593597440000000000000000000000000000000*α^35*(17-α)^23:=
  RW (RW (by norm_num) (S4 hα 35)) (S4 hu 23)
 have h36:(0:ℝ)<=12522828085409243337307923676013931236910302987550720000000000000000000000000000000*α^36*(17-α)^22:=
  RW (RW (by norm_num) (S4 hα 36)) (S4 hu 22)
 have h37:(0:ℝ)<=39731340789062838384502107867195079108983927708057600000000000000000000000000000000*α^37*(17-α)^21:=
  RW (RW (by norm_num) (S4 hα 37)) (S4 hu 21)
 have h38:(0:ℝ)<=116365100653574128528674694068315721419971773857792000000000000000000000000000000000*α^38*(17-α)^20:=
  RW (RW (by norm_num) (S4 hα 38)) (S4 hu 20)
 have h39:(0:ℝ)<=313971050757264181615490913824916376724876505907200000000000000000000000000000000000*α^39*(17-α)^19:=
  RW (RW (by norm_num) (S4 hα 39)) (S4 hu 19)
 have h40:(0:ℝ)<=778602881203434272472350446775468799876667539456000000000000000000000000000000000000*α^40*(17-α)^18:=
  RW (RW (by norm_num) (S4 hα 40)) (S4 hu 18)
 have h41:(0:ℝ)<=1769823234178269115425193251412793044953817153536000000000000000000000000000000000000*α^41*(17-α)^17:=
  RW (RW (by norm_num) (S4 hα 41)) (S4 hu 17)
 have h42:(0:ℝ)<=3676061908648613727975384722760757591726652129280000000000000000000000000000000000000*α^42*(17-α)^16:=
  RW (RW (by norm_num) (S4 hα 42)) (S4 hu 16)
 have h43:(0:ℝ)<=6952202666310032877475473290777345311129573785600000000000000000000000000000000000000*α^43*(17-α)^15:=
  RW (RW (by norm_num) (S4 hα 43)) (S4 hu 15)
 have h44:(0:ℝ)<=11922241592723733002313059523572394705939333120000000000000000000000000000000000000000*α^44*(17-α)^14:=
  RW (RW (by norm_num) (S4 hα 44)) (S4 hu 14)
 have h45:(0:ℝ)<=18450845478651168634684539530259247984017408000000000000000000000000000000000000000000*α^45*(17-α)^13:=
  RW (RW (by norm_num) (S4 hα 45)) (S4 hu 13)
 have h46:(0:ℝ)<=25626302281194153741004424813630605199042150400000000000000000000000000000000000000000*α^46*(17-α)^12:=
  RW (RW (by norm_num) (S4 hα 46)) (S4 hu 12)
 have h47:(0:ℝ)<=31735356381499745521943376637135285074788352000000000000000000000000000000000000000000*α^47*(17-α)^11:=
  RW (RW (by norm_num) (S4 hα 47)) (S4 hu 11)
 have h48:(0:ℝ)<=34773986078859125604170241648646078618789153800477215677912265790935664780750000000000*α^48*(17-α)^10:=
  RW (RW (by norm_num) (S4 hα 48)) (S4 hu 10)
 have h49:(0:ℝ)<=33406510810664082686608872230111026353099051641531587806834322064288344554180000000000*α^49*(17-α)^9:=
  RW (RW (by norm_num) (S4 hα 49)) (S4 hu 9)
 have h50:(0:ℝ)<=27820946523539616021999756980494999341031737804699133246948994617042670678045550000000*α^50*(17-α)^8:=
  RW (RW (by norm_num) (S4 hα 50)) (S4 hu 8)
 have h51:(0:ℝ)<=19791944456596303161181417657916215477628661862047060146272089595047078222827061000000*α^51*(17-α)^7:=
  RW (RW (by norm_num) (S4 hα 51)) (S4 hu 7)
 have h52:(0:ℝ)<=11779484527176566489160923853925282151874607361320815965499241151163816336970531507500*α^52*(17-α)^6:=
  RW (RW (by norm_num) (S4 hα 52)) (S4 hu 6)
 have h53:(0:ℝ)<=5685451710206041407628952698706724254113808400301600724661558108213464738446593549500*α^53*(17-α)^5:=
  RW (RW (by norm_num) (S4 hα 53)) (S4 hu 5)
 have h54:(0:ℝ)<=2124220422337628714954562682925792634155465583908214661397004639843167881489238854787*α^54*(17-α)^4:=
  RW (RW (by norm_num) (S4 hα 54)) (S4 hu 4)
 have h55:(0:ℝ)<=572909076732572616057605734230328840239193993814061157407956440967916397115623518120*α^55*(17-α)^3:=
  RW (RW (by norm_num) (S4 hα 55)) (S4 hu 3)
 have h56:(0:ℝ)<=99530623246032452139763064572679576747235355843313027086842616874975359183988464200*α^56*(17-α)^2:=
  RW (RW (by norm_num) (S4 hα 56)) (S4 hu 2)
 have h57:(0:ℝ)<=8820861539641882551843091227900257872626927159038875775406157756108783934565132000*α^57*(17-α)^1:=
  RW (RW (by norm_num) (S4 hα 57)) (S4 hu 1)
 have h58:(0:ℝ)<=161598081294237579548393327166198311182821276785721838823669379905701080186270000*α^58:=
  RW (by norm_num) (S4 hα 58)
 have hid:(17:ℝ)^58*(1122702787291394736448332031899900000000+19046325083555631071589567727384404000000*α+158421799401305511319831453323336122340000*α^2+861086144839783899262522290902928965732400*α^3+3439408019860839882261371580238947745811319*α^4+10763976190978343059270128976319908699279230*α^5+27482264870203746404049226779511973140100922*α^6+58851751350273881387953189525455032864879976*α^7+107855247587877306122230293103712405510570475*α^8+171759728691636266490365540891679381811794330*α^9+240529488382582584529650966973246412375404200*α^10+299026713527922503750214218383542861883052640*α^11+332584383792637363818110693156644176263245770*α^12+333049929303875184857821696251322094451555300*α^13+301880762905153988961008260011013859110924020*α^14+248778383542817950458457719347804130388393200*α^15+187098708657492312991354787006951375606496810*α^16+128821377534531366266108990532541378516293180*α^17+81419630849957631346647265524754482691775400*α^18+47345231058420765609063602657623737762737040*α^19+25377634631717199993415818405387727249820325*α^20+12558381461678887884336588690871882873720170*α^21+5744808624780589326694261819822529221060710*α^22+2431706095253331452737540626239749451182200*α^23+953157993950838580367703259303917955151865*α^24+346144642670223976596034179062502690180750*α^25+116495518414609472010567246197077176778320*α^26+36336281152740288609221052030650841399360*α^27+10502010275079971287850469706276099760700*α^28+2811408048396859598615803016678577566616*α^29+696637045577195749563697260889295071320*α^30+159631247175312590035611267009797954208*α^31+33785522480785269776966858820750983964*α^32+6594450665275339854415586104207300200*α^33+1184779969344702509178802875319571760*α^34+195478905533580848831244517654808400*α^35+29535092351319878473338799170306705*α^36+4072478636506932555839271140088690*α^37+510306927013451786184096375133350*α^38+57808428584128470185954723726040*α^39+5881482509330352987406470588525*α^40+532894392271418064251604942870*α^41+42515012647728027357611076360*α^42+2939585612233076406278632800*α^43+171946491190832176774496730*α^44+8163588014241841361016900*α^45+287999399301298111575540*α^46+5555726484083859953520*α^47-536551383276446293350*α^48-269167118332858968420*α^49-48279425158933803000*α^50-1759012112154436560*α^51+273395914772406495*α^52+6240162359537050*α^53-1129204084343291*α^54+41554143448524*α^55-721404477395*α^56+6229533730*α^57-21627837*α^58)=1122702787291394736448332031899900000000*(17-α)^58+388904288083346622931025909215729068000000*α^1*(17-α)^57+66095616740335374779150673987010161532260000*α^2*(17-α)^56+7345821640480281350499142140546658776321841200*α^3*(17-α)^55+600398748030850807066041679815685800572608040199*α^4*(17-α)^54+38479987967757849353019399973163199134827376858856*α^5*(17-α)^53+2013648131786096177205150562840212460891734276215217*α^6*(17-α)^52+88459088337848664272764574750756035751708812314589560*α^7*(17-α)^51+3328752627388631431253304215842302161184427248710824200*α^8*(17-α)^50+108955148579598077254581984889507974501857717600550300000*α^9*(17-α)^49+3139320986827193043298955183356728835782414071606732250000*α^10*(17-α)^48+80389849002074687648105368735226451202772917094058768000000*α^11*(17-α)^47+1843869779817877110104286469976591396926664444962705440000000*α^12*(17-α)^46+38126021284745149595963616317393007484187425284263404800000000*α^13*(17-α)^45+714519722771974812940511821448225512188719319523829280000000000*α^14*(17-α)^44+12192162072496626088921760868440507818256588279501222400000000000*α^15*(17-α)^43+190149195298252798424521646382266997826378949113808102400000000000*α^16*(17-α)^42+2719453325782140875058402865898661993411332371079473152000000000000*α^17*(17-α)^41+35765156781668343145270939254204039481078844597447447040000000000000*α^18*(17-α)^40+433581369383490123337920330591320005197369743601113088000000000000000*α^19*(17-α)^39+4855120840322429070915669670313005676027625016591872000000000000000000*α^20*(17-α)^38+50303800927352895844904371767120477621293024508175810560000000000000000*α^21*(17-α)^37+482953904720497092819809519030958414936076990756461772800000000000000000*α^22*(17-α)^36+4301697515309799266557277840727716853246295229412212736000000000000000000*α^23*(17-α)^35+35582005974740842580199098139010545771216816653126860800000000000000000000*α^24*(17-α)^34+273535549248031302586908863638264651412739231630163968000000000000000000000*α^25*(17-α)^33+1955426273644204648009173651834541693843095232637140992000000000000000000000*α^26*(17-α)^32+13004222926412994888311248631808734105341900865415413760000000000000000000000*α^27*(17-α)^31+80470387643773112884644249468688475191473557588882227200000000000000000000000*α^28*(17-α)^30+463355476918012102672652719197790300193712035699097600000000000000000000000000*α^29*(17-α)^29+2482344082055683113128185595725000998635940934141870080000000000000000000000000*α^30*(17-α)^28+12369353793584370842106405783534323328114720329863004160000000000000000000000000*α^31*(17-α)^27+57300834405504520484711032055319485636127102860053708800000000000000000000000000*α^32*(17-α)^26+246613403330189144932245957910378250136137902552252416000000000000000000000000000*α^33*(17-α)^25+985246695411671462829426238732411673050896371023872000000000000000000000000000000*α^34*(17-α)^24+3649974776445129628396257437653948413551102593597440000000000000000000000000000000*α^35*(17-α)^23+12522828085409243337307923676013931236910302987550720000000000000000000000000000000*α^36*(17-α)^22+39731340789062838384502107867195079108983927708057600000000000000000000000000000000*α^37*(17-α)^21+116365100653574128528674694068315721419971773857792000000000000000000000000000000000*α^38*(17-α)^20+313971050757264181615490913824916376724876505907200000000000000000000000000000000000*α^39*(17-α)^19+778602881203434272472350446775468799876667539456000000000000000000000000000000000000*α^40*(17-α)^18+1769823234178269115425193251412793044953817153536000000000000000000000000000000000000*α^41*(17-α)^17+3676061908648613727975384722760757591726652129280000000000000000000000000000000000000*α^42*(17-α)^16+6952202666310032877475473290777345311129573785600000000000000000000000000000000000000*α^43*(17-α)^15+11922241592723733002313059523572394705939333120000000000000000000000000000000000000000*α^44*(17-α)^14+18450845478651168634684539530259247984017408000000000000000000000000000000000000000000*α^45*(17-α)^13+25626302281194153741004424813630605199042150400000000000000000000000000000000000000000*α^46*(17-α)^12+31735356381499745521943376637135285074788352000000000000000000000000000000000000000000*α^47*(17-α)^11+34773986078859125604170241648646078618789153800477215677912265790935664780750000000000*α^48*(17-α)^10+33406510810664082686608872230111026353099051641531587806834322064288344554180000000000*α^49*(17-α)^9+27820946523539616021999756980494999341031737804699133246948994617042670678045550000000*α^50*(17-α)^8+19791944456596303161181417657916215477628661862047060146272089595047078222827061000000*α^51*(17-α)^7+11779484527176566489160923853925282151874607361320815965499241151163816336970531507500*α^52*(17-α)^6+5685451710206041407628952698706724254113808400301600724661558108213464738446593549500*α^53*(17-α)^5+2124220422337628714954562682925792634155465583908214661397004639843167881489238854787*α^54*(17-α)^4+572909076732572616057605734230328840239193993814061157407956440967916397115623518120*α^55*(17-α)^3+99530623246032452139763064572679576747235355843313027086842616874975359183988464200*α^56*(17-α)^2+8820861539641882551843091227900257872626927159038875775406157756108783934565132000*α^57*(17-α)^1+161598081294237579548393327166198311182821276785721838823669379905701080186270000*α^58:=by
  ring
 rcases le_total α (17/2) with h | h
 ·
  have hpos:(0:ℝ)<1122702787291394736448332031899900000000*(17-α)^58:=
   RX (by norm_num) (pow_pos (by linarith) 58)
  linarith
 ·
  have hpos:(0:ℝ)<161598081294237579548393327166198311182821276785721838823669379905701080186270000*α^58:=
   RX (by norm_num) (pow_pos (by linarith) 58)
  linarith
set_option maxHeartbeats 4000000 in
abbrev AN (hα:0<=α) (hα':α<=17):Ut α<1:=by
 have h3:(0:ℝ)<3+α:=LH hα
 have hg:(0:ℝ)<300+47*α-α^2:=by nlinarith
 have hgne:(300:ℝ)+47*α-α^2≠0:=hg.ne'
 have hc:c 101 α=(300+47*α-α^2)/(100*(3+α)):=by
  simp only [c,M]
  norm_num
  field_simp
  ring
 have hT1:T1 101 α
   =1600000*(100-2*α)^2*(3+α)^3/(721*(300+47*α-α^2)^4):=by
  simp only [T1,hc]
  norm_num
  field_simp
  ring
 have h48:(α/(3+α))^48*(3+α)^49=α^48*(3+α):=by
  rw [div_pow,show (3+α)^49=(3+α)^48*(3+α) from by ring,← mul_assoc,
   div_mul_cancel₀ _ (pow_ne_zero 48 h3.ne')]
 have t1:(1/6:ℝ)*(865200*(3+α)^49*(300+47*α-α^2)^4)=144200*(3+α)^49*(300+47*α-α^2)^4:=by
  ring
 have t2:1/(4*(3+α))*(865200*(3+α)^49*(300+47*α-α^2)^4)=216300*(3+α)^48*(300+47*α-α^2)^4:=by
  field_simp
  ring
 have t3:(1/200:ℝ)*(865200*(3+α)^49*(300+47*α-α^2)^4)=4326*(3+α)^49*(300+47*α-α^2)^4:=by
  ring
 have t4:1/(400*(3+α))*(865200*(3+α)^49*(300+47*α-α^2)^4)=2163*(3+α)^48*(300+47*α-α^2)^4:=by
  field_simp
  ring
 have t5:101/100*(1600000*(100-2*α)^2*(3+α)^3
    /(721*(300+47*α-α^2)^4))*(865200*(3+α)^49*(300+47*α-α^2)^4)
   =1939200000*(100-2*α)^2*(3+α)^52:=by
  have hne:(721:ℝ)*(300+47*α-α^2)^4≠0:=
   mul_ne_zero (by norm_num) (pow_ne_zero 4 hg.ne')
  rw [show 101/100*(1600000*(100-2*α)^2*(3+α)^3
      /(721*(300+47*α-α^2)^4))*(865200*(3+α)^49*(300+47*α-α^2)^4)
     =1600000*(100-2*α)^2*(3+α)^3
       /(721*(300+47*α-α^2)^4)*(721*(300+47*α-α^2)^4)
       *(1212*(3+α)^49) from by ring,
   div_mul_cancel₀ _ hne]
  ring
 have t6:(100-2*α)^2/100*101*99/(16*(3+α))*(α/(3+α))^48
    *(865200*(3+α)^49*(300+47*α-α^2)^4)
   =(21627837/4)*(100-2*α)^2*α^48*(300+47*α-α^2)^4:=by
  rw [show (100-2*α)^2/100*101*99/(16*(3+α))*(α/(3+α))^48
     *(865200*(3+α)^49*(300+47*α-α^2)^4)
    =((100-2*α)^2/100*101*99/(16*(3+α))*(865200*(300+47*α-α^2)^4))
     *((α/(3+α))^48*(3+α)^49) from by ring,h48]
  field_simp
  ring
 have hD:(0:ℝ)<865200*(3+α)^49*(300+47*α-α^2)^4:=by
  have h49:=pow_pos h3 49
  have hg4:=pow_pos hg 4
  positivity
 have hmul:(1-Ut α)*(865200*(3+α)^49*(300+47*α-α^2)^4)=1122702787291394736448332031899900000000+19046325083555631071589567727384404000000*α+158421799401305511319831453323336122340000*α^2+861086144839783899262522290902928965732400*α^3+3439408019860839882261371580238947745811319*α^4+10763976190978343059270128976319908699279230*α^5+27482264870203746404049226779511973140100922*α^6+58851751350273881387953189525455032864879976*α^7+107855247587877306122230293103712405510570475*α^8+171759728691636266490365540891679381811794330*α^9+240529488382582584529650966973246412375404200*α^10+299026713527922503750214218383542861883052640*α^11+332584383792637363818110693156644176263245770*α^12+333049929303875184857821696251322094451555300*α^13+301880762905153988961008260011013859110924020*α^14+248778383542817950458457719347804130388393200*α^15+187098708657492312991354787006951375606496810*α^16+128821377534531366266108990532541378516293180*α^17+81419630849957631346647265524754482691775400*α^18+47345231058420765609063602657623737762737040*α^19+25377634631717199993415818405387727249820325*α^20+12558381461678887884336588690871882873720170*α^21+5744808624780589326694261819822529221060710*α^22+2431706095253331452737540626239749451182200*α^23+953157993950838580367703259303917955151865*α^24+346144642670223976596034179062502690180750*α^25+116495518414609472010567246197077176778320*α^26+36336281152740288609221052030650841399360*α^27+10502010275079971287850469706276099760700*α^28+2811408048396859598615803016678577566616*α^29+696637045577195749563697260889295071320*α^30+159631247175312590035611267009797954208*α^31+33785522480785269776966858820750983964*α^32+6594450665275339854415586104207300200*α^33+1184779969344702509178802875319571760*α^34+195478905533580848831244517654808400*α^35+29535092351319878473338799170306705*α^36+4072478636506932555839271140088690*α^37+510306927013451786184096375133350*α^38+57808428584128470185954723726040*α^39+5881482509330352987406470588525*α^40+532894392271418064251604942870*α^41+42515012647728027357611076360*α^42+2939585612233076406278632800*α^43+171946491190832176774496730*α^44+8163588014241841361016900*α^45+287999399301298111575540*α^46+5555726484083859953520*α^47-536551383276446293350*α^48-269167118332858968420*α^49-48279425158933803000*α^50-1759012112154436560*α^51+273395914772406495*α^52+6240162359537050*α^53-1129204084343291*α^54+41554143448524*α^55-721404477395*α^56+6229533730*α^57-21627837*α^58:=by
  rw [Ut,hT1,sub_mul,one_mul,add_mul,add_mul,add_mul,add_mul,add_mul,
   t1,t2,t3,t4,t5,t6]
  ring
 rw [← sub_pos]
 have hF:=A7 hα hα'
 nlinarith [hmul,hF,hD]
abbrev EV {n:ℕ} (hn:101<=n) (hα:0<=α) (hα':α<=17)
  (hfeas:c n α^2<=A n α):R n α<1:=by
 have hcpos:(0:ℝ)<c n α:=by
  have:=BP hn hα hα'
  linarith
 exact lt_of_le_of_lt
  (RS (AC (by omega) hα hfeas hcpos) (AM hn hα hα'))
  (AN hα hα')
end Zx
namespace Zx
variable {α:ℝ}
abbrev KV {n:ℕ} (hn:5<=n) (hα:0<=α) (hα':α<=17)
  (hfeas:c n α^2<=A n α):R n α<1:=by
 rcases Rn n 101 with h | h
 ·
  exact Dy hn (by omega) hα hα' hfeas
 ·
  exact EV h hα hα' hfeas
abbrev KU {n:ℕ} (hn:5<=n) (hα:0<=α) (hα':α<=17)
  (hfeas:c n α^2<=A n α) (hstat:1<=R n α):False:=
 absurd hstat (not_le.2 (KV hn hα hα' hfeas))
end Zx
namespace Zx
open MeasureTheory
abbrev HS {n:ℕ} (hn:5<=n) {a x α:ℝ}
  (ha:0<a) (ha1:a<1) (hx:x^2<=1)
  (hα:α=M n*(1-a^2)/2)
  (hpolar:1<=∫ t in (0:ℝ)..1,Ah a x t^(((n:ℝ)-1)/2))
  (horigin:2*α+a*x<=(1-x^2)/(2*M n)
   +a^2*n*M n*∫ t in (0:ℝ)..1,t*QQ (a*x) (a^2) t^(((n:ℝ)-2)/2)):
  False:=by
 have hn2:2<=n:=by omega
 have hα0:0<α:=Bf hn2 ha1 ha.le hα
 have h3:(0:ℝ)<3+α:=by linarith
 have hfeas:(a*x)^2<=a^2:=by nlinarith [S5 a,S5 x]
 have hB0:0<=QQ (a*x) (a^2) 1:=Aq hfeas 1
 have hlt:=HQ hn2 hx hα hpolar
 have hbeta:QQ (a*x) (a^2) 1<=α/(3+α):=Bt hα0 hB0 hlt
 have hB1lt:QQ (a*x) (a^2) 1<1:=by
  have:α/(3+α)<1:=by rw [div_lt_one h3];linarith
  linarith
 have hlogb:Real.log α<=α*(1-QQ (a*x) (a^2) 1):=
  F4 hα0 hB1lt.le hlt
 have h17:α<=17:=Be hn ha ha1 hx hα hbeta hlogb horigin
 have h1le:=H9 hn ha ha1 hx hα hα0 hB1lt horigin
 have hstat:1<=R n α:=KW hn hx hα hα0 hbeta h1le
 exact absurd hstat
  (not_le.2 (KV hn hα0.le h17 (Dp hn2 hx hα hα0 hbeta)))
end Zx
namespace Zx
open Polynomial
open Complex (I)
abbrev KB {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) {a:ℝ} (ha0:0<a) (ha1:a<1)
  (hpa:p.eval (a:ℂ)=0):
  ∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ-(a:ℂ)‖<1:=by
 by_contra hcon
 have hcrit:∀ w:ℂ,(derivative p).eval w=0->1<=‖w-(a:ℂ)‖:=by
  intro w hw
  by_contra hlt
  exact hcon ⟨w,hw,not_le.1 hlt⟩
 obtain ⟨z,hzcard,hz1,hpz⟩:=Dj (by omega:1<=n) hdeg hroots hpa
 obtain ⟨q,hqcard,hq1,hq0,hpq⟩:=Dh hn hdeg hcrit
 have hp0:p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdeg
  omega
 have hc0:p.leadingCoeff≠0:=leadingCoeff_ne_zero.2 hp0
 have hpq':derivative p=C ((n:ℂ)*p.leadingCoeff)
   *((q.map (fun v=>(a:ℂ)-v⁻¹)).map (fun w=>X-C w)).prod:=by
  simp only [R7,QO]
  exact hpq
 have hne:((n:ℂ)-1)≠0:=by
  intro h
  have h1:(n:ℂ)=1:=by linear_combination h
  have h2:n=1:=by exact_mod_cast h1
  omega
 have hqne:q≠0:=by
  intro h
  rw [h,Multiset.card_zero] at hqcard
  omega
 have haC0:((a:ℝ):ℂ)≠0:=by
  simpa using RY ha0
 have haC2:((a:ℝ):ℂ)^2≠1:=by
  intro h
  have:(a:ℂ)^2=((a^2:ℝ):ℂ):=by push_cast;ring
  rw [this] at h
  have h1:a^2=1:=by exact_mod_cast h
  nlinarith [h1,ha0,ha1]
 have hstar:=H7 hn (a:=a)
  (by rw [abs_of_nonneg (RR ha0)];linarith) hz1
  (HR (c:=p.leadingCoeff) (a:=((a:ℝ):ℂ)) (n:=n) (z:=z) (q:=q) (p:=p)
   hc0 haC0 haC2 hzcard hqcard hq0 hpa hpz hpq')
  (IC (c:=p.leadingCoeff) (a:=((a:ℝ):ℂ)) (n:=n) (z:=z) (q:=q)
   (p:=p) hc0 hq0 hpz hpq')
 rcases (by omega:n<5∨5<=n) with hn5 | hn5
 ·
  exact Fk hn (by omega) ha0 ha1 hqcard hq1 hstar
 have hnR:(5:ℝ)<=(n:ℝ):=by exact_mod_cast hn5
 have hn1:(0:ℝ)<(n:ℝ)-1:=by linarith
 obtain ⟨x,y,hxy⟩:∃ x y:ℝ,q.sum=((n:ℂ)-1)*((x:ℂ)+(y:ℂ)*I):=by
  refine ⟨(q.sum/((n:ℂ)-1)).re,(q.sum/((n:ℂ)-1)).im,?_⟩
  rw [Complex.re_add_im,mul_div_cancel₀ _ hne]
 obtain ⟨hxre,hx2⟩:=Mg hn hqcard hq1 hxy
 have hpolar:=H6 hn (a:=a) (x:=x) hqcard hq1 hxre hstar
 have hcent:=BY (c:=p.leadingCoeff) (a:=((a:ℝ):ℂ)) (n:=n)
  (z:=z) (q:=q) (p:=p) hn hc0 hzcard hqcard hpz hpq'
 have hfirst:=DE (c:=p.leadingCoeff) (a:=((a:ℝ):ℂ)) (n:=n)
  (z:=z) (q:=q) (p:=p) hc0 haC0 hzcard hq0 hpa hpz hpq'
 have hsecond:=Ky (c:=p.leadingCoeff) (a:=((a:ℝ):ℂ)) (n:=n)
  (z:=z) (q:=q) (p:=p) hc0 hzcard hq0 hpz hpq'
 have horigin:=Hg (n:=n) (α:=M n*(1-a^2)/2) hn5 ha0 ha1 hqcard hqne
  hz1 hq1 hxy hcent hfirst hsecond rfl
 exact HS hn5 ha0 ha1 (by nlinarith [hx2,S5 y]) rfl hpolar
  horigin
abbrev KA {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) (hp0:p.eval 0=0):
  ∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ‖<1:=by
 by_contra hcon
 have hcrit:∀ w:ℂ,(derivative p).eval w=0->1<=‖w-(0:ℂ)‖:=by
  intro w hw
  rw [sub_zero]
  by_contra hlt
  exact hcon ⟨w,hw,not_le.1 hlt⟩
 obtain ⟨z,hzcard,hz1,hpz⟩:=Dj (by omega:1<=n) hdeg hroots hp0
 obtain ⟨q,hqcard,hq1,hq0,hpq⟩:=Dh hn hdeg hcrit
 have hpne:p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdeg
  omega
 have hc0:p.leadingCoeff≠0:=leadingCoeff_ne_zero.2 hpne
 have hpq':derivative p=C ((n:ℂ)*p.leadingCoeff)
   *((q.map (fun v=>(0:ℂ)-v⁻¹)).map (fun w=>X-C w)).prod:=by
  simp only [R7,QO]
  exact hpq
 have hkey:=IC (c:=p.leadingCoeff) (a:=(0:ℂ)) (n:=n) (z:=z) (q:=q)
  (p:=p) hc0 hq0 hpz hpq'
 have hnorm:=congrArg norm hkey
 rw [S0] at hnorm
 have h1:‖q.prod‖<=1:=Gv q hq1
 have h2:‖(z.map (fun w=>(0:ℂ)-w)).prod‖<=1:=by
  refine Gv _ ?_
  intro u hu
  obtain ⟨w,hw,rfl⟩:=Ra.1 hu
  simpa using hz1 w hw
 have h3:‖(n:ℂ)‖=(n:ℝ):=by simp
 rw [h3] at hnorm
 have h4:(2:ℝ)<=(n:ℝ):=by exact_mod_cast hn
 nlinarith [hnorm,h1,h2,S1 q.prod,S1 (z.map (fun w=>(0:ℂ)-w)).prod]
abbrev KC {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) {a:ℝ} (ha0:0<=a) (ha1:a<1)
  (hpa:p.eval (a:ℂ)=0):
  ∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ-(a:ℂ)‖<1:=by
 rcases eq_or_lt_of_le ha0 with hz | hz
 ·
  obtain ⟨ζ,hζ,hlt⟩:=KA hn hdeg hroots (by rw [← hz] at hpa;simpa using hpa)
  exact ⟨ζ,hζ,by rw [← hz];simpa using hlt⟩
 ·
  exact KB hn hdeg hroots hz ha1 hpa
end Zx
namespace Zx
open Polynomial
abbrev Da (u:ℂ) (s:Multiset ℂ):
  ((s.map (fun w=>X-C w)).prod).eval u=(s.map (fun w=>u-w)).prod:=by
 rw [eval_multiset_prod,R7]
 exact congrArg Multiset.prod (R5 rfl fun w _=>by simp)
abbrev D5 (u:ℂ):∀(s:Multiset ℂ),
  (derivative (s.map (fun w=>X-C w)).prod).eval u
   =L6 (s.map (fun w=>u-w)):=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rc,derivative_mul,derivative_sub,
   derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,
   eval_C]
  rw [ih,Da,Lf]
abbrev DV {z:ℂ} (hz:‖z‖<=1) (hz1:z≠1):
  (1:ℝ)/2<=(((1:ℂ)-z)⁻¹).re:=by
 have hne:(1:ℂ)-z≠0:=sub_ne_zero.2 (Ne.symm hz1)
 have hd:0<Complex.normSq ((1:ℂ)-z):=Complex.normSq_pos.2 hne
 have hsq:z.re^2+z.im^2<=1:=by
  have h:=Qa z
  rw [Q9] at h
  nlinarith [hz,S1 z,h]
 rw [Q5,le_div_iff₀ hd,Q9]
 simp only [Qs,Qr,Qm,Ql]
 nlinarith [hsq]
abbrev CX {v:ℂ} (hre:v.re=1) (hv:‖v‖<=1):v=1:=by
 have hsq:v.re^2+v.im^2<=1:=by
  have h:=Qa v
  rw [Q9] at h
  nlinarith [hv,S1 v,h]
 have him:v.im=0:=by nlinarith [hsq,hre,S5 v.im]
 apply Q4<;>simp [hre,him]
abbrev CZ {s:Multiset ℝ} (hs:∀ x∈s,0<=x) (h:s.sum=0):
  ∀ x∈s,x=0:=by
 intro x hx
 have hsplit:s.sum=x+(s.erase x).sum:=by
  conv_lhs=>rw [← Multiset.cons_erase hx]
  rw [Rf]
 have hrest:0<=(s.erase x).sum:=
  Rh fun y hy=>hs y (Multiset.mem_of_mem_erase hy)
 rw [hsplit] at h
 have:=hs x hx
 linarith
abbrev Lj (c:ℝ):∀(s:Multiset ℝ),(∀ x∈s,x<=c)->
  s.sum<=(s.card:ℝ)*c:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons v t ih=>
  intro h
  have hv:=h v (R9 v t)
  have ht:∀ x∈t,x<=c:=fun x hx=>h x (R8 hx)
  simp only [Rf,R1]
  push_cast
  linarith [ih ht]
abbrev BW (c:ℝ):∀(s:Multiset ℝ),(∀ x∈s,c<=x)->
  (s.card:ℝ)*c<=s.sum:=by
 intro s
 induction s using Multiset.induction_on with
 | empty=>intro _;simp
 | cons v t ih=>
  intro h
  have hv:=h v (R9 v t)
  have ht:∀ x∈t,c<=x:=fun x hx=>h x (R8 hx)
  simp only [Rf,R1]
  push_cast
  linarith [ih ht]
abbrev Ll (s:Multiset ℂ):
  (s.map (fun v=>1-v.re)).sum=(s.card:ℝ)-(s.map (fun v=>v.re)).sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons v t ih=>
  simp only [R6,Rf,R1,ih]
  push_cast
  ring
abbrev BL {n:ℕ} {Zs Qi:Multiset ℂ} (hn0:(n:ℂ)≠0)
  (hZ:∀ u∈Zs,u≠0) (hQ:∀ u∈Qi,u≠0)
  (hI:Zs.prod=(n:ℂ)*Qi.prod)
  (hII:2*L6 Zs=(n:ℂ)*L6 Qi):
  (Qi.map (fun u=>u⁻¹)).sum=2*(Zs.map (fun u=>u⁻¹)).sum:=by
 have hQ0:Qi.prod≠0:=Multiset.prod_ne_zero fun h=>hQ 0 h rfl
 have h1:=Ix Zs hZ
 have h2:=Ix Qi hQ
 have h:(n:ℂ)*Qi.prod*(2*(Zs.map (fun u=>u⁻¹)).sum)
   =(n:ℂ)*Qi.prod*(Qi.map (fun u=>u⁻¹)).sum:=by
  linear_combination (-2*(Zs.map (fun u=>u⁻¹)).sum)*hI+2*h1+hII-(n:ℂ)*h2
 exact (mul_left_cancel₀ (mul_ne_zero hn0 hQ0) h).symm
abbrev Bb {N:ℕ} {qs zs:Multiset ℂ}
  (hqcard:qs.card=N) (hzcard:zs.card=N)
  (hq1:∀ v∈qs,‖v‖<=1) (hz1:∀ w∈zs,‖w‖<=1) (hzne:∀ w∈zs,w≠1)
  (hBR:qs.sum=2*(zs.map (fun w=>((1:ℂ)-w)⁻¹)).sum):
  ∀ v∈qs,v=1:=by
 have hupper:(qs.map (fun v=>v.re)).sum<=(N:ℝ):=by
  have h:=Lj 1 (qs.map (fun v=>v.re)) (by
   intro r hr
   obtain ⟨v,hv,rfl⟩:=Ra.1 hr
   exact (Qn v).trans (hq1 v hv))
  rwa [R2,hqcard,mul_one] at h
 have hlower:(N:ℝ)<=(qs.map (fun v=>v.re)).sum:=by
  have h:=BW (1/2) (zs.map (fun w=>(((1:ℂ)-w)⁻¹).re)) (by
   intro r hr
   obtain ⟨w,hw,rfl⟩:=Ra.1 hr
   exact DV (hz1 w hw) (hzne w hw))
  rw [R2,hzcard] at h
  have hmapre:(zs.map (fun w=>(((1:ℂ)-w)⁻¹).re)).sum
    =(zs.map (fun w=>((1:ℂ)-w)⁻¹)).sum.re:=by
   rw [← Lm,R7]
   rfl
  have hre:(qs.map (fun v=>v.re)).sum
    =2*(zs.map (fun w=>(((1:ℂ)-w)⁻¹).re)).sum:=by
   rw [Lm,hBR,hmapre,Q7]
   simp
  rw [hre]
  linarith
 have heq:(qs.map (fun v=>1-v.re)).sum=0:=by
  rw [Ll,hqcard]
  linarith
 intro v hv
 refine CX ?_ (hq1 v hv)
 have hzero:=CZ (s:=qs.map (fun v=>1-v.re)) (by
  intro r hr
  obtain ⟨u,hu,rfl⟩:=Ra.1 hr
  have:=(Qn u).trans (hq1 u hu)
  linarith) heq (1-v.re) (Multiset.mem_map_of_mem _ hv)
 linarith
abbrev Ko {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) (hp1:p.eval 1=0):
  (∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ-1‖<1)
   ∨p=C p.leadingCoeff*(X^n-1):=by
 by_cases hex:∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ-1‖<1
 ·
  exact Or.inl hex
 refine Or.inr ?_
 have hcrit:∀ w:ℂ,(derivative p).eval w=0->1<=‖w-1‖:=by
  intro w hw
  by_contra hlt
  exact hex ⟨w,hw,not_le.1 hlt⟩
 have hpne:p≠0:=by
  intro h
  rw [h,natDegree_zero] at hdeg
  omega
 have hc0:p.leadingCoeff≠0:=leadingCoeff_ne_zero.2 hpne
 have hn0:(n:ℂ)≠0:=by
  intro h
  have h1:n=0:=by exact_mod_cast h
  omega
 obtain ⟨z,hzcard,hz1,hpz⟩:=Dj (by omega:1<=n) hdeg hroots hp1
 obtain ⟨q,hqcard,hq1,hq0,hpq⟩:=Dh hn hdeg hcrit
 have hpq':derivative p=C ((n:ℂ)*p.leadingCoeff)
   *((q.map (fun v=>(1:ℂ)-v⁻¹)).map (fun u=>X-C u)).prod:=by
  simp only [R7,QO]
  exact hpq
 have hp'1:(derivative p).eval 1≠0:=fun h=>hex ⟨1,h,by simp⟩
 have hd1:derivative p=C p.leadingCoeff
   *((z.map (fun w=>X-C w)).prod
    +(X-C 1)*derivative (z.map (fun w=>X-C w)).prod):=by
  conv_lhs=>rw [hpz]
  rw [derivative_C_mul,derivative_mul,derivative_sub,derivative_X,derivative_C,
   sub_zero,one_mul]
 have hd2:derivative (derivative p)=C p.leadingCoeff
   *(2*derivative (z.map (fun w=>X-C w)).prod
    +(X-C 1)*derivative (derivative (z.map (fun w=>X-C w)).prod)):=by
  rw [hd1,derivative_C_mul,derivative_add,derivative_mul,derivative_sub,derivative_X,
   derivative_C,sub_zero,one_mul]
  ring
 have hA:(derivative p).eval 1=p.leadingCoeff*(z.map (fun w=>(1:ℂ)-w)).prod:=by
  rw [hd1]
  simp [Da]
 have hB:(derivative (derivative p)).eval 1
   =p.leadingCoeff*(2*L6 (z.map (fun w=>(1:ℂ)-w))):=by
  rw [hd2]
  simp [D5]
 have hmapq:(q.map (fun v=>(1:ℂ)-v⁻¹)).map (fun u=>(1:ℂ)-u)
   =q.map (fun v=>v⁻¹):=by
  rw [R7]
  exact R5 rfl fun v _=>by simp
 have hC:(derivative p).eval 1
   =(n:ℂ)*p.leadingCoeff*(q.map (fun v=>v⁻¹)).prod:=by
  rw [hpq',eval_mul,eval_C,Da,hmapq]
 have hD:(derivative (derivative p)).eval 1
   =(n:ℂ)*p.leadingCoeff*L6 (q.map (fun v=>v⁻¹)):=by
  rw [hpq',derivative_C_mul,eval_mul,eval_C,D5,hmapq]
 have hI:(z.map (fun w=>(1:ℂ)-w)).prod=(n:ℂ)*(q.map (fun v=>v⁻¹)).prod:=by
  refine mul_left_cancel₀ hc0 ?_
  have h:=hA.symm.trans hC
  linear_combination h
 have hII:2*L6 (z.map (fun w=>(1:ℂ)-w))
   =(n:ℂ)*L6 (q.map (fun v=>v⁻¹)):=by
  refine mul_left_cancel₀ hc0 ?_
  have h:=hB.symm.trans hD
  linear_combination h
 have hZ0:(z.map (fun w=>(1:ℂ)-w)).prod≠0:=by
  intro h
  exact hp'1 (by rw [hA,h,mul_zero])
 have hZne:∀ u∈z.map (fun w=>(1:ℂ)-w),u≠0:=by
  intro u hu hu0
  exact hZ0 (Multiset.prod_eq_zero (hu0 ▸ hu))
 have hzne:∀ w∈z,w≠1:=by
  intro w hw hw1
  exact hZne ((1:ℂ)-w) (Multiset.mem_map_of_mem _ hw) (by rw [hw1];ring)
 have hQne:∀ u∈q.map (fun v=>v⁻¹),u≠0:=by
  intro u hu
  obtain ⟨v,hv,rfl⟩:=Ra.1 hu
  exact inv_ne_zero (hq0 v hv)
 have hBRraw:=BL (n:=n) hn0 hZne hQne hI hII
 have hQiinv:((q.map (fun v=>v⁻¹)).map (fun u=>u⁻¹)).sum=q.sum:=by
  rw [R7]
  simp
 have hZsinv:(z.map (fun w=>(1:ℂ)-w)).map (fun u=>u⁻¹)
   =z.map (fun w=>((1:ℂ)-w)⁻¹):=by
  rw [R7]
  rfl
 rw [hQiinv,hZsinv] at hBRraw
 have hqone:=Bb hqcard hzcard hq1 hz1 hzne hBRraw
 have hderivX:derivative p=C ((n:ℂ)*p.leadingCoeff)*X^(n-1):=by
  rw [hpq]
  congr 1
  have hmap:q.map (fun v=>X-C ((1:ℂ)-v⁻¹))
    =Multiset.replicate q.card (X:ℂ[X]):=by
   rw [← Multiset.map_const']
   exact R5 rfl fun v hv=>by rw [hqone v hv];simp
  rw [hmap,Multiset.prod_replicate,hqcard]
 have hdz:derivative (p-C p.leadingCoeff*X^n)=0:=by
  rw [derivative_sub,hderivX,derivative_C_mul,derivative_X_pow,map_mul]
  ring
 have hdeg0:(p-C p.leadingCoeff*X^n).natDegree=0:=derivative_eq_zero.1 hdz
 obtain ⟨d,hd⟩:=natDegree_eq_zero.1 hdeg0
 have hdval:d= -p.leadingCoeff:=by
  have h:=congrArg (Polynomial.eval (1:ℂ)) hd
  simpa [hp1] using h
 have hCd:(C d:ℂ[X])= -C p.leadingCoeff:=by rw [hdval,map_neg]
 linear_combination-hd+hCd
abbrev Kz {n:ℕ} (hn:2<=n) {p:ℂ[X]} (hdeg:p.natDegree=n)
  (hroots:∀ w∈p.roots,‖w‖<=1) (hp1:p.eval 1=0):
  ∃ ζ:ℂ,(derivative p).eval ζ=0∧‖ζ-1‖<=1:=by
 rcases Ko hn hdeg hroots hp1 with ⟨ζ,hζ,hlt⟩ | hext
 ·
  exact ⟨ζ,hζ,RR hlt⟩
 refine ⟨0,?_,by norm_num⟩
 rw [hext,derivative_C_mul,derivative_sub,derivative_X_pow,derivative_one]
 simp [zero_pow (by omega:n-1≠0)]
end Zx
namespace Z4
abbrev BJ (b z:ℂ):
  ‖1-b*conj z‖^2-‖b-z‖^2=(1-‖b‖^2)*(1-‖z‖^2):=by
 simp only [Qq,Q9,Qs,Qr,
  Q7,Q6,Complex.conj_re,Complex.conj_im,
  Qm,Ql]
 ring
abbrev BI (b z:ℂ) (hb:‖b‖<=1) (hz:‖z‖<=1):
  ‖b-z‖<=‖1-b*conj z‖:=by
 have h0:=RW (show 0<=1-‖b‖^2 by nlinarith [S1 b])
  (show 0<=1-‖z‖^2 by nlinarith [S1 z])
 have h:=BJ b z
 nlinarith [S1 (b-z),S1 (1-b*conj z)]
abbrev Ju (u:ℂ) (hu:‖u‖<1):
  (1/2:ℝ)<=((1-u)⁻¹).re:=by
 have hn:1-u≠0:=by
  intro h
  have he:u=1:=by linear_combination-h
  rw [he] at hu
  norm_num at hu
 have hp:=Complex.normSq_pos.mpr hn
 have hs:u.re^2+u.im^2<=1:=by
  have h:‖u‖^2<=1:=by nlinarith [S1 u]
  simpa only [Qq,Q9,← pow_two] using h
 rw [Q5]
 apply (le_div_iff₀ hp).2
 simp only [Qs,Qr,Qm,Ql,
  Q9]
 nlinarith [hs]
abbrev BG (b z:ℂ):‖1-b*conj z‖=‖1-conj b*z‖:=by
 calc
  _=‖conj (1-b*conj z)‖:=(Qb _).symm
  _=_:=by simp
abbrev Jy (b z:ℂ) (hb:b≠0):
  ‖1-b*conj z‖=‖b‖*‖(conj b)⁻¹-z‖:=by
 rw [BG]
 have hc:conj b≠0:=by simpa using hb
 have he:1-conj b*z=conj b*((conj b)⁻¹-z):=by
  rw [mul_sub,mul_inv_cancel₀ hc]
 rw [he,S0,Qb]
abbrev Dc (P:Polynomial ℂ) (hP:P.Monic) (n:ℕ) (z:Fin n->ℂ)
  (hz:(List.ofFn z:Multiset ℂ)=P.roots) (x:ℂ):
  P.eval x=∏ i,(x-z i):=by
 rw [(QP P).eval_eq_prod_roots_of_monic hP,← hz,
  R4,Rb,QU,QY]
 rfl
abbrev D8 (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (x:ℂ):
  P.derivative.eval x=((m+1:ℕ):ℂ)*∏ i,(x-w i):=by
 rw [(QP P.derivative).eval_eq_prod_roots,
  Rs,hP.leadingCoeff,hdeg,one_mul,← hw,
  R4,Rb,QU,QY]
 rfl
abbrev Fc (P:Polynomial ℂ) (n:ℕ) (z:Fin n->ℂ)
  (hz:(List.ofFn z:Multiset ℂ)=P.roots) (x:ℂ) (hx:P.eval x≠0):
  P.derivative.eval x/P.eval x=∑ i,(x-z i)⁻¹:=by
 rw [(QP P).eval_derivative_div_eval_of_ne_zero hx,← hz,
  R4,Re,QU,QZ]
 simp only [QN,one_div]
abbrev Jt (n:ℕ) (z:Fin n->ℂ) (hz:∀ i,‖z i‖<=1)
  (b:ℂ) (hb:‖b‖<1):
  (n:ℝ)/2<=(∑ i,(1-conj b*z i)⁻¹).re:=by
 have hpoint (i:Fin n):(1/2:ℝ)<=((1-conj b*z i)⁻¹).re:=by
  apply Ju
  rw [S0,Qb]
  have h:=RU (hz i) (S1 b)
  nlinarith [h,hb]
 have h:=QG (s:=Finset.univ) (fun i hi=>hpoint i)
 simpa [div_eq_mul_inv] using h
abbrev FA (P:Polynomial ℂ) (hP:P.Monic) (n:ℕ)
  (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hunit:∀ i,‖z i‖<=1) (b:ℂ) (hb:‖b‖<=1) (hb0:b≠0):
  ‖P.eval b‖<=‖b‖^n*‖P.eval ((conj b)⁻¹)‖:=by
 rw [Dc P hP n z hz b,Dc P hP n z hz ((conj b)⁻¹),
  Qd,Qd]
 calc
  _<=∏ i,‖1-b*conj (z i)‖:=by
   apply Qy
   ·
    intro i hi
    exact S1 _
   ·
    intro i hi
    exact BI b (z i) hb (hunit i)
  _=∏ i,(‖b‖*‖(conj b)⁻¹-z i‖):=by
   apply Qw rfl
   intro i hi
   exact Jy b (z i) hb0
  _=_:=by rw [Qz];simp
abbrev Cw (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (b:ℂ) (hb:b≠0):
  ((m+1:ℕ):ℝ)*(∏ i,‖1-b*conj (w i)‖)=
   ‖b‖^m*‖P.derivative.eval ((conj b)⁻¹)‖:=by
 have hprod:(∏ i,‖1-b*conj (w i)‖)=
   ‖b‖^m*∏ i,‖(conj b)⁻¹-w i‖:=by
  simp_rw [Jy b _ hb]
  rw [Qz]
  simp
 rw [D8 P hP m hdeg w hw,
  S0,Qc,Qd,hprod]
 ring
abbrev CQ (P:Polynomial ℂ) (hP:P.Monic) (n:ℕ)
  (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hunit:∀ i,‖z i‖<=1) (b:ℂ) (hb:‖b‖<1) (hb0:b≠0):
  (n:ℝ)/2*‖P.eval ((conj b)⁻¹)‖<=
   ‖(conj b)⁻¹‖*‖P.derivative.eval ((conj b)⁻¹)‖:=by
 let x:ℂ:=(conj b)⁻¹
 have hc:conj b≠0:=by simpa using hb0
 have hbp:0<‖b‖:=norm_pos_iff.mpr hb0
 have hxp:1<‖x‖:=by
  dsimp [x]
  rw [norm_inv,Qb]
  exact (one_lt_inv₀ hbp).2 hb
 have hne (i:Fin n):x-z i≠0:=by
  intro h
  have he:x=z i:=sub_eq_zero.mp h
  have hn:=hunit i
  rw [← he] at hn
  linarith
 have hPx:P.eval x≠0:=by
  rw [Dc P hP n z hz]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact hne i
 have hq (i:Fin n):x*(x-z i)⁻¹=(1-conj b*z i)⁻¹:=by
  have hu:‖conj b*z i‖<1:=by
   rw [S0,Qb]
   have h:=RU (hunit i) (S1 b)
   nlinarith [h,hb]
  have hu0:1-conj b*z i≠0:=by
   intro hh
   have he:conj b*z i=1:=by linear_combination-hh
   rw [he] at hu
   norm_num at hu
  dsimp [x]
  field_simp [hc,hne i,hu0]
  <;>ring
 have heq:x*(P.derivative.eval x/P.eval x)=∑ i,(1-conj b*z i)⁻¹:=by
  rw [Fc P n z hz x hPx,Qv]
  apply QB rfl
  intro i hi
  exact hq i
 have hnorm:(n:ℝ)/2<=‖x*(P.derivative.eval x/P.eval x)‖:=by
  rw [heq]
  exact (Jt n z hunit b hb).trans (Qn _)
 rw [S0,RZ,← mul_div_assoc] at hnorm
 exact (le_div_iff₀ (norm_pos_iff.mpr hPx)).1 hnorm
abbrev HT (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hunit:∀ i,‖z i‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (b:ℂ) (hb:‖b‖<1):
  ‖P.eval b‖<=2*(∏ i,‖1-b*conj (w i)‖):=by
 by_cases hb0:b=0
 ·
  have hp0:‖P.eval 0‖<=1:=by
   rw [Dc P hP (m+1) z hz 0,Qd]
   have hprod:=Qy (s:=Finset.univ)
    (f:=fun i=>‖(0:ℂ)-z i‖) (g:=fun _=>(1:ℝ))
    (fun i hi=>S1 _) (fun i hi=>by simpa using hunit i)
   simpa using hprod
  simpa [hb0] using hp0.trans (show (1:ℝ)<=2 by norm_num)
 ·
  have hA:=FA P hP (m+1) z hz hunit b hb.le hb0
  have hB:=CQ P hP (m+1) z hz hunit b hb hb0
  have hC:=Cw P hP m hdeg w hw b hb0
  have hbp:0<‖b‖:=norm_pos_iff.mpr hb0
  have hp:‖b‖^(m+1)*‖(conj b)⁻¹‖=‖b‖^m:=by
   rw [norm_inv,Qb,pow_succ,mul_assoc,mul_inv_cancel₀ (RY hbp),mul_one]
  have hN:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
  have hA':=RU hA (show 0<=((m+1:ℕ):ℝ)/2 by positivity)
  have hB':=RU hB (S4 (S1 b) (m+1))
  have hfinal:((m+1:ℕ):ℝ)/2*‖P.eval b‖<=
    ((m+1:ℕ):ℝ)*(∏ i,‖1-b*conj (w i)‖):=by
   calc
    _<=((m+1:ℕ):ℝ)/2*(‖b‖^(m+1)*‖P.eval ((conj b)⁻¹)‖):=hA'
    _<=(‖b‖^(m+1)*‖(conj b)⁻¹‖)*‖P.derivative.eval ((conj b)⁻¹)‖:=by nlinarith [hB']
    _=‖b‖^m*‖P.derivative.eval ((conj b)⁻¹)‖:=by rw [hp]
    _=_:=hC.symm
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith [hfinal]
end Z4
namespace Z1
abbrev Gm (z:ℂ):
  ‖z‖<=Real.exp ((‖z‖^2-1)/2):=by
 have he:=Ru (‖z‖^2-1)
 have heq:Real.exp ((‖z‖^2-1)/2)^2=Real.exp (‖z‖^2-1):=by
  rw [pow_two,← Rv]
  congr 1
  ring
 rw [← heq] at he
 nlinarith [S1 z,Rz ((‖z‖^2-1)/2)]
abbrev Gz {ι:Type*} (s:Finset ι) (z:ι->ℂ):
  ‖∏ j∈s,z j‖<=Real.exp ((∑ j∈s,(‖z j‖^2-1))/2):=by
 calc
  _<=∏ j∈s,‖z j‖:=(Qd s z).le
  _<=∏ j∈s,Real.exp ((‖z j‖^2-1)/2):=by
   apply Qy
   ·
    intro i hi
    exact S1 _
   ·
    intro i hi
    exact Gm _
  _=_:=by
   rw [← RA]
   exact congrArg Real.exp (QE s (fun j=>‖z j‖^2-1) 2).symm
end Z1
namespace Z5
abbrev JD (b w:ℂ):
  ‖1-b*conj w‖^2=1-2*(b*conj w).re+‖b‖^2*‖w‖^2:=by
 have he (v:ℂ):‖1-v‖^2=1-2*v.re+‖v‖^2:=by
  simp only [Qq,Q9,Qs,
   Qr,Qm,Ql]
  ring
 rw [he,S0,Qb,mul_pow]
abbrev Fp (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,‖w j‖<=1):‖(∑ j,w j)/(m:ℂ)‖<=1:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 rw [RZ,Qc]
 apply (div_le_iff₀ hp).2
 have h:=(norm_sum_le Finset.univ w).trans (QG (s:=Finset.univ)
  (fun j hj=>hw j))
 simpa using h
abbrev JE (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,‖w j‖<=1) (b:ℂ):
  ‖∏ j,(1-b*conj (w j))‖<=
   Real.exp ((m:ℝ)*(-(b*conj ((∑ j,w j)/(m:ℂ))).re+‖b‖^2/2)):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hmc:(m:ℂ)≠0:=by exact_mod_cast Ro hm
 have hpoint (j:Fin m):‖1-b*conj (w j)‖^2-1<=
   -2*(b*conj (w j)).re+‖b‖^2:=by
  rw [JD]
  have hh:‖w j‖^2<=1:=by nlinarith [S1 (w j),hw j]
  have h:=RU hh (S5 ‖b‖)
  nlinarith [h]
 have hs:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 have hsum:∑ j,(-2*(b*conj (w j)).re+‖b‖^2)=
   -2*(b*conj (∑ j,w j)).re+(m:ℝ)*‖b‖^2:=by
  simp only [map_sum,Qv,Qo,QA,
   QC,Qt,Fintype.card_fin,nsmul_eq_mul]
 rw [hsum] at hs
 have he:b*conj (∑ j,w j)=
   (m:ℂ)*(b*conj ((∑ j,w j)/(m:ℂ))):=by
  have hc:conj ((∑ j,w j)/(m:ℂ))*(m:ℂ)=conj (∑ j,w j):=by
   have hh:=congrArg (conj:ℂ->ℂ) (div_mul_cancel₀ (∑ j,w j) hmc)
   simpa using hh
  rw [← hc]
  ring
 have hre:(b*conj (∑ j,w j)).re=
   (m:ℝ)*(b*conj ((∑ j,w j)/(m:ℂ))).re:=by
  rw [he]
  simp
 rw [hre] at hs
 have hb:=Z1.Gz Finset.univ (fun j=>1-b*conj (w j))
 apply hb.trans
 apply Real.exp_le_exp.mpr
 nlinarith [hs]
abbrev I4 (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:0<m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1) (b:ℂ) (hb:‖b‖<1):
  ‖P.eval b‖<=2*
   Real.exp ((m:ℝ)*(-(b*conj ((∑ j,w j)/(m:ℂ))).re+‖b‖^2/2)):=by
 have h:=Z4.HT P hP m hdeg
  z hz hzUnit w hw b hb
 have he:=JE m hm w hwUnit b
 rw [Qd] at he
 exact h.trans (RU he (by norm_num))
end Z5
namespace Zb
abbrev KS (z0 z1:ℂ) (t:ℝ) (ht:0<=t) (ht1:t<=1):
  ‖((1-t:ℝ):ℂ)*z0+(t:ℂ)*z1‖^2<=
   (1-t)*‖z0‖^2+t*‖z1‖^2:=by
 have hId:(1-t)*‖z0‖^2+t*‖z1‖^2-
   ‖((1-t:ℝ):ℂ)*z0+(t:ℂ)*z1‖^2=
   t*(1-t)*‖z0-z1‖^2:=by
  simp only [Qq,Q9,Q2,Q1,
   Q7,Q6,Qh,Qf,
   Qs,Qr,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
  ring
 have hh:=RW (RW ht (sub_nonneg.mpr ht1)) (S5 ‖z0-z1‖)
 linarith
abbrev IF (m:ℕ) (z0 z1:Fin m->ℂ) (eta t:ℝ)
  (ht:0<=t) (ht1:t<=1)
  (h0:(∑ j,‖z0 j‖^2)<=(m:ℝ)*(1-eta))
  (h1:(∑ j,‖z1 j‖^2)<=(m:ℝ)*(1-eta)):
  ‖∏ j,(((1-t:ℝ):ℂ)*z0 j+(t:ℂ)*z1 j)‖<=
   Real.exp (-(m:ℝ)*eta/2):=by
 have hs:=QG (s:=Finset.univ) (fun j hj=>KS (z0 j) (z1 j) t ht ht1)
 simp only [QA,← Qv] at hs
 have hc0:=RU h0 (sub_nonneg.mpr ht1)
 have hc1:=RU h1 ht
 have hsum:(∑ j,‖((1-t:ℝ):ℂ)*z0 j+(t:ℂ)*z1 j‖^2)<=
   (m:ℝ)*(1-eta):=by nlinarith only [hs,hc0,hc1]
 have hb:=Z1.Gz Finset.univ
  (fun j=>((1-t:ℝ):ℂ)*z0 j+(t:ℂ)*z1 j)
 apply hb.trans
 apply Real.exp_le_exp.mpr
 simp only [QM,QC,Qt,
  Fintype.card_fin,nsmul_eq_mul,mul_one]
 nlinarith only [hsum]
abbrev CS
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1) (eta:ℝ) (he:0<=eta) (he1:eta<=1)
  (hK:(∑ j,‖w j‖^2)<=(m:ℝ)*(1-eta))
  (z:ℂ) (hz:‖z‖<=eta/8):
  ‖P.derivative.eval z‖<=((m+1:ℕ):ℝ)*Real.exp (-eta*(m:ℝ)/4):=by
 have hpoint (j:Fin m):‖z-w j‖^2<=‖w j‖^2+‖z‖^2+2*‖z‖:=by
  have ht:=S3 z (w j)
  have hh:=RU (hwUnit j) (show 0<=2*‖z‖ by positivity)
  nlinarith [S1 (z-w j),S1 z,S1 (w j)]
 have hsum:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 simp only [QA,QC,Qt,
  Fintype.card_fin,nsmul_eq_mul] at hsum
 have hzSq:‖z‖^2<=eta^2/64:=by
  have hh:=mul_self_le_mul_self (S1 z) hz
  nlinarith only [hh]
 have heSq:eta^2<=eta:=by nlinarith [RW he (sub_nonneg.mpr he1)]
 have hzBound:‖z‖^2+2*‖z‖<=eta/2:=by nlinarith only [hz,hzSq,heSq,he]
 have hmBound:=RU hzBound (Rk m:(0:ℝ)<=m)
 have hsum':(∑ j,‖z-w j‖^2)<=(m:ℝ)*(1-eta/2):=by
  nlinarith only [hsum,hK,hmBound]
 have hp:=Z1.Gz Finset.univ (fun j=>z-w j)
 have hp':‖∏ j,(z-w j)‖<=Real.exp (-eta*(m:ℝ)/4):=by
  apply hp.trans
  apply Real.exp_le_exp.mpr
  simp only [QM,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith only [hsum']
 calc
  ‖P.derivative.eval z‖=((m+1:ℕ):ℝ)*‖∏ j,(z-w j)‖:=by
   rw [Z4.D8 P hP m hdeg w hw,
    S0,Qc]
  _<=((m+1:ℕ):ℝ)*Real.exp (-eta*(m:ℝ)/4):=
   RU hp' (Rk (m+1))
end Zb
namespace Zb
abbrev GH (q:ℂ) (s:ℝ):
  ‖1+(s:ℂ)*q‖^2=1+2*s*q.re+s^2*‖q‖^2:=by
 simp only [Qq,Q9,Q2,Q1,
  Q7,Q6,Qm,Ql,
  Qh,Qf,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
 ring
abbrev E1 (m:ℕ) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (gamma s:ℝ)
  (hg:0<=gamma) (hs:0<=s) (hsG:s<=gamma/4)
  (hMean:(∑ j,q j).re<= -(m:ℝ)*gamma):
  (∑ j,‖1+(s:ℂ)*q j‖^2)<=(m:ℝ)*(1-s*gamma):=by
 have hq2:(∑ j,‖q j‖^2)<=(m:ℝ)*4:=by
  have hh:=QG (s:=Finset.univ) (fun j hj=>
   show ‖q j‖^2<=(4:ℝ) by nlinarith [hq j,S1 (q j)])
  simpa using hh
 have heq:(∑ j,‖1+(s:ℂ)*q j‖^2)=
   (m:ℝ)+2*s*(∑ j,q j).re+s^2*(∑ j,‖q j‖^2):=by
  simp_rw [GH]
  simp only [QA,← Qv,Qo,
   QC,Qt,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hlin:=RU hMean (show 0<=2*s by positivity)
 have hquad:=RU hq2 (S5 s)
 have hss:4*s^2<=s*gamma:=by
  nlinarith only [RU hsG hs]
 have hmm:=RU hss (Rk m:(0:ℝ)<=m)
 rw [heq]
 nlinarith only [hlin,hquad,hmm]
abbrev IG (m:ℕ) (q:Fin m->ℂ)
  (s a eta t:ℝ) (hsa:s<=a) (hts:s<=t) (hta:t<=a)
  (h0:(∑ j,‖1+(s:ℂ)*q j‖^2)<=(m:ℝ)*(1-eta))
  (h1:(∑ j,‖1+(a:ℂ)*q j‖^2)<=(m:ℝ)*(1-eta)):
  ‖∏ j,(1+(t:ℂ)*q j)‖<=Real.exp (-(m:ℝ)*eta/2):=by
 by_cases heq:a=s
 ·
  have hts':t=s:=by linarith
  subst t
  have hb:=Z1.Gz Finset.univ
   (fun j=>1+(s:ℂ)*q j)
  apply hb.trans
  apply Real.exp_le_exp.mpr
  simp only [QM,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith only [h0]
 ·
  have hap:0<a-s:=by have:s<a:=RT hsa (Ne.symm heq);linarith
  let u:ℝ:=(t-s)/(a-s)
  have hu0:0<=u:=div_nonneg (sub_nonneg.mpr hts) hap.le
  have hu1:u<=1:=by
   dsimp [u]
   apply (div_le_iff₀ hap).2
   linarith
  have hb:=IF m (fun j=>1+(s:ℂ)*q j)
   (fun j=>1+(a:ℂ)*q j) eta u hu0 hu1 h0 h1
  have hid (j:Fin m):
    (((1-u:ℝ):ℂ)*(1+(s:ℂ)*q j)+
     (u:ℂ)*(1+(a:ℂ)*q j))=1+(t:ℂ)*q j:=by
   dsimp [u]
   push_cast
   have hn:(a:ℂ)-(s:ℂ)≠0:=by exact_mod_cast RY hap
   field_simp
   <;>ring
  simpa only [hid] using hb
abbrev EU (m:ℕ) (q:Fin m->ℂ)
  (s a eta:ℝ) (hs:0<=s) (hsa:s<=a) (ha:a<=1)
  (h0:(∑ j,‖1+(s:ℂ)*q j‖^2)<=(m:ℝ)*(1-eta))
  (h1:(∑ j,‖1+(a:ℂ)*q j‖^2)<=(m:ℝ)*(1-eta)):
  ‖∫ t:ℝ in s..a,∏ j,(1+(t:ℂ)*q j)‖<=
   Real.exp (-(m:ℝ)*eta/2):=by
 have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=s) (b:=a) (C:=Real.exp (-(m:ℝ)*eta/2))
  (f:=fun t:ℝ=>∏ j,(1+(t:ℂ)*q j)) (by
   intro t ht
   rw [Set.uIoc_of_le hsa] at ht
   exact IG m q s a eta t hsa ht.1.le ht.2 h0 h1)
 apply hb.trans
 rw [abs_of_nonneg (sub_nonneg.mpr hsa)]
 have hlen:a-s<=1:=by linarith
 simpa only [mul_one] using RU hlen
  (Rz (-(m:ℝ)*eta/2)).le
abbrev GR
  (m:ℕ->ℕ) (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ) (s:ℝ) (hs:0<=s)
  (a:ℕ->ℝ) (hsa:∀ i,s<=a i) (ha:∀ i,a i<=1)
  (eta:ℝ) (heta:0<eta)
  (h0:∀ i,(∑ j,‖1+(s:ℂ)*q i j‖^2)<=(m i:ℝ)*(1-eta))
  (h1:∀ i,(∑ j,‖1+(a i:ℂ)*q i j‖^2)<=(m i:ℝ)*(1-eta)):
  Tendsto (fun i=>(m i:ℝ)•
   (∫ t:ℝ in s..a i,∏ j,(1+(t:ℂ)*q i j))) atTop (𝓝 0):=by
 have he:0<eta/2:=by positivity
 have hx:Tendsto (fun i=>(eta/2)*(m i:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop he hm
 have hdecay:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
 have hd:Tendsto (fun i=>(m i:ℝ)*Real.exp (-(m i:ℝ)*eta/2))
   atTop (𝓝 0):=by
  have hh:=(S7 (x:=(eta/2)⁻¹)).mul hdecay
  have hh0:Tendsto (fun i=>(eta/2)⁻¹*
    (((eta/2)*(m i:ℝ))^1*Real.exp (-((eta/2)*(m i:ℝ)))))
    atTop (𝓝 0):=by simpa only [QO,mul_zero] using hh
  apply hh0.congr'
  apply Eventually.of_forall
  intro i
  simp only [pow_one]
  have hExp: -((eta/2)*(m i:ℝ))= -(m i:ℝ)*eta/2:=by ring
  rw [hExp]
  field_simp [RY he]
  <;>ring
 apply squeeze_zero_norm' _ hd
 apply Eventually.of_forall
 intro i
 rw [norm_smul,RD,abs_of_nonneg (Rk (m i))]
 exact RU (EU (m i) (q i) s (a i) eta
  hs (hsa i) (ha i) (h0 i) (h1 i)) (Rk (m i))
end Zb
namespace Ze
abbrev F9 (z:ℂ) (hz:‖z‖<=1/2):
  ‖Complex.log (1+z)-z+z^2/2‖<=(2/3:ℝ)*‖z‖^3:=by
 have hz1:‖z‖<1:=by linarith
 have hi:(1-‖z‖)⁻¹<=2:=by
  apply (inv_le_iff_one_le_mul₀ (by linarith:0<1-‖z‖)).2
  linarith
 have hpoly:Complex.logTaylor 3 z=z-z^2/2:=by
  simp [Complex.logTaylor,QL]
  <;>ring
 have h:=Complex.norm_log_sub_logTaylor_le 2 hz1
 rw [hpoly] at h
 have heq:Complex.log (1+z)-(z-z^2/2)=
   Complex.log (1+z)-z+z^2/2:=by ring
 rw [heq] at h
 norm_num only at h
 have hh:=RU hi (S4 (S1 z) 3)
 nlinarith [h,hh]
abbrev F6 (z:ℂ) (hz:‖z‖<=1/2):
  ‖Complex.log (1+z)-z‖<=‖z‖^2:=by
 have hz1:‖z‖<1:=by linarith
 have hi:(1-‖z‖)⁻¹<=2:=by
  apply (inv_le_iff_one_le_mul₀ (by linarith:0<1-‖z‖)).2
  linarith
 have h:=Complex.norm_log_one_add_sub_self_le hz1
 have hh:=RU hi (S5 ‖z‖)
 nlinarith [h,hh]
abbrev Ds (m:ℕ) (q:Fin m->ℂ) (B:ℝ) (hB:0<=B)
  (hq:∀ j,‖q j‖<=B) (t:ℂ) (ht:‖t‖*B<=1/2):
  ‖(∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)‖<=
   (m:ℝ)*(‖t‖*B)^2:=by
 have heq:(∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)=
   ∑ j,(Complex.log (1+t*q j)-t*q j):=by
  rw [QM,Qv]
 rw [heq]
 calc
  _<=∑ j,‖Complex.log (1+t*q j)-t*q j‖:=norm_sum_le _ _
  _<=∑ _j:Fin m,(‖t‖*B)^2:=by
   apply QG
   intro j _
   have hj:‖t*q j‖<=‖t‖*B:=by rw [S0];gcongr;exact hq j
   apply (F6 (t*q j) (hj.trans ht)).trans
   gcongr
  _=_:=by simp
abbrev Dt (m:ℕ) (q:Fin m->ℂ) (B:ℝ) (hB:0<=B)
  (hq:∀ j,‖q j‖<=B) (t:ℂ) (ht:‖t‖*B<=1/2):
  ‖(∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)+
   t^2/2*(∑ j,(q j)^2)‖<=
   (m:ℝ)*(2/3:ℝ)*(‖t‖*B)^3:=by
 have hs:(∑ j,(t*q j)^2/2)=t^2/2*(∑ j,(q j)^2):=by
  calc
   _=∑ j,(t^2/2)*(q j)^2:=by
    apply QB rfl
    intro j _
    ring
   _=_:=(Qv ..).symm
 have heq:(∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)+
   t^2/2*(∑ j,(q j)^2)=
   ∑ j,(Complex.log (1+t*q j)-t*q j+(t*q j)^2/2):=by
  rw [QA,QM,hs,← Qv]
 rw [heq]
 calc
  _<=∑ j,‖Complex.log (1+t*q j)-t*q j+(t*q j)^2/2‖:=norm_sum_le _ _
  _<=∑ _j:Fin m,(2/3:ℝ)*(‖t‖*B)^3:=by
   apply QG
   intro j _
   have hj:‖t*q j‖<=‖t‖*B:=by rw [S0];gcongr;exact hq j
   apply (F9 (t*q j) (hj.trans ht)).trans
   gcongr
  _=_:=by simp;ring
abbrev IE (m:ℕ) (q:Fin m->ℂ) (t:ℂ)
  (ht:∀ j,‖t*q j‖<1):
  (∏ j,(1+t*q j))=Complex.exp (∑ j,Complex.log (1+t*q j)):=by
 rw [Complex.exp_sum]
 apply Qw rfl
 intro j _
 symm
 apply Complex.exp_log
 intro h
 have heq:t*q j= -1:=by linear_combination h
 have hn:=ht j
 rw [heq] at hn
 norm_num at hn
abbrev DK (m:ℕ) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (hsum:∑ j,q j=0)
  (hquad:(∑ j,(q j)^2).re<= -(m:ℝ)/2)
  (s:ℝ) (hs: |s| <=1/128):
  ‖∏ j,(1+((s:ℂ)*Complex.I)*q j)‖<=
   Real.exp (-(m:ℝ)*s^2/8):=by
 let t:ℂ:=(s:ℂ)*Complex.I
 have htn:‖t‖= |s| :=by simp [t,S0,Qe,RD]
 have ht:‖t‖*2<=1/2:=by rw [htn];linarith
 have herror:=Dt m q 2 (by norm_num) hq t ht
 rw [hsum,mul_zero,sub_zero] at herror
 have ht2:t^2/2=((-s^2/2:ℝ):ℂ):=by
  apply Q4<;>simp [t,pow_two,Q7,Q6]<;>ring
 have hcube:(2/3:ℝ)*(|s| *2)^3<=s^2/8:=by
  have h:=RU hs (S5 |s|)
  nlinarith [sq_abs s,abs_nonneg s]
 have hm:(0:ℝ)<=m:=Rk _
 have herror2:‖(∑ j,Complex.log (1+t*q j))+
   t^2/2*(∑ j,(q j)^2)‖<=(m:ℝ)*s^2/8:=by
  apply herror.trans
  rw [htn]
  have h:=RU hcube hm
  nlinarith [h]
 have hre:=Qn ((∑ j,Complex.log (1+t*q j))+
  t^2/2*(∑ j,(q j)^2))
 rw [ht2] at hre herror2
 simp only [Q2,Q7,Qh,
  Qf,zero_mul,sub_zero] at hre
 have hreal:(∑ j,Complex.log (1+t*q j)).re<=
   -(m:ℝ)*s^2/8:=by
  have hq2:=RU hquad (S5 s)
  nlinarith [herror2,hre,hq2]
 change ‖∏ j,(1+t*q j)‖<=_
 rw [IE m q t,Complex.norm_exp]
 ·
  exact Real.exp_le_exp.mpr hreal
 ·
  intro j
  have h:‖t*q j‖<=‖t‖*2:=by rw [S0];gcongr;exact hq j
  linarith
abbrev BX {α:Type*} {l:Filter α}
  (m:α->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) l atTop)
  (q:∀ i,Fin (m i)->ℂ)
  (hq:∀ i j,‖q i j‖<=2)
  (hsum:∀ i,∑ j,q i j=0)
  (Q:ℂ) (hsecond:Tendsto (fun i=>(∑ j,(q i j)^2)/(m i:ℂ)) l (𝓝 Q))
  (z:ℂ):
  Tendsto (fun i=>∏ j,(1+(z/(Real.sqrt (m i:ℝ):ℂ))*q i j)) l
   (𝓝 (Complex.exp (-(z^2/2)*Q))):=by
 have hroot:=Real.tendsto_sqrt_atTop.comp hm
 have hsmall:Tendsto (fun i=>(‖z‖*2)/Real.sqrt (m i:ℝ)) l (𝓝 0):=
  tendsto_const_nhds.div_atTop hroot
 have hevent:∀ᶠ i in l,(‖z‖*2)/Real.sqrt (m i:ℝ)<1/2:=
  (tendsto_order.1 hsmall).2 _ (by norm_num)
 have herrorlimit:Tendsto
   (fun i=>(16/3:ℝ)*‖z‖^3/Real.sqrt (m i:ℝ)) l (𝓝 0):=
  tendsto_const_nhds.div_atTop hroot
 have hbound:∀ᶠ i in l,
   ‖(∑ j,Complex.log (1+(z/(Real.sqrt (m i:ℝ):ℂ))*q i j))+
    z^2/2*((∑ j,(q i j)^2)/(m i:ℂ))‖<=
   (16/3:ℝ)*‖z‖^3/Real.sqrt (m i:ℝ):=by
  filter_upwards [hevent] with i hi
  have hp:(0:ℝ)<m i:=by exact_mod_cast hmpos i
  have hsp:0<Real.sqrt (m i:ℝ):=RK.2 hp
  have hss:(Real.sqrt (m i:ℝ))^2=(m i:ℝ):=RI (RR hp)
  have hsc:(Real.sqrt (m i:ℝ):ℂ)^2=(m i:ℂ):=by
   rw [← Complex.ofReal_pow,hss]
   simp
  let t:ℂ:=z/(Real.sqrt (m i:ℝ):ℂ)
  have htn:‖t‖=‖z‖/Real.sqrt (m i:ℝ):=by
   simp [t,RZ,Qe,RD,abs_of_pos hsp]
  have ht:‖t‖*2<=1/2:=by
   rw [htn,div_mul_eq_mul_div]
   exact hi.le
  have h:=Dt (m i) (q i) 2 (by norm_num) (hq i) t ht
  rw [hsum i,mul_zero,sub_zero] at h
  have hterm:t^2/2*(∑ j,(q i j)^2)=
    z^2/2*((∑ j,(q i j)^2)/(m i:ℂ)):=by
   dsimp [t]
   rw [div_pow,hsc]
   ring
  rw [hterm] at h
  have hscale:(m i:ℝ)*(2/3:ℝ)*(‖t‖*2)^3=
    (16/3:ℝ)*‖z‖^3/Real.sqrt (m i:ℝ):=by
   rw [htn]
   nth_rw 1 [← hss]
   field_simp [RY hsp]
   <;>ring
  rw [hscale] at h
  exact h
 have hdiff:Tendsto (fun i=>
   (∑ j,Complex.log (1+(z/(Real.sqrt (m i:ℝ):ℂ))*q i j))+
    z^2/2*((∑ j,(q i j)^2)/(m i:ℂ))) l (𝓝 0):=
  squeeze_zero_norm' hbound herrorlimit
 have hlogs:Tendsto (fun i=>
   ∑ j,Complex.log (1+(z/(Real.sqrt (m i:ℝ):ℂ))*q i j)) l
   (𝓝 (-(z^2/2)*Q)):=by
  have hk:Tendsto (fun _:α=>(z^2/2:ℂ)) l (𝓝 (z^2/2)):=S7
  have hh:=hdiff.sub (hk.mul hsecond)
  simpa [neg_mul] using hh
 have hexp:=(Complex.continuous_exp.tendsto _).comp hlogs
 apply hexp.congr'
 filter_upwards [hevent] with i hi
 symm
 apply IE (m i) (q i)
 intro j
 have hp:(0:ℝ)<m i:=by exact_mod_cast hmpos i
 have hsp:0<Real.sqrt (m i:ℝ):=RK.2 hp
 have h:‖z/(Real.sqrt (m i:ℝ):ℂ)*q i j‖<=
   ‖z‖/Real.sqrt (m i:ℝ)*2:=by
  rw [S0,RZ]
  simp only [Qe,RD,abs_of_pos hsp]
  gcongr
  exact hq i j
 have heq:‖z‖/Real.sqrt (m i:ℝ)*2=
   (‖z‖*2)/Real.sqrt (m i:ℝ):=by ring
 rw [heq] at h
 linarith
abbrev ES (m:ℕ) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:(∑ j,q j).re<= -(m:ℝ)*gamma)
  (t:ℝ) (ht0:0<=t) (ht:t<=gamma/8):
  ‖∏ j,(1+(t:ℂ)*q j)‖<=
   Real.exp (-(m:ℝ)*gamma*t/2):=by
 have htn:‖(t:ℂ)‖=t:=by
  simp [Qe,RD,abs_of_nonneg ht0]
 have hsmall:‖(t:ℂ)‖*2<=1/2:=by rw [htn];linarith
 have herr:=Ds m q 2 (by norm_num) hq (t:ℂ) hsmall
 rw [htn] at herr
 have hre:=(Qn ((∑ j,Complex.log (1+(t:ℂ)*q j))-
  (t:ℂ)*(∑ j,q j))).trans herr
 simp only [Qs,Q7,Qh,
  Qf,zero_mul,sub_zero] at hre
 have hsumt:=RU hsum ht0
 have ht2:8*t^2<=gamma*t:=by
  nlinarith [RW ht0 (show 0<=gamma-8*t by linarith)]
 have hmt:=RU ht2 (Rk m:(0:ℝ)<=m)
 have hreal:(∑ j,Complex.log (1+(t:ℂ)*q j)).re<=
   -(m:ℝ)*gamma*t/2:=by nlinarith [hre,hsumt,hmt]
 rw [IE m q (t:ℂ),Complex.norm_exp]
 ·
  exact Real.exp_le_exp.mpr hreal
 ·
  intro j
  have h:‖(t:ℂ)*q j‖<=‖(t:ℂ)‖*2:=by rw [S0];gcongr;exact hq j
  linarith
abbrev Bh {α:Type*} {l:Filter α}
  (m:α->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) l atTop)
  (q:∀ i,Fin (m i)->ℂ) (hq:∀ i j,‖q i j‖<=2)
  (Q:ℂ) (hmean:Tendsto (fun i=>(∑ j,q i j)/(m i:ℂ)) l (𝓝 Q))
  (z:ℂ):
  Tendsto (fun i=>∏ j,(1+(z/(m i:ℂ))*q i j)) l
   (𝓝 (Complex.exp (z*Q))):=by
 have hsmall:Tendsto (fun i=>(‖z‖*2)/(m i:ℝ)) l (𝓝 0):=
  tendsto_const_nhds.div_atTop hm
 have hevent:∀ᶠ i in l,(‖z‖*2)/(m i:ℝ)<1/2:=
  (tendsto_order.1 hsmall).2 _ (by norm_num)
 have herrorlimit:Tendsto (fun i=>4*‖z‖^2/(m i:ℝ)) l (𝓝 0):=
  tendsto_const_nhds.div_atTop hm
 have hbound:∀ᶠ i in l,
   ‖(∑ j,Complex.log (1+(z/(m i:ℂ))*q i j))-
    z*((∑ j,q i j)/(m i:ℂ))‖<=4*‖z‖^2/(m i:ℝ):=by
  filter_upwards [hevent] with i hi
  have hp:(0:ℝ)<m i:=by exact_mod_cast hmpos i
  let t:ℂ:=z/(m i:ℂ)
  have htn:‖t‖=‖z‖/(m i:ℝ):=by simp [t,RZ]
  have ht:‖t‖*2<=1/2:=by
   rw [htn,div_mul_eq_mul_div]
   exact hi.le
  have h:=Ds (m i) (q i) 2 (by norm_num) (hq i) t ht
  have hterm:t*(∑ j,q i j)=z*((∑ j,q i j)/(m i:ℂ)):=by dsimp [t];ring
  rw [hterm] at h
  have hscale:(m i:ℝ)*(‖t‖*2)^2=4*‖z‖^2/(m i:ℝ):=by
   rw [htn]
   field_simp [RY hp]
   <;>ring
  rw [hscale] at h
  exact h
 have hdiff:Tendsto (fun i=>
   (∑ j,Complex.log (1+(z/(m i:ℂ))*q i j))-
    z*((∑ j,q i j)/(m i:ℂ))) l (𝓝 0):=
  squeeze_zero_norm' hbound herrorlimit
 have hmain:Tendsto (fun i=>z*((∑ j,q i j)/(m i:ℂ))) l (𝓝 (z*Q)):=
  tendsto_const_nhds.mul hmean
 have hlogs:Tendsto (fun i=>
   ∑ j,Complex.log (1+(z/(m i:ℂ))*q i j)) l (𝓝 (z*Q)):=by
  simpa using hdiff.add hmain
 have hexp:=(Complex.continuous_exp.tendsto _).comp hlogs
 apply hexp.congr'
 filter_upwards [hevent] with i hi
 symm
 apply IE (m i) (q i)
 intro j
 have h:‖z/(m i:ℂ)*q i j‖<=‖z‖/(m i:ℝ)*2:=by
  rw [S0,RZ]
  simp only [Qc]
  gcongr
  exact hq i j
 have heq:‖z‖/(m i:ℝ)*2=(‖z‖*2)/(m i:ℝ):=by ring
 rw [heq] at h
 linarith
def LP (m:ℕ) (q:Fin m->ℂ) (gamma:ℝ) (x:ℝ):ℂ:=
 (Set.Icc 0 (gamma*m/8)).indicator
  (fun t=>∏ j,(1+((t:ℂ)/(m:ℂ))*q j)) x
abbrev LS (m:ℕ) (q:Fin m->ℂ) (gamma:ℝ):
  MeasureTheory.AEStronglyMeasurable (LP m q gamma) MeasureTheory.volume:=by
 have h:Continuous (fun t:ℝ=>
   ∏ j,(1+((t:ℂ)/(m:ℂ))*q j)):=by fun_prop
 exact h.aestronglyMeasurable.indicator measurableSet_Icc
abbrev LQ (m:ℕ) (hm:0<m) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:(∑ j,q j).re<= -(m:ℝ)*gamma) (x:ℝ):
  ‖LP m q gamma x‖<=
   (Set.Ici (0:ℝ)).indicator (fun t=>Real.exp (-gamma*t/2)) x:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 by_cases hx:x∈Set.Icc 0 (gamma*m/8)
 ·
  rw [LP,RM hx,
   RM (show x∈Set.Ici (0:ℝ) from hx.1)]
  have ht0:0<=x/(m:ℝ):=div_nonneg hx.1 hp.le
  have ht:x/(m:ℝ)<=gamma/8:=by
   apply (div_le_iff₀ hp).2
   nlinarith [hx.2]
  have h:=ES m q hq gamma hg0 hg2 hsum (x/(m:ℝ)) ht0 ht
  have hc:((x/(m:ℝ):ℝ):ℂ)=(x:ℂ)/(m:ℂ):=by push_cast;rfl
  have he: -(m:ℝ)*gamma*(x/(m:ℝ))/2= -gamma*x/2:=by
   field_simp [RY hp]
   <;>ring
  simpa only [hc,he] using h
 ·
  rw [LP,RN hx,norm_zero]
  exact Set.indicator_nonneg (fun t ht=>(Rz _).le) x
end Ze
namespace Ze
open Filter MeasureTheory
abbrev EQ
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ) (hq:∀ i j,‖q i j‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,q i j).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,q i j)/(m i:ℂ)) atTop (𝓝 Q)):
  Tendsto (fun i=>∫ x:ℝ,LP (m i) (q i) gamma x) atTop
   (𝓝 (-1/Q)):=by
 have hpoint:∀ x:ℝ,Tendsto (fun i=>LP (m i) (q i) gamma x) atTop
   (𝓝 ((Set.Ici (0:ℝ)).indicator (fun t=>Complex.exp (Q*(t:ℂ))) x)):=by
  intro x
  by_cases hx:0<=x
  ·
   rw [RM (show x∈Set.Ici (0:ℝ) from hx)]
   have h:=Bh m hmpos hm q hq Q hmean (x:ℂ)
   rw [mul_comm (x:ℂ) Q] at h
   apply h.congr'
   have hlarge:∀ᶠ i in atTop,8*x/gamma<=(m i:ℝ):=(tendsto_atTop.1 hm) _
   filter_upwards [hlarge] with i hi
   have hx':x∈Set.Icc 0 (gamma*(m i:ℝ)/8):=by
    constructor
    ·
     exact hx
    ·
     have hh:=(div_le_iff₀ hg0).1 hi
     nlinarith [hh]
   simp only [LP,RM hx']
  ·
   rw [RN (show x∉Set.Ici (0:ℝ) from hx)]
   have heq:(fun i=>LP (m i) (q i) gamma x)=fun _:ℕ=>(0:ℂ):=by
    funext i
    exact RN (fun hh=>hx hh.1) _
   rw [heq]
   exact S7
 let g:ℝ->ℝ:=(Set.Ici (0:ℝ)).indicator (fun t=>Real.exp (-gamma*t/2))
 have hint:Integrable g:=by
  have hfun:g=(Set.Ici (0:ℝ)).indicator (fun t=>Real.exp ((-gamma/2)*t)):=by
   apply Set.indicator_congr
   intro t ht
   congr 1
   ring
  rw [hfun,integrable_indicator_iff measurableSet_Ici]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
   (integrableOn_exp_mul_Ioi (a:= -gamma/2) (by linarith) 0)
 have hlim:=tendsto_integral_of_dominated_convergence g
  (fun i=>LS (m i) (q i) gamma) hint
  (fun i=>ae_of_all _ (fun x=>LQ (m i) (hmpos i) (q i)
   (hq i) gamma hg0 hg2 (hsum i) x)) (ae_of_all _ hpoint)
 rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
  integral_exp_mul_complex_Ioi hQ 0] at hlim
 simpa using hlim
end Ze
namespace Ze
open MeasureTheory
abbrev LR (m:ℕ) (hm:0<m) (q:Fin m->ℂ)
  (gamma:ℝ) (hg0:0<gamma):
  (∫ x:ℝ,LP m q gamma x)=
   (m:ℝ)•(∫ t:ℝ in (0:ℝ)..(gamma/8),∏ j,(1+(t:ℂ)*q j)):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 let f:ℝ->ℂ:=fun t=>∏ j,(1+(t:ℂ)*q j)
 have heq:LP m q gamma=
   (Set.Icc (0:ℝ) (gamma*m/8)).indicator (fun x=>f (x/(m:ℝ))):=by
  unfold LP
  apply Set.indicator_congr
  intro y hy
  simp [f]
 rw [heq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le (show (0:ℝ)<=gamma*m/8 by positivity),
  intervalIntegral.integral_comp_div f (RY hp)]
 have hhi:(gamma*(m:ℝ)/8)/(m:ℝ)=gamma/8:=by
  field_simp [RY hp]
 rw [zero_div,hhi]
end Ze
namespace Ze
abbrev ET
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ) (hq:∀ i j,‖q i j‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,q i j).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,q i j)/(m i:ℂ)) atTop (𝓝 Q)):
  Tendsto (fun i=>(m i:ℝ)•
   (∫ t:ℝ in (0:ℝ)..(gamma/8),∏ j,(1+(t:ℂ)*q i j))) atTop
   (𝓝 (-1/Q)):=by
 have h:=EQ m hmpos hm q hq gamma hg0 hg2 hsum Q hQ hmean
 have heq:(fun i=>∫ x:ℝ,LP (m i) (q i) gamma x)=
   (fun i=>(m i:ℝ)•
    (∫ t:ℝ in (0:ℝ)..(gamma/8),∏ j,(1+(t:ℂ)*q i j))):=by
  funext i
  exact LR (m i) (hmpos i) (q i) gamma hg0
 rwa [heq] at h
end Ze
namespace Zn
abbrev D4 (P:Polynomial ℂ) (z u:ℂ) (hz:P.eval z≠0):
  P.eval (z+u)=P.eval z*
   (P.roots.map fun w=>1+u/(z-w)).prod:=by
 have hprod:(P.roots.map fun w=>z+u-w).prod=
   (P.roots.map fun w=>z-w).prod*
    (P.roots.map fun w=>1+u/(z-w)).prod:=by
  rw [← Multiset.prod_map_mul]
  congr 1
  apply R5 rfl
  intro w hw
  have hzw:z-w≠0:=by
   intro he
   have hez:z=w:=sub_eq_zero.mp he
   apply hz
   rw [hez]
   exact Rr hw
  field_simp
  <;>ring
 rw [(QP P).eval_eq_prod_roots (z+u),
  (QP P).eval_eq_prod_roots z,hprod]
 ring
abbrev I7 (P:Polynomial ℂ) (z u:ℂ):
  P.eval (z+u)-P.eval z=
   u*(∫ t:ℝ in (0:ℝ)..1,P.derivative.eval (z+(t:ℂ)*u)):=by
 have h:=intervalIntegral.integral_unitInterval_deriv_eq_sub
  (f:=fun x:ℂ=>P.eval x) (f':=fun x:ℂ=>P.derivative.eval x)
  (z₀:=z) (z₁:=u) (by fun_prop)
  (fun t ht=>P.hasDerivAt _)
 simpa [smul_eq_mul,Qp] using h.symm
abbrev I8 (P:Polynomial ℂ) (z u:ℂ)
  (hz:P.derivative.eval z≠0):
  P.eval (z+u)-P.eval z=u*P.derivative.eval z*
   (∫ t:ℝ in (0:ℝ)..1,
    (P.derivative.roots.map fun w=>1+((t:ℂ)*u)/(z-w)).prod):=by
 rw [I7]
 have heq:(fun t:ℝ=>P.derivative.eval (z+(t:ℂ)*u))=
   (fun t:ℝ=>P.derivative.eval z*
    (P.derivative.roots.map fun w=>1+((t:ℂ)*u)/(z-w)).prod):=by
  funext t
  exact D4 P.derivative z ((t:ℂ)*u) hz
 rw [heq,intervalIntegral.integral_const_mul]
 ring
abbrev If (P:Polynomial ℂ) (z:ℂ) (a b:ℝ):
  P.eval (z+(b:ℂ)*Complex.I)-P.eval (z+(a:ℂ)*Complex.I)=
   Complex.I*(∫ t:ℝ in a..b,P.derivative.eval (z+(t:ℂ)*Complex.I)):=by
 have hd:∀ x:ℝ,HasDerivAt (fun t:ℝ=>P.eval (z+(t:ℂ)*Complex.I))
   (P.derivative.eval (z+(x:ℂ)*Complex.I)*Complex.I) x:=by
  intro x
  have ha:HasDerivAt (fun t:ℂ=>z+t*Complex.I) Complex.I (x:ℂ):=by
   simpa using ((hasDerivAt_id (x:ℂ)).mul_const Complex.I).const_add z
  exact ((P.hasDerivAt _).comp (x:ℂ) ha).comp_ofReal
 have hc:Continuous (fun x:ℝ=>
   P.derivative.eval (z+(x:ℂ)*Complex.I)*Complex.I):=by fun_prop
 have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
  (fun x hx=>hd x) (hc.intervalIntegrable a b)
 rw [intervalIntegral.integral_mul_const] at hi
 simpa [mul_comm] using hi.symm
abbrev Ig (P:Polynomial ℂ) (z:ℂ) (a b:ℝ)
  (hz:P.derivative.eval z≠0):
  P.eval (z+(b:ℂ)*Complex.I)-P.eval (z+(a:ℂ)*Complex.I)=
   Complex.I*P.derivative.eval z*
    (∫ t:ℝ in a..b,(P.derivative.roots.map fun w=>
     1+((t:ℂ)*Complex.I)/(z-w)).prod):=by
 rw [If]
 have heq:(fun t:ℝ=>P.derivative.eval (z+(t:ℂ)*Complex.I))=
   (fun t:ℝ=>P.derivative.eval z*(P.derivative.roots.map fun w=>
    1+((t:ℂ)*Complex.I)/(z-w)).prod):=by
  funext t
  exact D4 P.derivative z ((t:ℂ)*Complex.I) hz
 rw [heq,intervalIntegral.integral_const_mul]
 ring
abbrev HV (P:Polynomial ℂ) (z e:ℂ) (a b:ℝ):
  P.eval (z+(b:ℂ)*e)-P.eval (z+(a:ℂ)*e)=
   e*(∫ t:ℝ in a..b,P.derivative.eval (z+(t:ℂ)*e)):=by
 have hd:∀ x:ℝ,HasDerivAt (fun t:ℝ=>P.eval (z+(t:ℂ)*e))
   (P.derivative.eval (z+(x:ℂ)*e)*e) x:=by
  intro x
  have ha:HasDerivAt (fun t:ℂ=>z+t*e) e (x:ℂ):=by
   simpa using ((hasDerivAt_id (x:ℂ)).mul_const e).const_add z
  exact ((P.hasDerivAt _).comp (x:ℂ) ha).comp_ofReal
 have hc:Continuous (fun x:ℝ=>P.derivative.eval (z+(x:ℂ)*e)*e):=by fun_prop
 have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
  (fun x hx=>hd x) (hc.intervalIntegrable a b)
 rw [intervalIntegral.integral_mul_const] at hi
 simpa [mul_comm] using hi.symm
abbrev HU (P:Polynomial ℂ) (z e:ℂ) (a b:ℝ)
  (hz:P.derivative.eval z≠0) (m:ℕ) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  P.eval (z+(b:ℂ)*e)-P.eval (z+(a:ℂ)*e)=
   e*P.derivative.eval z*
    (∫ t:ℝ in a..b,∏ j,(1+(t:ℂ)*(e/(z-w j)))):=by
 rw [HV]
 have heq:(fun t:ℝ=>P.derivative.eval (z+(t:ℂ)*e))=
   (fun t:ℝ=>P.derivative.eval z*∏ j,(1+(t:ℂ)*(e/(z-w j)))):=by
  funext t
  rw [D4 P.derivative z ((t:ℂ)*e) hz]
  congr 1
  rw [← hw]
  simp only [R4,Rb,QU,QY]
  simp only [div_eq_mul_inv,mul_assoc,QN]
 rw [heq,intervalIntegral.integral_const_mul]
 ring
abbrev ER
  (P:ℕ->Polynomial ℂ) (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a:ℕ->ℂ) (e:ℂ) (he:e≠0)
  (hD:∀ i,(P i).derivative.eval (a i)≠0)
  (hq:∀ i j,‖e/(a i-w i j)‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,e/(a i-w i j)).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,e/(a i-w i j))/(m i:ℂ)) atTop (𝓝 Q)):
  Tendsto (fun i=>(m i:ℂ)*
   ((P i).eval (a i+((gamma/8:ℝ):ℂ)*e)-(P i).eval (a i))/
   (e*(P i).derivative.eval (a i))) atTop (𝓝 (-1/Q)):=by
 have h:=Ze.ET m hmpos hm
  (fun i j=>e/(a i-w i j)) hq gamma hg0 hg2 hsum Q hQ hmean
 apply h.congr'
 filter_upwards with i
 have heq:=HU (P i) (a i) e 0 (gamma/8) (hD i) (m i) (w i) (hw i)
 simp only [Qk,zero_mul,add_zero] at heq
 rw [heq]
 simp only [Qp,Complex.ofReal_natCast]
 generalize (∫ t:ℝ in (0:ℝ)..(gamma/8),∏ j,(1+(t:ℂ)*(e/(a i-w i j))))=J
 field_simp [he,hD i]
 <;>ring
abbrev G3
  (P:ℕ->Polynomial ℂ) (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a:ℕ->ℂ) (e:ℂ) (heNorm:‖e‖=1)
  (hRoot:∀ i,(P i).eval (a i)=0)
  (hD:∀ i,(P i).derivative.eval (a i)≠0)
  (hq:∀ i j,‖e/(a i-w i j)‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,e/(a i-w i j)).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,e/(a i-w i j))/(m i:ℂ)) atTop (𝓝 Q))
  (eta:ℝ) (heta:0<eta)
  (hUpper:∀ i,‖(P i).eval (a i+((gamma/8:ℝ):ℂ)*e)‖<=
   2*Real.exp (-eta*(m i:ℝ))*‖(P i).derivative.eval (a i)‖/
    ((m i:ℝ)+1)):False:=by
 have he:e≠0:=norm_ne_zero_iff.mp (by rw [heNorm];norm_num)
 have hQn:Q≠0:=by intro hh;rw [hh] at hQ;norm_num at hQ
 have hlim:=ER P m hmpos hm w hw a e he hD hq
  gamma hg0 hg2 hsum Q hQ hmean
 have hBound (i:ℕ):‖(m i:ℂ)*
   ((P i).eval (a i+((gamma/8:ℝ):ℂ)*e)-(P i).eval (a i))/
   (e*(P i).derivative.eval (a i))‖<=2*Real.exp (-eta*(m i:ℝ)):=by
  have hd:0<‖(P i).derivative.eval (a i)‖:=norm_pos_iff.mpr (hD i)
  have hn:0<(m i:ℝ)+1:=by positivity
  have hu:=(le_div_iff₀ hn).mp (hUpper i)
  rw [hRoot i,sub_zero,RZ,S0,S0,heNorm,one_mul,
   Qc]
  apply (div_le_iff₀ hd).2
  have hNonneg:=S1 ((P i).eval (a i+((gamma/8:ℝ):ℂ)*e))
  nlinarith [hu]
 have hEta:Tendsto (fun i=>eta*(m i:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop heta hm
 have hExp:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hEta
 have hExp':Tendsto (fun i=>2*Real.exp (-eta*(m i:ℝ))) atTop (𝓝 0):=by
  simpa only [QO,neg_mul,mul_zero] using (S7 (x:=(2:ℝ))).mul hExp
 have hz:=squeeze_zero_norm' (Eventually.of_forall hBound) hExp'
 have hh: -1/Q=0:=tendsto_nhds_unique hlim hz
 exact (div_ne_zero (by norm_num:(-1:ℂ)≠0) hQn) hh
end Zn
namespace Zb
abbrev CW
  (m:ℕ) (w:Fin m->ℂ) (a e epsilon:ℝ)
  (he:0<=e) (heE:e<=epsilon/8)
  (hE:0<epsilon) (hE1:epsilon<=1)
  (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖)
  (hDefect:epsilon*(m:ℝ)<=∑ j,(1-‖w j‖^2)):
  (∑ j,‖1+(a:ℂ)*((-1:ℂ)/((a:ℂ)-w j))‖^2)<=
   (m:ℝ)*(1-epsilon/2):=by
 have he1:e<1:=by linarith
 have hR:0<(1-e)^2:=sq_pos_of_pos (by linarith)
 have hpoint (j:Fin m):
   ‖1+(a:ℂ)*((-1:ℂ)/((a:ℂ)-w j))‖^2*(1-e)^2<=
    ‖w j‖^2:=by
  have hd:0<‖(a:ℂ)-w j‖:=by linarith [hFar j]
  have hn:(a:ℂ)-w j≠0:=norm_pos_iff.mp hd
  have hid:1+(a:ℂ)*((-1:ℂ)/((a:ℂ)-w j))=
    -(w j)/((a:ℂ)-w j):=by field_simp;ring
  rw [hid,RZ,norm_neg,div_pow]
  have hf:(1-e)^2<=‖(a:ℂ)-w j‖^2:=by
   nlinarith only [mul_self_le_mul_self (show 0<=1-e by linarith) (hFar j)]
  have hh:=RU hf
   (div_nonneg (S5 ‖w j‖) (S5 ‖(a:ℂ)-w j‖))
  have hid2:‖w j‖^2/‖(a:ℂ)-w j‖^2*‖(a:ℂ)-w j‖^2=
    ‖w j‖^2:=div_mul_cancel₀ _ (RY (sq_pos_of_pos hd))
  rwa [hid2] at hh
 have hsum:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 rw [← QH] at hsum
 have hK:(∑ j,‖w j‖^2)<=(m:ℝ)*(1-epsilon):=by
  simp only [QM,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_one] at hDefect
  nlinarith only [hDefect]
 have hRL:1-epsilon/4<=(1-e)^2:=by
  nlinarith only [heE,S5 e]
 have hCoeff:1-epsilon<=(1-epsilon/2)*(1-e)^2:=by
  have hh:=RU hRL (show 0<=1-epsilon/2 by linarith)
  nlinarith only [hh,S5 epsilon,hE]
 apply (mul_le_mul_iff_left₀ hR).mp
 calc
  _<=∑ j,‖w j‖^2:=hsum
  _<=(m:ℝ)*(1-epsilon):=hK
  _<=_:=by
   have hh:=RU hCoeff (Rk m:(0:ℝ)<=m)
   nlinarith only [hh]
abbrev DG
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ) (hq:∀ i j,‖q i j‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,q i j).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,q i j)/(m i:ℂ)) atTop (𝓝 Q))
  (a:ℕ->ℝ) (haS:∀ i,gamma/8<=a i) (ha1:∀ i,a i<=1)
  (eta:ℝ) (heta:0<eta)
  (h0:∀ i,(∑ j,‖1+((gamma/8:ℝ):ℂ)*q i j‖^2)<=
   (m i:ℝ)*(1-eta))
  (h1:∀ i,(∑ j,‖1+(a i:ℂ)*q i j‖^2)<=
   (m i:ℝ)*(1-eta)):
  Tendsto (fun i=>(m i:ℝ)•
   (∫ t:ℝ in (0:ℝ)..a i,∏ j,(1+(t:ℂ)*q i j))) atTop
   (𝓝 (-1/Q)):=by
 have hShort:=Ze.ET m hmpos hm q hq
  gamma hg0 hg2 hsum Q hQ hmean
 have hTail:=GR m hm q (gamma/8)
  (by positivity) a haS ha1 eta heta h0 h1
 have hh:=hShort.add hTail
 have hh':Tendsto (fun i=>
   (m i:ℝ)•(∫ t:ℝ in (0:ℝ)..(gamma/8),∏ j,(1+(t:ℂ)*q i j))+
   (m i:ℝ)•(∫ t:ℝ in (gamma/8)..a i,∏ j,(1+(t:ℂ)*q i j)))
   atTop (𝓝 (-1/Q)):=by simpa only [add_zero] using hh
 apply hh'.congr'
 apply Eventually.of_forall
 intro i
 have hc:Continuous (fun t:ℝ=>∏ j,(1+(t:ℂ)*q i j)):=by fun_prop
 dsimp only
 rw [← smul_add,intervalIntegral.integral_add_adjacent_intervals
  (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
abbrev HZ (P:Polynomial ℂ) (m:ℕ)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a:ℝ) (hRoot:P.eval (a:ℂ)=0) (hD:P.derivative.eval (a:ℂ)≠0):
  (m:ℂ)*P.eval 0/(-(P.derivative.eval (a:ℂ)))=
   (m:ℝ)•(∫ t:ℝ in (0:ℝ)..a,
    ∏ j,(1+(t:ℂ)*((-1:ℂ)/((a:ℂ)-w j)))):=by
 have hh:=Zn.HU P (a:ℂ) (-1)
  0 a hD m w hw
 simp only [mul_neg,mul_one,add_neg_cancel,Qk,zero_mul,neg_zero,add_zero,
  hRoot,sub_zero,neg_one_mul] at hh
 rw [hh]
 simp only [Qp,Complex.ofReal_natCast]
 field_simp [hD]
 <;>ring
end Zb
namespace Z3
abbrev CV (a:ℝ) (w:ℂ):
  ‖(a:ℂ)-w‖^2=a^2-2*a*w.re+‖w‖^2:=by
 simp only [Qq,Q9,Qs,Qr,
  Qh,Qf]
 ring
end Z3
namespace Za
abbrev JB (a e s:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hsA:s<=a/2)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖1-((a-s:ℝ):ℂ)*conj w‖^2<=‖(a:ℂ)-w‖^2*
   (1+4*(1-‖w‖^2)+8*s*e/a-s*a/8):=by
 let k:ℝ:=‖w‖^2
 let d:ℝ:=1-k
 let D:ℝ:=‖(a:ℂ)-w‖^2
 have hk:k<=1:=by dsimp [k];nlinarith [S1 w]
 have hd:0<=d:=by dsimp [d];linarith
 have hDist:=Z3.CV a w
 change D=a^2-2*a*w.re+k at hDist
 have hFarSq:(1-e)^2<=D:=by
  have hh:=mul_self_le_mul_self (show 0<=1-e by linarith) hFar
  dsimp [D]
  nlinarith only [hh]
 have hLo:1/4<=D:=by
  have hf:1/2<=‖(a:ℂ)-w‖:=by linarith
  have hh:=mul_self_le_mul_self (by norm_num:(0:ℝ)<=1/2) hf
  dsimp [D]
  nlinarith only [hh]
 have hHi:D<=4:=by
  have ht:=S3 (a:ℂ) w
  rw [Qe,RD,abs_of_pos ha] at ht
  dsimp [D]
  nlinarith [S1 ((a:ℂ)-w)]
 have hRe:a/2-e/a<=a-w.re:=by
  have hh:(a^2/2-e)/a<=a-w.re:=by
   apply (div_le_iff₀ ha).2
   nlinarith only [hDist,hFarSq,hk,S5 e]
  have hEq:(a^2/2-e)/a=a/2-e/a:=by
   field_simp [RY ha]
   <;>ring
  rwa [hEq] at hh
 have hReScaled:=RU hRe (show 0<=2*s by positivity)
 have hsSq:s^2<=s*a/2:=by
  have hh:=RU hsA hs
  nlinarith only [hh]
 have hProd:0<=(a-s)^2*d:=RW (S5 _) hd
 have hReflect:=Z5.JD ((a-s:ℝ):ℂ) w
 have hReal:((((a-s:ℝ):ℂ)*conj w).re)=(a-s)*w.re:=by simp
 have hNorm:‖((a-s:ℝ):ℂ)‖^2=(a-s)^2:=by
  rw [Qe,RD,sq_abs]
 rw [hReal,hNorm] at hReflect
 change ‖1-((a-s:ℝ):ℂ)*conj w‖^2=
  1-2*((a-s)*w.re)+(a-s)^2*k at hReflect
 have hDiff:‖1-((a-s:ℝ):ℂ)*conj w‖^2-D<=
   d-s*a/2+2*s*e/a:=by
  dsimp [d] at hProd ⊢
  ring_nf at hDist hReflect hReScaled hsSq hProd ⊢
  nlinarith only [hDist,hReflect,hReScaled,hsSq,hProd]
 have hErr:=RV hLo
  (show 0<=4*d+8*s*e/a by positivity)
 have hNeg:=RV hHi
  (show 0<=s*a/8 by positivity)
 change ‖1-((a-s:ℝ):ℂ)*conj w‖^2<=
  D*(1+4*d+8*s*e/a-s*a/8)
 ring_nf at hDiff hErr hNeg ⊢
 nlinarith only [hDiff,hErr,hNeg]
abbrev JA (a e s:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hsA:s<=a/2)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖1-((a-s:ℝ):ℂ)*conj w‖<=
   Real.exp (2*(1-‖w‖^2)+4*s*e/a-s*a/16)*‖(a:ℂ)-w‖:=by
 have hp:0<‖(a:ℂ)-w‖:=by linarith
 let q:ℂ:=(1-((a-s:ℝ):ℂ)*conj w)/((a:ℂ)-w)
 have hSq:‖q‖^2<=1+4*(1-‖w‖^2)+8*s*e/a-s*a/8:=by
  dsimp [q]
  rw [RZ,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  simpa only [mul_comm] using JB a e s ha ha1 he he1 hs hsA w hw hFar
 have hExp:=Z1.Gm q
 have hq:‖q‖<=Real.exp (2*(1-‖w‖^2)+4*s*e/a-s*a/16):=by
  apply hExp.trans
  apply Real.exp_le_exp.mpr
  ring_nf at hSq ⊢
  linarith only [hSq]
 dsimp [q] at hq
 rw [RZ] at hq
 exact (div_le_iff₀ hp).mp hq
end Za
namespace Z4
abbrev F3 (d R:ℝ) (hd:0<d) (hdR:d<=R) (hR:R<=2):
  (R^2-d^2)/8<=Real.log R-Real.log d:=by
 have hRp:0<R:=hd.trans_le hdR
 have hLog:0<=Real.log R-Real.log d:=sub_nonneg.mpr (RB hd hdR)
 have h:=Real.one_sub_inv_le_log_of_pos (RQ hRp hd)
 rw [inv_div,Real.log_div (RY hRp) (RY hd)] at h
 have h1:1-(Real.log R-Real.log d)<=d/R:=by linarith
 have h2:=(le_div_iff₀ hRp).mp h1
 have h3:=RV hR hLog
 have h4:=RV (show R+d<=4 by linarith)
  (sub_nonneg.mpr hdR)
 nlinarith
abbrev BH (a:ℝ) (ha:0<=a) (ha1:a<=1)
  (w:ℂ) (hw:‖w‖<=1) (hd:0<‖(a:ℂ)-w‖):
  (1-a^2)*(1-‖w‖^2)/8<=
   Real.log ‖1-(a:ℂ)*conj w‖-Real.log ‖(a:ℂ)-w‖:=by
 have haNorm:‖(a:ℂ)‖=a:=by
  rw [Qe,RD,abs_of_nonneg ha]
 have hdR:=BI (a:ℂ) w (by simpa only [haNorm] using ha1) hw
 have hRU:‖1-(a:ℂ)*conj w‖<=2:=by
  have hh:=S3 (1:ℂ) ((a:ℂ)*conj w)
  rw [norm_one,S0,haNorm,Qb] at hh
  have hm:=RU hw ha
  nlinarith
 have hs:=BJ (a:ℂ) w
 rw [haNorm] at hs
 rw [← hs]
 exact F3 _ _ hd hdR hRU
abbrev Lx (m:ℕ) (w:Fin m->ℂ) (a:ℝ)
  (ha:0<=a) (ha1:a<=1) (hw:∀ j,‖w j‖<=1)
  (hd:∀ j,0<‖(a:ℂ)-w j‖):
  ((1-a^2)/8)*(∑ j,(1-‖w j‖^2))<=
   (∑ j,Real.log ‖1-(a:ℂ)*conj (w j)‖)-
    (∑ j,Real.log ‖(a:ℂ)-w j‖):=by
 have hh:=QG (s:=Finset.univ) (fun j hj=>BH a ha ha1 (w j) (hw j) (hd j))
 have hLeft:(∑ j,(1-a^2)*(1-‖w j‖^2)/8)=
   ((1-a^2)/8)*(∑ j,(1-‖w j‖^2)):=by
  rw [Qv]
  apply QB rfl
  intro j hj
  ring
 rw [hLeft] at hh
 simpa only [QM] using hh
end Z4
namespace Za
abbrev Jz (m:ℕ) (w:Fin m->ℂ)
  (a e s:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hsA:s<=a/2)
  (hw:∀ j,‖w j‖<=1) (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  (∏ j,‖1-((a-s:ℝ):ℂ)*conj (w j)‖)<=
   Real.exp (2*(∑ j,(1-‖w j‖^2))+
    (m:ℝ)*(4*s*e/a-s*a/16))*(∏ j,‖(a:ℂ)-w j‖):=by
 have hp:(∏ j,‖1-((a-s:ℝ):ℂ)*conj (w j)‖)<=
   ∏ j,Real.exp (2*(1-‖w j‖^2)+4*s*e/a-s*a/16)*‖(a:ℂ)-w j‖:=by
  apply Qy
  ·
   intro j hj;exact S1 _
  ·
   intro j hj
   exact JA a e s ha ha1 he he1 hs hsA (w j) (hw j) (hFar j)
 have hsum:(∑ j,(2*(1-‖w j‖^2)+4*s*e/a-s*a/16))=
   2*(∑ j,(1-‖w j‖^2))+(m:ℝ)*(4*s*e/a-s*a/16):=by
  simp only [QM,QA,← Qv,
   QC,Qt,Fintype.card_fin,nsmul_eq_mul]
  ring
 rw [Qz,← RA,hsum] at hp
 exact hp
abbrev I5
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1)
  (a e s:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<s) (hsA:s<=a/2)
  (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  ‖P.eval ((a-s:ℝ):ℂ)‖<=
   2*Real.exp (2*(∑ j,(1-‖w j‖^2))+
    (m:ℝ)*(4*s*e/a-s*a/16))*‖P.derivative.eval (a:ℂ)‖/((m:ℝ)+1):=by
 have hb:‖((a-s:ℝ):ℂ)‖<1:=by
  rw [Qe,RD,abs_of_nonneg (by linarith:0<=a-s)]
  linarith
 have hp:=Z4.HT P hP m hdeg
  z hz hzUnit w hw ((a-s:ℝ):ℂ) hb
 have hg:=Jz m w a e s ha ha1 he he1 hs.le hsA hwUnit hFar
 have hd:‖P.derivative.eval (a:ℂ)‖=((m:ℝ)+1)*(∏ j,‖(a:ℂ)-w j‖):=by
  rw [Z4.D8 P hP m hdeg w hw,
   S0,Qc,Qd]
  norm_cast
 apply (hp.trans (RU hg (by norm_num))).trans_eq
 rw [hd]
 have hn:(m:ℝ)+1≠0:=by positivity
 field_simp
 <;>ring
abbrev Jn (a e:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (heA:e<=a^2/4)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  a/16<=(((a:ℂ)-w)⁻¹).re:=by
 have hd:0<‖(a:ℂ)-w‖:=by linarith
 have hd2:0<‖(a:ℂ)-w‖^2:=sq_pos_of_pos hd
 have hDist:=Z3.CV a w
 have hk:‖w‖^2<=1:=by nlinarith [S1 w]
 have hFarSq:(1-e)^2<=‖(a:ℂ)-w‖^2:=by
  have hh:=mul_self_le_mul_self (show 0<=1-e by linarith) hFar
  nlinarith only [hh]
 have hU:‖(a:ℂ)-w‖^2<=4:=by
  have ht:=S3 (a:ℂ) w
  rw [Qe,RD,abs_of_pos ha] at ht
  nlinarith [S1 ((a:ℂ)-w)]
 have hRe:a/4<=a-w.re:=by
  have hh:(a^2/4)/a<=a-w.re:=by
   apply (div_le_iff₀ ha).2
   nlinarith only [hDist,hk,hFarSq,heA,S5 e]
  have hEq:(a^2/4)/a=a/4:=by
   field_simp [RY ha]
   <;>ring
  rwa [hEq] at hh
 rw [Q5,← Qq]
 simp only [Qs,Qh]
 apply (le_div_iff₀ hd2).2
 have hh:=RU hU (show 0<=a/16 by positivity)
 nlinarith only [hh,hRe]
end Za
namespace Zb
abbrev JC
  (m:ℕ) (hm:0<m) (w:Fin m->ℂ) (hw:∀ j,‖w j‖<=1)
  (a e r epsilon:ℝ) (ha0:0<=a) (har:a<=r) (hr:r<1)
  (he0:0<=e) (he1:e<1) (hE:0<epsilon)
  (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖)
  (hDefect:epsilon*(m:ℝ)<=∑ j,(1-‖w j‖^2))
  (hLog: -(epsilon*(1-r^2)/16)<=Real.log (1-e)):
  epsilon*(1-r^2)/16<=
   (∑ j,Real.log ‖1-(a:ℂ)*conj (w j)‖)/(m:ℝ):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have ha1:a<=1:=har.trans hr.le
 have hr0:0<=r:=ha0.trans har
 have hda (j:Fin m):0<‖(a:ℂ)-w j‖:=by linarith [hFar j]
 have hg:=Z4.Lx m w a ha0 ha1 hw hda
 have hLogSum:(m:ℝ)*Real.log (1-e)<=
   ∑ j,Real.log ‖(a:ℂ)-w j‖:=by
  have hh:=QG (s:=Finset.univ) (fun j hj=>
   RB (by linarith:0<1-e) (hFar j))
  simpa using hh
 have hc0:0<=(1-a^2)/8:=by nlinarith only [ha0,ha1]
 have hc:(1-r^2)/8<=(1-a^2)/8:=by
  nlinarith [mul_self_le_mul_self ha0 har]
 have hScale1:=RU hDefect hc0
 have hScale2:=RV hc
  (show 0<=epsilon*(m:ℝ) by positivity)
 have hScale3:=RU hLog hp.le
 apply (le_div_iff₀ hp).2
 nlinarith only [hg,hLogSum,hScale1,hScale2,hScale3]
abbrev JF
  (m:ℕ) (hm:0<m) (w:Fin m->ℂ) (hw:∀ j,‖w j‖<=1)
  (b:ℂ) (hb:‖b‖<1) (eta:ℝ)
  (hMean:(∑ j,Real.log ‖1-b*conj (w j)‖)/(m:ℝ)<= -eta):
  (∏ j,‖1-b*conj (w j)‖)<=Real.exp (-eta*(m:ℝ)):=by
 have hTerm (j:Fin m):0<‖1-b*conj (w j)‖:=by
  apply norm_pos_iff.mpr
  intro hn
  have hh:‖b*conj (w j)‖<1:=by
   rw [S0,Qb]
   exact (RU (hw j) (S1 b)).trans_lt (by simpa using hb)
  have heq:b*conj (w j)=1:=by linear_combination-hn
  rw [heq,norm_one] at hh
  exact lt_irrefl _ hh
 have hExp:Real.exp (∑ j,Real.log ‖1-b*conj (w j)‖)=
   ∏ j,‖1-b*conj (w j)‖:=by
  rw [RA]
  apply Qw rfl
  intro j hj
  exact Real.exp_log (hTerm j)
 rw [← hExp]
 apply Real.exp_le_exp.mpr
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 exact (div_le_iff₀ hp).mp hMean
abbrev I9
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hm:0<m)
  (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1) (b:ℂ) (hb:‖b‖<1) (eta:ℝ)
  (hMean:(∑ j,Real.log ‖1-b*conj (w j)‖)/(m:ℝ)<= -eta):
  ‖P.eval b‖<=2*Real.exp (-eta*(m:ℝ)):=by
 exact (Z4.HT P hP m hdeg
  z hz hzUnit w hw b hb).trans (RU
   (JF m hm w hwUnit b hb eta hMean) (by norm_num))
abbrev Ic (P:Polynomial ℂ) (b:ℂ) (K:ℝ)
  (hD:∀ t∈Set.Icc (0:ℝ) 1,‖P.derivative.eval ((t:ℂ)*b)‖<=K):
  ‖P.eval b-P.eval 0‖<=‖b‖*K:=by
 have hh:=Zn.HV P 0 b 0 1
 simp only [Qk,Qg,one_mul,zero_mul,zero_add] at hh
 rw [hh,S0]
 apply RU _ (S1 b)
 have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=(0:ℝ)) (b:=1) (C:=K)
  (f:=fun t:ℝ=>P.derivative.eval ((t:ℂ)*b)) (by
   intro t ht
   rw [Set.uIoc_of_le (by norm_num:(0:ℝ)<=1)] at ht
   exact hD t ⟨ht.1.le,ht.2⟩)
 simpa using hb
abbrev Ib
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1) (epsilon:ℝ) (hE:0<=epsilon) (hE1:epsilon<=1)
  (hDefect:epsilon*(m:ℝ)<=∑ j,(1-‖w j‖^2))
  (b:ℂ) (hb:‖b‖<=epsilon/8):
  ‖P.eval 0-P.eval b‖<=((m+1:ℕ):ℝ)*Real.exp (-epsilon*(m:ℝ)/4):=by
 have hK:(∑ j,‖w j‖^2)<=(m:ℝ)*(1-epsilon):=by
  simp only [QM,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_one] at hDefect
  nlinarith only [hDefect]
 have hv:=Ic P b
  (((m+1:ℕ):ℝ)*Real.exp (-epsilon*(m:ℝ)/4)) (by
   intro t ht
   apply CS P hP m hdeg w hw hwUnit epsilon hE hE1 hK
   rw [S0,Qe,RD,abs_of_nonneg ht.1]
   have hh:=RV ht.2 (S1 b)
   nlinarith only [hh,hb])
 rw [norm_sub_rev] at hv
 have hb1:‖b‖<=1:=by linarith
 have hh:=RV hb1
  (show 0<=((m+1:ℕ):ℝ)*Real.exp (-epsilon*(m:ℝ)/4) by positivity)
 exact hv.trans (by simpa using hh)
abbrev CN (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (a:ℂ) (eta:ℝ)
  (hFar:∀ j,Real.exp (-eta/2)<=‖a-w j‖):
  ((m:ℝ)+1)*Real.exp (-eta*(m:ℝ)/2)<=‖P.derivative.eval a‖:=by
 have hp:=Qy (s:=Finset.univ)
  (f:=fun _:Fin m=>Real.exp (-eta/2)) (g:=fun j=>‖a-w j‖)
  (fun j hj=>(Rz _).le) (fun j hj=>hFar j)
 simp only [Qx,Qt,Fintype.card_fin] at hp
 have he:Real.exp (-eta/2)^m=Real.exp (-eta*(m:ℝ)/2):=by
  rw [← Rx]
  congr 1
  ring
 rw [he] at hp
 rw [Z4.D8 P hP m hdeg w hw,
  S0,Qc,Qd]
 have hh:=RU hp
  (Rk (m+1):(0:ℝ)<=((m+1:ℕ):ℝ))
 simpa only [Rj,Rl] using hh
end Zb
namespace Zg
abbrev F2 (k:ℕ) (z:ℂ):
  Complex.logTaylor (k+1) (-z)= -∑ j∈Finset.range k,z^(j+1)/(j+1):=by
 induction k with
 | zero=>simp [Complex.logTaylor]
 | succ k ih=>
  rw [Complex.logTaylor_succ]
  simp only [Pi.add_apply]
  rw [ih,QL]
  have he:(-1:ℂ)^(k+1+1)*(-z)^(k+1)= -(z^(k+1)):=by
   rw [neg_pow,pow_succ (-1:ℂ) (k+1)]
   have hsq:(-1:ℂ)^(k+1)*(-1:ℂ)^(k+1)=1:=by
    rw [← mul_pow]
    norm_num
   calc
    _= -(((-1:ℂ)^(k+1)*(-1:ℂ)^(k+1))*z^(k+1)):=by ring
    _=_:=by rw [hsq];ring
  rw [he]
  push_cast
  ring
abbrev F7 (k:ℕ) (z:ℂ) (hz:‖z‖<1):
  ‖Complex.log (1-z)+∑ j∈Finset.range k,z^(j+1)/(j+1)‖<=
   ‖z‖^(k+1)*(1-‖z‖)⁻¹/(k+1):=by
 have h:=Complex.norm_log_sub_logTaylor_le k (z:= -z) (by simpa using hz)
 rw [F2] at h
 simpa only [sub_neg_eq_add,neg_neg,norm_neg,sub_eq_add_neg] using h
abbrev F8 (k:ℕ) (z:ℂ) (r:ℝ)
  (hr:r<1) (hz:‖z‖<=r):
  ‖Complex.log (1-z)+∑ j∈Finset.range k,z^(j+1)/(j+1)‖<=
   r^(k+1)*(1-r)⁻¹/(k+1):=by
 have hr0:0<=r:=(S1 z).trans hz
 apply (F7 k z (hz.trans_lt hr)).trans
 have hi:(1-‖z‖)⁻¹<=(1-r)⁻¹:=
  inv_anti₀ (by linarith:0<1-r) (by linarith:1-r<=1-‖z‖)
 have hpow:‖z‖^(k+1)<=r^(k+1):=by gcongr
 have hprod:=mul_le_mul hpow hi
  (inv_nonneg.mpr (by linarith:0<=1-‖z‖)) (S4 hr0 (k+1))
 exact div_le_div_of_nonneg_right hprod (by positivity)
abbrev Bm
  (m:ℕ) (hm:0<m) (w:Fin m->ℂ) (hw:∀ j,‖w j‖<=1)
  (k:ℕ) (b:ℂ) (r:ℝ) (hr:r<1) (hb:‖b‖<=r):
  ‖(∑ j,Complex.log (1-b*conj (w j)))/(m:ℂ)+
   ∑ l∈Finset.range k,(b^(l+1)/(l+1))*
    ((∑ j,conj (w j)^(l+1))/(m:ℂ))‖<=
   r^(k+1)*(1-r)⁻¹/(k+1):=by
 let E (j:Fin m):ℂ:=Complex.log (1-b*conj (w j))+
  ∑ l∈Finset.range k,(b*conj (w j))^(l+1)/(l+1)
 let R:ℝ:=r^(k+1)*(1-r)⁻¹/(k+1)
 have hpoint (j:Fin m):‖E j‖<=R:=by
  apply F8 k (b*conj (w j)) r hr
  calc
   ‖b*conj (w j)‖=‖b‖*‖w j‖:=by rw [S0,Qb]
   _<=‖b‖*1:=RU (hw j) (S1 b)
   _<=r:=by simpa using hb
 have hswap:(∑ j:Fin m,∑ l∈Finset.range k,
   (b*conj (w j))^(l+1)/(l+1))/(m:ℂ)=
   ∑ l∈Finset.range k,(b^(l+1)/(l+1))*
    ((∑ j,conj (w j)^(l+1))/(m:ℂ)):=by
  rw [Finset.sum_comm,QE]
  apply QB rfl
  intro l hl
  calc
   _=(∑ j:Fin m,(b^(l+1)/(l+1))*conj (w j)^(l+1))/
     (m:ℂ):=by
    congr 1
    apply QB rfl
    intro j hj
    rw [mul_pow]
    ring
   _=_:=by rw [← Qv];ring
 have hid:(∑ j,E j)/(m:ℂ)=
   (∑ j,Complex.log (1-b*conj (w j)))/(m:ℂ)+
   ∑ l∈Finset.range k,(b^(l+1)/(l+1))*
    ((∑ j,conj (w j)^(l+1))/(m:ℂ)):=by
  simp only [E,QA,add_div,hswap]
 rw [← hid,RZ,Qc]
 have hsum:‖∑ j,E j‖<=(m:ℝ)*R:=by
  calc
   _<=∑ j,‖E j‖:=norm_sum_le _ _
   _<=∑ _j:Fin m,R:=QG (fun j hj=>hpoint j)
   _=_:=by simp
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hdiv:=div_le_div_of_nonneg_right hsum hp.le
 simpa only [mul_div_cancel_left₀ R (RY hp)] using hdiv
end Zg
namespace Zg
abbrev Dl (M:ℂ) (hM:M≠0) (k:ℕ) (hk:0<k):
  ∃ u:ℂ,‖u‖=1∧u^k*M=(‖M‖:ℂ):=by
 obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq ((‖M‖:ℂ)/M) hk
 have hp:0<‖M‖:=norm_pos_iff.mpr hM
 have hNorm:‖u‖^k=1:=by
  rw [← Complex.norm_pow,hu,RZ,Qe,RD,
   abs_of_pos hp,div_self (RY hp)]
 refine ⟨u,(pow_eq_one_iff_of_nonneg (S1 u) (Ro hk)).mp hNorm,?_⟩
 rw [hu,div_mul_cancel₀ _ hM]
abbrev KK (k:ℕ) (M s:ℝ) (hM:0<M)
  (hs:0<s) (hs1:s<=1/2) (hsM:s<=M/(8*(k+1))):
  s^(k+1+1)*(1-s)⁻¹/(k+1+1)<=
   (s^(k+1)*M/(k+1))/4:=by
 have hk:(0:ℝ)<k+1:=by positivity
 have hki:(0:ℝ)<k+1+1:=by positivity
 have hInv:(1-s)⁻¹<=2:=by
  apply (inv_le_iff_one_le_mul₀ (by linarith:0<1-s)).2
  linarith
 have hMul:=RU hInv (S4 hs.le (k+1+1))
 have hS:8*(k+1:ℝ)*s<=M:=by
  have hh:=(le_div_iff₀ (show 0<8*(k+1:ℝ) by positivity)).mp hsM
  nlinarith only [hh]
 have hS':2*s<=M/(4*(k+1)):=by
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hS]
 calc
  _<=s^(k+1+1)*2/(k+1+1):=
   div_le_div_of_nonneg_right hMul (by positivity)
  _<=s^(k+1+1)*2:=by
   apply div_le_self (by positivity)
   have hk0:(0:ℝ)<=k:=Rk k
   linarith
  _=s^(k+1)*(2*s):=by rw [pow_succ];ring
  _<=s^(k+1)*(M/(4*(k+1))):=
   RU hS' (S4 hs.le _)
  _=_:=by field_simp [RY hk]<;>ring
abbrev FN
  (m:ℕ->ℕ) (hm:∀ i,0<m i)
  (w:∀ i,Fin (m i)->ℂ) (hw:∀ i j,‖w i j‖<=1)
  (k:ℕ) (M:ℂ) (hM:M≠0)
  (hLower:∀ j<k,Tendsto
   (fun i=>(∑ l,conj (w i l)^(j+1))/(m i:ℂ)) atTop (𝓝 0))
  (hTop:Tendsto (fun i=>(∑ l,conj (w i l)^(k+1))/(m i:ℂ))
   atTop (𝓝 M))
  (rho:ℝ) (hrho:0<rho):
  ∃ b:ℂ,0<‖b‖∧‖b‖<=rho∧‖b‖<1∧
   ∃ eta:ℝ,0<eta∧∀ᶠ i in atTop,
    (∑ j,Real.log ‖1-b*conj (w i j)‖)/(m i:ℝ)<= -eta:=by
 have hMp:0<‖M‖:=norm_pos_iff.mpr hM
 have hkp:(0:ℝ)<k+1:=by positivity
 obtain ⟨u,hu,huM⟩:=Dl M hM (k+1) (by omega)
 let S:ℝ:=min rho (min (1/2) (‖M‖/(8*(k+1))))
 have hS:0<S:=by dsimp [S];positivity
 let s:ℝ:=S/2
 have hs:0<s:=by dsimp [s];positivity
 have hsS:s<=S:=by dsimp [s];linarith
 have hsRho:s<=rho:=hsS.trans (min_le_left _ _)
 have hs1:s<=1/2:=hsS.trans ((min_le_right _ _).trans (min_le_left _ _))
 have hsM:s<=‖M‖/(8*(k+1)):=
  hsS.trans ((min_le_right _ _).trans (min_le_right _ _))
 let b:ℂ:=(s:ℂ)*u
 have hb:‖b‖=s:=by simp [b,S0,hu,Qe,RD,abs_of_pos hs]
 let L:ℝ:=s^(k+1)*‖M‖/(k+1)
 have hL:0<L:=by dsimp [L];positivity
 have hleading:(b^(k+1)/(k+1))*M=(L:ℂ):=by
  dsimp [b,L]
  rw [mul_pow]
  have hn:((k+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp k)
  rw [div_mul_eq_mul_div,mul_assoc,huM]
  push_cast
  ring
 have hLow:Tendsto (fun i=>∑ j∈Finset.range k,
   (b^(j+1)/(j+1))*
    ((∑ l,conj (w i l)^(j+1))/(m i:ℂ))) atTop (𝓝 0):=by
  have hh:=tendsto_finsetSum (s:=Finset.range k) (fun j hj=>
   (S7 (x:=b^(j+1)/(j+1))).mul
    (hLower j (Finset.mem_range.mp hj)))
  simpa only [mul_zero,QD] using hh
 have hPoly:Tendsto (fun i=>∑ j∈Finset.range (k+1),
   (b^(j+1)/(j+1))*
    ((∑ l,conj (w i l)^(j+1))/(m i:ℂ))) atTop (𝓝 (L:ℂ)):=by
  have hh:=hLow.add ((S7 (x:=b^(k+1)/(k+1))).mul hTop)
  simpa only [QL,zero_add,hleading] using hh
 have hPolyRe:Tendsto (fun i=>(∑ j∈Finset.range (k+1),
   (b^(j+1)/(j+1))*
    ((∑ l,conj (w i l)^(j+1))/(m i:ℂ))).re) atTop (𝓝 L):=by
  have hc:Continuous (fun z:ℂ=>z.re):=by fun_prop
  simpa only [QO,Qh] using (hc.tendsto (L:ℂ)).comp hPoly
 have hPolyLarge:∀ᶠ i in atTop,3*L/4<(∑ j∈Finset.range (k+1),
   (b^(j+1)/(j+1))*
    ((∑ l,conj (w i l)^(j+1))/(m i:ℂ))).re:=
  hPolyRe.eventually (lt_mem_nhds (by linarith:3*L/4<L))
 refine ⟨b,by rw [hb];exact hs,by rwa [hb],by rw [hb];linarith,
  L/2,by positivity,?_⟩
 filter_upwards [hPolyLarge] with i hi
 have he:=Bm (m i) (hm i) (w i) (hw i)
  (k+1) b s (by linarith) hb.le
 have hr:=(Qn _).trans he
 rw [Q2,Q3,Qo] at hr
 simp only [Complex.log_re,Rj,Rl] at hr
 have hrem:=KK k ‖M‖ s hMp hs hs1 hsM
 change s^(k+1+1)*(1-s)⁻¹/(k+1+1)<=L/4 at hrem
 have hr':(∑ j,Real.log ‖1-b*conj (w i j)‖)/(m i:ℝ)+
   (∑ j∈Finset.range (k+1),(b^(j+1)/(j+1))*
    ((∑ l,conj (w i l)^(j+1))/(m i:ℂ))).re<=L/4:=hr.trans hrem
 linarith only [hi,hr']
abbrev Fq (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,‖w j‖<=1) (k:ℕ):
  ‖(∑ j,conj (w j)^k)/(m:ℂ)‖<=1:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 rw [RZ,Qc]
 apply (div_le_iff₀ hp).2
 have hpoint (j:Fin m):‖conj (w j)^k‖<=1:=by
  rw [S2,Qb]
  exact pow_le_one₀ (S1 (w j)) (hw j)
 have hh:=(norm_sum_le Finset.univ _).trans
  (QG (s:=Finset.univ) (fun j hj=>hpoint j))
 simpa using hh
abbrev Du
  (m:ℕ->ℕ) (hm:∀ i,0<m i)
  (w:∀ i,Fin (m i)->ℂ) (hw:∀ i j,‖w i j‖<=1)
  (a:ℕ->ℝ) (A r:ℝ) (hr0:0<=r) (hr:r<1)
  (ha0:∀ i,0<=a i) (har:∀ i,a i<=r)
  (ha:Tendsto a atTop (𝓝 A))
  (G:ℝ) (hG:0<G)
  (hGap:∀ i,G<=(∑ j,Real.log ‖1-(a i:ℂ)*conj (w i j)‖)/(m i:ℝ)):
  ∃(K:ℕ) (phi:ℕ->ℕ),StrictMono phi∧
   ∃ M:Fin K->ℂ,
    (∀ j:Fin K,Tendsto
     (fun i=>(∑ l,conj (w (phi i) l)^(j.val+1))/(m (phi i):ℂ))
     atTop (𝓝 (M j)))∧∃ j,M j≠0:=by
 have hPow:=(tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp (tendsto_add_atTop_nat 1)
 have hRem:Tendsto (fun k:ℕ=>r^(k+1)*(1-r)⁻¹) atTop (𝓝 0):=by
  simpa only [QO,zero_mul] using hPow.mul_const (1-r)⁻¹
 obtain ⟨K,hKR,hK⟩:=((hRem.eventually (gt_mem_nhds (show 0<G/4 by positivity))).and
  (eventually_ge_atTop (1:ℕ))).exists
 let mu (i:ℕ):Fin K->ℂ:=fun j=>
  (∑ l,conj (w i l)^(j.val+1))/(m i:ℂ)
 have hMem (i:ℕ):mu i∈Metric.closedBall (0:Fin K->ℂ) 1:=by
  rw [R0,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)<=1)).2
  intro j
  exact Fq (m i) (hm i) (w i) (hw i) (j.val+1)
 obtain ⟨M,hMBall,phi,hphi,hMu⟩:=
  (isCompact_closedBall (0:Fin K->ℂ) 1).tendsto_subseq hMem
 have hMoment (j:Fin K):Tendsto
   (fun i=>(∑ l,conj (w (phi i) l)^(j.val+1))/(m (phi i):ℂ))
   atTop (𝓝 (M j)):=by
  simpa only [QO,mu] using ((continuous_apply j).tendsto M).comp hMu
 refine ⟨K,phi,hphi,M,hMoment,?_⟩
 by_contra hAll
 push_neg at hAll
 have hA:=ha.comp hphi.tendsto_atTop
 have hAc:Tendsto (fun i=>(a (phi i):ℂ)) atTop (𝓝 (A:ℂ)):=
  Complex.continuous_ofReal.continuousAt.tendsto.comp hA
 have hPoly:Tendsto (fun i=>∑ j∈Finset.range K,
   (((a (phi i):ℂ)^(j+1))/(j+1))*
    ((∑ l,conj (w (phi i) l)^(j+1))/(m (phi i):ℂ)))
   atTop (𝓝 0):=by
  have hh:=tendsto_finsetSum (s:=Finset.range K) (fun j hj=>
   ((hAc.pow (j+1)).div_const (j+1)).mul
    (show Tendsto (fun i=>(∑ l,conj (w (phi i) l)^(j+1))/
     (m (phi i):ℂ)) atTop (𝓝 0) by
     simpa only [hAll ⟨j,Finset.mem_range.mp hj⟩] using
      hMoment ⟨j,Finset.mem_range.mp hj⟩))
  simpa only [mul_zero,QD] using hh
 have hPolyRe:Tendsto (fun i=>(∑ j∈Finset.range K,
   (((a (phi i):ℂ)^(j+1))/(j+1))*
    ((∑ l,conj (w (phi i) l)^(j+1))/(m (phi i):ℂ))).re)
   atTop (𝓝 0):=by
  have hc:Continuous (fun z:ℂ=>z.re):=by fun_prop
  simpa only [QO,Complex.zero_re] using (hc.tendsto 0).comp hPoly
 obtain ⟨i,hi⟩:=(hPolyRe.eventually
  (lt_mem_nhds (show-G/4<(0:ℝ) by linarith))).exists
 have hb:‖(a (phi i):ℂ)‖<=r:=by
  simpa only [Qe,RD,abs_of_nonneg (ha0 _)] using har (phi i)
 have herr:=Bm (m (phi i)) (hm _) (w (phi i)) (hw _)
  K (a (phi i):ℂ) r hr hb
 have hre:=(Qn _).trans herr
 rw [Q2,Q3,Qo] at hre
 simp only [Complex.log_re] at hre
 have hRemBound:r^(K+1)*(1-r)⁻¹/(K+1)<=G/4:=by
  apply (div_le_self (show 0<=r^(K+1)*(1-r)⁻¹ by positivity)
   (show (1:ℝ)<=K+1 by have h0:(0:ℝ)<=K:=Rk K;linarith)).trans
  exact hKR.le
 have hGap':=hGap (phi i)
 have hh:=hre.trans hRemBound
 linarith only [hh,hi,hGap',hG]
abbrev FO
  (m:ℕ->ℕ) (hm:∀ i,0<m i)
  (w:∀ i,Fin (m i)->ℂ) (hw:∀ i j,‖w i j‖<=1)
  (a:ℕ->ℝ) (A r:ℝ) (hr0:0<=r) (hr:r<1)
  (ha0:∀ i,0<=a i) (har:∀ i,a i<=r)
  (ha:Tendsto a atTop (𝓝 A)) (G:ℝ) (hG:0<G)
  (hGap:∀ i,G<=(∑ j,Real.log ‖1-(a i:ℂ)*conj (w i j)‖)/(m i:ℝ))
  (rho:ℝ) (hrho:0<rho):
  ∃ phi:ℕ->ℕ,StrictMono phi∧∃ b:ℂ,0<‖b‖∧‖b‖<=rho∧‖b‖<1∧
   ∃ eta:ℝ,0<eta∧∀ᶠ i in atTop,
    (∑ j,Real.log ‖1-b*conj (w (phi i) j)‖)/(m (phi i):ℝ)<= -eta:=by
 obtain ⟨K,phi,hphi,M,hMom,j,hj⟩:=
  Du m hm w hw a A r hr0 hr ha0 har ha G hG hGap
 have hEx:∃ k:ℕ,∃ hk:k<K,M ⟨k,hk⟩≠0:=⟨j.val,j.isLt,hj⟩
 let k:ℕ:=Nat.find hEx
 obtain ⟨hk,hMk⟩:=Nat.find_spec hEx
 have hLower (l:ℕ) (hl:l<k):Tendsto
   (fun i=>(∑ j,conj (w (phi i) j)^(l+1))/(m (phi i):ℂ)) atTop (𝓝 0):=by
  have hlK:l<K:=hl.trans hk
  have hz:M ⟨l,hlK⟩=0:=by
   by_contra hn
   exact Nat.find_min hEx hl ⟨hlK,hn⟩
  simpa only [hz] using hMom ⟨l,hlK⟩
 obtain ⟨b,hb0,hbr,hb1,eta,heta,hNeg⟩:=
  FN (fun i=>m (phi i)) (fun i=>hm _)
   (fun i=>w (phi i)) (fun i=>hw _) k (M ⟨k,hk⟩) hMk hLower
   (hMom ⟨k,hk⟩) rho hrho
 exact ⟨phi,hphi,b,hb0,hbr,hb1,eta,heta,hNeg⟩
end Zg
namespace Zb
abbrev IT (X Y K t:ℝ) (hK:0<=K)
  (hX:X<=K*Real.exp (-t)) (hY:Real.exp (-t/2)<=Y):
  X/Y<=K*Real.exp (-t/2):=by
 have hp:0<Y:=(Rz _).trans_le hY
 have heq:Real.exp (-t)=Real.exp (-t/2)*Real.exp (-t/2):=by
  rw [← Rv]
  congr 1
  ring
 have hh:=RU hY
  (show 0<=K*Real.exp (-t/2) by positivity)
 apply (div_le_iff₀ hp).2
 rw [heq] at hX
 nlinarith only [hX,hh]
abbrev HW (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop) (k:ℕ)
  (Bs:ℝ) (hb:0<Bs):
  Tendsto (fun i=>(m i:ℝ)^k*Real.exp (-Bs*(m i:ℝ))) atTop (𝓝 0):=by
 have hx:=Tendsto.const_mul_atTop hb hm
 have hh:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hx
 have hh':=(S7 (x:=Bs⁻¹^k)).mul hh
 have hh0:Tendsto (fun i=>Bs⁻¹^k*
   ((Bs*(m i:ℝ))^k*Real.exp (-(Bs*(m i:ℝ))))) atTop (𝓝 0):=by
  simpa only [QO,mul_zero] using hh'
 apply hh0.congr'
 apply Eventually.of_forall
 intro i
 dsimp only
 rw [mul_pow]
 have heq:Bs⁻¹^k*Bs^k=1:=by
  rw [← mul_pow,inv_mul_cancel₀ (RY hb),one_pow]
 rw [← mul_assoc,← mul_assoc,heq,one_mul,neg_mul]
abbrev G7
  (P:ℕ->Polynomial ℂ) (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (a:ℕ->ℂ) (b Q:ℂ) (hQ:Q≠0)
  (hScale:Tendsto (fun i=>(m i:ℂ)*(P i).eval 0/
   (-(P i).derivative.eval (a i))) atTop (𝓝 Q))
  (eta delta:ℝ) (heta:0<eta) (hdelta:0<delta)
  (hSmall:∀ i,‖(P i).eval b‖<=2*Real.exp (-eta*(m i:ℝ)))
  (hVariation:∀ i,‖(P i).eval 0-(P i).eval b‖<=
   ((m i:ℝ)+1)*Real.exp (-delta*(m i:ℝ)))
  (hD1:∀ i,Real.exp (-(eta*(m i:ℝ))/2)<=‖(P i).derivative.eval (a i)‖)
  (hD2:∀ i,Real.exp (-(delta*(m i:ℝ))/2)<=‖(P i).derivative.eval (a i)‖):False:=by
 have hBound (i:ℕ):‖(m i:ℂ)*(P i).eval 0/
   (-(P i).derivative.eval (a i))‖<=
   (m i:ℝ)*(2*Real.exp (-(eta*(m i:ℝ))/2)+
    ((m i:ℝ)+1)*Real.exp (-(delta*(m i:ℝ))/2)):=by
  have hd:0<‖(P i).derivative.eval (a i)‖:=(Rz _).trans_le (hD1 i)
  have hb:=IT ‖(P i).eval b‖ ‖(P i).derivative.eval (a i)‖
   2 (eta*(m i:ℝ)) (by norm_num) (by simpa only [neg_mul] using hSmall i) (hD1 i)
  have hv:=IT ‖(P i).eval 0-(P i).eval b‖
   ‖(P i).derivative.eval (a i)‖ ((m i:ℝ)+1) (delta*(m i:ℝ))
   (by positivity) (by simpa only [neg_mul] using hVariation i) (hD2 i)
  have htriangle:‖(P i).eval 0‖<=‖(P i).eval b‖+‖(P i).eval 0-(P i).eval b‖:=by
   have hh:=norm_add_le ((P i).eval b) ((P i).eval 0-(P i).eval b)
   simpa only [add_sub_cancel] using hh
  rw [RZ,S0,Qc,norm_neg]
  calc
   _=(m i:ℝ)*(‖(P i).eval 0‖/‖(P i).derivative.eval (a i)‖):=by ring
   _<=(m i:ℝ)*((‖(P i).eval b‖+‖(P i).eval 0-(P i).eval b‖)/
     ‖(P i).derivative.eval (a i)‖):=
    RU (div_le_div_of_nonneg_right htriangle hd.le)
     (Rk (m i))
   _=(m i:ℝ)*(‖(P i).eval b‖/‖(P i).derivative.eval (a i)‖+
     ‖(P i).eval 0-(P i).eval b‖/‖(P i).derivative.eval (a i)‖):=by rw [add_div]
   _<=_:=RU (RO hb hv) (Rk (m i))
 have h1:=HW m hm 1 (eta/2) (by positivity)
 have h2:=HW m hm 2 (delta/2) (by positivity)
 have h3:=HW m hm 1 (delta/2) (by positivity)
 have hh:=((S7 (x:=(2:ℝ))).mul h1).add (h2.add h3)
 have hh0:Tendsto (fun i=>2*((m i:ℝ)^1*Real.exp (-(eta/2)*(m i:ℝ)))+
   ((m i:ℝ)^2*Real.exp (-(delta/2)*(m i:ℝ))+
    (m i:ℝ)^1*Real.exp (-(delta/2)*(m i:ℝ)))) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_add,add_zero] using hh
 have hDecay:Tendsto (fun i=>(m i:ℝ)*
   (2*Real.exp (-(eta*(m i:ℝ))/2)+
    ((m i:ℝ)+1)*Real.exp (-(delta*(m i:ℝ))/2))) atTop (𝓝 0):=by
  apply hh0.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  have he: -(eta/2)*(m i:ℝ)= -(eta*(m i:ℝ))/2:=by ring
  have hd: -(delta/2)*(m i:ℝ)= -(delta*(m i:ℝ))/2:=by ring
  rw [he,hd]
  ring
 have hZero:=squeeze_zero_norm' (Eventually.of_forall hBound) hDecay
 exact hQ (tendsto_nhds_unique hScale hZero)
end Zb
namespace Za
abbrev FM (a e gamma:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (heA:e<=a^2/4)
  (hg:gamma<=a/16) (w:ℂ) (hw:‖w‖<=1)
  (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖(-1:ℂ)/((a:ℂ)-w)‖<=2∧
   ((-1:ℂ)/((a:ℂ)-w)).re<= -gamma:=by
 have hd:0<‖(a:ℂ)-w‖:=by linarith
 constructor
 ·
  rw [RZ,norm_neg,norm_one]
  apply (div_le_iff₀ hd).2
  linarith
 ·
  have hh:=Jn a e ha ha1 he he1 heA w hw hFar
  have hn:(((a:ℂ)-w)⁻¹).re>=gamma:=hg.trans hh
  simpa only [neg_div,one_div,Q8] using neg_le_neg hn
abbrev Fo (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a e gamma:ℝ) (ha:0<a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (heA:e<=a^2/4)
  (hg:gamma<=a/16)
  (hw:∀ j,‖w j‖<=1) (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  ‖(∑ j,(-1:ℂ)/((a:ℂ)-w j))/(m:ℂ)‖<=2∧
   ((∑ j,(-1:ℂ)/((a:ℂ)-w j))/(m:ℂ)).re<= -gamma∧
   (∑ j,(-1:ℂ)/((a:ℂ)-w j)).re<= -(m:ℝ)*gamma:=by
 have hpoint (j:Fin m):=FM a e gamma ha ha1
  he he1 heA hg (w j) (hw j) (hFar j)
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hsum:‖∑ j,(-1:ℂ)/((a:ℂ)-w j)‖<=(m:ℝ)*2:=by
  calc
   _<=∑ j,‖(-1:ℂ)/((a:ℂ)-w j)‖:=norm_sum_le _ _
   _<=∑ _j:Fin m,(2:ℝ):=QG (fun j hj=>(hpoint j).1)
   _=_:=by simp
 have hre:(∑ j,(-1:ℂ)/((a:ℂ)-w j)).re<= -(m:ℝ)*gamma:=by
  have hh:=QG (s:=Finset.univ) (fun j hj=>(hpoint j).2)
  simpa only [Qo,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_neg,neg_mul] using hh
 refine ⟨?_,?_,hre⟩
 ·
  rw [RZ,Qc]
  apply (div_le_iff₀ hp).2
  nlinarith only [hsum]
 ·
  rw [Q3]
  apply (div_le_iff₀ hp).2
  nlinarith only [hre]
abbrev Gc
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (A:ℝ) (hA:0<A) (hA1:A<=1)
  (haLo:∀ i,A/2<=a i) (ha1:∀ i,a i<=1)
  (he0:∀ i,0<=e i) (he1:∀ i,e i<=1/2)
  (heA:∀ i,e i<=(a i)^2/4)
  (ha:Tendsto a atTop (𝓝 A)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖)
  (hDefect:Tendsto (fun i=>(∑ j,(1-‖w i j‖^2))/(m i:ℝ))
   atTop (𝓝 0)):False:=by
 let gamma:ℝ:=A/32
 let s:ℝ:=gamma/8
 let eta:ℝ:=s*A/32
 have hg0:0<gamma:=by dsimp [gamma];positivity
 have hg2:gamma<=2:=by dsimp [gamma];linarith
 have hs:0<s:=by dsimp [s];positivity
 have heta:0<eta:=by dsimp [eta];positivity
 have ha0 (i:ℕ):0<a i:=by linarith [haLo i]
 have hgA (i:ℕ):gamma<=a i/16:=by dsimp [gamma];linarith [haLo i]
 have hsA (i:ℕ):s<=a i/2:=by dsimp [s,gamma];linarith [haLo i]
 let mu (i:ℕ):ℂ:=(∑ j,(-1:ℂ)/((a i:ℂ)-w i j))/(m i:ℂ)
 have hBounds (i:ℕ):=Fo (m i) (hmpos i)
  (w i) (a i) (e i) gamma (ha0 i) (ha1 i) (he0 i) (he1 i) (heA i)
  (hgA i) (hwUnit i) (hFar i)
 have hMem (i:ℕ):mu i∈Metric.closedBall (0:ℂ) 2:=by
  simpa only [R0,dist_zero_right,mu] using (hBounds i).1
 obtain ⟨Q,hQball,phi,hphi,hMean⟩:=
  (isCompact_closedBall (0:ℂ) 2).tendsto_subseq hMem
 have hp:=hphi.tendsto_atTop
 have hMeanRe:Tendsto (fun i=>(mu (phi i)).re) atTop (𝓝 Q.re):=by
  have hr:Continuous (fun x:ℂ=>x.re):=by fun_prop
  simpa only [QO] using (hr.tendsto Q).comp hMean
 have hQle:Q.re<= -gamma:=
  le_of_tendsto_of_tendsto hMeanRe S7
   (Eventually.of_forall (fun i=>(hBounds (phi i)).2.1))
 have hQ:Q.re<0:=by linarith
 let scalar (i:ℕ):ℝ:=
  2*((∑ j,(1-‖w i j‖^2))/(m i:ℝ))+
   4*s*e i/a i-s*a i/16
 have hScalar:Tendsto scalar atTop (𝓝 (-(s*A/16))):=by
  have hh:=((S7 (x:=(2:ℝ))).mul hDefect).add
   (((S7 (x:=(4*s:ℝ))).mul he).div ha (RY hA))
  have hhh:=hh.sub (((S7 (x:=s)).mul ha).div_const 16)
  simpa only [scalar,QO,Rq,mul_zero,zero_div,add_zero,zero_sub] using hhh
 have hLimit: -(s*A/16)< -eta:=by dsimp [eta];nlinarith only [RX hs hA]
 obtain ⟨N,hN⟩:=eventually_atTop.1 (hScalar.eventually (gt_mem_nhds hLimit))
 obtain ⟨M,hM⟩:=eventually_atTop.1 (hp.eventually (eventually_ge_atTop N))
 let chi (i:ℕ):ℕ:=phi (i+M)
 have hSmall (i:ℕ):scalar (chi i)<= -eta:=
  (hN (chi i) (hM (i+M) (by omega))).le
 have hchi:Tendsto chi atTop atTop:=hp.comp (tendsto_add_atTop_nat M)
 have hD (i:ℕ):(P (chi i)).derivative.eval (a (chi i):ℂ)≠0:=by
  rw [Z4.D8 (P (chi i)) (hP _)
   (m (chi i)) (hdeg _) (w (chi i)) (hw _)]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Rp (m (chi i))))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply norm_pos_iff.mp
  linarith [hFar (chi i) j,he1 (chi i)]
 refine Zn.G3
  (fun i=>P (chi i)) (fun i=>m (chi i)) (fun i=>hmpos _)
  (hm.comp hchi) (fun i=>w (chi i)) (fun i=>hw _)
  (fun i=>(a (chi i):ℂ)) (-1) (by norm_num) (fun i=>hRoot _) hD ?_
  gamma hg0 hg2 (fun i=>(hBounds (chi i)).2.2) Q hQ ?_ eta heta ?_
 ·
  intro i j
  exact (FM (a (chi i)) (e (chi i)) gamma (ha0 _)
   (ha1 _) (he0 _) (he1 _) (heA _) (hgA _) (w (chi i) j)
   (hwUnit _ j) (hFar _ j)).1
 ·
  simpa only [QO,chi,mu] using hMean.comp (tendsto_add_atTop_nat M)
 ·
  intro i
  have hb:=I5 (P (chi i)) (hP _) (m (chi i))
   (hdeg _) (z (chi i)) (hz _) (hzUnit _) (w (chi i)) (hw _) (hwUnit _)
   (a (chi i)) (e (chi i)) s (ha0 _) (ha1 _) (he0 _) (he1 _) hs (hsA _)
   (hFar _)
  have hExp:Real.exp (2*(∑ j,(1-‖w (chi i) j‖^2))+
    (m (chi i):ℝ)*(4*s*e (chi i)/a (chi i)-s*a (chi i)/16))<=
    Real.exp (-eta*(m (chi i):ℝ)):=by
   apply Real.exp_le_exp.mpr
   have hh:=RU (hSmall i)
    (Rk (m (chi i)):(0:ℝ)<=m (chi i))
   have hm0:(m (chi i):ℝ)≠0:=by exact_mod_cast Ro (hmpos _)
   dsimp [scalar] at hh
   have heq:(m (chi i):ℝ)*
     (2*((∑ j,(1-‖w (chi i) j‖^2))/(m (chi i):ℝ))+
      4*s*e (chi i)/a (chi i)-s*a (chi i)/16)=
     2*(∑ j,(1-‖w (chi i) j‖^2))+
      (m (chi i):ℝ)*(4*s*e (chi i)/a (chi i)-s*a (chi i)/16):=by
    field_simp [hm0,RY (ha0 (chi i))]
    <;>ring
   rw [heq] at hh
   nlinarith only [hh]
  have hb':=hb.trans (div_le_div_of_nonneg_right
   (RV (RU hExp (by norm_num))
    (S1 ((P (chi i)).derivative.eval (a (chi i):ℂ))))
   (show 0<=(m (chi i):ℝ)+1 by positivity))
  simpa only [s,mul_neg,mul_one,← sub_eq_add_neg,← Qj] using hb'
end Za
namespace Zb
abbrev FZ
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (A r epsilon:ℝ) (hA:0<A) (hAr:A<=r) (hr:r<1)
  (hE:0<epsilon) (hE1:epsilon<=1)
  (haLo:∀ i,A/2<=a i) (har:∀ i,a i<=r)
  (he0:∀ i,0<=e i) (heE:∀ i,e i<=epsilon/8)
  (heA:∀ i,e i<=(a i)^2/4)
  (ha:Tendsto a atTop (𝓝 A)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖)
  (hDefect:∀ i,epsilon*(m i:ℝ)<=∑ j,(1-‖w i j‖^2))
  (hLog:∀ i,-(epsilon*(1-r^2)/16)<=Real.log (1-e i)):False:=by
 have ha0 (i:ℕ):0<a i:=by linarith [haLo i]
 have ha1 (i:ℕ):a i<=1:=(har i).trans hr.le
 have he1 (i:ℕ):e i<=1/2:=by linarith [heE i]
 have hr0:0<=r:=by linarith
 let G:ℝ:=epsilon*(1-r^2)/16
 have hG:0<G:=by
  have hh:0<1-r^2:=by nlinarith only [hr0,hr]
  dsimp [G]
  positivity
 have hGap (i:ℕ):G<=
   (∑ j,Real.log ‖1-(a i:ℂ)*conj (w i j)‖)/(m i:ℝ):=
  JC (m i) (hmpos i) (w i) (hwUnit i)
   (a i) (e i) r epsilon (ha0 i).le (har i) hr (he0 i)
   (by linarith [heE i]) hE (hFar i) (hDefect i) (hLog i)
 obtain ⟨phi,hphi,b,hb0,hbE,hb1,eta,heta,hNeg⟩:=
  Zg.FO m hmpos w hwUnit a A r
   hr0 hr (fun i=>(ha0 i).le) har ha G hG hGap (epsilon/8) (by positivity)
 let gamma:ℝ:=A/32
 let s:ℝ:=gamma/8
 let sigma:ℝ:=min (s*gamma) (epsilon/2)
 let delta:ℝ:=epsilon/4
 have hg0:0<gamma:=by dsimp [gamma];positivity
 have hg2:gamma<=2:=by dsimp [gamma];linarith
 have hs:0<s:=by dsimp [s];positivity
 have hsigma:0<sigma:=by dsimp [sigma];positivity
 have hdelta:0<delta:=by dsimp [delta];positivity
 have hgA (i:ℕ):gamma<=a i/16:=by dsimp [gamma];linarith [haLo i]
 have hsA (i:ℕ):s<=a i:=by dsimp [s,gamma];linarith [haLo i]
 have hBounds (i:ℕ):=Za.Fo
  (m i) (hmpos i) (w i) (a i) (e i) gamma (ha0 i) (ha1 i)
  (he0 i) (he1 i) (heA i) (hgA i) (hwUnit i) (hFar i)
 let mu (i:ℕ):ℂ:=
  (∑ j,(-1:ℂ)/((a (phi i):ℂ)-w (phi i) j))/(m (phi i):ℂ)
 have hMem (i:ℕ):mu i∈Metric.closedBall (0:ℂ) 2:=by
  simpa only [R0,dist_zero_right,mu] using (hBounds (phi i)).1
 obtain ⟨Q,hQball,psi,hpsi,hMean⟩:=
  (isCompact_closedBall (0:ℂ) 2).tendsto_subseq hMem
 have hMeanRe:Tendsto (fun i=>(mu (psi i)).re) atTop (𝓝 Q.re):=by
  have hc:Continuous (fun z:ℂ=>z.re):=by fun_prop
  simpa only [QO] using (hc.tendsto Q).comp hMean
 have hQle:Q.re<= -gamma:=
  le_of_tendsto_of_tendsto hMeanRe S7
   (Eventually.of_forall (fun i=>(hBounds (phi (psi i))).2.1))
 have hQ:Q.re<0:=by linarith
 have hQne:Q≠0:=by intro hn;rw [hn] at hQ;norm_num at hQ
 have hComb:Tendsto (fun i=>phi (psi i)) atTop atTop:=
  hphi.tendsto_atTop.comp hpsi.tendsto_atTop
 have hEtaGap:0<1-Real.exp (-eta/2):=by
  have hh:Real.exp (-eta/2)<Real.exp 0:=Real.exp_lt_exp.mpr (by linarith)
  simpa using sub_pos.mpr hh
 have hDeltaGap:0<1-Real.exp (-delta/2):=by
  have hh:Real.exp (-delta/2)<Real.exp 0:=Real.exp_lt_exp.mpr (by linarith)
  simpa using sub_pos.mpr hh
 have hNeg':=hpsi.tendsto_atTop.eventually hNeg
 have hSmallE1:=(he.comp hComb).eventually (gt_mem_nhds hEtaGap)
 have hSmallE2:=(he.comp hComb).eventually (gt_mem_nhds hDeltaGap)
 obtain ⟨N,hN⟩:=eventually_atTop.1 ((hNeg'.and hSmallE1).and hSmallE2)
 let chi (i:ℕ):ℕ:=phi (psi (i+N))
 have hchi:Tendsto chi atTop atTop:=hComb.comp (tendsto_add_atTop_nat N)
 have hNegAll (i:ℕ):
   (∑ j,Real.log ‖1-b*conj (w (chi i) j)‖)/(m (chi i):ℝ)<= -eta:=
  (hN (i+N) (by omega)).1.1
 have hFarEta (i:ℕ) (j:Fin (m (chi i))):
   Real.exp (-eta/2)<=‖(a (chi i):ℂ)-w (chi i) j‖:=by
  have hh:=(hN (i+N) (by omega)).1.2
  dsimp only [Function.comp_def] at hh
  linarith [hFar (chi i) j]
 have hFarDelta (i:ℕ) (j:Fin (m (chi i))):
   Real.exp (-delta/2)<=‖(a (chi i):ℂ)-w (chi i) j‖:=by
  have hh:=(hN (i+N) (by omega)).2
  dsimp only [Function.comp_def] at hh
  linarith [hFar (chi i) j]
 have hD (i:ℕ):(P (chi i)).derivative.eval (a (chi i):ℂ)≠0:=by
  rw [Z4.D8 (P (chi i)) (hP _)
   (m (chi i)) (hdeg _) (w (chi i)) (hw _)]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Rp (m (chi i))))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact norm_pos_iff.mp ((Rz _).trans_le (hFarEta i j))
 have hInitial (i:ℕ):(∑ j,
   ‖1+((gamma/8:ℝ):ℂ)*((-1:ℂ)/((a (chi i):ℂ)-w (chi i) j))‖^2)<=
   (m (chi i):ℝ)*(1-sigma):=by
  have hh:=E1 (m (chi i))
   (fun j=>(-1:ℂ)/((a (chi i):ℂ)-w (chi i) j))
   (fun j=>(Za.FM (a (chi i)) (e (chi i))
    gamma (ha0 _) (ha1 _) (he0 _) (he1 _) (heA _) (hgA _) (w (chi i) j)
    (hwUnit _ j) (hFar _ j)).1)
   gamma s hg0.le hs.le (by dsimp [s];linarith) (hBounds (chi i)).2.2
  have hsL:sigma<=s*gamma:=min_le_left _ _
  have hmm:=RU hsL
   (Rk (m (chi i)):(0:ℝ)<=m (chi i))
  dsimp only [s] at hh hmm
  nlinarith only [hh,hmm]
 have hEnd (i:ℕ):(∑ j,
   ‖1+(a (chi i):ℂ)*((-1:ℂ)/((a (chi i):ℂ)-w (chi i) j))‖^2)<=
   (m (chi i):ℝ)*(1-sigma):=by
  have hh:=CW (m (chi i)) (w (chi i))
   (a (chi i)) (e (chi i)) epsilon (he0 _) (heE _) hE hE1 (hFar _) (hDefect _)
  have hsL:sigma<=epsilon/2:=min_le_right _ _
  have hmm:=RU hsL
   (Rk (m (chi i)):(0:ℝ)<=m (chi i))
  nlinarith only [hh,hmm]
 have hScale:=DG
  (fun i=>m (chi i)) (fun i=>hmpos _) (hm.comp hchi)
  (fun i j=>(-1:ℂ)/((a (chi i):ℂ)-w (chi i) j))
  (fun i j=>(Za.FM (a (chi i)) (e (chi i))
   gamma (ha0 _) (ha1 _) (he0 _) (he1 _) (heA _) (hgA _) (w (chi i) j)
   (hwUnit _ j) (hFar _ j)).1)
  gamma hg0 hg2 (fun i=>(hBounds (chi i)).2.2) Q hQ
  (by simpa only [QO,chi,mu] using hMean.comp (tendsto_add_atTop_nat N))
  (fun i=>a (chi i)) (fun i=>hsA _) (fun i=>ha1 _)
  sigma hsigma hInitial hEnd
 have hPolyScale:Tendsto (fun i=>(m (chi i):ℂ)*(P (chi i)).eval 0/
   (-(P (chi i)).derivative.eval (a (chi i):ℂ))) atTop (𝓝 (-1/Q)):=by
  apply hScale.congr'
  apply Eventually.of_forall
  intro i
  exact (HZ (P (chi i)) (m (chi i)) (w (chi i))
   (hw _) (a (chi i)) (hRoot _) (hD i)).symm
 refine G7 (fun i=>P (chi i)) (fun i=>m (chi i))
  (hm.comp hchi) (fun i=>(a (chi i):ℂ)) b (-1/Q)
  (div_ne_zero (by norm_num) hQne) hPolyScale eta delta heta hdelta ?_ ?_ ?_ ?_
 ·
  intro i
  exact I9 (P (chi i)) (hP _) (m (chi i)) (hmpos _)
   (hdeg _) (z (chi i)) (hz _) (hzUnit _) (w (chi i)) (hw _) (hwUnit _)
   b hb1 eta (hNegAll i)
 ·
  intro i
  have hh:=Ib (P (chi i)) (hP _)
   (m (chi i)) (hdeg _) (w (chi i)) (hw _) (hwUnit _) epsilon hE.le hE1
   (hDefect _) b hbE
  have hExp: -epsilon*(m (chi i):ℝ)/4= -delta*(m (chi i):ℝ):=by
   dsimp [delta]
   ring
  simpa only [hExp,Rj,Rl] using hh
 ·
  intro i
  have hh:=CN (P (chi i)) (hP _) (m (chi i))
   (hdeg _) (w (chi i)) (hw _) (a (chi i):ℂ) eta (hFarEta i)
  have hn:(0:ℝ)<=m (chi i):=Rk (m (chi i))
  simp only [neg_mul] at hh
  have hnon:=RW hn (Rz (-(eta*(m (chi i):ℝ))/2)).le
  nlinarith only [hh,hnon]
 ·
  intro i
  have hh:=CN (P (chi i)) (hP _) (m (chi i))
   (hdeg _) (w (chi i)) (hw _) (a (chi i):ℂ) delta (hFarDelta i)
  have hn:(0:ℝ)<=m (chi i):=Rk (m (chi i))
  simp only [neg_mul] at hh
  have hnon:=RW hn (Rz (-(delta*(m (chi i):ℝ))/2)).le
  nlinarith only [hh,hnon]
end Zb
namespace Zb
abbrev Cx (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,‖w j‖<=1):
  0<=(∑ j,(1-‖w j‖^2))/(m:ℝ)∧
   (∑ j,(1-‖w j‖^2))/(m:ℝ)<=1:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 constructor
 ·
  apply div_nonneg _ hp.le
  exact QK (fun j hj=>by nlinarith [S1 (w j),hw j])
 ·
  apply (div_le_iff₀ hp).2
  have hh:=QG (s:=Finset.univ) (fun j hj=>
   show 1-‖w j‖^2<=(1:ℝ) by nlinarith [S5 ‖w j‖])
  simpa using hh
abbrev G0
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (A:ℝ) (hA:0<A) (hA1:A<1)
  (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1) (he0:∀ i,0<=e i)
  (ha:Tendsto a atTop (𝓝 A)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖)
  (D:ℝ) (hD:Tendsto (fun i=>(∑ j,(1-‖w i j‖^2))/(m i:ℝ))
   atTop (𝓝 D)):False:=by
 have hDBounds (i:ℕ):=Cx (m i) (hmpos i) (w i) (hwUnit i)
 have hD0:0<=D:=le_of_tendsto_of_tendsto S7 hD
  (Eventually.of_forall (fun i=>(hDBounds i).1))
 have hD1:D<=1:=le_of_tendsto_of_tendsto hD S7
  (Eventually.of_forall (fun i=>(hDBounds i).2))
 have hLo:=ha.eventually (lt_mem_nhds (show A/2<A by linarith))
 have hEA:=he.eventually (gt_mem_nhds (show 0<A^2/16 by positivity))
 by_cases hDz:D=0
 ·
  have hE1:=he.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((hLo.and hEA).and hE1)
  let chi (i:ℕ):=i+N
  have hLoAll (i:ℕ):A/2<=a (chi i):=(hN (i+N) (by omega)).1.1.le
  have hE1All (i:ℕ):e (chi i)<=1/2:=(hN (i+N) (by omega)).2.le
  have hEAAll (i:ℕ):e (chi i)<=(a (chi i))^2/4:=by
   have he':=(hN (i+N) (by omega)).1.2
   have ha':=mul_self_le_mul_self (show 0<=A/2 by positivity) (hLoAll i)
   nlinarith only [he',ha']
  exact Za.Gc
   (fun i=>P (chi i)) (fun i=>hP _) (fun i=>m (chi i)) (fun i=>hmpos _)
   (hm.comp (tendsto_add_atTop_nat N)) (fun i=>hdeg _)
   (fun i=>z (chi i)) (fun i=>hz _) (fun i=>hzUnit _)
   (fun i=>w (chi i)) (fun i=>hw _) (fun i=>hwUnit _)
   (fun i=>a (chi i)) (fun i=>e (chi i)) A hA hA1.le hLoAll
   (fun i=>ha1 _) (fun i=>he0 _) hE1All hEAAll
   (ha.comp (tendsto_add_atTop_nat N)) (he.comp (tendsto_add_atTop_nat N))
   (fun i=>hRoot _) (fun i=>hFar _)
   (by simpa only [hDz,QO,chi] using hD.comp (tendsto_add_atTop_nat N))
 ·
  have hDp:0<D:=RT hD0 (Ne.symm hDz)
  let epsilon:ℝ:=D/2
  let r:ℝ:=(1+A)/2
  let G:ℝ:=epsilon*(1-r^2)/16
  have hE:0<epsilon:=by dsimp [epsilon];positivity
  have hE1:epsilon<=1:=by dsimp [epsilon];linarith
  have hAr:A<=r:=by dsimp [r];linarith
  have hr:r<1:=by dsimp [r];linarith
  have hr0:0<=r:=by dsimp [r];linarith
  have hG:0<G:=by
   have hh:0<1-r^2:=by nlinarith only [hr0,hr]
   dsimp [G]
   positivity
  have hHi:=ha.eventually (gt_mem_nhds (show A<r by dsimp [r];linarith))
  have hEE:=he.eventually (gt_mem_nhds (show 0<epsilon/8 by positivity))
  have hLogLim:Tendsto (fun i=>Real.log (1-e i)) atTop (𝓝 0):=by
   have hOne:Tendsto (fun i=>1-e i) atTop (𝓝 (1:ℝ)):=by
    simpa only [sub_zero] using ((S7 (x:=(1:ℝ))).sub he)
   have hh:=(Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp hOne
   simpa only [QO,sub_zero,Real.log_one] using hh
  have hLog:=hLogLim.eventually (lt_mem_nhds (show-G<(0:ℝ) by linarith))
  have hDef:=hD.eventually (lt_mem_nhds (show epsilon<D by dsimp [epsilon];linarith))
  have hAll:∀ᶠ i in atTop,A/2<=a i∧a i<=r∧e i<=epsilon/8∧
    e i<=A^2/16∧ -G<=Real.log (1-e i)∧
     epsilon<=(∑ j,(1-‖w i j‖^2))/(m i:ℝ):=by
   filter_upwards [hLo,hHi,hEE,hEA,hLog,hDef] with i h1 h2 h3 h4 h5 h6
   exact ⟨h1.le,h2.le,h3.le,h4.le,h5.le,h6.le⟩
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let chi (i:ℕ):=i+N
  have hGood (i:ℕ):=hN (i+N) (by omega)
  have hLoAll (i:ℕ):A/2<=a (chi i):=(hGood i).1
  have hEAAll (i:ℕ):e (chi i)<=(a (chi i))^2/4:=by
   have he':=(hGood i).2.2.2.1
   have ha':=mul_self_le_mul_self (show 0<=A/2 by positivity) (hLoAll i)
   nlinarith only [he',ha']
  have hDefAll (i:ℕ):epsilon*(m (chi i):ℝ)<=
    ∑ j,(1-‖w (chi i) j‖^2):=by
   have hp:(0:ℝ)<m (chi i):=by exact_mod_cast hmpos (chi i)
   exact (le_div_iff₀ hp).mp (hGood i).2.2.2.2.2
  exact FZ
   (fun i=>P (chi i)) (fun i=>hP _) (fun i=>m (chi i)) (fun i=>hmpos _)
   (hm.comp (tendsto_add_atTop_nat N)) (fun i=>hdeg _)
   (fun i=>z (chi i)) (fun i=>hz _) (fun i=>hzUnit _)
   (fun i=>w (chi i)) (fun i=>hw _) (fun i=>hwUnit _)
   (fun i=>a (chi i)) (fun i=>e (chi i)) A r epsilon hA hAr hr hE hE1 hLoAll
   (fun i=>(hGood i).2.1) (fun i=>he0 _) (fun i=>(hGood i).2.2.1) hEAAll
   (ha.comp (tendsto_add_atTop_nat N)) (he.comp (tendsto_add_atTop_nat N))
   (fun i=>hRoot _) (fun i=>hFar _) hDefAll (fun i=>(hGood i).2.2.2.2.1)
abbrev G1
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (A:ℝ) (hA:0<A) (hA1:A<1)
  (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1) (he0:∀ i,0<=e i)
  (ha:Tendsto a atTop (𝓝 A)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖):False:=by
 let d (i:ℕ):ℝ:=(∑ j,(1-‖w i j‖^2))/(m i:ℝ)
 have hMem (i:ℕ):d i∈Set.Icc (0:ℝ) 1:=
  Cx (m i) (hmpos i) (w i) (hwUnit i)
 obtain ⟨D,hDmem,phi,hphi,hD⟩:=isCompact_Icc.tendsto_subseq hMem
 have hp:=hphi.tendsto_atTop
 exact G0 (fun i=>P (phi i)) (fun i=>hP _)
  (fun i=>m (phi i)) (fun i=>hmpos _) (hm.comp hp) (fun i=>hdeg _)
  (fun i=>z (phi i)) (fun i=>hz _) (fun i=>hzUnit _)
  (fun i=>w (phi i)) (fun i=>hw _) (fun i=>hwUnit _)
  (fun i=>a (phi i)) (fun i=>e (phi i)) A hA hA1
  (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>he0 _) (ha.comp hp) (he.comp hp)
  (fun i=>hRoot _) (fun i=>hFar _) D hD
end Zb
namespace Ze
def LL (m:ℕ) (q:Fin m->ℂ) (x:ℝ):ℂ:=
 (Set.Icc (-Real.sqrt (m:ℝ)/128) (Real.sqrt (m:ℝ)/128)).indicator
  (fun t=>∏ j,(1+(((t:ℂ)*Complex.I)/(Real.sqrt (m:ℝ):ℂ))*q j)) x
abbrev LO (m:ℕ) (q:Fin m->ℂ):
  MeasureTheory.AEStronglyMeasurable (LL m q) MeasureTheory.volume:=by
 have h:Continuous (fun t:ℝ=>
   ∏ j,(1+(((t:ℂ)*Complex.I)/(Real.sqrt (m:ℝ):ℂ))*q j)):=by fun_prop
 exact h.aestronglyMeasurable.indicator measurableSet_Icc
abbrev LM (m:ℕ) (hm:0<m) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (hsum:∑ j,q j=0)
  (hquad:(∑ j,(q j)^2).re<= -(m:ℝ)/2) (x:ℝ):
  ‖LL m q x‖<=Real.exp (-x^2/8):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hsp:0<Real.sqrt (m:ℝ):=RK.2 hp
 by_cases hx:x∈Set.Icc (-Real.sqrt (m:ℝ)/128) (Real.sqrt (m:ℝ)/128)
 ·
  rw [LL,RM hx]
  have hab: |x| <=Real.sqrt (m:ℝ)/128:=by
   rw [abs_le]
   constructor<;>linarith [hx.1,hx.2]
  have hs: |x/Real.sqrt (m:ℝ)| <=1/128:=by
   rw [abs_div,abs_of_pos hsp]
   apply (div_le_iff₀ hsp).2
   linarith
  have h:=DK m q hq hsum hquad (x/Real.sqrt (m:ℝ)) hs
  have hc:(((x/Real.sqrt (m:ℝ):ℝ):ℂ)*Complex.I)=
    ((x:ℂ)*Complex.I)/(Real.sqrt (m:ℝ):ℂ):=by
   push_cast
   ring
  have he: -(m:ℝ)*(x/Real.sqrt (m:ℝ))^2/8= -x^2/8:=by
   rw [div_pow,RI (RR hp)]
   field_simp
   <;>ring
  simpa only [hc,he] using h
 ·
  rw [LL,RN hx,norm_zero]
  exact (Rz _).le
end Ze
namespace Ze
open Filter MeasureTheory
abbrev DH
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ)
  (hq:∀ i j,‖q i j‖<=2)
  (hsum:∀ i,∑ j,q i j=0)
  (hquad:∀ i,(∑ j,(q i j)^2).re<= -(m i:ℝ)/2)
  (hsecond:Tendsto (fun i=>(∑ j,(q i j)^2)/(m i:ℂ)) atTop (𝓝 (-1))):
  Tendsto (fun i=>∫ x:ℝ,LL (m i) (q i) x) atTop
   (𝓝 ((Real.sqrt (2*Real.pi):ℝ):ℂ)):=by
 have hpoint:∀ x:ℝ,Tendsto (fun i=>LL (m i) (q i) x) atTop
   (𝓝 ((Real.exp (-x^2/2):ℝ):ℂ)):=by
  intro x
  have h:=BX m hmpos hm q hq hsum (-1) hsecond ((x:ℂ)*Complex.I)
  have he: -(((x:ℂ)*Complex.I)^2/2)*(-1)=((-x^2/2:ℝ):ℂ):=by
   apply Q4<;>simp [pow_two,Q7,Q6]<;>ring
  rw [he,← Complex.ofReal_exp] at h
  apply h.congr'
  have hroot:=Real.tendsto_sqrt_atTop.comp hm
  have hlarge:∀ᶠ i in atTop,128* |x| <=Real.sqrt (m i:ℝ):=(tendsto_atTop.1 hroot) _
  filter_upwards [hlarge] with i hi
  have hx:x∈Set.Icc (-Real.sqrt (m i:ℝ)/128) (Real.sqrt (m i:ℝ)/128):=by
   have hlo:=neg_abs_le x
   have hhi:=le_abs_self x
   constructor<;>linarith
  simp only [LL,RM hx]
 have hint:Integrable (fun x:ℝ=>Real.exp (-x^2/8)):=by
  convert integrable_exp_neg_mul_sq (b:=(1/8:ℝ)) (by norm_num) using 1
  funext x
  congr 1
  ring
 have hlim:=tendsto_integral_of_dominated_convergence
  (fun x:ℝ=>Real.exp (-x^2/8))
  (fun i=>LO (m i) (q i)) hint
  (fun i=>ae_of_all _ (fun x=>LM (m i) (hmpos i) (q i)
   (hq i) (hsum i) (hquad i) x)) (ae_of_all _ hpoint)
 have hi:(∫ x:ℝ,Real.exp (-x^2/2))=Real.sqrt (2*Real.pi):=by
  calc
   _=∫ x:ℝ,Real.exp (-(1/2:ℝ)*x^2):=by
    congr 1
    funext x
    congr 1
    ring
   _=Real.sqrt (Real.pi/(1/2:ℝ)):=integral_gaussian _
   _=_:=by congr 1;ring
 rw [integral_complex_ofReal,hi] at hlim
 exact hlim
end Ze
namespace Ze
open MeasureTheory
abbrev LN (m:ℕ) (hm:0<m) (q:Fin m->ℂ):
  (∫ x:ℝ,LL m q x)=
   Real.sqrt (m:ℝ)•(∫ t:ℝ in (-(1/128:ℝ))..(1/128:ℝ),
    ∏ j,(1+((t:ℂ)*Complex.I)*q j)):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 let c:ℝ:=Real.sqrt (m:ℝ)
 have hc:0<c:=RK.2 hp
 let f:ℝ->ℂ:=fun t=>∏ j,(1+((t:ℂ)*Complex.I)*q j)
 have heq:LL m q=
   (Set.Icc (-c/128) (c/128)).indicator (fun x=>f (x/c)):=by
  unfold LL
  apply Set.indicator_congr
  intro y _
  apply Qw rfl
  intro j _
  dsimp [f,c]
  push_cast
  congr 1
  ring
 rw [heq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le (show-c/128<=c/128 by linarith),
  intervalIntegral.integral_comp_div f (RY hc)]
 have hlo:(-c/128)/c= -(1/128:ℝ):=by field_simp [RY hc]
 have hhi:(c/128)/c=(1/128:ℝ):=by field_simp [RY hc]
 rw [hlo,hhi]
end Ze
namespace Ze
abbrev DM
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (q:∀ i,Fin (m i)->ℂ)
  (hq:∀ i j,‖q i j‖<=2)
  (hsum:∀ i,∑ j,q i j=0)
  (hquad:∀ i,(∑ j,(q i j)^2).re<= -(m i:ℝ)/2)
  (hsecond:Tendsto (fun i=>(∑ j,(q i j)^2)/(m i:ℂ)) atTop (𝓝 (-1))):
  Tendsto (fun i=>Real.sqrt (m i:ℝ)•
   (∫ t:ℝ in (-(1/128:ℝ))..(1/128:ℝ),
    ∏ j,(1+((t:ℂ)*Complex.I)*q i j))) atTop
   (𝓝 ((Real.sqrt (2*Real.pi):ℝ):ℂ)):=by
 have h:=DH m hmpos hm q hq hsum hquad hsecond
 have heq:(fun i=>∫ x:ℝ,LL (m i) (q i) x)=
   (fun i=>Real.sqrt (m i:ℝ)•
    (∫ t:ℝ in (-(1/128:ℝ))..(1/128:ℝ),
     ∏ j,(1+((t:ℂ)*Complex.I)*q i j))):=by
  funext i
  exact LN (m i) (hmpos i) (q i)
 rwa [heq] at h
abbrev DI:((Real.sqrt (2*Real.pi):ℝ):ℂ)≠0:=by
 apply Complex.ofReal_ne_zero.mpr
 exact RY (RK.2 (by positivity))
end Ze
namespace Zn
abbrev K5 (m:ℕ) (w:Fin m->ℂ) (s:Multiset ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=s) (f:ℂ->ℂ):
  (s.map f).prod=∏ j,f (w j):=by
 rw [← hw,R4,Rb,QU,QY]
 rfl
abbrev Ie (P:Polynomial ℂ) (z:ℂ) (a b:ℝ)
  (hz:P.derivative.eval z≠0) (m:ℕ) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  P.eval (z+(b:ℂ)*Complex.I)-P.eval (z+(a:ℂ)*Complex.I)=
   Complex.I*P.derivative.eval z*
    (∫ t:ℝ in a..b,∏ j,(1+((t:ℂ)*Complex.I)*(z-w j)⁻¹)):=by
 rw [Ig P z a b hz]
 apply congrArg (fun I:ℂ=>Complex.I*P.derivative.eval z*I)
 apply intervalIntegral.integral_congr
 intro t ht
 simpa only [div_eq_mul_inv] using K5 m w
  P.derivative.roots hw (fun x=>1+((t:ℂ)*Complex.I)/(z-x))
abbrev DJ
  (P:ℕ->Polynomial ℂ) (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (z:ℕ->ℂ) (hz:∀ i,(P i).derivative.eval (z i)≠0)
  (hq:∀ i j,‖(z i-w i j)⁻¹‖<=2)
  (hsum:∀ i,∑ j,(z i-w i j)⁻¹=0)
  (hquad:∀ i,(∑ j,((z i-w i j)⁻¹)^2).re<= -(m i:ℝ)/2)
  (hsecond:Tendsto (fun i=>(∑ j,((z i-w i j)⁻¹)^2)/(m i:ℂ))
   atTop (nhds (-1))):
  Tendsto (fun i=>(Real.sqrt (m i:ℝ):ℂ)*
   ((P i).eval (z i+((1/128:ℝ):ℂ)*Complex.I)-
    (P i).eval (z i+((-(1/128:ℝ)):ℂ)*Complex.I))/
    (P i).derivative.eval (z i)) atTop
   (nhds (Complex.I*((Real.sqrt (2*Real.pi):ℝ):ℂ))):=by
 have h:=Ze.DM m hmpos hm
  (fun i j=>(z i-w i j)⁻¹) hq hsum hquad hsecond
 have hi:=(S7 (x:=Complex.I)).mul h
 apply hi.congr'
 filter_upwards [] with i
 have he:=Ie (P i) (z i) (-(1/128:ℝ))
  (1/128:ℝ) (hz i) (m i) (w i) (hw i)
 simp only [Complex.ofReal_neg] at he
 rw [he]
 simp only [Qp]
 field_simp [hz i]
 <;>ring
end Zn
namespace Z6
abbrev Kr (m:ℕ) (U L D:ℂ) (gamma:ℝ)
  (hU:‖U‖<=2*Real.exp (-gamma*(m:ℝ)))
  (hL:‖L‖<=2*Real.exp (-gamma*(m:ℝ)))
  (hD:((m:ℝ)+1)*Real.exp (-gamma*(m:ℝ)/2)<=‖D‖):
  ‖(Real.sqrt (m:ℝ):ℂ)*(U-L)/D‖<=
   4*Real.exp (-gamma*(m:ℝ)/2):=by
 let E:ℝ:=Real.exp (-gamma*(m:ℝ)/2)
 have hE:0<E:=Rz _
 have hExp:Real.exp (-gamma*(m:ℝ))=E^2:=by
  dsimp [E]
  rw [pow_two,← Rv]
  congr 1
  ring
 rw [hExp] at hU hL
 have hdp:0<‖D‖:=lt_of_lt_of_le
  (RX (show 0<(m:ℝ)+1 by positivity) hE) hD
 have hroot:Real.sqrt (m:ℝ)<=(m:ℝ)+1:=by
  have hs:=RI (Rk m:(0:ℝ)<=m)
  nlinarith [RJ (m:ℝ),(Rk m:(0:ℝ)<=m),S5 (m:ℝ)]
 have hdiff:‖U-L‖<=4*E^2:=(S3 U L).trans (by linarith)
 have hnum:Real.sqrt (m:ℝ)*‖U-L‖<=4*E*‖D‖:=by
  calc
   _<=Real.sqrt (m:ℝ)*(4*E^2):=
    RU hdiff (RJ _)
   _<=((m:ℝ)+1)*(4*E^2):=RV hroot (by positivity)
   _<=_:=by
    have hh:=RU hD (show 0<=4*E by positivity)
    change ((m:ℝ)+1)*(4*E^2)<=4*E*‖D‖
    nlinarith [hh]
 rw [RZ,S0,Qe,RD,
  abs_of_nonneg (RJ _)]
 exact (div_le_iff₀ hdp).2 hnum
abbrev Ks (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (U L D:ℕ->ℂ) (gamma:ℝ) (hg:0<gamma)
  (hU:∀ i,‖U i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hL:∀ i,‖L i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hD:∀ i,((m i:ℝ)+1)*Real.exp (-gamma*(m i:ℝ)/2)<=‖D i‖):
  Tendsto (fun i=>(Real.sqrt (m i:ℝ):ℂ)*(U i-L i)/D i) atTop (𝓝 0):=by
 have hs:Tendsto (fun i=>(gamma/2)*(m i:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop (by linarith) hm
 have he:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
 have heq:(fun i=>Real.exp (-((gamma/2)*(m i:ℝ))))=
   (fun i=>Real.exp (-gamma*(m i:ℝ)/2)):=by
  funext i
  congr 1
  ring
 change Tendsto (fun i=>Real.exp (-((gamma/2)*(m i:ℝ)))) atTop (𝓝 0) at he
 rw [heq] at he
 have hbound:=(S7 (x:=(4:ℝ))).mul he
 have hz:Tendsto (fun i=>4*Real.exp (-gamma*(m i:ℝ)/2)) atTop (𝓝 0):=by simpa using hbound
 exact squeeze_zero_norm' (Eventually.of_forall (fun i=>Kr (m i)
  (U i) (L i) (D i) gamma (hU i) (hL i) (hD i))) hz
abbrev G8 (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (U L D:ℕ->ℂ) (gamma:ℝ) (hg:0<gamma)
  (hU:∀ i,‖U i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hL:∀ i,‖L i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hD:∀ i,((m i:ℝ)+1)*Real.exp (-gamma*(m i:ℝ)/2)<=‖D i‖)
  (G:ℂ) (hG:G≠0)
  (hlim:Tendsto (fun i=>(Real.sqrt (m i:ℝ):ℂ)*(U i-L i)/D i) atTop (𝓝 G)):False:=by
 exact hG (tendsto_nhds_unique hlim (Ks m hm U L D gamma hg hU hL hD))
end Z6
namespace Ze
abbrev DL (m:ℕ) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (s:ℝ) (hs0:0<=s) (hs:s<=1/128)
  (hmean:‖∑ j,q j‖<=(m:ℝ)*s/16)
  (hquad:(∑ j,(q j)^2).re<= -(m:ℝ)/2):
  ‖∏ j,(1+((s:ℂ)*Complex.I)*q j)‖<=Real.exp (-(m:ℝ)*s^2/16):=by
 let t:ℂ:=(s:ℂ)*Complex.I
 have htn:‖t‖=s:=by simp [t,S0,Qe,RD,abs_of_nonneg hs0]
 have ht:‖t‖*2<=1/2:=by rw [htn];linarith
 have herr:=Dt m q 2 (by norm_num) hq t ht
 have hc:(2/3:ℝ)*(s*2)^3<=s^2/8:=by
  have h:=RU hs (S5 s)
  nlinarith [h]
 have hm:(0:ℝ)<=m:=Rk _
 have herr2:‖(∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)+
   t^2/2*(∑ j,(q j)^2)‖<=(m:ℝ)*s^2/8:=by
  apply herr.trans
  rw [htn]
  nlinarith [RU hc hm]
 have ht2:t^2/2=((-s^2/2:ℝ):ℂ):=by
  apply Q4<;>simp [t,pow_two,Q7,Q6]<;>ring
 have hre:=(Qn ((∑ j,Complex.log (1+t*q j))-t*(∑ j,q j)+
  t^2/2*(∑ j,(q j)^2))).trans herr2
 rw [ht2] at hre
 simp only [Q2,Qs,Q7,Qh,
  Qf,zero_mul,sub_zero] at hre
 have hlin:(t*(∑ j,q j)).re<=(m:ℝ)*s^2/16:=by
  have h:=(Qn (t*(∑ j,q j)))
  rw [S0,htn] at h
  have hh:=RU hmean hs0
  nlinarith [h,hh]
 simp only [Q7] at hlin
 have hq2:=RU hquad (S5 s)
 have hreal:(∑ j,Complex.log (1+t*q j)).re<= -(m:ℝ)*s^2/16:=by
  nlinarith [hre,hlin,hq2]
 change ‖∏ j,(1+t*q j)‖<=_
 rw [IE m q t,Complex.norm_exp]
 ·
  exact Real.exp_le_exp.mpr hreal
 ·
  intro j
  have h:‖t*q j‖<=‖t‖*2:=by rw [S0];exact RU (hq j) (S1 t)
  linarith
abbrev II (m:ℕ) (q:Fin m->ℂ) (hq:∀ j,‖q j‖<=2)
  (t xi:ℂ) (ht:‖t‖<=1/4):
  ‖∏ j,(1+(t+xi)*q j)‖<=
   Real.exp (4*(m:ℝ)*‖xi‖)*‖∏ j,(1+t*q j)‖:=by
 have hp (j:Fin m):‖1+(t+xi)*q j‖<=
   ‖1+t*q j‖*Real.exp (4*‖xi‖):=by
  have hn:=norm_sub_norm_le (1:ℂ) (-(t*q j))
  simp only [norm_one,sub_neg_eq_add,norm_neg,S0] at hn
  have htq:=RU (hq j) (S1 t)
  have hbase:(1/2:ℝ)<=‖1+t*q j‖:=by nlinarith [hn,htq,ht]
  have he:1+(t+xi)*q j=(1+t*q j)+xi*q j:=by ring
  rw [he]
  have hadd:=norm_add_le (1+t*q j) (xi*q j)
  rw [S0] at hadd
  have hxi:=RU (hq j) (S1 xi)
  have hbmul:=RV hbase (show 0<=4*‖xi‖ by positivity)
  have hmid:‖(1+t*q j)+xi*q j‖<=‖1+t*q j‖*(1+4*‖xi‖):=by
   nlinarith [hadd,hxi,hbmul]
  have hexp:=RU (Ru (4*‖xi‖)) (S1 (1+t*q j))
  nlinarith [hmid,hexp]
 rw [Qd,Qd]
 have hprod:=Qy (s:=Finset.univ)
  (f:=fun j=>‖1+(t+xi)*q j‖)
  (g:=fun j=>‖1+t*q j‖*Real.exp (4*‖xi‖))
  (fun j hj=>S1 _) (fun j hj=>hp j)
 rw [Qz] at hprod
 simp only [Qx,Qt,Fintype.card_fin] at hprod
 have he:Real.exp (4*‖xi‖)^m=Real.exp (4*(m:ℝ)*‖xi‖):=by
  rw [← Rx]
  congr 1
  ring
 rw [he] at hprod
 nlinarith [hprod]
abbrev DN (m:ℕ) (q:Fin m->ℂ)
  (hq:∀ j,‖q j‖<=2) (s:ℝ) (hs0:0<=s) (hs:s<=1/128)
  (hmean:‖∑ j,q j‖<=(m:ℝ)*s/16)
  (hquad:(∑ j,(q j)^2).re<= -(m:ℝ)/2)
  (xi:ℂ) (hxi:‖xi‖<=s^2/128):
  ‖∏ j,(1+(((s:ℂ)*Complex.I)+xi)*q j)‖<=
   Real.exp (-(m:ℝ)*s^2/32):=by
 have htn:‖(s:ℂ)*Complex.I‖=s:=by
  simp [S0,Qe,RD,abs_of_nonneg hs0]
 have hshift:=II m q hq ((s:ℂ)*Complex.I) xi
  (by rw [htn];linarith)
 have hbase:=DL m q hq s hs0 hs hmean hquad
 have h:=hshift.trans (RU hbase (Rz _).le)
 rw [← Rv] at h
 apply h.trans
 apply Real.exp_le_exp.mpr
 have hh:=RU hxi (show 0<=4*(m:ℝ) by positivity)
 nlinarith [hh]
end Ze
namespace Zl
abbrev HX (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzunit:∀ j,‖z j‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (hwunit:∀ j,‖w j‖<=1)
  (s:ℝ) (hs0:0<=s) (hs:s<=1/128)
  (hmean:‖∑ j,w j‖<=(m:ℝ)*s/16)
  (hquad:(∑ j,(w j)^2).re<= -(m:ℝ)/2)
  (xi:ℂ) (hxi:‖xi‖<=s^2/128):
  ‖P.eval (xi+(s:ℂ)*Complex.I)‖<=2*Real.exp (-(m:ℝ)*s^2/32)∧
   ‖P.eval (xi-(s:ℂ)*Complex.I)‖<=2*Real.exp (-(m:ℝ)*s^2/32):=by
 have hsum:(∑ j,conj (w j))=conj (∑ j,w j):=by rw [map_sum]
 have hsumSq:(∑ j,(conj (w j))^2)=conj (∑ j,(w j)^2):=by
  rw [map_sum]
  apply QB rfl
  intro j hj
  simp only [map_pow]
 have hmeanP:‖∑ j,-conj (w j)‖<=(m:ℝ)*s/16:=by
  rw [QJ,norm_neg,hsum,Qb]
  exact hmean
 have hmeanM:‖∑ j,conj (w j)‖<=(m:ℝ)*s/16:=by
  rw [hsum,Qb]
  exact hmean
 have hquadM:(∑ j,(conj (w j))^2).re<= -(m:ℝ)/2:=by
  rw [hsumSq,Complex.conj_re]
  exact hquad
 have hquadP:(∑ j,(-conj (w j))^2).re<= -(m:ℝ)/2:=by
  simpa only [neg_sq] using hquadM
 have hqP (j:Fin m):‖-conj (w j)‖<=2:=by
  simp only [norm_neg,Qb]
  linarith [hwunit j]
 have hqM (j:Fin m):‖conj (w j)‖<=2:=by
  simp only [Qb]
  linarith [hwunit j]
 have hnorms:‖(s:ℂ)*Complex.I‖=s:=by
  simp [S0,Qe,RD,abs_of_nonneg hs0]
 have hs2:s^2<=1:=by nlinarith [hs0,hs]
 have hpointP:‖xi+(s:ℂ)*Complex.I‖<1:=by
  have h:=norm_add_le xi ((s:ℂ)*Complex.I)
  rw [hnorms] at h
  nlinarith [h,hxi,hs2,hs]
 have hpointM:‖xi-(s:ℂ)*Complex.I‖<1:=by
  have h:=S3 xi ((s:ℂ)*Complex.I)
  rw [hnorms] at h
  nlinarith [h,hxi,hs2,hs]
 have hprodP:=Ze.DN m
  (fun j=> -conj (w j)) hqP s hs0 hs hmeanP hquadP xi hxi
 have hprodM:=Ze.DN m
  (fun j=>conj (w j)) hqM s hs0 hs hmeanM hquadM (-xi) (by simpa using hxi)
 have heP:(∏ j,(1+(((s:ℂ)*Complex.I)+xi)*(-conj (w j))))=
   ∏ j,(1-(xi+(s:ℂ)*Complex.I)*conj (w j)):=by
  apply Qw rfl
  intro j hj
  ring
 have heM:(∏ j,(1+(((s:ℂ)*Complex.I)+ -xi)*conj (w j)))=
   ∏ j,(1-(xi-(s:ℂ)*Complex.I)*conj (w j)):=by
  apply Qw rfl
  intro j hj
  ring
 rw [heP,Qd] at hprodP
 rw [heM,Qd] at hprodM
 constructor
 ·
  exact (Z4.HT P hP m hdeg z hz
   hzunit w hw _ hpointP).trans (by nlinarith [hprodP])
 ·
  exact (Z4.HT P hP m hdeg z hz
   hzunit w hw _ hpointM).trans (by nlinarith [hprodM])
end Zl
namespace Z9
abbrev FY
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (xi:ℕ->ℂ)
  (hXi:∀ i,‖xi i‖<=(1/128:ℝ)^2/128)
  (hMean:∀ i,‖∑ j,w i j‖<=(m i:ℝ)*(1/128:ℝ)/16)
  (hQuad:∀ i,(∑ j,(w i j)^2).re<= -(m i:ℝ)/2)
  (hStat:∀ i,∑ j,(xi i-w i j)⁻¹=0)
  (hQQuad:∀ i,(∑ j,((xi i-w i j)⁻¹)^2).re<= -(m i:ℝ)/2)
  (hQSecond:Tendsto (fun i=>(∑ j,((xi i-w i j)⁻¹)^2)/(m i:ℂ)) atTop (𝓝 (-1)))
  (hFar:∀ i j,Real.exp (-((1/128:ℝ)^2/32)/2)<=‖xi i-w i j‖):False:=by
 let gamma:ℝ:=(1/128:ℝ)^2/32
 have hg:0<gamma:=by norm_num [gamma]
 have hg1:gamma<=1:=by norm_num [gamma]
 have hr:(1/2:ℝ)<=Real.exp (-gamma/2):=by
  have h:=Ru (-gamma/2)
  linarith
 have hq (i:ℕ) (j:Fin (m i)):‖(xi i-w i j)⁻¹‖<=2:=by
  have hd:0<‖xi i-w i j‖:=(Rz _).trans_le (hFar i j)
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hd).2
  have hh:=hFar i j
  change Real.exp (-gamma/2)<=‖xi i-w i j‖ at hh
  linarith
 have hD (i:ℕ):((m i:ℝ)+1)*Real.exp (-gamma*(m i:ℝ)/2)<=
   ‖(P i).derivative.eval (xi i)‖:=by
  have hp:=Qy (s:=Finset.univ)
   (f:=fun _:Fin (m i)=>Real.exp (-gamma/2))
   (g:=fun j=>‖xi i-w i j‖)
   (fun j hj=>(Rz _).le) (fun j hj=>hFar i j)
  simp only [Qx,Qt,Fintype.card_fin] at hp
  have he:Real.exp (-gamma/2)^(m i)=Real.exp (-gamma*(m i:ℝ)/2):=by
   rw [← Rx]
   congr 1
   ring
  rw [he] at hp
  rw [Z4.D8 (P i) (hP i) (m i) (hdeg i) (w i) (hw i),
   S0,Qc,Qd]
  have hh:=RU hp (Rk (m i+1):(0:ℝ)<=((m i+1:ℕ):ℝ))
  simpa only [Rj,Rl] using hh
 have hDn (i:ℕ):(P i).derivative.eval (xi i)≠0:=by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (RX (by positivity:(0:ℝ)<(m i:ℝ)+1) (Rz _)) (hD i)
 have hlim:=Zn.DJ P m hmpos hm w hw xi hDn hq hStat hQQuad hQSecond
 have hends (i:ℕ):=Zl.HX
  (P i) (hP i) (m i) (hdeg i) (z i) (hz i) (hzUnit i) (w i) (hw i) (hwUnit i)
  (1/128:ℝ) (by norm_num) (by norm_num) (hMean i) (hQuad i) (xi i) (hXi i)
 have he (i:ℕ): -gamma*(m i:ℝ)= -(m i:ℝ)*(1/128:ℝ)^2/32:=by dsimp [gamma];ring
 have hU (i:ℕ):‖(P i).eval (xi i+((1/128:ℝ):ℂ)*Complex.I)‖<=
   2*Real.exp (-gamma*(m i:ℝ)):=by rw [he];exact (hends i).1
 have hL (i:ℕ):‖(P i).eval (xi i-((1/128:ℝ):ℂ)*Complex.I)‖<=
   2*Real.exp (-gamma*(m i:ℝ)):=by rw [he];exact (hends i).2
 apply Z6.G8 m hm
  (fun i=>(P i).eval (xi i+((1/128:ℝ):ℂ)*Complex.I))
  (fun i=>(P i).eval (xi i-((1/128:ℝ):ℂ)*Complex.I))
  (fun i=>(P i).derivative.eval (xi i)) gamma hg hU hL hD
  (Complex.I*((Real.sqrt (2*Real.pi):ℝ):ℂ))
  (mul_ne_zero Complex.I_ne_zero Ze.DI)
 simpa [sub_eq_add_neg] using hlim
end Z9
namespace Zv
abbrev Dm (H H':ℂ->ℂ) (R:ℝ) (hR:0<R)
  (hderiv:∀ z∈Metric.closedBall (0:ℂ) R,HasDerivAt H (H' z) z)
  (hclose:∀ z∈Metric.closedBall (0:ℂ) R,‖H' z-1‖<=1/2)
  (hcenter:‖H 0‖<=R/2):
  ∃ z:ℂ,‖z‖<=R∧H z=0∧‖z‖<=2*‖H 0‖:=by
 let s:Set ℂ:=Metric.closedBall 0 R
 let F:ℂ->ℂ:=fun z=>z-H z
 let K:NNReal:=1/2
 have h0:(0:ℂ)∈s:=by simp [s,hR.le]
 have hd (z:ℂ) (hz:z∈s):HasDerivWithinAt F (1-H' z) s z:=
  ((hasDerivAt_id z).sub (hderiv z hz)).hasDerivWithinAt
 have hb (z:ℂ) (hz:z∈s):‖1-H' z‖₊<=K:=by
  apply NNReal.coe_le_coe.mp
  change ‖1-H' z‖<=(1/2:ℝ)
  rw [norm_sub_rev]
  exact hclose z hz
 have hlip:LipschitzOnWith K F s:=
  (convex_closedBall (0:ℂ) R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd hb
 have hsize (z:ℂ) (hz:z∈s):‖F z‖<=(1/2:ℝ)*‖z‖+‖H 0‖:=by
  have hdist:=hlip.dist_le_mul z hz 0 h0
  have hN:=norm_add_le (F z-F 0) (F 0)
  have he:(F z-F 0)+F 0=F z:=sub_add_cancel _ _
  rw [he] at hN
  have hF0:‖F 0‖=‖H 0‖:=by simp [F]
  rw [hF0] at hN
  simp only [dist_eq_norm,sub_zero] at hdist
  change ‖F z-F 0‖<=(1/2:ℝ)*‖z‖ at hdist
  linarith [hN,hdist]
 have hmaps:Set.MapsTo F s s:=by
  intro z hz
  have hn:‖z‖<=R:=by simpa [s,dist_eq_norm] using hz
  have hf:=hsize z hz
  have hbound:‖F z‖<=R:=by linarith
  simpa [s,dist_eq_norm] using hbound
 have hcontract:ContractingWith K (hmaps.restrict F s s):=by
  constructor
  ·
   norm_num [K]
  ·
   intro x y
   exact hlip x.property y.property
 obtain ⟨z,hz,hfix,htend,hrest⟩:=ContractingWith.exists_fixedPoint'
  (K:=K) (f:=F) (Metric.isClosed_closedBall).isComplete hmaps hcontract h0 (edist_ne_top _ _)
 have hzN:‖z‖<=R:=by simpa [s,dist_eq_norm] using hz
 have hfixed:F z=z:=hfix
 have hzero:H z=0:=by
  dsimp [F] at hfixed
  linear_combination-hfixed
 have hn:=hsize z hz
 rw [hfixed] at hn
 exact ⟨z,hzN,hzero,by linarith⟩
def Jd (m:ℕ) (w:Fin m->ℂ) (z:ℂ):ℂ:=
 (∑ j,(z-w j)⁻¹)/(m:ℂ)
def Je (m:ℕ) (w:Fin m->ℂ) (z:ℂ):ℂ:=
 -(∑ j,((z-w j)⁻¹)^2)/(m:ℂ)
abbrev Js (w z:ℂ) (hw:3/4<=‖w‖) (hz:‖z‖<=1/4):
  ‖(z-w)⁻¹‖<=2:=by
 have h:=norm_sub_norm_le w z
 rw [norm_sub_rev] at h
 have hd:1/2<=‖z-w‖:=by linarith
 have hp:0<‖z-w‖:=by linarith
 rw [norm_inv]
 apply (inv_le_iff_one_le_mul₀ hp).2
 linarith
abbrev Jx (w z:ℂ) (hw:3/4<=‖w‖) (hz:‖z‖<=1/4):
  ‖((z-w)⁻¹)^2-(((0:ℂ)-w)⁻¹)^2‖<=16*‖z‖:=by
 have hq:=Js w z hw hz
 have hq0:=Js w 0 hw (by norm_num)
 have h:=norm_sub_norm_le w z
 rw [norm_sub_rev] at h
 have hd:z-w≠0:=norm_pos_iff.mp (by linarith:0<‖z-w‖)
 have hw0:(0:ℂ)-w≠0:=by simp only [zero_sub,neg_ne_zero];exact norm_pos_iff.mp (by linarith:0<‖w‖)
 have he:(z-w)⁻¹-((0:ℂ)-w)⁻¹=
   -z*(z-w)⁻¹*((0:ℂ)-w)⁻¹:=by
  field_simp [hd,hw0]
  <;>ring
 have hdiff:‖(z-w)⁻¹-((0:ℂ)-w)⁻¹‖<=4*‖z‖:=by
  rw [he,S0,S0,norm_neg]
  have hh:=mul_le_mul (RU hq (S1 z)) hq0
   (S1 _) (show 0<=‖z‖*2 by positivity)
  nlinarith [hh]
 have hs:‖(z-w)⁻¹+((0:ℂ)-w)⁻¹‖<=4:=
  (norm_add_le _ _).trans (by linarith)
 have he2:((z-w)⁻¹)^2-(((0:ℂ)-w)⁻¹)^2=
   ((z-w)⁻¹-((0:ℂ)-w)⁻¹)*((z-w)⁻¹+((0:ℂ)-w)⁻¹):=by ring
 rw [he2,S0]
 have hh:=mul_le_mul hdiff hs (S1 _) (show 0<=4*‖z‖ by positivity)
 nlinarith [hh]
abbrev Jg (m:ℕ) (w:Fin m->ℂ) (z:ℂ)
  (hne:∀ j,z-w j≠0):
  HasDerivAt (Jd m w) (Je m w z) z:=by
 have h:=(HasDerivAt.fun_sum (u:=Finset.univ)
  (fun j hj=>((hasDerivAt_id z).sub_const (w j)).inv (hne j))).div_const (m:ℂ)
 unfold Jd Je
 convert! h using 1<;>
  simp only [Pi.inv_apply,Pi.sub_apply,Pi.add_apply,id_eq,one_div,neg_div,
   inv_pow,QJ]
abbrev Jf (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,3/4<=‖w j‖) (z:ℂ) (hz:‖z‖<=1/4):
  ‖Je m w z-Je m w 0‖<=16*‖z‖:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have he:Je m w z-Je m w 0=
   -(∑ j,(((z-w j)⁻¹)^2-(((0:ℂ)-w j)⁻¹)^2))/(m:ℂ):=by
  unfold Je
  rw [QM]
  ring
 rw [he,RZ,norm_neg,Qc]
 apply (div_le_iff₀ hp).2
 have h:=(norm_sum_le Finset.univ
  (fun j=>(((z-w j)⁻¹)^2-(((0:ℂ)-w j)⁻¹)^2))).trans
   (QG (s:=Finset.univ) (fun j hj=>Jx (w j) z (hw j) hz))
 simpa [mul_comm,mul_left_comm,mul_assoc] using h
abbrev Dk (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,3/4<=‖w j‖)
  (h0:‖Jd m w 0‖<=1/256)
  (hd0:‖Je m w 0-1‖<=1/8):
  ∃ z:ℂ,‖z‖<=1/128∧Jd m w z=0∧
   ‖z‖<=2*‖Jd m w 0‖:=by
 apply Dm (Jd m w) (Je m w)
  (1/128:ℝ) (by norm_num)
 ·
  intro z hz
  apply Jg
  intro j
  have hzN:‖z‖<=1/128:=by simpa [dist_eq_norm] using hz
  have h:=norm_sub_norm_le (w j) z
  rw [norm_sub_rev] at h
  exact norm_pos_iff.mp (by linarith [hw j]:0<‖z-w j‖)
 ·
  intro z hz
  have hzN:‖z‖<=1/128:=by simpa [dist_eq_norm] using hz
  have hv:=Jf m hm w hw z (by linarith)
  have htri:=norm_add_le (Je m w z-Je m w 0)
   (Je m w 0-1)
  have he:(Je m w z-Je m w 0)+
    (Je m w 0-1)=Je m w z-1:=by ring
  rw [he] at htri
  linarith [htri,hv,hd0]
 ·
  norm_num at*
  linarith
end Zv
namespace Zc
abbrev Ev (z:ℂ) (hl:1/2<=‖z‖) (hu:‖z‖<=1):
  ‖z⁻¹-conj z‖<=2*(1-‖z‖^2):=by
 have hp:0<‖z‖:=by linarith
 have hz:z≠0:=norm_pos_iff.mp hp
 have hD:0<=1-‖z‖^2:=by nlinarith [S1 z]
 have he:z⁻¹-conj z=((1-‖z‖^2:ℝ):ℂ)/z:=by
  apply (eq_div_iff hz).2
  simp only [sub_mul,inv_mul_cancel₀ hz,Complex.conj_mul',Qj,
   Qg]
  push_cast
  rfl
 rw [he,RZ,Qe,RD,abs_of_nonneg hD]
 apply (div_le_iff₀ hp).2
 nlinarith [RW hD (show 0<=2*‖z‖-1 by linarith)]
abbrev Ex (z:ℂ) (hl:1/2<=‖z‖) (hu:‖z‖<=1):
  ‖(z^2)⁻¹-conj (z^2)‖<=6*(1-‖z‖^2):=by
 have hp:0<‖z‖:=by linarith
 have hD:0<=1-‖z‖^2:=by nlinarith [S1 z]
 have hinv:‖z⁻¹‖<=2:=by
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hp).2
  linarith
 have hsum:‖z⁻¹+conj z‖<=3:=by
  have h:=norm_add_le (z⁻¹) (conj z)
  rw [Qb] at h
  linarith
 have he:(z^2)⁻¹-conj (z^2)=(z⁻¹-conj z)*(z⁻¹+conj z):=by
  rw [← inv_pow,map_pow]
  ring
 rw [he,S0]
 have h:=mul_le_mul (Ev z hl hu) hsum
  (S1 _) (show 0<=2*(1-‖z‖^2) by positivity)
 nlinarith [h]
abbrev Ly (n:ℕ) (z:Fin n->ℂ)
  (hl:∀ i,1/2<=‖z i‖) (hu:∀ i,‖z i‖<=1):
  ‖(∑ i,(z i)⁻¹)-conj (∑ i,z i)‖<=
   2*(∑ i,(1-‖z i‖^2)):=by
 rw [map_sum,← QM]
 calc
  _<=∑ i,‖(z i)⁻¹-conj (z i)‖:=norm_sum_le _ _
  _<=∑ i,2*(1-‖z i‖^2):=by
   apply QG
   intro i _
   exact Ev (z i) (hl i) (hu i)
  _=_:=(Qv ..).symm
abbrev Lz (n:ℕ) (z:Fin n->ℂ)
  (hl:∀ i,1/2<=‖z i‖) (hu:∀ i,‖z i‖<=1):
  ‖(∑ i,((z i)^2)⁻¹)-conj (∑ i,(z i)^2)‖<=
   6*(∑ i,(1-‖z i‖^2)):=by
 rw [map_sum,← QM]
 calc
  _<=∑ i,‖((z i)^2)⁻¹-conj ((z i)^2)‖:=norm_sum_le _ _
  _<=∑ i,6*(1-‖z i‖^2):=by
   apply QG
   intro i _
   exact Ex (z i) (hl i) (hu i)
  _=_:=(Qv ..).symm
end Zc
namespace Zm
def Fm (m:ℕ) (w:Fin m->ℂ):ℂ:=(∑ j,w j)/(m:ℂ)
def Kt (m:ℕ) (w:Fin m->ℂ):ℂ:=(∑ j,(w j)^2)/(m:ℂ)
def CC (m:ℕ) (w:Fin m->ℂ):ℝ:=
 (∑ j,(1-‖w j‖^2))/(m:ℝ)
abbrev AV (w:ℂ) (u:ℝ) (hu:0<=u) (hw:w.re<=u):
  |w.re| <=2*u-w.re:=by
 exact abs_le.2 ⟨by linarith,by linarith⟩
abbrev GG (w:ℂ) (hw:‖w‖<=1):
  ‖w^2+1‖<=1-‖w‖^2+2* |w.re| :=by
 have hD:0<=1-‖w‖^2:=by nlinarith [S1 w]
 have he:w^2+1=((1-‖w‖^2:ℝ):ℂ)+((2*w.re:ℝ):ℂ)*w:=by
  rw [Qq,Q9]
  apply Q4<;>simp [pow_two,Q7,Q6]<;>ring
 rw [he]
 calc
  _<=‖((1-‖w‖^2:ℝ):ℂ)‖+‖((2*w.re:ℝ):ℂ)*w‖:=norm_add_le _ _
  _=1-‖w‖^2+2* |w.re| *‖w‖:=by
   rw [S0,Qe,RD,abs_of_nonneg hD,
    Qe,RD,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  _<=_:=by nlinarith [abs_nonneg w.re]
abbrev GC (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,‖w j‖<=1) (u:ℝ) (hu:0<=u) (hre:∀ j,(w j).re<=u):
  ‖Kt m w+1‖<=CC m w+4*u+2*‖Fm m w‖:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hmc:(m:ℂ)≠0:=by exact_mod_cast (Ro hm)
 have he:Kt m w+1=(∑ j,((w j)^2+1))/(m:ℂ):=by
  simp only [Kt,QA,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_one,add_div,div_self hmc]
 have hb:‖∑ j,((w j)^2+1)‖<=
   (∑ j,(1-‖w j‖^2))+4*(m:ℝ)*u-2*(∑ j,(w j).re):=by
  calc
   _<=∑ j,‖(w j)^2+1‖:=norm_sum_le _ _
   _<=∑ j,((1-‖w j‖^2)+4*u-2*(w j).re):=by
    apply QG
    intro j hj
    have h:=AV (w j) u hu (hre j)
    have hh:=GG (w j) (hw j)
    linarith
   _=_:=by simp only [QA,QM,
     ← Qv,QC,Qt,Fintype.card_fin,
     nsmul_eq_mul];ring
 rw [he,RZ,Qc]
 have h:=(div_le_div_of_nonneg_right hb hp.le)
 have hmean:(Fm m w).re=(∑ j,(w j).re)/(m:ℝ):=by
  simp [Fm,Q3,Qo]
 have hRe: -(Fm m w).re<=‖Fm m w‖:=by
  have hh:=Q0 (Fm m w)
  linarith [neg_abs_le (Fm m w).re]
 have heq:((∑ j,(1-‖w j‖^2))+4*(m:ℝ)*u-
   2*(∑ j,(w j).re))/(m:ℝ)=CC m w+4*u-2*(Fm m w).re:=by
  rw [hmean]
  dsimp [CC]
  field_simp [RY hp]
  <;>ring
 rw [heq] at h
 linarith
abbrev CE (m:ℕ) (w:Fin m->ℂ) (hw:∀ j,‖w j‖<=1):
  0<=CC m w:=by
 unfold CC
 apply div_nonneg
 ·
  apply QK
  intro j hj
  nlinarith [S1 (w j),hw j]
 ·
  exact Rk _
abbrev CD (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (L:ℝ) (hL:0<=L) (hw:∀ j,L<=‖w j‖):
  CC m w<=1-L^2:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 unfold CC
 apply (div_le_iff₀ hp).2
 have h:=QG (s:=Finset.univ) (fun j hj=>
  show 1-‖w j‖^2<=1-L^2 by nlinarith [hw j])
 simpa [mul_comm,mul_sub] using h
abbrev GP (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hl:∀ j,1/2<=‖w j‖) (hu:∀ j,‖w j‖<=1):
  ‖(∑ j,(w j)⁻¹)/(m:ℂ)-conj (Fm m w)‖<=2*CC m w:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have he:(∑ j,(w j)⁻¹)/(m:ℂ)-conj (Fm m w)=
   ((∑ j,(w j)⁻¹)-conj (∑ j,w j))/(m:ℂ):=by
  simp [Fm,map_div,sub_div]
 rw [he,RZ,Qc]
 apply (div_le_iff₀ hp).2
 have h:=Zc.Ly m w hl hu
 dsimp [CC]
 convert! h using 1<;>field_simp [RY hp]
abbrev GQ (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hl:∀ j,1/2<=‖w j‖) (hu:∀ j,‖w j‖<=1):
  ‖(∑ j,((w j)^2)⁻¹)/(m:ℂ)-conj (Kt m w)‖<=6*CC m w:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have he:(∑ j,((w j)^2)⁻¹)/(m:ℂ)-conj (Kt m w)=
   ((∑ j,((w j)^2)⁻¹)-conj (∑ j,(w j)^2))/(m:ℂ):=by
  simp [Kt,map_div,sub_div]
 rw [he,RZ,Qc]
 apply (div_le_iff₀ hp).2
 have h:=Zc.Lz m w hl hu
 dsimp [CC]
 convert! h using 1<;>field_simp [RY hp]
abbrev Jq (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hl:∀ j,1/2<=‖w j‖) (hu:∀ j,‖w j‖<=1):
  ‖Zv.Jd m w 0‖<=‖Fm m w‖+2*CC m w:=by
 have he:‖Zv.Jd m w 0‖=‖(∑ j,(w j)⁻¹)/(m:ℂ)‖:=by
  simp [Zv.Jd,QJ,neg_div]
 rw [he]
 calc
  _<=‖(∑ j,(w j)⁻¹)/(m:ℂ)-conj (Fm m w)‖+‖conj (Fm m w)‖:=by
   have h:=norm_add_le (((∑ j,(w j)⁻¹)/(m:ℂ))-conj (Fm m w)) (conj (Fm m w))
   simpa using h
  _<=2*CC m w+‖Fm m w‖:=by
   rw [Qb]
   linarith [GP m hm w hl hu]
  _=_:=by ring
abbrev Jl (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hl:∀ j,1/2<=‖w j‖) (hw:∀ j,‖w j‖<=1)
  (u:ℝ) (hu:0<=u) (hre:∀ j,(w j).re<=u):
  ‖Zv.Je m w 0-1‖<=
   7*CC m w+4*u+2*‖Fm m w‖:=by
 have heq:Zv.Je m w 0-1=
   -((∑ j,((w j)^2)⁻¹)/(m:ℂ)+1):=by
  simp only [Zv.Je,zero_sub,inv_neg,neg_sq,
   inv_pow]
  ring
 have he:‖Zv.Je m w 0-1‖=
   ‖(∑ j,((w j)^2)⁻¹)/(m:ℂ)+1‖:=by rw [heq,norm_neg]
 rw [he]
 have h1:=GQ m hm w hl hw
 have h2:=GC m hm w hw u hu hre
 have h:=norm_add_le (((∑ j,((w j)^2)⁻¹)/(m:ℂ))-conj (Kt m w))
  (conj (Kt m w+1))
 have he2:(((∑ j,((w j)^2)⁻¹)/(m:ℂ))-conj (Kt m w))+
   conj (Kt m w+1)=(∑ j,((w j)^2)⁻¹)/(m:ℂ)+1:=by
  simp only [map_add,map_one]
  ring
 rw [he2,Qb] at h
 linarith
abbrev Kp
  (m:ℕ->ℕ) (hm:∀ i,0<m i) (w:∀ i,Fin (m i)->ℂ)
  (hl:∀ i j,3/4<=‖w i j‖) (hw:∀ i j,‖w i j‖<=1)
  (u:ℕ->ℝ) (hu:∀ i,0<=u i) (hre:∀ i j,(w i j).re<=u i)
  (hD:Tendsto (fun i=>CC (m i) (w i)) atTop (𝓝 0))
  (hU:Tendsto u atTop (𝓝 0))
  (hM:Tendsto (fun i=>Fm (m i) (w i)) atTop (𝓝 0)):
  ∃ xi:ℕ->ℂ,Tendsto xi atTop (𝓝 0)∧
   (∀ᶠ i in atTop,Zv.Jd (m i) (w i) (xi i)=0)∧
   Tendsto (fun i=>(∑ j,((xi i-w i j)⁻¹)^2)/(m i:ℂ)) atTop (𝓝 (-1)):=by
 have hlh:∀ i j,1/2<=‖w i j‖:=fun i j=>by linarith [hl i j]
 have hMn:Tendsto (fun i=>‖Fm (m i) (w i)‖) atTop (𝓝 0):=by simpa using hM.norm
 have hb0:Tendsto (fun i=>‖Fm (m i) (w i)‖+2*CC (m i) (w i)) atTop (𝓝 0):=by
  simpa using hMn.add ((S7 (x:=(2:ℝ))).mul hD)
 have hH0:Tendsto (fun i=>Zv.Jd (m i) (w i) 0) atTop (𝓝 0):=
  squeeze_zero_norm' (Eventually.of_forall (fun i=>
   Jq (m i) (hm i) (w i) (hlh i) (hw i))) hb0
 have hH0n:Tendsto (fun i=>‖Zv.Jd (m i) (w i) 0‖) atTop (𝓝 0):=by
  simpa using hH0.norm
 have hb1:Tendsto (fun i=>7*CC (m i) (w i)+4*u i+
   2*‖Fm (m i) (w i)‖) atTop (𝓝 0):=by
  simpa using (((S7 (x:=(7:ℝ))).mul hD).add
   ((S7 (x:=(4:ℝ))).mul hU)).add
   ((S7 (x:=(2:ℝ))).mul hMn)
 have hHd:Tendsto (fun i=>Zv.Je (m i) (w i) 0-1)
   atTop (𝓝 0):=
  squeeze_zero_norm' (Eventually.of_forall (fun i=>
   Jl (m i) (hm i) (w i) (hlh i) (hw i)
    (u i) (hu i) (hre i))) hb1
 have hHdn:Tendsto (fun i=>‖Zv.Je (m i) (w i) 0-1‖)
   atTop (𝓝 0):=by simpa using hHd.norm
 let good (i:ℕ):Prop:=‖Zv.Jd (m i) (w i) 0‖<=1/256∧
  ‖Zv.Je (m i) (w i) 0-1‖<=1/8
 have heg:∀ᶠ i in atTop,good i:=by
  have h1:=hH0n.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/256))
  have h2:=hHdn.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/8))
  filter_upwards [h1,h2] with i h1 h2
  exact ⟨h1.le,h2.le⟩
 have hex:∀ i,∃ x:ℂ,‖x‖<=2*‖Zv.Jd (m i) (w i) 0‖∧
   (good i->Zv.Jd (m i) (w i) x=0):=by
  intro i
  by_cases hg:good i
  ·
   obtain ⟨x,hx,hs,hb⟩:=Zv.Dk
    (m i) (hm i) (w i) (hl i) hg.1 hg.2
   exact ⟨x,hb,fun _=>hs⟩
  ·
   exact ⟨0,by simp,fun h=>False.elim (hg h)⟩
 choose xi hxi hstat using hex
 have hxin:Tendsto (fun i=>‖xi i‖) atTop (𝓝 0):=
  squeeze_zero (fun i=>S1 _) hxi (by simpa using (S7 (x:=(2:ℝ))).mul hH0n)
 have hx:Tendsto xi atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr hxin
 have hstatE:∀ᶠ i in atTop,Zv.Jd (m i) (w i) (xi i)=0:=by
  filter_upwards [heg] with i hi
  exact hstat i hi
 have hsmall:∀ᶠ i in atTop,‖xi i‖<=1/4:=by
  filter_upwards [hxin.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4))] with i hi
  exact hi.le
 have hvb:∀ᶠ i in atTop,
   ‖Zv.Je (m i) (w i) (xi i)-
    Zv.Je (m i) (w i) 0‖<=16*‖xi i‖:=by
  filter_upwards [hsmall] with i hi
  exact Zv.Jf (m i) (hm i) (w i) (hl i) (xi i) hi
 have hv:Tendsto (fun i=>Zv.Je (m i) (w i) (xi i)-
   Zv.Je (m i) (w i) 0) atTop (𝓝 0):=
  squeeze_zero_norm' hvb (by simpa using (S7 (x:=(16:ℝ))).mul hxin)
 have hdAt:Tendsto (fun i=>Zv.Je (m i) (w i) (xi i))
   atTop (𝓝 1):=by
  have h:=(hv.add hHd).add_const (1:ℂ)
  simpa only [sub_add_sub_cancel,sub_add_cancel,zero_add] using h
 refine ⟨xi,hx,hstatE,?_⟩
 have hn:=hdAt.neg
 convert! hn using 1
 funext i
 unfold Zv.Je
 ring
abbrev Gb
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (L u:ℕ->ℝ) (hLlo:∀ i,3/4<=L i) (hu:∀ i,0<=u i)
  (hNorm:∀ i j,L i<=‖w i j‖) (hRe:∀ i j,(w i j).re<=u i)
  (hL:Tendsto L atTop (𝓝 1)) (hU:Tendsto u atTop (𝓝 0))
  (hM:Tendsto (fun i=>Fm (m i) (w i)) atTop (𝓝 0)):False:=by
 have hlow:∀ i j,3/4<=‖w i j‖:=fun i j=>(hLlo i).trans (hNorm i j)
 have hD:Tendsto (fun i=>CC (m i) (w i)) atTop (𝓝 0):=by
  have hh:Tendsto (fun i=>1-(L i)^2) atTop (𝓝 0):=by
   simpa using (S7 (x:=(1:ℝ))).sub (hL.pow 2)
  exact squeeze_zero (fun i=>CE (m i) (w i) (hwUnit i))
   (fun i=>CD (m i) (hmpos i) (w i) (L i) (by linarith [hLlo i]) (hNorm i)) hh
 have hMn:Tendsto (fun i=>‖Fm (m i) (w i)‖) atTop (𝓝 0):=by simpa using hM.norm
 have hSb:Tendsto (fun i=>CC (m i) (w i)+4*u i+
   2*‖Fm (m i) (w i)‖) atTop (𝓝 0):=by
  simpa using (hD.add ((S7 (x:=(4:ℝ))).mul hU)).add
   ((S7 (x:=(2:ℝ))).mul hMn)
 have hS:Tendsto (fun i=>Kt (m i) (w i)+1) atTop (𝓝 0):=
  squeeze_zero_norm' (Eventually.of_forall (fun i=>
   GC (m i) (hmpos i) (w i) (hwUnit i) (u i) (hu i) (hRe i))) hSb
 have hSn:Tendsto (fun i=>‖Kt (m i) (w i)+1‖) atTop (𝓝 0):=by simpa using hS.norm
 obtain ⟨xi,hxi,hstat,hQ⟩:=Kp
  m hmpos w hlow hwUnit u hu hRe hD hU hM
 have hxin:Tendsto (fun i=>‖xi i‖) atTop (𝓝 0):=by simpa using hxi.norm
 let Q (i:ℕ):ℂ:=(∑ j,((xi i-w i j)⁻¹)^2)/(m i:ℂ)
 have hQn:Tendsto (fun i=>‖Q i+1‖) atTop (𝓝 0):=by
  have hh:=hQ.add_const (1:ℂ)
  have hh0:Tendsto (fun i=>Q i+1) atTop (𝓝 0):=by simpa [Q] using hh
  simpa using hh0.norm
 let gamma:ℝ:=(1/128:ℝ)^2/32
 have hg:0<gamma:=by norm_num [gamma]
 have hExp:Real.exp (-gamma/2)<1:=Real.exp_lt_one_iff.mpr (by linarith)
 have hGap:Tendsto (fun i=>L i-‖xi i‖) atTop (𝓝 1):=by simpa using hL.sub hxin
 let good (i:ℕ):Prop:=
  ‖xi i‖<=(1/128:ℝ)^2/128∧
  ‖Fm (m i) (w i)‖<=(1/128:ℝ)/16∧
  ‖Kt (m i) (w i)+1‖<=1/2∧
  Zv.Jd (m i) (w i) (xi i)=0∧
  ‖Q i+1‖<=1/2∧
  Real.exp (-gamma/2)<=L i-‖xi i‖
 have he:∀ᶠ i in atTop,good i:=by
  have h1:=hxin.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<(1/128:ℝ)^2/128))
  have h2:=hMn.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<(1/128:ℝ)/16))
  have h3:=hSn.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))
  have h5:=hQn.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))
  have h6:=hGap.eventually (lt_mem_nhds hExp)
  filter_upwards [h1,h2,h3,hstat,h5,h6] with i h1 h2 h3 h4 h5 h6
  exact ⟨h1.le,h2.le,h3.le,h4,h5.le,h6.le⟩
 obtain ⟨N,hN⟩:=eventually_atTop.1 he
 have hc (i:ℕ):good (i+N):=hN (i+N) (by omega)
 refine Z9.FY
  (fun i=>P (i+N)) (fun i=>hP _) (fun i=>m (i+N)) (fun i=>hmpos _)
  (hm.comp (tendsto_add_atTop_nat N)) (fun i=>hdeg _)
  (fun i=>z (i+N)) (fun i=>hz _) (fun i j=>hzUnit _ j)
  (fun i=>w (i+N)) (fun i=>hw _) (fun i j=>hwUnit _ j)
  (fun i=>xi (i+N)) (fun i=>(hc i).1) ?_ ?_ ?_ ?_ ?_ ?_
 ·
  intro i
  have hp:(0:ℝ)<m (i+N):=by exact_mod_cast hmpos (i+N)
  have hh:‖∑ j,w (i+N) j‖/(m (i+N):ℝ)<=(1/128:ℝ)/16:=by
   simpa only [Fm,RZ,Qc] using (hc i).2.1
  have hv:=(div_le_iff₀ hp).mp hh
  nlinarith [hv]
 ·
  intro i
  have hp:(0:ℝ)<m (i+N):=by exact_mod_cast hmpos (i+N)
  have hh:=(Qn (Kt (m (i+N)) (w (i+N))+1)).trans (hc i).2.2.1
  simp only [Q2,Qm,Kt,Q3] at hh
  have hdiv:((∑ j,(w (i+N) j)^2).re)/(m (i+N):ℝ)<= -(1/2:ℝ):=by linarith
  have hv:=(div_le_iff₀ hp).mp hdiv
  nlinarith [hv]
 ·
  intro i
  have hmc:(m (i+N):ℂ)≠0:=by exact_mod_cast Ro (hmpos (i+N))
  have hh:=(hc i).2.2.2.1
  simpa [Zv.Jd,div_eq_zero_iff,hmc] using hh
 ·
  intro i
  have hp:(0:ℝ)<m (i+N):=by exact_mod_cast hmpos (i+N)
  have hh:=(Qn (Q (i+N)+1)).trans (hc i).2.2.2.2.1
  simp only [Q2,Qm,Q,Q3] at hh
  have hdiv:((∑ j,((xi (i+N)-w (i+N) j)⁻¹)^2).re)/
    (m (i+N):ℝ)<= -(1/2:ℝ):=by linarith
  have hv:=(div_le_iff₀ hp).mp hdiv
  nlinarith [hv]
 ·
  exact hQ.comp (tendsto_add_atTop_nat N)
 ·
  intro i j
  have hh:=(hc i).2.2.2.2.2
  have ht:=norm_sub_norm_le (w (i+N) j) (xi (i+N))
  rw [norm_sub_rev] at ht
  change Real.exp (-gamma/2)<=‖xi (i+N)-w (i+N) j‖
  linarith [hNorm (i+N) j]
abbrev Jm (w a:ℂ) (hw:3/4<=‖w‖) (ha:‖a‖<=1/4):
  ‖(a-w)⁻¹-((0:ℂ)-w)⁻¹‖<=4*‖a‖:=by
 have hq:=Zv.Js w a hw ha
 have hq0:=Zv.Js w 0 hw (by norm_num)
 have ht:=norm_sub_norm_le w a
 rw [norm_sub_rev] at ht
 have hd:a-w≠0:=norm_pos_iff.mp (by linarith:0<‖a-w‖)
 have hw0:(0:ℂ)-w≠0:=by
  simp only [zero_sub,neg_ne_zero]
  exact norm_pos_iff.mp (by linarith:0<‖w‖)
 have he:(a-w)⁻¹-((0:ℂ)-w)⁻¹=
   -a*(a-w)⁻¹*((0:ℂ)-w)⁻¹:=by
  field_simp [hd,hw0]
  <;>ring
 rw [he,S0,S0,norm_neg]
 have hh:=mul_le_mul (RU hq (S1 a)) hq0
  (S1 _) (show 0<=‖a‖*2 by positivity)
 nlinarith [hh]
abbrev Jo (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hw:∀ j,3/4<=‖w j‖) (a:ℂ) (ha:‖a‖<=1/4):
  ‖Zv.Jd m w a-Zv.Jd m w 0‖<=
   4*‖a‖:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 unfold Zv.Jd
 rw [← sub_div,← QM,RZ,Qc]
 apply (div_le_iff₀ hp).2
 have h:=(norm_sum_le Finset.univ
   (fun j=>(a-w j)⁻¹-((0:ℂ)-w j)⁻¹)).trans
  (QG (s:=Finset.univ)
   (fun j hj=>Jm (w j) a (hw j) ha))
 simpa [mul_comm,mul_left_comm,mul_assoc] using h
abbrev Jr (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (hl:∀ j,1/2<=‖w j‖) (hw:∀ j,‖w j‖<=1):
  ‖Zv.Jd m w 0+conj (Fm m w)‖<=2*CC m w:=by
 have he:Zv.Jd m w 0+conj (Fm m w)=
   -((∑ j,(w j)⁻¹)/(m:ℂ)-conj (Fm m w)):=by
  simp only [Zv.Jd,zero_sub,inv_neg,
   QJ]
  ring
 rw [he,norm_neg]
 exact GP m hm w hl hw
abbrev Jp
  (m:ℕ->ℕ) (hm:∀ i,0<m i) (w:∀ i,Fin (m i)->ℂ)
  (hl:∀ i j,3/4<=‖w i j‖) (hw:∀ i j,‖w i j‖<=1)
  (a:ℕ->ℂ) (haSmall:∀ i,‖a i‖<=1/4)
  (ha:Tendsto a atTop (𝓝 0))
  (hD:Tendsto (fun i=>CC (m i) (w i)) atTop (𝓝 0))
  (M:ℂ) (hM:Tendsto (fun i=>Fm (m i) (w i)) atTop (𝓝 M)):
  Tendsto (fun i=>Zv.Jd (m i) (w i) (a i))
   atTop (𝓝 (-conj M)):=by
 have hconj:Tendsto (fun i=>conj (Fm (m i) (w i))) atTop (𝓝 (conj M)):=
  ((show Continuous (conj:ℂ->ℂ) by fun_prop).tendsto M).comp hM
 have he0:Tendsto (fun i=>Zv.Jd (m i) (w i) 0+
   conj (Fm (m i) (w i))) atTop (𝓝 0):=
  squeeze_zero_norm' (Eventually.of_forall (fun i=>
   Jr (m i) (hm i) (w i)
    (fun j=>by linarith [hl i j]) (hw i)))
   (by simpa using (S7 (x:=(2:ℝ))).mul hD)
 have h0:Tendsto (fun i=>Zv.Jd (m i) (w i) 0)
   atTop (𝓝 (-conj M)):=by
  simpa using he0.sub hconj
 have hen:Tendsto (fun i=>‖a i‖) atTop (𝓝 0):=by simpa using ha.norm
 have he1:Tendsto (fun i=>Zv.Jd (m i) (w i) (a i)-
   Zv.Jd (m i) (w i) 0) atTop (𝓝 0):=
  squeeze_zero_norm' (Eventually.of_forall (fun i=>
   Jo (m i) (hm i) (w i) (hl i) (a i) (haSmall i)))
   (by simpa using (S7 (x:=(4:ℝ))).mul hen)
 simpa using he1.add h0
abbrev CU (M:ℂ) (hM:M≠0):
  ‖M/(‖M‖:ℂ)‖=1∧(M/(‖M‖:ℂ))*conj M=(‖M‖:ℂ):=by
 have hp:0<‖M‖:=norm_pos_iff.mpr hM
 have hmc:(‖M‖:ℂ)≠0:=by exact_mod_cast RY hp
 constructor
 ·
  simp [RZ,Qe,RD,abs_of_pos hp,RY hp]
 ·
  calc
   _=(M*conj M)/(‖M‖:ℂ):=by ring
   _=((‖M‖:ℂ)^2)/(‖M‖:ℂ):=by
    rw [Complex.mul_conj,Qa]
    norm_cast
   _=_:=by field_simp [hmc]
end Zm
namespace Zd
abbrev EY (m:ℕ) (U L D:ℂ) (gamma:ℝ)
  (hU:‖U‖<=2*Real.exp (-gamma*(m:ℝ)))
  (hL:‖L‖<=2*Real.exp (-gamma*(m:ℝ)))
  (hD:((m:ℝ)+1)*Real.exp (-gamma*(m:ℝ)/2)<=‖D‖):
  ‖((m:ℝ):ℂ)*(U-L)/D‖<=
   4*Real.exp (-gamma*(m:ℝ)/2):=by
 let E:ℝ:=Real.exp (-gamma*(m:ℝ)/2)
 have hE:0<E:=Rz _
 have hExp:Real.exp (-gamma*(m:ℝ))=E^2:=by
  dsimp [E]
  rw [pow_two,← Rv]
  congr 1
  ring
 rw [hExp] at hU hL
 have hdp:0<‖D‖:=lt_of_lt_of_le
  (RX (show 0<(m:ℝ)+1 by positivity) hE) hD
 have hroot:(m:ℝ)<=(m:ℝ)+1:=by linarith
 have hdiff:‖U-L‖<=4*E^2:=(S3 U L).trans (by linarith)
 have hnum:(m:ℝ)*‖U-L‖<=4*E*‖D‖:=by
  calc
   _<=(m:ℝ)*(4*E^2):=
    RU hdiff (Rk m:(0:ℝ)<=m)
   _<=((m:ℝ)+1)*(4*E^2):=RV hroot (by positivity)
   _<=_:=by
    have hh:=RU hD (show 0<=4*E by positivity)
    change ((m:ℝ)+1)*(4*E^2)<=4*E*‖D‖
    nlinarith [hh]
 rw [RZ,S0,Qe,RD,
  abs_of_nonneg (Rk m:(0:ℝ)<=m)]
 exact (div_le_iff₀ hdp).2 hnum
abbrev EZ (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (U L D:ℕ->ℂ) (gamma:ℝ) (hg:0<gamma)
  (hU:∀ i,‖U i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hL:∀ i,‖L i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hD:∀ i,((m i:ℝ)+1)*Real.exp (-gamma*(m i:ℝ)/2)<=‖D i‖):
  Tendsto (fun i=>((m i:ℝ):ℂ)*(U i-L i)/D i) atTop (𝓝 0):=by
 have hs:Tendsto (fun i=>(gamma/2)*(m i:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop (by linarith) hm
 have he:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
 have heq:(fun i=>Real.exp (-((gamma/2)*(m i:ℝ))))=
   (fun i=>Real.exp (-gamma*(m i:ℝ)/2)):=by
  funext i
  congr 1
  ring
 change Tendsto (fun i=>Real.exp (-((gamma/2)*(m i:ℝ)))) atTop (𝓝 0) at he
 rw [heq] at he
 have hbound:=(S7 (x:=(4:ℝ))).mul he
 have hz:Tendsto (fun i=>4*Real.exp (-gamma*(m i:ℝ)/2)) atTop (𝓝 0):=by simpa using hbound
 exact squeeze_zero_norm' (Eventually.of_forall (fun i=>EY (m i)
  (U i) (L i) (D i) gamma (hU i) (hL i) (hD i))) hz
abbrev G6 (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (U L D:ℕ->ℂ) (gamma:ℝ) (hg:0<gamma)
  (hU:∀ i,‖U i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hL:∀ i,‖L i‖<=2*Real.exp (-gamma*(m i:ℝ)))
  (hD:∀ i,((m i:ℝ)+1)*Real.exp (-gamma*(m i:ℝ)/2)<=‖D i‖)
  (G:ℂ) (hG:G≠0)
  (hlim:Tendsto (fun i=>((m i:ℝ):ℂ)*(U i-L i)/D i) atTop (𝓝 G)):False:=by
 exact hG (tendsto_nhds_unique hlim (EZ m hm U L D gamma hg hU hL hD))
end Zd
namespace Zn
abbrev G2
  (P:ℕ->Polynomial ℂ) (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a:ℕ->ℂ) (e:ℂ) (heNorm:‖e‖=1)
  (hRoot:∀ i,(P i).eval (a i)=0)
  (hD:∀ i,(P i).derivative.eval (a i)≠0)
  (hq:∀ i j,‖e/(a i-w i j)‖<=2)
  (gamma:ℝ) (hg0:0<gamma) (hg2:gamma<=2)
  (hsum:∀ i,(∑ j,e/(a i-w i j)).re<= -(m i:ℝ)*gamma)
  (Q:ℂ) (hQ:Q.re<0)
  (hmean:Tendsto (fun i=>(∑ j,e/(a i-w i j))/(m i:ℂ)) atTop (𝓝 Q))
  (eta:ℝ) (heta:0<eta)
  (hUpper:∀ i,‖(P i).eval (a i+((gamma/8:ℝ):ℂ)*e)‖<=
   2*Real.exp (-eta*(m i:ℝ)))
  (hLower:∀ i,((m i:ℝ)+1)*Real.exp (-eta*(m i:ℝ)/2)<=
   ‖(P i).derivative.eval (a i)‖):False:=by
 have he:e≠0:=norm_ne_zero_iff.mp (by rw [heNorm];norm_num)
 have hQn:Q≠0:=by intro hh;rw [hh] at hQ;norm_num at hQ
 have hlim:=ER P m hmpos hm w hw a e he hD hq
  gamma hg0 hg2 hsum Q hQ hmean
 refine Zd.G6 m hm
  (fun i=>(P i).eval (a i+((gamma/8:ℝ):ℂ)*e)) (fun _=>0)
  (fun i=>e*(P i).derivative.eval (a i)) eta heta hUpper ?_ ?_
  (-1/Q) (div_ne_zero (by norm_num) hQn) ?_
 ·
  intro i
  simp only [norm_zero]
  positivity
 ·
  intro i
  simpa only [S0,heNorm,one_mul] using hLower i
 ·
  simpa only [hRoot,sub_zero,Complex.ofReal_natCast] using hlim
end Zn
namespace Zm
abbrev CM (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (a:ℂ) (eta:ℝ)
  (hFar:∀ j,Real.exp (-eta/2)<=‖a-w j‖):
  ((m:ℝ)+1)*Real.exp (-eta*(m:ℝ)/2)<=‖P.derivative.eval a‖:=by
 have hp:=Qy (s:=Finset.univ)
  (f:=fun _:Fin m=>Real.exp (-eta/2)) (g:=fun j=>‖a-w j‖)
  (fun j hj=>(Rz _).le) (fun j hj=>hFar j)
 simp only [Qx,Qt,Fintype.card_fin] at hp
 have he:Real.exp (-eta/2)^m=Real.exp (-eta*(m:ℝ)/2):=by
  rw [← Rx]
  congr 1
  ring
 rw [he] at hp
 rw [Z4.D8 P hP m hdeg w hw,
  S0,Qc,Qd]
 have hh:=RU hp
  (Rk (m+1):(0:ℝ)<=((m+1:ℕ):ℝ))
 simpa only [Rj,Rl] using hh
abbrev G9
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (L:ℕ->ℝ) (hLlo:∀ i,3/4<=L i)
  (hNorm:∀ i j,L i<=‖w i j‖) (hL:Tendsto L atTop (𝓝 1))
  (a:ℕ->ℂ) (haSmall:∀ i,‖a i‖<=1/4)
  (ha:Tendsto a atTop (𝓝 0)) (hRoot:∀ i,(P i).eval (a i)=0)
  (M:ℂ) (hMne:M≠0)
  (hM:Tendsto (fun i=>Fm (m i) (w i)) atTop (𝓝 M)):False:=by
 have hlow:∀ i j,3/4<=‖w i j‖:=fun i j=>(hLlo i).trans (hNorm i j)
 have hD:Tendsto (fun i=>CC (m i) (w i)) atTop (𝓝 0):=by
  have hh:Tendsto (fun i=>1-(L i)^2) atTop (𝓝 0):=by
   simpa using (S7 (x:=(1:ℝ))).sub (hL.pow 2)
  exact squeeze_zero (fun i=>CE (m i) (w i) (hwUnit i))
   (fun i=>CD (m i) (hmpos i) (w i) (L i) (by linarith [hLlo i]) (hNorm i)) hh
 let e:ℂ:=M/(‖M‖:ℂ)
 obtain ⟨heNorm,heProd⟩:=CU M hMne
 change ‖e‖=1 at heNorm
 change e*conj M=(‖M‖:ℂ) at heProd
 have hH:=Jp m hmpos w hlow hwUnit a haSmall ha hD M hM
 let Q:ℂ:= -(‖M‖:ℂ)
 have hpM:0<‖M‖:=norm_pos_iff.mpr hMne
 have hQ:Q.re<0:=by simpa [Q] using neg_neg_of_pos hpM
 have heQ:e*(-conj M)=Q:=by rw [mul_neg,heProd]
 have hqEq (i:ℕ):(∑ j,e/(a i-w i j))/(m i:ℂ)=
   e*Zv.Jd (m i) (w i) (a i):=by
  unfold Zv.Jd
  simp only [div_eq_mul_inv,Qv,QH,mul_assoc]
 have hMeanQ:Tendsto (fun i=>(∑ j,e/(a i-w i j))/(m i:ℂ)) atTop (𝓝 Q):=by
  rw [← heQ]
  exact ((S7 (x:=e)).mul hH).congr'
   (Eventually.of_forall (fun i=>(hqEq i).symm))
 have hq:∀ i j,‖e/(a i-w i j)‖<=2:=by
  intro i j
  rw [div_eq_mul_inv,S0,heNorm,one_mul]
  exact Zv.Js (w i j) (a i) (hlow i j) (haSmall i)
 have hDn:∀ i,(P i).derivative.eval (a i)≠0:=by
  intro i
  rw [Z4.D8 (P i) (hP i) (m i) (hdeg i) (w i) (hw i)]
  apply mul_ne_zero
  ·
   exact_mod_cast Rp (m i)
  ·
   apply Finset.prod_ne_zero_iff.mpr
   intro j hj
   apply norm_pos_iff.mp
   have ht:=norm_sub_norm_le (w i j) (a i)
   rw [norm_sub_rev] at ht
   linarith [hlow i j,haSmall i]
 let gamma:ℝ:=min (‖M‖/2) 1
 have hg0:0<gamma:=lt_min (by positivity) (by norm_num)
 have hg1:gamma<=1:=min_le_right _ _
 have hgM:gamma<=‖M‖/2:=min_le_left _ _
 have hg2:gamma<=2:=by linarith
 let s:ℝ:=gamma/8
 have hs:0<s:=by dsimp [s];positivity
 have hs1:s<1:=by dsimp [s];linarith
 have hsM:s<=‖M‖/16:=by dsimp [s];linarith
 let eta:ℝ:=s*‖M‖/4
 have heta:0<eta:=by dsimp [eta];positivity
 let b (i:ℕ):ℂ:=a i+(s:ℂ)*e
 have hb:Tendsto b atTop (𝓝 ((s:ℂ)*e)):=by
  simpa only [zero_add] using ha.add_const ((s:ℂ)*e)
 have hconj:Tendsto (fun i=>conj (Fm (m i) (w i))) atTop (𝓝 (conj M)):=
  ((show Continuous (conj:ℂ->ℂ) by fun_prop).tendsto M).comp hM
 have hbeNorm:‖(s:ℂ)*e‖=s:=by
  simp [S0,heNorm,Qe,RD,abs_of_pos hs]
 have hbeRe:(((s:ℂ)*e)*conj M).re=s*‖M‖:=by
  rw [mul_assoc,heProd]
  simp
 let F (i:ℕ):ℝ:= -(b i*conj (Fm (m i) (w i))).re+‖b i‖^2/2
 have hF:Tendsto F atTop (𝓝 (-s*‖M‖+s^2/2)):=by
  have hReal:Continuous (fun x:ℂ=>x.re):=by fun_prop
  have hr:=(hReal.tendsto _).comp (hb.mul hconj)
  have hh:=hr.neg.add ((hb.norm.pow 2).div_const (2:ℝ))
  simpa only [F,QN,hbeNorm,hbeRe,neg_mul] using hh
 have hF0: -s*‖M‖+s^2/2< -eta:=by
  have hh:=RU hsM hs.le
  have hp:=RX hs hpM
  dsimp [eta]
  nlinarith [hh,hp]
 have haN:Tendsto (fun i=>‖a i‖) atTop (𝓝 0):=by simpa using ha.norm
 have hGap:Tendsto (fun i=>L i-‖a i‖) atTop (𝓝 1):=by simpa using hL.sub haN
 have hExp:Real.exp (-eta/2)<1:=Real.exp_lt_one_iff.mpr (by linarith)
 have hMeanRe:Tendsto (fun i=>((∑ j,e/(a i-w i j))/(m i:ℂ)).re)
   atTop (𝓝 (-‖M‖)):=by
  have hReal:Continuous (fun x:ℂ=>x.re):=by fun_prop
  simpa only [QO,Q,Q8,Qh] using
   (hReal.tendsto Q).comp hMeanQ
 have hbn:Tendsto (fun i=>‖b i‖) atTop (𝓝 s):=by simpa only [hbeNorm] using hb.norm
 let good (i:ℕ):Prop:=
  ((∑ j,e/(a i-w i j))/(m i:ℂ)).re<= -gamma∧
  ‖b i‖<1∧F i<= -eta∧Real.exp (-eta/2)<=L i-‖a i‖
 have he:∀ᶠ i in atTop,good i:=by
  have h1:=hMeanRe.eventually (gt_mem_nhds (by linarith: -‖M‖< -gamma))
  have h2:=hbn.eventually (gt_mem_nhds hs1)
  have h3:=hF.eventually (gt_mem_nhds hF0)
  have h4:=hGap.eventually (lt_mem_nhds hExp)
  filter_upwards [h1,h2,h3,h4] with i h1 h2 h3 h4
  exact ⟨h1.le,h2,h3.le,h4.le⟩
 obtain ⟨N,hN⟩:=eventually_atTop.1 he
 have hc (i:ℕ):good (i+N):=hN (i+N) (by omega)
 refine Zn.G2
  (fun i=>P (i+N)) (fun i=>m (i+N)) (fun i=>hmpos _)
  (hm.comp (tendsto_add_atTop_nat N)) (fun i=>w (i+N)) (fun i=>hw _)
  (fun i=>a (i+N)) e heNorm (fun i=>hRoot _) (fun i=>hDn _)
  (fun i j=>hq _ j) gamma hg0 hg2 ?_ Q hQ
  (hMeanQ.comp (tendsto_add_atTop_nat N)) eta heta ?_ ?_
 ·
  intro i
  have hp:(0:ℝ)<m (i+N):=by exact_mod_cast hmpos (i+N)
  have hh:=(hc i).1
  simp only [Q3] at hh
  have hv:=(div_le_iff₀ hp).mp hh
  nlinarith [hv]
 ·
  intro i
  have hh:=Z5.I4
   (P (i+N)) (hP _) (m (i+N)) (hmpos _) (hdeg _)
   (z (i+N)) (hz _) (hzUnit _) (w (i+N)) (hw _) (hwUnit _)
   (b (i+N)) (hc i).2.1
  apply hh.trans
  apply RU ?_ (by norm_num:(0:ℝ)<=2)
  apply Real.exp_le_exp.mpr
  have hv:=RU (hc i).2.2.1
   (Rk (m (i+N)):(0:ℝ)<=m (i+N))
  change (m (i+N):ℝ)*F (i+N)<= -eta*(m (i+N):ℝ)
  nlinarith [hv]
 ·
  intro i
  apply CM (P (i+N)) (hP _) (m (i+N)) (hdeg _)
   (w (i+N)) (hw _) (a (i+N)) eta
  intro j
  have hh:=(hc i).2.2.2
  have ht:=norm_sub_norm_le (w (i+N) j) (a (i+N))
  rw [norm_sub_rev] at ht
  linarith [hNorm (i+N) j]
abbrev Ga
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (L u:ℕ->ℝ) (hLlo:∀ i,3/4<=L i) (hu:∀ i,0<=u i)
  (hNorm:∀ i j,L i<=‖w i j‖) (hRe:∀ i j,(w i j).re<=u i)
  (hL:Tendsto L atTop (𝓝 1)) (hU:Tendsto u atTop (𝓝 0))
  (a:ℕ->ℂ) (haSmall:∀ i,‖a i‖<=1/4)
  (ha:Tendsto a atTop (𝓝 0)) (hRoot:∀ i,(P i).eval (a i)=0):False:=by
 have hmem (i:ℕ):Fm (m i) (w i)∈Metric.closedBall (0:ℂ) 1:=by
  simpa only [R0,dist_zero_right,Fm] using
   Z5.Fp (m i) (hmpos i) (w i) (hwUnit i)
 obtain ⟨M,hMb,phi,hphi,hM⟩:=
  (isCompact_closedBall (0:ℂ) 1).tendsto_subseq hmem
 have hp:=hphi.tendsto_atTop
 by_cases h0:M=0
 ·
  apply Gb
   (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
   (hm.comp hp) (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _)
   (fun i j=>hzUnit _ j) (fun i=>w (phi i)) (fun i=>hw _)
   (fun i j=>hwUnit _ j) (fun i=>L (phi i)) (fun i=>u (phi i))
   (fun i=>hLlo _) (fun i=>hu _) (fun i j=>hNorm _ j)
   (fun i j=>hRe _ j) (hL.comp hp) (hU.comp hp)
  simpa only [QO,h0] using hM
 ·
  apply G9
   (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
   (hm.comp hp) (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _)
   (fun i j=>hzUnit _ j) (fun i=>w (phi i)) (fun i=>hw _)
   (fun i j=>hwUnit _ j) (fun i=>L (phi i)) (fun i=>hLlo _)
   (fun i j=>hNorm _ j) (hL.comp hp) (fun i=>a (phi i))
   (fun i=>haSmall _) (ha.comp hp) (fun i=>hRoot _) M h0
  simpa only [QO] using hM
end Zm
namespace Zk
abbrev HP (a c:ℝ) (ha:0<a) (hc:0<=c)
  (hsmall:(1+c)*a<=1) (w:ℂ) (hw:‖w‖<=1)
  (hfar:1-c*a<=‖w-(a:ℂ)‖):
  -1<=w.re∧w.re<=a/2+c∧
  (1-(1+c)*a)^2<=w.re^2+w.im^2:=by
 have ha0:0<=a:=RR ha
 have hr:0<=1-c*a:=by nlinarith [RW hc ha0]
 have hw0:=S1 w
 have hsq:w.re^2+w.im^2<=1:=by
  have h0:=mul_self_le_mul_self hw0 hw
  have h:‖w‖^2<=1:=by nlinarith
  rw [← Qa,Q9] at h
  nlinarith [h]
 have hfsq:(1-c*a)^2<=(w.re-a)^2+w.im^2:=by
  have h0:=mul_self_le_mul_self hr hfar
  have h:(1-c*a)^2<=‖w-(a:ℂ)‖^2:=by nlinarith
  rw [← Qa,Q9] at h
  simp only [Qs,Qh,Qr,Qf,sub_zero] at h
  nlinarith [h]
 have hxl: -1<=w.re:=by
  have h:=Q0 w
  have hx:=neg_abs_le w.re
  linarith
 have hxu:w.re<=a/2+c:=by
  nlinarith [S5 (c*a)]
 have htri:‖w-(a:ℂ)‖<=‖w‖+a:=by
  simpa [Qe,RD,abs_of_nonneg ha0] using
   S3 w (a:ℂ)
 have hn:1-(1+c)*a<=‖w‖:=by linarith
 have hn0:0<=1-(1+c)*a:=by linarith
 have h0:=mul_self_le_mul_self hn0 hn
 have h:(1-(1+c)*a)^2<=‖w‖^2:=by nlinarith
 refine ⟨hxl,hxu,?_⟩
 rw [← Qa,Q9] at h
 nlinarith [h]
end Zk
namespace Zm
abbrev FP
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1)
  (hc0:∀ i,0<=c i)
  (ha:Tendsto a atTop (𝓝 0)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):False:=by
 let L (i:ℕ):ℝ:=1-(1+c i)*a i
 let u (i:ℕ):ℝ:=a i/2+c i
 have hL:Tendsto L atTop (𝓝 1):=by
  have hh:=((S7 (x:=(1:ℝ))).add hc).mul ha
  simpa only [L,add_zero,mul_zero,sub_zero] using
   (S7 (x:=(1:ℝ))).sub hh
 have hU:Tendsto u atTop (𝓝 0):=by
  simpa only [u,zero_div,zero_add] using (ha.div_const 2).add hc
 have haC:Tendsto (fun i=>(a i:ℂ)) atTop (𝓝 0):=by
  simpa only [QO,Qk] using
   (Complex.continuous_ofReal.tendsto (0:ℝ)).comp ha
 have hF (i:ℕ) (j:Fin (m i)):1-c i*a i<=‖w i j-(a i:ℂ)‖:=by
  have hp:=RW (hc0 i) (ha0 i).le
  have hq:=RU (show 1-a i<=1 by linarith [ha0 i]) hp
  linarith [hFar i j]
 have he:∀ᶠ i in atTop,3/4<=L i∧a i<=1/4:=by
  filter_upwards [hL.eventually (lt_mem_nhds (by norm_num:(3/4:ℝ)<1)),
   ha.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4))] with i h1 h2
  exact ⟨h1.le,h2.le⟩
 obtain ⟨N,hN⟩:=eventually_atTop.1 he
 have hgood (i:ℕ):=hN (i+N) (by omega)
 refine Ga
  (fun i=>P (i+N)) (fun i=>hP _) (fun i=>m (i+N)) (fun i=>hmpos _)
  (hm.comp (tendsto_add_atTop_nat N)) (fun i=>hdeg _)
  (fun i=>z (i+N)) (fun i=>hz _) (fun i j=>hzUnit _ j)
  (fun i=>w (i+N)) (fun i=>hw _) (fun i j=>hwUnit _ j)
  (fun i=>L (i+N)) (fun i=>u (i+N)) (fun i=>(hgood i).1) ?_ ?_ ?_
  (hL.comp (tendsto_add_atTop_nat N)) (hU.comp (tendsto_add_atTop_nat N))
  (fun i=>(a (i+N):ℂ)) ?_ (haC.comp (tendsto_add_atTop_nat N)) (fun i=>hRoot _)
 ·
  intro i
  dsimp [u]
  have hh:=(ha0 (i+N)).le
  have hk:=hc0 (i+N)
  positivity
 ·
  intro i j
  have ht:=S3 (w (i+N) j) (a (i+N):ℂ)
  have hn:‖(a (i+N):ℂ)‖=a (i+N):=by
   simp only [Qe,RD,abs_of_pos (ha0 _)]
  rw [hn] at ht
  dsimp [L]
  linarith [hF (i+N) j]
 ·
  intro i j
  have hs:(1+c (i+N))*a (i+N)<=1:=by
   have hh:=(hgood i).1
   dsimp [L] at hh
   linarith
  exact (Zk.HP (a (i+N)) (c (i+N)) (ha0 _) (hc0 _) hs
   (w (i+N) j) (hwUnit _ j) (hF _ j)).2.1
 ·
  intro i
  simpa only [Qe,RD,abs_of_pos (ha0 _)] using (hgood i).2
end Zm
namespace Zq
abbrev Gx (s:Multiset ℂ) (a:ℂ) (B:ℝ) (hB:0<=B)
  (h:∀ z∈s,‖a-z‖<=B):
  ‖(s.map (a-·)).prod‖<=B^s.card:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons z s ih=>
  simp only [R6,Rc,S0,R1,pow_succ]
  have hz:‖a-z‖<=B:=h z (by simp)
  have hs:∀ y∈s,‖a-y‖<=B:=fun y hy=>h y (by simp [hy])
  calc
   ‖a-z‖*‖(s.map (a-·)).prod‖<=B*B^s.card:=
    mul_le_mul hz (ih hs) (S1 _) hB
   _=_:=by ring
abbrev CK (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1) (a:ℂ) (ha:P.eval a=0)
  (hUnit:∀ z:ℂ,P.eval z=0->‖z‖<=1):
  ‖P.derivative.eval a‖<=(‖a‖+1)^m:=by
 have hmem:a∈P.roots:=(Polynomial.mem_roots hP.ne_zero).mpr ha
 rw [(QP P).eval_root_derivative hP hmem]
 have hbound (z:ℂ) (hz:z∈P.roots.erase a):‖a-z‖<=‖a‖+1:=by
  have hzP:=(Polynomial.mem_roots hP.ne_zero).mp (Multiset.mem_of_mem_erase hz)
  exact (S3 a z).trans (RO (le_refl ‖a‖) (hUnit z hzP))
 have hc:(P.roots.erase a).card=m:=by
  have hh:=Multiset.card_erase_add_one hmem
  rw [←(QP P).natDegree_eq_card_roots,hdeg] at hh
  omega
 simpa only [hc] using Gx (P.roots.erase a) a (‖a‖+1)
  (by positivity) hbound
abbrev CL (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a:ℂ) (r:ℝ) (hr:0<=r) (hFar:∀ j,r<=‖w j-a‖):
  ((m:ℝ)+1)*r^m<=‖P.derivative.eval a‖:=by
 have he:P.derivative.eval a=((m+1:ℕ):ℂ)*∏ j,(a-w j):=by
  rw [(QP P.derivative).eval_eq_prod_roots,
   Rs,hP.leadingCoeff,hdeg,one_mul,← hw,
   R4,Rb,QU,QY]
  rfl
 rw [he,S0,Qc,Qd]
 have hp:(∏ _j:Fin m,r)<=∏ j:Fin m,‖a-w j‖:=by
  apply Qy
  ·
   intro j hj;exact hr
  ·
   intro j hj
   simpa only [norm_sub_rev] using hFar j
 have hh:=RU hp (Rk (m+1):(0:ℝ)<=(m+1:ℕ))
 simpa using hh
abbrev FX
  (m:ℕ) (hm:0<m) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (hUnit:∀ i z,(P i).eval z=0->‖z‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a:ℕ->ℂ) (ha:Tendsto a atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i)=0)
  (r:ℕ->ℝ) (hr:Tendsto r atTop (𝓝 1))
  (hFar:∀ i j,r i<=‖w i j-a i‖):False:=by
 have he:∀ᶠ i in atTop,0<=r i:=by
  filter_upwards [hr.eventually (lt_mem_nhds (by norm_num:(0:ℝ)<1))] with i hi
  exact hi.le
 have hineq:∀ᶠ i in atTop,
   ((m:ℝ)+1)*r i^m<=(‖a i‖+1)^m:=by
  filter_upwards [he] with i hi
  exact (CL (P i) (hP i) m (hdeg i) (w i) (hw i)
   (a i) (r i) hi (hFar i)).trans
   (CK (P i) (hP i) m (hdeg i) (a i) (hRoot i) (hUnit i))
 have hleft:Tendsto (fun i=>((m:ℝ)+1)*r i^m) atTop (𝓝 ((m:ℝ)+1)):=by
  simpa using (S7 (x:=((m:ℝ)+1))).mul (hr.pow m)
 have hright:Tendsto (fun i=>(‖a i‖+1)^m) atTop (𝓝 1):=by
  simpa using (ha.norm.add_const 1).pow m
 have hh:=le_of_tendsto_of_tendsto hleft hright hineq
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 linarith
end Zq
namespace Zm
abbrev CH (m:ℕ->ℕ):
  (∃ k:ℕ,∃ phi:ℕ->ℕ,StrictMono phi∧∀ i,m (phi i)=k)∨
   Tendsto m atTop atTop:=by
 by_cases h:∃ k:ℕ,∃ᶠ i in atTop,m i=k
 ·
  obtain ⟨k,hk⟩:=h
  obtain ⟨phi,hphi,heq⟩:=extraction_of_frequently_atTop hk
  exact Or.inl ⟨k,phi,hphi,heq⟩
 ·
  right
  have hnot (k:ℕ): ¬ ∃ᶠ i in atTop,m i=k:=fun hk=>h ⟨k,hk⟩
  apply tendsto_atTop.2
  intro K
  have he:∀ᶠ i in atTop,∀ k∈Finset.range K,m i≠k:=
   (eventually_all_finset (Finset.range K)).mpr
    (fun k hk=>not_frequently.mp (hnot k))
  filter_upwards [he] with i hi
  by_contra hn
  have hlt:m i<K:=Nat.lt_of_not_ge hn
  exact hi (m i) (Finset.mem_range.mpr hlt) rfl
abbrev H5 {m n:ℕ} (h:m=n) (w:Fin m->ℂ):
  List.ofFn (fun j:Fin n=>w (Fin.cast h.symm j))=List.ofFn w:=by
 subst n
 rfl
abbrev FQ
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1)
  (hc0:∀ i,0<=c i)
  (ha:Tendsto a atTop (𝓝 0)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):False:=by
 rcases CH m with ⟨k,phi,hphi,heq⟩ | hm
 ·
  have hp:=hphi.tendsto_atTop
  have hkpos:0<k:=by simpa only [heq 0] using hmpos (phi 0)
  let v (i:ℕ) (j:Fin k):ℂ:=w (phi i) (Fin.cast (heq i).symm j)
  have hv (i:ℕ):(List.ofFn (v i):Multiset ℂ)=(P (phi i)).derivative.roots:=by
   calc
    _=(List.ofFn (w (phi i)):Multiset ℂ):=by
     exact congrArg (fun l:List ℂ=>(l:Multiset ℂ)) (H5 (heq i) (w (phi i)))
    _=_:=hw _
  have hunit (i:ℕ) (x:ℂ) (hx:(P (phi i)).eval x=0):‖x‖<=1:=by
   have hxmem:x∈(P (phi i)).roots:=(Polynomial.mem_roots (hP _).ne_zero).mpr hx
   rw [← hz] at hxmem
   simp only [Multiset.mem_coe,List.mem_ofFn] at hxmem
   obtain ⟨j,hj⟩:=hxmem
   simpa only [← hj] using hzUnit (phi i) j
  have ha':=ha.comp hp
  have hc':=hc.comp hp
  have haC:Tendsto (fun i=>(a (phi i):ℂ)) atTop (𝓝 0):=by
   simpa only [QO,Qk] using
    (Complex.continuous_ofReal.tendsto (0:ℝ)).comp ha'
  have hr:Tendsto (fun i=>1-c (phi i)*a (phi i)*(1-a (phi i)))
    atTop (𝓝 1):=by
   have hh:=(hc'.mul ha').mul ((S7 (x:=(1:ℝ))).sub ha')
   simpa using (S7 (x:=(1:ℝ))).sub hh
  refine Zq.FX k hkpos
   (fun i=>P (phi i)) (fun i=>hP _) ?_ hunit v hv
   (fun i=>(a (phi i):ℂ)) haC (fun i=>hRoot _)
   (fun i=>1-c (phi i)*a (phi i)*(1-a (phi i))) hr ?_
  ·
   intro i
   exact (hdeg (phi i)).trans (congrArg (fun n:ℕ=>n+1) (heq i))
  ·
   intro i j
   exact hFar (phi i) (Fin.cast (heq i).symm j)
 ·
  exact FP P hP m hmpos
   (tendsto_natCast_atTop_atTop.comp hm) hdeg z hz hzUnit w hw hwUnit
   a c ha0 ha1 hc0 ha hc hRoot hFar
end Zm
namespace Zi
abbrev JI (a e s:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hs1:s<=1/4)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖1-((a-s:ℝ):ℂ)*conj w‖^2<=
   ‖(a:ℂ)-w‖^2*(1+8*(1-a)+4*e-s*‖w‖^2/16):=by
 let k:ℝ:=‖w‖^2
 let D:ℝ:=‖(a:ℂ)-w‖^2
 have hk0:0<=k:=S5 _
 have hk1:k<=1:=by dsimp [k];nlinarith [S1 w]
 have hdelta:0<=1-a:=sub_nonneg.mpr ha1
 have ha2:a^2<=1:=by
  have hh:=mul_self_le_mul_self (show 0<=a by linarith) ha1
  nlinarith
 have hD:D=a^2-2*a*w.re+k:=
  Z3.CV a w
 have hDist0:(1/2:ℝ)<=‖(a:ℂ)-w‖:=by linarith
 have hDlo:1/4<=D:=by dsimp [D];nlinarith
 have hDistU:‖(a:ℂ)-w‖<=2:=by
  have ht:=S3 (a:ℂ) w
  simp only [Qe,RD,abs_of_nonneg (by linarith:0<=a)] at ht
  linarith
 have hDhi:D<=4:=by dsimp [D];nlinarith [S1 ((a:ℂ)-w)]
 have hFarSq:(1-e)^2<=D:=by
  dsimp [D]
  have hh:=mul_self_le_mul_self (show 0<=1-e by linarith) hFar
  nlinarith
 have hx:w.re<=(2/3:ℝ)*k+(4/3:ℝ)*e:=by
  by_cases hx0:0<=w.re
  ·
   have ht:=RW (show 0<=a-3/4 by linarith) hx0
   nlinarith [S5 e,S5 (1-a)]
  ·
   have hn:w.re<0:=lt_of_not_ge hx0
   nlinarith
 have hsx:=RU hx (show 0<=2*s by positivity)
 have has:(a-s)^2<=(1-s)^2:=by
  have hh:=mul_self_le_mul_self (show 0<=a-s by linarith) (sub_le_sub_right ha1 s)
  nlinarith
 have hks:=RV has hk0
 have hs2:s^2<=s/4:=by nlinarith
 have hsk:=RV hs2 hk0
 have hse:=RV hs1 he
 have hdiff:‖1-((a-s:ℝ):ℂ)*conj w‖^2-D<=
   2*(1-a)+e-s*k/4:=by
  have hsq:=Z5.JD ((a-s:ℝ):ℂ) w
  have hRe:((((a-s:ℝ):ℂ)*conj w).re)=(a-s)*w.re:=by simp
  have hN:‖((a-s:ℝ):ℂ)‖^2=(a-s)^2:=by
   rw [Qe,RD,sq_abs]
  rw [hRe,hN] at hsq
  change ‖1-((a-s:ℝ):ℂ)*conj w‖^2=
   1-2*((a-s)*w.re)+(a-s)^2*k at hsq
  nlinarith [S5 (1-a)]
 have hErr:2*(1-a)+e<=D*(8*(1-a)+4*e):=by
  have hh:=RV hDlo
   (show 0<=8*(1-a)+4*e by positivity)
  nlinarith [hh]
 have hNeg:D*(s*k/16)<=s*k/4:=by
  have hh:=RV hDhi (show 0<=s*k/16 by positivity)
  nlinarith [hh]
 change ‖1-((a-s:ℝ):ℂ)*conj w‖^2<=
  D*(1+8*(1-a)+4*e-s*k/16)
 nlinarith
abbrev JH (a e s:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hs1:s<=1/4)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖1-((a-s:ℝ):ℂ)*conj w‖<=
   Real.exp (4*(1-a)+2*e-s*‖w‖^2/32)*‖(a:ℂ)-w‖:=by
 have hd:0<‖(a:ℂ)-w‖:=by linarith
 have hd2:0<‖(a:ℂ)-w‖^2:=sq_pos_of_pos hd
 let q:ℂ:=(1-((a-s:ℝ):ℂ)*conj w)/((a:ℂ)-w)
 have hq:‖q‖^2<=1+8*(1-a)+4*e-s*‖w‖^2/16:=by
  dsimp [q]
  rw [RZ,div_pow]
  apply (div_le_iff₀ hd2).2
  simpa only [mul_comm] using JI a e s ha ha1 he he1 hs hs1 w hw hFar
 have hExp:=Z1.Gm q
 have hqB:‖q‖<=Real.exp (4*(1-a)+2*e-s*‖w‖^2/32):=by
  apply hExp.trans
  apply Real.exp_le_exp.mpr
  linarith
 dsimp [q] at hqB
 rw [RZ] at hqB
 exact (div_le_iff₀ hd).mp hqB
abbrev JG (m:ℕ) (w:Fin m->ℂ)
  (a e s:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<=s) (hs1:s<=1/4)
  (hw:∀ j,‖w j‖<=1) (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  (∏ j,‖1-((a-s:ℝ):ℂ)*conj (w j)‖)<=
   Real.exp ((m:ℝ)*(4*(1-a)+2*e)-
    (s/32)*(∑ j,‖w j‖^2))*(∏ j,‖(a:ℂ)-w j‖):=by
 have hp:(∏ j,‖1-((a-s:ℝ):ℂ)*conj (w j)‖)<=
   ∏ j,Real.exp (4*(1-a)+2*e-s*‖w j‖^2/32)*‖(a:ℂ)-w j‖:=by
  apply Qy
  ·
   intro j hj;exact S1 _
  ·
   intro j hj
   exact JH a e s ha ha1 he he1 hs hs1 (w j) (hw j) (hFar j)
 have hsum:(∑ j,(4*(1-a)+2*e-s*‖w j‖^2/32))=
   (m:ℝ)*(4*(1-a)+2*e)-(s/32)*(∑ j,‖w j‖^2):=by
  have hlin:(∑ j,s*‖w j‖^2/32)=(s/32)*(∑ j,‖w j‖^2):=by
   rw [Qv]
   apply QB rfl
   intro j hj
   ring
  simp only [QM,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,hlin]
 rw [Qz,← RA,hsum] at hp
 exact hp
abbrev I6
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1)
  (a e s:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hs:0<s) (hs1:s<=1/4)
  (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  ‖P.eval ((a-s:ℝ):ℂ)‖<=
   2*Real.exp ((m:ℝ)*(4*(1-a)+2*e)-
    (s/32)*(∑ j,‖w j‖^2))*‖P.derivative.eval (a:ℂ)‖/((m:ℝ)+1):=by
 have hb:‖((a-s:ℝ):ℂ)‖<1:=by
  rw [Qe,RD,abs_of_nonneg (by linarith:0<=a-s)]
  linarith
 have hp:=Z4.HT P hP m hdeg
  z hz hzUnit w hw ((a-s:ℝ):ℂ) hb
 have hg:=JG m w a e s ha ha1 he he1 hs.le hs1 hwUnit hFar
 have hd:‖P.derivative.eval (a:ℂ)‖=((m:ℝ)+1)*(∏ j,‖(a:ℂ)-w j‖):=by
  rw [Z4.D8 P hP m hdeg w hw,
   S0,Qc,Qd]
  norm_cast
 apply (hp.trans (RU hg (by norm_num))).trans_eq
 rw [hd]
 have hn:(m:ℝ)+1≠0:=by positivity
 field_simp
 <;>ring
abbrev Jv (a e:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/16)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  (1/16:ℝ)<=(((a:ℂ)-w)⁻¹).re:=by
 have hd:0<‖(a:ℂ)-w‖:=by linarith
 have hd2:0<‖(a:ℂ)-w‖^2:=sq_pos_of_pos hd
 have hsq:=Z3.CV a w
 have hk:‖w‖^2<=1:=by nlinarith [S1 w]
 have hF:(1-e)^2<=‖(a:ℂ)-w‖^2:=by
  have hh:=mul_self_le_mul_self (show 0<=1-e by linarith) hFar
  nlinarith
 have hU:‖(a:ℂ)-w‖^2<=4:=by
  have hh:=S3 (a:ℂ) w
  rw [Qe,RD,abs_of_nonneg (by linarith:0<=a)] at hh
  nlinarith [S1 ((a:ℂ)-w)]
 have hx:w.re<=a-1/4:=by
  by_contra hn
  have hp:0<2*a*(w.re-(a-1/4)):=
   RX (by linarith) (by linarith)
  have ht:=RW (show 0<=a-3/4 by linarith) (show 0<=a+1/4 by linarith)
  nlinarith [S5 e]
 rw [Q5,← Qq]
 simp only [Qs,Qh]
 apply (le_div_iff₀ hd2).2
 nlinarith
abbrev FL (a e:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/16)
  (w:ℂ) (hw:‖w‖<=1) (hFar:1-e<=‖(a:ℂ)-w‖):
  ‖(-1:ℂ)/((a:ℂ)-w)‖<=2∧
   ((-1:ℂ)/((a:ℂ)-w)).re<= -(1/16:ℝ):=by
 have hd:0<‖(a:ℂ)-w‖:=by linarith
 constructor
 ·
  rw [RZ,norm_neg,norm_one]
  apply (div_le_iff₀ hd).2
  linarith
 ·
  have hh:=Jv a e ha ha1 he he1 w hw hFar
  simpa only [neg_div,one_div,Q8] using neg_le_neg hh
abbrev Fn (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a e:ℝ) (ha:3/4<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/16)
  (hw:∀ j,‖w j‖<=1) (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖):
  ‖(∑ j,(-1:ℂ)/((a:ℂ)-w j))/(m:ℂ)‖<=2∧
   ((∑ j,(-1:ℂ)/((a:ℂ)-w j))/(m:ℂ)).re<= -(1/16:ℝ)∧
   (∑ j,(-1:ℂ)/((a:ℂ)-w j)).re<= -(m:ℝ)*(1/16):=by
 have hpoint (j:Fin m):=FL a e ha ha1 he he1 (w j) (hw j) (hFar j)
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hsum:‖∑ j,(-1:ℂ)/((a:ℂ)-w j)‖<=(m:ℝ)*2:=by
  calc
   _<=∑ j,‖(-1:ℂ)/((a:ℂ)-w j)‖:=norm_sum_le _ _
   _<=∑ _j:Fin m,(2:ℝ):=QG (fun j hj=>(hpoint j).1)
   _=_:=by simp
 have hre:(∑ j,(-1:ℂ)/((a:ℂ)-w j)).re<= -(m:ℝ)*(1/16):=by
  have hh:=QG (s:=Finset.univ) (fun j hj=>(hpoint j).2)
  simpa only [Qo,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,mul_neg,neg_mul] using hh
 refine ⟨?_,?_,hre⟩
 ·
  rw [RZ,Qc]
  apply (div_le_iff₀ hp).2
  nlinarith
 ·
  rw [Q3]
  apply (div_le_iff₀ hp).2
  nlinarith
end Zi
namespace Zi
abbrev G4
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (ha0:∀ i,3/4<=a i) (ha1:∀ i,a i<=1)
  (he0:∀ i,0<=e i) (he1:∀ i,e i<=1/16)
  (ha:Tendsto a atTop (𝓝 1)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖)
  (epsilon:ℝ) (heps:0<epsilon)
  (hMoment:∀ i,epsilon*(m i:ℝ)<=∑ j,‖w i j‖^2):False:=by
 let mu (i:ℕ):ℂ:=(∑ j,(-1:ℂ)/((a i:ℂ)-w i j))/(m i:ℂ)
 have hBounds (i:ℕ):=Fn (m i) (hmpos i) (w i)
  (a i) (e i) (ha0 i) (ha1 i) (he0 i) (he1 i) (hwUnit i) (hFar i)
 have hMem (i:ℕ):mu i∈Metric.closedBall (0:ℂ) 2:=by
  simpa only [R0,dist_zero_right,mu] using (hBounds i).1
 obtain ⟨Q,hQball,phi,hphi,hMean⟩:=(isCompact_closedBall (0:ℂ) 2).tendsto_subseq hMem
 have hp:=hphi.tendsto_atTop
 have hMeanRe:Tendsto (fun i=>(mu (phi i)).re) atTop (𝓝 Q.re):=by
  have hr:Continuous (fun x:ℂ=>x.re):=by fun_prop
  simpa only [QO] using (hr.tendsto Q).comp hMean
 have hQle:Q.re<= -(1/16:ℝ):=
  le_of_tendsto_of_tendsto hMeanRe S7
   (Eventually.of_forall (fun i=>(hBounds (phi i)).2.1))
 have hQ:Q.re<0:=by linarith
 let eta:ℝ:=epsilon/8192
 have heta:0<eta:=by dsimp [eta];positivity
 have hScalar:Tendsto (fun i=>4*(1-a (phi i))+2*e (phi i)) atTop (𝓝 0):=by
  have hh:=((S7 (x:=(4:ℝ))).mul
   ((S7 (x:=(1:ℝ))).sub (ha.comp hp))).add
    ((S7 (x:=(2:ℝ))).mul (he.comp hp))
  simpa only [QO,sub_self,mul_zero,add_zero] using hh
 obtain ⟨N,hN⟩:=eventually_atTop.1 (hScalar.eventually (gt_mem_nhds heta))
 let psi (i:ℕ):ℕ:=phi (i+N)
 have hSmall (i:ℕ):4*(1-a (psi i))+2*e (psi i)<=eta:=
  (hN (i+N) (by omega)).le
 have hpsi:Tendsto psi atTop atTop:=hp.comp (tendsto_add_atTop_nat N)
 have hD (i:ℕ):(P (psi i)).derivative.eval (a (psi i):ℂ)≠0:=by
  rw [Z4.D8 (P (psi i)) (hP _) (m (psi i))
   (hdeg _) (w (psi i)) (hw _)]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Rp (m (psi i))))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply norm_pos_iff.mp
  linarith [hFar (psi i) j,he1 (psi i)]
 refine Zn.G3
  (fun i=>P (psi i)) (fun i=>m (psi i)) (fun i=>hmpos _)
  (hm.comp hpsi) (fun i=>w (psi i)) (fun i=>hw _)
  (fun i=>(a (psi i):ℂ)) (-1) (by norm_num) (fun i=>hRoot _) hD ?_
  (1/16) (by norm_num) (by norm_num) (fun i=>(hBounds (psi i)).2.2)
  Q hQ ?_ eta heta ?_
 ·
  intro i j
  exact (FL (a (psi i)) (e (psi i)) (ha0 _) (ha1 _)
   (he0 _) (he1 _) (w (psi i) j) (hwUnit _ j) (hFar _ j)).1
 ·
  simpa only [QO,psi,mu] using hMean.comp (tendsto_add_atTop_nat N)
 ·
  intro i
  have hb:=I6 (P (psi i)) (hP _) (m (psi i)) (hdeg _)
   (z (psi i)) (hz _) (hzUnit _) (w (psi i)) (hw _) (hwUnit _)
   (a (psi i)) (e (psi i)) (1/128) (ha0 _) (ha1 _) (he0 _)
   (by linarith [he1 (psi i)]) (by norm_num) (by norm_num) (hFar _)
  have hExp:Real.exp ((m (psi i):ℝ)*(4*(1-a (psi i))+2*e (psi i))-
    ((1/128:ℝ)/32)*(∑ j,‖w (psi i) j‖^2))<=
    Real.exp (-eta*(m (psi i):ℝ)):=by
   apply Real.exp_le_exp.mpr
   have hh:=RU (hSmall i)
    (Rk (m (psi i)):(0:ℝ)<=m (psi i))
   have hmom:=hMoment (psi i)
   dsimp [eta] at hh ⊢
   nlinarith
  have hb':=hb.trans (div_le_div_of_nonneg_right
   (RV (RU hExp (by norm_num))
    (S1 ((P (psi i)).derivative.eval (a (psi i):ℂ))))
   (show 0<=(m (psi i):ℝ)+1 by positivity))
  have hsEq:(1/16:ℝ)/8=1/128:=by norm_num
  simpa only [hsEq,mul_neg,mul_one,← sub_eq_add_neg,← Qj] using hb'
abbrev FJ
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (ha0:∀ i,3/4<=a i) (ha1:∀ i,a i<=1)
  (he0:∀ i,0<=e i) (he1:∀ i,e i<=1/16)
  (ha:Tendsto a atTop (𝓝 1)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖(a i:ℂ)-w i j‖):
  Tendsto (fun i=>(∑ j,‖w i j‖^2)/(m i:ℝ)) atTop (𝓝 0):=by
 have hk0 (i:ℕ):0<=(∑ j,‖w i j‖^2)/(m i:ℝ):=by positivity
 apply tendsto_order.2
 constructor
 ·
  intro x hx
  exact Eventually.of_forall (fun i=>hx.trans_le (hk0 i))
 ·
  intro epsilon heps
  by_contra hn
  have hf:∃ᶠ i in atTop,epsilon<=(∑ j,‖w i j‖^2)/(m i:ℝ):=by
   simpa only [not_lt] using not_eventually.mp hn
  obtain ⟨phi,hphi,hphiBound⟩:=extraction_of_frequently_atTop hf
  have hp:=hphi.tendsto_atTop
  refine G4
   (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
   (hm.comp hp) (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _)
   (fun i j=>hzUnit _ j) (fun i=>w (phi i)) (fun i=>hw _)
   (fun i j=>hwUnit _ j) (fun i=>a (phi i)) (fun i=>e (phi i))
   (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>he0 _) (fun i=>he1 _)
   (ha.comp hp) (he.comp hp) (fun i=>hRoot _) (fun i j=>hFar _ j) epsilon heps ?_
  intro i
  have hmp:(0:ℝ)<m (phi i):=by exact_mod_cast hmpos (phi i)
  exact (le_div_iff₀ hmp).mp (hphiBound i)
abbrev Do
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1)
  (hc0:∀ i,0<=c i)
  (ha:Tendsto a atTop (𝓝 1)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):
  Tendsto (fun i=>(∑ j,‖w i j‖^2)/(m i:ℝ)) atTop (𝓝 0):=by
 let e (i:ℕ):ℝ:=c i*a i*(1-a i)
 have he0 (i:ℕ):0<=e i:=
  RW (RW (hc0 i) (ha0 i).le) (sub_nonneg.mpr (ha1 i))
 have he:Tendsto e atTop (𝓝 0):=by
  simpa only [e,zero_mul] using (hc.mul ha).mul ((S7 (x:=(1:ℝ))).sub ha)
 have hEventually:∀ᶠ i in atTop,3/4<=a i∧e i<=1/16:=by
  filter_upwards [ha.eventually (lt_mem_nhds (by norm_num:(3/4:ℝ)<1)),
   he.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/16))] with i h1 h2
  exact ⟨h1.le,h2.le⟩
 obtain ⟨N,hN⟩:=eventually_atTop.1 hEventually
 have hgood (i:ℕ):=hN (i+N) (by omega)
 apply (tendsto_add_atTop_iff_nat N).1
 refine FJ
  (fun i=>P (i+N)) (fun i=>hP _) (fun i=>m (i+N)) (fun i=>hmpos _)
  (hm.comp (tendsto_add_atTop_nat N)) (fun i=>hdeg _)
  (fun i=>z (i+N)) (fun i=>hz _) (fun i j=>hzUnit _ j)
  (fun i=>w (i+N)) (fun i=>hw _) (fun i j=>hwUnit _ j)
  (fun i=>a (i+N)) (fun i=>e (i+N)) (fun i=>(hgood i).1)
  (fun i=>ha1 _) (fun i=>he0 _) (fun i=>(hgood i).2)
  (ha.comp (tendsto_add_atTop_nat N)) (he.comp (tendsto_add_atTop_nat N))
  (fun i=>hRoot _) ?_
 intro i j
 simpa only [norm_sub_rev] using hFar (i+N) j
end Zi
namespace Z1
abbrev Gy (m:ℕ) (z:Fin m->ℂ) (i j:Fin m)
  (hij:i≠j) (B:ℝ) (hB:∑ k,‖z k‖^2<=B):
  ‖∏ k∈(Finset.univ.erase i).erase j,z k‖<=
   Real.exp (1+(B-(m:ℝ))/2):=by
 apply (Gz ((Finset.univ.erase i).erase j) z).trans
 apply Real.exp_le_exp.mpr
 have hji:j∈Finset.univ.erase i:=by simp [hij.symm]
 have hi:i∈(Finset.univ:Finset (Fin m)):=Qu _
 have hs1:=QF (Finset.univ:Finset (Fin m))
  (fun k=>(‖z k‖^2-1)) hi
 have hs2:=QF (Finset.univ.erase i)
  (fun k=>(‖z k‖^2-1)) hji
 have hs:(∑ k:Fin m,(‖z k‖^2-1))=(∑ k:Fin m,‖z k‖^2)-m:=by
  simp [QM]
 rw [hs] at hs1
 nlinarith [S5 ‖z i‖,S5 ‖z j‖]
def B4 {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (A u:ι->ℂ) (x:ℂ):ℂ:=
 ∑ i∈s,u i*∏ j∈s.erase i,(A j+x*u j)
def B5 {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (A u:ι->ℂ) (x:ℂ):ℂ:=
 ∑ i∈s,∑ j∈s.erase i,
  u i*u j*∏ k∈(s.erase i).erase j,(A k+x*u k)
abbrev B6 {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (A u:ι->ℂ) (x:ℂ):
  HasDerivAt (fun y:ℂ=>∏ i∈s,(A i+y*u i))
   (B4 s A u x) x:=by
 have h:=HasDerivAt.fun_finsetProd
  (u:=s) (fun i hi=>((hasDerivAt_id x).mul_const (u i)).const_add (A i))
 simpa [B4,smul_eq_mul,mul_comm] using h
abbrev Ba {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (A u:ι->ℂ) (x:ℂ):
  HasDerivAt (B4 s A u) (B5 s A u x) x:=by
 have h:=HasDerivAt.fun_sum (u:=s)
  (fun i hi=>(B6 (s.erase i) A u x).const_mul (u i))
 unfold B4 B5 at*
 simp only [Qv,mul_assoc] at h
 convert! h using 1<;>simp only [mul_assoc]
abbrev Gg (m:ℕ) (A u:Fin m->ℂ) (x:ℂ)
  (B:ℝ) (hB:0<=B)
  (hprod:∀ i j:Fin m,i≠j->
   ‖∏ k∈(Finset.univ.erase i).erase j,(A k+x*u k)‖<=B):
  ‖B5 Finset.univ A u x‖<=B*(∑ i,‖u i‖)^2:=by
 unfold B5
 calc
  _<=∑ i:Fin m,‖∑ j∈Finset.univ.erase i,
    u i*u j*∏ k∈(Finset.univ.erase i).erase j,(A k+x*u k)‖:=
   norm_sum_le _ _
  _<=∑ i:Fin m,∑ j∈Finset.univ.erase i,
    ‖u i*u j*∏ k∈(Finset.univ.erase i).erase j,(A k+x*u k)‖:=by
   apply QG
   intro i hi
   exact norm_sum_le _ _
  _<=∑ i:Fin m,∑ j∈Finset.univ.erase i,‖u i‖*‖u j‖*B:=by
   apply QG
   intro i hi
   apply QG
   intro j hj
   rw [S0,S0]
   exact RU (hprod i j (Finset.ne_of_mem_erase hj).symm)
    (RW (S1 _) (S1 _))
  _<=∑ i:Fin m,∑ j:Fin m,‖u i‖*‖u j‖*B:=by
   apply QG
   intro i hi
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
   intro j hj hj'
   positivity
  _=B*(∑ i,‖u i‖)^2:=by
   simp_rw [← QH,← Qv,← QH]
   ring
abbrev GK (f f' f'':ℝ->ℂ) (B:ℝ) (hB0:0<=B)
  (h1:∀ t∈Set.Icc (0:ℝ) 1,HasDerivAt f (f' t) t)
  (h2:∀ t∈Set.Icc (0:ℝ) 1,HasDerivAt f' (f'' t) t)
  (hzero:f' 0=0) (hbound:∀ t∈Set.Icc (0:ℝ) 1,‖f'' t‖<=B):
  ‖f 1-f 0‖<=B:=by
 have hfirst (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1):‖f' t‖<=B:=by
  have h:=norm_image_sub_le_of_norm_deriv_le_segment'
   (fun x hx=>(h2 x hx).hasDerivWithinAt)
   (fun x hx=>hbound x ⟨hx.1,hx.2.le⟩) t ht
  rw [hzero,sub_zero,sub_zero] at h
  exact h.trans (by nlinarith [ht.2])
 exact norm_image_sub_le_of_norm_deriv_le_segment_01'
  (fun x hx=>(h1 x hx).hasDerivWithinAt)
  (fun x hx=>hfirst x ⟨hx.1,hx.2.le⟩)
abbrev Ep (c:ℝ) (hc:0<c):
  (∫ t:ℝ in (0:ℝ)..1,t^2*Real.exp (-c*t))<=2/c^3:=by
 let F:ℝ->ℝ:=fun t=>Real.exp (-c*t)*(-t^2/c-2*t/c^2-2/c^3)
 have hd (t:ℝ):HasDerivAt F (t^2*Real.exp (-c*t)) t:=by
  have he:=(Real.hasDerivAt_exp (-c*t)).comp t
   ((hasDerivAt_id t).const_mul (-c))
  have hp:=((((hasDerivAt_id t).pow 2).neg.div_const c).sub
   (((hasDerivAt_id t).const_mul 2).div_const (c^2))).sub_const (2/c^3)
  have h:=he.mul hp
  dsimp [F]
  convert! h using 1<;>
   simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.neg_apply,QN,
    id_eq]<;>field_simp [RY hc]<;>ring
 have hint:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
  (fun t ht=>hd t) (by apply Continuous.intervalIntegrable;fun_prop)
 have hneg: -(1:ℝ)/c-2/c^2-2/c^3<=0:=by
  have h1:(-1:ℝ)/c<=0:=div_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le
  have h2:0<=(2:ℝ)/c^2:=div_nonneg (by norm_num) (S5 c)
  have h3:0<=(2:ℝ)/c^3:=by positivity
  linarith
 have htail:=mul_nonpos_of_nonneg_of_nonpos (Rz (-c)).le hneg
 simp only [F,mul_one,one_pow,zero_pow (by decide:(2:ℕ)≠0),neg_zero,
  zero_div,mul_zero,Real.exp_zero,one_mul,sub_zero,zero_sub] at hint
 linarith [htail]
abbrev Lo (m:ℕ) (A:ℂ) (u:Fin m->ℂ)
  (E:ℝ) (hE0:(m:ℝ)*‖A‖^2<=E)
  (hE1:∑ j,‖A+u j‖^2<=E)
  (theta:ℝ) (ht0:0<=theta) (ht1:theta<=1):
  (∑ j,‖A+(theta:ℂ)*u j‖^2)<=E:=by
 have he (j:Fin m):‖A+(theta:ℂ)*u j‖^2=
   (1-theta)*‖A‖^2+theta*‖A+u j‖^2-
    theta*(1-theta)*‖u j‖^2:=by
  simp only [Qq,Q9,Q2,Q1,
   Q7,Q6,Qh,Qf]
  ring
 have hpoint (j:Fin m):‖A+(theta:ℂ)*u j‖^2<=
   (1-theta)*‖A‖^2+theta*‖A+u j‖^2:=by
  rw [he]
  exact sub_le_self _ (RW (RW ht0 (by linarith)) (S5 _))
 have hs:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 simp only [QA,← Qv,QC,
  Qt,Fintype.card_fin,nsmul_eq_mul] at hs
 have h0:=RU hE0 (show 0<=1-theta by linarith)
 have h1:=RU hE1 ht0
 nlinarith [hs,h0,h1]
abbrev B7 (m:ℕ) (A:ℂ) (u:Fin m->ℂ):
  B4 Finset.univ (fun _=>A) u 0=A^(m-1)*(∑ i,u i):=by
 have ht (i:Fin m):(∏ j∈Finset.univ.erase i,(A+(0:ℂ)*u j))=
   A^(m-1):=by simp
 unfold B4
 calc
  _=∑ i,u i*A^(m-1):=by
   apply QB rfl
   intro i hi
   rw [ht i]
  _=(∑ i,u i)*A^(m-1):=(QH _ _ _).symm
  _=_:=mul_comm _ _
abbrev B8 (m:ℕ) (A:ℂ) (u:Fin m->ℂ)
  (E:ℝ) (hE0:(m:ℝ)*‖A‖^2<=E)
  (hE1:∑ j,‖A+u j‖^2<=E):
  ‖(∏ i,(A+u i))-A^m-A^(m-1)*(∑ i,u i)‖<=
   Real.exp (1+(E-(m:ℝ))/2)*(∑ i,‖u i‖)^2:=by
 let B:ℝ:=Real.exp (1+(E-(m:ℝ))/2)
 let C:ℝ:=B*(∑ i,‖u i‖)^2
 let d0:ℂ:=B4 Finset.univ (fun _=>A) u 0
 have hC:0<=C:=by dsimp [C,B];positivity
 have hbound (theta:ℝ) (ht:theta∈Set.Icc (0:ℝ) 1):
   ‖B5 Finset.univ (fun _=>A) u (theta:ℂ)‖<=C:=by
  apply Gg m (fun _=>A) u (theta:ℂ) B (Rz _).le
  intro i j hij
  exact Gy m (fun k=>A+(theta:ℂ)*u k) i j hij E
   (Lo m A u E hE0 hE1 theta ht.1 ht.2)
 have h:=GK
  (fun theta:ℝ=>(∏ i,(A+(theta:ℂ)*u i))-(theta:ℂ)*d0)
  (fun theta:ℝ=>B4 Finset.univ (fun _=>A) u (theta:ℂ)-d0)
  (fun theta:ℝ=>B5 Finset.univ (fun _=>A) u (theta:ℂ)) C hC
  (fun t ht=>by
   have hl:HasDerivAt (fun theta:ℝ=>(theta:ℂ)*d0) d0 t:=by
    simpa using (((hasDerivAt_id (t:ℂ)).mul_const d0).comp_ofReal)
   exact ((B6 Finset.univ (fun _=>A) u (t:ℂ)).comp_ofReal).sub hl)
  (fun t ht=>((Ba Finset.univ (fun _=>A) u (t:ℂ)).comp_ofReal).sub_const d0)
  (by simp [d0]) hbound
 convert! h using 1<;>simp [C,B,d0,B7]<;>congr 1<;>ring
abbrev J7 (m:ℕ) (q:Fin m->ℂ)
  (hq:∑ j,‖1-q j‖^2<=(m:ℝ)/2)
  (t:ℝ) (ht0:0<=t) (ht1:t<=1):
  ∑ j,‖1-(t:ℂ)*q j‖^2<=(m:ℝ)*(1-t/2):=by
 have he (j:Fin m):‖1-(t:ℂ)*q j‖^2=
   (1-t)+t*‖1-q j‖^2-t*(1-t)*‖q j‖^2:=by
  simp only [Qq,Q9,Qs,Qr,
   Q7,Q6,Qh,Qf,
   Qm,Ql]
  ring
 have hpoint (j:Fin m):‖1-(t:ℂ)*q j‖^2<=
   (1-t)+t*‖1-q j‖^2:=by
  rw [he]
  exact sub_le_self _ (RW (RW ht0 (by linarith)) (S5 _))
 have hs:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 simp only [QA,← Qv,QC,
  Qt,Fintype.card_fin,nsmul_eq_mul] at hs
 have h:=RU hq ht0
 nlinarith [hs,h]
abbrev B9 (m:ℕ) (A:ℂ) (u:Fin m->ℂ)
  (E:ℝ) (hE0:(m:ℝ)*‖A‖^2<=E)
  (hE1:∑ j,‖A+u j‖^2<=E):
  ‖(∏ i,(A+u i))-A^m-A^(m-1)*(∑ i,u i)‖<=
   Real.exp (1+(E-(m:ℝ))/2)*(m:ℝ)*(∑ i,‖u i‖^2):=by
 have h:=B8 m A u E hE0 hE1
 have hcs:=QI (Finset.univ:Finset (Fin m))
  (fun i=>‖u i‖) (fun _=>(1:ℝ))
 simp only [mul_one,one_pow,QC,Qt,Fintype.card_fin,
  nsmul_eq_mul,mul_one] at hcs
 have hm:=RU hcs (Rz (1+(E-(m:ℝ))/2)).le
 nlinarith [h,hm]
abbrev J4 (m:ℕ) (q:Fin m->ℂ)
  (hq:∑ j,‖1-q j‖^2<=(m:ℝ)/2)
  (t:ℝ) (ht0:0<=t) (ht1:t<=1):
  ‖(∏ j,(1-(t:ℂ)*q j))-(1-(t:ℂ))^m+
   (t:ℂ)*(1-(t:ℂ))^(m-1)*(∑ j,(q j-1))‖<=
   Real.exp (1-(m:ℝ)*t/4)*(m:ℝ)*t^2*(∑ j,‖q j-1‖^2):=by
 let A:ℂ:=1-(t:ℂ)
 let u:Fin m->ℂ:=fun j=> -(t:ℂ)*(q j-1)
 let E:ℝ:=(m:ℝ)*(1-t/2)
 have hAn:‖A‖^2=(1-t)^2:=by
  dsimp [A]
  rw [← Qg,← Qj,Qe,
   RD,sq_abs]
 have hE0:(m:ℝ)*‖A‖^2<=E:=by
  rw [hAn]
  have ht:(1-t)^2<=1-t/2:=by nlinarith
  exact RU ht (Rk m)
 have he (j:Fin m):A+u j=1-(t:ℂ)*q j:=by dsimp [A,u];ring
 have hE1:∑ j,‖A+u j‖^2<=E:=by
  simp only [he]
  exact J7 m q hq t ht0 ht1
 have h:=B9 m A u E hE0 hE1
 have hsum:(∑ j,u j)= -(t:ℂ)*(∑ j,(q j-1)):=by
  simp only [u,Qv]
 have husq:(∑ j,‖u j‖^2)=t^2*(∑ j,‖q j-1‖^2):=by
  simp [u,S0,mul_pow,Qe,RD,sq_abs,Qv]
 have hexp:1+(E-(m:ℝ))/2=1-(m:ℝ)*t/4:=by dsimp [E];ring
 have hinside:((∏ i,(A+u i))-A^m-A^(m-1)*(∑ i,u i))=
   ((∏ j,(1-(t:ℂ)*q j))-(1-(t:ℂ))^m+
    (t:ℂ)*(1-(t:ℂ))^(m-1)*(∑ j,(q j-1))):=by
  simp only [he,hsum]
  dsimp [A]
  ring
 rw [hinside,hexp,husq] at h
 nlinarith [h]
abbrev En (m:ℕ):
  (∫ t:ℝ in (0:ℝ)..1,(1-t)^m)=1/((m:ℝ)+1):=by
 rw [intervalIntegral.integral_comp_sub_left (fun t:ℝ=>t^m) 1]
 simp
abbrev Em (m:ℕ) (hm:0<m):
  (∫ t:ℝ in (0:ℝ)..1,t*(1-t)^(m-1))=
   1/((m:ℝ)*((m:ℝ)+1)):=by
 have hm':m-1+1=m:=Nat.sub_add_cancel hm
 have he (t:ℝ):t*(1-t)^(m-1)=(1-t)^(m-1)-(1-t)^m:=by
  have hp:(1-t)^m=(1-t)^(m-1)*(1-t):=by
   rw [← pow_succ,hm']
  rw [hp]
  ring
 simp_rw [he]
 rw [intervalIntegral.integral_sub
  (by apply Continuous.intervalIntegrable;fun_prop)
  (by apply Continuous.intervalIntegrable;fun_prop),
  En,En]
 have hmc:((m-1:ℕ):ℝ)+1=m:=by exact_mod_cast hm'
 rw [hmc]
 have hmp:(0:ℝ)<m:=by exact_mod_cast hm
 field_simp [RY hmp,RY (show 0<(m:ℝ)+1 by positivity)]
 <;>ring
def IZ (m:ℕ) (q:Fin m->ℂ) (t:ℝ):ℂ:=
 (∏ j,(1-(t:ℂ)*q j))-(1-(t:ℂ))^m+
  (t:ℂ)*(1-(t:ℂ))^(m-1)*(∑ j,(q j-1))
abbrev J0 (m:ℕ) (q:Fin m->ℂ):
 Continuous (IZ m q):=by unfold IZ;fun_prop
abbrev J5 (m:ℕ) (hm:0<m) (q:Fin m->ℂ)
  (hq:∑ j,‖1-q j‖^2<=(m:ℝ)/2):
  ‖∫ t:ℝ in (0:ℝ)..1,IZ m q t‖<=
   128*Real.exp 1*(∑ j,‖q j-1‖^2)/(m:ℝ)^2:=by
 let S:ℝ:=∑ j,‖q j-1‖^2
 let C:ℝ:=Real.exp 1*(m:ℝ)*S
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hs:0<=S:=QK (fun j hj=>S5 _)
 have hC:0<=C:=by dsimp [C];positivity
 have he (t:ℝ):Real.exp (1-(m:ℝ)*t/4)=
   Real.exp 1*Real.exp (-((m:ℝ)/4)*t):=by
  rw [← Rv]
  congr 1
  ring
 have hpoint (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1):
   ‖IZ m q t‖<=C*(t^2*Real.exp (-((m:ℝ)/4)*t)):=by
  have h:=J4 m q hq t ht.1 ht.2
  rw [he] at h
  dsimp [IZ,C,S]
  nlinarith [h]
 have hi:=intervalIntegral.norm_integral_le_integral_norm (a:=(0:ℝ)) (b:=1)
  (μ:=MeasureTheory.volume) (f:=IZ m q) (by norm_num)
 have hG:Continuous (fun t:ℝ=>C*(t^2*Real.exp (-((m:ℝ)/4)*t))):=by fun_prop
 have hmono:=intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1)
  (μ:=MeasureTheory.volume) (by norm_num)
  ((J0 m q).norm.intervalIntegrable 0 1)
  (hG.intervalIntegrable 0 1) hpoint
 have hbase:=Ep ((m:ℝ)/4) (by positivity)
 have hh:=RU hbase hC
 rw [intervalIntegral.integral_const_mul] at hmono
 calc
  _<=C*(∫ t:ℝ in (0:ℝ)..1,t^2*Real.exp (-((m:ℝ)/4)*t)):=hi.trans hmono
  _<=C*(2/((m:ℝ)/4)^3):=hh
  _=_:=by dsimp [C,S];field_simp [RY hp];ring
abbrev C6 (m:ℕ):
  (∫ t:ℝ in (0:ℝ)..1,(1-(t:ℂ))^m)=1/((m+1:ℕ):ℂ):=by
 have he:(fun t:ℝ=>(1-(t:ℂ))^m)=
   (fun t:ℝ=>(((1-t)^m:ℝ):ℂ)):=by funext t;push_cast;rfl
 rw [he,intervalIntegral.integral_ofReal,En]
 push_cast
 <;>rfl
abbrev C5 (m:ℕ) (hm:0<m):
  (∫ t:ℝ in (0:ℝ)..1,(t:ℂ)*(1-(t:ℂ))^(m-1))=
   1/((m:ℂ)*((m+1:ℕ):ℂ)):=by
 have he:(fun t:ℝ=>(t:ℂ)*(1-(t:ℂ))^(m-1))=
   (fun t:ℝ=>((t*(1-t)^(m-1):ℝ):ℂ)):=by funext t;push_cast;rfl
 rw [he,intervalIntegral.integral_ofReal,Em m hm]
 push_cast
 <;>rfl
abbrev J6 (m:ℕ) (hm:0<m) (q:Fin m->ℂ):
  (∫ t:ℝ in (0:ℝ)..1,IZ m q t)=
   (∫ t:ℝ in (0:ℝ)..1,∏ j,(1-(t:ℂ)*q j))-1/((m+1:ℕ):ℂ)+
    (1/((m:ℂ)*((m+1:ℕ):ℂ)))*(∑ j,(q j-1)):=by
 have hf:Continuous (fun t:ℝ=>∏ j,(1-(t:ℂ)*q j)):=by fun_prop
 have hg:Continuous (fun t:ℝ=>(1-(t:ℂ))^m):=by fun_prop
 have hh:Continuous (fun t:ℝ=>(t:ℂ)*(1-(t:ℂ))^(m-1)*(∑ j,(q j-1))):=by fun_prop
 unfold IZ
 rw [intervalIntegral.integral_add ((hf.intervalIntegrable 0 1).sub (hg.intervalIntegrable 0 1))
   (hh.intervalIntegrable 0 1),
  intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1),
  intervalIntegral.integral_mul_const,C6,
  C5 m hm]
abbrev J3 (m:ℕ) (hm:0<m) (q:Fin m->ℂ)
  (hq:∑ j,‖1-q j‖^2<=(m:ℝ)/2):
  ‖((m+1:ℕ):ℂ)*(∫ t:ℝ in (0:ℝ)..1,∏ j,(1-(t:ℂ)*q j))-1+
   (∑ j,(q j-1))/(m:ℂ)‖<=
   256*Real.exp 1*(∑ j,‖q j-1‖^2)/(m:ℝ):=by
 let S:ℝ:=∑ j,‖q j-1‖^2
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hm1:(1:ℝ)<=m:=by exact_mod_cast hm
 have hs:0<=S:=QK (fun j hj=>S5 _)
 have hi:=J5 m hm q hq
 have hquot:((m:ℝ)+1)/(m:ℝ)<=2:=by
  apply (div_le_iff₀ hp).2
  linarith
 have hscale:‖((m+1:ℕ):ℂ)*(∫ t:ℝ in (0:ℝ)..1,IZ m q t)‖<=
   256*Real.exp 1*S/(m:ℝ):=by
  rw [S0,Qc]
  simp only [Rj,Rl]
  calc
   _<=((m:ℝ)+1)*(128*Real.exp 1*S/(m:ℝ)^2):=
    RU hi (by positivity)
   _=(((m:ℝ)+1)/(m:ℝ))*(128*Real.exp 1*S/(m:ℝ)):=by
    field_simp [RY hp]
    <;>ring
   _<=2*(128*Real.exp 1*S/(m:ℝ)):=
    RV hquot (by positivity)
   _=_:=by ring
 have hmC:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (Ro hm)
 have hnC:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp m)
 have heq:((m+1:ℕ):ℂ)*(∫ t:ℝ in (0:ℝ)..1,IZ m q t)=
   ((m+1:ℕ):ℂ)*(∫ t:ℝ in (0:ℝ)..1,∏ j,(1-(t:ℂ)*q j))-1+
    (∑ j,(q j-1))/(m:ℂ):=by
  rw [J6 m hm q]
  field_simp [hmC,hnC]
  <;>ring
 rw [heq] at hscale
 exact hscale
end Z1
namespace Zp
abbrev Jh (a:ℝ) (w:ℂ) (h:(a:ℂ)-w≠0):
  (a:ℂ)/((a:ℂ)-w)-1=w/((a:ℂ)-w):=by
 field_simp [h]
 <;>ring
abbrev Jk (a:ℝ) (ha:a≠0) (w:ℂ)
  (h:(a:ℂ)-w≠0):
  (a:ℂ)/((a:ℂ)-w)-1-w/(a:ℂ)=
   w^2/((a:ℂ)*((a:ℂ)-w)):=by
 have haC:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ha
 field_simp [haC,h]
 <;>ring
abbrev Ji (a r:ℝ) (hr:0<r) (w:ℂ)
  (h:r<=‖(a:ℂ)-w‖):
  ‖(a:ℂ)/((a:ℂ)-w)-1‖<=‖w‖/r:=by
 have hn:(a:ℂ)-w≠0:=norm_pos_iff.mp (hr.trans_le h)
 rw [Jh a w hn,RZ]
 exact div_le_div_of_nonneg_left (S1 w) hr h
abbrev Jj (a r:ℝ) (hr:0<r) (w:ℂ)
  (h:r<=‖(a:ℂ)-w‖):
  ‖(a:ℂ)/((a:ℂ)-w)-1‖^2<=‖w‖^2/r^2:=by
 have hh:=Ji a r hr w h
 have hp:0<=‖w‖/r:=div_nonneg (S1 _) hr.le
 have hs:‖(a:ℂ)/((a:ℂ)-w)-1‖^2<=(‖w‖/r)^2:=by
  nlinarith [S1 ((a:ℂ)/((a:ℂ)-w)-1)]
 simpa only [div_pow] using hs
abbrev Jw (a r:ℝ) (ha:0<a) (hr:0<r) (w:ℂ)
  (h:r<=‖(a:ℂ)-w‖):
  ‖(a:ℂ)/((a:ℂ)-w)-1-w/(a:ℂ)‖<=‖w‖^2/(a*r):=by
 have hn:(a:ℂ)-w≠0:=norm_pos_iff.mp (hr.trans_le h)
 rw [Jk a (RY ha) w hn,RZ,S2,S0]
 simp only [Qe,RD,abs_of_pos ha]
 exact div_le_div_of_nonneg_left (S5 ‖w‖) (RX ha hr)
  (RU h ha.le)
abbrev Lw (m:ℕ) (w:Fin m->ℂ) (a r:ℝ)
  (hr:0<r) (h:∀ j,r<=‖(a:ℂ)-w j‖):
  (∑ j,‖(a:ℂ)/((a:ℂ)-w j)-1‖^2)<=(∑ j,‖w j‖^2)/r^2:=by
 rw [QE]
 exact QG (fun j hj=>Jj a r hr (w j) (h j))
abbrev Lv (m:ℕ) (w:Fin m->ℂ) (a r:ℝ)
  (ha:0<a) (hr:0<r) (h:∀ j,r<=‖(a:ℂ)-w j‖):
  ‖∑ j,((a:ℂ)/((a:ℂ)-w j)-1)‖<=
   ‖∑ j,w j‖/a+(∑ j,‖w j‖^2)/(a*r):=by
 have he:(∑ j,((a:ℂ)/((a:ℂ)-w j)-1))=
   (∑ j,w j)/(a:ℂ)+
    (∑ j,((a:ℂ)/((a:ℂ)-w j)-1-w j/(a:ℂ))):=by
  simp only [QM,QE]
  ring
 have hrm:‖∑ j,((a:ℂ)/((a:ℂ)-w j)-1-w j/(a:ℂ))‖<=
   (∑ j,‖w j‖^2)/(a*r):=by
  rw [QE]
  calc
   _<=∑ j,‖(a:ℂ)/((a:ℂ)-w j)-1-w j/(a:ℂ)‖:=norm_sum_le _ _
   _<=_:=QG (fun j hj=>Jw a r ha hr (w j) (h j))
 rw [he]
 have hn:=norm_add_le ((∑ j,w j)/(a:ℂ))
  (∑ j,((a:ℂ)/((a:ℂ)-w j)-1-w j/(a:ℂ)))
 simp only [RZ,Qe,RD,abs_of_pos ha] at hn
 linarith [hn,hrm]
end Zp
namespace Zh
def Hf (m:ℕ) (w:Fin m->ℂ) (a:ℝ):ℂ:=
 ((m+1:ℕ):ℂ)*(∫ t:ℝ in (0:ℝ)..1,
  ∏ j,(1-(t:ℂ)*((a:ℂ)/((a:ℂ)-w j))))
abbrev Hh (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a r:ℝ) (ha:0<a) (hr:0<r)
  (hfar:∀ j,r<=‖(a:ℂ)-w j‖)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)*r^2/2):
  ‖Hf m w a-1‖<=
   (‖∑ j,w j‖/a+(∑ j,‖w j‖^2)/(a*r))/(m:ℝ)+
    256*Real.exp 1*(∑ j,‖w j‖^2)/((m:ℝ)*r^2):=by
 let q:Fin m->ℂ:=fun j=>(a:ℂ)/((a:ℂ)-w j)
 let S:ℝ:=∑ j,‖w j‖^2
 let M:ℂ:=(∑ j,(q j-1))/(m:ℂ)
 have hmp:(0:ℝ)<m:=by exact_mod_cast hm
 have hsq:=Zp.Lw m w a r hr hfar
 change (∑ j,‖q j-1‖^2)<=S/r^2 at hsq
 have hq:(∑ j,‖1-q j‖^2)<=(m:ℝ)/2:=by
  calc
   _=∑ j,‖q j-1‖^2:=by
    apply QB rfl
    intro j hj
    rw [norm_sub_rev]
   _<=S/r^2:=hsq
   _<=(m:ℝ)/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    dsimp [S]
    nlinarith [hS]
 have hrel:‖Hf m w a-1+M‖<=
   256*Real.exp 1*(∑ j,‖q j-1‖^2)/(m:ℝ):=by
  exact Z1.J3 m hm q hq
 have hsum:=Zp.Lv m w a r ha hr hfar
 change ‖∑ j,(q j-1)‖<=‖∑ j,w j‖/a+S/(a*r) at hsum
 have hmean:‖M‖<=(‖∑ j,w j‖/a+S/(a*r))/(m:ℝ):=by
  dsimp [M]
  rw [RZ,Qc]
  exact div_le_div_of_nonneg_right hsum hmp.le
 have hvar:256*Real.exp 1*(∑ j,‖q j-1‖^2)/(m:ℝ)<=
   256*Real.exp 1*S/((m:ℝ)*r^2):=by
  calc
   _=(256*Real.exp 1/(m:ℝ))*(∑ j,‖q j-1‖^2):=by ring
   _<=(256*Real.exp 1/(m:ℝ))*(S/r^2):=
    RU hsq (by positivity)
   _=_:=by field_simp [RY hmp,RY hr]<;>ring
 have ht:=S3 (Hf m w a-1+M) M
 have he:(Hf m w a-1+M)-M=Hf m w a-1:=by ring
 rw [he] at ht
 dsimp [S] at hmean hvar
 linarith [ht,hrel,hmean,hvar]
abbrev I2 (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a r:ℝ) (ha:0<a) (hr:0<r) (hPa:P.eval (a:ℂ)=0)
  (hfar:∀ j,r<=‖(a:ℂ)-w j‖):
  ‖P.eval 0‖=a*(∏ j,‖(a:ℂ)-w j‖)*‖Hf m w a‖:=by
 have hN:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp m)
 have hden (j:Fin m):(a:ℂ)-w j≠0:=norm_pos_iff.mp (hr.trans_le (hfar j))
 have hderiv:P.derivative.eval (a:ℂ)≠0:=by
  rw [Z4.D8 P hP m hdeg w hw]
  apply mul_ne_zero hN
  exact Finset.prod_ne_zero_iff.mpr (fun j hj=>hden j)
 have hseg:=Zn.I8 P (a:ℂ) (-(a:ℂ)) hderiv
 simp only [add_neg_cancel,hPa,sub_zero] at hseg
 have hfun:(fun t:ℝ=>(P.derivative.roots.map fun x=>
   1+((t:ℂ)* -(a:ℂ))/((a:ℂ)-x)).prod)=
   (fun t:ℝ=>∏ j,(1-(t:ℂ)*((a:ℂ)/((a:ℂ)-w j)))):=by
  funext t
  rw [← hw,R4,Rb,QU,QY]
  apply Qw rfl
  intro j hj
  dsimp [Function.comp_def]
  ring
 rw [hfun,Z4.D8 P hP m hdeg w hw] at hseg
 have he:P.eval 0= -(a:ℂ)*(∏ j,((a:ℂ)-w j))*Hf m w a:=by
  rw [hseg]
  unfold Hf
  ring
 rw [he,S0,S0,norm_neg,Qe,RD,
  abs_of_pos ha,Qd]
abbrev I0 (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a r:ℝ) (ha:0<a) (hr:0<r) (hPa:P.eval (a:ℂ)=0)
  (hfar:∀ j,r<=‖(a:ℂ)-w j‖)
  (hJ:‖Hf m w a-1‖<=1/2):
  a/2*r^m<=‖P.eval 0‖:=by
 have hJlow:(1/2:ℝ)<=‖Hf m w a‖:=by
  have h:=norm_sub_norm_le (1:ℂ) (Hf m w a)
  rw [norm_one,norm_sub_rev] at h
  linarith [h,hJ]
 have hprod:r^m<=∏ j,‖(a:ℂ)-w j‖:=by
  have h:=Qy (s:=Finset.univ) (f:=fun _:Fin m=>r)
   (g:=fun j=>‖(a:ℂ)-w j‖) (fun j hj=>hr.le) (fun j hj=>hfar j)
  simpa using h
 rw [I2 P hP m hdeg w hw a r ha hr hPa hfar]
 calc
  _=a*(r^m)*(1/2:ℝ):=by ring
  _<=a*(∏ j,‖(a:ℂ)-w j‖)*(1/2:ℝ):=by
   exact RV (RU hprod ha.le) (by norm_num)
  _<=_:=RU hJlow (by positivity)
end Zh
namespace Zo
abbrev J8 (z:ℂ) (hz:z≠0):
  1-‖z‖^2<= -2*Real.log ‖z‖:=by
 have hp:0<‖z‖:=norm_pos_iff.mpr hz
 have h:=RC (sq_pos_of_pos hp)
 rw [Real.log_pow] at h
 norm_num only at h
 linarith
abbrev J9 (n:ℕ) (z:Fin n->ℂ) (hz:∀ i,z i≠0):
  (∑ i,(1-‖z i‖^2))<= -2*Real.log (∏ i,‖z i‖):=by
 rw [Real.log_prod (fun i hi=>norm_ne_zero_iff.mpr (hz i)),Qv]
 exact QG (fun i hi=>J8 (z i) (hz i))
abbrev FE (P:Polynomial ℂ) (hP:P.Monic)
  (n:ℕ) (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots):
  ‖P.eval 0‖=∏ i,‖z i‖:=by
 rw [(QP P).eval_eq_prod_roots_of_monic hP 0,← hz,
  R4,Rb,QU,QY,Qd]
 simp
abbrev FC (P:Polynomial ℂ) (hP:P.Monic)
  (hP0:P.eval 0≠0) (n:ℕ) (z:Fin n->ℂ)
  (hz:(List.ofFn z:Multiset ℂ)=P.roots):
  (∑ i,(1-‖z i‖^2))<= -2*Real.log ‖P.eval 0‖:=by
 have hz0 (i:Fin n):z i≠0:=by
  intro hi
  have hmem:z i∈P.roots:=by
   rw [← hz]
   simp
  apply hP0
  simpa [hi] using (Rr hmem)
 rw [FE P hP n z hz]
 exact J9 n z hz0
end Zo
namespace Z0
abbrev GI (w:ℂ):‖w‖^2=w.re^2+w.im^2:=by
 rw [← Qa,Q9]
 ring
abbrev KE (w:ℂ) (hw:‖w‖<=1):
  (w^2).re<= -(‖w‖^2)/4+
   (3/2:ℝ)*(‖(1:ℂ)-w‖^2-1)^2:=by
 have hq:0<=w.re^2+w.im^2:=by positivity
 have hq1:w.re^2+w.im^2<=1:=by
  have h:=mul_self_le_mul_self (S1 w) hw
  rw [← pow_two,GI] at h
  simpa using h
 have hfac:=RW hq (show 0<=1-(w.re^2+w.im^2) by linarith)
 have hs:=S5 ((3/2:ℝ)*(w.re^2+w.im^2)-2*w.re)
 rw [GI,GI]
 simp only [Qs,Qm,Qr,Ql,
  pow_two,Q7] at ⊢
 nlinarith [hs,hfac]
abbrev KD (a:ℝ) (ha0:0<=a) (ha1:a<=1)
  (w:ℂ) (hw:‖w‖<=1):
  (‖(1:ℂ)-w‖^2-1)^2<=
   2*(‖(a:ℂ)-w‖^2-1)^2+32*(1-a)^2:=by
 have hx: |w.re| <=1:=(Q0 w).trans hw
 have hxl: -1<=w.re:=(abs_le.mp hx).1
 have hxu:w.re<=1:=(abs_le.mp hx).2
 have hu:(1+a-2*w.re)^2<=16:=by nlinarith
 have hd:(‖(1:ℂ)-w‖^2-‖(a:ℂ)-w‖^2)^2<=
   16*(1-a)^2:=by
  have h:=RU hu (S5 (1-a))
  rw [GI,GI]
  simp only [Qs,Qm,Qh,
   Qr,Ql,Qf]
  nlinarith [h]
 have hs:=S5 ((‖(a:ℂ)-w‖^2-1)-
  (‖(1:ℂ)-w‖^2-‖(a:ℂ)-w‖^2))
 nlinarith [hd,hs]
abbrev KF (a:ℝ) (ha0:0<=a) (ha1:a<=1)
  (w:ℂ) (hw:‖w‖<=1):
  (w^2).re<= -(‖w‖^2)/4+
   3*(‖(a:ℂ)-w‖^2-1)^2+48*(1-a)^2:=by
 have h1:=KE w hw
 have h2:=KD a ha0 ha1 w hw
 nlinarith
abbrev KP (d:ℝ) (hd0:1/2<=d) (hd2:d<=2):
  (d^2-1)^2<=64*(Real.log d)^2:=by
 have hd:0<d:=by linarith
 have hab: |d^2-1| <=8* |Real.log d| :=by
  by_cases h:d<=1
  ·
   have hl:Real.log d<=0:=Real.log_nonpos (RR hd) h
   rw [abs_of_nonpos (by nlinarith:d^2-1<=0),abs_of_nonpos hl]
   have hg:=RC hd
   nlinarith [S5 (1-d)]
  ·
   have h1:1<=d:=RR (lt_of_not_ge h)
   have hl:0<=Real.log d:=Real.log_nonneg h1
   rw [abs_of_nonneg (by nlinarith:0<=d^2-1),abs_of_nonneg hl]
   have hg:=RU (Real.one_sub_inv_le_log_of_pos hd) (RR hd)
   rw [mul_sub,mul_one,mul_inv_cancel₀ (RY hd)] at hg
   have hb:=RW (show 0<=2-d by linarith) (show 0<=d-1 by linarith)
   have hh:=RW (show 0<=2-d by linarith) hl
   nlinarith [hg,hb,hh]
 have hsq:=pow_le_pow_left₀ (abs_nonneg (d^2-1)) hab 2
 norm_num [mul_pow,sq_abs] at hsq
 exact hsq
abbrev KR (ell eta:ℝ) (heta:0<=eta)
  (hlo: -eta<=ell) (hhi:ell<=1):
  ell^2<=ell+eta+eta^2:=by
 have h1:=RW (show 0<=ell+eta by linarith) (show 0<=1-ell by linarith)
 have h2:=RW heta (show 0<=ell+eta by linarith)
 nlinarith
abbrev KG (a:ℝ) (ha0:0<=a) (ha1:a<=1)
  (w:ℂ) (hw:‖w‖<=1) (hfar:1/2<=‖(a:ℂ)-w‖):
  (w^2).re<= -(‖w‖^2)/4+
   192*(Real.log ‖(a:ℂ)-w‖)^2+48*(1-a)^2:=by
 have hn:‖(a:ℂ)-w‖<=2:=by
  have h:=S3 (a:ℂ) w
  simp only [Qe,RD,abs_of_nonneg ha0] at h
  linarith
 have h1:=KF a ha0 ha1 w hw
 have h2:=KP ‖(a:ℂ)-w‖ hfar hn
 nlinarith
end Z0
namespace Zh
abbrev FK (x E:ℝ) (hx:1/2<=x) (hE:0<=E)
  (hdef:1-x<=E): -Real.log x<=2*E:=by
 have hp:0<x:=by linarith
 have hl:=Real.one_sub_inv_le_log_of_pos hp
 have hm:=RV hx hE
 have hi:x⁻¹<=1+2*E:=by
  apply (inv_le_iff_one_le_mul₀ hp).2
  nlinarith
 linarith
abbrev HY
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hm:0<m)
  (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1)
  (a e E:ℝ) (ha:1/2<=a) (ha1:a<=1)
  (he:0<=e) (he1:e<=1/2) (hE:0<=E) (hE1:E<=1/2)
  (hRoot:P.eval (a:ℂ)=0)
  (hFar:∀ j,1-e<=‖(a:ℂ)-w j‖)
  (hJ:‖Hf m w a-1‖<=E):
  (∑ j,(1-‖z j‖^2))<=4*(1-a)+4*(m:ℝ)*e+4*E∧
   (∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)<=
    2*(1-a)+2*E+(m:ℝ)*(2*e+4*e^2):=by
 have haP:0<a:=by linarith
 have hrP:0<1-e:=by linarith
 have hd (j:Fin m):0<‖(a:ℂ)-w j‖:=hrP.trans_le (hFar j)
 have hprodP:0<∏ j,‖(a:ℂ)-w j‖:=Finset.prod_pos (fun j hj=>hd j)
 have hJN:1-‖Hf m w a‖<=E:=by
  have hh:=norm_sub_norm_le (1:ℂ) (Hf m w a)
  rw [norm_one,norm_sub_rev] at hh
  linarith
 have hJlo:1/2<=‖Hf m w a‖:=by linarith
 have hJP:0<‖Hf m w a‖:=by linarith
 have hValue:=I2 P hP m hdeg w hw a (1-e) haP hrP hRoot hFar
 have hP0P:0<‖P.eval 0‖:=by rw [hValue];positivity
 have hlogs:Real.log ‖P.eval 0‖=Real.log a+
   (∑ j,Real.log ‖(a:ℂ)-w j‖)+Real.log ‖Hf m w a‖:=by
  rw [hValue,Real.log_mul (RY (RX haP hprodP)) (RY hJP),
   Real.log_mul (RY haP) (RY hprodP),Real.log_prod (fun j hj=>RY (hd j))]
 have hLa: -Real.log a<=2*(1-a):=
  FK a (1-a) ha (sub_nonneg.mpr ha1) (le_refl _)
 have hLJ: -Real.log ‖Hf m w a‖<=2*E:=
  FK _ E hJlo hE hJN
 have hPoint (j:Fin m): -2*e<=Real.log ‖(a:ℂ)-w j‖:=by
  have hh:=FK ‖(a:ℂ)-w j‖ e
   (by linarith [hFar j]) he (by linarith [hFar j])
  linarith
 have hsumlo: -2*(m:ℝ)*e<=∑ j,Real.log ‖(a:ℂ)-w j‖:=by
  have hh:=QG (s:=Finset.univ) (fun j hj=>hPoint j)
  simp only [QC,Qt,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith
 have hP0U:‖P.eval 0‖<=1:=by
  rw [Zo.FE P hP (m+1) z hz]
  have hh:=Qy (s:=Finset.univ) (f:=fun j=>‖z j‖)
   (g:=fun _=>(1:ℝ)) (fun j hj=>S1 _) (fun j hj=>hzUnit j)
  simpa using hh
 have hLogP0:Real.log ‖P.eval 0‖<=0:=Real.log_nonpos hP0P.le hP0U
 have hsumhi:(∑ j,Real.log ‖(a:ℂ)-w j‖)<=2*(1-a)+2*E:=by
  linarith
 constructor
 ·
  have hh:=Zo.FC P hP
   (norm_pos_iff.mp hP0P) (m+1) z hz
  linarith
 ·
  have hsq (j:Fin m):(Real.log ‖(a:ℂ)-w j‖)^2<=
    Real.log ‖(a:ℂ)-w j‖+(2*e+4*e^2):=by
   have hdu:‖(a:ℂ)-w j‖<=2:=by
    have hh:=S3 (a:ℂ) (w j)
    rw [Qe,RD,abs_of_pos haP] at hh
    linarith [hwUnit j]
   have hlu:Real.log ‖(a:ℂ)-w j‖<=1:=
    (RC (hd j)).trans (by linarith)
   have hh:=Z0.KR (Real.log ‖(a:ℂ)-w j‖)
    (2*e) (by positivity) (by linarith [hPoint j]) hlu
   nlinarith
  have hh:=QG (s:=Finset.univ) (fun j hj=>hsq j)
  simp only [QA,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul] at hh
  linarith
end Zh
namespace Z7
abbrev Gq (m:ℕ) (hm:0<m) (w:Fin m->ℂ):
  ‖(∑ j,w j)/(m:ℂ)‖^2<=(∑ j,‖w j‖^2)/(m:ℝ):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hn:=norm_sum_le (Finset.univ:Finset (Fin m)) w
 have hs:=pow_le_pow_left₀ (S1 (∑ j,w j)) hn 2
 have hc:=QI Finset.univ (fun j:Fin m=>‖w j‖)
  (fun _=>(1:ℝ))
 simp only [mul_one,one_pow,QC,Qt,
  Fintype.card_fin,nsmul_eq_mul] at hc
 rw [RZ,Qc,div_pow]
 apply (div_le_iff₀ (sq_pos_of_pos hp)).2
 calc
  _<=(∑ j,‖w j‖^2)*(m:ℝ):=hs.trans hc
  _=_:=by field_simp [RY hp]<;>ring
abbrev Fr
  (m:ℕ->ℕ) (hm:∀ i,0<m i) (w:∀ i,Fin (m i)->ℂ)
  (h:Tendsto (fun i=>(∑ j,‖w i j‖^2)/(m i:ℝ)) atTop (𝓝 0)):
  Tendsto (fun i=>(∑ j,w i j)/(m i:ℂ)) atTop (𝓝 0):=by
 have hs:=Real.continuous_sqrt.continuousAt.tendsto.comp h
 have hs0:Tendsto (fun i=>Real.sqrt ((∑ j,‖w i j‖^2)/(m i:ℝ)))
   atTop (𝓝 0):=by simpa only [QO,Real.sqrt_zero] using hs
 apply squeeze_zero_norm' (Eventually.of_forall (fun i=>?_)) hs0
 exact Real.le_sqrt_of_sq_le (Gq (m i) (hm i) (w i))
end Z7
namespace Zh
abbrev Hi (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a r:ℝ) (ha:0<a) (hr:0<r)
  (hfar:∀ j,r<=‖(a:ℂ)-w j‖)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)*r^2/2):
  ‖Hf m w a-1‖<=
   (‖(∑ j,w j)/(m:ℂ)‖/a)+
   ((∑ j,‖w j‖^2)/(m:ℝ))/(a*r)+
   256*Real.exp 1*((∑ j,‖w j‖^2)/(m:ℝ))/r^2:=by
 apply (Hh m hm w a r ha hr hfar hS).trans_eq
 rw [RZ,Qc]
 have hmp:(m:ℝ)≠0:=by exact_mod_cast Ro hm
 field_simp [hmp,RY ha,RY hr]
 <;>ring
end Zh
namespace Zc
abbrev Ew (P:Polynomial ℂ) (hP:P.eval 0≠0):
  (P.roots.map fun z=>z⁻¹).sum= -P.derivative.eval 0/P.eval 0:=by
 have h:=(QP P).eval_derivative_div_eval_of_ne_zero hP
 simp only [zero_sub,one_div,inv_neg] at h
 have hneg:∀ s:Multiset ℂ,
   (s.map fun z=> -z⁻¹).sum= -(s.map fun z=>z⁻¹).sum:=by
  intro s
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons z s ih=>simp [ih,add_comm]
 rw [hneg] at h
 linear_combination h
abbrev DY (s:Multiset ℂ) (z:ℂ)
  (hz:∀ w∈s,z-w≠0):
  HasDerivAt (fun x:ℂ=>(s.map fun w=>(x-w)⁻¹).sum)
   (-(s.map fun w=>((z-w)^2)⁻¹).sum) z:=by
 induction s using Multiset.induction_on with
 | empty=>simpa using (hasDerivAt_const z (0:ℂ))
 | cons w s ih=>
  have hw:=((hasDerivAt_id z).sub_const w).inv (hz w (by simp))
  have hs:=ih (fun v hv=>hz v (by simp [hv]))
  have hd: -1/(z-w)^2+ -(s.map fun v=>((z-v)^2)⁻¹).sum=
    -(((z-w)^2)⁻¹+(s.map fun v=>((z-v)^2)⁻¹).sum):=by ring
  have h:=(hw.add hs).congr_deriv hd
  simp only [R6,Rf]
  convert! h using 1<;>rfl
abbrev Ey (P:Polynomial ℂ) (hP:P.eval 0≠0):
  (P.roots.map fun z=>(z^2)⁻¹).sum=
   (P.derivative.eval 0/P.eval 0)^2-P.derivative.derivative.eval 0/P.eval 0:=by
 have hne:∀ w∈P.roots,(0:ℂ)-w≠0:=by
  intro w hw he
  apply hP
  have hw0:w=0:=by linear_combination-he
  simpa [hw0] using (Rr hw)
 have hs:=DY P.roots 0 hne
 have hrat:=(P.derivative.hasDerivAt 0).div (P.hasDerivAt 0) hP
 have hnear:∀ᶠ z in nhds (0:ℂ),P.eval z≠0:=
  (P.continuous.tendsto 0).eventually_ne hP
 have heq:(fun z:ℂ=>(P.roots.map fun w=>(z-w)⁻¹).sum)=ᶠ[nhds 0]
   (fun z:ℂ=>P.derivative.eval z/P.eval z):=by
  filter_upwards [hnear] with z hz
  simpa only [one_div] using
   ((QP P).eval_derivative_div_eval_of_ne_zero hz).symm
 have h:=(hrat.congr_of_eventuallyEq heq).unique hs
 simp only [zero_sub,neg_sq] at h
 field_simp [hP] at h ⊢
 linear_combination h
end Zc
namespace Zj
abbrev D3 {R:Type*} [CommSemiring R] (s:Multiset R) (x:R):
  (x::ₘ s).esymm 2=s.esymm 2+x*s.sum:=by
 simp only [Multiset.esymm,show 2=1+1 by rfl,Multiset.powersetCard_cons,
  R3,Multiset.sum_add,R7,
  Multiset.powersetCard_one]
 have hm:(s.map (fun t=>x*t)).sum=x*s.sum:=by
  simpa using (Rg (s:=s) (a:=x) (f:=id))
 simp [QO,hm]
abbrev KQ {R:Type*} [CommRing R] (s:Multiset R):
  (s.map fun z=>z^2).sum=s.sum^2-2*s.esymm 2:=by
 induction s using Multiset.induction_on with
 | empty=>simp [Multiset.esymm,show 2=1+1 by rfl,Multiset.powersetCard_zero_right]
 | cons x s ih=>
  rw [D3]
  simp only [R6,Rf]
  rw [ih]
  ring
abbrev FB (P:Polynomial ℂ) (hn:0<P.natDegree) (hP:P.Monic):
  P.coeff (P.natDegree-1)= -P.roots.sum:=by
 simpa [Polynomial.nextCoeff_of_natDegree_pos hn] using
  (QP P).nextCoeff_eq_neg_sum_roots_of_monic hP
abbrev FD (P:Polynomial ℂ) (hn:2<=P.natDegree) (hP:P.Monic):
  P.coeff (P.natDegree-2)=P.roots.esymm 2:=by
 have h:=(Polynomial.coeff_eq_esymm_roots_of_splits
  (QP P) (k:=P.natDegree-2) (Nat.sub_le _ _))
 have hsub:P.natDegree-(P.natDegree-2)=2:=by omega
 simpa [hsub,hP.leadingCoeff] using h
abbrev CO (P:Polynomial ℂ) (hn:2<=P.natDegree) (hP:P.Monic):
  (P.natDegree:ℂ)*P.derivative.roots.sum=
   ((P.natDegree-1:ℕ):ℂ)*P.roots.sum:=by
 have hd:0<P.derivative.natDegree:=by
  rw [Rt];omega
 have hv:=(QP P.derivative).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
 rw [Polynomial.nextCoeff_of_natDegree_pos hd,Rt,
  Rs,hP.leadingCoeff,one_mul] at hv
 have he1:P.natDegree-1-1=P.natDegree-2:=by omega
 rw [he1,Polynomial.coeff_derivative] at hv
 have he2:P.natDegree-2+1=P.natDegree-1:=by omega
 rw [he2,FB P (by omega) hP] at hv
 have hc:((P.natDegree-2:ℕ):ℂ)+1=((P.natDegree-1:ℕ):ℂ):=by
  exact_mod_cast he2
 rw [hc] at hv
 linear_combination hv
abbrev CR (P:Polynomial ℂ) (hn:3<=P.natDegree) (hP:P.Monic):
  (P.natDegree:ℂ)*P.derivative.roots.esymm 2=
   ((P.natDegree-2:ℕ):ℂ)*P.roots.esymm 2:=by
 have hdn:P.derivative.natDegree=P.natDegree-1:=Rt P
 have hd:2<=P.derivative.natDegree:=by rw [hdn];omega
 have hv:=Polynomial.coeff_eq_esymm_roots_of_splits
  (QP P.derivative) (k:=P.derivative.natDegree-2)
  (Nat.sub_le _ _)
 have hsub:P.derivative.natDegree-(P.derivative.natDegree-2)=2:=by omega
 rw [hsub,Rs,hP.leadingCoeff,one_mul] at hv
 norm_num only [neg_one_sq,mul_one] at hv
 rw [hdn,Polynomial.coeff_derivative] at hv
 have he2:P.natDegree-1-2+1=P.natDegree-2:=by omega
 rw [he2,FD P (by omega) hP] at hv
 have hc:((P.natDegree-1-2:ℕ):ℂ)+1=((P.natDegree-2:ℕ):ℂ):=by
  exact_mod_cast he2
 rw [hc] at hv
 linear_combination-hv
abbrev Kx (P:Polynomial ℂ) (hn:3<=P.natDegree)
  (hP:P.Monic):
  (P.natDegree:ℂ)^2*(P.derivative.roots.map fun w=>w^2).sum=
   (P.natDegree:ℂ)*((P.natDegree-2:ℕ):ℂ)*
    (P.roots.map fun z=>z^2).sum+P.roots.sum^2:=by
 rw [KQ,KQ]
 have hfirst:=CO P (by omega) hP
 have hsecond:=CR P hn hP
 have hN:(P.natDegree:ℂ)≠0:=by exact_mod_cast (show P.natDegree≠0 by omega)
 have hn1:((P.natDegree-1:ℕ):ℂ)=(P.natDegree:ℂ)-1:=by
  rw [Rm (by omega)];norm_num
 have hn2:((P.natDegree-2:ℕ):ℂ)=(P.natDegree:ℂ)-2:=by
  rw [Rm (by omega)];norm_num
 rw [hn1] at hfirst
 rw [hn2] at hsecond ⊢
 have hs:P.derivative.roots.sum=
   ((P.natDegree:ℂ)-1)*P.roots.sum/(P.natDegree:ℂ):=by
  apply (eq_div_iff hN).2
  linear_combination hfirst
 have he:P.derivative.roots.esymm 2=
   ((P.natDegree:ℂ)-2)*P.roots.esymm 2/(P.natDegree:ℂ):=by
  apply (eq_div_iff hN).2
  linear_combination hsecond
 rw [hs,he]
 field_simp
 <;>ring
end Zj
namespace Zu
abbrev Bj (P:Polynomial ℂ) (n:ℕ) (z:Fin n->ℂ)
  (hz:(List.ofFn z:Multiset ℂ)=P.roots):(∑ j,z j)=P.roots.sum:=by
 rw [← hz,Re,QZ]
abbrev Bi (P:Polynomial ℂ) (n:ℕ) (z:Fin n->ℂ)
  (hz:(List.ofFn z:Multiset ℂ)=P.roots):
  (∑ j,(z j)^2)=(P.roots.map (fun x=>x^2)).sum:=by
 rw [← hz,R4,Re,QU,QZ]
 rfl
abbrev Cy (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:0<m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  (∑ j,w j)/(m:ℂ)=(∑ j,z j)/((m+1:ℕ):ℂ):=by
 have hh:=Zj.CO P (by omega) hP
 rw [hdeg,show m+1-1=m by omega,
  ← Bj P (m+1) z hz,← Bj P.derivative m w hw] at hh
 have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (Ro hm)
 have hnc:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp m)
 apply (div_eq_div_iff hmc hnc).2
 linear_combination hh
abbrev Go (A B:ℂ) (D:ℝ) (h:‖A-conj B‖<=D):
  ‖B‖<=‖A‖+D:=by
 have hh:=norm_sub_norm_le (conj B) A
 rw [Qb,norm_sub_rev] at hh
 linarith
abbrev Cv (P:Polynomial ℂ) (hP:P.Monic)
  (hP0:P.eval 0≠0) (m:ℕ) (hm:0<m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzLow:∀ j,1/2<=‖z j‖) (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  ‖(∑ j,w j)/(m:ℂ)‖<=
   (2*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖)/
    ((m:ℝ)+1):=by
 have hInv:(∑ j,(z j)⁻¹)= -P.derivative.eval 0/P.eval 0:=by
  rw [← Zc.Ew P hP0,← hz,
   R4,Re,QU,QZ]
  rfl
 have hb:=Go (∑ j,(z j)⁻¹) (∑ j,z j)
  (2*(∑ j,(1-‖z j‖^2)))
  (Zc.Ly (m+1) z hzLow hzUnit)
 have hInvNorm:‖∑ j,(z j)⁻¹‖=‖P.derivative.eval 0/P.eval 0‖:=by
  rw [hInv,neg_div,norm_neg]
 rw [hInvNorm] at hb
 rw [Cy P hP m hm hdeg z hz w hw,RZ,Qc]
 simp only [Rj,Rl]
 have hn:0<=(m:ℝ)+1:=by positivity
 exact div_le_div_of_nonneg_right (by linarith:‖∑ j,z j‖<=
  2*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖) hn
abbrev K6 (P:Polynomial ℂ) (hP0:P.eval 0≠0)
  (n:ℕ) (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzLow:∀ j,1/2<=‖z j‖) (hzUnit:∀ j,‖z j‖<=1):
  ‖∑ j,(z j)^2‖<=6*(∑ j,(1-‖z j‖^2))+
   ‖P.derivative.eval 0/P.eval 0‖^2+‖P.derivative.derivative.eval 0/P.eval 0‖:=by
 have hInv:(∑ j,((z j)^2)⁻¹)=
   (P.derivative.eval 0/P.eval 0)^2-P.derivative.derivative.eval 0/P.eval 0:=by
  rw [← Zc.Ey P hP0,← hz,
   R4,Re,QU,QZ]
  rfl
 have hb:=Go (∑ j,((z j)^2)⁻¹) (∑ j,(z j)^2)
  (6*(∑ j,(1-‖z j‖^2)))
  (Zc.Lz n z hzLow hzUnit)
 have hInvNorm:‖∑ j,((z j)^2)⁻¹‖<=
   ‖P.derivative.eval 0/P.eval 0‖^2+‖P.derivative.derivative.eval 0/P.eval 0‖:=by
  rw [hInv]
  calc
   _<=‖(P.derivative.eval 0/P.eval 0)^2‖+
     ‖P.derivative.derivative.eval 0/P.eval 0‖:=S3 _ _
   _=_:=congrArg (fun x:ℝ=>x+‖P.derivative.derivative.eval 0/P.eval 0‖)
    (Complex.norm_pow (P.derivative.eval 0/P.eval 0) 2)
 linarith
abbrev GU (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  (∑ j,(w j)^2)/(m:ℂ)=
   (((m-1:ℕ):ℂ)/(m:ℂ))*((∑ j,(z j)^2)/((m+1:ℕ):ℂ))+
   (((∑ j,w j)/(m:ℂ))^2)/(m:ℂ):=by
 have hh:=Zj.Kx P (by omega) hP
 rw [hdeg,show m+1-2=m-1 by omega,
  ← Bi P (m+1) z hz,
  ← Bi P.derivative m w hw,
  ← Bj P (m+1) z hz] at hh
 rw [Cy P hP m (by omega) hdeg z hz w hw]
 have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hnc:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp m)
 field_simp [hmc,hnc]
 linear_combination hh
abbrev Cz (P:Polynomial ℂ) (hP:P.Monic)
  (hP0:P.eval 0≠0) (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzLow:∀ j,1/2<=‖z j‖) (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  ‖(∑ j,(w j)^2)/(m:ℂ)‖<=
   (6*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖^2+
    ‖P.derivative.derivative.eval 0/P.eval 0‖)/((m:ℝ)+1)+
   ((∑ j,‖w j‖^2)/(m:ℝ))/(m:ℝ):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast (show 0<m by omega)
 have hn:(0:ℝ)<(m:ℝ)+1:=by positivity
 have hcoef:‖((m-1:ℕ):ℂ)/(m:ℂ)‖<=1:=by
  rw [RZ,Qc,Qc]
  apply (div_le_iff₀ hp).2
  simp only [one_mul]
  exact_mod_cast Nat.sub_le m 1
 have hMean:=Z7.Gq m (by omega) w
 have hRoot:=K6 P hP0 (m+1) z hz hzLow hzUnit
 have hRootDiv:‖(∑ j,(z j)^2)/((m+1:ℕ):ℂ)‖<=
   (6*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖^2+
    ‖P.derivative.derivative.eval 0/P.eval 0‖)/((m:ℝ)+1):=by
  rw [RZ,Qc]
  simp only [Rj,Rl]
  exact div_le_div_of_nonneg_right hRoot hn.le
 rw [GU P hP m hm hdeg z hz w hw]
 calc
  _<=‖((m-1:ℕ):ℂ)/(m:ℂ)*
    ((∑ j,(z j)^2)/((m+1:ℕ):ℂ))‖+
    ‖(((∑ j,w j)/(m:ℂ))^2)/(m:ℂ)‖:=norm_add_le _ _
  _=‖((m-1:ℕ):ℂ)/(m:ℂ)‖*
    ‖(∑ j,(z j)^2)/((m+1:ℕ):ℂ)‖+
    ‖(∑ j,w j)/(m:ℂ)‖^2/(m:ℝ):=by
   simp only [S0,RZ,Complex.norm_pow,Qc]
  _<=‖(∑ j,(z j)^2)/((m+1:ℕ):ℂ)‖+
    ((∑ j,‖w j‖^2)/(m:ℝ))/(m:ℝ):=by
   have h1:=RV hcoef
    (S1 ((∑ j,(z j)^2)/((m+1:ℕ):ℂ)))
   have h2:=div_le_div_of_nonneg_right hMean hp.le
   linarith
  _<=_:=RO hRootDiv (le_refl _)
end Zu
namespace Zf
abbrev Gh {ι:Type*} [DecidableEq ι] (s:Finset ι) (z:ι->ℂ)
  (i:ι) (hi:i∈s) (j:ι) (hj:j∈s.erase i):
  ‖∏ k∈(s.erase i).erase j,z k‖<=
   Real.exp (1+((∑ k∈s,‖z k‖^2)-(s.card:ℝ))/2):=by
 apply (Z1.Gz ((s.erase i).erase j) z).trans
 apply Real.exp_le_exp.mpr
 have h1:=QF s (fun k=>(‖z k‖^2-1)) hi
 have h2:=QF (s.erase i) (fun k=>(‖z k‖^2-1)) hj
 have he:(∑ k∈s,(‖z k‖^2-1))=(∑ k∈s,‖z k‖^2)-(s.card:ℝ):=by
  simp [QM]
 rw [he] at h1
 nlinarith [h1,h2,S5 ‖z i‖,S5 ‖z j‖]
abbrev GA {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (hs:2<=s.card) (z:ι->ℂ):
  ‖∏ k∈s,z k‖<=
   Real.exp (1+((∑ k∈s,‖z k‖^2)-(s.card:ℝ))/2)*
    (∑ k∈s,‖z k‖^2)/((s.card:ℝ)-1):=by
 let B:ℝ:=Real.exp (1+((∑ k∈s,‖z k‖^2)-(s.card:ℝ))/2)
 have hB:0<=B:=(Rz _).le
 have hp (i:ι) (hi:i∈s) (j:ι) (hj:j∈s.erase i):
   ‖∏ k∈s,z k‖<=B*‖z i‖*‖z j‖:=by
  have he:(∏ k∈s,z k)=z i*z j*(∏ k∈(s.erase i).erase j,z k):=by
   rw [← Finset.mul_prod_erase s z hi,← Finset.mul_prod_erase (s.erase i) z hj]
   ring
  rw [he,S0,S0]
  have h:=Gh s z i hi j hj
  have hh:=RU h (RW (S1 (z i)) (S1 (z j)))
  change _<=B*‖z i‖*‖z j‖
  dsimp [B] at*
  nlinarith [hh]
 have hsum:=QG (s:=s) (fun i hi=>
  QG (s:=s.erase i) (fun j hj=>hp i hi j hj))
 have hmajor:(∑ i∈s,∑ j∈s.erase i,B*‖z i‖*‖z j‖)<=
   ∑ i∈s,∑ j∈s,B*‖z i‖*‖z j‖:=by
  apply QG
  intro i hi
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
  intro j hj hj'
  positivity
 have hfull:(∑ i∈s,∑ j∈s,B*‖z i‖*‖z j‖)=B*(∑ i∈s,‖z i‖)^2:=by
  simp_rw [← Qv]
  rw [← QH,← Qv]
  ring
 have hinner (i:ι) (hi:i∈s):
   (∑ j∈s.erase i,‖∏ k∈s,z k‖)=((s.card-1:ℕ):ℝ)*‖∏ k∈s,z k‖:=by
  rw [QC,Finset.card_erase_of_mem hi,nsmul_eq_mul]
 have hcount:(∑ i∈s,∑ j∈s.erase i,‖∏ k∈s,z k‖)=
   (s.card:ℝ)*((s.card-1:ℕ):ℝ)*‖∏ k∈s,z k‖:=by
  calc
   _=∑ i∈s,((s.card-1:ℕ):ℝ)*‖∏ k∈s,z k‖:=
    QB rfl (fun i hi=>hinner i hi)
   _=_:=by rw [QC,nsmul_eq_mul];ring
 have hcs:=QI s (fun i=>‖z i‖) (fun _=>(1:ℝ))
 simp only [mul_one,one_pow,QC,nsmul_eq_mul,mul_one] at hcs
 have h:=hsum.trans hmajor
 rw [hfull,hcount] at h
 have hcsB:=RU hcs hB
 have hNat:1<=s.card:=Nat.le_trans (by decide:1<=2) hs
 have hcard:(0:ℝ)<s.card:=by exact_mod_cast (Nat.lt_of_lt_of_le (by decide:0<2) hs)
 have hcard1:(0:ℝ)<(s.card:ℝ)-1:=by
  have hh:(1:ℝ)<s.card:=by exact_mod_cast hs
  linarith
 rw [Rm hNat,Rl] at h
 apply (le_div_iff₀ hcard1).2
 apply (mul_le_mul_iff_right₀ hcard).mp
 dsimp [B] at*
 nlinarith [h,hcsB]
abbrev GB (m:ℕ) (hm:2<=m) (z:Fin m->ℂ)
  (kappa:ℝ) (hk0:0<=kappa) (hk:kappa<=1/2)
  (hS:(∑ j,‖z j‖^2)<=(m:ℝ)*kappa):
  ‖∏ j,z j‖<=2*Real.exp 1*kappa*Real.exp (-(m:ℝ)/4):=by
 have hbase:=GA (Finset.univ:Finset (Fin m)) (by simpa using hm) z
 simp only [Qt,Fintype.card_fin] at hbase
 have hmR:(2:ℝ)<=m:=by exact_mod_cast hm
 have hm1:(0:ℝ)<(m:ℝ)-1:=by linarith
 have hmean:(∑ j,‖z j‖^2)/((m:ℝ)-1)<=2*kappa:=by
  apply (div_le_iff₀ hm1).2
  have h:=RW (show 0<=(m:ℝ)-2 by linarith) hk0
  nlinarith [hS,h]
 have hexp:Real.exp (1+((∑ j,‖z j‖^2)-(m:ℝ))/2)<=
   Real.exp (1-(m:ℝ)/4):=by
  apply Real.exp_le_exp.mpr
  have hh:=RU hk (Rk m:(0:ℝ)<=m)
  nlinarith [hh,hS]
 have h:=mul_le_mul hexp hmean
  (div_nonneg (QK (fun j hj=>S5 _)) hm1.le) (Rz _).le
 have he:Real.exp (1-(m:ℝ)/4)=Real.exp 1*Real.exp (-(m:ℝ)/4):=by
  rw [← Rv]
  congr 1
  ring
 rw [he] at h
 have hb:Real.exp (1+((∑ j,‖z j‖^2)-(m:ℝ))/2)*
   (∑ j,‖z j‖^2)/((m:ℝ)-1)=
   Real.exp (1+((∑ j,‖z j‖^2)-(m:ℝ))/2)*
    ((∑ j,‖z j‖^2)/((m:ℝ)-1)):=by ring
 rw [hb] at hbase
 exact hbase.trans (by nlinarith [h])
abbrev Gj (m:ℕ) (hm:4<=m) (z:Fin m->ℂ)
  (kappa:ℝ) (hk0:0<=kappa) (hk:kappa<=1/2)
  (hS:(∑ j,‖z j‖^2)<=(m:ℝ)*kappa) (i:Fin m):
  ‖∏ j∈Finset.univ.erase i,z j‖<=
   2*Real.exp (3/2:ℝ)*kappa*Real.exp (-(m:ℝ)/4):=by
 have hcard:(Finset.univ.erase i:Finset (Fin m)).card=m-1:=by simp
 have hsize:2<=(Finset.univ.erase i:Finset (Fin m)).card:=by rw [hcard];omega
 have hbase:=GA (Finset.univ.erase i) hsize z
 rw [hcard] at hbase
 have hmR:(4:ℝ)<=m:=by exact_mod_cast hm
 have hcast:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by
  rw [Rm (by omega:1<=m),Rl]
 rw [hcast] at hbase
 have hden:(0:ℝ)<(m:ℝ)-2:=by linarith
 have hS':(∑ j∈Finset.univ.erase i,‖z j‖^2)<=(m:ℝ)*kappa:=by
  apply RS _ hS
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
   (fun j hj hj'=>S5 _)
 have hmean:(∑ j∈Finset.univ.erase i,‖z j‖^2)/((m:ℝ)-2)<=2*kappa:=by
  apply (div_le_iff₀ hden).2
  have hh:=RW (show 0<=(m:ℝ)-4 by linarith) hk0
  nlinarith [hS',hh]
 have hexp:Real.exp (1+((∑ j∈Finset.univ.erase i,‖z j‖^2)-((m:ℝ)-1))/2)<=
   Real.exp ((3/2:ℝ)-(m:ℝ)/4):=by
  apply Real.exp_le_exp.mpr
  have hh:=RU hk (Rk m:(0:ℝ)<=m)
  nlinarith [hS',hh]
 have hden':((m:ℝ)-1)-1=(m:ℝ)-2:=by ring
 rw [hden'] at hbase
 have hh:=mul_le_mul hexp hmean
  (div_nonneg (QK (fun j hj=>S5 _)) hden.le) (Rz _).le
 have he:Real.exp ((3/2:ℝ)-(m:ℝ)/4)=
   Real.exp (3/2:ℝ)*Real.exp (-(m:ℝ)/4):=by
  rw [← Rv]
  congr 1
  ring
 rw [he] at hh
 have hrewrite:Real.exp (1+((∑ j∈Finset.univ.erase i,‖z j‖^2)-((m:ℝ)-1))/2)*
   (∑ j∈Finset.univ.erase i,‖z j‖^2)/((m:ℝ)-2)=
   Real.exp (1+((∑ j∈Finset.univ.erase i,‖z j‖^2)-((m:ℝ)-1))/2)*
    ((∑ j∈Finset.univ.erase i,‖z j‖^2)/((m:ℝ)-2)):=by ring
 rw [hrewrite] at hbase
 exact hbase.trans (by nlinarith [hh])
end Zf
namespace Zf
abbrev Dd (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots):
  P.derivative.derivative.eval 0=((m+1:ℕ):ℂ)*
   (∑ i,∏ j∈Finset.univ.erase i,(-w j)):=by
 have h:=(HasDerivAt.fun_finsetProd (u:=Finset.univ)
  (fun j hj=>(hasDerivAt_id (0:ℂ)).sub_const (w j))).const_mul (((m+1:ℕ):ℂ))
 have heq:(fun x:ℂ=>((m+1:ℕ):ℂ)*∏ j,(x-w j))=
   (fun x:ℂ=>P.derivative.eval x):=by
  funext x
  exact (Z4.D8 P hP m hdeg w hw x).symm
 have hh:HasDerivAt (fun x:ℂ=>P.derivative.eval x)
   (((m+1:ℕ):ℂ)*(∑ i,∏ j∈Finset.univ.erase i,(-w j))) 0:=by
  rw [← heq]
  convert! h using 1<;>simp [smul_eq_mul]
 exact (P.derivative.hasDerivAt 0).unique hh
abbrev DD (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:4<=m) (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (kappa:ℝ) (hk0:0<=kappa) (hk:kappa<=1/2)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)*kappa):
  ‖P.derivative.eval 0‖<=((m+1:ℕ):ℝ)*
   (2*Real.exp 1*kappa*Real.exp (-(m:ℝ)/4)):=by
 have hp:=GB m (by omega) (fun j=> -w j) kappa hk0 hk
  (by simpa using hS)
 rw [Z4.D8 P hP m hdeg w hw,
  S0,Qc]
 simp only [zero_sub]
 exact RU hp (Rk (m+1))
abbrev Kw (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:4<=m) (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (kappa:ℝ) (hk0:0<=kappa) (hk:kappa<=1/2)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)*kappa):
  ‖P.derivative.derivative.eval 0‖<=((m+1:ℕ):ℝ)*(m:ℝ)*
   (2*Real.exp (3/2:ℝ)*kappa*Real.exp (-(m:ℝ)/4)):=by
 have hp (i:Fin m):=Gj m hm
  (fun j=> -w j) kappa hk0 hk (by simpa using hS) i
 rw [Dd P hP m hdeg w hw,S0,Qc]
 have hs:‖∑ i,∏ j∈Finset.univ.erase i,(-w j)‖<=
   (m:ℝ)*(2*Real.exp (3/2:ℝ)*kappa*Real.exp (-(m:ℝ)/4)):=by
  calc
   _<=∑ i,‖∏ j∈Finset.univ.erase i,(-w j)‖:=norm_sum_le _ _
   _<=∑ _i:Fin m,(2*Real.exp (3/2:ℝ)*kappa*Real.exp (-(m:ℝ)/4)):=
    QG (fun i hi=>hp i)
   _=_:=by simp
 have hh:=RU hs (Rk (m+1):(0:ℝ)<=((m+1:ℕ):ℝ))
 nlinarith [hh]
end Zf
namespace Zf
abbrev IU (X Y K t:ℝ) (hK:0<=K)
  (hX:X<=K*Real.exp (-t/4)) (hY:Real.exp (-t/16)/4<=Y):
  X/Y<=4*K*Real.exp (-3*t/16):=by
 have hp:0<Y:=(RQ (Rz _) (by norm_num)).trans_le hY
 have hExp:Real.exp (-t/4)=Real.exp (-3*t/16)*Real.exp (-t/16):=by
  rw [← Rv]
  congr 1
  ring
 rw [hExp] at hX
 have hh:=RU hY
  (show 0<=4*K*Real.exp (-3*t/16) by positivity)
 apply (div_le_iff₀ hp).2
 nlinarith
abbrev GS
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hm:4<=m)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (kappa:ℝ) (hk0:0<=kappa) (hk:kappa<=1/2)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)*kappa)
  (hP0:Real.exp (-(m:ℝ)/16)/4<=‖P.eval 0‖):
  ‖P.derivative.eval 0/P.eval 0‖/((m:ℝ)+1)<=
   8*Real.exp 1*kappa*Real.exp (-3*(m:ℝ)/16)∧
  ‖P.derivative.derivative.eval 0/P.eval 0‖/((m:ℝ)+1)<=
   8*Real.exp (3/2:ℝ)*(m:ℝ)*kappa*Real.exp (-3*(m:ℝ)/16):=by
 have hn:0<(m:ℝ)+1:=by positivity
 have hF:=DD P hP m hm hdeg w hw kappa hk0 hk hS
 have hG:=Kw P hP m hm hdeg w hw kappa hk0 hk hS
 simp only [Rj,Rl] at hF hG
 have hF':‖P.derivative.eval 0‖<=
   (((m:ℝ)+1)*2*Real.exp 1*kappa)*Real.exp (-(m:ℝ)/4):=by
  nlinarith
 have hG':‖P.derivative.derivative.eval 0‖<=
   (((m:ℝ)+1)*(m:ℝ)*2*Real.exp (3/2:ℝ)*kappa)*
    Real.exp (-(m:ℝ)/4):=by nlinarith
 have h1:=IU _ _ _ _ (by positivity) hF' hP0
 have h2:=IU _ _ _ _ (by positivity) hG' hP0
 constructor
 ·
  rw [RZ]
  apply (div_le_iff₀ hn).2
  nlinarith
 ·
  rw [RZ]
  apply (div_le_iff₀ hn).2
  nlinarith
abbrev CF (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (b:ℝ) (hb:0<b):
  Tendsto (fun i=>((m i:ℝ)+1)*Real.exp (-b*(m i:ℝ))) atTop (𝓝 0):=by
 have hx:Tendsto (fun i=>b*(m i:ℝ)) atTop atTop:=Tendsto.const_mul_atTop hb hm
 have h1:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
 have h2:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
 have hh:=((S7 (x:=b⁻¹)).mul h1).add h2
 have heq (i:ℕ):b⁻¹*((b*(m i:ℝ))^1*Real.exp (-(b*(m i:ℝ))))+
   Real.exp (-(b*(m i:ℝ)))=((m i:ℝ)+1)*Real.exp (-b*(m i:ℝ)):=by
  simp only [pow_one,neg_mul]
  field_simp [RY hb]
  <;>ring
 have hh0:Tendsto (fun i=>b⁻¹*((b*(m i:ℝ))^1*Real.exp (-(b*(m i:ℝ))))+
   Real.exp (-(b*(m i:ℝ)))) atTop (𝓝 0):=by
  simpa only [QO,mul_zero,zero_add] using hh
 exact hh0.congr' (Eventually.of_forall heq)
end Zf
namespace Zt
abbrev CT (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)/16)
  (z:ℂ) (hz:‖z‖<=1/2):
  ‖P.derivative.eval z‖<=((m+1:ℕ):ℝ)*Real.exp (-3*(m:ℝ)/16):=by
 have hp (j:Fin m):‖z-w j‖^2<=2*‖z‖^2+2*‖w j‖^2:=by
  have h:=S3 z (w j)
  nlinarith [S1 (z-w j),S1 z,S1 (w j),S5 (‖z‖-‖w j‖)]
 have hs:=QG (s:=Finset.univ) (fun j hj=>hp j)
 simp only [QA,← Qv,QC,
  Qt,Fintype.card_fin,nsmul_eq_mul] at hs
 have hnorm2:‖z‖^2<=1/4:=by nlinarith [S1 z]
 have hzmul:=RU hnorm2 (show 0<=2*(m:ℝ) by positivity)
 have he:((∑ j,(‖z-w j‖^2-1))/2)<= -3*(m:ℝ)/16:=by
  rw [QM]
  simp only [QC,Qt,Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith [hs,hS,hzmul]
 have hprod:=(Z1.Gz Finset.univ (fun j=>z-w j)).trans
  (Real.exp_le_exp.mpr he)
 rw [Z4.D8 P hP m hdeg w hw,
  S0,Qc]
 exact RU hprod (Rk (m+1))
abbrev Gd (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hS:(∑ j,‖w j‖^2)<=(m:ℝ)/16)
  (hP0:((m+1:ℕ):ℝ)/2*Real.exp (-3*(m:ℝ)/16)<‖P.eval 0‖)
  (z:ℂ) (hz:‖z‖<=1/2):P.eval z≠0:=by
 let C:ℝ:=((m+1:ℕ):ℝ)*Real.exp (-3*(m:ℝ)/16)
 have hI:‖∫ t:ℝ in (0:ℝ)..1,P.derivative.eval ((t:ℂ)*z)‖<=C:=by
  have hb (t:ℝ) (ht:t∈Set.uIoc (0:ℝ) 1):‖P.derivative.eval ((t:ℂ)*z)‖<=C:=by
   have ht':t∈Set.Ioc (0:ℝ) 1:=by
    simpa only [Set.uIoc_of_le (show (0:ℝ)<=1 by norm_num)] using ht
   have htn:‖(t:ℂ)‖=t:=by simp [Qe,RD,abs_of_pos ht'.1]
   apply CT P hP m hdeg w hw hS
   rw [S0,htn]
   have hh:=RV ht'.2 (S1 z)
   nlinarith [hh,hz]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
   (f:=fun t:ℝ=>P.derivative.eval ((t:ℂ)*z)) (C:=C) hb
  simpa using h
 intro hzero
 have hseg:=Zn.I7 P 0 z
 simp only [zero_add,hzero,zero_sub] at hseg
 have hn:=congrArg norm hseg
 simp only [norm_neg,S0] at hn
 have hupper:‖P.eval 0‖<=(1/2:ℝ)*C:=by
  rw [hn]
  exact mul_le_mul hz hI (S1 _) (by norm_num)
 dsimp [C] at hupper
 nlinarith [hupper,hP0]
end Zt
namespace Z0
abbrev Bn (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a:ℝ) (ha0:0<=a) (ha1:a<=1)
  (hw:∀ j,‖w j‖<=1) (hfar:∀ j,1/2<=‖(a:ℂ)-w j‖):
  ((∑ j,‖w j‖^2)/(m:ℝ))/4<=
   ‖(∑ j,(w j)^2)/(m:ℂ)‖+
    192*((∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)/(m:ℝ))+48*(1-a)^2:=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have hh:=QG (s:=Finset.univ) (fun j hj=>
  KG a ha0 ha1 (w j) (hw j) (hfar j))
 simp only [QA,QJ,← QE,
  ← Qv,QC,Qt,Fintype.card_fin,nsmul_eq_mul,
  ← Qo] at hh
 have hr:=Qn (-(∑ j,(w j)^2))
 simp only [Q8,norm_neg] at hr
 have hraw:(∑ j,‖w j‖^2)/4<=‖∑ j,(w j)^2‖+
   192*(∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)+(m:ℝ)*(48*(1-a)^2):=by
  linarith
 have hdiv:=div_le_div_of_nonneg_right hraw hp.le
 rw [RZ,Qc]
 calc
  _=((∑ j,‖w j‖^2)/4)/(m:ℝ):=by ring
  _<=(‖∑ j,(w j)^2‖+192*(∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)+
    (m:ℝ)*(48*(1-a)^2))/(m:ℝ):=hdiv
  _=_:=by field_simp [RY hp]<;>ring
abbrev Bl (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a c:ℝ) (ha0:0<=a) (ha1:a<=1) (hc:0<=c)
  (hsmall:c*(1-a)<=1/2)
  (hfar:∀ j,1-c*a*(1-a)<=‖(a:ℂ)-w j‖):
  1-a<=(∑ j,‖w j‖^2)/(m:ℝ)+
   2*‖(∑ j,w j)/(m:ℂ)‖+2*c*(1-a):=by
 have hp:(0:ℝ)<m:=by exact_mod_cast hm
 have he:0<=c*(1-a):=RW hc (sub_nonneg.mpr ha1)
 have hca:=RV ha1 he
 have hpoint (j:Fin m):1-2*c*(1-a)<=‖(a:ℂ)-w j‖^2:=by
  have hf:1-c*(1-a)<=‖(a:ℂ)-w j‖:=by nlinarith [hfar j,hca]
  have hh:=mul_self_le_mul_self (show 0<=1-c*(1-a) by linarith) hf
  nlinarith [S5 (c*(1-a))]
 have hsum:=QG (s:=Finset.univ) (fun j hj=>hpoint j)
 simp_rw [Z3.CV] at hsum
 simp only [QA,QM,← Qv,
  QC,Qt,Fintype.card_fin,nsmul_eq_mul,
  ← Qo] at hsum
 have hr:=Qn (-(∑ j,w j))
 simp only [Q8,norm_neg] at hr
 have hr2:=RU hr (show 0<=2*a by positivity)
 have hrU:=RV ha1 (show 0<=2*‖∑ j,w j‖ by positivity)
 have haSq:a^2<=a:=by nlinarith [RW ha0 (sub_nonneg.mpr ha1)]
 have haM:=RU haSq hp.le
 have hraw:(1-a)*(m:ℝ)<=(∑ j,‖w j‖^2)+
   2*‖∑ j,w j‖+2*c*(1-a)*(m:ℝ):=by nlinarith
 rw [RZ,Qc]
 have heq:(∑ j,‖w j‖^2)/(m:ℝ)+2*(‖∑ j,w j‖/(m:ℝ))+
   2*c*(1-a)=
   ((∑ j,‖w j‖^2)+2*‖∑ j,w j‖+2*c*(1-a)*(m:ℝ))/(m:ℝ):=by
  field_simp [RY hp]
  <;>ring
 rw [heq]
 exact (le_div_iff₀ hp).mpr hraw
end Z0
namespace Zh
abbrev JJ (delta k mu D S L eps:ℝ)
  (hd:0<delta) (hk:0<=k) (hm:0<=mu) (hD0:0<=D)
  (hS0:0<=S) (hL0:0<=L) (he:0<=eps) (he1:eps<=1/10000)
  (hdSmall:delta<=eps)
  (hD:D<=eps*(delta+mu+k))
  (hMu:mu<=2*D+eps*k)
  (hS:S<=6*D+eps*k)
  (hL:L<=eps*(delta+mu+k))
  (hGeometry:k/4<=S+192*L+48*delta^2)
  (hExclusion:delta<=k+2*mu+2*eps*delta):False:=by
 let t:ℝ:=delta+k
 have ht:0<t:=by dsimp [t];linarith
 have hkt:k<=t:=by dsimp [t];linarith
 have hdt:delta<=t:=by dsimp [t];linarith
 have hEk:=RU hkt he
 have hEd:=RU hdt he
 have hEt:=RV he1 ht.le
 have hHalf:2*eps*mu<=mu/2:=by
  have hh:=RV he1 hm
  nlinarith
 have hMuSmall:mu<=6*eps*t:=by
  have hh:D<=eps*(t+mu):=by dsimp [t];nlinarith [hD]
  nlinarith
 have hMuT:mu<=t:=by nlinarith
 have hEmu:=RU hMuT he
 have hDsmall:D<=2*eps*t:=by
  have hh:D<=eps*(t+mu):=by dsimp [t];nlinarith [hD]
  nlinarith
 have hLsmall:L<=2*eps*t:=by
  have hh:L<=eps*(t+mu):=by dsimp [t];nlinarith [hL]
  nlinarith
 have hSsmall:S<=13*eps*t:=by nlinarith
 have hdSq:delta^2<=eps*delta:=by
  have hh:=RV hdSmall hd.le
  nlinarith
 have hkSmall:k<=1780*eps*t:=by nlinarith
 have hdBound:delta<=k+14*eps*t:=by nlinarith
 dsimp [t] at ht hEt hkSmall hdBound
 nlinarith
abbrev Io (mu k a r:ℝ) (hm:0<=mu) (hk:0<=k)
  (ha:1/2<=a) (hr:1/2<=r):
  mu/a+k/(a*r)+256*Real.exp 1*k/r^2<=
   2*mu+(4+1024*Real.exp 1)*k:=by
 have haP:0<a:=by linarith
 have hrP:0<r:=by linarith
 have hAr:1/4<=a*r:=by
  have hh:=mul_le_mul ha hr (by norm_num:(0:ℝ)<=1/2) (by linarith:0<=a)
  nlinarith
 have hR2:1/4<=r^2:=by
  have hh:=mul_self_le_mul_self (by norm_num:(0:ℝ)<=1/2) hr
  nlinarith
 have h1:mu/a<=2*mu:=by
  apply (div_le_iff₀ haP).2
  have hh:=RU ha hm
  nlinarith
 have h2:k/(a*r)<=4*k:=by
  apply (div_le_iff₀ (RX haP hrP)).2
  have hh:=RU hAr hk
  nlinarith
 have h3:256*Real.exp 1*k/r^2<=1024*Real.exp 1*k:=by
  apply (div_le_iff₀ (sq_pos_of_pos hrP)).2
  have hh:=RU hR2
   (show 0<=1024*Real.exp 1*k by positivity)
  nlinarith
 linarith
abbrev J2 (m delta k mu c e E K R L:ℝ)
  (hm:0<m) (hd:0<=delta) (hk:0<=k) (hmu:0<=mu)
  (hc:0<=c) (he:0<=e) (he1:e<=1) (hK:0<=K)
  (heBound:e<=c*delta) (hE:E<=2*mu+K*k)
  (hR:R<=4*delta+4*m*e+4*E)
  (hL:L<=2*delta+2*E+m*(2*e+4*e^2)):
  R/(m+1)<=((12+4*K)/m+6*c)*(delta+mu+k)∧
  L/m<=((12+4*K)/m+6*c)*(delta+mu+k):=by
 let T:ℝ:=delta+mu+k
 let A:ℝ:=(12+4*K)/m+6*c
 have hT:0<=T:=by dsimp [T];positivity
 have hA:0<=A:=by dsimp [A];positivity
 have hdT:delta<=T:=by dsimp [T];linarith
 have hE2:e^2<=e:=by nlinarith [RW he (sub_nonneg.mpr he1)]
 have hP1:4*delta+4*E<=(12+4*K)*T:=by
  dsimp [T]
  nlinarith [RW hK hd,RW hK hmu]
 have hP2:2*delta+2*E<=(12+4*K)*T:=by
  dsimp [T]
  nlinarith [RW hK hd,RW hK hmu,RW hK hk]
 have hD1:=RU heBound (show 0<=4*m by positivity)
 have hD2:=RU hdT (show 0<=6*c*m by positivity)
 have hL1:=RU heBound (show 0<=6*m by positivity)
 have hcmD:0<=c*m*delta:=by positivity
 have hRraw:R<=(12+4*K)*T+6*c*T*m:=by nlinarith
 have hLraw:L<=(12+4*K)*T+6*c*T*m:=by
  have hh:=RU hE2 (show 0<=4*m by positivity)
  nlinarith
 have hEq:(12+4*K)*T+6*c*T*m=A*T*m:=by
  dsimp [A]
  field_simp [RY hm]
  <;>ring
 rw [hEq] at hRraw hLraw
 have hRN:R<=A*T*(m+1):=by nlinarith [RW hA hT]
 constructor
 ·
  exact (div_le_iff₀ (by linarith:0<m+1)).mpr hRN
 ·
  exact (div_le_iff₀ hm).mpr hLraw
abbrev KT (t k q1 q2 K1 K2 g F:ℝ)
  (ht:0<t) (hk:0<=k) (hk1:k<=1)
  (hq1:0<=q1) (hK1:0<=K1) (hK2:0<=K2)
  (hg:0<=g) (hF:0<=F) (hgF:g<=F) (hg2F:g^2<=F)
  (h1:q1/(t+1)<=K1*k*g)
  (h2:q2/(t+1)<=K2*t*k*g):
  (q1^2+q2)/(t+1)+k/t<=
   ((K1^2+K2)*(t+1)*F+t⁻¹)*k:=by
 have hn:0<t+1:=by linarith
 have h1r:=(div_le_iff₀ hn).mp h1
 have hk2:k^2<=k:=by nlinarith [RW hk (sub_nonneg.mpr hk1)]
 have hs:=pow_le_pow_left₀ hq1 h1r 2
 have hs':q1^2<=K1^2*k*F*(t+1)^2:=by
  calc
   _<=(K1*k*g*(t+1))^2:=hs
   _=K1^2*k^2*g^2*(t+1)^2:=by ring
   _<=_:=by gcongr
 have hFirst:q1^2/(t+1)<=K1^2*k*F*(t+1):=by
  apply (div_le_iff₀ hn).2
  nlinarith
 have hSecond:q2/(t+1)<=K2*(t+1)*k*F:=by
  apply h2.trans
  gcongr
  linarith
 calc
  _=q1^2/(t+1)+q2/(t+1)+k/t:=by rw [add_div]
  _<=K1^2*k*F*(t+1)+K2*(t+1)*k*F+k/t:=
   RO (RO hFirst hSecond) (le_refl _)
  _=_:=by rw [div_eq_mul_inv];ring
end Zh
namespace Zh
def Cp (m:ℕ) (w:Fin m->ℂ):ℝ:=
 (∑ j,‖w j‖^2)/(m:ℝ)
def Cs (m:ℕ) (w:Fin m->ℂ):ℝ:=
 ‖(∑ j,w j)/(m:ℂ)‖
def Hd (m:ℕ) (w:Fin m->ℂ) (a r:ℝ):ℝ:=
 Cs m w/a+Cp m w/(a*r)+
  256*Real.exp 1*Cp m w/r^2
def C0:ℝ:=4+1024*Real.exp 1
def IX (m:ℕ) (c:ℝ):ℝ:=(12+4*C0)/(m:ℝ)+6*c
def DB (m:ℕ):ℝ:=
 8*Real.exp 1*Real.exp (-3*(m:ℝ)/16)
def Ku (m:ℕ):ℝ:=
 ((8*Real.exp 1)^2+8*Real.exp (3/2:ℝ))*((m:ℝ)+1)*
  Real.exp (-(m:ℝ)/16)+(m:ℝ)⁻¹
abbrev G5
  (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ) (hm:4<=m)
  (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hwUnit:∀ j,‖w j‖<=1)
  (a c:ℝ) (ha:1/2<=a) (ha1:a<1) (hc:0<=c)
  (hRoot:P.eval (a:ℂ)=0)
  (hFar:∀ j,1-c*a*(1-a)<=‖(a:ℂ)-w j‖)
  (hRhalf:1/2<=1-c*a*(1-a))
  (hRexp:Real.exp (-1/16:ℝ)<=1-c*a*(1-a))
  (hk:Cp m w<=1/16)
  (hErr:Hd m w a (1-c*a*(1-a))<=1/2)
  (hDelta:1-a<=1/10000) (hcSmall:c<=1/10000)
  (hRadial:IX m c<=1/10000)
  (hFirst:DB m<=1/10000) (hSecond:Ku m<=1/10000)
  (hDegree:((m:ℝ)+1)*Real.exp (-(m:ℝ)/8)<1/2):False:=by
 let delta:ℝ:=1-a
 let k:ℝ:=Cp m w
 let mu:ℝ:=Cs m w
 let e:ℝ:=c*a*(1-a)
 let r:ℝ:=1-e
 let E:ℝ:=Hd m w a r
 let D:ℝ:=(∑ j,(1-‖z j‖^2))/((m:ℝ)+1)
 let S:ℝ:=‖(∑ j,(w j)^2)/(m:ℂ)‖
 let L:ℝ:=(∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)/(m:ℝ)
 have hmpos:0<m:=by omega
 have hp:(0:ℝ)<m:=by exact_mod_cast hmpos
 have hn:(0:ℝ)<(m:ℝ)+1:=by positivity
 have haP:0<a:=by linarith
 have hd:0<delta:=sub_pos.mpr ha1
 have hk0:0<=k:=by dsimp [k,Cp];positivity
 have hmu0:0<=mu:=S1 _
 have he0:0<=e:=RW (RW hc haP.le) hd.le
 have hrhalf:1/2<=r:=hRhalf
 have hrP:0<r:=by linarith
 have he1:e<=1/2:=by dsimp [r] at hrhalf;linarith
 have heB:e<=c*delta:=by
  have hh:=RV ha1.le (RW hc hd.le)
  dsimp [e,delta]
  nlinarith
 have hE0:0<=E:=by dsimp [E,Hd];positivity
 have hE1:E<=1/2:=hErr
 have hKpos:0<=C0:=by dsimp [C0];positivity
 have hEcoarse:E<=2*mu+C0*k:=
  Io mu k a r hmu0 hk0 ha hrhalf
 have hkRaw:(∑ j,‖w j‖^2)<=(m:ℝ)/16:=by
  have hh:=(div_le_iff₀ hp).mp hk
  nlinarith only [hh]
 have hrSq:1/4<=r^2:=by
  have hh:=mul_self_le_mul_self (by norm_num:(0:ℝ)<=1/2) hrhalf
  nlinarith only [hh]
 have hSraw:(∑ j,‖w j‖^2)<=(m:ℝ)*r^2/2:=by
  have hh:=RU hrSq hp.le
  nlinarith only [hh,hkRaw,hp]
 have hJ:‖Hf m w a-1‖<=E:=
  Hi m hmpos w a r haP hrP hFar hSraw
 have hJhalf:=hJ.trans hE1
 have hP0low:=I0 P hP m hdeg w hw a r haP hrP hRoot hFar hJhalf
 have hPow:Real.exp (-(m:ℝ)/16)<=r^m:=by
  have hh:=pow_le_pow_left₀ (Rz (-1/16:ℝ)).le hRexp m
  have heq:Real.exp (-1/16:ℝ)^m=Real.exp (-(m:ℝ)/16):=by
   rw [← Rx]
   congr 1
   ring
  rw [heq] at hh
  exact hh
 have hP0:Real.exp (-(m:ℝ)/16)/4<=‖P.eval 0‖:=by
  have hh:=RU hPow (show 0<=a/2 by positivity)
  have hhA:=RV ha (Rz (-(m:ℝ)/16)).le
  nlinarith only [hP0low,hh,hhA]
 have hP0ne:P.eval 0≠0:=norm_pos_iff.mp
  ((RQ (Rz _) (by norm_num:(0:ℝ)<4)).trans_le hP0)
 have hExpEq:Real.exp (-3*(m:ℝ)/16)=
   Real.exp (-(m:ℝ)/8)*Real.exp (-(m:ℝ)/16):=by
  rw [← Rv]
  congr 1
  ring
 have hHole:((m+1:ℕ):ℝ)/2*Real.exp (-3*(m:ℝ)/16)<‖P.eval 0‖:=by
  have hh:=mul_lt_mul_of_pos_right hDegree (Rz (-(m:ℝ)/16))
  simp only [Rj,Rl]
  rw [hExpEq]
  nlinarith only [hh,hP0]
 have hzLow (j:Fin (m+1)):1/2<=‖z j‖:=by
  by_contra hlt
  have hSmall:‖z j‖<=1/2:=(lt_of_not_ge hlt).le
  have hNot:=Zt.Gd P hP m hdeg w hw hkRaw hHole (z j) hSmall
  apply hNot
  apply Rr
  rw [← hz]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
 have hLogs:=HY P hP m hmpos hdeg z hz hzUnit w hw hwUnit
  a e E ha ha1.le he0 he1 hE0 hE1 hRoot hFar hJ
 have hDL:=J2 (m:ℝ) delta k mu c e E C0
  (∑ j,(1-‖z j‖^2)) (∑ j,(Real.log ‖(a:ℂ)-w j‖)^2)
  hp hd.le hk0 hmu0 hc he0 (by linarith) hKpos heB hEcoarse hLogs.1 hLogs.2
 have hD:D<=IX m c*(delta+mu+k):=hDL.1
 have hL:L<=IX m c*(delta+mu+k):=hDL.2
 have hMu:=Zu.Cv P hP hP0ne m hmpos hdeg
  z hz hzLow hzUnit w hw
 have hS:=Zu.Cz P hP hP0ne m (by omega)
  hdeg z hz hzLow hzUnit w hw
 have hkEq:(∑ j,‖w j‖^2)=(m:ℝ)*k:=by
  dsimp [k,Cp]
  field_simp [RY hp]
  <;>ring
 have hCoef:=Zf.GS P hP m hm hdeg
  w hw k hk0 (by dsimp [k] at hk ⊢;linarith only [hk]) hkEq.le
  hP0
 have hg:0<=Real.exp (-3*(m:ℝ)/16):=(Rz _).le
 have hF:0<=Real.exp (-(m:ℝ)/16):=(Rz _).le
 have hgF:Real.exp (-3*(m:ℝ)/16)<=Real.exp (-(m:ℝ)/16):=by
  apply Real.exp_le_exp.mpr
  linarith
 have hg2F:Real.exp (-3*(m:ℝ)/16)^2<=Real.exp (-(m:ℝ)/16):=by
  rw [pow_two,← Rv]
  apply Real.exp_le_exp.mpr
  linarith
 have hAggregate:=KT (m:ℝ) k
  ‖P.derivative.eval 0/P.eval 0‖ ‖P.derivative.derivative.eval 0/P.eval 0‖
  (8*Real.exp 1) (8*Real.exp (3/2:ℝ))
  (Real.exp (-3*(m:ℝ)/16)) (Real.exp (-(m:ℝ)/16))
  hp hk0 (by dsimp [k] at hk ⊢;linarith only [hk]) (S1 _) (by positivity) (by positivity)
  hg hF hgF hg2F hCoef.1 hCoef.2
 have hMu':mu<=2*D+DB m*k:=by
  have hRewrite:(2*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖)/
    ((m:ℝ)+1)=2*D+‖P.derivative.eval 0/P.eval 0‖/((m:ℝ)+1):=by
   dsimp [D]
   ring
  rw [hRewrite] at hMu
  dsimp [mu,Cs,DB]
  nlinarith only [hMu,hCoef.1]
 have hS':S<=6*D+Ku m*k:=by
  have hRewrite:(6*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖^2+
    ‖P.derivative.derivative.eval 0/P.eval 0‖)/((m:ℝ)+1)+k/(m:ℝ)=
    6*D+((‖P.derivative.eval 0/P.eval 0‖^2+
     ‖P.derivative.derivative.eval 0/P.eval 0‖)/((m:ℝ)+1)+k/(m:ℝ)):=by
   dsimp [D]
   ring
  change S<=(6*(∑ j,(1-‖z j‖^2))+‖P.derivative.eval 0/P.eval 0‖^2+
   ‖P.derivative.derivative.eval 0/P.eval 0‖)/((m:ℝ)+1)+k/(m:ℝ) at hS
  rw [hRewrite] at hS
  change _<=Ku m*k at hAggregate
  linarith only [hS,hAggregate]
 have hGeo:=Z0.Bn m hmpos w a haP.le ha1.le hwUnit
  (fun j=>hrhalf.trans (hFar j))
 change k/4<=S+192*L+48*delta^2 at hGeo
 have hcD:=mul_le_mul hcSmall hDelta hd.le (by norm_num:(0:ℝ)<=1/10000)
 have hExcl:=Z0.Bl m hmpos w a c haP.le ha1.le hc
  (by change c*delta<=1/2;nlinarith only [hcD]) hFar
 change delta<=k+2*mu+2*c*delta at hExcl
 have hT:0<=delta+mu+k:=by positivity
 have hD0:0<=D:=by
  dsimp [D]
  apply div_nonneg _ hn.le
  apply QK
  intro j hj
  nlinarith only [S1 (z j),hzUnit j]
 apply JJ delta k mu D S L (1/10000)
  hd hk0 hmu0 hD0 (S1 _) (by dsimp [L];positivity) (by norm_num) (by norm_num)
  hDelta ?_ ?_ ?_ ?_ hGeo ?_
 ·
  exact hD.trans (RV hRadial hT)
 ·
  exact hMu'.trans (RO (le_refl _) (RV hFirst hk0))
 ·
  exact hS'.trans (RO (le_refl _) (RV hSecond hk0))
 ·
  exact hL.trans (RV hRadial hT)
 ·
  have hh:=RV hcSmall hd.le
  nlinarith only [hh,hExcl]
end Zh
namespace Zh
abbrev DC (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop):
  Tendsto (fun i=>DB (m i)) atTop (𝓝 0):=by
 have hx:Tendsto (fun i=>(3/16:ℝ)*(m i:ℝ)) atTop atTop:=
  Tendsto.const_mul_atTop (by norm_num) hm
 have hh:=(S7 (x:=8*Real.exp 1)).mul
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx)
 have hh0:Tendsto (fun i=>8*Real.exp 1*Real.exp (-((3/16:ℝ)*(m i:ℝ))))
   atTop (𝓝 0):=by simpa only [QO,mul_zero] using hh
 apply hh0.congr' (Eventually.of_forall (fun i=>?_))
 dsimp [DB]
 have hv: -((3/16:ℝ)*(m i:ℝ))= -3*(m i:ℝ)/16:=by ring
 rw [hv]
abbrev Kv (m:ℕ->ℕ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop):
  Tendsto (fun i=>Ku (m i)) atTop (𝓝 0):=by
 have hExp:=Zf.CF m hm (1/16) (by norm_num)
 have hInv:=tendsto_inv_atTop_zero.comp hm
 have hh:=((S7 (x:=(8*Real.exp 1)^2+8*Real.exp (3/2:ℝ))).mul
  hExp).add hInv
 have hh0:Tendsto (fun i=>((8*Real.exp 1)^2+8*Real.exp (3/2:ℝ))*
   (((m i:ℝ)+1)*Real.exp (-(1/16:ℝ)*(m i:ℝ)))+(m i:ℝ)⁻¹)
   atTop (𝓝 0):=by simpa only [QO,mul_zero,zero_add] using hh
 apply hh0.congr' (Eventually.of_forall (fun i=>?_))
 dsimp [Ku]
 have hv: -(1/16:ℝ)*(m i:ℝ)= -(m i:ℝ)/16:=by ring
 rw [hv]
 ring
abbrev IY (m:ℕ->ℕ) (c:ℕ->ℝ)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop) (hc:Tendsto c atTop (𝓝 0)):
  Tendsto (fun i=>IX (m i) (c i)) atTop (𝓝 0):=by
 have hInv:=tendsto_inv_atTop_zero.comp hm
 have hh:=((S7 (x:=12+4*C0)).mul hInv).add
  ((S7 (x:=(6:ℝ))).mul hc)
 simpa only [IX,div_eq_mul_inv,QO,mul_zero,zero_add] using hh
abbrev He
  (m:ℕ->ℕ) (hm:∀ i,0<m i) (w:∀ i,Fin (m i)->ℂ)
  (a r:ℕ->ℝ) (ha:Tendsto a atTop (𝓝 1)) (hr:Tendsto r atTop (𝓝 1))
  (hK:Tendsto (fun i=>Cp (m i) (w i)) atTop (𝓝 0)):
  Tendsto (fun i=>Hd (m i) (w i) (a i) (r i)) atTop (𝓝 0):=by
 have hMean:=Z7.Fr m hm w hK
 have hMu:Tendsto (fun i=>Cs (m i) (w i)) atTop (𝓝 0):=by
  simpa only [Cs,norm_zero] using hMean.norm
 have h1:=hMu.div ha (by norm_num:(1:ℝ)≠0)
 have h2:=hK.div (ha.mul hr) (by norm_num:(1:ℝ)*1≠0)
 have h3:=((S7 (x:=(256*Real.exp 1))).mul hK).div
  (hr.pow 2) (by norm_num:(1:ℝ)^2≠0)
 simpa only [Hd,Rq,Pi.mul_apply,Pi.pow_apply,QO,
  zero_div,zero_mul,mul_zero,add_zero] using (h1.add h2).add h3
abbrev FT
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i)
  (ha:Tendsto a atTop (𝓝 1)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):False:=by
 have hK:Tendsto (fun i=>Cp (m i) (w i)) atTop (𝓝 0):=
  Zi.Do P hP m hmpos hm hdeg
   z hz hzUnit w hw hwUnit a c ha0 (fun i=>(ha1 i).le) hc0 ha hc hRoot hFar
 let r (i:ℕ):ℝ:=1-c i*a i*(1-a i)
 have hr:Tendsto r atTop (𝓝 1):=by
  have hh:=(hc.mul ha).mul ((S7 (x:=(1:ℝ))).sub ha)
  simpa only [r,zero_mul,sub_zero] using (S7 (x:=(1:ℝ))).sub hh
 have hErr:=He m hmpos w a r ha hr hK
 have hRdecay:=IY m c hm hc
 have hFdecay:=DC m hm
 have hSdecay:=Kv m hm
 have hDegree0:=Zf.CF m hm (1/8) (by norm_num)
 have hDegree:Tendsto (fun i=>((m i:ℝ)+1)*Real.exp (-(m i:ℝ)/8))
   atTop (𝓝 0):=by
  apply hDegree0.congr' (Eventually.of_forall (fun i=>?_))
  have hv: -(1/8:ℝ)*(m i:ℝ)= -(m i:ℝ)/8:=by ring
  rw [hv]
 have hDelta:Tendsto (fun i=>1-a i) atTop (𝓝 0):=by
  simpa only [sub_self] using (S7 (x:=(1:ℝ))).sub ha
 have hExp:Real.exp (-1/16:ℝ)<1:=Real.exp_lt_one_iff.mpr (by norm_num)
 have hFalse:∀ᶠ i:ℕ in atTop,False:=by
  filter_upwards [hm.eventually (eventually_ge_atTop (4:ℝ)),
   ha.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1)),
   hr.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1)),
   hr.eventually (lt_mem_nhds hExp),
   hK.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/16)),
   hErr.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2)),
   hDelta.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/10000)),
   hc.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/10000)),
   hRdecay.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/10000)),
   hFdecay.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/10000)),
   hSdecay.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/10000)),
   hDegree.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))]
   with i hm4 hai hri hre hki hei hdi hci hRi hFi hSi hGi
  apply G5 (P i) (hP i) (m i) (by exact_mod_cast hm4)
   (hdeg i) (z i) (hz i) (hzUnit i) (w i) (hw i) (hwUnit i)
   (a i) (c i) hai.le (ha1 i) (hc0 i) (hRoot i) ?_ hri.le hre.le hki.le hei.le
   hdi.le hci.le hRi.le hFi.le hSi.le hGi
  intro j
  simpa only [norm_sub_rev] using hFar i j
 obtain ⟨i,hi⟩:=hFalse.exists
 exact hi
end Zh
namespace Zw
abbrev FU
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (m:ℕ->ℕ) (hmpos:∀ i,0<m i)
  (hm:Tendsto (fun i=>(m i:ℝ)) atTop atTop)
  (hdeg:∀ i,(P i).natDegree=m i+1)
  (z:∀ i,Fin (m i+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:∀ i,Fin (m i)->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):False:=by
 have hMem (i:ℕ):a i∈Set.Icc (0:ℝ) 1:=⟨(ha0 i).le,(ha1 i).le⟩
 obtain ⟨A,hA,phi,hphi,hLimit⟩:=isCompact_Icc.tendsto_subseq hMem
 have hp:=hphi.tendsto_atTop
 by_cases hA0:A=0
 ·
  exact Zm.FQ
   (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
   (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _) (fun i=>hzUnit _)
   (fun i=>w (phi i)) (fun i=>hw _) (fun i=>hwUnit _)
   (fun i=>a (phi i)) (fun i=>c (phi i)) (fun i=>ha0 _)
   (fun i=>(ha1 _).le) (fun i=>hc0 _) (by simpa only [hA0,QO] using hLimit)
   (hc.comp hp) (fun i=>hRoot _) (fun i=>hFar _)
 by_cases hA1:A=1
 ·
  exact Zh.FT
   (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
   (hm.comp hp) (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _)
   (fun i=>hzUnit _) (fun i=>w (phi i)) (fun i=>hw _) (fun i=>hwUnit _)
   (fun i=>a (phi i)) (fun i=>c (phi i)) (fun i=>ha0 _) (fun i=>ha1 _)
   (fun i=>hc0 _) (by simpa only [hA1,QO] using hLimit) (hc.comp hp)
   (fun i=>hRoot _) (fun i=>hFar _)
 have hAp:0<A:=RT hA.1 (Ne.symm hA0)
 have hAlt:A<1:=RT hA.2 hA1
 let e (i:ℕ):ℝ:=c (phi i)*a (phi i)*(1-a (phi i))
 have he:Tendsto e atTop (𝓝 0):=by
  have hh:=((hc.comp hp).mul hLimit).mul
   ((S7 (x:=(1:ℝ))).sub hLimit)
  simpa only [e,QO,zero_mul] using hh
 exact Zb.G1
  (fun i=>P (phi i)) (fun i=>hP _) (fun i=>m (phi i)) (fun i=>hmpos _)
  (hm.comp hp) (fun i=>hdeg _) (fun i=>z (phi i)) (fun i=>hz _)
  (fun i=>hzUnit _) (fun i=>w (phi i)) (fun i=>hw _) (fun i=>hwUnit _)
  (fun i=>a (phi i)) e A hAp hAlt (fun i=>ha0 _) (fun i=>(ha1 _).le)
  (fun i=>RW (RW (hc0 _) (ha0 _).le) (sub_nonneg.mpr (ha1 _).le))
  hLimit he (fun i=>hRoot _)
  (fun i j=>by simpa only [e,norm_sub_rev] using hFar (phi i) j)
end Zw
namespace Zr
abbrev FG (s:Multiset ℂ):
  ∃ z:Fin s.card->ℂ,(List.ofFn z:Multiset ℂ)=s:=by
 have hlen:s.toList.length=s.card:=Multiset.length_toList s
 refine ⟨fun j=>s.toList.get (Fin.cast hlen.symm j),?_⟩
 calc
  _=(List.ofFn s.toList.get:Multiset ℂ):=
   congrArg (fun l:List ℂ=>(l:Multiset ℂ)) (List.ofFn_congr hlen s.toList.get).symm
  _=s:=by rw [List.ofFn_get,Multiset.coe_toList]
abbrev FH (s:Multiset ℂ) (n:ℕ) (h:s.card=n):
  ∃ z:Fin n->ℂ,(List.ofFn z:Multiset ℂ)=s:=by
 obtain ⟨z,hz⟩:=FG s
 refine ⟨fun j=>z (Fin.cast h.symm j),?_⟩
 exact (congrArg (fun l:List ℂ=>(l:Multiset ℂ)) (List.ofFn_congr h z).symm).trans hz
abbrev Ih (P:Polynomial ℂ) (h:0<P.natDegree):
  0<P.degree:=by
 have hp:P≠0:=by intro hn;rw [hn,Polynomial.natDegree_zero] at h;omega
 rw [Polynomial.degree_eq_natDegree hp]
 exact_mod_cast h
abbrev CA (P:Polynomial ℂ) (hdeg:2<=P.natDegree)
  (hUnit:∀ z:ℂ,P.eval z=0->‖z‖<=1)
  (w:ℂ) (hw:P.derivative.eval w=0):‖w‖<=1:=by
 have hp:0<P.degree:=Ih P (by omega)
 have hd:P.derivative≠0:=by
  intro hn
  have hh:=Rt P
  rw [hn,Polynomial.natDegree_zero] at hh
  omega
 have hwSet:w∈P.derivative.rootSet ℂ:=by
  rw [Polynomial.mem_rootSet,Polynomial.coe_aeval_eq_eval]
  exact ⟨hd,hw⟩
 have hSub:P.rootSet ℂ ⊆ Metric.closedBall (0:ℂ) 1:=by
  intro z hz
  rw [Polynomial.mem_rootSet,Polynomial.coe_aeval_eq_eval] at hz
  simpa only [R0,dist_zero_right] using hUnit z hz.2
 have hHull:convexHull ℝ (P.rootSet ℂ)⊆ Metric.closedBall (0:ℂ) 1:=
  convexHull_min hSub (convex_closedBall (0:ℂ) 1)
 have hh:=hHull (P.rootSet_derivative_subset_convexHull_rootSet hp hwSet)
 simpa only [R0,dist_zero_right] using hh
abbrev Di (P:Polynomial ℂ) (hp:P≠0):
  ∃ Q:Polynomial ℂ,Q.Monic∧Q.natDegree=P.natDegree∧
   (∀ z,Q.eval z=0↔P.eval z=0)∧
   (∀ z,Q.derivative.eval z=0↔P.derivative.eval z=0):=by
 let Q:Polynomial ℂ:=P*Polynomial.C P.leadingCoeff⁻¹
 have hl:P.leadingCoeff⁻¹≠0:=inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
 refine ⟨Q,Polynomial.monic_mul_leadingCoeff_inv hp,
  Polynomial.natDegree_mul_C hl,?_,?_⟩
 ·
  intro z
  dsimp [Q]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,mul_eq_zero,hl,or_false]
 ·
  intro z
  dsimp [Q]
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,mul_eq_zero,hl,or_false]
abbrev B2 (P:Polynomial ℂ) (m:ℕ) (hm:0<m)
  (hdeg:P.natDegree=m+1)
  (hUnit:∀ z:ℂ,P.eval z=0->‖z‖<=1):
  ∃(z:Fin (m+1)->ℂ) (w:Fin m->ℂ),
   (List.ofFn z:Multiset ℂ)=P.roots∧
   (List.ofFn w:Multiset ℂ)=P.derivative.roots∧
   (∀ j,‖z j‖<=1)∧(∀ j,‖w j‖<=1):=by
 have hzcard:P.roots.card=m+1:=by
  rw [←(QP P).natDegree_eq_card_roots,hdeg]
 have hwcard:P.derivative.roots.card=m:=by
  rw [←(QP P.derivative).natDegree_eq_card_roots,
   Rt,hdeg]
  omega
 obtain ⟨z,hz⟩:∃ z:Fin (m+1)->ℂ,(List.ofFn z:Multiset ℂ)=P.roots:=by
  exact FH P.roots (m+1) hzcard
 obtain ⟨w,hw⟩:∃ w:Fin m->ℂ,(List.ofFn w:Multiset ℂ)=P.derivative.roots:=by
  exact FH P.derivative.roots m hwcard
 refine ⟨z,w,hz,hw,?_,?_⟩
 ·
  intro j
  apply hUnit
  apply Rr
  rw [← hz]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
 ·
  intro j
  apply CA P (by omega) hUnit
  apply Rr
  rw [← hw]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
end Zr
namespace Z8
open Polynomial Filter
def JU {n:ℕ} (z:Fin n->ℂ):Polynomial ℂ:=
 ∏ j,(X-C (z j))
abbrev JV {n:ℕ} (z:Fin n->ℂ) (x:ℂ):
  (JU z).eval x=∏ j,(x-z j):=by
 classical
 simp [JU,Polynomial.eval_prod]
abbrev JX {n:ℕ} (z:Fin n->ℂ):(JU z).Monic:=by
 classical
 exact monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C (z j))
abbrev JY {n:ℕ} (z:Fin n->ℂ):
  (JU z).natDegree=n:=by
 classical
 have h:=natDegree_prod_of_monic
  (s:=Finset.univ) (f:=fun j:Fin n=>X-C (z j))
  (fun j _=>monic_X_sub_C (z j))
 simpa only [JU,natDegree_X_sub_C,QC,Qt,
  Fintype.card_fin,smul_eq_mul,mul_one] using h
abbrev JW {n:ℕ} (z:Fin n->ℂ) (x:ℂ):
  (JU z).derivative.eval x=
   ∑ j,∏ l∈Finset.univ.erase j,(x-z l):=by
 classical
 simp [JU,derivative_prod_finset,Polynomial.eval_finsetSum,Polynomial.eval_prod]
abbrev CY {n:ℕ} (P:Polynomial ℂ) (hP:P.Monic)
  (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots):
  P=JU z:=by
 apply Polynomial.funext
 intro x
 rw [JV,(QP P).eval_eq_prod_roots_of_monic hP,
  ← hz,R4,Rb,QU,QY]
 rfl
abbrev D7 (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (hdeg:P.natDegree=m+1) (w:Fin m->ℂ)
  (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots) (x:ℂ):
  P.derivative.eval x=((m+1:ℕ):ℂ)*∏ j,(x-w j):=by
 rw [(QP P.derivative).eval_eq_prod_roots,
  Rs,hP.leadingCoeff,hdeg,one_mul,← hw,
  R4,Rb,QU,QY]
 rfl
end Z8
namespace Z8
def Hn:List ℂ->ℂ
 | []=>0
 | c::q=>Hn q+c*q.sum
def ID (p:List ℂ) (t:ℂ):ℂ:=(p.map (fun w=>t-w)).prod
def JK (p:List ℂ) (t:ℂ):ℂ:=
 ID p t-t^p.length+t^(p.length-1)*p.sum-
  t^(p.length-2)*Hn p
def D0:ℕ->ℝ
 | 0=>0
 | n+1=>2*D0 n+(n:ℝ)^2
abbrev D1 (n:ℕ):0<=D0 n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>exact add_nonneg (RW (by norm_num) ih) (S5 _)
abbrev Ho (p:List ℂ):
  2*Hn p=p.sum^2-(p.map (fun z=>z^2)).sum:=by
 induction p with
 | nil=>simp [Hn]
 | cons c q ih=>
  simp only [Hn,List.sum_cons,QT]
  linear_combination ih
abbrev GM (p:List ℂ) (LF:ℝ) (ht:0<=LF)
  (h:∀ w∈p,‖w‖<=LF):‖p.sum‖<=(p.length:ℝ)*LF:=by
 induction p with
 | nil=>simp
 | cons c q ih=>
  have hc:=h c (by simp)
  have hq:∀ w∈q,‖w‖<=LF:=fun w hw=>h w (by simp [hw])
  have hh:=(norm_add_le c q.sum).trans (RO hc (ih hq))
  simp only [List.sum_cons,QR,Rj,Rl]
  nlinarith only [hh]
abbrev Gu (p:List ℂ) (LF:ℝ) (ht:0<=LF)
  (h:∀ w∈p,‖w‖<=LF):‖Hn p‖<=(p.length:ℝ)^2*LF^2:=by
 induction p with
 | nil=>simp [Hn]
 | cons c q ih=>
  have hc:=h c (by simp)
  have hq:∀ w∈q,‖w‖<=LF:=fun w hw=>h w (by simp [hw])
  have hsum:=GM q LF ht hq
  have hmul:=mul_le_mul hc hsum (S1 q.sum) ht
  have hh:=(norm_add_le (Hn q) (c*q.sum)).trans
   (RO (ih hq) (by simpa only [S0] using hmul))
  simp only [Hn,QR,Rj,Rl]
  have hn:(0:ℝ)<=q.length:=Rk _
  have hsmall:=RW hn (S5 LF)
  nlinarith only [hh,hsmall,S5 LF]
abbrev JL (c d e:ℂ) (q:List ℂ) (t:ℂ):
  JK (c::d::e::q) t=
   (t-c)*JK (d::e::q) t-c*t^q.length*Hn (d::e::q):=by
 have hLen2:(d::e::q).length=q.length+2:=by
  simp only [QR]<;>omega
 have hLen3:(c::d::e::q).length=q.length+3:=by
  simp only [QR]<;>omega
 simp only [JK]
 rw [hLen2,hLen3]
 have h31:q.length+3-1=q.length+2:=by omega
 have h32:q.length+3-2=q.length+1:=by omega
 have h21:q.length+2-1=q.length+1:=by omega
 have h22:q.length+2-2=q.length:=by omega
 rw [h31,h32,h21,h22]
 simp only [ID,QT,List.prod_cons,List.sum_cons,Hn,pow_succ]
 ring
abbrev IH
  (p:List ℂ) (LF:ℝ) (ht:0<=LF) (ht1:LF<=1)
  (h:∀ w∈p,‖w‖<=LF) (t:ℂ) (hT:‖t‖<=1):
  ‖JK p t‖<=D0 p.length*LF^3:=by
 induction p with
 | nil=>simp [JK,ID,Hn,D0]
 | cons c q ih=>
  have hc:=h c (by simp)
  have hq:∀ w∈q,‖w‖<=LF:=fun w hw=>h w (by simp [hw])
  cases q with
  | nil=>simp [JK,ID,Hn,D0]
  | cons d q=>
   cases q with
   | nil=>
    have heq:JK [c,d] t=0:=by
     simp [JK,ID,Hn]
     ring
    rw [heq,norm_zero]
    exact RW (D1 _) (S4 ht _)
   | cons e q=>
    have hi:=ih hq
    have hp:=Gu (d::e::q) LF ht hq
    have hTC:‖t-c‖<=2:=(S3 t c).trans (by linarith)
    have hPow:‖t^q.length‖<=1:=by
     rw [S2]
     exact pow_le_one₀ (S1 t) hT
    have hMul1:=mul_le_mul hTC hi (S1 (JK (d::e::q) t))
     (by norm_num:(0:ℝ)<=2)
    have hMul2:=mul_le_mul hc hPow (S1 (t^q.length)) ht
    have hMul3:=mul_le_mul hMul2 hp (S1 (Hn (d::e::q))) (show 0<=LF*1 by positivity)
    rw [JL]
    have hh:=(S3 ((t-c)*JK (d::e::q) t)
     (c*t^q.length*Hn (d::e::q))).trans
     (RO (by simpa only [S0] using hMul1)
      (by simpa only [S0,mul_one] using hMul3))
    apply hh.trans
    simp only [QR,D0]
    ring_nf<;>linarith
abbrev AW (C c delta D k u:ℝ)
  (hC:1<=C) (hc:0<=c) (hd:0<=delta) (hD:0<=D)
  (hk:0<=k) (hu:0<=u)
  (hMean:u<=2*D+C*k) (hDelta:delta<=2*k+2*u)
  (hDefect:D<=C*k+C*c*delta+C*delta*u)
  (hSmallC:C*c<=1/64) (hSmallD:C*delta<=1/64):
  D<=2*C*k∧u<=5*C*k∧delta<=12*C*k:=by
 have hC0:0<=C:=by linarith
 have h1:=RU hDelta (RW hC0 hc)
 have h2:=RV hSmallC (show 0<=2*k+2*u by positivity)
 have h3:=RV hSmallD hu
 have hCk:=RV hC hk
 have hD':D<=2*C*k:=by
  nlinarith only [h1,h2,h3,hDefect,hMean,hCk,hD]
 refine ⟨hD',?_,?_⟩<;>nlinarith only [hD',hMean,hDelta,hCk]
abbrev GO (m:ℕ) (w:Fin m->ℂ):
  (∑ j,‖w j‖)^2<=(m:ℝ)*(∑ j,‖w j‖^2):=by
 have h:=QI Finset.univ (fun j:Fin m=>‖w j‖)
  (fun _=>(1:ℝ))
 simpa only [mul_one,one_pow,QC,Qt,
  Fintype.card_fin,nsmul_eq_mul,mul_comm] using h
abbrev Li (m:ℕ) (w:Fin m->ℂ) (a:ℝ) (ha:0<a)
  (hRe:∀ j,(w j).re<=‖w j‖^2/(2*a)):
  (∑ j, |(w j).re|)<=(∑ j,‖w j‖^2)/a-(∑ j,(w j).re):=by
 have h (j:Fin m): |(w j).re| <=‖w j‖^2/a-(w j).re:=by
  have hz:=div_nonneg (S5 ‖w j‖) ha.le
  have hh:=hRe j
  have hdiv:‖w j‖^2/(2*a)=(‖w j‖^2/a)/2:=by ring
  rw [hdiv] at hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩
 have hs:=QG (fun j (_:j∈Finset.univ)=>h j)
 simpa only [QM,QE] using hs
abbrev Lu (m:ℕ) (w:Fin m->ℂ) (LF:ℝ)
  (hTau:∀ j,‖w j‖<=LF):
  (∑ j,(w j).re^2)<=LF*(∑ j, |(w j).re|):=by
 have h (j:Fin m):(w j).re^2<=LF* |(w j).re| :=by
  have hr: |(w j).re| <=LF:=(Q0 _).trans (hTau j)
  have hh:=RV hr (abs_nonneg (w j).re)
  nlinarith only [hh,sq_abs (w j).re]
 simpa only [Qv] using
  QG (fun j (_:j∈Finset.univ)=>h j)
abbrev Jc (m:ℕ) (w:Fin m->ℂ):
  (∑ j,((w j)^2).re)=
   2*(∑ j,(w j).re^2)-(∑ j,‖w j‖^2):=by
 rw [Qv,← QM]
 apply QB rfl
 intro j _
 rw [← Qa,Q9]
 simp only [Q7,pow_two]
 ring
end Z8
namespace Z8
abbrev Hp (m:ℕ) (w:Fin m->ℂ) (a LF H:ℝ)
  (ha:0<a) (ht:0<=LF) (hH:0<=H)
  (hTau:∀ j,‖w j‖<=LF)
  (hRe:∀ j,(w j).re<=‖w j‖^2/(2*a))
  (hSum:‖∑ j,w j‖<=H):
  |(Hn (List.ofFn w)).re-(∑ j,‖w j‖^2)/2| <=
   H^2/2+LF*((∑ j,‖w j‖^2)/a+H):=by
 have hPair:=congrArg Complex.re (Ho (List.ofFn w))
 simp only [Q7,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
  Qs,QZ,QU,Qo,QO] at hPair
 rw [Jc] at hPair
 have hAbs:=Li m w a ha hRe
 have hReSum: -(∑ j,(w j).re)<=H:=by
  have hh:=(abs_le.mp (Q0 (∑ j,w j))).1
  rw [Qo] at hh
  linarith only [hh,hSum]
 have hR:=Lu m w LF hTau
 have hRBound:=RU
  (show (∑ j, |(w j).re|)<=(∑ j,‖w j‖^2)/a+H by linarith only [hAbs,hReSum]) ht
 have hSq:=pow_le_pow_left₀ (S1 (∑ j,w j)) hSum 2
 have hS:=Q0 ((∑ j,w j)^2)
 rw [S2] at hS
 have hS':=abs_le.mp hS
 have hR0:(0:ℝ)<=∑ j,(w j).re^2:=QK (fun j _=>S5 _)
 apply abs_le.mpr
 constructor<;>nlinarith only [hPair,hSq,hS'.1,hS'.2,hR,hRBound,hR0]
abbrev Hq (m:ℕ) (w:ℕ->Fin m->ℂ)
  (a LF k:ℕ->ℝ) (K:ℝ) (hK:0<=K)
  (ha0:∀ i,0<a i) (ha:Tendsto a atTop (𝓝 1))
  (ht0:∀ i,0<=LF i) (ht:Tendsto LF atTop (𝓝 0))
  (hk0:∀ i,0<k i) (hk:Tendsto k atTop (𝓝 0))
  (hNorm:∀ i,(∑ j,‖w i j‖^2)=(m:ℝ)*k i)
  (hTau:∀ i j,‖w i j‖<=LF i)
  (hRe:∀ i j,(w i j).re<=‖w i j‖^2/(2*a i))
  (hSum:∀ i,‖∑ j,w i j‖<=(m:ℝ)*K*k i):
  Tendsto (fun i=>(Hn (List.ofFn (w i))).re/k i) atTop (𝓝 ((m:ℝ)/2)):=by
 let G (i:ℕ):ℝ:=(m:ℝ)^2*K^2/2*k i+
  LF i*((m:ℝ)/a i+(m:ℝ)*K)
 have hG:Tendsto G atTop (𝓝 0):=by
  have h1:=(S7 (x:=(m:ℝ)^2*K^2/2)).mul hk
  have h2:=ht.mul (((S7 (x:=(m:ℝ))).div ha (by norm_num:(1:ℝ)≠0)).add_const ((m:ℝ)*K))
  simpa only [G,Rq,QO,zero_mul,zero_add,mul_zero] using h1.add h2
 have hBound (i:ℕ):
   ‖(Hn (List.ofFn (w i))).re/k i-(m:ℝ)/2‖<=G i:=by
  have h:=Hp m (w i) (a i) (LF i) ((m:ℝ)*K*k i)
   (ha0 i) (ht0 i) (RW (RW (Rk m) hK) (hk0 i).le) (hTau i) (hRe i) (hSum i)
  rw [hNorm i] at h
  have hh:=div_le_div_of_nonneg_right h (hk0 i).le
  have hL:((Hn (List.ofFn (w i))).re-(m:ℝ)*k i/2)/k i=
    (Hn (List.ofFn (w i))).re/k i-(m:ℝ)/2:=by
   field_simp [RY (hk0 i)]<;>ring
  have hR:(((m:ℝ)*K*k i)^2/2+
    LF i*((m:ℝ)*k i/a i+(m:ℝ)*K*k i))/k i=G i:=by
   dsimp [G]
   field_simp [RY (hk0 i),RY (ha0 i)]<;>ring
  calc
   _= |(Hn (List.ofFn (w i))).re-(m:ℝ)*k i/2| /k i:=by
    rw [RD,← hL,abs_div,abs_of_pos (hk0 i)]
   _<=_:=hh.trans_eq hR
 have he:=squeeze_zero_norm' (Eventually.of_forall hBound) hG
 simpa only [sub_add_cancel,zero_add] using he.add_const ((m:ℝ)/2)
abbrev DF (m:ℕ) (hm:2<=m)
  (a c k u s T LF:ℕ->ℝ) (K B:ℝ) (hK:0<=K)
  (ha0:∀ i,0<a i) (ha1:∀ i,a i<=1)
  (ha:Tendsto a atTop (𝓝 1)) (hc0:∀ i,0<=c i)
  (hc:Tendsto c atTop (𝓝 0)) (hk0:∀ i,0<k i)
  (hTau:Tendsto LF atTop (𝓝 0))
  (hT:Tendsto (fun i=>T i/k i) atTop (𝓝 ((m:ℝ)/2)))
  (hDelta:∀ i,1-a i<=K*k i) (hMean:∀ i,u i<=K*k i)
  (hGap:∀ i,1-a i+s i<=k i/(2*a i)+c i*(1-a i))
  (hPrimitive:∀ i,0<=((m:ℝ)+1)*(1-a i+s i)+
   ((m:ℝ)+1)*(m:ℝ)*(1-a i)*u i-
   (((m:ℝ)+1)/((m:ℝ)-1))*a i^(m-1)*T i+B*LF i*k i):False:=by
 let n:ℝ:=(m:ℝ)+1
 let G (i:ℕ):ℝ:=n/(2*a i)+n*c i*K+
  n*(m:ℝ)*(1-a i)*K-n/((m:ℝ)-1)*a i^(m-1)*(T i/k i)+B*LF i
 have hn:0<n:=by dsimp [n];positivity
 have hmR:(2:ℝ)<=m:=by exact_mod_cast hm
 have hNonneg (i:ℕ):0<=G i:=by
  have h1:=RU (hGap i) hn.le
  have h2:=RU (hDelta i) (RW hn.le (hc0 i))
  have h3:=RU (hMean i)
   (RW (RW hn.le (Rk m)) (sub_nonneg.mpr (ha1 i)))
  have hUpper:0<=k i*G i:=by
   have hid:k i*G i=n*(k i/(2*a i))+n*c i*(K*k i)+
     n*(m:ℝ)*(1-a i)*(K*k i)-
     n/((m:ℝ)-1)*a i^(m-1)*T i+B*LF i*k i:=by
    dsimp [G]
    field_simp [RY (hk0 i),RY (ha0 i),show (m:ℝ)-1≠0 by linarith]
    <;>ring
   rw [hid]
   have hp:=hPrimitive i
   change 0<=n*(1-a i+s i)+n*(m:ℝ)*(1-a i)*u i-
    n/((m:ℝ)-1)*a i^(m-1)*T i+B*LF i*k i at hp
   nlinarith only [h1,h2,h3,hp]
  exact (mul_nonneg_iff_of_pos_left (hk0 i)).mp hUpper
 have hG:Tendsto G atTop (𝓝 (n/2-n/((m:ℝ)-1)*((m:ℝ)/2))):=by
  have h1:=(S7 (x:=n)).div
   ((S7 (x:=(2:ℝ))).mul ha) (by norm_num:(2:ℝ)*1≠0)
  have h2:=((S7 (x:=n)).mul hc).mul_const K
  have h3:=((S7 (x:=n*(m:ℝ))).mul
   ((S7 (x:=(1:ℝ))).sub ha)).mul_const K
  have h4:=(((S7 (x:=n/((m:ℝ)-1))).mul
   (ha.pow (m-1))).mul hT)
  have h5:=(S7 (x:=B)).mul hTau
  simpa only [G,Rq,QO,mul_one,one_pow,sub_self,mul_zero,zero_mul,add_zero] using
   (((h1.add h2).add h3).sub h4).add h5
 have hFinal:n/2-n/((m:ℝ)-1)*((m:ℝ)/2)<0:=by
  have heq:n/2-n/((m:ℝ)-1)*((m:ℝ)/2)=
    -n/(2*((m:ℝ)-1)):=by
   field_simp [show (m:ℝ)-1≠0 by linarith]<;>ring
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)
 have hNotNeg:0<=n/2-n/((m:ℝ)-1)*((m:ℝ)/2):=
  ge_of_tendsto hG (Eventually.of_forall hNonneg)
 exact not_lt_of_ge hNotNeg hFinal
end Z8
namespace Z8
open Polynomial
abbrev Fv (m:ℕ) (hm:2<=m) (S T x:ℂ):
  (X^(m+1)-C (((m+1:ℕ):ℂ)/(m:ℂ)*S)*X^m+
   C (((m+1:ℕ):ℂ)/((m-1:ℕ):ℂ)*T)*X^(m-1):Polynomial ℂ).derivative.eval x=
   ((m+1:ℕ):ℂ)*
    (x^m-x^(m-1)*S+x^(m-2)*T):=by
 have hm0:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hm1:((m-1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 simp only [derivative_add,derivative_sub,derivative_C_mul,derivative_X_pow,
  eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
  show m+1-1=m by omega,show m-1-1=m-2 by omega]
 field_simp [hm0,hm1]
 <;>ring
abbrev Ia (Q:Polynomial ℂ) (b:ℂ) (K:ℝ)
  (hb:‖b‖<=1) (hK:∀ x:ℂ,‖x‖<=1->‖Q.derivative.eval x‖<=K):
  ‖Q.eval b-Q.eval 0‖<=‖b‖*K:=by
 have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=fun x:ℂ=>Q.eval x) (f':=fun x:ℂ=>Q.derivative.eval x)
  (s:=Metric.closedBall (0:ℂ) 1) (x:=0) (y:=b) (C:=K)
  (fun x hx=>(Q.hasDerivAt x).hasDerivWithinAt)
  (fun x hx=>hK x (by simpa only [R0,dist_zero_right] using hx))
  (convex_closedBall (0:ℂ) 1) (by simp)
  (by simpa only [R0,dist_zero_right] using hb)
 simpa only [sub_zero,mul_comm] using hh
abbrev B3 (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hSplit:P.derivative.Splits)
  (a LF:ℝ) (ha:0<=a) (ha1:a<=1) (ht:0<=LF) (ht1:LF<=1)
  (hW:∀ j,‖w j‖<=LF) (hRoot:P.eval (a:ℂ)=0):
  ‖P.eval 0+(a:ℂ)^(m+1)-
     ((m+1:ℕ):ℂ)/(m:ℂ)*(a:ℂ)^m*(List.ofFn w).sum+
     ((m+1:ℕ):ℂ)/((m-1:ℕ):ℂ)*
      (a:ℂ)^(m-1)*Hn (List.ofFn w)‖<=
   ((m:ℝ)+1)*D0 m*LF^3:=by
 classical
 let p:=List.ofFn w
 let G:Polynomial ℂ:=X^(m+1)-C (((m+1:ℕ):ℂ)/(m:ℂ)*p.sum)*X^m+
   C (((m+1:ℕ):ℂ)/((m-1:ℕ):ℂ)*Hn p)*X^(m-1)
 let Q:=P-G
 have hD (x:ℂ):Q.derivative.eval x=((m+1:ℕ):ℂ)*JK p x:=by
  change (P-G).derivative.eval x=_
  rw [derivative_sub,eval_sub]
  have hprod:P.derivative.eval x=((m+1:ℕ):ℂ)*ID p x:=by
   rw [hSplit.eval_eq_prod_roots,
     Rs,hP.leadingCoeff,hdeg,one_mul,← hw,
     R4,Rb]
   rfl
  rw [hprod,show G.derivative.eval x=_ from Fv m hm p.sum (Hn p) x]
  simp only [JK,p,List.length_ofFn]
  ring
 have hK:0<=((m:ℝ)+1)*D0 m*LF^3:=by
  exact RW (RW (by positivity) (D1 m)) (S4 ht _)
 have hV:=Ia Q (a:ℂ)
  (((m:ℝ)+1)*D0 m*LF^3)
  (by simpa [Qe,RD,abs_of_nonneg ha] using ha1) (by
   intro x hx
   have hp:∀ u∈p,‖u‖<=LF:=by
     intro u hu
     obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hu
     exact hW j
   have hE:=IH p LF ht ht1 hp x hx
   rw [hD,S0,Qc]
   simp only [p,List.length_ofFn,Rj,Rl] at hE ⊢
   simpa only [mul_assoc] using
    RU hE (show (0:ℝ)<=(m:ℝ)+1 by positivity))
 have hA:‖(a:ℂ)‖<=1:=by simpa [Qe,RD,abs_of_nonneg ha] using ha1
 have hV':=hV.trans (mul_le_of_le_one_left hK hA)
 have hG0:G.eval 0=0:=by
  simp [G,zero_pow (show m+1≠0 by omega),zero_pow (show m≠0 by omega),
   zero_pow (show m-1≠0 by omega)]
 have hEq:Q.eval (a:ℂ)-Q.eval 0=
   -(P.eval 0+(a:ℂ)^(m+1)-
     ((m+1:ℕ):ℂ)/(m:ℂ)*(a:ℂ)^m*(List.ofFn w).sum+
     ((m+1:ℕ):ℂ)/((m-1:ℕ):ℂ)*
      (a:ℂ)^(m-1)*Hn (List.ofFn w)):=by
  simp only [Q,eval_sub,hRoot,hG0,sub_zero]
  simp only [G,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,p]
  ring
 rwa [hEq,norm_neg] at hV'
end Z8
namespace Z8
open scoped BigOperators
def Cq (m:ℕ) (w:Fin m->ℂ):ℂ:=(∑ j,w j)/(m:ℂ)
def Cm (m:ℕ) (w:Fin m->ℂ):ℝ:=(∑ j,‖w j‖^2)/(m:ℝ)
def LI (m:ℕ) (w:Fin m->ℂ):ℝ:=∑ j,‖w j‖
def K0 (m:ℕ) (z:Fin (m+1)->ℂ):ℝ:=
 (∑ j,(1-‖z j‖^2))/((m:ℝ)+1)
abbrev Cn (m:ℕ) (w:Fin m->ℂ):0<=Cm m w:=
 div_nonneg (QK (fun j _=>S5 _)) (Rk m)
abbrev Co (m:ℕ) (hm:0<m) (w:Fin m->ℂ):
  (∑ j,‖w j‖^2)=(m:ℝ)*Cm m w:=by
 dsimp [Cm]
 field_simp [(Nat.cast_ne_zero.mpr (Ro hm):(m:ℝ)≠0)]<;>ring
abbrev LJ (m:ℕ) (w:Fin m->ℂ):0<=LI m w:=
 QK (fun j _=>S1 _)
abbrev Gp (m:ℕ) (w:Fin m->ℂ) (j:Fin m):
  ‖w j‖<=LI m w:=
 Finset.single_le_sum (fun l _=>S1 (w l)) (Qu j)
abbrev LK (m:ℕ) (hm:0<m) (w:Fin m->ℂ):
  LI m w^2<=(m:ℝ)^2*Cm m w:=by
 have h:=GO m w
 rw [Co m hm w] at h
 simpa only [LI,pow_two,mul_assoc] using h
abbrev Gl (P:Polynomial ℂ) (hP:P.Monic) (n:ℕ)
  (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots):
  ‖P.eval 0‖=∏ j,‖z j‖:=by
 rw [CY P hP z hz,JV,norm_prod]
 simp only [zero_sub,norm_neg]
abbrev Gk (P:Polynomial ℂ) (hP:P.Monic) (n:ℕ)
  (z:Fin n->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hUnit:∀ j,‖z j‖<=1):‖P.eval 0‖<=1:=by
 rw [Gl P hP n z hz]
 exact Finset.prod_le_one (fun j _=>S1 _) (fun j _=>hUnit j)
abbrev K4 (m:ℕ) (z:Fin (m+1)->ℂ)
  (hUnit:∀ j,‖z j‖<=1):0<=K0 m z:=by
 apply div_nonneg _ (by positivity)
 apply QK
 intro j _
 nlinarith [hUnit j,S1 (z j)]
abbrev K3 (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hUnit:∀ j,‖z j‖<=1):
  K0 m z<=2*(1-‖P.eval 0‖):=by
 classical
 have hPj (j:Fin (m+1)):‖P.eval 0‖<=‖z j‖:=by
  rw [Gl P hP (m+1) z hz]
  have h:=Finset.prod_le_prod_of_subset_of_le_one
   (f:=fun l=>‖z l‖) (s:={j}) (t:=Finset.univ) (by simp)
   (fun l _=>S1 _) (fun l _ _=>hUnit l)
  simpa using h
 have hOne (j:Fin (m+1)):1-‖z j‖^2<=2*(1-‖P.eval 0‖):=by
  nlinarith [hPj j,S5 (1-‖z j‖)]
 have hSum:=QG (fun j (_:j∈Finset.univ)=>hOne j)
 dsimp [K0]
 apply (div_le_iff₀ (show (0:ℝ)<(m:ℝ)+1 by positivity)).mpr
 simpa only [QC,Qt,Fintype.card_fin,nsmul_eq_mul,
  Rj,Rl,mul_comm] using hSum
abbrev CP (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hP0:1/2<=‖P.eval 0‖) (ht:LI m w<=1):
  ‖P.derivative.eval 0/P.eval 0‖<=
   2*((m:ℝ)+1)*LI m w^2:=by
 classical
 let LF:=LI m w
 have ht0:0<=LF:=LJ m w
 have hProd:(∏ j,‖w j‖)<=LF^m:=by
  have hh:=Qy (fun j (_:j∈Finset.univ)=>S1 (w j))
   (fun j (_:j∈Finset.univ)=>Gp m w j)
  simpa only [Qx,Qt,Fintype.card_fin] using hh
 have hPow:LF^m<=LF^2:=pow_le_pow_of_le_one ht0 ht hm
 have hDeriv:‖P.derivative.eval 0‖<=((m:ℝ)+1)*LF^2:=by
  rw [D7 P hP m hdeg w hw,S0,Qc,norm_prod]
  simp only [zero_sub,norm_neg,Rj,Rl]
  exact RU (hProd.trans hPow) (by positivity)
 rw [RZ]
 apply (div_le_iff₀ (show 0<‖P.eval 0‖ by linarith)).mpr
 have hh:=RU hP0 (show 0<=2*((m:ℝ)+1)*LF^2 by positivity)
 change ‖P.derivative.eval 0‖<=2*((m:ℝ)+1)*LF^2*‖P.eval 0‖
 nlinarith only [hh,hDeriv]
abbrev AX (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzLow:∀ j,1/2<=‖z j‖) (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (hP0:1/2<=‖P.eval 0‖) (ht:LI m w<=1):
  ‖Cq m w‖<=2*K0 m z+
   2*(m:ℝ)^2*Cm m w:=by
 have hpne:P.eval 0≠0:=norm_ne_zero_iff.mp (by linarith:‖P.eval 0‖≠0)
 have hBase:=Zu.Cv P hP hpne m (by omega)
  hdeg z hz hzLow hzUnit w hw
 have hRatio:=CP P hP m hm hdeg w hw hP0 ht
 have hMean:=hBase.trans (div_le_div_of_nonneg_right
  (RO (le_refl (2*(∑ j,(1-‖z j‖^2)))) hRatio) (show 0<=(m:ℝ)+1 by positivity))
 have hid:(2*(∑ j,(1-‖z j‖^2))+
   2*((m:ℝ)+1)*LI m w^2)/((m:ℝ)+1)=
   2*K0 m z+2*LI m w^2:=by
  dsimp [K0]
  field_simp [show (m:ℝ)+1≠0 by positivity]<;>ring
 rw [hid] at hMean
 exact hMean.trans (by
  have hh:=LK m (by omega) w
  change _<=_
  nlinarith only [hh])
end Z8
namespace Z8
abbrev Cu (a:ℝ) (w:ℂ):
  ‖w-(a:ℂ)‖^2=a^2-2*a*w.re+‖w‖^2:=by
 simp only [Qq,Q9,Qs,Qr,
  Qh,Qf]
 ring
abbrev De (a c:ℝ) (ha0:0<=a) (ha1:a<=1)
  (hc0:0<=c) (hc1:c<=1):a<=1-c*a*(1-a):=by
 have hca:c*a<=1:=by nlinarith [RW hc0 (sub_nonneg.mpr ha1)]
 have hh:=RW (sub_nonneg.mpr hca) (sub_nonneg.mpr ha1)
 nlinarith only [hh]
abbrev Df (a c:ℝ) (ha:0<a) (ha1:a<=1)
  (hc0:0<=c) (hc1:c<=1) (w:ℂ)
  (hFar:1-c*a*(1-a)<=‖w-(a:ℂ)‖):
  w.re<=‖w‖^2/(2*a)∧
   1-a+w.re<=‖w‖^2/(2*a)+c*(1-a):=by
 have hRad:=De a c ha.le ha1 hc0 hc1
 have hRad0:0<=1-c*a*(1-a):=ha.le.trans hRad
 have hSq:=pow_le_pow_left₀ hRad0 hFar 2
 rw [Cu] at hSq
 have hSqRad:=pow_le_pow_left₀ ha.le hRad 2
 constructor
 ·
  apply (le_div_iff₀ (show 0<2*a by positivity)).mpr
  nlinarith only [hSq,hSqRad]
 ·
  have hid:‖w‖^2/(2*a)+c*(1-a)=
    (‖w‖^2+2*a*c*(1-a))/(2*a):=by
   field_simp [RY ha]<;>ring
  rw [hid]
  apply (le_div_iff₀ (show 0<2*a by positivity)).mpr
  nlinarith only [hSq,S5 (1-a),S5 (c*a*(1-a))]
abbrev Cr (m:ℕ) (w:Fin m->ℂ):
  (Cq m w).re=(∑ j,(w j).re)/(m:ℝ):=by
 simp only [Cq,Q3,Qo]
abbrev Bk (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a c:ℝ) (ha:0<a) (ha1:a<=1) (hc0:0<=c) (hc1:c<=1)
  (hFar:∀ j,1-c*a*(1-a)<=‖w j-(a:ℂ)‖):
  1-a+(Cq m w).re<=Cm m w/(2*a)+c*(1-a):=by
 have hmR:(0:ℝ)<m:=by exact_mod_cast hm
 have hm0:(m:ℝ)≠0:=RY hmR
 have hSum:=QG (fun j (_:j∈Finset.univ)=>
  (Df a c ha ha1 hc0 hc1 (w j) (hFar j)).2)
 have hh:=div_le_div_of_nonneg_right hSum hmR.le
 have hL:(∑ j,(1-a+(w j).re))/(m:ℝ)=
   1-a+(Cq m w).re:=by
  simp only [QA,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul,Cr]
  field_simp [hm0]<;>ring
 have hR:(∑ j,(‖w j‖^2/(2*a)+c*(1-a)))/(m:ℝ)=
   Cm m w/(2*a)+c*(1-a):=by
  simp only [QA,QC,Qt,
   Fintype.card_fin,nsmul_eq_mul]
  rw [← QE]
  dsimp only [Cm]
  field_simp [hm0,RY ha]<;>ring
 rwa [hL,hR] at hh
abbrev Ct (m:ℕ) (hm:0<m) (w:Fin m->ℂ)
  (a c:ℝ) (ha:1/2<=a) (ha1:a<=1) (hc0:0<=c) (hc1:c<=1/2)
  (hFar:∀ j,1-c*a*(1-a)<=‖w j-(a:ℂ)‖):
  1-a<=2*Cm m w+2*‖Cq m w‖:=by
 have hGap:=Bk m hm w a c (by linarith) ha1 hc0 (by linarith) hFar
 have hK0:=Cn m w
 have hK:Cm m w/(2*a)<=Cm m w:=by
  apply (div_le_iff₀ (show 0<2*a by linarith)).mpr
  nlinarith [RW hK0 (show 0<=2*a-1 by linarith)]
 have hMu:=(abs_le.mp (Q0 (Cq m w))).1
 have hC:=RV hc1 (sub_nonneg.mpr ha1)
 nlinarith only [hGap,hK,hMu,hC]
abbrev Hc (a:ℝ) (ha0:0<=a) (ha1:a<=1) (n:ℕ):
  1-a^n<=(n:ℝ)*(1-a):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hp:a^n<=1:=pow_le_one₀ ha0 ha1
  have hh:=RW (sub_nonneg.mpr hp) (sub_nonneg.mpr ha1)
  rw [pow_succ,Rj,Rl]
  nlinarith only [ih,hh]
abbrev Il (a s u:ℝ) (ha0:0<=a) (ha1:a<=1)
  (hu:0<=u) (hs: |s| <=u) (n:ℕ):
  a^n*s<=s+(n:ℝ)*(1-a)*u:=by
 have hp:a^n<=1:=pow_le_one₀ ha0 ha1
 have hCoeff: |a^n-1| <=(n:ℝ)*(1-a):=by
  rw [abs_of_nonpos (by linarith:a^n-1<=0)]
  linarith only [Hc a ha0 ha1 n]
 have hMul:=mul_le_mul hCoeff hs (abs_nonneg s)
  (RW (Rk n) (sub_nonneg.mpr ha1))
 rw [← abs_mul] at hMul
 have hLower:=le_abs_self ((a^n-1)*s)
 nlinarith only [hMul,hLower]
abbrev B0 (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a LF:ℝ) (ha:0<=a) (ha1:a<=1) (ht:0<=LF) (ht1:LF<=1)
  (hW:∀ j,‖w j‖<=LF) (hRoot:P.eval (a:ℂ)=0):
  1+(P.eval 0).re<=((m:ℝ)+1)*(1-a+(Cq m w).re)+
   ((m:ℝ)+1)*(m:ℝ)*(1-a)*‖Cq m w‖-
   (((m:ℝ)+1)/((m:ℝ)-1))*a^(m-1)*(Hn (List.ofFn w)).re+
   ((m:ℝ)+1)*D0 m*LF^3:=by
 have hBase:=B3 P hP m hm hdeg w hw (QP P.derivative) a LF ha ha1 ht ht1 hW hRoot
 let E:ℂ:=P.eval 0+(a:ℂ)^(m+1)-
  ((m+1:ℕ):ℂ)*(a:ℂ)^m*Cq m w+
  ((m+1:ℕ):ℂ)/((m-1:ℕ):ℂ)*(a:ℂ)^(m-1)*Hn (List.ofFn w)
 have hNorm:‖E‖<=((m:ℝ)+1)*D0 m*LF^3:=by
  convert! hBase using 1
  congr 1
  dsimp only [E,Cq]
  rw [QZ]
  ring
 have hReal:=(Qn E).trans hNorm
 dsimp only [E] at hReal
 simp only [Q2,Qs,Q7,Q6,Q1,Qm,Ql,
  Q3,Complex.div_natCast_im,Complex.natCast_re,Complex.natCast_im,
  ← Complex.ofReal_pow,Qh,Qf,
  mul_zero,zero_mul,add_zero,sub_zero,zero_div,Rj,Rl] at hReal
 rw [Rm (show 1<=m by omega),Rl] at hReal
 have hPow:=Hc a ha ha1 (m+1)
 simp only [Rj,Rl] at hPow
 have hMu:=Il a (Cq m w).re ‖Cq m w‖
  ha ha1 (S1 _) (Q0 _) m
 have hMu':=RU hMu (show (0:ℝ)<=(m:ℝ)+1 by positivity)
 nlinarith only [hReal,hPow,hMu']
abbrev Jb (P:Polynomial ℂ) (hNorm:‖P.eval 0‖<=1):
  0<=1+(P.eval 0).re:=by
 have hh:=(abs_le.mp (Q0 (P.eval 0))).1
 linarith only [hh,hNorm]
abbrev J1 (P:Polynomial ℂ) (hP:P.Monic) (m:ℕ)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hUnit:∀ j,‖z j‖<=1):K0 m z<=2*(1+(P.eval 0).re):=by
 have hh:=K3 P hP m z hz hUnit
 have hRe:=(abs_le.mp (Q0 (P.eval 0))).1
 linarith only [hh,hRe]
def BZ (m:ℕ):ℝ:=
 2*((m:ℝ)+1)+2*(((m:ℝ)+1)/((m:ℝ)-1))*(m:ℝ)^4+
  2*((m:ℝ)+1)*D0 m*(m:ℝ)^2
abbrev Dr (m:ℕ) (hm:2<=m)
  (a c D k u s T LF:ℝ) (ha:1/2<=a) (ha1:a<=1)
  (hk:0<=k) (ht:0<=LF) (ht1:LF<=1)
  (hTauSq:LF^2<=(m:ℝ)^2*k)
  (hPair: |T| <=(m:ℝ)^2*LF^2)
  (hGap:1-a+s<=k/(2*a)+c*(1-a))
  (hPrimitive:D<=2*(((m:ℝ)+1)*(1-a+s)+
   ((m:ℝ)+1)*(m:ℝ)*(1-a)*u-
   (((m:ℝ)+1)/((m:ℝ)-1))*a^(m-1)*T+
   ((m:ℝ)+1)*D0 m*LF^3)):
  D<=BZ m*k+2*((m:ℝ)+1)*c*(1-a)+
   2*((m:ℝ)+1)*(m:ℝ)*(1-a)*u:=by
 have hmR:(2:ℝ)<=m:=by exact_mod_cast hm
 have hn:0<=(m:ℝ)+1:=by positivity
 have hd:0<(m:ℝ)-1:=by linarith
 have hCoef:0<=((m:ℝ)+1)/((m:ℝ)-1):=div_nonneg hn hd.le
 have hPow0:0<=a^(m-1):=S4 (by linarith) _
 have hPow1:a^(m-1)<=1:=pow_le_one₀ (by linarith) ha1
 have hPairMul:=RU (neg_le_abs T) hPow0
 have hPairPow:=RV hPow1 (abs_nonneg T)
 have hPair': -(a^(m-1)*T)<=(m:ℝ)^2*LF^2:=by
  nlinarith only [hPairMul,hPairPow,hPair]
 have hPairCoef:=RU hPair' (RW (by norm_num:(0:ℝ)<=2) hCoef)
 have hPow3:LF^3<=LF^2:=pow_le_pow_of_le_one ht ht1 (by norm_num:2<=3)
 have hErr:=RU hPow3
  (show 0<=2*((m:ℝ)+1)*D0 m by
   exact RW (RW (by norm_num) hn) (D1 m))
 have hB:0<=2*(((m:ℝ)+1)/((m:ℝ)-1))*(m:ℝ)^2+
   2*((m:ℝ)+1)*D0 m:=by
  exact add_nonneg (RW (RW (by norm_num) hCoef) (S5 _))
   (RW (RW (by norm_num) hn) (D1 m))
 have hSq:=RU hTauSq hB
 have hK:k/(2*a)<=k:=by
  apply (div_le_iff₀ (show 0<2*a by linarith)).mpr
  nlinarith only [RW hk (show 0<=2*a-1 by linarith)]
 have hGap':1-a+s<=k+c*(1-a):=hGap.trans (RO hK (le_refl (c*(1-a))))
 have hGapCoef:=RU hGap' (RW (by norm_num:(0:ℝ)<=2) hn)
 dsimp only [BZ]
 nlinarith only [hPrimitive,hPairCoef,hErr,hSq,hGapCoef]
abbrev AY (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a c:ℝ) (ha:1/2<=a) (ha1:a<=1) (hc0:0<=c) (hc1:c<=1)
  (ht:LI m w<=1) (hRoot:P.eval (a:ℂ)=0)
  (hFar:∀ j,1-c*a*(1-a)<=‖w j-(a:ℂ)‖):
  K0 m z<=BZ m*Cm m w+
   2*((m:ℝ)+1)*c*(1-a)+
   2*((m:ℝ)+1)*(m:ℝ)*(1-a)*‖Cq m w‖:=by
 have hTau0:=LJ m w
 have hW:=Gp m w
 have hUpper:=B0 P hP m hm hdeg w hw a (LI m w)
  (by linarith) ha1 hTau0 ht hW hRoot
 have hD:=J1 P hP m z hz hzUnit
 have hPrimitive:=hD.trans (RU hUpper (by norm_num:(0:ℝ)<=2))
 have hPair: |(Hn (List.ofFn w)).re| <=(m:ℝ)^2*LI m w^2:=by
  have hh:=Gu (List.ofFn w) (LI m w) hTau0 (by
   intro u hu
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hu
   exact hW j)
  simp only [List.length_ofFn] at hh
  exact (Q0 _).trans hh
 exact Dr m hm a c (K0 m z) (Cm m w)
  ‖Cq m w‖ (Cq m w).re (Hn (List.ofFn w)).re (LI m w)
  ha ha1 (Cn m w) hTau0 ht (LK m (by omega) w)
  hPair (Bk m (by omega) w a c (by linarith) ha1 hc0 hc1 hFar) hPrimitive
def F0 (m:ℕ):ℝ:=
 1+ |BZ m| +2*(m:ℝ)^2+
  2*((m:ℝ)+1)+2*((m:ℝ)+1)*(m:ℝ)
abbrev F1 (m:ℕ):
  1<=F0 m∧
   BZ m<=F0 m∧
   2*(m:ℝ)^2<=F0 m∧
   2*((m:ℝ)+1)<=F0 m∧
   2*((m:ℝ)+1)*(m:ℝ)<=F0 m:=by
 have hA:=abs_nonneg (BZ m)
 have hA':=le_abs_self (BZ m)
 have hm0:(0:ℝ)<=m:=Rk m
 have hn0:(0:ℝ)<=(m:ℝ)+1:=by positivity
 have hp:=RW hn0 hm0
 dsimp only [F0]
 refine ⟨?_,?_,?_,?_,?_⟩<;>nlinarith only [hA,hA',hm0,hn0,hp,S5 (m:ℝ)]
abbrev AZ (P:Polynomial ℂ) (hP:P.Monic)
  (m:ℕ) (hm:2<=m) (hdeg:P.natDegree=m+1)
  (z:Fin (m+1)->ℂ) (hz:(List.ofFn z:Multiset ℂ)=P.roots)
  (hzLow:∀ j,1/2<=‖z j‖) (hzUnit:∀ j,‖z j‖<=1)
  (w:Fin m->ℂ) (hw:(List.ofFn w:Multiset ℂ)=P.derivative.roots)
  (a c:ℝ) (ha:1/2<=a) (ha1:a<=1) (hc0:0<=c) (hc1:c<=1/2)
  (hP0:1/2<=‖P.eval 0‖) (ht:LI m w<=1)
  (hSmallC:F0 m*c<=1/64)
  (hSmallA:F0 m*(1-a)<=1/64)
  (hRoot:P.eval (a:ℂ)=0)
  (hFar:∀ j,1-c*a*(1-a)<=‖w j-(a:ℂ)‖):
  K0 m z<=2*F0 m*Cm m w∧
   ‖Cq m w‖<=5*F0 m*Cm m w∧
   1-a<=12*F0 m*Cm m w:=by
 obtain ⟨hC1,hCK,hCM,hCN,hCNM⟩:=F1 m
 have hk0:=Cn m w
 have hd0:0<=1-a:=sub_nonneg.mpr ha1
 have hu0:=S1 (Cq m w)
 have hBaseMean:=AX P hP m hm hdeg z hz hzLow hzUnit w hw hP0 ht
 have hMean:‖Cq m w‖<=2*K0 m z+
   F0 m*Cm m w:=by
  have hh:=RV hCM hk0
  nlinarith only [hBaseMean,hh]
 have hDelta:=Ct m (by omega) w a c ha ha1 hc0 hc1 hFar
 have hBaseD:=AY P hP m hm hdeg z hz hzUnit w hw a c
  ha ha1 hc0 (by linarith) ht hRoot hFar
 have hD:K0 m z<=F0 m*Cm m w+
   F0 m*c*(1-a)+
   F0 m*(1-a)*‖Cq m w‖:=by
  have h1:=RV hCK hk0
  have h2:=RV hCN (RW hc0 hd0)
  have h3:=RV hCNM (RW hd0 hu0)
  nlinarith only [hBaseD,h1,h2,h3]
 exact AW (F0 m) c (1-a) (K0 m z)
  (Cm m w) ‖Cq m w‖ hC1 hc0 hd0
  (K4 m z hzUnit) hk0 hu0 hMean hDelta hD hSmallC hSmallA
end Z8
namespace Z8
open Polynomial
abbrev CJ (P:Polynomial ℂ) (hdeg:P.natDegree=2)
  (a:ℝ) (ha0:0<=a) (ha1:a<=1) (hRoot:P.eval (a:ℂ)=0)
  (hUnit:∀ z:ℂ,P.eval z=0->‖z‖<=1):
  ∃ w:ℂ,P.derivative.eval w=0∧
   ‖w-(a:ℂ)‖<=1-(1/2:ℝ)*a*(1-a):=by
 obtain ⟨s,hsCard,hsUnit,hsFactor⟩:=Zx.Dj
  (n:=2) (by norm_num) hdeg
  (fun z hz=>hUnit z (Rr hz)) hRoot
 have hsOne:s.card=1:=by simpa using hsCard
 obtain ⟨z,hz⟩:=Multiset.card_eq_one.mp hsOne
 have hzUnit:‖z‖<=1:=hsUnit z (by simp [hz])
 have hFactor:P=C P.leadingCoeff*((X-C (a:ℂ))*(X-C z)):=by
  simpa only [hz,Multiset.map_singleton,Multiset.prod_singleton] using hsFactor
 let w:ℂ:=((a:ℂ)+z)/2
 refine ⟨w,?_,?_⟩
 ·
  conv_lhs=>rw [hFactor]
  simp only [derivative_C_mul,derivative_mul,derivative_sub,derivative_X,
   derivative_C,sub_zero,one_mul,mul_one,eval_mul,eval_C,eval_add,eval_sub,eval_X,eval_zero]
  dsimp [w]
  ring
 ·
  have hid:w-(a:ℂ)=(z-(a:ℂ))/2:=by dsimp [w];ring
  rw [hid,RZ]
  have h2:‖(2:ℂ)‖=2:=by norm_num
  rw [h2]
  have hNorm:=S3 z (a:ℂ)
  simp only [Qe,RD,abs_of_nonneg ha0] at hNorm
  nlinarith [S5 (1-a)]
end Z8
namespace Z8
open Polynomial Filter
abbrev EW (m:ℕ) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (Z:Fin (m+1)->ℂ) (W:Fin m->ℂ)
  (hZ:∀ j,Tendsto (fun i=>z i j) atTop (𝓝 (Z j)))
  (hW:∀ j,Tendsto (fun i=>w i j) atTop (𝓝 (W j))) (x:ℂ):
  (JU Z).derivative.eval x=
   ((m+1:ℕ):ℂ)*∏ j,(x-W j):=by
 classical
 have hleft:Tendsto (fun i=>(P i).derivative.eval x) atTop
   (𝓝 ((JU Z).derivative.eval x)):=by
  simp_rw [CY (P _) (hP _) (z _) (hz _),
   JW]
  exact tendsto_finsetSum _ (fun j _=>
   tendsto_finsetProd _ (fun l _=>tendsto_const_nhds.sub (hZ l)))
 have hright:Tendsto (fun i=>(P i).derivative.eval x) atTop
   (𝓝 (((m+1:ℕ):ℂ)*∏ j,(x-W j))):=by
  simp_rw [D7 (P _) (hP _) m (hdeg _) (w _) (hw _) x]
  exact tendsto_const_nhds.mul
   (tendsto_finsetProd _ (fun j _=>tendsto_const_nhds.sub (hW j)))
 exact tendsto_nhds_unique hleft hright
abbrev JZ {n:ℕ} (Z:Fin n->ℂ) (hZ:∀ j,‖Z j‖<=1)
  (x:ℂ) (hx:(JU Z).eval x=0):‖x‖<=1:=by
 classical
 rw [JV,Finset.prod_eq_zero_iff] at hx
 obtain ⟨j,_,hj⟩:=hx
 simpa only [sub_eq_zero.mp hj] using hZ j
abbrev BK (m:ℕ) (hm:0<m) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a e:ℕ->ℝ) (ha:Tendsto a atTop (𝓝 1)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖w i j-(a i:ℂ)‖)
  (Z:Fin (m+1)->ℂ) (W:Fin m->ℂ)
  (hZ:∀ j,Tendsto (fun i=>z i j) atTop (𝓝 (Z j)))
  (hW:∀ j,Tendsto (fun i=>w i j) atTop (𝓝 (W j))):
  JU Z=X^(m+1)-1∧
   (∀ j,W j=0)∧(∀ j,‖Z j‖=1):=by
 classical
 have hZUnit:∀ j,‖Z j‖<=1:=fun j=>
  le_of_tendsto (hZ j).norm (Eventually.of_forall (fun i=>hzUnit i j))
 have haC:Tendsto (fun i=>(a i:ℂ)) atTop (𝓝 (1:ℂ)):=by
  simpa only [QO,Qg] using Complex.continuous_ofReal.continuousAt.tendsto.comp ha
 have hQRoot:(JU Z).eval 1=0:=by
  have ht:Tendsto (fun i=>∏ j,((a i:ℂ)-z i j)) atTop
    (𝓝 (∏ j,((1:ℂ)-Z j))):=
   tendsto_finsetProd _ (fun j _=>haC.sub (hZ j))
  have hz0 (i:ℕ):(∏ j,((a i:ℂ)-z i j))=0:=by
   rw [← JV,← CY (P i) (hP i) (z i) (hz i)]
   exact hRoot i
  rw [JV]
  exact tendsto_nhds_unique ht (by simpa only [hz0] using (S7 (x:=(0:ℂ))))
 have hFarW (j:Fin m):1<=‖W j-1‖:=by
  have ht:=((hW j).sub haC).norm
  have hr:Tendsto (fun i=>1-e i) atTop (𝓝 (1:ℝ)):=by
   simpa only [sub_zero] using (S7 (x:=(1:ℝ))).sub he
  exact le_of_tendsto_of_tendsto hr ht (Eventually.of_forall (fun i=>hFar i j))
 have hFarQ (x:ℂ) (hx:(JU Z).derivative.eval x=0):1<=‖x-1‖:=by
  rw [EW m P hP hdeg z hz w hw Z W hZ hW x] at hx
  have hn:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp _)
  obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hn)
  simpa only [sub_eq_zero.mp hj] using hFarW j
 have hClass:=Zx.Ko (n:=m+1) (by omega)
  (JY Z)
  (fun x hx=>JZ Z hZUnit x (Rr hx)) hQRoot
 have hExt:JU Z=X^(m+1)-1:=by
  rcases hClass with ⟨x,hx,hlt⟩ | hExt
  ·
   exact False.elim (not_lt_of_ge (hFarQ x hx) hlt)
  ·
   simpa only [(JX Z).leadingCoeff,C_1,one_mul] using hExt
 refine ⟨hExt,?_,?_⟩
 ·
  intro j
  have hw0:(JU Z).derivative.eval (W j)=0:=by
   rw [EW m P hP hdeg z hz w hw Z W hZ hW]
   have hprod:(∏ l,(W j-W l))=0:=
    Finset.prod_eq_zero (Qu j) (sub_self _)
   rw [hprod,mul_zero]
  rw [hExt,derivative_sub,derivative_X_pow,derivative_one] at hw0
  simp only [sub_zero,eval_mul,eval_C,eval_pow,eval_X] at hw0
  have hn:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp _)
  exact eq_zero_of_pow_eq_zero (by simpa only [Ri] using (mul_eq_zero.mp hw0).resolve_left hn)
 ·
  intro j
  have hz0:(JU Z).eval (Z j)=0:=by
   rw [JV]
   exact Finset.prod_eq_zero (Qu j) (sub_self _)
  rw [hExt] at hz0
  have hp:(Z j)^(m+1)=1:=by
   have hh:(Z j)^(m+1)-1=0:=by simpa only [eval_sub,eval_pow,eval_X,eval_one] using hz0
   exact sub_eq_zero.mp hh
  have hn:=congrArg norm hp
  rw [S2,norm_one] at hn
  exact (pow_left_inj₀ (S1 _) (by norm_num) (Rp m)).mp (by simpa using hn)
end Z8
namespace Z8
abbrev Dg (n m:ℕ) (z:ℕ->Fin n->ℂ) (w:ℕ->Fin m->ℂ)
  (hz:∀ i j,‖z i j‖<=1) (hw:∀ i j,‖w i j‖<=1):
  ∃(phi:ℕ->ℕ),StrictMono phi∧
   ∃(Z:Fin n->ℂ) (W:Fin m->ℂ),
    (∀ j,Tendsto (fun i=>z (phi i) j) atTop (𝓝 (Z j)))∧
    (∀ j,Tendsto (fun i=>w (phi i) j) atTop (𝓝 (W j))):=by
 have hzMem (i:ℕ):z i∈Metric.closedBall (0:Fin n->ℂ) 1:=by
  rw [R0,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)<=1)).mpr (hz i)
 obtain ⟨Z,hZmem,phi,hphi,hZ⟩:=
  (isCompact_closedBall (0:Fin n->ℂ) 1).tendsto_subseq hzMem
 have hwMem (i:ℕ):w (phi i)∈Metric.closedBall (0:Fin m->ℂ) 1:=by
  rw [R0,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)<=1)).mpr (hw (phi i))
 obtain ⟨W,hWmem,psi,hpsi,hW⟩:=
  (isCompact_closedBall (0:Fin m->ℂ) 1).tendsto_subseq hwMem
 refine ⟨phi ∘ psi,hphi.comp hpsi,Z,W,?_,?_⟩
 ·
  intro j
  exact (((continuous_apply j).tendsto Z).comp hZ).comp hpsi.tendsto_atTop
 ·
  intro j
  exact ((continuous_apply j).tendsto W).comp hW
abbrev FI (m:ℕ) (hm:0<m)
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a e:ℕ->ℝ) (ha:Tendsto a atTop (𝓝 1)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖w i j-(a i:ℂ)‖):
  ∃(phi:ℕ->ℕ),StrictMono phi∧
   (∀ j,Tendsto (fun i=>w (phi i) j) atTop (𝓝 0))∧
   (∀ j,Tendsto (fun i=>‖z (phi i) j‖) atTop (𝓝 1))∧
   Tendsto (fun i=>(P (phi i)).eval 0) atTop (𝓝 (-1:ℂ)):=by
 obtain ⟨phi,hphi,Z,W,hZ,hW⟩:=Dg (m+1) m z w hzUnit hwUnit
 obtain ⟨hExt,hW0,hZ1⟩:=BK m hm
  (P ∘ phi) (fun i=>hP _) (fun i=>hdeg _) (z ∘ phi) (fun i=>hz _)
  (fun i=>hzUnit _) (w ∘ phi) (fun i=>hw _) (a ∘ phi) (e ∘ phi)
  (ha.comp hphi.tendsto_atTop) (he.comp hphi.tendsto_atTop)
  (fun i=>hRoot _) (fun i=>hFar _) Z W hZ hW
 refine ⟨phi,hphi,?_,?_,?_⟩
 ·
  intro j
  simpa only [hW0 j] using hW j
 ·
  intro j
  simpa only [hZ1 j] using (hZ j).norm
 ·
  have ht:Tendsto (fun i=>∏ j,((0:ℂ)-z (phi i) j)) atTop
    (𝓝 (∏ j,((0:ℂ)-Z j))):=
   tendsto_finsetProd _ (fun j _=>tendsto_const_nhds.sub (hZ j))
  have hval:(∏ j,((0:ℂ)-Z j))= -1:=by
   rw [← JV,hExt]
   simp [zero_pow (show m+1≠0 by omega)]
  have heval (i:ℕ):(P (phi i)).eval 0=∏ j,((0:ℂ)-z (phi i) j):=by
   rw [CY (P (phi i)) (hP _) (z _) (hz _),JV]
  simpa only [← heval,hval] using ht
end Z8
namespace Z8
open Polynomial Filter
abbrev EX (m:ℕ) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a e:ℕ->ℝ) (A:ℝ) (ha:Tendsto a atTop (𝓝 A)) (he:Tendsto e atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-e i<=‖w i j-(a i:ℂ)‖)
  (Z:Fin (m+1)->ℂ) (W:Fin m->ℂ)
  (hZ:∀ j,Tendsto (fun i=>z i j) atTop (𝓝 (Z j)))
  (hW:∀ j,Tendsto (fun i=>w i j) atTop (𝓝 (W j)))
  (hStrict:∀ Q:Polynomial ℂ,Q.Monic->Q.natDegree=m+1->
   Q.eval (A:ℂ)=0->(∀ x:ℂ,Q.eval x=0->‖x‖<=1)->
   ∃ x:ℂ,Q.derivative.eval x=0∧‖x-(A:ℂ)‖<1):False:=by
 classical
 have hZUnit:∀ j,‖Z j‖<=1:=fun j=>
  le_of_tendsto (hZ j).norm (Eventually.of_forall (fun i=>hzUnit i j))
 have haC:Tendsto (fun i=>(a i:ℂ)) atTop (𝓝 (A:ℂ)):=
  by simpa only [QO] using Complex.continuous_ofReal.continuousAt.tendsto.comp ha
 have hQRoot:(JU Z).eval (A:ℂ)=0:=by
  have ht:=tendsto_finsetProd Finset.univ (fun j _=>haC.sub (hZ j))
  have hz0 (i:ℕ):(∏ j,((a i:ℂ)-z i j))=0:=by
   rw [← JV,← CY (P i) (hP i) (z i) (hz i)]
   exact hRoot i
  rw [JV]
  exact tendsto_nhds_unique ht (by simpa only [hz0] using (S7 (x:=(0:ℂ))))
 obtain ⟨x,hx,hlt⟩:=hStrict (JU Z) (JX Z)
  (JY Z) hQRoot (JZ Z hZUnit)
 rw [EW m P hP hdeg z hz w hw Z W hZ hW x] at hx
 have hn:((m+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Rp _)
 obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hn)
 have hFarW:1<=‖W j-(A:ℂ)‖:=
  le_of_tendsto_of_tendsto (by simpa only [sub_zero] using ((S7 (x:=(1:ℝ))).sub he))
   ((hW j).sub haC).norm (Eventually.of_forall (fun i=>hFar i j))
 have hxj:x=W j:=sub_eq_zero.mp hj
 rw [hxj] at hlt
 exact not_lt_of_ge hFarW hlt
end Z8
namespace Z8
abbrev FW
  (m:ℕ) (hm:2<=m) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i) (hc1:∀ i,c i<=1/2)
  (ha:Tendsto a atTop (𝓝 1)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖)
  (hW:∀ j,Tendsto (fun i=>w i j) atTop (𝓝 0))
  (hZ:∀ j,Tendsto (fun i=>‖z i j‖) atTop (𝓝 1))
  (hP0:Tendsto (fun i=>(P i).eval 0) atTop (𝓝 (-1:ℂ))):False:=by
 have hmR:(0:ℝ)<m:=by exact_mod_cast (show 0<m by omega)
 let C:=F0 m
 let K:ℝ:=12*C
 have hC1:1<=C:=(F1 m).1
 have hC0:0<=C:=by linarith
 have hK0:0<=K:=RW (by norm_num) hC0
 have hTau:Tendsto (fun i=>LI m (w i)) atTop (𝓝 0):=by
  have ht:=tendsto_finsetSum Finset.univ (fun j _=>(hW j).norm)
  simpa only [LI,norm_zero,QD] using ht
 have hEnergy:Tendsto (fun i=>Cm m (w i)) atTop (𝓝 0):=by
  have ht:=(tendsto_finsetSum Finset.univ (fun j _=>(hW j).norm.pow 2)).div_const (m:ℝ)
  simpa only [Cm,Rq,QO,norm_zero,zero_pow (by norm_num:2≠0),
   QD,zero_div] using ht
 have hOriginNorm:Tendsto (fun i=>‖(P i).eval 0‖) atTop (𝓝 1):=by
  simpa only [norm_neg,norm_one] using hP0.norm
 have hCc:Tendsto (fun i=>C*c i) atTop (𝓝 0):=by
  simpa only [mul_zero] using (S7 (x:=C)).mul hc
 have hCd:Tendsto (fun i=>C*(1-a i)) atTop (𝓝 0):=by
  simpa only [sub_self,mul_zero] using
   (S7 (x:=C)).mul ((S7 (x:=(1:ℝ))).sub ha)
 have hAHalf:∀ᶠ i in atTop,1/2<=a i:=
  (ha.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1))).mono (fun i hi=>hi.le)
 have hTauOne:∀ᶠ i in atTop,LI m (w i)<=1:=
  (hTau.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))).mono (fun i hi=>hi.le)
 have hZHalf:∀ᶠ i in atTop,∀ j,1/2<=‖z i j‖:=
  eventually_all.mpr (fun j=>
   ((hZ j).eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1))).mono (fun i hi=>hi.le))
 have hOriginHalf:∀ᶠ i in atTop,1/2<=‖(P i).eval 0‖:=
  (hOriginNorm.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1))).mono (fun i hi=>hi.le)
 have hSmallC:∀ᶠ i in atTop,C*c i<=1/64:=
  (hCc.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/64))).mono (fun i hi=>hi.le)
 have hSmallA:∀ᶠ i in atTop,C*(1-a i)<=1/64:=
  (hCd.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/64))).mono (fun i hi=>hi.le)
 obtain ⟨N,hN⟩:=eventually_atTop.mp
  (hAHalf.and (hTauOne.and (hZHalf.and (hOriginHalf.and (hSmallC.and hSmallA)))))
 have hBounds (i:ℕ):=by
  obtain ⟨hA,hT,hZl,hO,hSC,hSA⟩:=hN (i+N) (by omega)
  exact AZ (P (i+N)) (hP _) m hm (hdeg _)
   (z (i+N)) (hz _) hZl (hzUnit _) (w (i+N)) (hw _)
   (a (i+N)) (c (i+N)) hA (ha1 _).le (hc0 _) (hc1 _) hO hT hSC hSA (hRoot _) (hFar _)
 have hMean (i:ℕ):‖Cq m (w (i+N))‖<=K*Cm m (w (i+N)):=by
  have hh:=(hBounds i).2.1
  have hnonneg:=RW hC0 (Cn m (w (i+N)))
  dsimp only [K,C] at hh ⊢
  nlinarith only [hh,hnonneg]
 have hDelta (i:ℕ):1-a (i+N)<=K*Cm m (w (i+N)):=(hBounds i).2.2
 have hEnergyPos (i:ℕ):0<Cm m (w (i+N)):=by
  by_contra hNot
  have hh:=mul_nonpos_of_nonneg_of_nonpos hK0 (le_of_not_gt hNot)
  have hD:=hDelta i
  have hA:=ha1 (i+N)
  linarith
 have hSum (i:ℕ):‖∑ j,w (i+N) j‖<=(m:ℝ)*K*Cm m (w (i+N)):=by
  have hh:=hMean i
  dsimp only [Cq] at hh
  rw [RZ,Qc] at hh
  have hh':=(div_le_iff₀ hmR).mp hh
  nlinarith only [hh']
 have hRe (i:ℕ) (j:Fin m):(w (i+N) j).re<=‖w (i+N) j‖^2/(2*a (i+N)):=
  (Df (a (i+N)) (c (i+N)) (ha0 _) (ha1 _).le (hc0 _)
   (by have hh:=hc1 (i+N);linarith) (w (i+N) j) (hFar _ j)).1
 have hPair:=Hq m (fun i=>w (i+N))
  (fun i=>a (i+N)) (fun i=>LI m (w (i+N)))
  (fun i=>Cm m (w (i+N))) K hK0 (fun i=>ha0 _)
  (ha.comp (tendsto_add_atTop_nat N)) (fun i=>LJ _ _)
  (hTau.comp (tendsto_add_atTop_nat N)) hEnergyPos
  (hEnergy.comp (tendsto_add_atTop_nat N))
  (fun i=>Co m (by omega) (w (i+N)))
  (fun i j=>Gp _ _ _) hRe hSum
 let B:ℝ:=((m:ℝ)+1)*D0 m*(m:ℝ)^2
 have hMain (i:ℕ):0<=((m:ℝ)+1)*(1-a (i+N)+(Cq m (w (i+N))).re)+
   ((m:ℝ)+1)*(m:ℝ)*(1-a (i+N))*‖Cq m (w (i+N))‖-
   (((m:ℝ)+1)/((m:ℝ)-1))*a (i+N)^(m-1)*(Hn (List.ofFn (w (i+N)))).re+
   B*LI m (w (i+N))*Cm m (w (i+N)):=by
  obtain ⟨hA,hT,hZl,hO,hSC,hSA⟩:=hN (i+N) (by omega)
  have hLower:=Jb (P (i+N))
   (Gk (P (i+N)) (hP _) (m+1) (z (i+N)) (hz _) (hzUnit _))
  have hUpper:=B0 (P (i+N)) (hP _) m hm (hdeg _) (w (i+N)) (hw _)
   (a (i+N)) (LI m (w (i+N))) (ha0 _).le (ha1 _).le
   (LJ _ _) hT (Gp _ _) (hRoot _)
  have hErr:=RU (LK m (by omega) (w (i+N)))
   (show 0<=((m:ℝ)+1)*D0 m*LI m (w (i+N)) from
    RW (RW (by positivity) (D1 m)) (LJ _ _))
  dsimp only [B]
  nlinarith only [hLower,hUpper,hErr]
 exact DF m hm (fun i=>a (i+N)) (fun i=>c (i+N))
  (fun i=>Cm m (w (i+N))) (fun i=>‖Cq m (w (i+N))‖)
  (fun i=>(Cq m (w (i+N))).re) (fun i=>(Hn (List.ofFn (w (i+N)))).re)
  (fun i=>LI m (w (i+N))) K B hK0 (fun i=>ha0 _) (fun i=>(ha1 _).le)
  (ha.comp (tendsto_add_atTop_nat N)) (fun i=>hc0 _) (hc.comp (tendsto_add_atTop_nat N))
  hEnergyPos (hTau.comp (tendsto_add_atTop_nat N)) hPair hDelta hMean
  (fun i=>Bk m (by omega) (w (i+N)) (a (i+N)) (c (i+N))
   (ha0 _) (ha1 _).le (hc0 _) (by have hh:=hc1 (i+N);linarith) (hFar _)) hMain
abbrev FS
  (m:ℕ) (hm:2<=m) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i) (hc1:∀ i,c i<=1/2)
  (ha:Tendsto a atTop (𝓝 1)) (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i j,1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖):False:=by
 let e (i:ℕ):ℝ:=c i*a i*(1-a i)
 have he:Tendsto e atTop (𝓝 0):=by
  simpa only [e,sub_self,zero_mul] using
   (hc.mul ha).mul ((S7 (x:=(1:ℝ))).sub ha)
 obtain ⟨phi,hphi,hW,hZ,hP0⟩:=FI m (by omega)
  P hP hdeg z hz hzUnit w hw hwUnit a e ha he hRoot hFar
 exact FW m hm (P ∘ phi) (fun i=>hP _)
  (fun i=>hdeg _) (z ∘ phi) (fun i=>hz _) (fun i=>hzUnit _)
  (w ∘ phi) (fun i=>hw _) (a ∘ phi) (c ∘ phi)
  (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>hc0 _) (fun i=>hc1 _)
  (ha.comp hphi.tendsto_atTop) (hc.comp hphi.tendsto_atTop)
  (fun i=>hRoot _) (fun i=>hFar _) hW hZ hP0
abbrev FR
  (m:ℕ) (hm:0<m) (P:ℕ->Polynomial ℂ)
  (hP:∀ i,(P i).Monic) (hdeg:∀ i,(P i).natDegree=m+1)
  (hUnit:∀ i x,(P i).eval x=0->‖x‖<=1)
  (z:ℕ->Fin (m+1)->ℂ)
  (hz:∀ i,(List.ofFn (z i):Multiset ℂ)=(P i).roots)
  (hzUnit:∀ i j,‖z i j‖<=1)
  (w:ℕ->Fin m->ℂ)
  (hw:∀ i,(List.ofFn (w i):Multiset ℂ)=(P i).derivative.roots)
  (hwUnit:∀ i j,‖w i j‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i) (hc1:∀ i,c i<=1/2)
  (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i x,(P i).derivative.eval x=0->
   1-c i*a i*(1-a i)<‖x-(a i:ℂ)‖)
  (hStrict:∀ Q:Polynomial ℂ,Q.natDegree=m+1->
   ∀ A:ℝ,0<=A->A<1->Q.eval (A:ℂ)=0->
   (∀ x:ℂ,Q.eval x=0->‖x‖<=1)->
   ∃ x:ℂ,Q.derivative.eval x=0∧‖x-(A:ℂ)‖<1):False:=by
 have hFarArray (i:ℕ) (j:Fin m):
   1-c i*a i*(1-a i)<=‖w i j-(a i:ℂ)‖:=by
  apply (hFar i (w i j) ?_).le
  apply Rr
  rw [← hw i]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
 by_cases hm1:m=1
 ·
  have hdeg2:(P 0).natDegree=2:=by simpa only [hm1] using hdeg 0
  obtain ⟨x,hx,hBound⟩:=CJ (P 0) hdeg2 (a 0)
   (ha0 0).le (ha1 0).le (hRoot 0) (hUnit 0)
  have hMul:=RV (hc1 0)
   (RW (ha0 0).le (sub_nonneg.mpr (ha1 0).le))
  have hRadius:1-(1/2:ℝ)*a 0*(1-a 0)<=
    1-c 0*a 0*(1-a 0):=by nlinarith only [hMul]
  exact not_lt_of_ge (hBound.trans hRadius) (hFar 0 x hx)
 have hm2:2<=m:=by omega
 obtain ⟨A,hA,phi,hphi,hLimit⟩:=isCompact_Icc.tendsto_subseq
  (fun i=>(show a i∈Set.Icc (0:ℝ) 1 from ⟨(ha0 i).le,(ha1 i).le⟩))
 by_cases hA1:A=1
 ·
  exact FS m hm2 (P ∘ phi) (fun i=>hP _)
   (fun i=>hdeg _) (z ∘ phi) (fun i=>hz _) (fun i=>hzUnit _)
   (w ∘ phi) (fun i=>hw _) (fun i=>hwUnit _) (a ∘ phi) (c ∘ phi)
   (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>hc0 _) (fun i=>hc1 _)
   (by simpa only [hA1] using hLimit) (hc.comp hphi.tendsto_atTop)
   (fun i=>hRoot _) (fun i=>hFarArray _)
 have hAlt:A<1:=RT hA.2 hA1
 let e (i:ℕ):ℝ:=c (phi i)*a (phi i)*(1-a (phi i))
 have he:Tendsto e atTop (𝓝 0):=by
  simpa only [e,QO,zero_mul] using
   ((hc.comp hphi.tendsto_atTop).mul hLimit).mul
    ((S7 (x:=(1:ℝ))).sub hLimit)
 obtain ⟨psi,hpsi,Z,W,hZ,hW⟩:=Dg (m+1) m
  (z ∘ phi) (w ∘ phi) (fun i=>hzUnit _) (fun i=>hwUnit _)
 exact EX m (P ∘ phi ∘ psi) (fun i=>hP _)
  (fun i=>hdeg _) (z ∘ phi ∘ psi) (fun i=>hz _) (fun i=>hzUnit _)
  (w ∘ phi ∘ psi) (fun i=>hw _) (a ∘ phi ∘ psi) (e ∘ psi) A
  (hLimit.comp hpsi.tendsto_atTop) (he.comp hpsi.tendsto_atTop)
  (fun i=>hRoot _) (fun i=>hFarArray _) Z W hZ hW
  (fun Q hMonic hDegree hQR hQU=>hStrict Q hDegree A hA.1 hAlt hQR hQU)
end Z8
namespace Zw
abbrev CI (m:ℕ->ℕ):
  (∃(phi:ℕ->ℕ),StrictMono phi∧∃ M:ℕ,∀ i,m (phi i)=M)∨
  (∃(phi:ℕ->ℕ),StrictMono phi∧
   Tendsto (fun i=>(m (phi i):ℝ)) atTop atTop):=by
 classical
 by_cases hLarge:∀ N:ℕ,∃ᶠ i in atTop,N<=m i
 ·
  obtain ⟨phi,hphi,hBound⟩:=extraction_forall_of_frequently hLarge
  refine Or.inr ⟨phi,hphi,?_⟩
  have hNat:Tendsto (fun i=>m (phi i)) atTop atTop:=
   tendsto_atTop_mono hBound tendsto_id
  exact (tendsto_natCast_atTop_atTop:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop).comp hNat
 ·
  obtain ⟨N,hN⟩:=not_forall.mp hLarge
  have hBound:∀ᶠ i in atTop,m i<N:=
   (not_frequently.mp hN).mono (fun i hi=>Nat.lt_of_not_ge hi)
  have hFiber:∃ v:Fin N,∃ᶠ i in atTop,m i=v.val:=by
   by_contra hNone
   have hNone' (v:Fin N): ¬ ∃ᶠ i in atTop,m i=v.val:=
    fun hv=>hNone ⟨v,hv⟩
   have hAvoid:∀ᶠ i in atTop,∀ v:Fin N,m i≠v.val:=
    eventually_all.mpr (fun v=>not_frequently.mp (hNone' v))
   obtain ⟨i,hi,hAvoidI⟩:=(hBound.and hAvoid).exists
   exact hAvoidI ⟨m i,hi⟩ rfl
  obtain ⟨v,hv⟩:=hFiber
  obtain ⟨phi,hphi,hEqual⟩:=extraction_of_frequently_atTop hv
  exact Or.inl ⟨phi,hphi,v.val,hEqual⟩
end Zw
namespace Zw
def Ci (i:ℕ):ℝ:=1/((i:ℝ)+2)
abbrev Ck (i:ℕ):0<Ci i:=by
 exact one_div_pos.mpr (by positivity)
abbrev Cj (i:ℕ):Ci i<=1/2:=by
 dsimp only [Ci]
 apply (div_le_iff₀ (show (0:ℝ)<(i:ℝ)+2 by positivity)).mpr
 nlinarith [Rk (α:=ℝ) i]
abbrev Cl:Tendsto Ci atTop (𝓝 0):=by
 have hh:=(tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
 change Tendsto (fun i:ℕ=>1/((i:ℝ)+2)) atTop (𝓝 0)
 simpa only [QO,Rj,Nat.cast_ofNat] using hh
def AH:Prop:=
 ∀ n:ℕ,2<=n->∀ Q:Polynomial ℂ,Q.natDegree=n->
  ∀ A:ℝ,0<=A->A<1->Q.eval (A:ℂ)=0->
  (∀ x:ℂ,Q.eval x=0->‖x‖<=1)->
  ∃ x:ℂ,Q.derivative.eval x=0∧‖x-(A:ℂ)‖<1
abbrev FV (hStrict:AH)
  (P:ℕ->Polynomial ℂ) (hP:∀ i,(P i).Monic)
  (hDegree:∀ i,2<=(P i).natDegree)
  (hUnit:∀ i x,(P i).eval x=0->‖x‖<=1)
  (a c:ℕ->ℝ) (ha0:∀ i,0<a i) (ha1:∀ i,a i<1)
  (hc0:∀ i,0<=c i) (hc1:∀ i,c i<=1/2)
  (hc:Tendsto c atTop (𝓝 0))
  (hRoot:∀ i,(P i).eval (a i:ℂ)=0)
  (hFar:∀ i x,(P i).derivative.eval x=0->
   1-c i*a i*(1-a i)<‖x-(a i:ℂ)‖):False:=by
 classical
 let m (i:ℕ):ℕ:=(P i).natDegree-1
 have hm (i:ℕ):0<m i:=by dsimp [m];have hh:=hDegree i;omega
 have hdeg (i:ℕ):(P i).natDegree=m i+1:=by
  dsimp [m]
  have hh:=hDegree i
  omega
 rcases CI m with ⟨phi,hphi,M,hM⟩ | ⟨phi,hphi,hInfinity⟩
 ·
  have hMpos:0<M:=by have hh:=hm (phi 0);rwa [hM 0] at hh
  have hdegM (i:ℕ):(P (phi i)).natDegree=M+1:=by rw [← hM i];exact hdeg _
  have hArrays (i:ℕ):=Zr.B2 (P (phi i)) M hMpos
   (hdegM i) (hUnit (phi i))
  choose z w hz hw hzUnit hwUnit using hArrays
  exact Z8.FR M hMpos (P ∘ phi) (fun i=>hP _)
   hdegM (fun i=>hUnit _) z hz hzUnit w hw hwUnit (a ∘ phi) (c ∘ phi)
   (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>hc0 _) (fun i=>hc1 _)
   (hc.comp hphi.tendsto_atTop) (fun i=>hRoot _) (fun i=>hFar _)
   (fun Q hQdeg A hA0 hA1 hQR hQU=>hStrict (M+1) (by omega) Q hQdeg A hA0 hA1 hQR hQU)
 ·
  have hArrays (i:ℕ):=Zr.B2 (P (phi i)) (m (phi i)) (hm _)
   (hdeg _) (hUnit (phi i))
  choose z w hz hw hzUnit hwUnit using hArrays
  have hFarArray (i:ℕ) (j:Fin (m (phi i))):
    1-c (phi i)*a (phi i)*(1-a (phi i))<=‖w i j-(a (phi i):ℂ)‖:=by
   apply (hFar (phi i) (w i j) ?_).le
   apply Rr
   rw [← hw i]
   exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact FU (P ∘ phi) (fun i=>hP _)
   (m ∘ phi) (fun i=>hm _) hInfinity (fun i=>hdeg _) z hz hzUnit w hw hwUnit
   (a ∘ phi) (c ∘ phi) (fun i=>ha0 _) (fun i=>ha1 _) (fun i=>hc0 _)
   (hc.comp hphi.tendsto_atTop) (fun i=>hRoot _) hFarArray
abbrev LU
  (hStrict:AH)
  (hBoundary:∀ P:Polynomial ℂ,2<=P.natDegree->P.eval 1=0->
   (∀ z:ℂ,P.eval z=0->‖z‖<=1)->
   ∃ w:ℂ,P.derivative.eval w=0∧‖w-1‖<=1)
  (hNoFailed:∀(P:ℕ->Polynomial ℂ),(∀ i,(P i).Monic)->
   (∀ i,2<=(P i).natDegree)->(∀ i z,(P i).eval z=0->‖z‖<=1)->
   ∀(a:ℕ->ℝ),(∀ i,0<a i)->(∀ i,a i<1)->
   (∀ i,(P i).eval (a i:ℂ)=0)->
   (∀ i w,(P i).derivative.eval w=0->
    1-Ci i*a i*(1-a i)<‖w-(a i:ℂ)‖)->False):
  ∃ c:ℝ,0<c∧
   ∀ a:ℝ,0<=a->a<=1->
   ∀ P:Polynomial ℂ,2<=P.natDegree->P.eval (a:ℂ)=0->
   (∀ z:ℂ,P.eval z=0->‖z‖<=1)->
   ∃ w:ℂ,P.derivative.eval w=0∧‖w-(a:ℂ)‖<=1-c*a*(1-a):=by
 classical
 let Good (c:ℝ):Prop:=
  ∀ a:ℝ,0<=a->a<=1->
   ∀ P:Polynomial ℂ,2<=P.natDegree->P.eval (a:ℂ)=0->
   (∀ z:ℂ,P.eval z=0->‖z‖<=1)->
   ∃ w:ℂ,P.derivative.eval w=0∧‖w-(a:ℂ)‖<=1-c*a*(1-a)
 change ∃ c:ℝ,0<c∧Good c
 by_contra hNot
 have hBad (c:ℝ) (hc:0<c): ¬ Good c:=fun hG=>hNot ⟨c,hc,hG⟩
 have hCounter (i:ℕ):∃(a:ℝ) (Q:Polynomial ℂ),
   0<a∧a<1∧Q.Monic∧2<=Q.natDegree∧Q.eval (a:ℂ)=0∧
   (∀ z:ℂ,Q.eval z=0->‖z‖<=1)∧
   (∀ w:ℂ,Q.derivative.eval w=0->
    1-Ci i*a*(1-a)<‖w-(a:ℂ)‖):=by
  have hh:=hBad (Ci i) (Ck i)
  dsimp only [Good] at hh
  push_neg at hh
  obtain ⟨a,ha0,ha1,P,hdeg,hRoot,hUnit,hFar⟩:=hh
  have haPos:0<a:=by
   by_contra hNoPos
   have hA0:a=0:=le_antisymm (le_of_not_gt hNoPos) ha0
   obtain ⟨w,hw,hBound⟩:=hStrict P.natDegree hdeg P rfl 0 (by norm_num)
    (by norm_num) (by simpa only [hA0,Qk] using hRoot) hUnit
   have hF:=hFar w hw
   simp only [hA0,Qk,mul_zero,zero_mul,sub_zero] at hF hBound
   linarith
  have haLt:a<1:=by
   by_contra hNoLt
   have hA1:a=1:=le_antisymm ha1 (le_of_not_gt hNoLt)
   obtain ⟨w,hw,hBound⟩:=hBoundary P hdeg
    (by simpa only [hA1,Qg] using hRoot) hUnit
   have hF:=hFar w hw
   simp only [hA1,Qg,sub_self,mul_zero,sub_zero] at hF
   exact not_lt_of_ge hBound hF
  have hPne:P≠0:=by
   intro hZero
   rw [hZero,Polynomial.natDegree_zero] at hdeg
   omega
  obtain ⟨Q,hQ,hDegree,hZeros,hCritical⟩:=
   Zr.Di P hPne
  refine ⟨a,Q,haPos,haLt,hQ,?_,?_,?_,?_⟩
  ·
   rwa [hDegree]
  ·
   exact (hZeros _).mpr hRoot
  ·
   intro z hz
   exact hUnit z ((hZeros z).mp hz)
  ·
   intro w hw
   exact hFar w ((hCritical w).mp hw)
 choose a P ha0 ha1 hMonic hDegree hRoot hUnit hFar using hCounter
 exact hNoFailed P hMonic hDegree hUnit a ha0 ha1 hRoot hFar
end Zw
namespace Zw
abbrev LV (hStrict:AH):
  ∃ c:ℝ,0<c∧
   ∀ a:ℝ,0<=a->a<=1->
   ∀ P:Polynomial ℂ,2<=P.natDegree->P.eval (a:ℂ)=0->
   (∀ z:ℂ,P.eval z=0->‖z‖<=1)->
   ∃ w:ℂ,P.derivative.eval w=0∧‖w-(a:ℂ)‖<=1-c*a*(1-a):=by
 apply LU hStrict
 ·
  intro P hDegree hRoot hUnit
  exact Zx.Kz (n:=P.natDegree) hDegree rfl
   (fun z hz=>hUnit z (Rr hz)) hRoot
 ·
  intro P hP hDegree hUnit a ha0 ha1 hRoot hFar
  exact FV hStrict P hP hDegree hUnit a Ci
   ha0 ha1 (fun i=>(Ck i).le) Cj
   Cl hRoot hFar
end Zw
theorem OMA.solution:type_of% @OMA.S_arxiv_2506_12951.main:=by
 apply Zw.LV
 intro n hn Q hDegree A hA0 hA1 hRoot hUnit
 exact Zx.KC hn hDegree
  (fun z hz=>hUnit z (Rr hz)) hA0 hA1 hRoot
end
