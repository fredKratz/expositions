import OMAStatements.S_mo_107534
import Mathlib

-- Problem: mo-107534, log-convexity of Q_n(x) = σ_{n+1}(x)/σ_n(x) on ℝ for every n ≥ 2 (MathOverflow 107534)
-- Upstream: formal-conjectures statements/mo-107534.lean (declaration OMA.S_mo_107534.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)
-- Route: main ⟸ Fnf n x ≥ 0 for all n ≥ 2 and all real x (variance identity, `main_of_Fnf`), where
-- `Fnf = (1+2S)A² - S(1+S)B` is the normal form with weights (k/(n+1))^x. By regions of x:
--   x ≤ -1: `fnf_neg` / `G_neg`;  -1 < x ≤ 0: the F-route strip `stripBand` for (x+1)log(n+1) ≥ 1 and the
--   Khintchine reduction `F_of_K` near x = -1;  0 ≤ x ≤ 2: `fnf_02` (strips `strip01`, `stripF12`);
--   2 ≤ x ≤ 3 and (N ≥ 23) 3 ≤ x ≤ 10: F-route strips;  x ≥ 3: the E-route (`G_all_of_E`): E_N for N ≥ 5 from the Π-certificate
--   interface `econd_of_Pol` (shifted EM2 and UG+ upper bounds for σ_{N-1}) and `econd_chi` for x ≥ 3N.
--   n = 2, 3 (N = 3, 4) for every x: `D3_sum`, `D4_sum` and the inductions `C_all'`.

namespace WCM107534D4
noncomputable def bb1 (a b:ℝ) (m:ℕ):List ℕ->ℕ->ℝ
  | [],_=>0
  | c::cs,i=>(c:ℝ)*(a^i*b^(m-i))+bb1 a b m cs (i+1)
noncomputable def bb2 (a b:ℝ) (m:ℕ) (c d:ℝ) (k:ℕ):List (List ℕ)->ℕ->ℝ
  | [],_=>0
  | r::rs,i=>a^i*b^(m-i)*bb1 c d k r 0+bb2 a b m c d k rs (i+1)
noncomputable def bb3 (a b:ℝ) (m:ℕ) (c d:ℝ) (k:ℕ) (e f:ℝ) (l:ℕ):
    List (List (List ℕ))->ℕ->ℝ
  | [],_=>0
  | r::rs,i=>a^i*b^(m-i)*bb2 c d k e f l r 0+bb3 a b m c d k e f l rs (i+1)
lemma bb1_nn {a b:ℝ} (ha:0<=a) (hb:0<=b) (m:ℕ):
    ∀ (cs:List ℕ) (i:ℕ),0<=bb1 a b m cs i
  | [],_=>by simp [bb1]
  | c ::cs,i=>by
    simp only [bb1]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)))
      (bb1_nn ha hb m cs (i+1))
lemma bb2_nn {a b c d:ℝ} (ha:0<=a) (hb:0<=b) (hc:0<=c) (hd:0<=d) (m k:ℕ):
    ∀ (rs:List (List ℕ)) (i:ℕ),0<=bb2 a b m c d k rs i
  | [],_=>by simp [bb2]
  | r ::rs,i=>by
    simp only [bb2]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (bb1_nn hc hd k r 0))
      (bb2_nn ha hb hc hd m k rs (i+1))
lemma bb3_nn {a b c d e f:ℝ} (ha:0<=a) (hb:0<=b) (hc:0<=c) (hd:0<=d) (he:0<=e)
    (hf:0<=f) (m k l:ℕ):∀ (rs:List (List (List ℕ))) (i:ℕ),0<=bb3 a b m c d k e f l rs i
  | [],_=>by simp [bb3]
  | r ::rs,i=>by
    simp only [bb3]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (bb2_nn hc hd he hf k l r 0))
      (bb3_nn ha hb hc hd he hf m k l rs (i+1))
lemma nn_of {P S:ℝ} (D:ℝ) (hD:0<D) (h:D*P=S) (hS:0<=S):0<=P:=
  (mul_nonneg_iff_of_pos_left hD).mp (h▸hS)
lemma bc1 {P:ℝ} (D a b:ℝ) (m:ℕ) (cs:List ℕ) (hD:0<D) (ha:0<=a) (hb:0<=b)
    (h:D*P=bb1 a b m cs 0):0<=P:=
  nn_of D hD h (bb1_nn ha hb m cs 0)
lemma bc2 {P:ℝ} (D a b:ℝ) (m:ℕ) (c d:ℝ) (k:ℕ) (rs:List (List ℕ)) (hD:0<D) (ha:0<=a)
    (hb:0<=b) (hc:0<=c) (hd:0<=d) (h:D*P=bb2 a b m c d k rs 0):0<=P:=
  nn_of D hD h (bb2_nn ha hb hc hd m k rs 0)
lemma bc3 {P:ℝ} (D a b:ℝ) (m:ℕ) (c d:ℝ) (k:ℕ) (e f:ℝ) (l:ℕ) (rs:List (List (List ℕ)))
    (hD:0<D) (ha:0<=a) (hb:0<=b) (hc:0<=c) (hd:0<=d) (he:0<=e) (hf:0<=f)
    (h:D*P=bb3 a b m c d k e f l rs 0):0<=P:=
  nn_of D hD h (bb3_nn ha hb hc hd he hf m k l rs 0)
end WCM107534D4
open Finset
namespace WCJ107534R3
noncomputable def quin (c0 c1 c2 c3 c4 c5 a t:ℝ):ℝ:=
  c0+c1*(t-a)+c2*(t-a)^2+c3*(t-a)^3+c4*(t-a)^4+c5*(t-a)^5
lemma hasDerivAt_quin (c0 c1 c2 c3 c4 c5 a t:ℝ):
    HasDerivAt (quin c0 c1 c2 c3 c4 c5 a)
      (quin c1 (2*c2) (3*c3) (4*c4) (5*c5) 0 a t) t:=by
  have e1:HasDerivAt (fun t:ℝ=>t-a) 1 t:=(hasDerivAt_id t).sub_const a
  have h:=(((((hasDerivAt_const t c0).add (e1.const_mul c1)).add ((e1.pow 2).const_mul c2)).add
    ((e1.pow 3).const_mul c3)).add ((e1.pow 4).const_mul c4)).add ((e1.pow 5).const_mul c5)
  have hf:(quin c0 c1 c2 c3 c4 c5 a)=fun t=>c0+c1*(t-a)+c2*(t-a)^2
      +c3*(t-a)^3+c4*(t-a)^4+c5*(t-a)^5:=by
    funext s;rfl
  rw [hf]
  refine h.congr_deriv ?_
  simp only [quin]
  norm_num
  ring
lemma em_cell_le (h h1 h2 h3 h4 H:ℝ->ℝ) (a m:ℝ)
    (hH:∀ t∈Set.Icc a (a+1),HasDerivAt H (h t) t)
    (hh:∀ t∈Set.Icc a (a+1),HasDerivAt h (h1 t) t)
    (hh1:∀ t∈Set.Icc a (a+1),HasDerivAt h1 (h2 t) t)
    (hh2:∀ t∈Set.Icc a (a+1),HasDerivAt h2 (h3 t) t)
    (hh3:∀ t∈Set.Icc a (a+1),HasDerivAt h3 (h4 t) t)
    (hm:∀ t∈Set.Icc a (a+1),m<=h4 t):
    (h a+h (a+1))/2-(H (a+1)-H a)-(h1 (a+1)-h1 a)/12<=-m/720:=by
  have dP:∀ t,HasDerivAt (quin 0 0 (1/24) (-1/12) (1/24) 0 a)
      (quin 0 (1/12) (-1/4) (1/6) 0 0 a t) t:=fun t=>by
    refine (hasDerivAt_quin _ _ _ _ _ _ a t).congr_deriv ?_
    simp only [quin];ring
  have dP1:∀ t,HasDerivAt (quin 0 (1/12) (-1/4) (1/6) 0 0 a)
      (quin (1/12) (-1/2) (1/2) 0 0 0 a t) t:=fun t=>by
    refine (hasDerivAt_quin _ _ _ _ _ _ a t).congr_deriv ?_
    simp only [quin];ring
  have dP2:∀ t,HasDerivAt (quin (1/12) (-1/2) (1/2) 0 0 0 a)
      (quin (-1/2) 1 0 0 0 0 a t) t:=fun t=>by
    refine (hasDerivAt_quin _ _ _ _ _ _ a t).congr_deriv ?_
    simp only [quin];ring
  have dP3:∀ t,HasDerivAt (quin (-1/2) 1 0 0 0 0 a) 1 t:=fun t=>by
    refine (hasDerivAt_quin _ _ _ _ _ _ a t).congr_deriv ?_
    simp only [quin];ring
  have dPi:∀ t,HasDerivAt (quin 0 0 0 (1/72) (-1/48) (1/120) a)
      (quin 0 0 (1/24) (-1/12) (1/24) 0 a t) t:=fun t=>by
    refine (hasDerivAt_quin _ _ _ _ _ _ a t).congr_deriv ?_
    simp only [quin];ring
  set P:=quin 0 0 (1/24) (-1/12) (1/24) 0 a with hPdef
  set P1:=quin 0 (1/12) (-1/4) (1/6) 0 0 a with hP1def
  set P2:=quin (1/12) (-1/2) (1/2) 0 0 0 a with hP2def
  set P3:=quin (-1/2) 1 0 0 0 0 a with hP3def
  set Pi:=quin 0 0 0 (1/72) (-1/48) (1/120) a with hPidef
  have dΨ:∀ t∈Set.Icc a (a+1),HasDerivAt
      (fun t=>P t*h3 t-P1 t*h2 t+P2 t*h1 t-P3 t*h t+H t-m*Pi t)
      (P t*(h4 t-m)) t:=by
    intro t ht
    have h:=(((((dP t).mul (hh3 t ht)).sub ((dP1 t).mul (hh2 t ht))).add
      ((dP2 t).mul (hh1 t ht))).sub ((dP3 t).mul (hh t ht))).add (hH t ht) |>.sub
      ((dPi t).const_mul m)
    refine h.congr_deriv ?_
    ring
  have hmono:MonotoneOn
      (fun t=>P t*h3 t-P1 t*h2 t+P2 t*h1 t-P3 t*h t+H t-m*Pi t)
      (Set.Icc a (a+1)):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a+1))
    · intro t ht
      exact (dΨ t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (dΨ t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht':=interior_subset ht
      have hP:0<=P t:=by
        have:P t=(t-a)^2*(1-(t-a))^2/24:=by
          rw [hPdef];simp only [quin];ring
        rw [this];positivity
      exact mul_nonneg hP (by linarith [hm t ht'])
  have hle:=hmono ⟨le_refl a,by linarith⟩ ⟨by linarith,le_refl _⟩ (by linarith)
  simp only [hPdef,hP1def,hP2def,hP3def,hPidef,quin] at hle
  norm_num at hle
  linarith
lemma em_cell (h h1 h2 h3 h4 H:ℝ->ℝ) (a m K:ℝ)
    (hH:∀ t∈Set.Icc a (a+1),HasDerivAt H (h t) t)
    (hh:∀ t∈Set.Icc a (a+1),HasDerivAt h (h1 t) t)
    (hh1:∀ t∈Set.Icc a (a+1),HasDerivAt h1 (h2 t) t)
    (hh2:∀ t∈Set.Icc a (a+1),HasDerivAt h2 (h3 t) t)
    (hh3:∀ t∈Set.Icc a (a+1),HasDerivAt h3 (h4 t) t)
    (hm:∀ t∈Set.Icc a (a+1),m<=h4 t) (hK:∀ t∈Set.Icc a (a+1),h4 t<=K):
    -K/720<=(h a+h (a+1))/2-(H (a+1)-H a)-(h1 (a+1)-h1 a)/12∧
    (h a+h (a+1))/2-(H (a+1)-H a)-(h1 (a+1)-h1 a)/12<=-m/720:=by
  refine ⟨?_,em_cell_le h h1 h2 h3 h4 H a m hH hh hh1 hh2 hh3 hm⟩
  have:=em_cell_le (fun t=>-h t) (fun t=>-h1 t) (fun t=>-h2 t) (fun t=>-h3 t)
    (fun t=>-h4 t) (fun t=>-H t) a (-K) (fun t ht=>(hH t ht).neg) (fun t ht=>(hh t ht).neg)
    (fun t ht=>(hh1 t ht).neg) (fun t ht=>(hh2 t ht).neg) (fun t ht=>(hh3 t ht).neg)
    (fun t ht=>show-K<=-h4 t by linarith [hK t ht])
  try dsimp only at this
  linarith
end WCJ107534R3
namespace WCJ107534R3
noncomputable def fam (x L a c0 c1 c2 t:ℝ):ℝ:=
  Real.exp (a*Real.log t-x*L)*(c0+c1*(L-Real.log t)+c2*(L-Real.log t)^2)
lemma fam_deriv (x L a c0 c1 c2 t:ℝ) (ht:0<t):
    HasDerivAt (fam x L a c0 c1 c2)
      (fam x L (a-1) (a*c0-c1) (a*c1-2*c2) (a*c2) t) t:=by
  have hlog:HasDerivAt Real.log t⁻¹ t:=Real.hasDerivAt_log ht.ne'
  have he:HasDerivAt (fun t=>Real.exp (a*Real.log t-x*L))
      (Real.exp (a*Real.log t-x*L)*(a*t⁻¹)) t:=
    ((hlog.const_mul a).sub_const (x*L)).exp
  have hv:HasDerivAt (fun t=>L-Real.log t) (-t⁻¹) t:=hlog.const_sub L
  have hp:HasDerivAt (fun t=>c0+c1*(L-Real.log t)+c2*(L-Real.log t)^2)
      (c1*(-t⁻¹)+c2*(↑2*(L-Real.log t)^(2-1)*(-t⁻¹))) t:=
    ((hv.const_mul c1).const_add c0).add ((hv.pow 2).const_mul c2)
  have h:=he.mul hp
  have hfun:fam x L a c0 c1 c2=fun t=>Real.exp (a*Real.log t-x*L)*
      (c0+c1*(L-Real.log t)+c2*(L-Real.log t)^2):=by
    funext s;rfl
  rw [hfun]
  refine h.congr_deriv ?_
  have hexp:Real.exp ((a-1)*Real.log t-x*L)=Real.exp (a*Real.log t-x*L)*t⁻¹:=by
    rw [show (a-1)*Real.log t-x*L=(a*Real.log t-x*L)+(-Real.log t) by ring,
      Real.exp_add,Real.exp_neg,Real.exp_log ht]
  simp only [fam]
  rw [hexp]
  norm_num
  ring
lemma fam_one (x L a c0 c1 c2:ℝ):
    fam x L a c0 c1 c2 1=Real.exp (-(x*L))*(c0+c1*L+c2*L^2):=by
  simp [fam]
lemma fam_top (x L a c0 c1 c2 N:ℝ) (hL:L=Real.log N):
    fam x L a c0 c1 c2 N=Real.exp ((a-x)*L)*c0:=by
  simp only [fam,<-hL,sub_self]
  ring_nf
lemma em_sum (h h1 h2 h3 h4 H:ℝ->ℝ)
    (hH:∀ t,1<=t->HasDerivAt H (h t) t)
    (hh:∀ t,1<=t->HasDerivAt h (h1 t) t)
    (hh1:∀ t,1<=t->HasDerivAt h1 (h2 t) t)
    (hh2:∀ t,1<=t->HasDerivAt h2 (h3 t) t)
    (hh3:∀ t,1<=t->HasDerivAt h3 (h4 t) t) (m K:ℕ->ℝ):
    ∀ n : ℕ,(∀ k∈Finset.Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=h4 t)->
      (∀ k∈Finset.Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),h4 t<=K k)->
      -(∑ k∈Finset.Icc 1 n,K k)/720<=
        (∑ k∈Finset.Icc 1 n,h k)+h ((n:ℝ)+1)/2
          -(H ((n:ℝ)+1)-H 1+h 1/2+(h1 ((n:ℝ)+1)-h1 1)/12)∧
      (∑ k∈Finset.Icc 1 n,h k)+h ((n:ℝ)+1)/2
          -(H ((n:ℝ)+1)-H 1+h 1/2+(h1 ((n:ℝ)+1)-h1 1)/12)
         <=-(∑ k∈Finset.Icc 1 n,m k)/720:=by
  intro n
  induction n with
  | zero=>
    intro _ _
    simp
  | succ n ih=>
    intro hm hK
    have hsub:Finset.Icc 1 n⊆Finset.Icc 1 (n+1):=
      Finset.Icc_subset_Icc (le_refl 1) (Nat.le_succ n)
    obtain ⟨ih1,ih2⟩:=ih (fun k hk=>hm k (hsub hk)) (fun k hk=>hK k (hsub hk))
    have hmem:n+1∈Finset.Icc 1 (n+1):=Finset.mem_Icc.mpr ⟨by omega,le_refl _⟩
    have ha:(1:ℝ)<=(n:ℝ)+1:=by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)]
    have hcell:=em_cell h h1 h2 h3 h4 H ((n:ℝ)+1) (m (n+1)) (K (n+1))
      (fun t ht=>hH t (le_trans ha ht.1)) (fun t ht=>hh t (le_trans ha ht.1))
      (fun t ht=>hh1 t (le_trans ha ht.1)) (fun t ht=>hh2 t (le_trans ha ht.1))
      (fun t ht=>hh3 t (le_trans ha ht.1))
      (fun t ht=>hm (n+1) hmem t (by push_cast;exact ht))
      (fun t ht=>hK (n+1) hmem t (by push_cast;exact ht))
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    push_cast
    obtain ⟨c1,c2⟩:=hcell
    constructor<;>linarith
end WCJ107534R3
namespace WCJ107534R3
open Finset
lemma em_sum_le (h h1 h2 h3 h4 H:ℝ->ℝ)
    (hH:∀ t,1<=t->HasDerivAt H (h t) t)
    (hh:∀ t,1<=t->HasDerivAt h (h1 t) t)
    (hh1:∀ t,1<=t->HasDerivAt h1 (h2 t) t)
    (hh2:∀ t,1<=t->HasDerivAt h2 (h3 t) t)
    (hh3:∀ t,1<=t->HasDerivAt h3 (h4 t) t) (m:ℕ->ℝ):
    ∀ n : ℕ,(∀ k∈Finset.Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=h4 t)->
      (∑ k∈Finset.Icc 1 n,h k)+h ((n:ℝ)+1)/2
          -(H ((n:ℝ)+1)-H 1+h 1/2+(h1 ((n:ℝ)+1)-h1 1)/12)
         <=-(∑ k∈Finset.Icc 1 n,m k)/720:=by
  intro n
  induction n with
  | zero=>
    intro _
    simp
  | succ n ih=>
    intro hm
    have hsub:Finset.Icc 1 n⊆Finset.Icc 1 (n+1):=
      Finset.Icc_subset_Icc (le_refl 1) (Nat.le_succ n)
    have ih1:=ih (fun k hk=>hm k (hsub hk))
    have hmem:n+1∈Finset.Icc 1 (n+1):=Finset.mem_Icc.mpr ⟨by omega,le_refl _⟩
    have ha:(1:ℝ)<=(n:ℝ)+1:=by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)]
    have hcell:=em_cell_le h h1 h2 h3 h4 H ((n:ℝ)+1) (m (n+1))
      (fun t ht=>hH t (le_trans ha ht.1)) (fun t ht=>hh t (le_trans ha ht.1))
      (fun t ht=>hh1 t (le_trans ha ht.1)) (fun t ht=>hh2 t (le_trans ha ht.1))
      (fun t ht=>hh3 t (le_trans ha ht.1))
      (fun t ht=>hm (n+1) hmem t (by push_cast;exact ht))
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith
lemma fam_neg (x L a c0 c1 c2 t:ℝ):
    fam x L a (-c0) (-c1) (-c2) t=-fam x L a c0 c1 c2 t:=by
  simp only [fam];ring
lemma cube_sum (n:ℕ):∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^3<=3/2:=by
  have key:∀ n:ℕ,1<=n->∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^3<=3/2-1/(2*n):=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base=>norm_num
    | succ m hm ih=>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hm0:(1:ℝ)<=m:=by exact_mod_cast hm
      have h1:(1:ℝ)/((m:ℝ)+1)^3<=1/(2*m)-1/(2*((m:ℝ)+1)):=by
        rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [sq_nonneg ((m:ℝ)-1)]
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·norm_num
  · have:=key n hn
    have:(0:ℝ)<=1/(2*n):=by positivity
    linarith
lemma weight4_le (x L t:ℝ) (k:ℕ) (hx1:x<=1) (hk:1<=k) (ht:(k:ℝ)<=t):
    Real.exp ((x-1-1-1-1)*Real.log t-x*L)<=Real.exp (-(x*L))/(k:ℝ)^3:=by
  have hk1:(1:ℝ)<=k:=by exact_mod_cast hk
  have hlk:0<=Real.log k:=Real.log_nonneg hk1
  have hlt:Real.log k<=Real.log t:=Real.log_le_log (by linarith) ht
  have hk3:Real.exp (3*Real.log k)=(k:ℝ)^3:=by
    rw [show (3:ℝ)*Real.log k=((3:ℕ):ℝ)*Real.log k by norm_num,Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  rw [le_div_iff₀ (by positivity),<-hk3,<-Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
lemma em_fam_le (x L:ℝ) (n:ℕ) (hx1:x<=1) (hL:L=Real.log ((n:ℝ)+1))
    (c0 c1 c2 b0 b1 b2 e0 e1 e2 f0 f1 f2 g0 g1 g2 d0 d1 d2 γ:ℝ)
    (hb0:b0=x*c0-c1) (hb1:b1=x*c1-2*c2) (hb2:b2=x*c2)
    (he0:e0=(x-1)*b0-b1) (he1:e1=(x-1)*b1-2*b2) (he2:e2=(x-1)*b2)
    (hf0:f0=(x-1-1)*e0-e1) (hf1:f1=(x-1-1)*e1-2*e2)
    (hf2:f2=(x-1-1)*e2)
    (hg0:g0=(x-1-1-1)*f0-f1) (hg1:g1=(x-1-1-1)*f1-2*f2)
    (hg2:g2=(x-1-1-1)*f2)
    (hd0:c0=(x+1)*d0-d1) (hd1:c1=(x+1)*d1-2*d2) (hd2:c2=(x+1)*d2)
    (hγ0:γ<=0) (hγ:∀ v,0<=v->v<=L->γ<=g0+g1*v+g2*v^2):
    (∑ k∈Finset.Icc 1 n,fam x L x c0 c1 c2 k)+c0/2
      - (((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12)
       <=-(Real.exp (-(x*L))*γ)/480:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  set y:=Real.exp (-(x*L)) with hy
  have hy0:0<y:=Real.exp_pos _
  have dH:∀ t,1<=t->HasDerivAt (fam x L (x+1) d0 d1 d2) (fam x L x c0 c1 c2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x+1) d0 d1 d2 t (by linarith)
    rw [ <-hd0,<-hd1,<-hd2,show x+1-1=x by ring] at h
    exact h
  have dh:∀ t,1<=t->HasDerivAt (fam x L x c0 c1 c2) (fam x L (x-1) b0 b1 b2 t) t:=by
    intro t ht
    have h:=fam_deriv x L x c0 c1 c2 t (by linarith)
    rw [ <-hb0,<-hb1,<-hb2] at h
    exact h
  have dh1:∀ t,1<=t->HasDerivAt (fam x L (x-1) b0 b1 b2)
      (fam x L (x-1-1) e0 e1 e2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1) b0 b1 b2 t (by linarith)
    rw [ <-he0,<-he1,<-he2] at h
    exact h
  have dh2:∀ t,1<=t->HasDerivAt (fam x L (x-1-1) e0 e1 e2)
      (fam x L (x-1-1-1) f0 f1 f2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1-1) e0 e1 e2 t (by linarith)
    rw [ <-hf0,<-hf1,<-hf2] at h
    exact h
  have dh3:∀ t,1<=t->HasDerivAt (fam x L (x-1-1-1) f0 f1 f2)
      (fam x L (x-1-1-1-1) g0 g1 g2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1-1-1) f0 f1 f2 t (by linarith)
    rw [ <-hg0,<-hg1,<-hg2] at h
    exact h
  have hsum :=em_sum_le (fam x L x c0 c1 c2) (fam x L (x-1) b0 b1 b2)
    (fam x L (x-1-1) e0 e1 e2) (fam x L (x-1-1-1) f0 f1 f2)
    (fam x L (x-1-1-1-1) g0 g1 g2) (fam x L (x+1) d0 d1 d2) dH dh dh1 dh2 dh3
    (fun k=>y*γ/(k:ℝ)^3) n (by
      intro k hk t ht
      have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
      have hkn:k<=n:=(Finset.mem_Icc.mp hk).2
      have hk1':(1:ℝ)<=k:=by exact_mod_cast hk1
      have hkn':(k:ℝ)<=n:=by exact_mod_cast hkn
      have ht0:0<t:=by linarith [ht.1]
      have hv0:0<=L-Real.log t:=by
        rw [hL];linarith [Real.log_le_log ht0 (show t<=(n:ℝ)+1 by linarith [ht.2])]
      have hv1:L-Real.log t<=L:=by linarith [Real.log_nonneg (show (1:ℝ)<=t by linarith [ht.1])]
      have hE:=weight4_le x L t k hx1 hk1 ht.1
      have hE0:0<Real.exp ((x-1-1-1-1)*Real.log t-x*L):=Real.exp_pos _
      have hp:=hγ (L-Real.log t) hv0 hv1
      simp only [fam]
      have h1:Real.exp ((x-1-1-1-1)*Real.log t-x*L)*γ<=
          Real.exp ((x-1-1-1-1)*Real.log t-x*L)*
            (g0+g1*(L-Real.log t)+g2*(L-Real.log t)^2):=
        mul_le_mul_of_nonneg_left hp hE0.le
      have h2:y/(k:ℝ)^3*γ<=Real.exp ((x-1-1-1-1)*Real.log t-x*L)*γ:=
        mul_le_mul_of_nonpos_right hE hγ0
      have e:y*γ/(k:ℝ)^3=y/(k:ℝ)^3*γ:=by ring
      rw [e]
      linarith)
  have hcs:=cube_sum n
  have hms:∑ k∈Finset.Icc 1 n,y*γ/(k:ℝ)^3=
      y*γ*∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^3:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  have hyγ:y*γ<=0:=mul_nonpos_of_nonneg_of_nonpos hy0.le hγ0
  have hrem:-(∑ k∈Finset.Icc 1 n,y*γ/(k:ℝ)^3)/720<=-(y*γ)/480:=by
    rw [hms]
    have hcs0:0<=∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^3:=
      Finset.sum_nonneg (fun k _=>by positivity)
    nlinarith
  have hexpL:Real.exp L=(n:ℝ)+1:=by rw [hL,Real.exp_log hN]
  have v1:fam x L x c0 c1 c2 ((n:ℝ)+1)=c0:=by
    rw [fam_top x L x c0 c1 c2 ((n:ℝ)+1) hL];simp
  have v2:fam x L (x+1) d0 d1 d2 ((n:ℝ)+1)=((n:ℝ)+1)*d0:=by
    rw [fam_top x L (x+1) d0 d1 d2 ((n:ℝ)+1) hL,show x+1-x=1 by ring,one_mul,hexpL]
  have v3:fam x L (x-1) b0 b1 b2 ((n:ℝ)+1)=b0/((n:ℝ)+1):=by
    rw [fam_top x L (x-1) b0 b1 b2 ((n:ℝ)+1) hL,show x-1-x=-1 by ring,neg_one_mul,
      Real.exp_neg,hexpL]
    field_simp
  rw [v1,v2,v3,fam_one,fam_one,fam_one] at hsum
  rw [ <-hy] at hsum
  linarith
lemma em_fam_ge (x L:ℝ) (n:ℕ) (hx1:x<=1) (hL:L=Real.log ((n:ℝ)+1))
    (c0 c1 c2 b0 b1 b2 e0 e1 e2 f0 f1 f2 g0 g1 g2 d0 d1 d2 γ:ℝ)
    (hb0:b0=x*c0-c1) (hb1:b1=x*c1-2*c2) (hb2:b2=x*c2)
    (he0:e0=(x-1)*b0-b1) (he1:e1=(x-1)*b1-2*b2) (he2:e2=(x-1)*b2)
    (hf0:f0=(x-1-1)*e0-e1) (hf1:f1=(x-1-1)*e1-2*e2)
    (hf2:f2=(x-1-1)*e2)
    (hg0:g0=(x-1-1-1)*f0-f1) (hg1:g1=(x-1-1-1)*f1-2*f2)
    (hg2:g2=(x-1-1-1)*f2)
    (hd0:c0=(x+1)*d0-d1) (hd1:c1=(x+1)*d1-2*d2) (hd2:c2=(x+1)*d2)
    (hγ0:0<=γ) (hγ:∀ v,0<=v->v<=L->g0+g1*v+g2*v^2<=γ):
    -(Real.exp (-(x*L))*γ)/480<=
    (∑ k∈Finset.Icc 1 n,fam x L x c0 c1 c2 k)+c0/2
      - (((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12):=by
  have h:=em_fam_le x L n hx1 hL (-c0) (-c1) (-c2) (-b0) (-b1) (-b2) (-e0) (-e1) (-e2)
    (-f0) (-f1) (-f2) (-g0) (-g1) (-g2) (-d0) (-d1) (-d2) (-γ)
    (by rw [hb0];ring) (by rw [hb1];ring) (by rw [hb2];ring)
    (by rw [he0];ring) (by rw [he1];ring) (by rw [he2];ring)
    (by rw [hf0];ring) (by rw [hf1];ring) (by rw [hf2];ring)
    (by rw [hg0];ring) (by rw [hg1];ring) (by rw [hg2];ring)
    (by rw [hd0];ring) (by rw [hd1];ring) (by rw [hd2];ring)
    (by linarith) (fun v hv0 hv1=>by have:=hγ v hv0 hv1;linarith)
  simp only [fam_neg,Finset.sum_neg_distrib] at h
  have e:∀ T:ℝ,-T+-c0/2-
      (((n:ℝ)+1)*-d0-Real.exp (-(x*L))*(-d0+-d1*L+-d2*L^2)+
          Real.exp (-(x*L))*(-c0+-c1*L+-c2*L^2)/2+
        (-b0/((n:ℝ)+1)-Real.exp (-(x*L))*(-b0+-b1*L+-b2*L^2))/12)=
      -(T+c0/2-(((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12)):=by
    intro T;ring
  rw [e] at h
  have e2:-(Real.exp (-(x*L))*-γ)/480=-(-(Real.exp (-(x*L))*γ)/480):=by ring
  rw [e2] at h
  linarith
end WCJ107534R3
namespace WCJ107534R3
lemma poly_P1 (x L:ℝ) (hx0:0<=x) (hx1:x<=1) (hL:8/5<=L):
    0<=-((1+(1-x)*L)*(L^2*(-x^3/12+x^2/3-x/12-1/2)+L*(x^2/2-4*x/3+1/6)-x/2+2/3+(2+16*L+4*L^2)/480)+(x/2+1/3)):=by
  refine WCM107534D4.bc2 30000 x (1-x) 4 (L-8/5) 1 3 [[10891,115155,79550,14750],[237748,596865,307900,46750],[382298,765665,321400,39250],[190916,353355,114800,9750],[25235,50200,9750,0]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma poly_A2s (x L:ℝ) (hx0:0<=x) (hx1:x<=1) (hL:8/5<=L):
    0<=(L*x^3/12-27*L*x^2/80+3*L*x/40+119*L/240-43*x^2/480-43*x/240+437/480):=by
  refine WCM107534D4.bc2 2400 x (1-x) 3 (L-8/5) 1 1 [[4089,1190],[12125,3750],[10472,3120],[2756,760]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma poly_W (x L:ℝ) (hx0:0<=x) (hx1:x<=1) (hL:8/5<=L):
    0<=(2*(L*x^3/12-27*L*x^2/80+3*L*x/40+119*L/240-43*x^2/480-43*x/240+437/480)^2-(x^2/12-5*x/12+1/2)*(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4+7*L^2*x/12+L^2/2-17*L*x^3/120-17*L*x^2/40+63*L*x/40+223*L/120+11*x^3/240+11*x^2/80+11*x/80+491/240)):=by
  refine WCM107534D4.bc2 2880000 x (1-x) 6 (L-8/5) 1 2 [[7649121,4751820,696100],[46315250,28839000,4365000],[109674641,67710220,10428100],[130341368,78630560,12088800],[82575784,48029280,7274400],[26630464,14746880,2182400],[3438736,1789120,257600]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma poly_Ps (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(x^2/12-5*x/12+1/2):=by
  refine WCM107534D4.bc1 12 x (1-x) 2 [6,7,2] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g0A_ge (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(-4*x^3+18*x^2-22*x+6+3):=by
  refine WCM107534D4.bc1 1 x (1-x) 3 [9,5,1,1] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g1A_ge (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(x^4-6*x^3+11*x^2-6*x+2):=by
  refine WCM107534D4.bc1 1 x (1-x) 4 [2,2,5,6,2] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g0B_le (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(22-(12*x^2-36*x+22)):=by
  refine WCM107534D4.bc1 1 x (1-x) 2 [0,36,24] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g1B_le (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(12-(-8*x^3+36*x^2-44*x+12)):=by
  refine WCM107534D4.bc1 1 x (1-x) 3 [0,44,52,16] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g2B_le (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(-(x^4-6*x^3+11*x^2-6*x)):=by
  refine WCM107534D4.bc1 1 x (1-x) 4 [0,6,7,2,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g0G_ge (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(2*(15*x^4-40*x^3+30*x-1)+2):=by
  refine WCM107534D4.bc1 1 x (1-x) 4 [0,60,180,100,10] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g1G_ge (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3)+16):=by
  refine WCM107534D4.bc1 1 x (1-x) 5 [28,144,236,124,16,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g2G_ge (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(x*(x-1)*(x-2)*(x-3)*(x+1)^2+4):=by
  refine WCM107534D4.bc1 1 x (1-x) 6 [4,18,29,26,24,16,4] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma g0M_le (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(-(x*(x-1)*(x-2)*(x-3))):=by
  refine WCM107534D4.bc1 1 x (1-x) 4 [0,6,7,2,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma r_neg (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=((1-x)*(1/2-x*(2-x)*(3-x)*(x+1)/480)):=by
  refine WCM107534D4.bc1 480 x (1-x) 5 [240,954,1421,944,236,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
end WCJ107534R3
namespace WCJ107534R3
open Finset
lemma log_five_ge:(8:ℝ)/5<=Real.log 5:=by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h8:Real.exp 8<3125:=by
    have h1:Real.exp 8=Real.exp 1^8:=by rw [ <-Real.exp_nat_mul];norm_num
    have h2:Real.exp 1^8<(2.7182818286:ℝ)^8:=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have h3:(2.7182818286:ℝ)^8<3125:=by norm_num
    linarith
  have h5:Real.exp (8/5)^5=Real.exp 8:=by
    rw [ <-Real.exp_nat_mul];norm_num
  by_contra hc
  have hc':5<Real.exp (8/5):=not_le.mp hc
  have:(5:ℝ)^5<Real.exp (8/5)^5:=pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
  norm_num at this
  linarith
set_option maxHeartbeats 4000000 in
theorem strip01 (n:ℕ) (hn:4<=n) (x:ℝ) (hx0:0<=x) (hx1:x<=1):
    0<=(1+2*∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k))^2-
      (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (1+∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k)^2):=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hn5:(5:ℝ)<=(n:ℝ)+1:=by
    have:(4:ℝ)<=n:=by exact_mod_cast hn
    linarith
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL]
  have hL8:8/5<=L:=by
    rw [hL];exact le_trans log_five_ge (Real.log_le_log (by norm_num) hn5)
  have hs:0<x+1:=by linarith
  obtain ⟨y,hy⟩:∃ y,y=Real.exp (-(x*L)):=⟨_,rfl⟩
  have hy0:0<y:=by rw [hy];exact Real.exp_pos _
  have hL0:0<=L:=by linarith
  have hs':x+1≠0:=hs.ne'
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hSdef
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hAdef
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hBdef
  have famS:∑ k∈Icc 1 n,fam x L x 1 0 0 k=S:=by
    rw [hSdef];apply sum_congr rfl;intro k _;simp only [fam];congr 1<;>ring_nf
  have famA:∑ k∈Icc 1 n,fam x L x 0 1 0 k=A:=by
    rw [hAdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famB:∑ k∈Icc 1 n,fam x L x 0 0 1 k=B:=by
    rw [hBdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famG:∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k
      =2*S-4*(x+1)*A+(x+1)^2*B:=by
    rw [ <-famS,<-famA,<-famB,mul_sum,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib]
    apply sum_congr rfl;intro k _;simp only [fam];ring
  have hM1:=em_fam_le x L n hx1 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 (1/(x+1)) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by ring) (by ring)
    (by have:=g0M_le x hx0 hx1;nlinarith) (fun v _ _=>le_of_eq (by ring))
  have hM2:=em_fam_ge x L n hx1 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 (1/(x+1)) 0 0 0
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by ring) (by ring)
    (le_refl 0) (fun v _ _=>by have:=g0M_le x hx0 hx1;nlinarith)
  have hA1:=em_fam_le x L n hx1 hL 0 1 0 (-1) x 0 (1-2*x) (x^2-x) 0
    (-3*x^2+6*x-2) (x^3-3*x^2+2*x) 0
    (-4*x^3+18*x^2-22*x+6) (x^4-6*x^3+11*x^2-6*x) 0
    (1/(x+1)^2) (1/(x+1)) 0 (-3-2*L)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by first | (field_simp;ring) | field_simp) (by ring)
    (by linarith) (fun v hv0 hv1=>by
      have h0:=g0A_ge x hx0 hx1
      have h1:=g1A_ge x hx0 hx1
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=x^4-6*x^3+11*x^2-6*x+2) hv0])
  have hB2:=em_fam_ge x L n hx1 hL 0 0 1 0 (-2) x 2 (2-4*x) (x^2-x)
    (6*x-6) (-6*x^2+12*x-4) (x^3-3*x^2+2*x)
    (12*x^2-36*x+22) (-8*x^3+36*x^2-44*x+12)
    (x^4-6*x^3+11*x^2-6*x)
    (2/(x+1)^3) (2/(x+1)^2) (1/(x+1)) (22+12*L)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by first | (field_simp;ring) | field_simp) (by first | (field_simp;ring) | field_simp)
    (by linarith) (fun v hv0 hv1=>by
      have h0:=g0B_le x hx0 hx1
      have h1:=g1B_le x hx0 hx1
      have h2:=g2B_le x hx0 hx1
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=12-(-8*x^3+36*x^2-44*x+12)) hv0,
        mul_nonneg (by linarith:(0:ℝ)<=-(x^4-6*x^3+11*x^2-6*x)) (sq_nonneg v)])
  have hG1:=em_fam_le x L n hx1 hL 2 (-4*(x+1)) ((x+1)^2)
    (6*x+4) (-6*x^2-8*x-2) (x^3+2*x^2+x)
    (12*x^2+6*x-2) (-8*x^3-6*x^2+4*x+2) (x^4+x^3-x^2-x)
    (20*x^3-12*x^2-18*x+2) (-10*x^4+8*x^3+18*x^2-4*x-4)
    (x^5-x^4-3*x^3+x^2+2*x)
    (2*(15*x^4-40*x^3+30*x-1))
    (-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3))
    (x*(x-1)*(x-2)*(x-3)*(x+1)^2)
    0 (-2) (x+1) (-2-16*L-4*L^2)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by nlinarith) (fun v hv0 hv1=>by
      have h0:=g0G_ge x hx0 hx1
      have h1:=g1G_ge x hx0 hx1
      have h2:=g2G_ge x hx0 hx1
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=
          -4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3)+16) hv0,
        mul_nonneg (by linarith:(0:ℝ)<=x*(x-1)*(x-2)*(x-3)*(x+1)^2+4)
          (sq_nonneg v),mul_nonneg (by linarith:(0:ℝ)<=L-v) (by linarith:(0:ℝ)<=L+v)])
  rw [famS] at hM1 hM2
  rw [famA] at hA1
  rw [famB] at hB2
  rw [famG] at hG1
  rw [ <-hy] at hM1 hM2 hA1 hB2 hG1
  obtain ⟨N,hNdef⟩:∃ N,N=(n:ℝ)+1:=⟨_,rfl⟩
  rw [ <-hNdef] at hM1 hM2 hA1 hB2 hG1 hN
  have hexpL:Real.exp L=N:=by rw [hL,hNdef,Real.exp_log (by positivity)]
  have hNy:1+(1-x)*L<=N*y:=by
    rw [hy,<-hexpL,<-Real.exp_add]
    have:=Real.add_one_le_exp ((1-x)*L)
    have e:L+-(x*L)=(1-x)*L:=by ring
    rw [e];linarith
  have hNy1:1<=N*y:=by
    have:=mul_nonneg (by linarith:(0:ℝ)<=1-x) hL0
    linarith
  have hS0:0<=S:=sum_nonneg (fun k _=>(Real.exp_pos _).le)
  have hB0:0<=B:=sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hM0:0<S+1/2:=by linarith
  have hG : 2 *(S+1/2)-4*(x+1)*A+(x+1)^2*B<=0:=by
    have hP1:=poly_P1 x L hx0 hx1 hL8
    have hden:0<1+(1-x)*L:=by
      have:=mul_nonneg (by linarith:(0:ℝ)<=1-x) hL0
      linarith
    have hGQ:2*(S+1/2)-4*(x+1)*A+(x+1)^2*B<=
        y *(L^2*(-x^3/12+x^2/3-x/12-1/2)+L*(x^2/2-4*x/3+1/6)
          -x/2+2/3+(2+16*L+4*L^2)/480)+(6*x+4)/(12*N):=by
      have e:2*(S+1/2)-4*(x+1)*A+(x+1)^2*B=2*S-4*(x+1)*A+(x+1)^2*B+2/2:=by
        ring
      rw [e]
      have e2 :(y*(L^2*(-x^3/12+x^2/3-x/12-1/2)+L*(x^2/2-4*x/3
          +1/6)-x/2+2/3+(2+16*L+4*L^2)/480)+(6*x+4)/(12*N))=
          (N*0-y*(0+-2*L+(x+1)*L^2)+y*(2+-4*(x+1)*L+(x+1)^2*L^2)/2
            + ((6*x+4)/N-y*(6*x+4+(-6*x^2-8*x-2)*L
              +(x^3+2*x^2+x)*L^2))/12)+-(y*(-2-16*L-4*L^2))/480:=by
        field_simp;ring
      rw [e2]
      linarith
    have h6:(6*x+4)/(12*N)<=y*(x/2+1/3)/(1+(1-x)*L):=by
      rw [div_le_div_iff₀ (by positivity) hden]
      have:0<=6*x+4:=by linarith
      linarith [mul_le_mul_of_nonneg_left hNy this]
    have hfin:y*(L^2*(-x^3/12+x^2/3-x/12-1/2)+L*(x^2/2-4*x/3+1/6)
          -x/2+2/3+(2+16*L+4*L^2)/480)+y*(x/2+1/3)/(1+(1-x)*L)
           <=0:=by
      have e3:y*(L^2*(-x^3/12+x^2/3-x/12-1/2)+L*(x^2/2-4*x/3+1/6)
          -x/2+2/3+(2+16*L+4*L^2)/480)+y*(x/2+1/3)/(1+(1-x)*L)=
          -(y/(1+(1-x)*L))*(-((1+(1-x)*L)*(L^2*(-x^3/12+x^2/3-x/12-1/2)
            +L*(x^2/2-4*x/3+1/6)-x/2+2/3+(2+16*L+4*L^2)/480)
            +(x/2+1/3))):=by
        have hD:1+(1-x)*L≠0:=hden.ne'
        have hcan:y/(1+(1-x)*L)*(1+(1-x)*L)=y:=div_mul_cancel₀ y hD
        linear_combination (-(L^2*(-x^3/12+x^2/3-x/12-1/2)
            +L*(x^2/2-4*x/3+1/6)-x/2+2/3+(2+16*L+4*L^2)/480))*hcan
      rw [e3]
      have:0<=y/(1+(1-x)*L):=by positivity
      rw [neg_mul];exact neg_nonpos.mpr (mul_nonneg this hP1)
    linarith
  have hr:(S+1/2)-N/(x+1)<=0:=by
    have hrn:=r_neg x hx0 hx1
    have e:(S+1/2)-N/(x+1)=(S+1/2-(N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12))
        +(y*(1/2-1/(x+1)-x/12)+x/(12*N)):=by
      field_simp;ring
    rw [e]
    have hxN:x/(12*N)<=y*x/12:=by
      rw [div_le_iff₀ (by positivity)];linarith [mul_le_mul_of_nonneg_left hNy1 hx0]
    have e2:y*(1/2-1/(x+1)-x/12)+y*x/12
        +-(y*((x-1-1-1)*(x-1-1)*(x-1)*x))/480
        =-(y/(x+1))*((1-x)*(1/2-x*(2-x)*(3-x)*(x+1)/480)):=by
      field_simp;ring
    have:0<=y/(x+1):=by positivity
    linarith [mul_nonneg this hrn]
  have hmr:-((S+1/2)-N/(x+1))<=y*(x^2/12-5*x/12+1/2)/(x+1):=by
    have e:-((S+1/2)-N/(x+1))=-(S+1/2-(N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12))
        +y*(x^2/12-5*x/12+1/2)/(x+1)-x/(12*N):=by
      field_simp;ring
    rw [e]
    have:0<=x/(12*N):=by positivity
    have hM2':-(y*0)/480<=S+1/2-(N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12):=hM2
    linarith
  have hr1:y*((L*x^3/12-27*L*x^2/80+3*L*x/40+119*L/240
      -43*x^2/480-43*x/240+437/480))/(x+1)^2<=N/(x+1)^2-A:=by
    have e:N/(x+1)^2-A=-(A+0/2-(N*(1/(x+1)^2)-y*(1/(x+1)^2+1/(x+1)*L+0*L^2)
        +y*(0+1*L+0*L^2)/2+(-1/N-y*(-1+x*L+0*L^2))/12))
        + y*((L*x^3/12-27*L*x^2/80+3*L*x/40+119*L/240
          -43*x^2/480-43*x/240+437/480))/(x+1)^2+y*(3+2*L)/480+1/(12*N):=by
      field_simp;ring
    rw [e]
    have:0<=1/(12*N):=by positivity
    linarith
  have hr2:-(B-2*N/(x+1)^3)<=y*(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4
      +7*L^2*x/12+L^2/2-17*L*x^3/120-17*L*x^2/40+63*L*x/40
      +223*L/120+11*x^3/240+11*x^2/80+11*x/80+491/240)/(x+1)^3:=by
    have e:-(B-2*N/(x+1)^3)=-(B+0/2-(N*(2/(x+1)^3)
        -y*(2/(x+1)^3+2/(x+1)^2*L+1/(x+1)*L^2)
        +y*(0+0*L+1*L^2)/2+(0/N-y*(0+-2*L+x*L^2))/12))
        +y*(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4
      +7*L^2*x/12+L^2/2-17*L*x^3/120-17*L*x^2/40+63*L*x/40
      + 223*L/120+11*x^3/240+11*x^2/80+11*x/80+491/240)/(x+1)^3
        -y*(22+12*L)/480:=by
      field_simp;ring
    rw [e]
    linarith
  have hD2:0<=2*(N/(x+1)^2-A)^2-((S+1/2)-N/(x+1))*(B-2*N/(x+1)^3):=by
    have hA2:=poly_A2s x L hx0 hx1 hL8
    have hPs:=poly_Ps x hx0 hx1
    have hW:=poly_W x L hx0 hx1 hL8
    set a2:=(L*x^3/12-27*L*x^2/80+3*L*x/40+119*L/240
      -43*x^2/480-43*x/240+437/480) with ha2
    set ps:=(x^2/12-5*x/12+1/2) with hps
    set us:=(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4
      +7*L^2*x/12+L^2/2-17*L*x^3/120-17*L*x^2/40+63*L*x/40
      +223*L/120+11*x^3/240+11*x^2/80+11*x/80+491/240) with hus
    have hs4:0<(x+1)^4:=by positivity
    rcases le_total (-(B-2*N/(x+1)^3)) 0 with h | h
    · have hneg:(S+1/2-N/(x+1))*(B-2*N/(x+1)^3)<=0:=
        mul_nonpos_of_nonpos_of_nonneg hr (by linarith)
      linarith [sq_nonneg (N/(x+1)^2-A)]
    · have hlo:0<=y*a2/(x+1)^2:=div_nonneg (mul_nonneg hy0.le hA2) (by positivity)
      have hsq:(y*a2/(x+1)^2)^2<=(N/(x+1)^2-A)^2:=
        pow_le_pow_left₀ hlo hr1 2
      have hprod:-(S+1/2-N/(x+1))*-(B-2*N/(x+1)^3)<=
          y*ps/(x+1)*(y*us/(x+1)^3):=
        mul_le_mul hmr hr2 h (div_nonneg (mul_nonneg hy0.le hPs) hs.le)
      have hW':0<=(2*a2^2-ps*us)/(x+1)^4:=div_nonneg hW hs4.le
      have e:2*(y*a2/(x+1)^2)^2-y*ps/(x+1)*(y*us/(x+1)^3)=
          y^2*((2*a2^2-ps*us)/(x+1)^4):=by
        first | (field_simp;ring) | field_simp
      have hy2:0<=y^2*((2*a2^2-ps*us)/(x+1)^4):=mul_nonneg (sq_nonneg y) hW'
      linarith [hsq,hprod,e,hy2]
  have hident:2*A^2-(S+1/2)*B=-(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)
      +(2*(N/(x+1)^2-A)^2-((S+1/2)-N/(x+1))*(B-2*N/(x+1)^3)):=by
    field_simp;ring
  have hD:0<=2*A^2-(S+1/2)*B:=by
    rw [hident]
    have:0<=-(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B):=by
      have:0<N/(x+1)^3:=by positivity
      linarith [mul_nonneg this.le (neg_nonneg.mpr hG)]
    linarith
  have hF:(1+2*S)*A^2-S*(1+S)*B=(S+1/2)*(2*A^2-(S+1/2)*B)+B/4:=by
    ring
  rw [hF]
  have:=mul_nonneg hM0.le hD
  linarith
end WCJ107534R3
namespace WCJ107534R3
open Finset
lemma sq_sum (n:ℕ):∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^2<=2:=by
  have key:∀ n:ℕ,1<=n->∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^2<=2-1/n:=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base=>norm_num
    | succ m hm ih=>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hm0:(1:ℝ)<=m:=by exact_mod_cast hm
      have h1:(1:ℝ)/((m:ℝ)+1)^2<=1/m-1/((m:ℝ)+1):=by
        rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·norm_num
  · have:=key n hn
    have:(0:ℝ)<=1/(n:ℝ):=by positivity
    linarith
lemma weight4_le2 (x L t:ℝ) (k:ℕ) (hx1:x<=2) (hk:1<=k) (ht:(k:ℝ)<=t):
    Real.exp ((x-1-1-1-1)*Real.log t-x*L)<=Real.exp (-(x*L))/(k:ℝ)^2:=by
  have hk1:(1:ℝ)<=k:=by exact_mod_cast hk
  have hlk:0<=Real.log k:=Real.log_nonneg hk1
  have hlt:Real.log k<=Real.log t:=Real.log_le_log (by linarith) ht
  have hk3:Real.exp (2*Real.log k)=(k:ℝ)^2:=by
    rw [show (2:ℝ)*Real.log k=((2:ℕ):ℝ)*Real.log k by norm_num,Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  rw [le_div_iff₀ (by positivity),<-hk3,<-Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
lemma em_fam_le2 (x L:ℝ) (n:ℕ) (hx1:x<=2) (hL:L=Real.log ((n:ℝ)+1))
    (c0 c1 c2 b0 b1 b2 e0 e1 e2 f0 f1 f2 g0 g1 g2 d0 d1 d2 γ:ℝ)
    (hb0:b0=x*c0-c1) (hb1:b1=x*c1-2*c2) (hb2:b2=x*c2)
    (he0:e0=(x-1)*b0-b1) (he1:e1=(x-1)*b1-2*b2) (he2:e2=(x-1)*b2)
    (hf0:f0=(x-1-1)*e0-e1) (hf1:f1=(x-1-1)*e1-2*e2)
    (hf2:f2=(x-1-1)*e2)
    (hg0:g0=(x-1-1-1)*f0-f1) (hg1:g1=(x-1-1-1)*f1-2*f2)
    (hg2:g2=(x-1-1-1)*f2)
    (hd0:c0=(x+1)*d0-d1) (hd1:c1=(x+1)*d1-2*d2) (hd2:c2=(x+1)*d2)
    (hγ0:γ<=0) (hγ:∀ v,0<=v->v<=L->γ<=g0+g1*v+g2*v^2):
    (∑ k∈Finset.Icc 1 n,fam x L x c0 c1 c2 k)+c0/2
      - (((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12)
       <=-(Real.exp (-(x*L))*γ)/360:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  set y:=Real.exp (-(x*L)) with hy
  have hy0:0<y:=Real.exp_pos _
  have dH:∀ t,1<=t->HasDerivAt (fam x L (x+1) d0 d1 d2) (fam x L x c0 c1 c2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x+1) d0 d1 d2 t (by linarith)
    rw [ <-hd0,<-hd1,<-hd2,show x+1-1=x by ring] at h
    exact h
  have dh:∀ t,1<=t->HasDerivAt (fam x L x c0 c1 c2) (fam x L (x-1) b0 b1 b2 t) t:=by
    intro t ht
    have h:=fam_deriv x L x c0 c1 c2 t (by linarith)
    rw [ <-hb0,<-hb1,<-hb2] at h
    exact h
  have dh1:∀ t,1<=t->HasDerivAt (fam x L (x-1) b0 b1 b2)
      (fam x L (x-1-1) e0 e1 e2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1) b0 b1 b2 t (by linarith)
    rw [ <-he0,<-he1,<-he2] at h
    exact h
  have dh2:∀ t,1<=t->HasDerivAt (fam x L (x-1-1) e0 e1 e2)
      (fam x L (x-1-1-1) f0 f1 f2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1-1) e0 e1 e2 t (by linarith)
    rw [ <-hf0,<-hf1,<-hf2] at h
    exact h
  have dh3:∀ t,1<=t->HasDerivAt (fam x L (x-1-1-1) f0 f1 f2)
      (fam x L (x-1-1-1-1) g0 g1 g2 t) t:=by
    intro t ht
    have h:=fam_deriv x L (x-1-1-1) f0 f1 f2 t (by linarith)
    rw [ <-hg0,<-hg1,<-hg2] at h
    exact h
  have hsum :=em_sum_le (fam x L x c0 c1 c2) (fam x L (x-1) b0 b1 b2)
    (fam x L (x-1-1) e0 e1 e2) (fam x L (x-1-1-1) f0 f1 f2)
    (fam x L (x-1-1-1-1) g0 g1 g2) (fam x L (x+1) d0 d1 d2) dH dh dh1 dh2 dh3
    (fun k=>y*γ/(k:ℝ)^2) n (by
      intro k hk t ht
      have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
      have hkn:k<=n:=(Finset.mem_Icc.mp hk).2
      have hk1':(1:ℝ)<=k:=by exact_mod_cast hk1
      have hkn':(k:ℝ)<=n:=by exact_mod_cast hkn
      have ht0:0<t:=by linarith [ht.1]
      have hv0:0<=L-Real.log t:=by
        rw [hL];linarith [Real.log_le_log ht0 (show t<=(n:ℝ)+1 by linarith [ht.2])]
      have hv1:L-Real.log t<=L:=by linarith [Real.log_nonneg (show (1:ℝ)<=t by linarith [ht.1])]
      have hE:=weight4_le2 x L t k hx1 hk1 ht.1
      have hE0:0<Real.exp ((x-1-1-1-1)*Real.log t-x*L):=Real.exp_pos _
      have hp:=hγ (L-Real.log t) hv0 hv1
      simp only [fam]
      have h1:Real.exp ((x-1-1-1-1)*Real.log t-x*L)*γ<=
          Real.exp ((x-1-1-1-1)*Real.log t-x*L)*
            (g0+g1*(L-Real.log t)+g2*(L-Real.log t)^2):=
        mul_le_mul_of_nonneg_left hp hE0.le
      have h2:y/(k:ℝ)^2*γ<=Real.exp ((x-1-1-1-1)*Real.log t-x*L)*γ:=
        mul_le_mul_of_nonpos_right hE hγ0
      have e:y*γ/(k:ℝ)^2=y/(k:ℝ)^2*γ:=by ring
      rw [e]
      linarith)
  have hcs:=sq_sum n
  have hms:∑ k∈Finset.Icc 1 n,y*γ/(k:ℝ)^2=
      y*γ*∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^2:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  have hyγ:y*γ<=0:=mul_nonpos_of_nonneg_of_nonpos hy0.le hγ0
  have hrem:-(∑ k∈Finset.Icc 1 n,y*γ/(k:ℝ)^2)/720<=-(y*γ)/360:=by
    rw [hms]
    have hcs0:0<=∑ k∈Finset.Icc 1 n,(1:ℝ)/(k:ℝ)^2:=
      Finset.sum_nonneg (fun k _=>by positivity)
    nlinarith
  have hexpL:Real.exp L=(n:ℝ)+1:=by rw [hL,Real.exp_log hN]
  have v1:fam x L x c0 c1 c2 ((n:ℝ)+1)=c0:=by
    rw [fam_top x L x c0 c1 c2 ((n:ℝ)+1) hL];simp
  have v2:fam x L (x+1) d0 d1 d2 ((n:ℝ)+1)=((n:ℝ)+1)*d0:=by
    rw [fam_top x L (x+1) d0 d1 d2 ((n:ℝ)+1) hL,show x+1-x=1 by ring,one_mul,hexpL]
  have v3:fam x L (x-1) b0 b1 b2 ((n:ℝ)+1)=b0/((n:ℝ)+1):=by
    rw [fam_top x L (x-1) b0 b1 b2 ((n:ℝ)+1) hL,show x-1-x=-1 by ring,neg_one_mul,
      Real.exp_neg,hexpL]
    field_simp
  rw [v1,v2,v3,fam_one,fam_one,fam_one] at hsum
  rw [ <-hy] at hsum
  linarith
lemma em_fam_ge2 (x L:ℝ) (n:ℕ) (hx1:x<=2) (hL:L=Real.log ((n:ℝ)+1))
    (c0 c1 c2 b0 b1 b2 e0 e1 e2 f0 f1 f2 g0 g1 g2 d0 d1 d2 γ:ℝ)
    (hb0:b0=x*c0-c1) (hb1:b1=x*c1-2*c2) (hb2:b2=x*c2)
    (he0:e0=(x-1)*b0-b1) (he1:e1=(x-1)*b1-2*b2) (he2:e2=(x-1)*b2)
    (hf0:f0=(x-1-1)*e0-e1) (hf1:f1=(x-1-1)*e1-2*e2)
    (hf2:f2=(x-1-1)*e2)
    (hg0:g0=(x-1-1-1)*f0-f1) (hg1:g1=(x-1-1-1)*f1-2*f2)
    (hg2:g2=(x-1-1-1)*f2)
    (hd0:c0=(x+1)*d0-d1) (hd1:c1=(x+1)*d1-2*d2) (hd2:c2=(x+1)*d2)
    (hγ0:0<=γ) (hγ:∀ v,0<=v->v<=L->g0+g1*v+g2*v^2<=γ):
    -(Real.exp (-(x*L))*γ)/360<=
    (∑ k∈Finset.Icc 1 n,fam x L x c0 c1 c2 k)+c0/2
      - (((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12):=by
  have h:=em_fam_le2 x L n hx1 hL (-c0) (-c1) (-c2) (-b0) (-b1) (-b2) (-e0) (-e1) (-e2)
    (-f0) (-f1) (-f2) (-g0) (-g1) (-g2) (-d0) (-d1) (-d2) (-γ)
    (by rw [hb0];ring) (by rw [hb1];ring) (by rw [hb2];ring)
    (by rw [he0];ring) (by rw [he1];ring) (by rw [he2];ring)
    (by rw [hf0];ring) (by rw [hf1];ring) (by rw [hf2];ring)
    (by rw [hg0];ring) (by rw [hg1];ring) (by rw [hg2];ring)
    (by rw [hd0];ring) (by rw [hd1];ring) (by rw [hd2];ring)
    (by linarith) (fun v hv0 hv1=>by have:=hγ v hv0 hv1;linarith)
  simp only [fam_neg,Finset.sum_neg_distrib] at h
  have e:∀ T:ℝ,-T+-c0/2-
      (((n:ℝ)+1)*-d0-Real.exp (-(x*L))*(-d0+-d1*L+-d2*L^2)+
          Real.exp (-(x*L))*(-c0+-c1*L+-c2*L^2)/2+
        (-b0/((n:ℝ)+1)-Real.exp (-(x*L))*(-b0+-b1*L+-b2*L^2))/12)=
      -(T+c0/2-(((n:ℝ)+1)*d0-Real.exp (-(x*L))*(d0+d1*L+d2*L^2)
        +Real.exp (-(x*L))*(c0+c1*L+c2*L^2)/2
        +(b0/((n:ℝ)+1)-Real.exp (-(x*L))*(b0+b1*L+b2*L^2))/12)):=by
    intro T;ring
  rw [e] at h
  have e2:-(Real.exp (-(x*L))*-γ)/360=-(-(Real.exp (-(x*L))*γ)/360):=by ring
  rw [e2] at h
  linarith
end WCJ107534R3
namespace WCJ107534F12
lemma cert_E1 (x L:ℝ) (hx0:1<=x) (hx1:x<=2) (hL:8/5<=L):
    0<=(L^2*x^3/12-L^2*x^2/3+L^2*x/12+L^2/2-L*x^2/2+4*L*x/3-13*L/60+x/2-8/5):=by
  refine WCM107534D4.bc2 300 (x-1) (2-x) 3 (L-8/5) 1 2 [[222,505,100],[720,1295,200],[470,845,75],[36,135,0]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_B1 (x z:ℝ) (hx0:1<=x) (hx1:x<=2) (hz0:0<=z) (hz1:z<=1):
    0<=(-x^5*z/36-x^5/18+x^4*z/4+29*x^4/360-3*x^3*z/4+73*x^3/180+23*x^2*z/36-7*x^2/45+2*x*z/3-167*x/180-z+323/360):=by
  refine WCM107534D4.bc2 360 (x-1) (2-x) 5 z (1-z) 1 [[88,8],[448,248],[1268,1128],[2058,2028],[1593,1593],[423,423]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_B2 (x z:ℝ) (hx0:1<=x) (hx1:x<=2) (hz0:0<=z) (hz1:z<=1):
    0<=(x^4*z/6-x^4/90-23*x^3*z/18+9*x^3/10+593*x^2*z/180-25*x^2/36-109*x*z/36-69*x/20+13*z/30+187/45):=by
  refine WCM107534D4.bc2 180 (x-1) (2-x) 5 z (1-z) 2 [[162,250,88],[417,535,118],[397,421,24],[463,751,288],[591,1155,564],[270,540,270]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_B0z (x z:ℝ) (hx0:1<=x) (hx1:x<=2) (hz0:0<=z) (hz1:z<=1):
    0<=(-x^3*z/6+x^3/3+11*x^2*z/10-37*x^2/45-7*x*z/3-82*x/45+8*z/5+14/3):=by
  refine WCM107534D4.bc2 90 (x-1) (2-x) 3 z (1-z) 1 [[212,230],[414,411],[208,202],[36,36]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_E5 (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(-x^3/6-5*x^2/18-x/9+8/3):=by
  refine WCM107534D4.bc1 18 (x-1) (2-x) 3 [38,93,58,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma comb_P (z nu lam kap e1 b1 b2 b0 e5:ℝ) (hz0:0<=z) (hz1:z<=1) (hnu0:0<=nu)
    (hnu1:nu<=1/5) (hlam0:0<=lam) (hlam1:lam<=1) (hkap0:0<=kap) (hkap1:kap<=1)
    (h1:4/5<=e1) (h2:-7/5<=b1) (h3:-6<=b2) (h4:-6<=b0) (h5:e5<=8/3):
    0<=2/3+4*z*e1+nu*z*kap*b1+nu*z*lam*b2+nu^2*z*b0-nu^2*e5:=by
  have hnz:0<=nu*z:=mul_nonneg hnu0 hz0
  have a1:0<=z*(e1-4/5):=mul_nonneg hz0 (by linarith)
  have a2:0<=nu*z*kap*(b1+7/5):=mul_nonneg (mul_nonneg hnz hkap0) (by linarith)
  have a3:0<=nu*z*lam*(b2+6):=mul_nonneg (mul_nonneg hnz hlam0) (by linarith)
  have hn2:0<=nu^2:=sq_nonneg nu
  have a4:0<=nu^2*z*(b0+6):=mul_nonneg (mul_nonneg hn2 hz0) (by linarith)
  have a5:0<=nu^2*(8/3-e5):=mul_nonneg hn2 (by linarith)
  have a6:0<=nu*z*(1-kap):=mul_nonneg hnz (by linarith)
  have a7:0<=nu*z*(1-lam):=mul_nonneg hnz (by linarith)
  have a8:0<=z*(1/5-nu):=mul_nonneg hz0 (by linarith)
  have hn25:nu^2<=1/25:=by nlinarith
  have a9:0<=z*(1/25-nu^2):=mul_nonneg hz0 (by linarith)
  linarith
lemma cert_P (x z nu lam kap L:ℝ) (hx0:1<=x) (hx1:x<=2) (hz0:0<=z) (hz1:z<=1) (hnu0:0<=nu) (hnu1:nu<=1/5) (hlam0:0<=lam) (hlam1:lam<=1) (hkap0:0<=kap) (hkap1:kap<=1) (hray:8/5<=L):
    0<=(L^2*x^3*z/3-4*L^2*x^2*z/3+L^2*x*z/3+2*L^2*z-2*L*x^2*z+16*L*x*z/3-13*L*z/15-kap*nu*x^5*z^2/36-kap*nu*x^5*z/18+kap*nu*x^4*z^2/4+29*kap*nu*x^4*z/360-3*kap*nu*x^3*z^2/4+73*kap*nu*x^3*z/180+23*kap*nu*x^2*z^2/36-7*kap*nu*x^2*z/45+2*kap*nu*x*z^2/3-167*kap*nu*x*z/180-kap*nu*z^2-181*kap*nu*z/360+lam*nu*x^4*z^2/6-lam*nu*x^4*z/90-23*lam*nu*x^3*z^2/18+9*lam*nu*x^3*z/10+593*lam*nu*x^2*z^2/180-25*lam*nu*x^2*z/36-109*lam*nu*x*z^2/36-69*lam*nu*x*z/20+13*lam*nu*z^2/30-83*lam*nu*z/45-nu^2*x^3*z^2/6+nu^2*x^3*z/3-nu^2*x^3/6+11*nu^2*x^2*z^2/10-37*nu^2*x^2*z/45-5*nu^2*x^2/18-7*nu^2*x*z^2/3-82*nu^2*x*z/45-nu^2*x/9+8*nu^2*z^2/5-4*nu^2*z/3+2*x*z-16*z/5+2/3):=by
  have key:(L^2*x^3*z/3-4*L^2*x^2*z/3+L^2*x*z/3+2*L^2*z-2*L*x^2*z+16*L*x*z/3-13*L*z/15-kap*nu*x^5*z^2/36-kap*nu*x^5*z/18+kap*nu*x^4*z^2/4+29*kap*nu*x^4*z/360-3*kap*nu*x^3*z^2/4+73*kap*nu*x^3*z/180+23*kap*nu*x^2*z^2/36-7*kap*nu*x^2*z/45+2*kap*nu*x*z^2/3-167*kap*nu*x*z/180-kap*nu*z^2-181*kap*nu*z/360+lam*nu*x^4*z^2/6-lam*nu*x^4*z/90-23*lam*nu*x^3*z^2/18+9*lam*nu*x^3*z/10+593*lam*nu*x^2*z^2/180-25*lam*nu*x^2*z/36-109*lam*nu*x*z^2/36-69*lam*nu*x*z/20+13*lam*nu*z^2/30-83*lam*nu*z/45-nu^2*x^3*z^2/6+nu^2*x^3*z/3-nu^2*x^3/6+11*nu^2*x^2*z^2/10-37*nu^2*x^2*z/45-5*nu^2*x^2/18-7*nu^2*x*z^2/3-82*nu^2*x*z/45-nu^2*x/9+8*nu^2*z^2/5-4*nu^2*z/3+2*x*z-16*z/5+2/3)=
      2/3+4*z*(L^2*x^3/12-L^2*x^2/3+L^2*x/12+L^2/2-L*x^2/2+4*L*x/3-13*L/60+x/2-4/5)+nu*z*kap*(-x^5*z/36-x^5/18+x^4*z/4+29*x^4/360-3*x^3*z/4+73*x^3/180+23*x^2*z/36-7*x^2/45+2*x*z/3-167*x/180-z-181/360)+nu*z*lam*(x^4*z/6-x^4/90-23*x^3*z/18+9*x^3/10+593*x^2*z/180-25*x^2/36-109*x*z/36-69*x/20+13*z/30-83/45)+nu^2*z*(-x^3*z/6+x^3/3+11*x^2*z/10-37*x^2/45-7*x*z/3-82*x/45+8*z/5-4/3)-nu^2*(x^3/6+5*x^2/18+x/9):=by
    ring
  rw [key]
  exact comb_P z nu lam kap _ _ _ _ _ hz0 hz1 hnu0 hnu1 hlam0 hlam1 hkap0 hkap1
    (by linarith [cert_E1 x L hx0 hx1 hray]) (by linarith [cert_B1 x z hx0 hx1 hz0 hz1])
    (by linarith [cert_B2 x z hx0 hx1 hz0 hz1]) (by linarith [cert_B0z x z hx0 hx1 hz0 hz1])
    (by linarith [cert_E5 x hx0 hx1])
lemma cert_Q (x L:ℝ) (hx0:1<=x) (hx1:x<=2) (hray:8/5<=L):
    0<=(L^2*x^3/12-L^2*x^2/3+L^2*x/12+L^2/2-L*x^2/2+4*L*x/3-13*L/60+x/2-4/5):=by
  refine WCM107534D4.bc2 300 (x-1) (2-x) 3 (L-8/5) 1 2 [[462,505,100],[1440,1295,200],[1190,845,75],[276,135,0]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_r2 (x L:ℝ) (hx0:1<=x) (hx1:x<=2) (hray:8/5<=L):
    0<=(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4+7*L^2*x/12+L^2/2-8*L*x^3/45-8*L*x^2/15+22*L*x/15+82*L/45-x^3/60-x^2/20-x/20+119/60):=by
  refine WCM107534D4.bc2 900 (x-1) (2-x) 4 (L-8/5) 1 2 [[6928,4240,600],[26572,15880,2100],[35370,19800,2250],[18657,9000,675],[3123,1080,0]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_rpos (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(360-2*(x+1)*x*(2-x)*(3-x)):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 4 [352,1408,2122,1428,360] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gM (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(x*(x-1)*(x-2)*(x-3)):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 4 [0,2,5,2,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gB0lo (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(12*x^2-36*x+22+6):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 3 [4,0,0,4] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gB1lo (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(-8*x^3+36*x^2-44*x+12+4):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 3 [0,4,20,8] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gB0hi (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(-(12*x^2-36*x+22)):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 2 [2,16,2] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gB1hi (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(4-(-8*x^3+36*x^2-44*x+12)):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 3 [8,20,4,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gB2hi (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(1-(x^4-6*x^3+11*x^2-6*x)):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 4 [1,2,1,2,1] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gG0 (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(2*(15*x^4-40*x^3+30*x-1)+48):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 14 [56,724,4256,15024,35406,58512,69198,58512,34548,13412,2956,224,6,24,6] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gG1 (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3)+18):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 8 [2,0,4,176,660,1060,864,348,54] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cert_gG2 (x:ℝ) (hx0:1<=x) (hx1:x<=2):
    0<=(x*(x-1)*(x-2)*(x-3)*(x+1)^2):=by
  refine WCM107534D4.bc1 1 (x-1) (2-x) 6 [0,8,44,86,69,18,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
end WCJ107534F12
namespace WCJ107534R3
open Finset
set_option maxHeartbeats 8000000 in
theorem stripF12 (n:ℕ) (hn:4<=n) (x:ℝ) (hx1:1<=x) (hx2:x<=2):
    0<=(1+2*∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k))^2-
      (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (1+∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k)^2):=by
  have hx0:0<=x:=by linarith
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hn5:(5:ℝ)<=(n:ℝ)+1:=by
    have:(4:ℝ)<=n:=by exact_mod_cast hn
    linarith
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL]
  have hL8:8/5<=L:=by
    rw [hL];exact le_trans log_five_ge (Real.log_le_log (by norm_num) hn5)
  have hs:0<x+1:=by linarith
  obtain ⟨y,hy⟩:∃ y,y=Real.exp (-(x*L)):=⟨_,rfl⟩
  have hy0:0<y:=by rw [hy];exact Real.exp_pos _
  have hL0:0<=L:=by linarith
  have hs':x+1≠0:=hs.ne'
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hSdef
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hAdef
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hBdef
  have famS:∑ k∈Icc 1 n,fam x L x 1 0 0 k=S:=by
    rw [hSdef];apply sum_congr rfl;intro k _;simp only [fam];congr 1<;>ring_nf
  have famA:∑ k∈Icc 1 n,fam x L x 0 1 0 k=A:=by
    rw [hAdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famB:∑ k∈Icc 1 n,fam x L x 0 0 1 k=B:=by
    rw [hBdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famG:∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k
      =2*S-4*(x+1)*A+(x+1)^2*B:=by
    rw [ <-famS,<-famA,<-famB,mul_sum,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib]
    apply sum_congr rfl;intro k _;simp only [fam];ring
  have gM:=WCJ107534F12.cert_gM x hx1 hx2
  have hM1:=em_fam_le2 x L n hx2 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 (1/(x+1)) 0 0 0
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by ring) (by ring)
    (le_refl 0) (fun v _ _=>by nlinarith)
  have hM2:=em_fam_ge2 x L n hx2 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 (1/(x+1)) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp) (by ring) (by ring)
    (by nlinarith) (fun v _ _=>le_of_eq (by ring))
  have hB1:=em_fam_le2 x L n hx2 hL 0 0 1 0 (-2) x 2 (2-4*x) (x^2-x)
    (6*x-6) (-6*x^2+12*x-4) (x^3-3*x^2+2*x)
    (12*x^2-36*x+22) (-8*x^3+36*x^2-44*x+12)
    (x^4-6*x^3+11*x^2-6*x)
    (2/(x+1)^3) (2/(x+1)^2) (1/(x+1)) (-6-4*L)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp)
    (by first | (field_simp;ring) | field_simp) (by first | (field_simp;ring) | field_simp)
    (by linarith) (fun v hv0 hv1=>by
      have h0:=WCJ107534F12.cert_gB0lo x hx1 hx2
      have h1:=WCJ107534F12.cert_gB1lo x hx1 hx2
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=-8*x^3+36*x^2-44*x+12+4) hv0,
        mul_nonneg (by nlinarith:(0:ℝ)<=x^4-6*x^3+11*x^2-6*x) (sq_nonneg v)])
  have hB2:=em_fam_ge2 x L n hx2 hL 0 0 1 0 (-2) x 2 (2-4*x) (x^2-x)
    (6*x-6) (-6*x^2+12*x-4) (x^3-3*x^2+2*x)
    (12*x^2-36*x+22) (-8*x^3+36*x^2-44*x+12)
    (x^4-6*x^3+11*x^2-6*x)
    (2/(x+1)^3) (2/(x+1)^2) (1/(x+1)) (4*L+L^2)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by first | (field_simp;ring) | field_simp)
    (by first | (field_simp;ring) | field_simp) (by first | (field_simp;ring) | field_simp)
    (by positivity) (fun v hv0 hv1=>by
      have h0:=WCJ107534F12.cert_gB0hi x hx1 hx2
      have h1:=WCJ107534F12.cert_gB1hi x hx1 hx2
      have h2:=WCJ107534F12.cert_gB2hi x hx1 hx2
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=4-(-8*x^3+36*x^2-44*x+12)) hv0,
        mul_nonneg (by linarith:(0:ℝ)<=1-(x^4-6*x^3+11*x^2-6*x)) (sq_nonneg v),
        mul_nonneg (by linarith:(0:ℝ)<=L-v) (by linarith:(0:ℝ)<=L+v)])
  have hG1:=em_fam_le2 x L n hx2 hL 2 (-4*(x+1)) ((x+1)^2)
    (6*x+4) (-6*x^2-8*x-2) (x^3+2*x^2+x)
    (12*x^2+6*x-2) (-8*x^3-6*x^2+4*x+2) (x^4+x^3-x^2-x)
    (20*x^3-12*x^2-18*x+2) (-10*x^4+8*x^3+18*x^2-4*x-4)
    (x^5-x^4-3*x^3+x^2+2*x)
    (2*(15*x^4-40*x^3+30*x-1))
    (-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3))
    (x*(x-1)*(x-2)*(x-3)*(x+1)^2)
    0 (-2) (x+1) (-48-18*L)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by nlinarith) (fun v hv0 hv1=>by
      have h0:=WCJ107534F12.cert_gG0 x hx1 hx2
      have h1:=WCJ107534F12.cert_gG1 x hx1 hx2
      have h2:=WCJ107534F12.cert_gG2 x hx1 hx2
      nlinarith [mul_nonneg (by linarith:(0:ℝ)<=
          -4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3)+18) hv0,
        mul_nonneg h2 (sq_nonneg v)])
  rw [famS] at hM1 hM2
  rw [famB] at hB1 hB2
  rw [famG] at hG1
  rw [ <-hy] at hM1 hM2 hB1 hB2 hG1
  obtain ⟨N,hNdef⟩:∃ N,N=(n:ℝ)+1:=⟨_,rfl⟩
  rw [ <-hNdef] at hM1 hM2 hB1 hB2 hG1 hN
  have hLN':L=Real.log N:=by rw [hL,hNdef]
  have hexpL:Real.exp L=N:=by rw [hLN',Real.exp_log hN]
  have hN5:5<=N:=by rw [hNdef];exact hn5
  have hS0:0<=S:=sum_nonneg (fun k _=>(Real.exp_pos _).le)
  have hB0:0<=B:=sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hyN:N*y<=1:=by
    rw [hy,<-hexpL,<-Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have:=mul_nonneg (by linarith:(0:ℝ)<=x-1) hL0
    linarith
  have hz0:0<=N*y:=mul_nonneg hN.le hy0.le
  have hLN:L<=N:=by
    have:=Real.log_le_sub_one_of_pos hN;rw [ <-hLN'] at this;linarith
  have hL2N :L^2<=N:=by
    have hsq:0<Real.sqrt N:=Real.sqrt_pos.mpr hN
    have h1:=Real.log_le_sub_one_of_pos (show 0<Real.sqrt N/Real.exp 1 by positivity)
    rw [Real.log_div hsq.ne' (Real.exp_pos 1).ne',Real.log_exp,Real.log_sqrt hN.le,<-hLN'] at h1
    have he:=Real.exp_one_gt_d9
    have hs2:Real.sqrt N^2=N:=Real.sq_sqrt hN.le
    have hL':L<=2*Real.sqrt N/Real.exp 1:=by
      have h2:L/2<=Real.sqrt N/Real.exp 1:=by linarith
      have h3:2*Real.sqrt N/Real.exp 1=2*(Real.sqrt N/Real.exp 1):=by ring
      rw [h3];linarith
    calc L^2<=(2*Real.sqrt N/Real.exp 1)^2:=pow_le_pow_left₀ hL0 hL' 2
      _=4*N/Real.exp 1^2:=by rw [div_pow,mul_pow,hs2];ring
      _<=N:=by
        rw [div_le_iff₀ (by positivity)]
        have he2:4<=Real.exp 1^2:=by
          calc (4:ℝ)=2^2:=by norm_num
            _<=Real.exp 1^2:=pow_le_pow_left₀ (by norm_num) (by linarith) 2
        linarith [mul_le_mul_of_nonneg_left he2 hN.le]
  have hr:0<=S+1/2-N/(x+1):=by
    have hrp:=WCJ107534F12.cert_rpos x hx1 hx2
    have e:S+1/2-N/(x+1)=(S+1/2-(N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12))
        +(y*(1/2-1/(x+1)-x/12)+x/(12*N)):=by
      field_simp;ring
    rw [e]
    have hxN:y*x/12<=x/(12*N):=by
      rw [le_div_iff₀ (by positivity)];linarith [mul_le_mul_of_nonneg_left hyN (by linarith:(0:ℝ)<=x)]
    have e2:y*(1/2-1/(x+1)-x/12)+y*x/12
        -y*((x-1-1-1)*(x-1-1)*(x-1)*x)/360
        =y*(x-1)/(720*(x+1))*(360-2*(x+1)*x*(2-x)*(3-x)):=by
      field_simp;ring
    have:0<=y*(x-1)/(720*(x+1)):=
      div_nonneg (mul_nonneg hy0.le (by linarith)) (by positivity)
    linarith [mul_nonneg this hrp]
  have hr2:B-2*N/(x+1)^3<=0:=by
    have hc:=WCJ107534F12.cert_r2 x L hx1 hx2 hL8
    have e:B-2*N/(x+1)^3=(B+0/2-(N*(2/(x+1)^3)
        -y*(2/(x+1)^3+2/(x+1)^2*L+1/(x+1)*L^2)
        +y*(0+0*L+1*L^2)/2+(0/N-y*(0+-2*L+x*L^2))/12))
        + y*(L^2*(-(x-2)*(x-3)/(12*(x+1)))-2*L*(1/(x+1)^2-1/12)
          -2/(x+1)^3):=by
      field_simp;ring
    rw [e]
    have e2:y*(L^2*(-(x-2)*(x-3)/(12*(x+1)))-2*L*(1/(x+1)^2-1/12)
          -2/(x+1)^3)+-(y*(-6-4*L))/360=-(y/(x+1)^3)*(L^2*x^4/12-L^2*x^3/4-L^2*x^2/4+7*L^2*x/12+L^2/2-8*L*x^3/45-8*L*x^2/15+22*L*x/15+82*L/45-x^3/60-x^2/20-x/20+119/60):=by
      field_simp;ring
    have:0<=y/(x+1)^3:=by positivity
    linarith [mul_nonneg this hc]
  have hF:(1+2*S)*A^2-S*(1+S)*B=
      (S+1/2)*(2*A^2-(S+1/2)*B)+B/4:=by
    ring
  have hident:2*A^2-(S+1/2)*B=
      -(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)
      +(2*(N/(x+1)^2-A)^2-(S+1/2-N/(x+1))*(B-2*N/(x+1)^3)):=by
    field_simp;ring
  have hrho:0<=2*(N/(x+1)^2-A)^2
      -(S+1/2-N/(x+1))*(B-2*N/(x+1)^3):=by
    have:(S+1/2-N/(x+1))*(B-2*N/(x+1)^3)<=0:=
      mul_nonpos_of_nonneg_of_nonpos hr hr2
    linarith [sq_nonneg (N/(x+1)^2-A)]
  rw [hF]
  have hM0:0<S+1/2:=by linarith
  have hNs:0<N/(x+1)^3:=by positivity
  have hGsum:2*(S+1/2)-4*(x+1)*A+(x+1)^2*B
      =2*S-4*(x+1)*A+(x+1)^2*B+2/2:=by ring
  rcases le_total (2*(S+1/2)-4*(x+1)*A+(x+1)^2*B) 0 with hG | hG
  · have hD:0<=2*A^2-(S+1/2)*B:=by
      rw [hident]
      have:0<=-(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B):=by
        linarith [mul_nonneg hNs.le (neg_nonneg.mpr hG)]
      linarith
    have:=mul_nonneg hM0.le hD
    linarith
  · have hMhi:S+1/2<=N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12:=by
      linarith
    have hGhi:2*(S+1/2)-4*(x+1)*A+(x+1)^2*B<=
        (N*0-y*(0+-2*L+(x+1)*L^2)+y*(2+-4*(x+1)*L+(x+1)^2*L^2)/2
        + ((6*x+4)/N-y*(6*x+4+(-6*x^2-8*x-2)*L
          +(x^3+2*x^2+x)*L^2))/12)+y*(48+18*L)/360:=by
      rw [hGsum];linarith
    have hBlo:(N*(2/(x+1)^3)-y*(2/(x+1)^3+2/(x+1)^2*L+1/(x+1)*L^2)
        +y*(0+0*L+1*L^2)/2+(0/N-y*(0+-2*L+x*L^2))/12)
        -y*(4*L+L^2)/360<=B:=by
      linarith
    obtain ⟨Mh,hMh⟩:∃ Mh,Mh=N*(1/(x+1))-y*(1/(x+1)+0*L+0*L^2)
        +y*(1+0*L+0*L^2)/2+(x/N-y*(x+0*L+0*L^2))/12:=⟨_,rfl⟩
    obtain ⟨Gh,hGh⟩:∃ Gh,Gh=(N*0-y*(0+-2*L+(x+1)*L^2)
        +y*(2+-4*(x+1)*L+(x+1)^2*L^2)/2
        + ((6*x+4)/N-y*(6*x+4+(-6*x^2-8*x-2)*L
          +(x^3+2*x^2+x)*L^2))/12)+y*(48+18*L)/360:=⟨_,rfl⟩
    obtain ⟨Bl,hBl⟩:∃ Bl,Bl=(N*(2/(x+1)^3)
        -y*(2/(x+1)^3+2/(x+1)^2*L+1/(x+1)*L^2)
        +y*(0+0*L+1*L^2)/2+(0/N-y*(0+-2*L+x*L^2))/12)
        -y*(4*L+L^2)/360:=⟨_,rfl⟩
    rw [ <-hMh] at hMhi
    rw [ <-hGh] at hGhi
    rw [ <-hBl] at hBlo
    have hP:=WCJ107534F12.cert_P x (N*y) (1/N) (L/N) (L^2/N) L hx1 hx2 hz0 hyN
      (div_nonneg zero_le_one hN.le) (by rw [div_le_iff₀ hN];linarith) (div_nonneg hL0 hN.le)
      (by rw [div_le_iff₀ hN];linarith) (div_nonneg (sq_nonneg L) hN.le)
      (by rw [div_le_iff₀ hN];linarith) hL8
    have key:4*(1/N)*(x+1)^4*(Bl/4-Mh*(N/(x+1)^3)*Gh)=(L^2*x^3*(N*y)/3-4*L^2*x^2*(N*y)/3+L^2*x*(N*y)/3+2*L^2*(N*y)-2*L*x^2*(N*y)+16*L*x*(N*y)/3-13*L*(N*y)/15-(L^2/N)*(1/N)*x^5*(N*y)^2/36-(L^2/N)*(1/N)*x^5*(N*y)/18+(L^2/N)*(1/N)*x^4*(N*y)^2/4+29*(L^2/N)*(1/N)*x^4*(N*y)/360-3*(L^2/N)*(1/N)*x^3*(N*y)^2/4+73*(L^2/N)*(1/N)*x^3*(N*y)/180+23*(L^2/N)*(1/N)*x^2*(N*y)^2/36-7*(L^2/N)*(1/N)*x^2*(N*y)/45+2*(L^2/N)*(1/N)*x*(N*y)^2/3-167*(L^2/N)*(1/N)*x*(N*y)/180-(L^2/N)*(1/N)*(N*y)^2-181*(L^2/N)*(1/N)*(N*y)/360+(L/N)*(1/N)*x^4*(N*y)^2/6-(L/N)*(1/N)*x^4*(N*y)/90-23*(L/N)*(1/N)*x^3*(N*y)^2/18+9*(L/N)*(1/N)*x^3*(N*y)/10+593*(L/N)*(1/N)*x^2*(N*y)^2/180-25*(L/N)*(1/N)*x^2*(N*y)/36-109*(L/N)*(1/N)*x*(N*y)^2/36-69*(L/N)*(1/N)*x*(N*y)/20+13*(L/N)*(1/N)*(N*y)^2/30-83*(L/N)*(1/N)*(N*y)/45-(1/N)^2*x^3*(N*y)^2/6+(1/N)^2*x^3*(N*y)/3-(1/N)^2*x^3/6+11*(1/N)^2*x^2*(N*y)^2/10-37*(1/N)^2*x^2*(N*y)/45-5*(1/N)^2*x^2/18-7*(1/N)^2*x*(N*y)^2/3-82*(1/N)^2*x*(N*y)/45-(1/N)^2*x/9+8*(1/N)^2*(N*y)^2/5-4*(1/N)^2*(N*y)/3+2*x*(N*y)-16*(N*y)/5+2/3):=by
      rw [hBl,hMh,hGh];field_simp;ring
    have h4:0<4*(1/N)*(x+1)^4:=by positivity
    have hfin:0<=Bl/4-Mh*(N/(x+1)^3)*Gh:=by
      rw [ <-key] at hP
      by_contra hneg
      push_neg at hneg
      have:=mul_neg_of_pos_of_neg h4 hneg
      linarith
    have hMG:(S+1/2)*(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)
         <=Mh*(N/(x+1)^3)*Gh:=by
      have h1:(S+1/2)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)<=Mh*Gh:=
        mul_le_mul hMhi hGhi hG (by linarith)
      linarith [mul_le_mul_of_nonneg_left h1 hNs.le]
    have hmain:(S+1/2)*(2*A^2-(S+1/2)*B)>=
        -((S+1/2)*(N/(x+1)^3)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)):=by
      rw [hident]
      have:=mul_nonneg hM0.le hrho
      linarith
    linarith
end WCJ107534R3
namespace WCM107534W
open Finset OMA.S_mo_107534
noncomputable def Fnf (n:ℕ) (x:ℝ):ℝ:=
  (1+2*∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k))^2-
      (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (1+∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))*
        (∑ k∈Icc 1 n,Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
          (Real.log ((n:ℝ)+1)-Real.log k)^2)
noncomputable def pQ (n:ℕ) (x:ℝ):ℝ:=∑ k∈Icc 1 n,(k:ℝ)^x*Real.log k
noncomputable def pR (n:ℕ) (x:ℝ):ℝ:=∑ k∈Icc 1 n,(k:ℝ)^x*Real.log k^2
lemma cast_pos_of_mem {n k:ℕ} (hk:k∈Icc 1 n):(0:ℝ)<k:=by
  have:=(mem_Icc.mp hk).1
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
lemma hasDerivAt_pS (n:ℕ) (x:ℝ):HasDerivAt (powerSum n) (pQ n x) x:=by
  have h:∀ k∈Icc 1 n,HasDerivAt (fun y:ℝ=>(k:ℝ)^y) ((k:ℝ)^x*Real.log k) x:=
    fun k hk=>(Real.hasStrictDerivAt_const_rpow (cast_pos_of_mem hk) x).hasDerivAt
  have:=HasDerivAt.fun_sum h
  unfold powerSum pQ
  exact this
lemma hasDerivAt_pQ (n:ℕ) (x:ℝ):HasDerivAt (pQ n) (pR n x) x:=by
  have h:∀ k∈Icc 1 n,HasDerivAt (fun y:ℝ=>(k:ℝ)^y*Real.log k)
      ((k:ℝ)^x*Real.log k^2) x:=by
    intro k hk
    have:=((Real.hasStrictDerivAt_const_rpow (cast_pos_of_mem hk) x).hasDerivAt).mul_const
      (Real.log k)
    exact this.congr_deriv (by ring)
  have:=HasDerivAt.fun_sum h
  unfold pQ pR
  exact this
lemma pS_pos (n:ℕ) (hn:1<=n) (x:ℝ):0<powerSum n x:=by
  unfold powerSum
  apply Finset.sum_pos
  ·intro k hk;exact Real.rpow_pos_of_pos (cast_pos_of_mem hk) x
  ·exact ⟨1,mem_Icc.mpr ⟨le_refl 1,hn⟩⟩
lemma var_mono (n:ℕ) (hn:1<=n) (x:ℝ) (hF:0<=Fnf n x):
    0<=(pR (n+1) x*powerSum (n+1) x-pQ (n+1) x*pQ (n+1) x)/powerSum (n+1) x^2
      -(pR n x*powerSum n x-pQ n x*pQ n x)/powerSum n x^2:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  set L:=Real.log ((n:ℝ)+1) with hL
  set c:=Real.exp (x*L) with hc
  have hc0:0<c:=Real.exp_pos _
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hS
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hA
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hB
  have hterm:∀ k∈Icc 1 n,(k:ℝ)^x=c*Real.exp (x*(Real.log k-L)):=by
    intro k hk
    rw [Real.rpow_def_of_pos (cast_pos_of_mem hk),hc,<-Real.exp_add]
    congr 1;ring
  have hP0:powerSum n x=c*S:=by
    unfold powerSum;rw [hS,mul_sum];exact sum_congr rfl hterm
  have hQ0:pQ n x=c*(L*S-A):=by
    unfold pQ;rw [hS,hA,mul_sum,<-sum_sub_distrib,mul_sum]
    apply sum_congr rfl;intro k hk;rw [hterm k hk];ring
  have hR0:pR n x=c*(L^2*S-2*L*A+B):=by
    unfold pR;rw [hS,hA,hB,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib,mul_sum]
    apply sum_congr rfl;intro k hk;rw [hterm k hk];ring
  have hcast:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
  have htop:((n+1:ℕ):ℝ)^x=c:=by
    rw [hcast,Real.rpow_def_of_pos hN,hc,hL];ring_nf
  have htopl:Real.log ((n+1:ℕ):ℝ)=L:=by rw [hcast]
  have hP1:powerSum (n+1) x=c*(S+1):=by
    unfold powerSum;rw [sum_Icc_succ_top (by omega)]
    have:powerSum n x=∑ k∈Icc 1 n,(k:ℝ)^x:=rfl
    rw [ <-this,hP0,htop];ring
  have hQ1:pQ (n+1) x=c*(L*S-A)+c*L:=by
    unfold pQ;rw [sum_Icc_succ_top (by omega)]
    have:pQ n x=∑ k∈Icc 1 n,(k:ℝ)^x*Real.log k:=rfl
    rw [ <-this,hQ0,htop,htopl]
  have hR1:pR (n+1) x=c*(L^2*S-2*L*A+B)+c*L^2:=by
    unfold pR;rw [sum_Icc_succ_top (by omega)]
    have:pR n x=∑ k∈Icc 1 n,(k:ℝ)^x*Real.log k^2:=rfl
    rw [ <-this,hR0,htop,htopl]
  have hSpos:0<S:=by
    rw [hS];apply Finset.sum_pos
    ·intro k _;exact Real.exp_pos _
    ·exact ⟨1,mem_Icc.mpr ⟨le_refl 1,hn⟩⟩
  have hFe:Fnf n x=(1+2*S)*A^2-S*(1+S)*B:=by
    unfold Fnf;rw [hS,hA,hB]
  rw [hFe] at hF
  rw [hP0,hQ0,hR0,hP1,hQ1,hR1]
  have key:((c*(L^2*S-2*L*A+B)+c*L^2)*(c*(S+1))-
        (c*(L*S-A)+c*L)*(c*(L*S-A)+c*L))/(c*(S+1))^2-
      ((c*(L^2*S-2*L*A+B))*(c*S)-(c*(L*S-A))*(c*(L*S-A)))/
        (c*S)^2=((1+2*S)*A^2-S*(1+S)*B)/(S^2*(S+1)^2):=by
    field_simp
    ring
  rw [key]
  positivity
theorem main_of_Fnf (hF:∀ n:ℕ,2<=n->∀ x:ℝ,0<=Fnf n x):
    ∀ n:ℕ,2<=n->
      ConvexOn ℝ Set.univ (fun x:ℝ=>Real.log (powerSum (n+1) x/powerSum n x)):=by
  intro n hn
  have hn1:1<=n:=by omega
  have hP0:∀ x,0<powerSum n x:=pS_pos n hn1
  have hP1:∀ x,0<powerSum (n+1) x:=pS_pos (n+1) (by omega)
  set g:ℝ->ℝ:=fun x=>pQ (n+1) x/powerSum (n+1) x-pQ n x/powerSum n x with hg
  have hf:∀ x,HasDerivAt (fun x:ℝ=>Real.log (powerSum (n+1) x/powerSum n x)) (g x) x:=by
    intro x
    have h1:=(hasDerivAt_pS (n+1) x).fun_div (hasDerivAt_pS n x) (hP0 x).ne'
    have h2:=h1.log (div_pos (hP1 x) (hP0 x)).ne'
    convert h2 using 1
    simp only [hg]
    field_simp [(hP0 x).ne',(hP1 x).ne']
  have hg':∀ x,HasDerivAt g
      ((pR (n+1) x*powerSum (n+1) x-pQ (n+1) x*pQ (n+1) x)/powerSum (n+1) x^2
      -(pR n x*powerSum n x-pQ n x*pQ n x)/powerSum n x^2) x:=by
    intro x
    exact ((hasDerivAt_pQ (n+1) x).fun_div (hasDerivAt_pS (n+1) x) (hP1 x).ne').sub
      ((hasDerivAt_pQ n x).fun_div (hasDerivAt_pS n x) (hP0 x).ne')
  have hdf:deriv (fun x:ℝ=>Real.log (powerSum (n+1) x/powerSum n x))=g:=
    funext fun x=>(hf x).deriv
  apply Monotone.convexOn_univ_of_deriv (fun x=>(hf x).differentiableAt)
  rw [hdf]
  apply monotone_of_deriv_nonneg (fun x=>(hg' x).differentiableAt)
  intro x
  rw [(hg' x).deriv]
  exact var_mono n hn1 x (hF n hn x)
end WCM107534W
namespace WCM107534I
open Finset
variable (x:ℝ)
noncomputable def σ (j:ℕ):ℝ:=∑ k∈Icc 1 j,(k:ℝ)^x
noncomputable def τ (j:ℕ):ℝ:=∑ k∈Icc 1 j,(k:ℝ)^x*Real.log ((j:ℝ)/k)
noncomputable def ρ (j:ℕ):ℝ:=∑ k∈Icc 1 j,(k:ℝ)^x*Real.log ((j:ℝ)/k)^2
noncomputable def G (N:ℕ):ℝ:=(σ x N+σ x (N-1))*τ x N^2-σ x (N-1)*σ x N*ρ x N
lemma cast_pos_of_mem {n k:ℕ} (hk:k∈Icc 1 n):(0:ℝ)<k:=by
  have:=(mem_Icc.mp hk).1
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
lemma σ_succ (j:ℕ):σ x (j+1)=σ x j+((j:ℝ)+1)^x:=by
  unfold σ;rw [sum_Icc_succ_top (by omega)];push_cast;ring
lemma σ_pos (j:ℕ) (hj:1<=j):0<σ x j:=by
  unfold σ
  apply Finset.sum_pos
  ·intro k hk;exact Real.rpow_pos_of_pos (cast_pos_of_mem hk) x
  ·exact ⟨1,mem_Icc.mpr ⟨le_refl 1,hj⟩⟩
lemma σ_nonneg (j:ℕ):0<=σ x j:=by
  unfold σ
  exact sum_nonneg (fun k hk=>(Real.rpow_pos_of_pos (cast_pos_of_mem hk) x).le)
lemma log_split (j k:ℕ) (hj:1<=j) (hk:k∈Icc 1 j):
    Real.log (((j+1:ℕ):ℝ)/k)=Real.log (((j:ℝ)+1)/j)+Real.log ((j:ℝ)/k):=by
  have hk0:=cast_pos_of_mem hk
  have hj0:(0:ℝ)<j:=by exact_mod_cast hj
  rw [ <-Real.log_mul (by positivity) (by positivity)]
  congr 1;push_cast;field_simp
lemma τ_succ (j:ℕ) (hj:1<=j):
    τ x (j+1)=Real.log (((j:ℝ)+1)/j)*σ x j+τ x j:=by
  unfold τ σ
  rw [sum_Icc_succ_top (by omega)]
  have htop:Real.log (((j+1:ℕ):ℝ)/((j+1:ℕ):ℝ))=0:=by
    rw [div_self (by positivity),Real.log_one]
  rw [htop,mul_zero,add_zero,mul_sum,<-sum_add_distrib]
  apply sum_congr rfl;intro k hk
  rw [log_split j k hj hk];ring
lemma ρ_succ (j:ℕ) (hj:1<=j):
    ρ x (j+1)=Real.log (((j:ℝ)+1)/j)^2*σ x j
      +2*Real.log (((j:ℝ)+1)/j)*τ x j+ρ x j:=by
  unfold ρ τ σ
  rw [sum_Icc_succ_top (by omega)]
  have htop:Real.log (((j+1:ℕ):ℝ)/((j+1:ℕ):ℝ))=0:=by
    rw [div_self (by positivity),Real.log_one]
  rw [htop]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  rw [mul_sum,mul_sum,<-sum_add_distrib,<-sum_add_distrib]
  apply sum_congr rfl;intro k hk
  rw [log_split j k hj hk];ring
lemma C_step (n:ℕ) (hn:2<=n) (hC:0<=G x n)
    (hD:σ x (n+1)*τ x n^2<=σ x (n-1)*τ x (n+1)^2):0<=G x (n+1):=by
  have hn1:1<=n:=by omega
  have hτ:=τ_succ x n hn1
  have hρ:=ρ_succ x n hn1
  have hs1:0<σ x (n-1):=σ_pos x (n-1) (by omega)
  have hs:0<σ x n:=σ_pos x n hn1
  have hsN:0<σ x (n+1):=σ_pos x (n+1) (by omega)
  unfold G at hC ⊢
  simp only [Nat.add_sub_cancel] at ⊢
  set b:=Real.log (((n:ℝ)+1)/n)
  have key:σ x (n-1)*((σ x (n+1)+σ x n)*τ x (n+1)^2
      -σ x n*σ x (n+1)*ρ x (n+1))=
      σ x n*(σ x (n-1)*τ x (n+1)^2-σ x (n+1)*τ x n^2)
      +σ x (n+1)*((σ x n+σ x (n-1))*τ x n^2-σ x (n-1)*σ x n*ρ x n):=by
    rw [hρ,hτ];ring
  have h1:0<=σ x n*(σ x (n-1)*τ x (n+1)^2-σ x (n+1)*τ x n^2):=
    mul_nonneg hs.le (by linarith)
  have h2:0<=σ x (n+1)*((σ x n+σ x (n-1))*τ x n^2-σ x (n-1)*σ x n*ρ x n):=
    mul_nonneg hsN.le hC
  have h3:0<=σ x (n-1)*((σ x (n+1)+σ x n)*τ x (n+1)^2
      -σ x n*σ x (n+1)*ρ x (n+1)):=by rw [key];linarith
  by_contra hneg
  push_neg at hneg
  have:=mul_neg_of_pos_of_neg hs1 hneg
  linarith
def Econd (j:ℕ):Prop:=
  Real.log (((j:ℝ)+1)/j)*σ x j*(1-Real.sqrt (σ x j/σ x (j+2)))<=
    Real.log ((((j+1:ℕ):ℝ)+1)/((j+1:ℕ):ℝ))*Real.sqrt (σ x j/σ x (j+2))*
      σ x (j+1)*(1-Real.sqrt (σ x (j-1)/σ x (j+1)))
lemma σ_mono_two (j:ℕ):σ x j<=σ x (j+2):=by
  have e1:σ x (j+2)=σ x (j+1)+(((j+1:ℕ):ℝ)+1)^x:=σ_succ x (j+1)
  have e2:σ x (j+1)=σ x j+((j:ℝ)+1)^x:=σ_succ x j
  rw [e1,e2]
  have h1:0<=((j:ℝ)+1)^x:=Real.rpow_nonneg (by positivity) x
  have h2:0<=(((j+1:ℕ):ℝ)+1)^x:=Real.rpow_nonneg (by positivity) x
  linarith
lemma σ_lt_two (j:ℕ) (hj:1<=j):σ x (j-1)<σ x (j+1):=by
  obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [σ_succ,σ_succ]
  have h1:0<((i:ℝ)+1)^x:=Real.rpow_pos_of_pos (by positivity) x
  have h2:0<(((i+1:ℕ):ℝ)+1)^x:=Real.rpow_pos_of_pos (by positivity) x
  linarith
lemma τ_nonneg (j:ℕ):0<=τ x j:=by
  unfold τ
  apply sum_nonneg;intro k hk
  have hk0:=cast_pos_of_mem hk
  have hkj:(k:ℝ)<=j:=by exact_mod_cast (mem_Icc.mp hk).2
  exact mul_nonneg (Real.rpow_pos_of_pos hk0 x).le
    (Real.log_nonneg (by rw [le_div_iff₀ hk0];linarith))
lemma D_of_lin (j:ℕ) (h:τ x (j+1)<=Real.sqrt (σ x j/σ x (j+2))*τ x (j+2)):
    σ x (j+2)*τ x (j+1)^2<=σ x j*τ x (j+2)^2:=by
  have hsN:0<σ x (j+2):=σ_pos x (j+2) (by omega)
  have hs0:0<=σ x j:=σ_nonneg x j
  set c:=Real.sqrt (σ x j/σ x (j+2)) with hc
  have hc2:c^2=σ x j/σ x (j+2):=Real.sq_sqrt (div_nonneg hs0 hsN.le)
  have hsq:τ x (j+1)^2<=(c*τ x (j+2))^2:=pow_le_pow_left₀ (τ_nonneg x _) h 2
  have e:(c*τ x (j+2))^2=σ x j/σ x (j+2)*τ x (j+2)^2:=by rw [mul_pow,hc2]
  rw [e,div_mul_eq_mul_div,le_div_iff₀ hsN] at hsq
  linarith
lemma LD_step (j:ℕ) (hj:1<=j)
    (hLD:τ x j<=Real.sqrt (σ x (j-1)/σ x (j+1))*τ x (j+1)) (hE:Econd x j):
    τ x (j+1)<=Real.sqrt (σ x j/σ x (j+2))*τ x (j+2):=by
  unfold Econd at hE
  have hτ1:=τ_succ x j hj
  have hτ2:τ x (j+2)=Real.log ((((j+1:ℕ):ℝ)+1)/((j+1:ℕ):ℝ))*σ x (j+1)
      +τ x (j+1):=τ_succ x (j+1) (by omega)
  set cn:=Real.sqrt (σ x (j-1)/σ x (j+1)) with hcn
  set cN:=Real.sqrt (σ x j/σ x (j+2)) with hcN
  set bn:=Real.log (((j:ℝ)+1)/j)
  set bN:=Real.log ((((j+1:ℕ):ℝ)+1)/((j+1:ℕ):ℝ))
  have hs1:0<σ x (j+1):=σ_pos x (j+1) (by omega)
  have hsN:0<σ x (j+2):=σ_pos x (j+2) (by omega)
  have hcn1:cn<1:=by
    rw [hcn,Real.sqrt_lt' one_pos,one_pow,div_lt_one hs1]
    exact σ_lt_two x j hj
  have hcN1:cN<=1:=by
    rw [hcN]
    calc Real.sqrt (σ x j/σ x (j+2))<=Real.sqrt 1:=
          Real.sqrt_le_sqrt (by rw [div_le_one hsN];exact σ_mono_two x j)
      _=1:=Real.sqrt_one
  have hcN0:0<=cN:=Real.sqrt_nonneg _
  have h1:τ x (j+1)*(1-cn)<=bn*σ x j:=by nlinarith
  have h2:τ x (j+1)*(1-cn)*(1-cN)<=bn*σ x j*(1-cN):=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3:(1-cn)*(τ x (j+1)*(1-cN)-bN*cN*σ x (j+1))<=0:=by nlinarith
  have h4:τ x (j+1)*(1-cN)-bN*cN*σ x (j+1)<=0:=by
    by_contra h
    push_neg at h
    have:=mul_pos (by linarith:(0:ℝ)<1-cn) h
    linarith
  rw [hτ2]
  nlinarith
lemma τ_one:τ x 1=0:=by simp [τ]
lemma ρ_one:ρ x 1=0:=by simp [ρ]
lemma σ_one:σ x 1=1:=by simp [σ]
lemma G_two:0<=G x 2:=by
  have h1:τ x 2=Real.log ((((1:ℕ):ℝ)+1)/((1:ℕ):ℝ))*σ x 1+τ x 1:=
    τ_succ x 1 le_rfl
  have h2:ρ x 2=Real.log ((((1:ℕ):ℝ)+1)/((1:ℕ):ℝ))^2*σ x 1
      +2*Real.log ((((1:ℕ):ℝ)+1)/((1:ℕ):ℝ))*τ x 1+ρ x 1:=ρ_succ x 1 le_rfl
  have h3:σ x 2=σ x 1+(((1:ℕ):ℝ)+1)^x:=σ_succ x 1
  unfold G
  have e:(2:ℕ)-1=1:=rfl
  rw [e,h1,h2,h3,τ_one,ρ_one,σ_one]
  ring_nf
  positivity
theorem C_all (m0:ℕ) (hE:∀ j,1<=j->j+2<=m0->Econd x j)
    (hdir:∀ N,3<=N->m0<N->0<=G x N):∀ N,2<=N->0<=G x N:=by
  have claim:∀ j,1<=j->j+1<=max m0 2->
      τ x j<=Real.sqrt (σ x (j-1)/σ x (j+1))*τ x (j+1)∧0<=G x (j+1):=by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base=>
      intro _
      refine ⟨?_,G_two x⟩
      rw [τ_one]
      exact mul_nonneg (Real.sqrt_nonneg _) (τ_nonneg x _)
    | succ i hi ih=>
      intro hle
      have hm:i+2<=m0:=by
        rcases le_total m0 2 with h | h
        ·rw [max_eq_right h] at hle;omega
        ·rw [max_eq_left h] at hle;omega
      have ⟨hLD,hG⟩:=ih (by omega)
      have hLD':=LD_step x i hi hLD (hE i hi hm)
      refine ⟨by simp only [Nat.add_sub_cancel];exact hLD',?_⟩
      have hD:=D_of_lin x i hLD'
      exact C_step x (i+1) (by omega) hG (by simp only [Nat.add_sub_cancel];exact hD)
  intro N hN
  by_cases h:N<=max m0 2
  · obtain ⟨j,rfl⟩:∃ j,N=j+1:=⟨N-1,by omega⟩
    exact (claim j (by omega) h).2
  · push_neg at h
    exact hdir N (by omega) (lt_of_le_of_lt (le_max_left _ _) h)
end WCM107534I
namespace WCM107534A
open Finset WCM107534I WCM107534W
lemma G_eq_Fnf (n:ℕ) (hn:1<=n) (x:ℝ):
    G x (n+1)=Real.exp (x*Real.log ((n:ℝ)+1))^3*Fnf n x:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  set L:=Real.log ((n:ℝ)+1) with hL
  set c:=Real.exp (x*L) with hc
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hS
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hA
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hB
  have hterm:∀ k∈Icc 1 n,(k:ℝ)^x=c*Real.exp (x*(Real.log k-L)):=by
    intro k hk
    rw [Real.rpow_def_of_pos (WCM107534I.cast_pos_of_mem hk),hc,<-Real.exp_add]
    congr 1;ring
  have hlog:∀ k∈Icc 1 n,Real.log (((n+1:ℕ):ℝ)/k)=L-Real.log k:=by
    intro k hk
    rw [Real.log_div (by positivity) (WCM107534I.cast_pos_of_mem hk).ne',hL];push_cast;ring
  have htop:Real.log (((n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))=0:=by
    rw [div_self (by positivity),Real.log_one]
  have hσn:σ x n=c*S:=by
    unfold σ;rw [hS,mul_sum];exact sum_congr rfl hterm
  have hcN:((n:ℝ)+1)^x=c:=by
    rw [Real.rpow_def_of_pos hN,hc,hL];ring_nf
  have hσN:σ x (n+1)=c*S+c:=by rw [σ_succ,hσn,hcN]
  have hτN:τ x (n+1)=c*A:=by
    unfold τ;rw [sum_Icc_succ_top (by omega),htop,mul_zero,add_zero,hA,mul_sum]
    apply sum_congr rfl;intro k hk;rw [hterm k hk,hlog k hk];ring
  have hρN:ρ x (n+1)=c*B:=by
    unfold ρ;rw [sum_Icc_succ_top (by omega),htop]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    rw [hB,mul_sum]
    apply sum_congr rfl;intro k hk;rw [hterm k hk,hlog k hk];ring
  have hFe:Fnf n x=(1+2*S)*A^2-S*(1+S)*B:=by
    unfold Fnf;rw [hS,hA,hB]
  unfold G
  simp only [Nat.add_sub_cancel]
  rw [hσn,hσN,hτN,hρN,hFe]
  ring
theorem C_all' (x:ℝ) (m0:ℕ)
    (hE:∀ j,1<=j->j+2<=m0->
      (Econd x j∨σ x (j+2)*τ x (j+1)^2<=σ x j*τ x (j+2)^2))
    (hdir:∀ N,3<=N->m0<N->0<=G x N):∀ N,2<=N->0<=G x N:=by
  have claim:∀ j,1<=j->j+1<=max m0 2->
      τ x j<=Real.sqrt (σ x (j-1)/σ x (j+1))*τ x (j+1)∧0<=G x (j+1):=by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base=>
      intro _
      refine ⟨?_,G_two x⟩
      rw [τ_one]
      exact mul_nonneg (Real.sqrt_nonneg _) (τ_nonneg x _)
    | succ i hi ih=>
      intro hle
      have hm:i+2<=m0:=by
        rcases le_total m0 2 with h | h
        ·rw [max_eq_right h] at hle;omega
        ·rw [max_eq_left h] at hle;omega
      have ⟨hLD,hG⟩:=ih (by omega)
      have hLD':τ x (i+1)<=Real.sqrt (σ x i/σ x (i+2))*τ x (i+2):=by
        rcases hE i hi hm with hEc | hDs
        ·exact LD_step x i hi hLD hEc
        · have hsN:0<σ x (i+2):=σ_pos x (i+2) (by omega)
          have hs0:0<=σ x i:=σ_nonneg x i
          have h1:τ x (i+1)^2<=σ x i/σ x (i+2)*τ x (i+2)^2:=by
            rw [div_mul_eq_mul_div,le_div_iff₀ hsN];linarith
          have h2:=Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (τ_nonneg x _),Real.sqrt_mul (div_nonneg hs0 hsN.le),
            Real.sqrt_sq (τ_nonneg x _)] at h2
      refine ⟨by simp only [Nat.add_sub_cancel];exact hLD',?_⟩
      have hD:=D_of_lin x i hLD'
      exact C_step x (i+1) (by omega) hG (by simp only [Nat.add_sub_cancel];exact hD)
  intro N hN
  by_cases h:N<=max m0 2
  · obtain ⟨j,rfl⟩:∃ j,N=j+1:=⟨N-1,by omega⟩
    exact (claim j (by omega) h).2
  · push_neg at h
    exact hdir N (by omega) (lt_of_le_of_lt (le_max_left _ _) h)
end WCM107534A
namespace WCM107534D3
lemma log32_bounds:(0.4054:ℝ)<Real.log (3/2)∧Real.log (3/2)<0.4055:=by
  have h:=Real.abs_log_sub_add_sum_range_le (x:=1/3) (by rw [abs_of_pos (by norm_num)];norm_num) 9
  have e:Real.log (1-1/3)=-Real.log (3/2):=by
    rw [show (1:ℝ)-1/3=(3/2)⁻¹ by norm_num,Real.log_inv]
  rw [e] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  rw [abs_of_pos (show (0:ℝ)<1/3 by norm_num),abs_le] at h
  obtain ⟨h1,h2⟩:=h
  norm_num at h1 h2
  constructor<;>linarith
lemma pow32_le (x:ℝ):
    ((3:ℝ)/2)^x<=9/4*(Real.logb 2 (3/2)*(2^x/4)+(1-Real.logb 2 (3/2))):=by
  set θ:=Real.logb 2 (3/2) with hθ
  have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hl32:0<Real.log (3/2):=Real.log_pos (by norm_num)
  have hlt:Real.log (3/2)<Real.log 2:=Real.log_lt_log (by norm_num) (by norm_num)
  have hθ0:0<=θ:=by rw [hθ,Real.logb];positivity
  have hθ1:θ<=1:=by
    rw [hθ,Real.logb,div_le_one hl2];exact hlt.le
  have h2θ:(2:ℝ)^θ=3/2:=Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h4θ:(4:ℝ)^θ=9/4:=by
    rw [show (4:ℝ)=2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),h2θ];norm_num
  have hu:0<(2:ℝ)^x:=Real.rpow_pos_of_pos (by norm_num) x
  have hv:((3:ℝ)/2)^x=((2:ℝ)^x)^θ:=by
    rw [ <-h2θ,<-Real.rpow_mul (by norm_num),<-Real.rpow_mul (by norm_num),mul_comm]
  have amgm:=Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith:0<=1-θ)
    (by positivity:0<=(2:ℝ)^x/4) zero_le_one (by ring)
  rw [Real.one_rpow,mul_one,Real.div_rpow hu.le (by norm_num),h4θ,<-hv] at amgm
  have:((3:ℝ)/2)^x=9/4*(((3:ℝ)/2)^x/(9/4)):=by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
theorem D3_explicit (x:ℝ):
    (1+(2:ℝ)^x+(3:ℝ)^x)*Real.log 2^2<=
      (Real.log (3/2)*(1+(2:ℝ)^x)+Real.log 2)^2:=by
  obtain ⟨b1,b2⟩:=log32_bounds
  have c1:=Real.log_two_gt_d9
  have c2:=Real.log_two_lt_d9
  set l2:=Real.log 2
  set l32:=Real.log (3/2)
  set u:=(2:ℝ)^x with hu_def
  have hu:0<u:=Real.rpow_pos_of_pos (by norm_num) x
  have hw:(3:ℝ)^x=u*((3:ℝ)/2)^x:=by
    rw [hu_def,<-Real.mul_rpow (by norm_num) (by norm_num)];norm_num
  have hv:=pow32_le x
  rw [ <-hu_def] at hv
  have hθ:Real.logb 2 (3/2)=l32/l2:=rfl
  rw [hθ] at hv
  have hl2:0<l2:=by linarith
  have key:l2^2*(u*((3:ℝ)/2)^x)<=u*(9/4)*(l2*l32*u/4+l2^2-l2*l32):=by
    have h1:l2^2*((3:ℝ)/2)^x<=l2^2*(9/4*(l32/l2*(u/4)+(1-l32/l2))):=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have e:l2^2*(9/4*(l32/l2*(u/4)+(1-l32/l2)))
        =9/4*(l2*l32*u/4+l2^2-l2*l32):=by field_simp;ring
    rw [e] at h1
    nlinarith
  rw [hw]
  have ha:(0.006:ℝ)<=l32^2-9/16*l2*l32:=by nlinarith
  have hb:(-0.04:ℝ)<=17/4*l2*l32+2*l32^2-13/4*l2^2:=by nlinarith
  have hc:(0.72:ℝ)<=2*l2*l32+l32^2:=by nlinarith
  have hq:0<=(l32^2-9/16*l2*l32)*u^2
      +(17/4*l2*l32+2*l32^2-13/4*l2^2)*u+(2*l2*l32+l32^2):=by
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg u),mul_le_mul_of_nonneg_right hb hu.le,
      sq_nonneg (u-10/3)]
  nlinarith [key,hq]
end WCM107534D3
namespace WCM107534D4
noncomputable def Phi (u w lb lc:ℝ):ℝ:=
  (1+u)*((lb-lc)*(1+u+w)+(lb+lc+u*lc))^2-(1+u+w+u^2)*(lb+lc+u*lc)^2
noncomputable def PhiW (u w lb lc:ℝ):ℝ:=
  2*(lb-lc)*(1+u)*((lb-lc)*(1+u+w)+(lb+lc+u*lc))-(lb+lc+u*lc)^2
set_option maxHeartbeats 16000000 in
lemma d4_neg (u t r:ℝ) (hu0:0<=u) (hu1:u<=1) (ht0:0<=t) (ht1:t<=1) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u^2+t*(u-u^2)) 1 r):=by
  refine bc3 9 (u) (1-u) 5 (t) (1-t) 2 (r-731/1250) (5851/10000-r) 2 [[[148840896,297586704,148745799],[297681792,595173408,297491598],[148840896,297586704,148745799]],[[1107687168,2214673632,1106986392],[2130295232,4258973968,2128678583],[1022608064,2044300336,1021692191]],[[2886544192,5770761008,2884216573],[5581612864,11157615536,5576002141],[2712307776,5421307824,2708999769]],[[3446123008,6888041792,3441918352],[6847851392,13685883808,6838031498],[3436206592,6866748608,3430541548]],[[1951038528,3898168272,1947129357],[3998557056,7988576544,3990018714],[2047518528,4090408272,2042889357]],[[449852544,898253856,448401186],[899705088,1796507712,896802372],[449852544,898253856,448401186]]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb3,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct0 (u r:ℝ) (hu0:1<=u) (hu1:u<=2) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^0*(1+u/1)/2) 1 r):=by
  refine bc2 36 (u-1) (2-u) 5 (r-731/1250) (5851/10000-r) 2 [[1799410176,3593015424,1793604744],[9996987648,19953001152,9956010012],[21729675136,43344066464,21614381734],[23222696512,46283920688,23061211153],[12346065536,24579636064,12233561834],[2672705792,5314249408,2641541348]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw0 (u r:ℝ) (hu0:1<=u) (hu1:u<=2) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^0*(1+u/1)/2) 1 r):=by
  refine bc2 9 (u-1) (2-u) 3 (r-731/1250) (5851/10000-r) 2 [[96480000,192240000,95760000],[588796416,1174733184,585936804],[1023189248,2042599552,1019410412],[548111936,1094559664,546447809]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct1 (u r:ℝ) (hu0:2<=u) (hu1:u<=4) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^1*(1+u/2)/2) 1 r):=by
  refine bc2 1152 (u-2) (4-u) 5 (r-731/1250) (5851/10000-r) 2 [[2672705792,5314249408,2641541348],[14302231936,28365349664,14063100934],[29214746176,57700309424,28485514369],[29429834432,57755914768,28326010883],[16371547008,31914597792,15543003102],[4837236480,9428051520,4590802620]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw1 (u r:ℝ) (hu0:2<=u) (hu1:u<=4) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^1*(1+u/2)/2) 1 r):=by
  refine bc2 72 (u-2) (4-u) 3 (r-731/1250) (5851/10000-r) 2 [[548111936,1094559664,546447809],[2834911616,5662477984,2827566854],[4686306816,9361862784,4675556904],[2502941760,5000664240,2497723065]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct2 (u r:ℝ) (hu0:4<=u) (hu1:u<=8) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^2*(1+u/4)/2) 1 r):=by
  refine bc2 36864 (u-4) (8-u) 5 (r-731/1250) (5851/10000-r) 2 [[4837236480,9428051520,4590802620],[24797802624,47587591776,22789694706],[51970778048,97446860752,45475804487],[74235549376,138060126224,63824186419],[87104743552,165949847648,78844851538],[50464875776,98339909824,47874978644]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw2 (u r:ℝ) (hu0:4<=u) (hu1:u<=8) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^2*(1+u/4)/2) 1 r):=by
  refine bc2 576 (u-4) (8-u) 3 (r-731/1250) (5851/10000-r) 2 [[2502941760,5000664240,2497723065],[12895275648,25765453152,12870180762],[21700763264,43361655136,21660897866],[11929037120,23837184880,11908151405]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct3 (u r:ℝ) (hu0:8<=u) (hu1:u<=16) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^3*(1+u/8)/2) 1 r):=by
  refine bc2 1179648 (u-8) (16-u) 5 (r-731/1250) (5851/10000-r) 2 [[50464875776,98339909824,47874978644],[368040981376,714129624224,346088251294],[1180112606656,2286409476944,1106295884239],[2207765088704,4292614063696,2084848040351],[2419844409216,4738504980384,2318660566254],[1175154276096,2317442301504,1142288357724]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw3 (u r:ℝ) (hu0:8<=u) (hu1:u<=16) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^3*(1+u/8)/2) 1 r):=by
  refine bc2 4608 (u-8) (16-u) 3 (r-731/1250) (5851/10000-r) 2 [[11929037120,23837184880,11908151405],[62563440128,125020636672,62457216632],[107825627904,215473154496,107647563276],[60914871360,121731614640,60816765465]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct4 (u r:ℝ) (hu0:16<=u) (hu1:u<=32) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^4*(1+u/16)/2) 1 r):=by
  refine bc2 37748736 (u-16) (32-u) 5 (r-731/1250) (5851/10000-r) 2 [[1175154276096,2317442301504,1142288357724],[9498222269568,18711117371232,9212898898242],[32194057823936,63405645147664,31211604507059],[58880900715712,116087000121488,57206138012203],[59138136409216,116865493100384,57727399818754],[25937917705472,51407232257728,25469333737268]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw4 (u r:ℝ) (hu0:16<=u) (hu1:u<=32) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^4*(1+u/16)/2) 1 r):=by
  refine bc2 36864 (u-16) (32-u) 3 (r-731/1250) (5851/10000-r) 2 [[60914871360,121731614640,60816765465],[324669837696,648824159904,324154444374],[569862213248,1138832275552,568970285162],[328449125696,656391201904,327942210749]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct5 (u r:ℝ) (hu0:32<=u) (hu1:u<=64) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^5*(1+u/32)/2) 1 r):=by
  refine bc2 1207959552 (u-32) (64-u) 5 (r-731/1250) (5851/10000-r) 2 [[25937917705472,51407232257728,25469333737268],[217583734400896,431042122956704,213458568280174],[753692427760576,1492979191235024,739287443891719],[1373063522028992,2721221109456208,1348158891279023],[1335599193537408,2649919670047392,1314321743280702],[557156741840640,1107144706743360,549988464705660]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw5 (u r:ℝ) (hu0:32<=u) (hu1:u<=64) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^5*(1+u/32)/2) 1 r):=by
  refine bc2 294912 (u-32) (64-u) 3 (r-731/1250) (5851/10000-r) 2 [[328449125696,656391201904,327942210749],[1770237579776,3537762605824,1767525767144],[3145535053056,6286287860544,3140754158964],[1837797871680,3672825286320,1835028229545]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct6 (u r:ℝ) (hu0:64<=u) (hu1:u<=128) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^6*(1+u/64)/2) 1 r):=by
  refine bc2 38654705664 (u-64) (128-u) 5 (r-731/1250) (5851/10000-r) 2 [[557156741840640,1107144706743360,549988464705660],[4792982974898304,9522338171904096,4729359764464626],[16880739728831168,33537421907279632,16656698965319267],[30810037300194496,61229342062953104,30419335846786699],[29474160287350912,58611493918856288,29137362699595378],[11895376749737216,23676213519112384,11780847778762004]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw6 (u r:ℝ) (hu0:64<=u) (hu1:u<=128) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^6*(1+u/64)/2) 1 r):=by
  refine bc2 2359296 (u-64) (128-u) 3 (r-731/1250) (5851/10000-r) 2 [[1837797871680,3672825286320,1835028229545],[9976819091328,19938662045472,9961847443182],[17870094729344,35713491737056,17843405190386],[10535381145920,21055107956080,10519731738605]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_oct7 (u r:ℝ) (hu0:128<=u) (hu1:u<=256) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(Phi u (u*(3/2:ℝ)^7*(1+u/128)/2) 1 r):=by
  refine bc2 1236950581248 (u-128) (256-u) 5 (r-731/1250) (5851/10000-r) 2 [[11895376749737216,23676213519112384,11780847778762004],[104121744960605056,207221867549008544,103100222407353214],[370768805293491136,737921427761280464,367152985449836359],[677202131328234944,1348063219249861456,670861750879704911],[639848377495383936,1274198056733237664,634350288740993934],[251742808052303616,501603609194385984,249861027369608604]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_octw7 (u r:ℝ) (hu0:128<=u) (hu1:u<=256) (hr0:731/1250<=r) (hr1:r<=5851/10000):
    0<=(PhiW u (u*(3/2:ℝ)^7*(1+u/128)/2) 1 r):=by
  refine bc2 18874368 (u-128) (256-u) 3 (r-731/1250) (5851/10000-r) 2 [[10535381145920,21055107956080,10519731738605],[57457058275328,114828965721472,57371934590432],[103449267542784,206745688967616,103296470877996],[61353436230720,122616549071280,61263142597305]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_tail (r s:ℝ) (hr0:731/1250<=r) (hr1:r<=5851/10000) (hray:16<=s):
    0<=(Phi (s^2) (6561/4096*s^3) 1 r):=by
  refine bc2 150994944 (s-16) 1 8 (r-731/1250) (5851/10000-r) 2 [[1055885866785009265803264,2103878024458449910235136,1047993106540458846191616],[508229790182460100706304,1012565379823491241476096,504336068375208841445376],[106801731629613785808896,212762762848165590728704,105961136871210318823424],[12795409071798118776832,25487082299371612602368,12691686549114162884608],[955627580627815481344,1903253244814341165056,947626713828648507136],[45545456652683745280,90695791076497502720,45150387347117012320],[1352267057091763264,2692337596467385136,1340072206919517241],[22857649812545536,45500128708696064,22642508916755584],[168321145363520,334981231858480,166660322920505]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxHeartbeats 16000000 in
lemma d4_tailw (r s:ℝ) (hr0:731/1250<=r) (hr1:r<=5851/10000) (hray:16<=s):
    0<=(PhiW (s^2) (6561/4096*s^3) 1 r):=by
  refine bc2 18432 (s-16) 1 5 (r-731/1250) (5851/10000-r) 2 [[125651837400514560,251118692497981440,125466916039280640],[38792368318365696,77527841637371904,38735492410362624],[4792011819437056,9577021222156544,4785011795852464],[296065528722496,591700004685104,295634626007449],[9148487062528,18283703574272,9135221217232],[113105761344,226048075056,112942372761]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Phi,PhiW,bb2,bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
end WCM107534D4
namespace WCM107534D4
lemma phi_mono (u w w0 lb lc:ℝ) (hu:0<=u) (hw:w0<=w) (h0:0<=Phi u w0 lb lc)
    (h1:0<=PhiW u w0 lb lc):0<=Phi u w lb lc:=by
  have e:Phi u w lb lc=Phi u w0 lb lc+PhiW u w0 lb lc*(w-w0)
      +(lb-lc)^2*(1+u)*(w-w0)^2:=by
    unfold Phi PhiW;ring
  rw [e]
  have h2:0<=PhiW u w0 lb lc*(w-w0):=mul_nonneg h1 (by linarith)
  have h3:0<=(lb-lc)^2*(1+u)*(w-w0)^2:=by positivity
  linarith
lemma theta_facts:0<=Real.logb 2 (3/2)∧Real.logb 2 (3/2)<=1∧
    (2:ℝ)^Real.logb 2 (3/2)=3/2:=by
  have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlt:Real.log (3/2)<Real.log 2:=Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_,?_,Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)⟩
  ·rw [Real.logb];exact div_nonneg (Real.log_pos (by norm_num)).le hl2.le
  ·rw [Real.logb,div_le_one hl2];exact hlt.le
lemma chord (x:ℝ) (k:ℕ) (h1:(2:ℝ)^k<=(2:ℝ)^x) (h2:(2:ℝ)^x<=(2:ℝ)^(k+1)):
    (2:ℝ)^x*(3/2:ℝ)^k*(1+(2:ℝ)^x/2^k)/2<=(3:ℝ)^x:=by
  obtain ⟨hθ0,hθ1,h2θ⟩:=theta_facts
  set θ:=Real.logb 2 (3/2)
  set u:=(2:ℝ)^x with hu_def
  have hu:0<u:=Real.rpow_pos_of_pos (by norm_num) x
  have hv:((3:ℝ)/2)^x=u^θ:=by
    rw [hu_def,<-h2θ,<-Real.rpow_mul (by norm_num),<-Real.rpow_mul (by norm_num),mul_comm]
  have hw:(3:ℝ)^x=u*((3:ℝ)/2)^x:=by
    rw [hu_def,<-Real.mul_rpow (by norm_num) (by norm_num)];norm_num
  have hpow:∀ j:ℕ,((2:ℝ)^j)^θ=(3/2:ℝ)^j:=by
    intro j
    rw [ <-Real.rpow_natCast (2:ℝ) j,<-Real.rpow_mul (by norm_num),mul_comm,
      Real.rpow_mul (by norm_num),h2θ,Real.rpow_natCast]
  have ha:(0:ℝ)<2^k:=by positivity
  have hb:(2:ℝ)^(k+1)=2*2^k:=by ring
  rw [hb] at h2
  have hl0:(0:ℝ)<=(2*2^k-u)/2^k:=div_nonneg (by linarith) ha.le
  have hm0:(0:ℝ)<=(u-2^k)/2^k:=div_nonneg (by linarith) ha.le
  have hsum:(2*2^k-u)/2^k+(u-2^k)/2^k=(1:ℝ):=by field_simp;ring
  have hconc:=(Real.concaveOn_rpow hθ0 hθ1).2 (Set.mem_Ici.mpr ha.le)
    (Set.mem_Ici.mpr (by positivity:(0:ℝ)<=2*2^k)) hl0 hm0 hsum
  simp only [smul_eq_mul] at hconc
  have hcomb:(2*2^k-u)/2^k*(2:ℝ)^k+(u-2^k)/2^k*(2*2^k)=u:=by
    field_simp;ring
  have hp2:((2:ℝ)*2^k)^θ=(3/2:ℝ)^(k+1):=by rw [ <-hb,hpow]
  rw [hcomb,hpow,hp2] at hconc
  rw [hw,hv]
  have e:(2*2^k-u)/2^k*(3/2:ℝ)^k+(u-2^k)/2^k*(3/2:ℝ)^(k+1)
      =(3/2:ℝ)^k*(1+u/2^k)/2:=by
    rw [pow_succ];field_simp;ring
  rw [e] at hconc
  have h3:u*((3/2:ℝ)^k*(1+u/2^k)/2)<=u*u^θ:=
    mul_le_mul_of_nonneg_left hconc hu.le
  linarith
lemma two_pow_bounds (x:ℝ) (k:ℕ) (hk0:(k:ℝ)<=x) (hk1:x<=(k:ℝ)+1):
    (2:ℝ)^k<=(2:ℝ)^x∧(2:ℝ)^x<=(2:ℝ)^(k+1):=by
  constructor
  ·rw [ <-Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk0
  · rw [ <-Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)
lemma oct0 (x r:ℝ) (h0:(0:ℝ)<=x) (h1:x<=0+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 0 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 0 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^0*(1+(2:ℝ)^x/1)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct0 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw0 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct1 (x r:ℝ) (h0:(1:ℝ)<=x) (h1:x<=1+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 1 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 1 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^1*(1+(2:ℝ)^x/2)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct1 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw1 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct2 (x r:ℝ) (h0:(2:ℝ)<=x) (h1:x<=2+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 2 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 2 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^2*(1+(2:ℝ)^x/4)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct2 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw2 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct3 (x r:ℝ) (h0:(3:ℝ)<=x) (h1:x<=3+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 3 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 3 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^3*(1+(2:ℝ)^x/8)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct3 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw3 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct4 (x r:ℝ) (h0:(4:ℝ)<=x) (h1:x<=4+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 4 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 4 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^4*(1+(2:ℝ)^x/16)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct4 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw4 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct5 (x r:ℝ) (h0:(5:ℝ)<=x) (h1:x<=5+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 5 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 5 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^5*(1+(2:ℝ)^x/32)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct5 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw5 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct6 (x r:ℝ) (h0:(6:ℝ)<=x) (h1:x<=6+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 6 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 6 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^6*(1+(2:ℝ)^x/64)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct6 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw6 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma oct7 (x r:ℝ) (h0:(7:ℝ)<=x) (h1:x<=7+1) (hr0:(5848/10000:ℝ)<=r)
    (hr1:r<=5851/10000):0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  obtain ⟨hb1,hb2⟩:=two_pow_bounds x 7 (by push_cast;linarith) (by push_cast;linarith)
  have hc:=chord x 7 hb1 hb2
  have hu:(0:ℝ)<=(2:ℝ)^x:=(Real.rpow_pos_of_pos (by norm_num) x).le
  norm_num at hb1 hb2 hc
  apply phi_mono _ _ ((2:ℝ)^x*(3/2:ℝ)^7*(1+(2:ℝ)^x/128)/2) 1 r hu
    (by norm_num;linarith)
    (d4_oct7 _ r (by linarith) (by linarith) (by linarith) (by linarith))
    (d4_octw7 _ r (by linarith) (by linarith) (by linarith) (by linarith))
lemma phi_hom (u w lb lc:ℝ) (hlb:lb≠0):Phi u w lb lc=lb^2*Phi u w 1 (lc/lb):=by
  unfold Phi;field_simp
theorem D4_ratio (x r:ℝ) (hr0:(5848/10000:ℝ)<=r) (hr1:r<=5851/10000):
    0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) 1 r:=by
  rcases le_or_gt x 0 with hx | hx
  · set u:=(2:ℝ)^x with hu_def
    set w:=(3:ℝ)^x with hw_def
    have hu:0<u:=Real.rpow_pos_of_pos (by norm_num) x
    have hu1:u<=1:=Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hx
    have hwu:w<=u:=Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) hx
    have h4:(4:ℝ)^x=u^2:=by
      rw [hu_def,sq,<-Real.mul_rpow (by norm_num) (by norm_num)];norm_num
    have huw:u^2<=w:=by
      rw [ <-h4];exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) hx
    by_cases hd:u-u^2=0
    · have hw':w=u^2+0*(u-u^2):=by
        have:u^2<=u:=by nlinarith
        nlinarith
      rw [hw']
      exact d4_neg u 0 r hu.le hu1 le_rfl zero_le_one (by linarith) (by linarith)
    · have hpos:0<u-u^2:=lt_of_le_of_ne (by nlinarith) (Ne.symm hd)
      have hw':w=u^2+(w-u^2)/(u-u^2)*(u-u^2):=by
        rw [div_mul_cancel₀ _ hpos.ne'];ring
      rw [hw']
      exact d4_neg u _ r hu.le hu1 (div_nonneg (by linarith) hpos.le)
        (by rw [div_le_one hpos];linarith) (by linarith) (by linarith)
  rcases lt_or_ge x 8 with h8 | h8
  · have hfl0:=Nat.floor_le hx.le
    have hfl1:=Nat.lt_floor_add_one x
    have hk7:⌊x⌋₊<=7:=by
      have:=(Nat.floor_lt hx.le).mpr (show x<((8:ℕ):ℝ) by exact_mod_cast h8)
      omega
    obtain ⟨k,hk⟩:∃ k,k=⌊x⌋₊:=⟨_,rfl⟩
    rw [ <-hk] at hfl0 hfl1 hk7
    interval_cases k
    ·exact oct0 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct1 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct2 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct3 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct4 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct5 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct6 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
    ·exact oct7 x r (by exact_mod_cast hfl0) (by push_cast at hfl1;linarith) hr0 hr1
  · set u:=(2:ℝ)^x with hu_def
    set w:=(3:ℝ)^x with hw_def
    set s:=(2:ℝ)^(x/2) with hs_def
    have hs0:0<s:=Real.rpow_pos_of_pos (by norm_num) _
    have hs2:s^2=u:=by
      rw [hs_def,hu_def,<-Real.rpow_natCast,<-Real.rpow_mul (by norm_num)]
      congr 1;push_cast;ring
    have hs16:16<=s:=by
      have:(2:ℝ)^((4:ℕ):ℝ)<=s:=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)
      norm_num at this;linarith
    have hs6:s^6=(8:ℝ)^x:=by
      rw [hs_def,<-Real.rpow_natCast,<-Real.rpow_mul (by norm_num),
        show (8:ℝ)=2^((3:ℕ):ℝ) by rw [Real.rpow_natCast];norm_num,
         <-Real.rpow_mul (by norm_num)]
      congr 1;push_cast;ring
    have hw2:w^2=(9/8:ℝ)^x*(8:ℝ)^x:=by
      rw [ <-Real.mul_rpow (by norm_num) (by norm_num),hw_def,sq,
         <-Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h98:(9/8:ℝ)^(8:ℕ)<=(9/8:ℝ)^x:=by
      rw [ <-Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)
    have h8p:0<(8:ℝ)^x:=Real.rpow_pos_of_pos (by norm_num) _
    have hwpos:0<=w:=(Real.rpow_pos_of_pos (by norm_num) x).le
    have hwl:6561/4096*s^3<=w:=by
      have hsq:(6561/4096*s^3)^2<=w^2:=by
        rw [hw2,show (6561/4096*s^3)^2=(9/8:ℝ)^(8:ℕ)*s^6 by ring,hs6]
        exact mul_le_mul_of_nonneg_right h98 h8p.le
      exact (pow_le_pow_iff_left₀ (by positivity) hwpos (by norm_num)).mp hsq
    rw [ <-hs2]
    exact phi_mono (s^2) w (6561/4096*s^3) 1 r (by positivity) hwl
      (d4_tail r s (by linarith) (by linarith) hs16) (d4_tailw r s (by linarith) (by linarith) hs16)
theorem D4_explicit (x:ℝ):
    0<=Phi ((2:ℝ)^x) ((3:ℝ)^x) (Real.log 2) (Real.log (3/2)):=by
  obtain ⟨b1,b2⟩:=WCM107534D3.log32_bounds
  have c1:=Real.log_two_gt_d9
  have c2:=Real.log_two_lt_d9
  have hlb:0<Real.log 2:=by linarith
  have hr0:(5848/10000:ℝ)<=Real.log (3/2)/Real.log 2:=by
    rw [le_div_iff₀ hlb];linarith
  have hr1:Real.log (3/2)/Real.log 2<=5851/10000:=by
    rw [div_le_iff₀ hlb];linarith
  rw [phi_hom _ _ _ _ hlb.ne']
  exact mul_nonneg (sq_nonneg _) (D4_ratio x _ hr0 hr1)
end WCM107534D4
namespace WCM107534Fin
open Finset WCM107534I
lemma D3_sum (x:ℝ):σ x 3*τ x 2^2<=σ x 1*τ x 3^2:=by
  have s2:σ x 2=σ x 1+(((1:ℕ):ℝ)+1)^x:=σ_succ x 1
  have s3:σ x 3=σ x 2+(((2:ℕ):ℝ)+1)^x:=σ_succ x 2
  have t2:τ x 2=Real.log ((((1:ℕ):ℝ)+1)/((1:ℕ):ℝ))*σ x 1+τ x 1:=
    τ_succ x 1 le_rfl
  have t3:τ x 3=Real.log ((((2:ℕ):ℝ)+1)/((2:ℕ):ℝ))*σ x 2+τ x 2:=
    τ_succ x 2 (by norm_num)
  rw [t3,t2,s3,s2,σ_one,τ_one]
  have h:=WCM107534D3.D3_explicit x
  norm_num
  nlinarith [h]
lemma log43:Real.log ((((3:ℕ):ℝ)+1)/((3:ℕ):ℝ))=Real.log 2-Real.log (3/2):=by
  rw [ <-Real.log_div (by norm_num) (by norm_num)];norm_num
lemma D4_sum (x:ℝ):σ x 4*τ x 3^2<=σ x 2*τ x 4^2:=by
  have s2:σ x 2=σ x 1+(((1:ℕ):ℝ)+1)^x:=σ_succ x 1
  have s3:σ x 3=σ x 2+(((2:ℕ):ℝ)+1)^x:=σ_succ x 2
  have s4:σ x 4=σ x 3+(((3:ℕ):ℝ)+1)^x:=σ_succ x 3
  have t2:τ x 2=Real.log ((((1:ℕ):ℝ)+1)/((1:ℕ):ℝ))*σ x 1+τ x 1:=
    τ_succ x 1 le_rfl
  have t3:τ x 3=Real.log ((((2:ℕ):ℝ)+1)/((2:ℕ):ℝ))*σ x 2+τ x 2:=
    τ_succ x 2 (by norm_num)
  have t4:τ x 4=Real.log ((((3:ℕ):ℝ)+1)/((3:ℕ):ℝ))*σ x 3+τ x 3:=
    τ_succ x 3 (by norm_num)
  have h4:(((3:ℕ):ℝ)+1)^x=((2:ℝ)^x)^2:=by
    rw [sq,<-Real.mul_rpow (by norm_num) (by norm_num)];norm_num
  rw [t4,log43,t3,t2,s4,h4,s3,s2,σ_one,τ_one]
  have h:=WCM107534D4.D4_explicit x
  unfold WCM107534D4.Phi at h
  norm_num
  nlinarith [h]
theorem fnf_02 (n:ℕ) (hn:2<=n) (x:ℝ) (hx0:0<=x) (hx2:x<=2):
    0<=WCM107534W.Fnf n x:=by
  have hG:∀ N,2<=N->0<=G x N:=by
    apply WCM107534A.C_all' x 4
    · intro j hj hj4
      right
      have hj2:j<=2:=by omega
      interval_cases j
      ·exact D3_sum x
      ·exact D4_sum x
    · intro N hN3 hN4
      obtain ⟨m,rfl⟩:∃ m,N=m+1:=⟨N-1,by omega⟩
      rw [WCM107534A.G_eq_Fnf m (by omega) x]
      apply mul_nonneg (by positivity)
      unfold WCM107534W.Fnf
      rcases le_total x 1 with h | h
      ·exact WCJ107534R3.strip01 m (by omega) x hx0 h
      ·exact WCJ107534R3.stripF12 m (by omega) x h hx2
  have h:=hG (n+1) (by omega)
  rw [WCM107534A.G_eq_Fnf n (by omega) x] at h
  have hc:0<Real.exp (x*Real.log ((n:ℝ)+1))^3:=by positivity
  by_contra hneg
  push_neg at hneg
  have:=mul_neg_of_pos_of_neg hc hneg
  linarith
end WCM107534Fin
namespace WCN107534E
open Finset WCM107534I
lemma E_core (bn bN a1 a2 S Su:ℝ) (hbn:0<=bn) (hbN:0<=bN) (ha1:0<a1) (ha2:0<a2)
    (hT:a1+a2<=S) (hS:S<=Su)
    (hU:bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)/Su))<=
      bN*(a1+a2)*(1+Real.sqrt ((1+Su)/(Su-a1)))):
    bn*(S-a1)*(1-Real.sqrt ((S-a1)/(1+S)))<=
      bN*Real.sqrt ((S-a1)/(1+S))*S*(1-Real.sqrt ((S-a1-a2)/S)):=by
  have hS0:0<S:=by linarith
  have hSu0:0<Su:=by linarith
  have hU0:0<S-a1:=by linarith
  have hUu0:0<Su-a1:=by linarith
  have hP:Real.sqrt ((S-a1-a2)/S)<=Real.sqrt (1-(a1+a2)/Su):=by
    apply Real.sqrt_le_sqrt
    have e:(S-a1-a2)/S=1-(a1+a2)/S:=by
      first | (field_simp;ring) | field_simp
    rw [e]
    have:(a1+a2)/Su<=(a1+a2)/S:=
      div_le_div_of_nonneg_left (by linarith) hS0 hS
    linarith
  have hQ:Real.sqrt ((1+Su)/(Su-a1))<=Real.sqrt ((1+S)/(S-a1)):=by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hUu0 hU0]
    nlinarith
  set c:=Real.sqrt ((S-a1)/(1+S)) with hc
  set d:=Real.sqrt ((S-a1-a2)/S) with hd
  set e:=Real.sqrt ((1+S)/(S-a1)) with he
  have hc0:0<c:=Real.sqrt_pos.mpr (by positivity)
  have hd0:0<=d:=Real.sqrt_nonneg _
  have hc2:c^2=(S-a1)/(1+S):=Real.sq_sqrt (by positivity)
  have hd2:d^2=(S-a1-a2)/S:=Real.sq_sqrt (div_nonneg (by linarith) hS0.le)
  have hce:c*e=1:=by
    rw [hc,he,<-Real.sqrt_mul (by positivity)]
    rw [show (S-a1)/(1+S)*((1+S)/(S-a1))=1 by field_simp]
    exact Real.sqrt_one
  have hU':bn*(1+a1)*(1+d)<=bN*(a1+a2)*(1+e):=by
    have h1:bn*(1+a1)*(1+d)<=bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)/Su)):=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2:bN*(a1+a2)*(1+Real.sqrt ((1+Su)/(Su-a1)))<=bN*(a1+a2)*(1+e):=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h1:bn*(1+a1)*(1+d)*c^2<=bN*(a1+a2)*(c^2+c):=by
    have:=mul_le_mul_of_nonneg_right hU' (sq_nonneg c)
    have e2:bN*(a1+a2)*(1+e)*c^2=bN*(a1+a2)*(c^2+c):=by
      have:e*c^2=c:=by rw [sq,<-mul_assoc,mul_comm e c,hce,one_mul]
      linear_combination bN*(a1+a2)*this
    linarith
  have iL:(S-a1)*(1-c^2)=c^2*(1+a1):=by
    rw [hc2];field_simp;ring
  have iR:S*(1-d^2)=a1+a2:=by
    rw [hd2];field_simp;ring
  have hpos:0<(1+c)*(1+d):=by positivity
  have key:bn*(S-a1)*(1-c)*((1+c)*(1+d))<=
      bN*c*S*(1-d)*((1+c)*(1+d)):=by
    have eL:bn*(S-a1)*(1-c)*((1+c)*(1+d))=bn*(1+a1)*(1+d)*c^2:=by
      have:(S-a1)*(1-c)*(1+c)=c^2*(1+a1):=by
        rw [ <-iL];ring
      linear_combination bn*(1+d)*this
    have eR:bN*c*S*(1-d)*((1+c)*(1+d))=bN*(a1+a2)*(c^2+c):=by
      have:S*(1-d)*(1+d)=a1+a2:=by rw [ <-iR];ring
      linear_combination bN*c*(1+c)*this
    rw [eL,eR];exact h1
  exact le_of_mul_le_mul_right key hpos
lemma econd_of_Sup (x:ℝ) (j:ℕ) (hj:1<=j) (Su:ℝ)
    (hS:σ x (j+1)<=Su*((j:ℝ)+2)^x)
    (hU :Real.log (((j:ℝ)+1)/j)*(1+((j:ℝ)+1)^x/((j:ℝ)+2)^x)*
        (1+Real.sqrt (1-(((j:ℝ)+1)^x/((j:ℝ)+2)^x+(j:ℝ)^x/((j:ℝ)+2)^x)/Su))<=
      Real.log (((j:ℝ)+2)/((j:ℝ)+1))*
        (((j:ℝ)+1)^x/((j:ℝ)+2)^x+(j:ℝ)^x/((j:ℝ)+2)^x)*
        (1+Real.sqrt ((1+Su)/(Su-((j:ℝ)+1)^x/((j:ℝ)+2)^x)))):
    Econd x j:=by
  unfold Econd
  have hj0:(0:ℝ)<j:=by exact_mod_cast hj
  set c0:=((j:ℝ)+2)^x with hc0
  have hc0p:0<c0:=Real.rpow_pos_of_pos (by positivity) x
  set a1:=((j:ℝ)+1)^x/c0 with ha1
  set a2:=(j:ℝ)^x/c0 with ha2
  have ha1p:0<a1:=div_pos (Real.rpow_pos_of_pos (by positivity) x) hc0p
  have ha2p:0<a2:=div_pos (Real.rpow_pos_of_pos hj0 x) hc0p
  set S:=σ x (j+1)/c0 with hSdef
  obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j-1,by omega⟩
  have e1:σ x (i+1+1)=σ x (i+1)+(((i+1:ℕ):ℝ)+1)^x:=σ_succ x (i+1)
  have e0:σ x (i+1)=σ x i+((i:ℝ)+1)^x:=σ_succ x i
  have e2:σ x (i+1+2)=σ x (i+1+1)+(((i+1+1:ℕ):ℝ)+1)^x:=σ_succ x (i+1+1)
  have cast1:(((i+1:ℕ):ℝ)+1)=((i+1:ℕ):ℝ)+1:=rfl
  have hj1:(((i+1:ℕ):ℝ)+1)=(i:ℝ)+1+1:=by push_cast;ring
  have hj2:(((i+1+1:ℕ):ℝ)+1)=((i+1:ℕ):ℝ)+2:=by push_cast;ring
  have hji:((i+1:ℕ):ℝ)=(i:ℝ)+1:=by push_cast;ring
  simp only [Nat.add_sub_cancel]
  have hσ0:0<=σ x i:=σ_nonneg x i
  have hS1:σ x (i+1+1)=c0*S:=by rw [hSdef];field_simp
  have hS0':σ x (i+1)=c0*(S-a1):=by
    have:c0*(S-a1)=σ x (i+1+1)-(((i+1:ℕ):ℝ)+1)^x:=by
      rw [hSdef,ha1];field_simp
    rw [this,e1];ring
  have hSm:σ x i=c0*(S-a1-a2):=by
    have:c0*(S-a1-a2)=c0*(S-a1)-((i+1:ℕ):ℝ)^x:=by
      rw [ha2];field_simp
    rw [this,<-hS0',e0,hji];ring
  have hS2:σ x (i+1+2)=c0*(1+S):=by
    rw [e2,hS1,hj2,<-hc0];ring
  have hT:a1+a2<=S:=by
    have h0:0<=c0*(S-a1-a2):=by rw [ <-hSm];exact hσ0
    have:=(mul_nonneg_iff_of_pos_left hc0p).mp h0
    linarith
  have hSle:S<=Su:=by
    rw [hSdef,div_le_iff₀ hc0p];exact hS
  have hcore:=E_core (Real.log ((((i+1:ℕ):ℝ)+1)/((i+1:ℕ):ℝ)))
    (Real.log ((((i+1+1:ℕ):ℝ)+1)/((i+1+1:ℕ):ℝ))) a1 a2 S Su
    (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)];linarith))
    (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)];linarith)) ha1p ha2p hT hSle
    (by
      have h1:(((i+1+1:ℕ):ℝ)+1)/((i+1+1:ℕ):ℝ)=
          (((i+1:ℕ):ℝ)+2)/(((i+1:ℕ):ℝ)+1):=by
        push_cast;ring_nf
      rw [h1];exact hU)
  have r1:σ x (i+1)/σ x (i+1+2)=(S-a1)/(1+S):=by
    rw [hS0',hS2];field_simp
  have r2:σ x i/σ x (i+1+1)=(S-a1-a2)/S:=by
    rw [hSm,hS1];field_simp
  rw [r1,r2,hS0',hS1]
  have hfin:=mul_le_mul_of_nonneg_left hcore hc0p.le
  calc _=c0*(Real.log ((((i+1:ℕ):ℝ)+1)/((i+1:ℕ):ℝ))*(S-a1)*
        (1-Real.sqrt ((S-a1)/(1+S)))):=by ring
    _<=_:=hfin
    _=_:=by ring
theorem G_all_of_E (x:ℝ) (hE:∀ j,3<=j->Econd x j):∀ N,2<=N->0<=G x N:=by
  have hED:∀ j,1<=j->
      (Econd x j∨σ x (j+2)*τ x (j+1)^2<=σ x j*τ x (j+2)^2):=by
    intro j hj
    rcases lt_or_ge j 3 with h | h
    · right
      interval_cases j
      ·exact WCM107534Fin.D3_sum x
      ·exact WCM107534Fin.D4_sum x
    ·left;exact hE j h
  have claim:∀ j,1<=j->
      τ x j<=Real.sqrt (σ x (j-1)/σ x (j+1))*τ x (j+1)∧0<=G x (j+1):=by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base=>
      refine ⟨?_,G_two x⟩
      rw [τ_one]
      exact mul_nonneg (Real.sqrt_nonneg _) (τ_nonneg x _)
    | succ i hi ih=>
      obtain ⟨hLD,hG⟩:=ih
      have hLD':τ x (i+1)<=Real.sqrt (σ x i/σ x (i+2))*τ x (i+2):=by
        rcases hED i hi with hEc | hDs
        ·exact LD_step x i hi hLD hEc
        · have hsN:0<σ x (i+2):=σ_pos x (i+2) (by omega)
          have hs0:0<=σ x i:=σ_nonneg x i
          have h1:τ x (i+1)^2<=σ x i/σ x (i+2)*τ x (i+2)^2:=by
            rw [div_mul_eq_mul_div,le_div_iff₀ hsN];linarith
          have h2:=Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (τ_nonneg x _),Real.sqrt_mul (div_nonneg hs0 hsN.le),
            Real.sqrt_sq (τ_nonneg x _)] at h2
      refine ⟨by simp only [Nat.add_sub_cancel];exact hLD',?_⟩
      have hD:=D_of_lin x i hLD'
      exact C_step x (i+1) (by omega) hG (by simp only [Nat.add_sub_cancel];exact hD)
  intro N hN
  obtain ⟨j,rfl⟩:∃ j,N=j+1:=⟨N-1,by omega⟩
  exact (claim j (by omega)).2
end WCN107534E
namespace WCN107534S
open Finset
lemma rpow_d (p t:ℝ) (ht:0<t):HasDerivAt (fun s:ℝ=>s^p) (p*t^(p-1)) t:=
  Real.hasDerivAt_rpow_const (Or.inl ht.ne')
lemma S_em2 (x:ℝ) (hx:3<=x) (n:ℕ):
    (∑ k∈Icc 1 n,(k:ℝ)^x)+((n:ℝ)+1)^x/2<=
      ((n:ℝ)+1)^(x+1)/(x+1)-1/(x+1)+1/2+
        (x*((n:ℝ)+1)^(x-1)-x)/12:=by
  have hx1:(0:ℝ)<x+1:=by linarith
  have key:=WCJ107534R3.em_sum_le (fun t=>t^x) (fun t=>x*t^(x-1))
    (fun t=>x*(x-1)*t^(x-1-1))
    (fun t=>x*(x-1)*(x-1-1)*t^(x-1-1-1))
    (fun t=>x*(x-1)*(x-1-1)*(x-1-1-1)*t^(x-1-1-1-1))
    (fun t=>t^(x+1)/(x+1))
    (fun t ht=>by
      have h:=(rpow_d (x+1) t (by linarith)).div_const (x+1)
      refine h.congr_deriv ?_
      rw [add_sub_cancel_right];field_simp)
    (fun t ht=>rpow_d x t (by linarith))
    (fun t ht=>by
      have h:=(rpow_d (x-1) t (by linarith)).const_mul x
      refine h.congr_deriv ?_
      ring)
    (fun t ht=>by
      have h:=(rpow_d (x-1-1) t (by linarith)).const_mul (x*(x-1))
      refine h.congr_deriv ?_
      ring)
    (fun t ht=>by
      have h:=(rpow_d (x-1-1-1) t (by linarith)).const_mul (x*(x-1)*(x-1-1))
      refine h.congr_deriv ?_
      ring)
    (fun _=>0) n
    (fun k hk t ht=>by
      have hk1:(1:ℝ)<=k:=by exact_mod_cast (mem_Icc.mp hk).1
      have ht0:0<t:=by linarith [ht.1]
      have h3:0<=x-1-1-1:=by linarith
      have:=Real.rpow_nonneg ht0.le (x-1-1-1-1)
      have h0:0<=x*(x-1)*(x-1-1)*(x-1-1-1):=by
        apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) h3<;>linarith
      exact mul_nonneg h0 this)
  simp only [Real.one_rpow,sum_const_zero,neg_zero,zero_div,mul_one] at key
  linarith
lemma S_em2_norm (x:ℝ) (hx:3<=x) (j:ℕ):
    WCM107534I.σ x (j+1)<=
      (((j:ℝ)+2)/(x+1)-1/2+x/(12*((j:ℝ)+2)))*((j:ℝ)+2)^x:=by
  have h:=S_em2 x hx (j+1)
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hc:((j+1:ℕ):ℝ)+1=(j:ℝ)+2:=by push_cast;ring
  rw [hc] at h
  have hσ:WCM107534I.σ x (j+1)=∑ k∈Icc 1 (j+1),(k:ℝ)^x:=rfl
  set c0:=((j:ℝ)+2)^x with hc0
  have hc0p:0<c0:=Real.rpow_pos_of_pos hN x
  have e1:((j:ℝ)+2)^(x+1)=((j:ℝ)+2)*c0:=by
    rw [Real.rpow_add hN,Real.rpow_one,mul_comm]
  have e2:((j:ℝ)+2)^(x-1)=c0/((j:ℝ)+2):=by
    rw [Real.rpow_sub hN,Real.rpow_one]
  rw [e1,e2] at h
  have hx1:(0:ℝ)<x+1:=by linarith
  have hneg:1/2-1/(x+1)-x/12<=0:=by
    rw [show 1/2-1/(x+1)-x/12=-((x-2)*(x-3))/(12*(x+1)) by
      field_simp;ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  have expand:(((j:ℝ)+2)/(x+1)-1/2+x/(12*((j:ℝ)+2)))*c0=
      ((j:ℝ)+2)*c0/(x+1)-c0/2+x*(c0/((j:ℝ)+2))/12:=by
    first | (field_simp;ring) | field_simp
  rw [hσ,expand]
  have:(x*(c0/((j:ℝ)+2))-x)/12=x*(c0/((j:ℝ)+2))/12-x/12:=by ring
  linarith
end WCN107534S
namespace WCN107534Chi
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma cert_chi1 (a g:ℝ) (ha0:0<=a) (ha1:a<=1/20) (hg0:0<=g) (hg1:g<=1):
    0<=-2*a^9*g^4/25-39*a^9*g^3/250-2*a^9*g^2/5+4*a^8*g^4/25+39*a^8*g^3/125+4*a^8*g^2/5-2*a^7*g^4/25-7*a^7*g^3/125-41*a^7*g^2/200+a^7*g/2-13*a^6*g^3/50-507*a^6*g^2/1000-13*a^6*g/10+2*a^5*g^4/25+79*a^5*g^3/250+64*a^5*g^2/125-59*a^5*g/100-4*a^4*g^4/25-19*a^4*g^3/125-61*a^4*g^2/125-a^4*g/5+2*a^4+2*a^3*g^4/25-13*a^3*g^3/125-107*a^3*g^2/1000-3*a^3*g/10+a^2*g^3/10-a^2*g^2/200+71*a^2*g/100-289*a^2/50+a*g^2/5-41*a*g/100-89*a/25+g^2/5-g/100+11/50:=by
  refine WCM107534D4.bc2 250 a (1/20-a) 9 g (1-g) 4 [[28160000000000,111360000000000,190720000000000,160000000000000,52480000000000],[230656000000000,908480000000000,1573184000000000,1343552000000000,448192000000000],[829638400000000,3251708800000000,5709134400000000,4981728000000000,1694664000000000],[1714540800000000,6678756800000000,11935252688000000,10692620512000000,3721585104000000],[2233416000000000,8630182240000000,15787286457600000,14618352089600000,5227839424000000],[1888552000000000,7217127176400000,13635185917680000,13174292750800000,4867700572720000],[1024816000000000,3852654303000000,7631052845906000,7804492336852000,3001302126746000],[336982400000000,1233075050650000,2634707687767500,2918765721859400,1180168623933900],[58228800000000,201963897900000,497135548541000,621508060372360,268114662516160],[3528000000000,10430213850000,36998958599400,56849502164721,26753912608101]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma cert_chi2 (v:ℝ) (hv0:0<=v) (hv1:v<=1/5):
    0<=230400*v^21-3522432*v^20+25461664*v^19-116546656*v^18+381381464*v^17-950664636*v^16+1862806738*v^15-2902670126*v^14+3614634860*v^13-3654822150*v^12+3146880375*v^11-2514024457*v^10+2003803618*v^9-1538485154*v^8+1008282846*v^7-504024814*v^6+175150316*v^5-36691436*v^4+2413560*v^3+825360*v^2-216960*v+16320:=by
  refine WCM107534D4.bc1 1 v (1/5-v) 21 [7781982421875000000,142730712890625000000,1236140441894531250000,6727076568603515625000,25817217227172851562500,74322048226318359375000,166625452821838378906250,298083116514868164062500,432418043514790039062500,514030272887453125000000,503831981571854150390625,408267266451630273437500,273334867083375439453125,150598923191146234375000,67761807112064591718750,24594488904817059812500,7068496610994015950000,1564638079992181915000,255621529359245687375,28743963253488098100,1954315297277681915,58710089370192840] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
end WCN107534Chi
namespace WCN107534Chi
open Finset WCM107534I
lemma sqrt_X_le (a1 z:ℝ) (ha:0<=a1) (hz0:0<=z) (hz1:z<=1/20):
    Real.sqrt (a1^2/(1-z))<=a1*(1+z/2+2/5*z^2):=by
  have h1z:0<1-z:=by linarith
  have hq:0<=1+z/2+2/5*z^2:=by positivity
  have hpoly:1<=(1+z/2+2/5*z^2)^2*(1-z):=by
    have e:(1+z/2+2/5*z^2)^2*(1-z)-1=
        z^2*(1/20-13/20*z-6/25*z^2-4/25*z^3):=by ring
    have hb:0<=1/20-13/20*z-6/25*z^2-4/25*z^3:=by
      nlinarith [mul_nonneg hz0 hz0,mul_nonneg (mul_nonneg hz0 hz0) hz0]
    nlinarith [mul_nonneg (sq_nonneg z) hb]
  calc Real.sqrt (a1^2/(1-z))<=Real.sqrt ((a1*(1+z/2+2/5*z^2))^2):=by
        apply Real.sqrt_le_sqrt
        rw [div_le_iff₀ h1z]
        have:=mul_le_mul_of_nonneg_left hpoly (sq_nonneg a1)
        nlinarith [this]
    _=a1*(1+z/2+2/5*z^2):=Real.sqrt_sq (mul_nonneg ha hq)
lemma sqrt_Y_ge (a1 n d:ℝ) (ha:0<a1) (hn:0<n) (hd:0<d):
    2*n/(a1*(n+d))<=Real.sqrt (n/(a1^2*d)):=by
  have hy:0<=2*n/(a1*(n+d)):=by positivity
  have h:(2*n/(a1*(n+d)))^2<=n/(a1^2*d):=by
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have:0<=(n-d)^2:=sq_nonneg _
    have ha2:0<a1^2:=by positivity
    have e:n*(a1*(n+d))^2-(2*n)^2*(a1^2*d)=a1^2*n*(n-d)^2:=by ring
    nlinarith [mul_nonneg (mul_nonneg ha2.le hn.le) this]
  calc 2*n/(a1*(n+d))=Real.sqrt ((2*n/(a1*(n+d)))^2):=(Real.sqrt_sq hy).symm
    _<=Real.sqrt (n/(a1^2*d)):=Real.sqrt_le_sqrt h
end WCN107534Chi
namespace WCN107534Chi
open Finset WCM107534I
set_option maxHeartbeats 2000000 in
lemma chi_hU (bn bN a1 a2:ℝ) (ha1:0<a1) (ha1':a1<=1/20) (ha2:0<a2) (ha2':a2<=a1^2)
    (hbn:0<=bn) (hbN:0<=bN)
    (hb:bn<=bN*(1+39/100*(1-a2/a1^2)+1/5*(1-a2/a1^2)^2)):
    bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)/(a1+a2+a1^3/(1-a1))))<=
      bN*(a1+a2)*(1+Real.sqrt ((1+(a1+a2+a1^3/(1-a1)))/
        (a1+a2+a1^3/(1-a1)-a1))):=by
  obtain ⟨g,hg⟩:∃ g,g=1-a2/a1^2:=⟨_,rfl⟩
  rw [ <-hg] at hb
  have ha1sq:0<a1^2:=by positivity
  have hg0:0<=g:=by rw [hg,sub_nonneg,div_le_one ha1sq];exact ha2'
  have hg1:g<=1:=by
    rw [hg]
    have:0<=a2/a1^2:=by positivity
    linarith
  have ha1ne:a1≠0:=ha1.ne'
  have ha2e:a2=a1^2*(1-g):=by
    rw [hg];first | (field_simp;ring) | field_simp
  have h1a:0<1-a1:=by linarith
  have h1a':(1-a1)≠0:=h1a.ne'
  obtain ⟨z,hz⟩:∃ z,z=g*a1*(1-a1):=⟨_,rfl⟩
  obtain ⟨n,hn⟩:∃ n,n=1-g*a1^2*(1-a1):=⟨_,rfl⟩
  obtain ⟨d,hd⟩:∃ d,d=1-g*(1-a1):=⟨_,rfl⟩
  have hz0:0<=z:=by rw [hz];exact mul_nonneg (mul_nonneg hg0 ha1.le) h1a.le
  have hza:z<=a1:=by
    rw [hz]
    have:g*(1-a1)<=1:=by nlinarith
    nlinarith
  have hz1:z<=1/20:=by linarith
  have hd0:0<d:=by rw [hd];nlinarith
  have hn0:0<n:=by rw [hn];nlinarith [mul_nonneg hg0 h1a.le,sq_nonneg a1]
  have hnd:0<n+d:=by linarith
  have hndne:n+d≠0:=hnd.ne'
  obtain ⟨S',hS'⟩:∃ S',S'=a1+a2+a1^3/(1-a1):=⟨_,rfl⟩
  rw [ <-hS']
  have hS'a':(S'-(a1+a2))*(1-a1)=a1^3:=by
    rw [hS'];first | (field_simp;ring) | field_simp
  have hS'1:S'*(1-a1)=a1*(1-z):=by
    have:S'*(1-a1)=(S'-(a1+a2))*(1-a1)+(a1+a2)*(1-a1):=by ring
    rw [this,hS'a',ha2e,hz];ring
  have hS'pos:0<S':=by
    have h0:0<S'*(1-a1):=by rw [hS'1];exact mul_pos ha1 (by linarith)
    exact (pos_iff_pos_of_mul_pos h0).mpr h1a
  have hn1:(1+S')*(1-a1)=n:=by
    rw [add_mul,one_mul,hS'1,hn,hz];ring
  have hSa1:(S'-a1)*(1-a1)=a1^2*d:=by
    rw [sub_mul,hS'1,hd,hz];ring
  have hS'a1:0<S'-a1:=by
    have h0:0<(S'-a1)*(1-a1):=by rw [hSa1];positivity
    exact (pos_iff_pos_of_mul_pos h0).mpr h1a
  obtain ⟨q,hq⟩:∃ q,q=1+z/2+2/5*z^2:=⟨_,rfl⟩
  have hq0:0<=q:=by rw [hq];positivity
  have hpoly:1<=q^2*(1-z):=by
    have e:q^2*(1-z)-1=
        z^2*(1/20-13/20*z-6/25*z^2-4/25*z^3):=by rw [hq];ring
    have hb:0<=1/20-13/20*z-6/25*z^2-4/25*z^3:=by
      nlinarith [mul_nonneg hz0 hz0,mul_nonneg (mul_nonneg hz0 hz0) hz0]
    nlinarith [mul_nonneg (sq_nonneg z) hb]
  have hXle:1-(a1+a2)/S'<=(a1*q)^2:=by
    have h1:a1^2*q^2*(S'*(1-a1))-(S'-(a1+a2))*(1-a1)=
        a1^3*(q^2*(1-z)-1):=by rw [hS'1,hS'a'];ring
    have h2:0<=a1^3*(q^2*(1-z)-1):=mul_nonneg (by positivity) (by linarith)
    have h3:0<=(1-a1)*(a1^2*q^2*S'-(S'-(a1+a2))):=by
      have:(1-a1)*(a1^2*q^2*S'-(S'-(a1+a2)))=
          a1^2*q^2*(S'*(1-a1))-(S'-(a1+a2))*(1-a1):=by ring
      linarith
    have h4:=(mul_nonneg_iff_of_pos_left h1a).mp h3
    have h5:1-(a1*q)^2<=(a1+a2)/S':=by
      rw [le_div_iff₀ hS'pos];nlinarith [h4]
    linarith
  have hsX:Real.sqrt (1-(a1+a2)/S')<=a1*q:=by
    calc Real.sqrt (1-(a1+a2)/S')<=Real.sqrt ((a1*q)^2):=Real.sqrt_le_sqrt hXle
      _=a1*q:=Real.sqrt_sq (mul_nonneg ha1.le hq0)
  have hY:(1+S')/(S'-a1)=n/(a1^2*d):=by
    rw [div_eq_div_iff hS'a1.ne' (by positivity)]
    apply mul_right_cancel₀ h1a'
    calc (1+S')*(a1^2*d)*(1-a1)=((1+S')*(1-a1))*(a1^2*d):=by ring
      _=n*(a1^2*d):=by rw [hn1]
      _=n*((S'-a1)*(1-a1)):=by rw [hSa1]
      _=n*(S'-a1)*(1-a1):=by ring
  have hsY:=sqrt_Y_ge a1 n d ha1 hn0 hd0
  rw [ <-hY] at hsY
  have hc:=cert_chi1 a1 g ha1.le ha1' hg0 hg1
  have hkey:(1+39/100*g+1/5*g^2)*((1+a1)*(1+a1*q))
      *(n+d)<=(1+(1-g)*a1)*(a1*(n+d)+2*n):=by
    have e:(1+(1-g)*a1)*(a1*(n+d)+2*n)-(1+39/100*g+1/5*g^2)*
        ((1+a1)*(1+a1*q))*(n+d)=g*(-2*a1^9*g^4/25-39*a1^9*g^3/250-2*a1^9*g^2/5+4*a1^8*g^4/25+39*a1^8*g^3/125+4*a1^8*g^2/5-2*a1^7*g^4/25-7*a1^7*g^3/125-41*a1^7*g^2/200+a1^7*g/2-13*a1^6*g^3/50-507*a1^6*g^2/1000-13*a1^6*g/10+2*a1^5*g^4/25+79*a1^5*g^3/250+64*a1^5*g^2/125-59*a1^5*g/100-4*a1^4*g^4/25-19*a1^4*g^3/125-61*a1^4*g^2/125-a1^4*g/5+2*a1^4+2*a1^3*g^4/25-13*a1^3*g^3/125-107*a1^3*g^2/1000-3*a1^3*g/10+a1^2*g^3/10-a1^2*g^2/200+71*a1^2*g/100-289*a1^2/50+a1*g^2/5-41*a1*g/100-89*a1/25+g^2/5-g/100+11/50):=by
      rw [hq,hz,hn,hd];ring
    linarith [mul_nonneg hg0 hc]
  obtain ⟨Lf,hLf⟩:∃ Lf,Lf=(1+a1)*(1+a1*q):=⟨_,rfl⟩
  rw [ <-hLf] at hkey
  have hL0:0<=Lf:=by rw [hLf];positivity
  have step1:bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)/S'))<=bn*Lf:=by
    have:=mul_le_mul_of_nonneg_left (add_le_add_left hsX 1)
      (mul_nonneg hbn (by linarith:(0:ℝ)<=1+a1))
    have e:bn*(1+a1)*(1+a1*q)=bn*Lf:=by rw [hLf];ring
    linarith
  have step2:bn*Lf<=bN*(1+39/100*g+1/5*g^2)*Lf:=
    mul_le_mul_of_nonneg_right hb hL0
  have step3:(1+39/100*g+1/5*g^2)*Lf<=
      (1+(1-g)*a1)*(a1*(n+d)+2*n)/(n+d):=by
    rw [le_div_iff₀ hnd];exact hkey
  have step4:(1+(1-g)*a1)*(a1*(n+d)+2*n)/(n+d)=
      (a1+a2)*(1+2*n/(a1*(n+d))):=by
    rw [ha2e,div_eq_iff hnd.ne']
    first | (field_simp;ring) | field_simp
  have step5:bN*((a1+a2)*(1+2*n/(a1*(n+d))))<=
      bN*(a1+a2)*(1+Real.sqrt ((1+S')/(S'-a1))):=by
    have h:=mul_le_mul_of_nonneg_left (add_le_add_left hsY 1)
      (mul_nonneg hbN (by linarith:(0:ℝ)<=a1+a2))
    have e:bN*((a1+a2)*(1+2*n/(a1*(n+d))))=
        bN*(a1+a2)*(1+2*n/(a1*(n+d))):=by ring
    linarith
  have h3:=mul_le_mul_of_nonneg_left step3 hbN
  rw [step4] at h3
  have e6:bN*(1+39/100*g+1/5*g^2)*Lf=
      bN*((1+39/100*g+1/5*g^2)*Lf):=by ring
  linarith [step1,step2,h3,step5]
set_option maxHeartbeats 4000000 in
lemma chi_hb (v bn bN g:ℝ) (hv0:0<v) (hv1:v<=1/5)
    (hbn:bn<=v/(1-v)+(v/(1-v))^2/2+(v/(1-v))^3/3+(v/(1-v))^4/4
      +(v/(1-v))^5/5+(v/(1-v))^6/(1-v/(1-v)))
    (hbN:v+v^2/2+v^3/3+v^4/4+v^5/5-v^6/(1-v)<=bN)
    (hg:3*v/(1-v)^2-(3*v/(1-v)^2)^2/2+(3*v/(1-v)^2)^3/6
      -(3*v/(1-v)^2)^4/24<=g):
    bn<=bN*(1+39/100*g+1/5*g^2):=by
  have h1v:0<1-v:=by linarith
  have h1v':(1-v)≠0:=h1v.ne'
  have h12v:(1-v/(1-v))≠0:=by
    have:v/(1-v)<=1/4:=by rw [div_le_iff₀ h1v];linarith
    linarith
  have h2v:(1-2*v)≠0:=by linarith
  have h2v':(1-v*2)≠0:=by linarith
  have h2v'':(2*v-1)≠0:=by linarith
  have h1v'':(v-1)≠0:=by linarith
  have e12:1-v/(1-v)=(1-2*v)/(1-v):=by field_simp;ring
  set u:=3*v/(1-v)^2 with hu
  have hu0:0<=u:=by positivity
  have hu1:u<=1:=by
    rw [hu,div_le_one (by positivity)];nlinarith
  set p:=u-u^2/2+u^3/6-u^4/24 with hp
  have hp0:0<=p:=by
    have:p=u*(1-u/2+u^2/6-u^3/24):=by rw [hp];ring
    rw [this]
    apply mul_nonneg hu0
    nlinarith [mul_nonneg hu0 hu0,mul_nonneg (mul_nonneg hu0 hu0) hu0]
  have hbNlo0:0<=v+v^2/2+v^3/3+v^4/4+v^5/5-v^6/(1-v):=by
    have:v^6/(1-v)<=v:=by
      rw [div_le_iff₀ h1v]
      have:v^5<=1/2:=by
        calc v^5<=(1/5)^5:=pow_le_pow_left₀ hv0.le hv1 5
          _<=1/2:=by norm_num
      nlinarith [pow_pos hv0 5]
    have:0<=v^2/2+v^3/3+v^4/4+v^5/5:=by positivity
    linarith
  have hc:=cert_chi2 v hv0.le hv1
  have hden:0<96000*(v-1)^17*(2*v-1):=by
    have h1:0<(1-v)^17:=by positivity
    have h2:0<1-2*v:=by linarith
    have e:96000*(v-1)^17*(2*v-1)=96000*((1-v)^17*(1-2*v)):=by ring
    rw [e];positivity
  have hid:((1+39/100*p+1/5*p^2)*(v+v^2/2+v^3/3+v^4/4+v^5/5
      -v^6/(1-v))-(v/(1-v)+(v/(1-v))^2/2+(v/(1-v))^3/3
      +(v/(1-v))^4/4+(v/(1-v))^5/5+(v/(1-v))^6/(1-v/(1-v))))
      *(96000*(v-1)^17*(2*v-1))=v^2*(230400*v^21-3522432*v^20+25461664*v^19-116546656*v^18+381381464*v^17-950664636*v^16+1862806738*v^15-2902670126*v^14+3614634860*v^13-3654822150*v^12+3146880375*v^11-2514024457*v^10+2003803618*v^9-1538485154*v^8+1008282846*v^7-504024814*v^6+175150316*v^5-36691436*v^4+2413560*v^3+825360*v^2-216960*v+16320):=by
    rw [hp,hu,e12];field_simp [h1v',h2v,h2v',h2v'',h1v''];ring
  have hP:0<=(1+39/100*p+1/5*p^2)*(v+v^2/2+v^3/3+v^4/4+v^5/5
      -v^6/(1-v))-(v/(1-v)+(v/(1-v))^2/2+(v/(1-v))^3/3
      +(v/(1-v))^4/4+(v/(1-v))^5/5+(v/(1-v))^6/(1-v/(1-v))):=by
    have h0:0<=v^2*(230400*v^21-3522432*v^20+25461664*v^19-116546656*v^18+381381464*v^17-950664636*v^16+1862806738*v^15-2902670126*v^14+3614634860*v^13-3654822150*v^12+3146880375*v^11-2514024457*v^10+2003803618*v^9-1538485154*v^8+1008282846*v^7-504024814*v^6+175150316*v^5-36691436*v^4+2413560*v^3+825360*v^2-216960*v+16320):=mul_nonneg (sq_nonneg v) hc
    rw [ <-hid] at h0
    by_contra hneg
    push_neg at hneg
    have:=mul_neg_of_neg_of_pos hneg hden
    linarith
  have hgp:1+39/100*p+1/5*p^2<=1+39/100*g+1/5*g^2:=by
    have h1:0<=(g-p)*(g+p):=mul_nonneg (by linarith) (by linarith)
    have e:1+39/100*g+1/5*g^2-(1+39/100*p+1/5*p^2)=
        39/100*(g-p)+1/5*((g-p)*(g+p)):=by ring
    linarith
  have hq0:0<=1+39/100*p+1/5*p^2:=by positivity
  have hg0:0<=1+39/100*g+1/5*g^2:=by
    have:0<=g:=le_trans hp0 hg
    positivity
  have hm:=mul_le_mul hgp hbN hbNlo0 hg0
  linarith
end WCN107534Chi
namespace WCN107534Chi
open Finset WCM107534I
lemma one_sub_inv_two (j:ℕ):1-1/((j:ℝ)+2)=((j:ℝ)+1)/((j:ℝ)+2):=by
  have hN:(j:ℝ)+2≠0:=by positivity
  rw [eq_div_iff hN,sub_mul,one_mul,one_div_mul_cancel hN];ring
lemma u_eq (j:ℕ):
    3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2=3*((j:ℝ)+2)/((j:ℝ)+1)^2:=by
  have hN:(j:ℝ)+2≠0:=by positivity
  have hN1:(j:ℝ)+1≠0:=by positivity
  rw [one_sub_inv_two,div_pow,div_div_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  first | (field_simp;ring) | field_simp
lemma t_eq (j:ℕ):(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))=1/((j:ℝ)+1):=by
  have hN:(j:ℝ)+2≠0:=by positivity
  have hN1:(j:ℝ)+1≠0:=by positivity
  rw [one_sub_inv_two,div_div_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  field_simp
lemma one_sub_rpow_le (s x:ℝ) (hs0:0<=s) (hs1:s<1) (hx:0<=x):
    (1-s)^x<=Real.exp (-(x*s)):=by
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have h:=Real.log_le_sub_one_of_pos (show 0<1-s by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h hx]
lemma exp_three_ge:(20:ℝ)<=Real.exp 3:=by
  have h1:Real.exp 3=Real.exp 1^3:=by
    rw [ <-Real.exp_nat_mul];norm_num
  have h2:(2.7182818283:ℝ)^3<=Real.exp 1^3:=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  have h3:(20:ℝ)<=(2.7182818283:ℝ)^3:=by norm_num
  linarith
lemma a1_le (x:ℝ) (j:ℕ) (hx:3*((j:ℝ)+2)<=x):
    ((j:ℝ)+1)^x/((j:ℝ)+2)^x<=1/20:=by
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hx0:0<=x:=by linarith [(Nat.cast_nonneg j:(0:ℝ)<=j)]
  rw [ <-Real.div_rpow (by positivity) hN.le]
  have e:((j:ℝ)+1)/((j:ℝ)+2)=1-1/((j:ℝ)+2):=by field_simp;ring
  rw [e]
  have h1:=one_sub_rpow_le (1/((j:ℝ)+2)) x (by positivity)
    (by rw [div_lt_one hN];linarith [(Nat.cast_nonneg j:(0:ℝ)<=j)]) hx0
  have h2:Real.exp (-(x*(1/((j:ℝ)+2))))<=Real.exp (-3):=by
    apply Real.exp_le_exp.mpr
    have:3<=x*(1/((j:ℝ)+2)):=by rw [mul_one_div,le_div_iff₀ hN];linarith
    linarith
  have h3:Real.exp (-3)<=1/20:=by
    rw [Real.exp_neg,<-one_div,div_le_div_iff₀ (Real.exp_pos 3) (by norm_num)]
    linarith [exp_three_ge]
  linarith
lemma g_ge (x:ℝ) (j:ℕ) (hj:3<=j) (hx:3*((j:ℝ)+2)<=x):
    3 *(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2
      -(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^2/2
      +(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^3/6
      -(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^4/24<=
      1-((j:ℝ)^x/((j:ℝ)+2)^x)/(((j:ℝ)+1)^x/((j:ℝ)+2)^x)^2:=by
  have hjr:(3:ℝ)<=j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hj0:(0:ℝ)<j:=by linarith
  have hj1:(0:ℝ)<(j:ℝ)+1:=by linarith
  have hx0:0<=x:=by linarith
  have hu:3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2=3*((j:ℝ)+2)/((j:ℝ)+1)^2:=
    u_eq j
  rw [hu]
  set u:=3*((j:ℝ)+2)/((j:ℝ)+1)^2 with hudef
  have hu0:0<=u:=by positivity
  have hu1:u<=1:=by
    rw [hudef,div_le_one (by positivity)];nlinarith
  have hratio:((j:ℝ)^x/((j:ℝ)+2)^x)/(((j:ℝ)+1)^x/((j:ℝ)+2)^x)^2=
      (1-1/((j:ℝ)+1)^2)^x:=by
    have e1:(1-1/((j:ℝ)+1)^2)=(j:ℝ)*((j:ℝ)+2)/(((j:ℝ)+1)^2):=by
      field_simp;ring
    rw [e1,Real.div_rpow (by positivity) (by positivity),Real.mul_rpow hj0.le hN.le]
    have e2:(((j:ℝ)+1)^2)^x=(((j:ℝ)+1)^x)^2:=by
      rw [ <-Real.rpow_natCast (((j:ℝ)+1)^x) 2,<-Real.rpow_mul hj1.le,
         <-Real.rpow_natCast ((j:ℝ)+1) 2,<-Real.rpow_mul hj1.le,mul_comm]
    rw [e2]
    have hc0:0<((j:ℝ)+2)^x:=Real.rpow_pos_of_pos hN x
    have hc1:0<((j:ℝ)+1)^x:=Real.rpow_pos_of_pos hj1 x
    field_simp
  rw [hratio]
  have hs1:1/((j:ℝ)+1)^2<1:=by rw [div_lt_one (by positivity)];nlinarith
  have h1:=one_sub_rpow_le (1/((j:ℝ)+1)^2) x (by positivity) hs1 hx0
  have h2:Real.exp (-(x*(1/((j:ℝ)+1)^2)))<=Real.exp (-u):=by
    apply Real.exp_le_exp.mpr
    have:u<=x*(1/((j:ℝ)+1)^2):=by
      rw [hudef,mul_one_div]
      exact div_le_div_of_nonneg_right hx (by positivity)
    linarith
  have h3:Real.exp (-u)<=1-u+u^2/2-u^3/6+u^4/24:=by
    have hb:=Real.exp_bound (x:=-u) (by rw [abs_neg,abs_of_nonneg hu0];exact hu1) (n:=6)
      (by norm_num)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at hb
    rw [abs_neg,abs_of_nonneg hu0] at hb
    have hb2:=(abs_le.mp hb).2
    push_cast at hb2
    nlinarith [pow_nonneg hu0 5,pow_nonneg hu0 6,mul_nonneg (pow_nonneg hu0 5) (sub_nonneg.mpr hu1)]
  linarith
lemma bn_le (j:ℕ) (hj:3<=j):
    Real.log (((j:ℝ)+1)/j)<=(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))
      +((1/((j:ℝ)+2))/(1-1/((j:ℝ)+2)))^2/2
      +((1/((j:ℝ)+2))/(1-1/((j:ℝ)+2)))^3/3
      +((1/((j:ℝ)+2))/(1-1/((j:ℝ)+2)))^4/4
      +((1/((j:ℝ)+2))/(1-1/((j:ℝ)+2)))^5/5
      + ((1/((j:ℝ)+2))/(1-1/((j:ℝ)+2)))^6
        /(1-(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))):=by
  have hjr:(3:ℝ)<=j:=by exact_mod_cast hj
  have hj1:(0:ℝ)<(j:ℝ)+1:=by linarith
  have ht:(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))=1/((j:ℝ)+1):=t_eq j
  rw [ht]
  set t:=1/((j:ℝ)+1) with htdef
  have ht0:0<=t:=by positivity
  have ht1:t<1:=by rw [htdef,div_lt_one hj1];linarith
  have h:=Real.abs_log_sub_add_sum_range_le (x:=t) (by rw [abs_of_nonneg ht0];exact ht1) 5
  rw [abs_of_nonneg ht0] at h
  have hl:Real.log (1-t)=-Real.log (((j:ℝ)+1)/j):=by
    rw [ <-Real.log_inv];congr 1;rw [htdef]
    have hj0:(j:ℝ)≠0:=by positivity
    have hj1':(j:ℝ)+1≠0:=by positivity
    rw [inv_div];field_simp;ring
  rw [hl] at h
  have h2:=(abs_le.mp h).1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h2
  push_cast at h2
  linarith
lemma bN_ge (j:ℕ) (hj:3<=j):
    1 /((j:ℝ)+2)+(1/((j:ℝ)+2))^2/2+(1/((j:ℝ)+2))^3/3
      +(1/((j:ℝ)+2))^4/4+(1/((j:ℝ)+2))^5/5
      -(1/((j:ℝ)+2))^6/(1-1/((j:ℝ)+2))<=
      Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=by
  have hjr:(3:ℝ)<=j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by linarith
  set v:=1/((j:ℝ)+2) with hvdef
  have hv0:0<=v:=by positivity
  have hv1:v<1:=by rw [hvdef,div_lt_one hN];linarith
  have h:=Real.abs_log_sub_add_sum_range_le (x:=v) (by rw [abs_of_nonneg hv0];exact hv1) 5
  rw [abs_of_nonneg hv0] at h
  have hl:Real.log (1-v)=-Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=by
    rw [ <-Real.log_inv];congr 1;rw [hvdef]
    have hN':(j:ℝ)+2≠0:=by positivity
    have hj1':(j:ℝ)+1≠0:=by positivity
    rw [inv_div];field_simp;ring
  rw [hl] at h
  have h2:=(abs_le.mp h).2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h2
  push_cast at h2
  linarith
lemma geom_tail (a:ℝ) (ha0:0<=a) (ha1:a<1):
    ∀ m:ℕ,∑ k∈Icc 1 m,a^(m+3-k)<=a^3/(1-a):=by
  have h1a:0<1-a:=by linarith
  intro m
  induction m with
  | zero=>simp;positivity
  | succ m ih=>
    rw [sum_Icc_succ_top (by omega)]
    have e:∑ k∈Icc 1 m,a^(m+1+3-k)=a*∑ k∈Icc 1 m,a^(m+3-k):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk2:=(mem_Icc.mp hk).2
      rw [show m+1+3-k=(m+3-k)+1 by omega,pow_succ]
      ring
    rw [e,show m+1+3-(m+1)=3 by omega]
    have:=mul_le_mul_of_nonneg_left ih ha0
    have e2:a*(a^3/(1-a))+a^3=a^3/(1-a):=by field_simp;ring
    linarith
lemma tail_le (x:ℝ) (j:ℕ) (hj:1<=j) (hx:0<=x)
    (ha1:((j:ℝ)+1)^x/((j:ℝ)+2)^x<1):
    σ x (j-1)<=((j:ℝ)+2)^x*
      ((((j:ℝ)+1)^x/((j:ℝ)+2)^x)^3/(1-((j:ℝ)+1)^x/((j:ℝ)+2)^x)):=by
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  set a:=((j:ℝ)+1)^x/((j:ℝ)+2)^x with hadef
  have ha:a=(((j:ℝ)+1)/((j:ℝ)+2))^x:=by
    rw [hadef,Real.div_rpow (by positivity) hN.le]
  have hb0:0<=((j:ℝ)+1)/((j:ℝ)+2):=by positivity
  have ha0:0<=a:=by rw [ha];exact Real.rpow_nonneg hb0 x
  have hc0:0<((j:ℝ)+2)^x:=Real.rpow_pos_of_pos hN x
  have hterm:∀ k∈Icc 1 (j-1),(k:ℝ)^x<=((j:ℝ)+2)^x*a^(j+2-k):=by
    intro k hk
    obtain ⟨hk1,hk2⟩:=mem_Icc.mp hk
    have hk0:(0:ℝ)<k:=by exact_mod_cast hk1
    have hkj:k<=j+2:=by omega
    have hcast:((j+2-k:ℕ):ℝ)=(j:ℝ)+2-k:=by
      rw [Nat.cast_sub hkj];push_cast;ring
    have hbern:=one_add_mul_le_pow (show (-2:ℝ)<=-(1/((j:ℝ)+2)) by
      have:1/((j:ℝ)+2)<=1:=by rw [div_le_one hN];linarith
      linarith) (j+2-k)
    rw [hcast] at hbern
    have e1:1+((j:ℝ)+2-k)*-(1/((j:ℝ)+2))=(k:ℝ)/((j:ℝ)+2):=by
      field_simp;ring
    have e2:(1+-(1/((j:ℝ)+2)))=((j:ℝ)+1)/((j:ℝ)+2):=by field_simp;ring
    rw [e1,e2] at hbern
    have h1:((k:ℝ)/((j:ℝ)+2))^x<=((((j:ℝ)+1)/((j:ℝ)+2))^(j+2-k))^x:=
      Real.rpow_le_rpow (by positivity) hbern hx
    have h2:((((j:ℝ)+1)/((j:ℝ)+2))^(j+2-k))^x=a^(j+2-k):=by
      rw [ha,<-Real.rpow_natCast,<-Real.rpow_natCast,<-Real.rpow_mul hb0,<-Real.rpow_mul hb0,
        mul_comm]
    rw [h2] at h1
    have h3:(k:ℝ)^x=((j:ℝ)+2)^x*((k:ℝ)/((j:ℝ)+2))^x:=by
      rw [Real.div_rpow hk0.le hN.le];field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left h1 hc0.le
  have hsum:σ x (j-1)<=((j:ℝ)+2)^x*∑ k∈Icc 1 (j-1),a^(j+2-k):=by
    unfold σ;rw [mul_sum];exact sum_le_sum hterm
  obtain ⟨m,rfl⟩:∃ m,j=m+1:=⟨j-1,by omega⟩
  have hre:∑ k∈Icc 1 (m+1-1),a^(m+1+2-k)=∑ k∈Icc 1 m,a^(m+3-k):=by
    rw [show m+1-1=m by omega]
    try (apply sum_congr rfl;intro k _;rw [show m+1+2-k=m+3-k by omega])
  rw [hre] at hsum
  have hg:=geom_tail a ha0 ha1 m
  calc σ x (m+1-1)<=_:=hsum
    _<=_:=mul_le_mul_of_nonneg_left hg hc0.le
end WCN107534Chi
namespace WCN107534Chi
open Finset WCM107534I
theorem econd_chi (x:ℝ) (j:ℕ) (hj:3<=j) (hx:3*((j:ℝ)+2)<=x):Econd x j:=by
  have hj1:1<=j:=by omega
  have hjr:(3:ℝ)<=j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hj0:(0:ℝ)<j:=by linarith
  have hx0:0<=x:=by linarith
  have ha1le:((j:ℝ)+1)^x/((j:ℝ)+2)^x<=1/20:=a1_le x j hx
  have hg:=g_ge x j hj hx
  have hc0p:0<((j:ℝ)+2)^x:=Real.rpow_pos_of_pos hN x
  have ha1p:0<((j:ℝ)+1)^x/((j:ℝ)+2)^x:=
    div_pos (Real.rpow_pos_of_pos (by positivity) x) hc0p
  have ha2p:0<(j:ℝ)^x/((j:ℝ)+2)^x:=div_pos (Real.rpow_pos_of_pos hj0 x) hc0p
  have htail:=tail_le x j hj1 hx0 (by linarith)
  set c0:=((j:ℝ)+2)^x with hc0
  set a1:=((j:ℝ)+1)^x/c0 with ha1
  set a2:=(j:ℝ)^x/c0 with ha2
  have hp0:0<=3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2
      -(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^2/2
      +(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^3/6
      -(3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2)^4/24:=by
    set u:=3*(1/((j:ℝ)+2))/(1-1/((j:ℝ)+2))^2 with hu
    have hu':u=3*((j:ℝ)+2)/((j:ℝ)+1)^2:=by rw [hu];exact u_eq j
    have hu0:0<=u:=by rw [hu'];positivity
    have hu1:u<=1:=by rw [hu',div_le_one (by positivity)];nlinarith
    have:u-u^2/2+u^3/6-u^4/24=u*(1-u/2+u^2/6-u^3/24):=by ring
    rw [this]
    apply mul_nonneg hu0
    nlinarith [mul_nonneg hu0 hu0,mul_nonneg (mul_nonneg hu0 hu0) hu0]
  have ha2le:a2<=a1^2:=by
    have h1:0<=1-a2/a1^2:=le_trans hp0 hg
    have:a2/a1^2<=1:=by linarith
    rwa [div_le_one (by positivity)] at this
  apply WCN107534E.econd_of_Sup x j hj1 (a1+a2+a1^3/(1-a1))
  ·
    obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j-1,by omega⟩
    have e1:σ x (i+1+1)=σ x (i+1)+(((i+1:ℕ):ℝ)+1)^x:=σ_succ x (i+1)
    have e0:σ x (i+1)=σ x i+((i:ℝ)+1)^x:=σ_succ x i
    have hji:((i:ℝ)+1)=((i+1:ℕ):ℝ):=by push_cast;ring
    simp only [Nat.add_sub_cancel] at htail
    rw [e1,e0,hji]
    have h1:a1*c0=(((i+1:ℕ):ℝ)+1)^x:=by rw [ha1];field_simp
    have h2:a2*c0=((i+1:ℕ):ℝ)^x:=by rw [ha2];field_simp
    have hexp:(a1+a2+a1^3/(1-a1))*c0=
        (((i+1:ℕ):ℝ)+1)^x+((i+1:ℕ):ℝ)^x+c0*(a1^3/(1-a1)):=by
      rw [ <-h1,<-h2];ring
    rw [hexp]
    linarith
  ·
    apply chi_hU _ _ a1 a2 ha1p ha1le ha2p ha2le
      (Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith))
      (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)];linarith))
    exact chi_hb (1/((j:ℝ)+2)) _ _ _ (by positivity)
      (by rw [div_le_iff₀ hN];linarith) (bn_le j hj) (bN_ge j hj) hg
end WCN107534Chi
namespace WCO107534Neg
open Finset
lemma pointwise (x c u:ℝ) (hx:x<=-1):
    Real.exp (u*x)*(u-c)<=Real.exp ((x+1)*c)*(Real.exp (-u)*(u-c)):=by
  have hsplit:Real.exp (u*x)=Real.exp ((x+1)*u)*Real.exp (-u):=by
    rw [ <-Real.exp_add];congr 1;ring
  rw [hsplit,mul_assoc]
  rcases le_total c u with h | h
  · have hE:Real.exp ((x+1)*u)<=Real.exp ((x+1)*c):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℝ)<=-(x+1) by linarith)])
    have h0:0<=Real.exp (-u)*(u-c):=mul_nonneg (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonneg_right hE h0
  · have hE:Real.exp ((x+1)*c)<=Real.exp ((x+1)*u):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℝ)<=-(x+1) by linarith)])
    have h0:Real.exp (-u)*(u-c)<=0:=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonpos_right hE h0
lemma cast_pos_of_mem {n k:ℕ} (hk:k∈Icc 1 n):(0:ℝ)<k:=by
  have:=(mem_Icc.mp hk).1
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
lemma log_step_ge (m:ℕ) (hm:1<=m):
    2/(2*(m:ℝ)+1)<=Real.log ((m:ℝ)+1)-Real.log m:=by
  have hm0:(0:ℝ)< m:=by exact_mod_cast hm
  have h:=Real.hasSum_log_one_add_inv hm0
  have h0:=le_hasSum h 0 (fun j _=>by positivity)
  have e:(1:ℝ)+(m:ℝ)⁻¹=((m:ℝ)+1)/m:=by
    rw [div_eq_mul_inv,add_mul,mul_inv_cancel₀ hm0.ne',one_mul]
  rw [e,Real.log_div (by positivity) hm0.ne'] at h0
  have e2:(2:ℝ)*(1/(2*((0:ℕ):ℝ)+1))*(1/(2*(m:ℝ)+1))^(2*0+1)
      =2/(2*(m:ℝ)+1):=by
    push_cast;ring
  rw [e2] at h0
  exact h0
lemma log_two_bounds:(0.6931471803:ℝ)<Real.log 2∧Real.log 2<0.6931471808:=
  ⟨Real.log_two_gt_d9,Real.log_two_lt_d9⟩
lemma step4 (m:ℕ) (hm:4<=m):
    Real.log ((m:ℝ)+1)/((m:ℝ)+1)<=
      (Real.log ((m:ℝ)+1)^2-Real.log m^2)/2:=by
  have hm4:(4:ℝ)<=m:=by exact_mod_cast hm
  have hm0:(0:ℝ)< m:=by linarith
  have hd:=log_step_ge m (by omega)
  have h4:Real.log 4=2*Real.log 2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have hL1:2*Real.log 2<=Real.log ((m:ℝ)+1):=by
    rw [ <-h4];exact Real.log_le_log (by norm_num) (by linarith)
  have hL0:0<=Real.log (m:ℝ):=Real.log_nonneg (by linarith)
  set L1:=Real.log ((m:ℝ)+1) with hL1def
  set L0:=Real.log (m:ℝ) with hL0def
  obtain ⟨l2a,_⟩:=log_two_bounds
  set d0:=2/(2*(m:ℝ)+1) with hd0
  have hd0p:0<d0:=by positivity
  have h1:L1*d0-d0^2/2<=(L1^2-L0^2)/2:=by
    nlinarith [mul_nonneg (show 0<=L1-L0-d0 by linarith) (show 0<=L1+L0-d0 by linarith)]
  have h2:L1/((m:ℝ)+1)<=L1*d0-d0^2/2:=by
    have hden:(0:ℝ)<2*(m:ℝ)+1:=by positivity
    have e:L1*d0-d0^2/2-L1/((m:ℝ)+1)=
        (L1*(2*(m:ℝ)+1)-2*((m:ℝ)+1))/((2*(m:ℝ)+1)^2*((m:ℝ)+1)):=by
      rw [hd0];field_simp;ring
    have hnum:0<=L1*(2*(m:ℝ)+1)-2*((m:ℝ)+1):=by nlinarith
    have:0<=L1*d0-d0^2/2-L1/((m:ℝ)+1):=by rw [e];positivity
    linarith
  linarith
lemma sum_log_div_le4 (n:ℕ) (hn:4<=n):
    ∑ k∈Icc 1 n,Real.log k/k<=Real.log n^2/2+985/10000:=by
  induction n,hn using Nat.le_induction with
  | base=>
    have e:∑ k∈Icc (1:ℕ) 4,Real.log (k:ℝ)/(k:ℝ)=
        Real.log 2/2+Real.log 3/3+Real.log 4/4:=by
      have h4:Icc (1:ℕ) 4={1,2,3,4}:=by decide
      rw [h4,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
      first | (norm_num;ring) | norm_num | ring
    rw [e]
    have h3:Real.log 3=Real.log 2+Real.log (3/2):=by
      rw [ <-Real.log_mul (by norm_num) (by norm_num)];norm_num
    have h4:Real.log 4=2*Real.log 2:=by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
    have h4':Real.log ((4:ℕ):ℝ)=2*Real.log 2:=by norm_num [h4]
    rw [h4',h3,h4]
    obtain ⟨a1,a2⟩:=log_two_bounds
    obtain ⟨b1,b2⟩:=WCM107534D3.log32_bounds
    nlinarith
  | succ m hm ih=>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hs:=step4 m hm
    linarith
lemma harm_ge4 (n:ℕ) (hn:4<=n):
    Real.log ((n:ℝ)+1)+44/100<=∑ k∈Icc 1 n,(1:ℝ)/k:=by
  induction n,hn using Nat.le_induction with
  | base=>
    have e:∑ k∈Icc (1:ℕ) 4,(1:ℝ)/(k:ℝ)=25/12:=by
      have h4:Icc (1:ℕ) 4={1,2,3,4}:=by decide
      rw [h4,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
      norm_num
    rw [e]
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    have h4:Real.log 4=2*Real.log 2:=by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
    obtain ⟨_,a2⟩:=log_two_bounds
    norm_num
    linarith
  | succ m hm ih=>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hmp:(0:ℝ)<(m:ℝ)+1:=by positivity
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<((m:ℝ)+1+1)/(m+1) by positivity)
    rw [Real.log_div (by positivity) hmp.ne'] at h
    have:((m:ℝ)+1+1)/(m+1)-1=1/((m:ℝ)+1):=by field_simp;ring
    linarith
lemma base_neg (n:ℕ) (hn:4<=n):
    ∑ k∈Icc 1 n,(Real.log k-Real.log ((n:ℝ)+1)*(2*((n:ℝ)+1)-1)/
      (4*((n:ℝ)+1)))/k<=0:=by
  have hn4:(4:ℝ)<=n:=by exact_mod_cast hn
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hS:=sum_log_div_le4 n hn
  have hH:=harm_ge4 n hn
  set l:=Real.log ((n:ℝ)+1) with hl
  set c:=l*(2*((n:ℝ)+1)-1)/(4*((n:ℝ)+1)) with hc
  have e:∑ k∈Icc 1 n,(Real.log k-c)/k=
      ∑ k∈Icc 1 n,Real.log k/k-c*∑ k∈Icc 1 n,(1:ℝ)/k:=by
    rw [mul_sum,<-sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [e]
  obtain ⟨a1,a2⟩:=log_two_bounds
  have h4:Real.log 4=2*Real.log 2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have hl4:2*Real.log 2<=l:=by
    rw [hl,<-h4];exact Real.log_le_log (by norm_num) (by linarith)
  have hl0:0<=l:=by linarith
  set i:=1/((n:ℝ)+1) with hi
  have hi0:0< i:=by positivity
  have hi5:i<=1/5:=by rw [hi,div_le_div_iff₀ hN (by norm_num)];linarith
  have hiN:i*((n:ℝ)+1)=1:=by rw [hi];field_simp
  have hlogn0:0<=Real.log n:=Real.log_nonneg (by linarith)
  have hlogn:Real.log n<=l-i:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<n/((n:ℝ)+1) by positivity)
    rw [Real.log_div (by positivity) hN.ne'] at h
    have:(n:ℝ)/((n:ℝ)+1)-1=-i:=by rw [hi];first | (field_simp;ring) | field_simp
    linarith
  have hli:l*i<=3409/10000:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<((n:ℝ)+1)/8 by positivity)
    rw [Real.log_div hN.ne' (by norm_num)] at h
    have h8:Real.log 8=3*Real.log 2:=by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
    have hl8:l<=3*Real.log 2-1+((n:ℝ)+1)/8:=by rw [hl];linarith
    have h1:=mul_le_mul_of_nonneg_right hl8 hi0.le
    have e8:(3*Real.log 2-1+((n:ℝ)+1)/8)*i=(3*Real.log 2-1)*i+1/8:=by
      rw [add_mul,div_mul_eq_mul_div,mul_comm ((n:ℝ)+1) i,hiN]
    rw [e8] at h1
    have h2:=mul_le_mul_of_nonneg_right (show 3*Real.log 2-1<=1.0794415425 by linarith) hi0.le
    nlinarith
  have hcl:c=l/2-l*i/4:=by
    rw [hc,hi];field_simp;ring
  have hc0:0<=c:=by rw [hcl];nlinarith [mul_le_mul_of_nonneg_left hi5 hl0]
  have hcH:=mul_le_mul_of_nonneg_left hH hc0
  have hsq:Real.log n^2<=(l-i)^2:=pow_le_pow_left₀ hlogn0 hlogn 2
  have key:(l-i)^2/2+985/10000<=c*(l+44/100):=by
    rw [hcl]
    nlinarith [mul_le_mul_of_nonneg_left hli hl0,mul_nonneg hl0 hi0.le,
      mul_le_mul_of_nonneg_left hi5 hi0.le]
  linarith
lemma F_core (S A B Qw l c:ℝ) (hS:0<S) (hA0:0<=A) (hBA:B<=l*A) (hA:A=l*S-Qw)
    (hQ:Qw<=c*S) (hc:(1+2*S)*c<=l*S):
    0<=(1+2*S)*A^2-S*(1+S)*B:=by
  have h1:(1+2*S)*Qw<=(1+2*S)*(c*S):=
    mul_le_mul_of_nonneg_left hQ (by linarith)
  have h2:(1+2*S)*(c*S)<=l*S*S:=by
    have:=mul_le_mul_of_nonneg_right hc hS.le
    linarith
  have h3:l*S*(1+S)<=(1+2*S)*A:=by rw [hA];nlinarith
  have h4:S*(1+S)*B<=S*(1+S)*(l*A):=
    mul_le_mul_of_nonneg_left hBA (by positivity)
  have h5:0<=A*((1+2*S)*A-l*S*(1+S)):=mul_nonneg hA0 (by linarith)
  nlinarith
theorem fnf_neg (n:ℕ) (hn:4<=n) (x:ℝ) (hx:x<=-1):0<=WCM107534W.Fnf n x:=by
  have hn1:1<=n:=by omega
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  unfold WCM107534W.Fnf
  set L:=Real.log ((n:ℝ)+1) with hL
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hSdef
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hAdef
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hBdef
  set Qw:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*Real.log k with hQdef
  set c:=L*(2*((n:ℝ)+1)-1)/(4*((n:ℝ)+1)) with hc
  have hlog:∀ k∈Icc 1 n,0<=Real.log k∧Real.log k<=L:=by
    intro k hk
    have hk1:(1:ℝ)<=k:=by exact_mod_cast (mem_Icc.mp hk).1
    have hkn:(k:ℝ)<=n:=by exact_mod_cast (mem_Icc.mp hk).2
    exact ⟨Real.log_nonneg hk1,Real.log_le_log (by linarith) (by linarith)⟩
  have hL0:0<=L:=Real.log_nonneg (by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)])
  have hw:∀ k∈Icc 1 n,0<Real.exp (x*(Real.log k-L)):=fun k _=>Real.exp_pos _
  have hSN:(n:ℝ)+1<=S:=by
    have h1:(1:ℕ)∈Icc 1 n:=mem_Icc.mpr ⟨le_refl 1,hn1⟩
    have h0:=single_le_sum (f:=fun k:ℕ=>Real.exp (x*(Real.log k-L))) (fun k hk=>(hw k hk).le) h1
    have h2:Real.exp (x*-L)<=S:=by
      rw [hSdef];simpa using h0
    have hE:(n:ℝ)+1<=Real.exp (x*-L):=by
      rw [show (n:ℝ)+1=Real.exp L by rw [hL,Real.exp_log hN]]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0 (show 0<=-1-x by linarith)])
    linarith
  have hS0:0<S:=by linarith
  have hA0:0<=A:=sum_nonneg fun k hk=>mul_nonneg (hw k hk).le (by linarith [(hlog k hk).2])
  have hBA:B<=L*A:=by
    rw [hBdef,hAdef,mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨h0,h1⟩:=hlog k hk
    have:=mul_nonneg (mul_nonneg (hw k hk).le (sub_nonneg.mpr h1)) h0
    nlinarith
  have hA:A=L*S-Qw:=by
    rw [hAdef,hSdef,hQdef,mul_sum,<-sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have hQ : Qw<=c*S:=by
    have e:Qw-c*S=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(Real.log k-c):=by
      rw [hQdef,hSdef,mul_sum,<-sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    have hterm:∀ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(Real.log k-c)<=
        Real.exp (-(x*L))*Real.exp ((x+1)*c)*((Real.log k-c)/k):=by
      intro k hk
      have hk0:(0:ℝ)<k:=cast_pos_of_mem hk
      have h:=pointwise x c (Real.log k) hx
      have e1:Real.exp (x*(Real.log k-L))=Real.exp (-(x*L))*Real.exp (Real.log k*x):=by
        rw [ <-Real.exp_add];congr 1;ring
      have e2:Real.exp (-Real.log k)*(Real.log k-c)=(Real.log k-c)/k:=by
        rw [Real.exp_neg,Real.exp_log hk0,div_eq_inv_mul]
      calc Real.exp (x*(Real.log k-L))*(Real.log k-c)
          =Real.exp (-(x*L))*(Real.exp (Real.log k*x)*(Real.log k-c)):=by rw [e1];ring
        _<=Real.exp (-(x*L))*(Real.exp ((x+1)*c)*(Real.exp (-Real.log k)*(Real.log k-c))):=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _=Real.exp (-(x*L))*Real.exp ((x+1)*c)*((Real.log k-c)/k):=by rw [e2];ring
    have hsum:=sum_le_sum hterm
    rw [ <-mul_sum] at hsum
    have hb:=base_neg n hn
    rw [ <-hL] at hb
    have h3:Real.exp (-(x*L))*Real.exp ((x+1)*c)*
        ∑ k∈Icc 1 n,(Real.log k-c)/k<=0:=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
    linarith
  have hcS:(1+2*S)*c<=L*S:=by
    rw [hc]
    have h4N:(0:ℝ)<4*((n:ℝ)+1):=by positivity
    rw [mul_div_assoc',div_le_iff₀ h4N]
    nlinarith [mul_nonneg hL0 (show 0<=2*S-(2*((n:ℝ)+1)-1) by linarith)]
  exact F_core S A B Qw L c hS0 hA0 hBA hA hQ hcS
theorem G_neg (x:ℝ) (hx:x<=-1):∀ N,2<=N->0<=WCM107534I.G x N:=by
  apply WCM107534A.C_all' x 4
  · intro j hj hj4
    right
    have hj2:j<=2:=by omega
    interval_cases j
    ·exact WCM107534Fin.D3_sum x
    ·exact WCM107534Fin.D4_sum x
  · intro N hN3 hN4
    obtain ⟨m,rfl⟩:∃ m,N=m+1:=⟨N-1,by omega⟩
    rw [WCM107534A.G_eq_Fnf m (by omega) x]
    exact mul_nonneg (by positivity) (fnf_neg m (by omega) x hx)
end WCO107534Neg
namespace WCO107534S
open Finset
lemma S_ems2 (x:ℝ) (hx:3<=x) (j:ℕ) (hj:1<=j):
    WCM107534I.σ x (j+1)<=
      ((j:ℝ)+1)^x+(j:ℝ)^x*(1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ)))):=by
  obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j-1,by omega⟩
  have h:=WCN107534S.S_em2 x hx i
  have hJ:(0:ℝ)<(i:ℝ)+1:=by positivity
  have e1:WCM107534I.σ x (i+1+1)=WCM107534I.σ x (i+1)+(((i+1:ℕ):ℝ)+1)^x:=
    WCM107534I.σ_succ x (i+1)
  have e0:WCM107534I.σ x (i+1)=WCM107534I.σ x i+((i:ℝ)+1)^x:=WCM107534I.σ_succ x i
  have hσ:WCM107534I.σ x i=∑ k∈Icc 1 i,(k:ℝ)^x:=rfl
  have hc:((i+1:ℕ):ℝ)=(i:ℝ)+1:=by push_cast;ring
  rw [e1,e0,hσ,hc]
  set c0:=((i:ℝ)+1)^x with hc0
  have hc0p:0<c0:=Real.rpow_pos_of_pos hJ x
  have ea:((i:ℝ)+1)^(x+1)=((i:ℝ)+1)*c0:=by
    rw [Real.rpow_add hJ,Real.rpow_one,mul_comm]
  have eb:((i:ℝ)+1)^(x-1)=c0/((i:ℝ)+1):=by
    rw [Real.rpow_sub hJ,Real.rpow_one]
  rw [ea,eb] at h
  have hx1:(0:ℝ)<x+1:=by linarith
  have hneg:1/2-1/(x+1)-x/12<=0:=by
    rw [show 1/2-1/(x+1)-x/12=-((x-2)*(x-3))/(12*(x+1)) by
      field_simp;ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  have expand:c0*(1+(((i:ℝ)+1)/(x+1)-1/2+x/(12*((i:ℝ)+1))))=
      c0+((i:ℝ)+1)*c0/(x+1)-c0/2+x*(c0/((i:ℝ)+1))/12:=by
    first | (field_simp;ring) | field_simp
  rw [expand]
  have:(x*(c0/((i:ℝ)+1))-x)/12=x*(c0/((i:ℝ)+1))/12-x/12:=by ring
  linarith
end WCO107534S
namespace WCO107534Pi
noncomputable def Gam (β a1 a2 τ:ℝ):ℝ:=
  1+β*(1-a1*τ)-β*Real.sqrt ((1+τ)*(1-a1*τ))-Real.sqrt (1-(a1+a2)*τ)
def Pol (β a1 a2 τ:ℝ):ℝ:=
  ((1+β*(1-a1*τ))^2+(1-(a1+a2)*τ)-β^2*((1+τ)*(1-a1*τ)))^2
    -4*(1+β*(1-a1*τ))^2*(1-(a1+a2)*τ)
lemma hU_of_Gam (bn bN a1 a2 τ:ℝ) (hbN:0<bN) (hbn:0<=bn) (ha1:0<a1) (ha2:0<=a2)
    (hτ:0<τ) (hY:0<1-a1*τ) (hB:0<=1-(a1+a2)*τ)
    (hG:0<=Gam (bn/bN) a1 a2 τ):
    bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)*τ))<=
      bN*(a1+a2)*(1+Real.sqrt ((1+τ)/(1-a1*τ))):=by
  set s:=Real.sqrt (1-(a1+a2)*τ) with hs
  set y:=Real.sqrt ((1+τ)/(1-a1*τ)) with hy
  have hs0:0<=s:=Real.sqrt_nonneg _
  have hy0:0<=y:=Real.sqrt_nonneg _
  have hs2:s^2=1-(a1+a2)*τ:=Real.sq_sqrt hB
  have hy2:y^2=(1+τ)/(1-a1*τ):=Real.sq_sqrt (div_nonneg (by linarith) hY.le)
  have hA:Real.sqrt ((1+τ)*(1-a1*τ))=(1-a1*τ)*y:=by
    have hY':1-a1*τ≠0:=hY.ne'
    rw [hy,show (1+τ)*(1-a1*τ)=(1-a1*τ)^2*((1+τ)/(1-a1*τ)) by
      first | (field_simp;ring) | field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hY.le]
  set β:=bn/bN with hβ
  have hβ0:0<=β:=div_nonneg hbn hbN.le
  unfold Gam at hG
  rw [hA] at hG
  have h1:β*(1-a1*τ)*(y-1)<=1-s:=by
    have e:β*(1-a1*τ)*(y-1)=β*((1-a1*τ)*y)-β*(1-a1*τ):=by ring
    rw [e];linarith
  have hyy:(1-a1*τ)*(y-1)*(y+1)=(1+a1)*τ:=by
    have hY':1-a1*τ≠0:=hY.ne'
    have:(1-a1*τ)*(y^2-1)=(1+a1)*τ:=by
      rw [hy2];first | (field_simp;ring) | field_simp
    linear_combination this
  have hss:(1-s)*(1+s)=(a1+a2)*τ:=by
    rw [show (1-s)*(1+s)=1-s^2 by ring,hs2];ring
  have h2:β*(1-a1*τ)*(y-1)*((y+1)*(1+s))<=(1-s)*((y+1)*(1+s)):=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3:β*((1+a1)*τ)*(1+s)<=(a1+a2)*τ*(1+y):=by
    have eL:β*(1-a1*τ)*(y-1)*((y+1)*(1+s))=β*((1+a1)*τ)*(1+s):=by
      rw [ <-hyy];ring
    have eR:(1-s)*((y+1)*(1+s))=(a1+a2)*τ*(1+y):=by
      rw [ <-hss];ring
    rw [eL,eR] at h2;exact h2
  have h4:β*(1+a1)*(1+s)<=(a1+a2)*(1+y):=by
    have:τ*(β*(1+a1)*(1+s))<=τ*((a1+a2)*(1+y)):=by
      have e1:τ*(β*(1+a1)*(1+s))=β*((1+a1)*τ)*(1+s):=by ring
      have e2:τ*((a1+a2)*(1+y))=(a1+a2)*τ*(1+y):=by ring
      rw [e1,e2];exact h3
    exact le_of_mul_le_mul_left this hτ
  have h5:bN*(β*(1+a1)*(1+s))<=bN*((a1+a2)*(1+y)):=
    mul_le_mul_of_nonneg_left h4 hbN.le
  have e:bN*β=bn:=by rw [hβ];field_simp
  calc bn*(1+a1)*(1+s)=bN*(β*(1+a1)*(1+s)):=by rw [ <-e];ring
    _<=bN*((a1+a2)*(1+y)):=h5
    _=bN*(a1+a2)*(1+y):=by ring
lemma Gam_mono (β β' a1 a2 a2' τ:ℝ) (ha1:0<=a1) (hτ:0<=τ) (hY:0<=1-a1*τ)
    (hββ:β<=β') (ha:a2'<=a2):Gam β' a1 a2' τ<=Gam β a1 a2 τ:=by
  unfold Gam
  have hA:1-a1*τ<=Real.sqrt ((1+τ)*(1-a1*τ)):=by
    calc 1-a1*τ=Real.sqrt ((1-a1*τ)^2):=(Real.sqrt_sq hY).symm
      _<=_:=Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hY (mul_nonneg hτ (show 0<=1+a1 by linarith))])
  have hB:Real.sqrt (1-(a1+a2)*τ)<=Real.sqrt (1-(a1+a2')*τ):=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 ha) hτ])
  nlinarith [mul_nonneg (sub_nonneg.2 hββ) (sub_nonneg.2 hA)]
lemma Gam_of_Pol (β a1 a2 τ:ℝ) (hβ:0<=β) (ha1:0<a1) (ha2:0<=a2) (hY:0<=1-a1*τ)
    (hτ:0<τ)
    (hB:0<=1-(a1+a2)*τ) (hP:0<=Pol β a1 a2 τ)
    (hF3:0<1+β*(1-a1*τ)+Real.sqrt (1-(a1+a2)*τ)
      -β*Real.sqrt ((1+τ)*(1-a1*τ))):
    0<=Gam β a1 a2 τ:=by
  set a:=Real.sqrt ((1+τ)*(1-a1*τ)) with ha
  set b:=Real.sqrt (1-(a1+a2)*τ) with hb
  set C:=1+β*(1-a1*τ) with hC
  have ha0:0<=a:=Real.sqrt_nonneg _
  have hb0:0<=b:=Real.sqrt_nonneg _
  have hasq:a^2=(1+τ)*(1-a1*τ):=Real.sq_sqrt (by positivity)
  have hbsq:b^2=1-(a1+a2)*τ:=Real.sq_sqrt hB
  have hC1:1<=C:=by rw [hC];nlinarith [mul_nonneg hβ hY]
  have hb1:b<1:=by
    have:b^2<1:=by rw [hbsq];nlinarith [mul_pos (add_pos_of_pos_of_nonneg ha1 ha2) hτ]
    nlinarith
  have hF2:0<C-b+β*a:=by nlinarith [mul_nonneg hβ ha0]
  have hF4:0<C+b+β*a:=by nlinarith [mul_nonneg hβ ha0]
  have hfac:Pol β a1 a2 τ=(C-β*a-b)*(C-b+β*a)*(C+b-β*a)*(C+b+β*a):=by
    unfold Pol
    rw [ <-hC,<-hasq,<-hbsq]
    ring
  have hprod:0<(C-b+β*a)*(C+b-β*a)*(C+b+β*a):=by
    have h3:0<C+b-β*a:=by linarith
    positivity
  unfold Gam
  rw [ <-ha,<-hb]
  have hG:0<=(C-β*a-b)*((C-b+β*a)*(C+b-β*a)*(C+b+β*a)):=by
    rw [hfac] at hP
    have e:(C-β*a-b)*(C-b+β*a)*(C+b-β*a)*(C+b+β*a)
      =(C-β*a-b)*((C-b+β*a)*(C+b-β*a)*(C+b+β*a)):=by ring
    rw [e] at hP;exact hP
  have hGam:0<=C-β*a-b:=by
    by_contra hneg
    push_neg at hneg
    have:=mul_neg_of_neg_of_pos hneg hprod
    linarith
  linarith [hGam,hC]
lemma hU_of_Gam_Su (bn bN a1 a2 Su:ℝ) (hbN:0<bN) (hbn:0<=bn) (ha1:0<a1) (ha2:0<a2)
    (hSu:a1+a2<=Su) (hG:0<=Gam (bn/bN) a1 a2 (1/Su)):
    bn*(1+a1)*(1+Real.sqrt (1-(a1+a2)/Su))<=
      bN*(a1+a2)*(1+Real.sqrt ((1+Su)/(Su-a1))):=by
  have hSu0:0<Su:=by linarith
  have hSa:0<Su-a1:=by linarith
  have hτ:0<1/Su:=by positivity
  have hY:0<1-a1*(1/Su):=by
    rw [show 1-a1*(1/Su)=(Su-a1)/Su by field_simp];positivity
  have hB:0<=1-(a1+a2)*(1/Su):=by
    rw [show 1-(a1+a2)*(1/Su)=(Su-(a1+a2))/Su by field_simp]
    exact div_nonneg (by linarith) hSu0.le
  have h:=hU_of_Gam bn bN a1 a2 (1/Su) hbN hbn ha1 ha2.le hτ hY hB hG
  have e1:(a1+a2)/Su=(a1+a2)*(1/Su):=by ring
  have e2:(1+Su)/(Su-a1)=(1+1/Su)/(1-a1*(1/Su)):=by
    first | (field_simp;ring) | field_simp
  rw [e1,e2];exact h
end WCO107534Pi
namespace WCO107534Pi
open WCM107534I
noncomputable def F3 (β a1 a2 τ:ℝ):ℝ:=
  1+β*(1-a1*τ)+Real.sqrt (1-(a1+a2)*τ)-β*Real.sqrt ((1+τ)*(1-a1*τ))
theorem econd_of_Pol (x:ℝ) (j:ℕ) (hj:1<=j) (Su β' a2':ℝ)
    (hS:σ x (j+1)<=Su*((j:ℝ)+2)^x)
    (hβ:Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=β')
    (ha2:0<a2') (ha2le:a2'<=(j:ℝ)^x/((j:ℝ)+2)^x)
    (hSu:((j:ℝ)+1)^x/((j:ℝ)+2)^x+(j:ℝ)^x/((j:ℝ)+2)^x<=Su)
    (hP:0<=Pol β' (((j:ℝ)+1)^x/((j:ℝ)+2)^x) a2' (1/Su))
    (hF:0<F3 β' (((j:ℝ)+1)^x/((j:ℝ)+2)^x) a2' (1/Su)):Econd x j:=by
  have hj0:(0:ℝ)<j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hc0:0<((j:ℝ)+2)^x:=Real.rpow_pos_of_pos hN x
  set a1:=((j:ℝ)+1)^x/((j:ℝ)+2)^x with ha1def
  set a2:=(j:ℝ)^x/((j:ℝ)+2)^x with ha2def
  have ha1:0<a1:=div_pos (Real.rpow_pos_of_pos (by positivity) x) hc0
  have ha2p:0<a2:=div_pos (Real.rpow_pos_of_pos hj0 x) hc0
  have hbN:0<Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)];linarith)
  have hbn:0<=Real.log (((j:ℝ)+1)/j):=
    Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith)
  have hSu0:0<Su:=by linarith
  have hτ:0<1/Su:=by positivity
  have hY:0<=1-a1*(1/Su):=by
    rw [show 1-a1*(1/Su)=(Su-a1)/Su by field_simp]
    exact div_nonneg (by linarith) hSu0.le
  have hB':0<=1-(a1+a2')*(1/Su):=by
    rw [show 1-(a1+a2')*(1/Su)=(Su-(a1+a2'))/Su by field_simp]
    exact div_nonneg (by linarith) hSu0.le
  have hβ0:0<=β':=le_trans (div_nonneg hbn hbN.le) hβ
  have hG1:0<=Gam β' a1 a2' (1/Su):=by
    unfold F3 at hF
    exact Gam_of_Pol β' a1 a2' (1/Su) hβ0 ha1 ha2.le hY hτ hB' hP hF
  have hG:0<=Gam (Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))) a1 a2 (1/Su):=
    le_trans hG1 (Gam_mono _ _ a1 a2 a2' (1/Su) ha1.le hτ.le hY hβ ha2le)
  exact WCN107534E.econd_of_Sup x j hj Su hS
    (hU_of_Gam_Su _ _ a1 a2 Su hbN hbn ha1 ha2p hSu hG)
end WCO107534Pi
namespace WCO107534Pi
lemma gen_of_pol (β A B C:ℝ) (hβ:0<=β) (hA:0<=A) (hB:0<=B) (hB1:B<1) (hC:1<=C)
    (hP:0<=(C^2+B-β^2*A)^2-4*C^2*B)
    (hF3:0<C+Real.sqrt B-β*Real.sqrt A):0<=C-β*Real.sqrt A-Real.sqrt B:=by
  set a:=Real.sqrt A with ha
  set b:=Real.sqrt B with hb
  have ha0:0<=a:=Real.sqrt_nonneg _
  have hasq:a^2=A:=Real.sq_sqrt hA
  have hbsq:b^2=B:=Real.sq_sqrt hB
  have hb1:b<1:=by nlinarith [Real.sqrt_nonneg B]
  have hF2:0<C-b+β*a:=by nlinarith [mul_nonneg hβ ha0]
  have hF4:0<C+b+β*a:=by nlinarith [mul_nonneg hβ ha0,Real.sqrt_nonneg B]
  have hprod:0<(C-b+β*a)*(C+b-β*a)*(C+b+β*a):=by positivity
  have hfac:(C^2+B-β^2*A)^2-4*C^2*B=
      (C-β*a-b)*((C-b+β*a)*(C+b-β*a)*(C+b+β*a)):=by
    rw [ <-hasq,<-hbsq];ring
  rw [hfac] at hP
  by_contra hneg
  push_neg at hneg
  have:=mul_neg_of_neg_of_pos hneg hprod
  linarith
lemma Gam_split (β a1 a1l a1h a2 τ:ℝ) (hβ:0<=β) (hτ:0<=τ) (hl:a1l<=a1) (hh:a1<=a1h)
    :
    1+β*(1-a1h*τ)-β*Real.sqrt ((1+τ)*(1-a1l*τ))-Real.sqrt (1-(a1l+a2)*τ)
       <=Gam β a1 a2 τ:=by
  unfold Gam
  have h1:Real.sqrt ((1+τ)*(1-a1*τ))<=Real.sqrt ((1+τ)*(1-a1l*τ)):=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=1+τ) hτ) (sub_nonneg.2 hl)])
  have h2:Real.sqrt (1-(a1+a2)*τ)<=Real.sqrt (1-(a1l+a2)*τ):=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 hl) hτ])
  nlinarith [mul_nonneg hβ (mul_nonneg (sub_nonneg.2 hh) hτ),mul_le_mul_of_nonneg_left h1 hβ]
end WCO107534Pi
namespace WCP107534Band
noncomputable def Ur (s:ℝ):ℝ:=1-s/2-s*(1-s)/60
noncomputable def P1lo (s c:ℝ):ℝ:=1+c-s*c/2-s^2/12-s*(1-s)*c/12
noncomputable def U2 (s c:ℝ):ℝ:=2+2*c+c^2-s*c^2/2-s^2*c/6
  -s*(1-s)*c^2/12+7/48*s^3+5/24*s^2*c+s*(1-s)*c^2/20
noncomputable def Qb (s c:ℝ):ℝ:=2*P1lo s c^2-Ur s*U2 s c
noncomputable def PGb (s c:ℝ):ℝ:=
  -c^2*s^2/12+7*c^2*s/12-c^2+c*s^5/40-5*c*s^4/24+77*c*s^3/120-c*s^2/8-32*c*s/15+2*c-s^5/16+5*s^4/12-7*s^3/8+9*s^2/40+16*s/15
lemma bd_gS_le (x:ℝ) (hx1:-1<=x) (hx0:x<=0):
    0<=-24*x-(x-1-1-1)*(x-1-1)*(x-1)*x:=by
  refine WCM107534D4.bc1 1 (x+1) (-x) 4 [0,26,43,18,0] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma bd_g0B_le (x:ℝ) (hx1:-1<=x) (hx0:x<=0):
    0<=70-(12*x^2-36*x+22):=by
  refine WCM107534D4.bc1 1 (x+1) (-x) 2 [0,60,48] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma bd_g1B_le (x:ℝ) (hx1:-1<=x) (hx0:x<=0):
    0<=100-(-8*x^3+36*x^2-44*x+12):=by
  refine WCM107534D4.bc1 1 (x+1) (-x) 3 [0,140,220,88] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma bd_br_nonneg (x:ℝ) (hx1:-1<=x) (hx0:x<=0):
    0<=3*x^4-13*x^3+13*x^2+2*x-3+7*(x+1)^2:=by
  refine WCM107534D4.bc1 1 (x+1) (-x) 6 [24,69,62,13,0,8,4] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma bd_g0G_le (x:ℝ) (hx1:-1<=x) (hx0:x<=0):
    0<=4*(3*x^4-13*x^3+13*x^2+2*x-3+7*(x+1)^2)-2*(15*x^4-40*x^3+30*x-1):=by
  refine WCM107534D4.bc1 1 (x+1) (-x) 4 [48,192,176,68,18] (by norm_num) (by linarith) (by linarith) ?_
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma P1lo_nonneg (s c:ℝ) (hs0:0<=s) (hs1:s<=1) (hc:1<=c):
    0<=P1lo s c:=by
  refine WCM107534D4.bc2 12 s (1-s) 2 (c-1) 1 1 [[24,12],[41,17],[17,6]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [P1lo,WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma U2_nonneg (s c:ℝ) (hs0:0<=s) (hs1:s<=1) (hc:1<=c):
    0<=U2 s c:=by
  refine WCM107534D4.bc2 240 s (1-s) 3 (c-1) 1 2 [[1200,960,240],[3472,2624,592],[3362,2394,472],[1125,730,120]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [U2,WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma certQ (s c:ℝ) (hs0:0<=s) (hs1:s<=1) (hc:1<=c):
    0<=Qb s c:=by
  refine WCM107534D4.bc2 14400 s (1-s) 5 (c-1) 1 2 [[43200,57600,14400],[193680,232320,53520],[346272,372024,79992],[307322,296414,60432],[135615,118010,23160],[24050,18900,3600]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Qb,P1lo,Ur,U2,WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma certG (s c:ℝ) (hs0:0<=s) (hs1:s<=1) (hc:2<=c):
    0<=-PGb s c:=by
  refine WCM107534D4.bc2 240 s (1-s) 5 (c-2) 1 2 [[0,480,240],[208,2352,1060],[918,4718,1860],[1408,4688,1620],[894,2280,700],[199,432,120]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [PGb,WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma certK (s c:ℝ) (hs0:0<=s) (hs1:s<=1) (hc:1<=c) (hc2:c<=2):
    0<=11/30*(2-c)*Qb s c-PGb s c:=by
  refine WCM107534D4.bc2 432000 s (1-s) 5 (c-1) (2-c) 3 [[43200,288000,403200,0],[179280,1380480,2164320,374400],[316992,3030648,5245968,1652400],[392542,3664038,6470648,2534400],[256965,2161240,3768235,1609200],[61150,472400,809050,358200]] (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [Qb,P1lo,Ur,U2,PGb,WCM107534D4.bb2,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma Ur_nonneg (s:ℝ) (hs0:0<=s) (hs1:s<=1):0<=Ur s:=by
  have h:s*(1-s)<=1:=mul_le_one₀ hs1 (by linarith) (by linarith)
  unfold Ur
  linarith
lemma gS_nonneg (x:ℝ) (hx0:x<=0):0<=(x-1-1-1)*(x-1-1)*(x-1)*x:=by
  have e:(x-1-1-1)*(x-1-1)*(x-1)*x=(3-x)*(2-x)*(1-x)*(-x):=by
    ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
lemma exp_neg_one_ge:(11:ℝ)/30<=Real.exp (-1):=by
  have e1:Real.exp (-1)*Real.exp 1=1:=by rw [ <-Real.exp_add];norm_num
  have h:=Real.exp_one_lt_d9
  by_contra hlt
  have hlt':Real.exp (-1)<11/30:=not_le.mp hlt
  have h2:=mul_lt_mul_of_pos_right hlt' (Real.exp_pos 1)
  linarith [mul_lt_mul_of_pos_left h (by norm_num:(0:ℝ)<11/30)]
lemma kappa_bound (c:ℝ):11/30*(2-c)<=Real.exp (-c):=by
  rcases le_total c 2 with h | h
  · have e:Real.exp (-c)=Real.exp (-1)*Real.exp (1-c):=by
      rw [ <-Real.exp_add];congr 1;ring
    have h1:2-c<=Real.exp (1-c):=by linarith [Real.add_one_le_exp (1-c)]
    rw [e]
    calc 11/30*(2-c)<=Real.exp (-1)*(2-c):=
          mul_le_mul_of_nonneg_right exp_neg_one_ge (by linarith)
      _<=Real.exp (-1)*Real.exp (1-c):=mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · have h0:11/30*(2-c)<=0:=by linarith
    linarith [Real.exp_pos (-c)]
lemma band_alg (x L N y q w S A B:ℝ)
    (hs:0<x+1) (hx0:x<=0) (hc1:1<=(x+1)*L) (hN5:5<=N) (hy1:1<=y)
    (hw0:0<=w) (hNw:N*w=1) (hsq:(x+1)*q=1)
    (hκ:11/30*(2-(x+1)*L)*N<=y) (hS0:0<=S) (hB0:0<=B)
    (hMhi:S+1/2<=N*q-y*q+y/2+x*w/12-x*y/12)
    (hMlo:N*q-y*q+y/2+x*w/12-x*y/12
      -y*((x-1-1-1)*(x-1-1)*(x-1)*x)/480<=S+1/2)
    (hAhi:A<=N*q^2-y*q^2-y*q*L+y*L/2-w/12+y/12-x*y*L/12)
    (hBlo:2*N*q^3-2*y*q^3-2*y*q^2*L-y*q*L^2+y*L^2/2
      +y*L/6-x*y*L^2/12
      - y*((12*x^2-36*x+22)+(-8*x^3+36*x^2-44*x+12)*L
        +(x^4-6*x^3+11*x^2-6*x)*L^2)/480<=B)
    (hGhi:2*S-4*(x+1)*A+(x+1)^2*B+1<=
      2*y*L-(x+1)*y*L^2+y*(2-4*(x+1)*L+(x+1)^2*L^2)/2
      +(6*x+4)*w/12
      -y*(6*x+4+(-6*x^2-8*x-2)*L+(x^3+2*x^2+x)*L^2)/12
      - y*(2*(15*x^4-40*x^3+30*x-1)
        -4*(3*x^4-13*x^3+13*x^2+2*x-3+7*(x+1)^2)*((x+1)*L))
        /480):
    0<=(1+2*S)*A^2-S*(1+S)*B:=by
  have hx1:-1<=x:=by linarith
  have hs1:x+1<=1:=by linarith
  have hy0:0<y:=by linarith
  have hN0:0<N:=by linarith
  have hL0:0<=L:=by
    by_contra h
    have h':L<0:=not_le.mp h
    have:=mul_lt_mul_of_pos_left h' hs
    linarith only [this,hc1]
  have hw5:w<=1/5:=by
    have:=mul_le_mul_of_nonneg_right hN5 hw0
    linarith only [this,hNw]
  have hNq:N*((x+1)*q)=N:=by rw [hsq,mul_one]
  have hyq:y*((x+1)*q)=y:=by rw [hsq,mul_one]
  have hR0lo:0<=N-(x+1)*(S+1/2):=by
    have h1:=mul_le_mul_of_nonneg_left hMhi hs.le
    have hp:(x+1)*(-x)<=1:=mul_le_one₀ hs1 (by linarith only [hx0]) (by linarith only [hx1])
    have h2:0<=y*(1-(x+1)/2+(x+1)*x/12):=mul_nonneg hy0.le (by linarith only [hp,hs1])
    have h3:0<=(x+1)*(-x)*w:=mul_nonneg (mul_nonneg hs.le (by linarith only [hx0])) hw0
    linarith only [h1,h2,h3,hNq,hyq]
  have hR0hi:N-(x+1)*(S+1/2)<=y*Ur (x+1):=by
    have h1:=mul_le_mul_of_nonneg_left hMlo hs.le
    have h2:0<=(x+1)*(-x)*(y/5-w):=
      mul_nonneg (mul_nonneg hs.le (by linarith only [hx0])) (by linarith only [hy1,hw5])
    have h3:0<=(x+1)*y*(-24*x-(x-1-1-1)*(x-1-1)*(x-1)*x):=
      mul_nonneg (mul_nonneg hs.le hy0.le) (bd_gS_le x hx1 hx0)
    unfold Ur
    linarith only [h1,h2,h3,hNq,hyq]
  have hR1:y*P1lo (x+1) ((x+1)*L)<=N-(x+1)^2*A:=by
    have h1:=mul_le_mul_of_nonneg_left hAhi (sq_nonneg (x+1))
    have e1:N*((x+1)*q)^2=N:=by rw [hsq];ring
    have e2:y*((x+1)*q)^2=y:=by rw [hsq];ring
    have e3:y*L*(x+1)*((x+1)*q)=y*L*(x+1):=by rw [hsq];ring
    have h2:0<=(x+1)^2*w:=mul_nonneg (sq_nonneg _) hw0
    unfold P1lo
    linarith only [h1,e1,e2,e3,h2]
  have hR2:2*N-(x+1)^3*B<=y*U2 (x+1) ((x+1)*L):=by
    have h1:=mul_le_mul_of_nonneg_left hBlo (pow_nonneg hs.le 3)
    have e1:N*((x+1)*q)^3=N:=by rw [hsq];ring
    have e2:y*((x+1)*q)^3=y:=by rw [hsq];ring
    have e3:y*L*(x+1)*((x+1)*q)^2=y*L*(x+1):=by rw [hsq];ring
    have e4:y*L^2*(x+1)^2*((x+1)*q)=y*L^2*(x+1)^2:=by
      rw [hsq];ring
    have hs3:0<=(x+1)^3*y:=mul_nonneg (pow_nonneg hs.le 3) hy0.le
    have h2:0<=(x+1)^3*y*(70-(12*x^2-36*x+22)):=
      mul_nonneg hs3 (bd_g0B_le x hx1 hx0)
    have h3:0<=(x+1)^3*y*L*(100-(-8*x^3+36*x^2-44*x+12)):=
      mul_nonneg (mul_nonneg hs3 hL0) (bd_g1B_le x hx1 hx0)
    have h4:0<=(x+1)^3*y*L^2*
        (-24*x-(x-1-1-1)*(x-1-1)*(x-1)*x):=
      mul_nonneg (mul_nonneg hs3 (sq_nonneg L)) (bd_gS_le x hx1 hx0)
    unfold U2
    linarith only [h1,e1,e2,e3,e4,h2,h3,h4]
  have hGG:(x+1)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B)
       <=y*PGb (x+1) ((x+1)*L):=by
    have h1:=mul_le_mul_of_nonneg_left hGhi hs.le
    have h2:0<=(x+1)*w:=mul_nonneg hs.le hw0
    have h3:0<=(x+1)^2*(y/5-w):=mul_nonneg (sq_nonneg _) (by linarith only [hy1,hw5])
    unfold PGb
    linarith only [h1,h2,h3]
  have hident:(x+1)^4*(2*A^2-(S+1/2)*B)=
      -N*((x+1)*(2*(S+1/2)-4*(x+1)*A+(x+1)^2*B))
      +2*(N-(x+1)^2*A)^2
      -(N-(x+1)*(S+1/2))*(2*N-(x+1)^3*B):=by ring
  have hP1:=P1lo_nonneg (x+1) ((x+1)*L) hs.le hs1 hc1
  have hU2:=U2_nonneg (x+1) ((x+1)*L) hs.le hs1 hc1
  have hQ:=certQ (x+1) ((x+1)*L) hs.le hs1 hc1
  have hsq1:(y*P1lo (x+1) ((x+1)*L))^2<=(N-(x+1)^2*A)^2:=
    pow_le_pow_left₀ (mul_nonneg hy0.le hP1) hR1 2
  have hprod:(N-(x+1)*(S+1/2))*(2*N-(x+1)^3*B)<=
      (y*Ur (x+1))*(y*U2 (x+1) ((x+1)*L)):=by
    calc (N-(x+1)*(S+1/2))*(2*N-(x+1)^3*B)
         <=(N-(x+1)*(S+1/2))*(y*U2 (x+1) ((x+1)*L)):=
          mul_le_mul_of_nonneg_left hR2 hR0lo
      _<=(y*Ur (x+1))*(y*U2 (x+1) ((x+1)*L)):=
          mul_le_mul_of_nonneg_right hR0hi (mul_nonneg hy0.le hU2)
  have hGy:=mul_le_mul_of_nonneg_left hGG hN0.le
  have hkey:0<=y*Qb (x+1) ((x+1)*L)-N*PGb (x+1) ((x+1)*L):=by
    rcases le_total ((x+1)*L) 2 with hc2 | hc2
    · have hK:=certK (x+1) ((x+1)*L) hs.le hs1 hc1 hc2
      have h1:=mul_le_mul_of_nonneg_right hκ hQ
      have h2:=mul_nonneg hN0.le hK
      linarith only [h1,h2]
    · have hG:=certG (x+1) ((x+1)*L) hs.le hs1 hc2
      linarith only [mul_nonneg hy0.le hQ,mul_nonneg hN0.le hG]
  have eQ:2*(y*P1lo (x+1) ((x+1)*L))^2
      -(y*Ur (x+1))*(y*U2 (x+1) ((x+1)*L))=y^2*Qb (x+1) ((x+1)*L):=by
    unfold Qb;ring
  have hyk:=mul_nonneg hy0.le hkey
  have hD4:0<=(x+1)^4*(2*A^2-(S+1/2)*B):=by
    rw [hident]
    linarith only [hsq1,hprod,hGy,eQ,hyk]
  have hs4:0<(x+1)^4:=by positivity
  have hD:0<=2*A^2-(S+1/2)*B:=by
    by_contra h
    have h':=not_le.mp h
    have:=mul_neg_of_pos_of_neg hs4 h'
    linarith only [this,hD4]
  have hF:(1+2*S)*A^2-S*(1+S)*B
      =(S+1/2)*(2*A^2-(S+1/2)*B)+B/4:=by ring
  rw [hF]
  have:=mul_nonneg (by linarith only [hS0]:(0:ℝ)<=S+1/2) hD
  linarith only [this,hB0]
end WCP107534Band
namespace WCP107534Band
open Finset WCJ107534R3
lemma g0A_nonneg (x:ℝ) (hx0:x<=0):0<=-4*x^3+18*x^2-22*x+6:=by
  have h3:0<=(-x)^3:=pow_nonneg (by linarith) 3
  have h2:0<=x^2:=sq_nonneg x
  linarith only [h3,h2,hx0]
lemma g0B_nonneg (x:ℝ) (hx0:x<=0):0<=12*x^2-36*x+22:=by
  have h2:0<=x^2:=sq_nonneg x
  linarith only [h2,hx0]
lemma g1B_nonneg (x:ℝ) (hx0:x<=0):0<=-8*x^3+36*x^2-44*x+12:=by
  have h3:0<=(-x)^3:=pow_nonneg (by linarith) 3
  have h2:0<=x^2:=sq_nonneg x
  linarith only [h3,h2,hx0]
lemma gSp_nonneg (x:ℝ) (hx0:x<=0):0<=x^4-6*x^3+11*x^2-6*x:=by
  have h:=gS_nonneg x hx0
  linarith only [h]
set_option maxHeartbeats 4000000 in
theorem stripBand (n:ℕ) (hn:4<=n) (x:ℝ) (hx0:x<=0)
    (hc:1<=(x+1)*Real.log ((n:ℝ)+1)):0<=WCM107534W.Fnf n x:=by
  unfold WCM107534W.Fnf
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hn5:(5:ℝ)<=(n:ℝ)+1:=by
    have:(4:ℝ)<=n:=by exact_mod_cast hn
    linarith
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL] at hc ⊢
  have hL8:8/5<=L:=by
    rw [hL];exact le_trans log_five_ge (Real.log_le_log (by norm_num) hn5)
  have hL0:0<=L:=by linarith
  have hs:0<x+1:=by
    by_contra h
    have h':x+1<=0:=not_lt.mp h
    have:=mul_le_mul_of_nonneg_right h' hL0
    linarith
  have hxm1:-1<=x:=by linarith
  have hx1:x<=1:=by linarith
  have hexpL:Real.exp L=(n:ℝ)+1:=by rw [hL,Real.exp_log hN]
  obtain ⟨y,hy⟩:∃ y,y=Real.exp (-(x*L)):=⟨_,rfl⟩
  have hy0:0<y:=by rw [hy];exact Real.exp_pos _
  have hy1:1<=y:=by
    rw [hy];apply Real.one_le_exp
    have:=mul_nonneg (show (0:ℝ)<=-x by linarith) hL0
    linarith
  have hyN:y=Real.exp L*Real.exp (-((x+1)*L)):=by
    rw [hy,<-Real.exp_add];congr 1;ring
  obtain ⟨q,hq⟩:∃ q,q=1/(x+1):=⟨_,rfl⟩
  have hsq:(x+1)*q=1:=by rw [hq];field_simp
  set S:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L)) with hSdef
  set A:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k) with hAdef
  set B:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2 with hBdef
  have famS:∑ k∈Icc 1 n,fam x L x 1 0 0 k=S:=by
    rw [hSdef];apply sum_congr rfl;intro k _;simp only [fam];congr 1<;>ring_nf
  have famA:∑ k∈Icc 1 n,fam x L x 0 1 0 k=A:=by
    rw [hAdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famB:∑ k∈Icc 1 n,fam x L x 0 0 1 k=B:=by
    rw [hBdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*Real.log k-x*L=x*(Real.log k-L) by ring];ring
  have famG:∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k
      =2*S-4*(x+1)*A+(x+1)^2*B:=by
    rw [ <-famS,<-famA,<-famB,mul_sum,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib]
    apply sum_congr rfl;intro k _;simp only [fam];ring
  have hgS:=gS_nonneg x hx0
  have hM1:=em_fam_le x L n hx1 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 q 0 0 0
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by linear_combination-1*hsq) (by ring) (by ring)
    (le_refl 0) (fun v _ _=>by linarith only [hgS])
  have hM2:=em_fam_ge x L n hx1 hL 1 0 0 x 0 0 ((x-1)*x) 0 0 ((x-1-1)*(x-1)*x) 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x) 0 0 q 0 0
    ((x-1-1-1)*(x-1-1)*(x-1)*x)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by linear_combination-1*hsq) (by ring) (by ring)
    hgS (fun v _ _=>le_of_eq (by ring))
  have hg0A:=g0A_nonneg x hx0
  have hg1A:=gSp_nonneg x hx0
  have hA1:=em_fam_le x L n hx1 hL 0 1 0 (-1) x 0 (1-2*x) (x^2-x) 0
    (-3*x^2+6*x-2) (x^3-3*x^2+2*x) 0
    (-4*x^3+18*x^2-22*x+6) (x^4-6*x^3+11*x^2-6*x) 0
    (q^2) q 0 0
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by linear_combination (-q)*hsq)
    (by linear_combination-1*hsq) (by ring)
    (le_refl 0) (fun v hv0 _=>by
      have h2:=mul_nonneg hg1A hv0
      linarith only [hg0A,h2])
  have hg0B:=g0B_nonneg x hx0
  have hg1B:=g1B_nonneg x hx0
  have hB2:=em_fam_ge x L n hx1 hL 0 0 1 0 (-2) x 2 (2-4*x) (x^2-x)
    (6*x-6) (-6*x^2+12*x-4) (x^3-3*x^2+2*x)
    (12*x^2-36*x+22) (-8*x^3+36*x^2-44*x+12)
    (x^4-6*x^3+11*x^2-6*x)
    (2*q^3) (2*q^2) q
    ((12*x^2-36*x+22)+(-8*x^3+36*x^2-44*x+12)*L
      +(x^4-6*x^3+11*x^2-6*x)*L^2)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by linear_combination (-2*q^2)*hsq)
    (by linear_combination (-2*q)*hsq) (by linear_combination-1*hsq)
    (by
      have h1:=mul_nonneg hg1B hL0
      have h2:=mul_nonneg hg1A (sq_nonneg L)
      linarith only [hg0B,h1,h2])
    (fun v hv0 hv1=>by
      have h1:=mul_nonneg hg1B (by linarith only [hv1]:(0:ℝ)<=L-v)
      have h2:=mul_nonneg (mul_nonneg hg1A (by linarith only [hv1]:(0:ℝ)<=L-v))
        (by linarith only [hv0,hL0]:(0:ℝ)<=L+v)
      linarith only [h1,h2])
  have hbr:=bd_br_nonneg x hxm1 hx0
  have hg0G:=bd_g0G_le x hxm1 hx0
  have hG1:=em_fam_le x L n hx1 hL 2 (-4*(x+1)) ((x+1)^2)
    (6*x+4) (-6*x^2-8*x-2) (x^3+2*x^2+x)
    (12*x^2+6*x-2) (-8*x^3-6*x^2+4*x+2) (x^4+x^3-x^2-x)
    (20*x^3-12*x^2-18*x+2) (-10*x^4+8*x^3+18*x^2-4*x-4)
    (x^5-x^4-3*x^3+x^2+2*x)
    (2*(15*x^4-40*x^3+30*x-1))
    (-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3))
    (x*(x-1)*(x-2)*(x-3)*(x+1)^2)
    0 (-2) (x+1)
    (2*(15*x^4-40*x^3+30*x-1)
      -4*(3*x^4-13*x^3+13*x^2+2*x-3+7*(x+1)^2)*((x+1)*L))
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by
      have h1:=mul_nonneg hbr (by linarith only [hc]:(0:ℝ)<=(x+1)*L-1)
      linarith only [hg0G,h1])
    (fun v hv0 hv1=>by
      have f1:=mul_nonneg (mul_nonneg hs.le hbr) (by linarith only [hv1]:(0:ℝ)<=L-v)
      have f2:=mul_nonneg (pow_nonneg hs.le 3) hv0
      have f3:=mul_nonneg (mul_nonneg hgS (sq_nonneg (x+1))) (sq_nonneg v)
      linarith only [f1,f2,f3])
  rw [famS] at hM1 hM2
  rw [famA] at hA1
  rw [famB] at hB2
  rw [famG] at hG1
  rw [ <-hy] at hM1 hM2 hA1 hB2 hG1
  obtain ⟨N,hNdef⟩:∃ N,N=(n:ℝ)+1:=⟨_,rfl⟩
  rw [ <-hNdef] at hM1 hM2 hA1 hB2 hG1 hN hn5 hexpL
  obtain ⟨w,hw⟩:∃ w,w=1/N:=⟨_,rfl⟩
  have hNw:N*w=1:=by rw [hw];field_simp
  have hw0:0<=w:=by rw [hw];positivity
  have hdivw:∀ t:ℝ,t/N=t*w:=fun t=>by rw [hw];ring
  have hS0:0<=S:=sum_nonneg (fun k _=>(Real.exp_pos _).le)
  have hB0:0<=B:=sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hκ:11/30*(2-(x+1)*L)*N<=y:=by
    have hk:=mul_le_mul_of_nonneg_left (kappa_bound ((x+1)*L)) hN.le
    rw [hyN,hexpL]
    linarith only [hk]
  have hMhi:S+1/2<=N*q-y*q+y/2+x*w/12-x*y/12:=by
    have e:=hdivw x
    linarith only [hM1,e]
  have hMlo:N*q-y*q+y/2+x*w/12-x*y/12
      -y*((x-1-1-1)*(x-1-1)*(x-1)*x)/480<=S+1/2:=by
    have e:=hdivw x
    linarith only [hM2,e]
  have hAhi:A<=N*q^2-y*q^2-y*q*L+y*L/2-w/12+y/12
      -x*y*L/12:=by
    have e:=hdivw (-1)
    linarith only [hA1,e]
  have hBlo:2*N*q^3-2*y*q^3-2*y*q^2*L-y*q*L^2+y*L^2/2
      +y*L/6-x*y*L^2/12
      - y*((12*x^2-36*x+22)+(-8*x^3+36*x^2-44*x+12)*L
        +(x^4-6*x^3+11*x^2-6*x)*L^2)/480<=B:=by
    have e:=hdivw 0
    linarith only [hB2,e]
  have hGhi:2*S-4*(x+1)*A+(x+1)^2*B+1<=
      2*y*L-(x+1)*y*L^2+y*(2-4*(x+1)*L+(x+1)^2*L^2)/2
      +(6*x+4)*w/12
      -y*(6*x+4+(-6*x^2-8*x-2)*L+(x^3+2*x^2+x)*L^2)/12
      - y*(2*(15*x^4-40*x^3+30*x-1)
        -4*(3*x^4-13*x^3+13*x^2+2*x-3+7*(x+1)^2)*((x+1)*L))
        /480:=by
    have e:=hdivw (6*x+4)
    linarith only [hG1,e]
  exact band_alg x L N y q w S A B hs hx0 hc hn5 hy1 hw0 hNw hsq hκ hS0 hB0
    hMhi hMlo hAhi hBlo hGhi
end WCP107534Band
namespace WCP107534K
open Finset
lemma pointwise_up (x c l:ℝ) (hx:-1<=x) (hl:0<=l):
    Real.exp (-(x*l))*(l*(l-c))<=
      Real.exp (-((x+1)*c))*(Real.exp l*(l*(l-c))):=by
  have hsplit:Real.exp (-(x*l))=Real.exp (-((x+1)*l))*Real.exp l:=by
    rw [ <-Real.exp_add];congr 1;ring
  rw [hsplit,mul_assoc]
  have hx1:0<=x+1:=by linarith
  rcases le_total c l with h | h
  · have hE:Real.exp (-((x+1)*l))<=Real.exp (-((x+1)*c)):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hx1 (sub_nonneg.2 h)])
    have h0:0<=Real.exp l*(l*(l-c)):=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hl (by linarith))
    exact mul_le_mul_of_nonneg_right hE h0
  · have hE:Real.exp (-((x+1)*c))<=Real.exp (-((x+1)*l)):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hx1 (sub_nonneg.2 h)])
    have h0:Real.exp l*(l*(l-c))<=0:=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonneg_of_nonpos hl (by linarith))
    exact mul_le_mul_of_nonpos_right hE h0
lemma pointwise_down (x x1 t l:ℝ) (hx:x<=x1):
    Real.exp ((x1-x)*t)*(Real.exp (-(x1*l))*(l-t))<=Real.exp (-(x*l))*(l-t):=by
  have hsplit:Real.exp (-(x*l))=Real.exp ((x1-x)*l)*Real.exp (-(x1*l)):=by
    rw [ <-Real.exp_add];congr 1;ring
  rw [hsplit,mul_assoc]
  have hd:0<=x1-x:=by linarith
  rcases le_total t l with h | h
  · have hE:Real.exp ((x1-x)*t)<=Real.exp ((x1-x)*l):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd (sub_nonneg.2 h)])
    exact mul_le_mul_of_nonneg_right hE (mul_nonneg (Real.exp_pos _).le (by linarith))
  · have hE:Real.exp ((x1-x)*l)<=Real.exp ((x1-x)*t):=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd (sub_nonneg.2 h)])
    exact mul_le_mul_of_nonpos_right hE
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
variable (n:ℕ) (L:ℝ)
noncomputable def kS (x:ℝ):ℝ:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))
noncomputable def kA (x:ℝ):ℝ:=∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)
noncomputable def kB (x:ℝ):ℝ:=
  ∑ k∈Icc 1 n,Real.exp (x*(Real.log k-L))*(L-Real.log k)^2
lemma w_eq (x:ℝ) (k:ℕ):Real.exp (x*(Real.log k-L))=Real.exp (-(x*(L-Real.log k))):=by
  congr 1;ring
lemma K1_transfer (κ:ℝ) (hl:∀ k∈Icc 1 n,0<=L-Real.log k)
    (h1:kB n L (-1)<=κ*L*kA n L (-1)) (x:ℝ) (hx:-1<=x):
    kB n L x<=κ*L*kA n L x:=by
  have key:kB n L x-κ*L*kA n L x<=
      Real.exp (-((x+1)*(κ*L)))*(kB n L (-1)-κ*L*kA n L (-1)):=by
    have eL:kB n L x-κ*L*kA n L x=∑ k∈Icc 1 n,
        Real.exp (-(x*(L-Real.log k)))*((L-Real.log k)*((L-Real.log k)-κ*L)):=by
      unfold kB kA;rw [mul_sum,<-sum_sub_distrib]
      apply sum_congr rfl;intro k _;rw [w_eq];ring
    have eR:kB n L (-1)-κ*L*kA n L (-1)=∑ k∈Icc 1 n,
        Real.exp (L-Real.log k)*((L-Real.log k)*((L-Real.log k)-κ*L)):=by
      unfold kB kA;rw [mul_sum,<-sum_sub_distrib]
      apply sum_congr rfl;intro k _
      rw [show Real.exp (-1*(Real.log k-L))=Real.exp (L-Real.log k) by congr 1;ring];ring
    rw [eL,eR,mul_sum]
    exact sum_le_sum fun k hk=>pointwise_up x (κ*L) (L-Real.log k) hx (hl k hk)
  have hE:0<Real.exp (-((x+1)*(κ*L))):=Real.exp_pos _
  have:Real.exp (-((x+1)*(κ*L)))*(kB n L (-1)-κ*L*kA n L (-1))<=0:=
    mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
  linarith
lemma mean_transfer (x x1:ℝ) (hx:x<=x1) (hS1:0<kS n L x1):
    kA n L x1*kS n L x<=kA n L x*kS n L x1:=by
  set t:=kA n L x1/kS n L x1 with ht
  have h0:kA n L x1-t*kS n L x1=0:=by rw [ht];field_simp;ring
  have key:Real.exp ((x1-x)*t)*(kA n L x1-t*kS n L x1)<=kA n L x-t*kS n L x:=by
    have eL:Real.exp ((x1-x)*t)*(kA n L x1-t*kS n L x1)=∑ k∈Icc 1 n,
        Real.exp ((x1-x)*t)*(Real.exp (-(x1*(L-Real.log k)))*((L-Real.log k)-t)):=by
      unfold kA kS;rw [mul_sum,<-sum_sub_distrib,mul_sum]
      apply sum_congr rfl;intro k _;rw [w_eq];ring
    have eR:kA n L x-t*kS n L x=∑ k∈Icc 1 n,
        Real.exp (-(x*(L-Real.log k)))*((L-Real.log k)-t):=by
      unfold kA kS;rw [mul_sum,<-sum_sub_distrib]
      apply sum_congr rfl;intro k _;rw [w_eq];ring
    rw [eL,eR]
    exact sum_le_sum fun k _=>pointwise_down x x1 t (L-Real.log k) hx
  rw [h0,mul_zero] at key
  have:t*kS n L x<=kA n L x:=by linarith
  rw [ht,div_mul_eq_mul_div,div_le_iff₀ hS1] at this
  linarith
lemma S_anti (x x1:ℝ) (hx:x<=x1) (hl:∀ k∈Icc 1 n,0<=L-Real.log k):
    kS n L x1<=kS n L x:=by
  unfold kS
  apply sum_le_sum;intro k hk
  rw [w_eq,w_eq]
  exact Real.exp_le_exp.mpr (by nlinarith [hl k hk])
theorem F_of_K (κ:ℝ) (hκ:0<=κ) (hL:0<=L) (hl:∀ k∈Icc 1 n,0<=L-Real.log k)
    (x1:ℝ) (hS1:0<kS n L x1)
    (h1:kB n L (-1)<=κ*L*kA n L (-1))
    (h2:κ*L*kS n L x1*(1+kS n L x1)<=kA n L x1*(1+2*kS n L x1))
    (x:ℝ) (hx0:-1<=x) (hx1:x<=x1):
    0<=(1+2*kS n L x)*kA n L x^2-kS n L x*(1+kS n L x)*kB n L x:=by
  have hB:=K1_transfer n L κ hl h1 x hx0
  have hm:=mean_transfer n L x x1 hx1 hS1
  have hSS:=S_anti n L x x1 hx1 hl
  set S:=kS n L x;set A:=kA n L x;set B:=kB n L x
  set S1:=kS n L x1;set A1:=kA n L x1
  have hS:0<S:=by linarith
  have hA1:0<=A1:=by
    have:0<=κ*L*S1*(1+S1):=by positivity
    exact (mul_nonneg_iff_of_pos_right (by positivity:(0:ℝ)<1+2*S1)).mp (le_trans this h2)
  have hA:0<=A:=by
    have:0<=A1*S:=mul_nonneg hA1 hS.le
    exact (mul_nonneg_iff_of_pos_right hS1).mp (le_trans this hm)
  have hK:κ*L*S*(1+S)<=A*(1+2*S):=by
    have e1:κ*L*S1*(1+S1)*(S*(1+2*S))<=A1*(1+2*S1)*(S*(1+2*S)):=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have e2:A1*S*((1+2*S1)*(1+2*S))<=A*S1*((1+2*S1)*(1+2*S)):=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have e3:(1+S)*(1+2*S1)<=(1+S1)*(1+2*S):=by nlinarith
    have e4:κ*L*S*S1*((1+S)*(1+2*S1))<=κ*L*S*S1*((1+S1)*(1+2*S)):=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have hpos:0<S1*(1+2*S1):=by positivity
    have:(κ*L*S*(1+S))*(S1*(1+2*S1))<=(A*(1+2*S))*(S1*(1+2*S1)):=by
      linarith [e1,e2,e4]
    exact le_of_mul_le_mul_right this hpos
  have h3:S*(1+S)*B<=S*(1+S)*(κ*L*A):=mul_le_mul_of_nonneg_left hB (by positivity)
  have h4:0<=A*(A*(1+2*S)-κ*L*S*(1+S)):=mul_nonneg hA (by linarith)
  linarith [h3,h4]
end WCP107534K
namespace WCP107534S23
open Finset WCJ107534R3 Real
lemma harm (n:ℕ):∑ k∈Icc 1 n,(1:ℝ)/k<=1+log (n+1):=by
  have h:=harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  simp only [one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  ·simp
  ·linarith [log_le_log (by exact_mod_cast hn:(0:ℝ)<n) (by linarith:(n:ℝ)<=n+1)]
def nx (a:ℝ) (c:ℝ×ℝ×ℝ):ℝ×ℝ×ℝ:=(a*c.1-c.2.1,a*c.2.1-2*c.2.2,a*c.2.2)
noncomputable def fP (x L a:ℝ) (c:ℝ×ℝ×ℝ) (t:ℝ):ℝ:=fam x L a c.1 c.2.1 c.2.2 t
def gv (x:ℝ) (c:ℝ×ℝ×ℝ) (v:ℝ):ℝ:=
  (fun g:ℝ×ℝ×ℝ=>g.1+g.2.1*v+g.2.2*v^2) (nx (x-1-1-1) (nx (x-1-1) (nx (x-1) (nx x c))))
noncomputable def bq (x L N:ℝ) (c d:ℝ×ℝ×ℝ):ℝ:=
  N *d.1-exp (-(x*L))*(d.1+d.2.1*L+d.2.2*L^2)+exp (-(x*L))*(c.1+c.2.1*L
    +c.2.2*L^2)/2+((nx x c).1/N-exp (-(x*L))*((nx x c).1+(nx x c).2.1*L+(nx x c).2.2*L^2))/12
noncomputable def eT (x L:ℝ) (n:ℕ) (c d:ℝ×ℝ×ℝ):ℝ:=
  (∑ k∈Icc 1 n,fP x L x c k)+c.1/2-bq x L (n+1) c d
lemma em3 (x L:ℝ) (n:ℕ) (hx:x<=3) (hL:L=log (n+1)) (c d:ℝ×ℝ×ℝ) (γ1 γ2:ℝ)
    (hd:c=nx (x+1) d) (h1:γ1<=0) (h2:0<=γ2) (hγ:∀ v,0<=v->v<=L->γ1<=gv x c v∧gv x c v<=γ2):
    -(exp (-(x*L))*γ2)*(1+L)/720<=eT x L n c d∧eT x L n c d<=-(exp (-(x*L))*γ1)*(1+L)/720:=by
  simp only [eT,bq]
  have hN:(0:ℝ)<n+1:=by positivity
  set y:=exp (-(x*L)) with hy
  have hy0:0<y:=Real.exp_pos _
  have fd:∀ a a' (e:ℝ×ℝ×ℝ),a'=a-1->∀ t,1<=t->HasDerivAt (fP x L a e) (fP x L a' (nx a e) t) t:=by
    intro a a' e ha t ht;subst ha;exact fam_deriv x L a e.1 e.2.1 e.2.2 t (by linarith)
  set g:=nx (x-1-1-1) (nx (x-1-1) (nx (x-1) (nx x c))) with hg
  have key:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),y*γ1/k<=fP x L (x-1-1-1-1) g t∧
      fP x L (x-1-1-1-1) g t<=y*γ2/k:=by
    intro k hk t ht
    have hk1:(1:ℝ)<=k:=by exact_mod_cast (mem_Icc.mp hk).1
    have hkn:(k:ℝ)<=n:=by exact_mod_cast (mem_Icc.mp hk).2
    have ht0:0<t:=by linarith [ht.1]
    have hlt:log k<=log t:=Real.log_le_log (by linarith) ht.1
    have hv0:0<=L-log t:=by
      rw [hL];linarith [Real.log_le_log ht0 (show t<=n+1 by linarith [ht.2])]
    have hE:exp ((x-1-1-1-1)*log t-x*L)<=y/k:=by
      rw [le_div_iff₀ (by positivity),<-Real.exp_log (by linarith:(0:ℝ)<k),<-Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [mul_nonneg (sub_nonneg.2 hx) (le_trans (Real.log_nonneg hk1) hlt)]
    have hE0:=Real.exp_pos ((x-1-1-1-1)*log t-x*L)
    obtain ⟨g1',g2'⟩:=hγ _ hv0 (by linarith [Real.log_nonneg hk1])
    simp only [gv] at g1' g2'
    rw [ <-hg] at g1' g2'
    simp only [fP,fam]
    rw [show y*γ1/k=y/k*γ1 by ring,show y*γ2/k=y/k*γ2 by ring]
    exact ⟨by linarith [mul_le_mul_of_nonpos_right hE h1,mul_le_mul_of_nonneg_left g1' hE0.le],
      by linarith [mul_le_mul_of_nonneg_right hE h2,mul_le_mul_of_nonneg_left g2' hE0.le]⟩
  obtain ⟨hs1,hs2⟩:=em_sum (fP x L x c) (fP x L (x-1) (nx x c)) (fP x L (x-1-1) (nx (x-1) (nx x c)))
    (fP x L (x-1-1-1) (nx (x-1-1) (nx (x-1) (nx x c))))
    (fP x L (x-1-1-1-1) g) (fP x L (x+1) d)
    (by subst hd;exact fd _ _ _ (by ring)) (fd _ _ _ rfl) (fd _ _ _ rfl) (fd _ _ _ rfl) (fd _ _ _ rfl)
    (fun k=>y*γ1/k) (fun k=>y*γ2/k) n (fun k hk t ht=>(key k hk t ht).1)
    (fun k hk t ht=>(key k hk t ht).2)
  have hc:∑ k∈Icc 1 n,(1:ℝ)/k<=1+L:=by rw [hL];exact harm n
  have hms:∀ γ:ℝ,∑ k∈Icc 1 n,y*γ/k=y*γ*∑ k∈Icc 1 n,(1:ℝ)/k:=fun γ=>by
    rw [mul_sum];exact sum_congr rfl fun k _=>by ring
  rw [hms] at hs1 hs2
  have hexpL:exp L=n+1:=by rw [hL,Real.exp_log hN]
  have v1:fP x L x c (n+1)=c.1:=by simp only [fP];rw [fam_top x L x _ _ _ _ hL];simp
  have v2:fP x L (x+1) d (n+1)=(n+1)*d.1:=by
    simp only [fP];rw [fam_top x L (x+1) _ _ _ _ hL,show x+1-x=1 by ring,one_mul,hexpL]
  have v3:fP x L (x-1) (nx x c) (n+1)=(nx x c).1/(n+1):=by
    simp only [fP];rw [fam_top x L (x-1) _ _ _ _ hL,show x-1-x=-1 by ring,neg_one_mul,Real.exp_neg,hexpL]
    ring
  have v4:∀ a e,fP x L a e 1=exp (-(x*L))*(e.1+e.2.1*L+e.2.2*L^2):=fun a e=>fam_one x L a _ _ _
  rw [v1,v2,v3,v4,v4,v4,<-hy] at hs1 hs2
  have k1:=mul_le_mul_of_nonneg_left hc (mul_nonneg hy0.le h2)
  have k2:=mul_le_mul_of_nonpos_left hc (mul_nonpos_of_nonneg_of_nonpos hy0.le h1)
  constructor<;>linarith
lemma bp (x:ℝ) (h2:2<=x) (h3:x<=3) (i j:ℕ):0<=(x-2)^i*(3-x)^j:=
  mul_nonneg (pow_nonneg (by linarith) i) (pow_nonneg (by linarith) j)
lemma gM (x v:ℝ) (h2:2<=x) (h3:x<=3):-1<=gv x (1,0,0) v∧gv x (1,0,0) v<=0:=by
  have a:=mul_nonneg (mul_nonneg (bp x h2 h3 1 1) (by linarith:(0:ℝ)<=x-1)) (by linarith:(0:ℝ)<=x)
  simp only [gv,nx]
  constructor<;>linarith [sq_nonneg (x^2-3*x+1)]
lemma gB (x L v:ℝ) (h2:2<=x) (h3:x<=3) (hv0:0<=v) (hvL:v<=L):
    -(2+12*L+L^2)<=gv x (0,0,1) v∧gv x (0,0,1) v<=22+5*L:=by
  have q:0<=2*x^2-3*x+2:=by linarith [sq_nonneg (x-1)]
  have u5:0<=8*x^3-36*x^2+44*x-7:=by
    linarith [bp x h2 h3 0 4,bp x h2 h3 2 2,bp x h2 h3 3 1,bp x h2 h3 4 0]
  have a0:=mul_nonneg (by linarith:(0:ℝ)<=x-1) (by linarith:(0:ℝ)<=x-2)
  have a1:=mul_nonneg (mul_nonneg (sub_nonneg.2 h3) q) hv0
  have a2:=mul_nonneg (sq_nonneg (x^2-3*x+1)) (sq_nonneg v)
  have a3:=mul_nonneg (sub_nonneg.2 hvL) (by linarith:0<=L+v)
  have a4:=mul_nonneg u5 hv0
  have a5:=mul_nonneg (mul_nonneg (bp x h2 h3 1 1) (mul_nonneg (by linarith:(0:ℝ)<=x)
    (by linarith:(0:ℝ)<=x-1))) (sq_nonneg v)
  have a6:=mul_nonneg (by linarith:(0:ℝ)<=x) (sub_nonneg.2 h3)
  simp only [gv,nx]
  constructor<;>linarith
noncomputable def GP (x L:ℝ):ℝ:=42*(3-x)+192*(x-2)^3*(L-8/5)+-(x*(x-1)*(x-2)*(x-3)*(x+1)^2)*(L-8/5)^2
lemma gC (x:ℝ) (h2:2<=x) (h3:x<=3):0<=-(x*(x-1)*(x-2)*(x-3)*(x+1)^2):=by
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (bp x h2 h3 1 1) (by linarith:(0:ℝ)<=x-1))
    (by linarith:(0:ℝ)<=x)) (sq_nonneg (x+1))]
lemma gGn (x L:ℝ) (h2:2<=x) (h3:x<=3) (hL8:8/5<=L):0<=GP x L:=by
  unfold GP
  have:=mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=192) (pow_nonneg (by linarith:(0:ℝ)<=x-2) 3))
    (by linarith:0<=L-8/5)
  linarith [mul_nonneg (gC x h2 h3) (sq_nonneg (L-8/5))]
lemma gG (x L v:ℝ) (h2:2<=x) (h3:x<=3) (hL8:8/5<=L) (hv0:0<=v) (hvL:v<=L):
    -GP x L<=gv x (2,-4*(x+1),(x+1)^2) v∧gv x (2,-4*(x+1),(x+1)^2) v<=448+60*L:=by
  obtain ⟨g0,e0⟩:∃ g,g=2*(15*x^4-40*x^3+30*x-1):=⟨_,rfl⟩
  obtain ⟨g1,e1⟩:∃ g,g=-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3):=⟨_,rfl⟩
  obtain ⟨g2,e2⟩:∃ g,g=x*(x-1)*(x-2)*(x-3)*(x+1)^2:=⟨_,rfl⟩
  have e:gv x (2,-4*(x+1),(x+1)^2) v=g0+g1*v+g2*v^2:=by
    rw [e0,e1,e2];simp only [gv,nx];ring
  rw [e]
  have hc:0<=-g2:=by rw [e2];exact gC x h2 h3
  have hu:0<=L-8/5:=by linarith
  have hp:GP x L=42*(3-x)+192*(x-2)^3*(L-8/5)+-g2*(L-8/5)^2:=by rw [GP,e2]
  have hg:=gGn x L h2 h3 hL8
  have hb:=mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=192) (pow_nonneg (by linarith:(0:ℝ)<=x-2) 3)) hu
  have u1:0<=g0+42*(3-x):=by rw [e0];linarith [bp x h2 h3 1 3,bp x h2 h3 2 2,bp x h2 h3 3 1,bp x h2 h3 4 0]
  have u2:0<=g0+8/5*g1+64/25*g2+42*(3-x):=by rw [e0,e1,e2];linarith [bp x h2 h3 0 6,bp x h2 h3 1 5,bp x h2 h3 2 4,bp x h2 h3 3 3,bp x h2 h3 4 2,bp x h2 h3 5 1,bp x h2 h3 6 0]
  have u3:0<=g1+16/5*g2+192*(x-2)^3:=by rw [e1,e2];linarith [bp x h2 h3 0 6,bp x h2 h3 1 5,bp x h2 h3 2 4,bp x h2 h3 3 3,bp x h2 h3 4 2,bp x h2 h3 5 1]
  have u4:0<=448-g0:=by rw [e0];linarith [bp x h2 h3 0 4,bp x h2 h3 1 3,bp x h2 h3 2 2,bp x h2 h3 3 1]
  have u5:0<=60-g1:=by rw [e1];linarith [bp x h2 h3 0 6,bp x h2 h3 1 5,bp x h2 h3 3 3,bp x h2 h3 4 2,bp x h2 h3 5 1,bp x h2 h3 6 0]
  have H0:0<=g0+GP x L:=by rw [hp];linarith [mul_nonneg hc (sq_nonneg (L-8/5))]
  have H1:0<=g0+g1*L+g2*L^2+GP x L:=by rw [hp];linarith [mul_nonneg u3 hu]
  have hL0:0<L:=by linarith
  have h4:0<=L*(g0+g1*v+g2*v^2+GP x L):=by
    rw [show L*(g0+g1*v+g2*v^2+GP x L)=(L-v)*(g0+GP x L)
      +v*(g0+g1*L+g2*L^2+GP x L)+-g2*(L*v*(L-v)) by ring]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) H0) (mul_nonneg hv0 H1))
      (mul_nonneg hc (mul_nonneg (mul_nonneg hL0.le hv0) (by linarith)))
  have h5:=(mul_nonneg_iff_of_pos_left hL0).mp h4
  exact ⟨by linarith,by linarith [mul_nonneg u5 hv0,mul_nonneg hc (sq_nonneg v)]⟩
section
open Lean.Grind.CommRing
def mo:List ℕ->ℕ->Expr
  | [],_=>.num 1
  | e::es,i=>.mul (.pow (.var i) e) (mo es (i+1))
def pl:List (ℤ×List ℕ)->Expr
  | []=>.num 0
  | (c,es)::t=>.add (.mul (.num c) (mo es 0)) (pl t)
def cx (x nu lam kap mu:ℝ):Lean.RArray ℝ:=
  .branch 2 (.branch 1 (.leaf x) (.leaf nu)) (.branch 3 (.leaf lam) (.branch 4 (.leaf kap) (.leaf mu)))
def rr:ℕ->Expr
  | 0=>.natCast 1
  | 1=>.mul (.natCast 8) (.var 2)
  | 2=>.mul (.natCast 25) (.var 3)
  | _=>.mul (.natCast 20) (.var 4)
def pp:ℕ->ℕ
  | 0=>1
  | 1=>3
  | 2=>14
  | _=>27
def aa (a j:ℕ):Expr:=
  if j<4 then .mul (.pow (.mul (.natCast 5) (.var 1)) a) (rr j)
  else .sub (.natCast (pp (j-4))) (.mul (.pow (.mul (.natCast 5) (.var 1)) a) (rr (j-4)))
def cs (m:ℕ):List ℕ->Expr
  | []=>.natCast 0
  | n ::t=>.add (.mul (.natCast (n/(48*(m+1)))) (.mul (.mul (.pow (.sub (.var 0) (.natCast 2))
      (n/48 %(m+1))) (.pow (.sub (.natCast 3) (.var 0)) (m-n/48 %(m+1)))) (aa (n/8 %6) (n %8))))
      (cs m t)
def A0E:Expr:=pl [(-714420000000000,[2,2]),(-1190700000000000,[1,2]),(-476280000000000,[0,2]),(940800000000000,[])]
def hx:List ℤ->Expr
  | []=>.num 0
  | c::t=>.add (.num c) (.mul (.var 0) (hx t))
def lf:ℕ->List (List ℤ)->Expr
  | _,[]=>.num 0
  | i,c::t=>.add (.mul (hx c) (.var i)) (lf (i+1) t)
def DE:Expr:=.add (.add (.add (.mul (.num (-313600000000)) (lf 1 [[76590,-101826,46144,-8320,0,256,-64],[29190,-59706,26264,-2720,0,-64,16],[-47400,55770,-22855,3850,0,-220,55],[0,150,25,-250,0,100,-25]])) (.mul (.mul (.mul (.num (-79380000000)) (.add (.var 0) (.num 1))) (.pow (.var 1) 2)) (lf 1 [[76590,-101826,46144,-8320,0,256,-64],[29190,-59706,26264,-2720,0,-64,16],[-47400,55770,-22855,3850,0,-220,55],[0,150,25,-250,0,100,-25]]))) (.mul (.mul (.num 1960000000000) (.pow (.var 1) 2)) (lf 1 [[-1462,-1528,-132,-88,-22],[-1347,-2508,-882,372,93],[-365,-800,-270,340,115,-60]]))) (.mul (.mul (.mul (.num (-612500)) (.pow (.var 1) 2)) (hx [654561,1970244,1983366,674244,6561])) (lf 1 [[10],[250],[101],[5]]))
def tE:Expr:=.add (.sub (.natCast 3) (.var 0)) (.mul (.sub (.var 0) (.natCast 2)) (.var 1))
set_option maxRecDepth 20000 in
lemma rP (c:Lean.RArray ℝ):(Expr.add A0E (.mul tE DE)).denote c=(cs 8 [37641179783088028,24848983230750021,1319516399597782,47700608886023,98761420800000020,134120448000000008,134628480000000001,175714903690371360,7528235956617684,4969796646150077,263903279919630,9540121777279,281041152472080076,178141307485050069,9129653480808070,474662434050071,833223283200000068,26925696000000057,1179934801920000056,761844787200000049,19020718080000054,3048192000000055,1087104315200182320,56208230494416132,35628261497010125,1825930696161726,94932486810127,902625392534544124,540185282768250117,27207043437026998,2001513999618119,3031370044416000116,152368957440000105,3804143616000110,609638400000111,4226663669760000104,1597151001600000097,91608330240000102,21845376000000103,3257146783977065376,180525078506908980,108037056553650173,5441408687405550,400302799923775,1610275874898096172,894123299893950165,47254725671267686,4543646259222167,6228454030848000164,319430200320000153,18321666048000158,4369075200000159,8353942732800000152,1316141568000000145,193594060800000150,61810560000000151,6109194714513843600,322055174979619428,178824659978790221,9450945134253726,908729251844623,1715044551558912220,867058782760800213,54408101519600854,5863167211104215,7876148797440000212,263228313600000201,38718812160000206,12362112000000207,10088296243200000200,187463808000000197,244668211200000198,86365440000000199,7126571635109134176,343008910311782676,173411756552160269,10881620303920398,1172633442221071,1083807285216768268,488119120574400261,42745491444418822,4149097598016263,6208344092160000260,37492761600000253,48933642240000254,17273088000000255,7539249070080000248,1090372147200000245,205597163520000246,59609088000000247,3222769619328634608,216761457043353924,97623824114880317,8549098288884030,829819519603519,373022975582208316,145563817996800309,20824864728514870,1370918255616311,2911723766784000308,218074429440000301,41119432704000302,11921817600000303,3238561751040000296,711143193600000293,107946639360000294,16257024000000295,1042783670864904480,74604595116441972,29112763599360365,4164972945703278,274183651123567,53192229285888364,17275882176000357,4632673198326118,114179175936359,706142126592000356,142228638720000349,21589327872000350,3251404800000351,614515507200000344,154441728000000341,26011238400000342,500440111764590928,10638445857178020,3455176435200413,926534639665566,22835835187615,58159503360000404,30888345600000397,5202247680000398,148177564651856256]).denote c:=
  Expr.eq_of_toPoly_eq _ _ _ (by decide+kernel)
lemma rA (c:Lean.RArray ℝ):A0E.denote c=(cs 2 [32920473600000020,102554726400000000,89159616000000068,181790784000000048,60354201600000116,75120998400000096]).denote c:=
  Expr.eq_of_toPoly_eq _ _ _ (by decide+kernel)
lemma certW (x nu lam kap mu w:ℝ) (h2:2<=x) (h3:x<=3) (hn0:0<=nu) (hn1:nu<=1/5)
    (hl0:0<=lam) (hl1:lam<=3/8) (hk0:0<=kap) (hk1:kap<=14/25) (hm0:0<=mu)
    (hm1:mu<=27/20) (hw0:0<=w) (hwt:w<=3-x+(x-2)*nu):
    0<=A0E.denote (cx x nu lam kap mu)+w*DE.denote (cx x nu lam kap mu):=by
  set c:=cx x nu lam kap mu
  have hr:∀ j,0<=(rr j).denote c∧(rr j).denote c<=pp j:=fun j=>match j with
    | 0=>⟨Nat.cast_nonneg 1,le_rfl⟩
    | 1=>⟨mul_nonneg (Nat.cast_nonneg 8) hl0,show (8:ℕ)*lam<=((3:ℕ):ℝ) by push_cast;linarith⟩
    | 2=>⟨mul_nonneg (Nat.cast_nonneg 25) hk0,show (25:ℕ)*kap<=((14:ℕ):ℝ) by push_cast;linarith⟩
    | _+3=>⟨mul_nonneg (Nat.cast_nonneg 20) hm0,show (20:ℕ)*mu<=((27:ℕ):ℝ) by push_cast;linarith⟩
  have h5:(0:ℝ)<=(5:ℕ)*nu:=mul_nonneg (Nat.cast_nonneg 5) hn0
  have h51:((5:ℕ):ℝ)*nu<=1:=by push_cast;linarith
  have ha:∀ a j,0<=(aa a j).denote c:=fun a j=>by
    unfold aa;split_ifs
    ·exact mul_nonneg (pow_nonneg h5 a) (hr j).1
    ·exact sub_nonneg.2 (le_trans (mul_le_of_le_one_left (hr _).1 (pow_le_one₀ h5 h51)) (hr _).2)
  have hx2:(0:ℝ)<=x-(2:ℕ):=by push_cast;linarith
  have hx3:(0:ℝ)<=(3:ℕ)-x:=by push_cast;linarith
  have hc:∀ m l,0<=(cs m l).denote c:=fun m l=>by
    induction l with
    | nil=>exact Nat.cast_nonneg 0
    | cons n t ih=>exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
        (pow_nonneg hx2 _) (pow_nonneg hx3 _)) (ha _ _))) ih
  have h0:0<=A0E.denote c:=by rw [rA];exact hc 2 _
  have h1:0<=(Expr.add A0E (.mul tE DE)).denote c:=by rw [rP];exact hc 8 _
  change 0<=A0E.denote c+((3:ℕ)-x+(x-(2:ℕ))*nu)*DE.denote c at h1
  push_cast at h1
  generalize A0E.denote c=a at h0 h1 ⊢
  generalize DE.denote c=d at h1 ⊢
  rcases eq_or_lt_of_le (by linarith [mul_nonneg (by linarith:(0:ℝ)<=x-2) hn0]:0<=3-x+(x-2)*nu)
    with ht | ht
  ·rw [show w=0 by linarith];linarith
  · refine (mul_nonneg_iff_of_pos_left ht).mp ?_
    rw [show (3-x+(x-2)*nu)*(a+w*d)=(3-x+(x-2)*nu-w)*a
      +w*(a+(3-x+(x-2)*nu)*d) by ring]
    exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hw0 h1)
lemma dA (c:Lean.RArray ℝ) (a b:Expr):(Expr.add a b).denote c=a.denote c+b.denote c:=rfl
lemma dM (c:Lean.RArray ℝ) (a b:Expr):(Expr.mul a b).denote c=a.denote c*b.denote c:=rfl
lemma dP (c:Lean.RArray ℝ) (a:Expr) (k:ℕ):(Expr.pow a k).denote c=a.denote c^k:=rfl
lemma dN (c:Lean.RArray ℝ) (k:ℤ):(Expr.num k).denote c=k:=denoteInt_eq k
lemma dV (x nu lam kap mu:ℝ):(Expr.var 0).denote (cx x nu lam kap mu)=x∧
    (Expr.var 1).denote (cx x nu lam kap mu)=nu∧(Expr.var 2).denote (cx x nu lam kap mu)=lam∧
    (Expr.var 3).denote (cx x nu lam kap mu)=kap∧(Expr.var 4).denote (cx x nu lam kap mu)=mu:=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end
noncomputable def QG (x L:ℝ):ℝ:=-(x-3)*(x-2)*(x+1)/12*L^2+(x^2/2-4*x/3+1/6)*L
  +(2/3-x/2)+GP x L*(1+L)/720
noncomputable def pz (x:ℝ):ℝ:=1/2-1/(x+1)-x/12
noncomputable def Qp (L:ℝ):ℝ:=L^2/100+L/20+(2+12*L+L^2)*(1+L)/720
noncomputable def BP (x L:ℝ):ℝ:=L^2*pz x+L*(1/6-2/(x+1)^2)-2/(x+1)^3
lemma pfs (x L:ℝ) (h2:2<=x) (h3:x<=3) (hL0:0<=L):0<=pz x∧pz x<=1/100∧
    BP x L<=L^2/100+L/20:=by
  have hs:0<x+1:=by linarith
  have hs':=hs.ne'
  have e:pz x=(x-2)*(3-x)/(12*(x+1)):=by unfold pz;field_simp;ring
  have p0:0<=pz x:=by rw [e];exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have p1:pz x<=1/100:=by rw [e,div_le_iff₀ (by linarith)];nlinarith [sq_nonneg (x-5/2)]
  have p2:2/16<=2/(x+1)^2:=div_le_div_of_nonneg_left (by norm_num) (pow_pos hs 2) (by nlinarith)
  have p3:0<=2/(x+1)^3:=div_nonneg (by norm_num) (pow_nonneg hs.le 3)
  refine ⟨p0,p1,?_⟩
  unfold BP
  linarith [mul_le_mul_of_nonneg_left p1 (sq_nonneg L),mul_le_mul_of_nonneg_left (show 1/6-2/(x+1)^2<=1/20 by linarith) hL0]
lemma chord (x L:ℝ) (h2:2<=x) (h3:x<=3):exp (L*(2-x))<=3-x+(x-2)*exp (-L):=by
  have h:=convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-L)) (show (0:ℝ)<=3-x by linarith)
    (show (0:ℝ)<=x-2 by linarith) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rwa [show (x-2)*-L=L*(2-x) by ring] at h
lemma Lb (L N:ℝ) (hL:exp L=N) (hL0:0<=L) (k:ℕ) (hk:0<k):(L/k)^k*2.7182818283^k<=N:=by
  have hk':(0:ℝ)<k:=by exact_mod_cast hk
  have h1:L/k<=exp (L/k-1):=by linarith [Real.add_one_le_exp (L/k-1)]
  have e:exp (L/k-1)^k*exp 1^k=N:=by
    rw [ <-mul_pow,<-Real.exp_add,<-Real.exp_nat_mul,<-hL];congr 1;field_simp;ring
  rw [ <-e]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 k) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k)
    (by positivity) (by positivity)
set_option maxHeartbeats 1600000 in
lemma assemble (x N L y S A B:ℝ) (h2:2<=x) (h3:x<=3) (hN5:5<=N) (hL8:8/5<=L)
    (hy0:0<=y) (hch:N^2*y<=3-x+(x-2)/N) (hl:L<=3/8*N) (hk:L^2<=14/25*N)
    (hm:L^3<=27/20*N) (hS0:0<=S)
    (hM:N/(x+1)+y*pz x+x/(12*N)<=S+1/2∧
      S+1/2<=N/(x+1)+y*(pz x+(1+L)/720)+x/(12*N))
    (hB:2*N/(x+1)^3+y*(BP x L-(22+5*L)*(1+L)/720)<=B∧
      B<=2*N/(x+1)^3+y*(BP x L+(2+12*L+L^2)*(1+L)/720))
    (hG:2*S-4*(x+1)*A+(x+1)^2*B+2/2<=(6*x+4)/(12*N)+y*QG x L):
    0<=(1+2*S)*A^2-S*(1+S)*B:=by
  obtain ⟨hMl,hMu⟩:=hM
  obtain ⟨hBl,hBu⟩:=hB
  have hNp:0<N:=by linarith only [hN5]
  have hs:0<x+1:=by linarith only [h2]
  have hL0:0<=L:=by linarith only [hL8]
  have hFeq:(1+2*S)*A^2-S*(1+S)*B=(S+1/2)*(2*(N/(x+1)^2-A)^2)
      -N/(x+1)^3*((S+1/2)*(2*S-4*(x+1)*A+(x+1)^2*B+2/2))
      -(S+1/2)*((S+1/2-N/(x+1))*(B-2*N/(x+1)^3))+B/4:=by
    field_simp;ring
  obtain ⟨nu,hnu⟩:∃ nu:ℝ,nu=1/N:=⟨_,rfl⟩
  obtain ⟨w,hw⟩:∃ w:ℝ,w=N^2*y:=⟨_,rfl⟩
  obtain ⟨p0,p1,hBP⟩:=pfs x L h2 h3 hL0
  have n0:0<nu:=by rw [hnu];exact one_div_pos.mpr hNp
  have hb:∀ a b,a<=b*N->nu*a<=b:=fun a b h=>by
    rw [hnu,div_mul_eq_mul_div,one_mul,div_le_iff₀ hNp];exact h
  have n1:nu<=1/5:=by simpa using hb 1 (1/5) (by linarith only [hN5])
  have hy:y=nu^2*w:=by
    rw [hnu,hw,one_div,inv_pow,<-mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hNp.ne'),one_mul]
  have w0:0<=w:=by rw [hw];exact mul_nonneg (sq_nonneg N) hy0
  have wt:w<=3-x+(x-2)*nu:=by
    rw [hw,hnu];linarith only [hch,show (x-2)/N=(x-2)*(1/N) by ring]
  have w1:w<=1:=by linarith only [wt,h2,mul_le_mul_of_nonneg_left n1 (by linarith only [h2]:(0:ℝ)<=x-2)]
  have l1:=hb L (3/8) hl
  have l0:0<=nu*L:=mul_nonneg n0.le hL0
  have hMh:S+1/2<=N/(x+1)+nu*(81/320):=by
    have i1:=mul_le_mul n1 (show pz x+1/720<=1/100+1/720 by linarith only [p1])
      (by linarith only [p0]) (by norm_num)
    have i2:=mul_le_mul_of_nonneg_right w1 (add_nonneg (mul_nonneg n0.le (by linarith only [p0]))
      (div_nonneg l0 (by norm_num)):0<=nu*(pz x+1/720)+nu*L/720)
    have i3:=mul_le_mul_of_nonneg_left (show w*(nu*(pz x+1/720)+nu*L/720)<=
      1/5*(1/100+1/720)+3/8/720 by linarith only [i1,i2,l1]) n0.le
    have i4:=mul_le_mul_of_nonneg_left h3 n0.le
    have e:x/(12*N)=nu*x/12:=by rw [hnu];ring
    rw [hy] at hMu
    linarith only [hMu,i3,i4,e,n0]
  have hQp:0<=Qp L:=by unfold Qp;linarith only [hL0,sq_nonneg L,pow_nonneg hL0 3]
  have hQ0:=mul_nonneg hy0 hQp
  have hBh:B-2*N/(x+1)^3<=y*Qp L:=by
    unfold Qp;linarith only [hBu,mul_le_mul_of_nonneg_left hBP hy0]
  have hGW:0<=(6*x+4)/(12*N)+y*QG x L:=by
    have q1:=mul_nonneg hy0 (add_nonneg (mul_nonneg (by linarith only [mul_nonneg (bp x h2 h3 1 1) hs.le]:
      0<=-(x-3)*(x-2)*(x+1)/12) (sq_nonneg L)) (div_nonneg (mul_nonneg (gGn x L h2 h3 hL8)
      (by linarith only [hL0]:(0:ℝ)<=1+L)) (by norm_num:(0:ℝ)<=720)))
    have q2:=mul_nonneg hy0 (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (by linarith only [h2]:(0:ℝ)<=3*x-2) (by linarith only [h2]:(0:ℝ)<=x-2))
      (by norm_num:(0:ℝ)<=6)) hL0) (by linarith only [h3]:(0:ℝ)<=(3-x)/2))
    have a:=mul_le_mul_of_nonneg_left (mul_le_mul w1 l1 l0 zero_le_one) n0.le
    have b:=mul_le_mul_of_nonneg_left (mul_le_mul w1 n1 n0.le zero_le_one) n0.le
    have c:=mul_le_mul_of_nonneg_left (show 3/16+1/6<=(6*x+4)/12 by linarith only [h2]) n0.le
    have e:(6*x+4)/(12*N)=nu*((6*x+4)/12):=by rw [hnu];ring
    unfold QG
    rw [hy] at q1 q2 ⊢
    linarith only [q1,q2,a,b,c,e]
  have hM0:0<=S+1/2:=by linarith only [hS0]
  have hr0:N/(x+1)<=S+1/2:=by
    linarith only [hMl,mul_nonneg hy0 p0,div_nonneg (by linarith only [h2]:(0:ℝ)<=x) (by linarith only [hNp]:(0:ℝ)<=12*N)]
  have hq2:=(mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hBh (sub_nonneg.2 hr0)).trans
    (mul_le_mul_of_nonneg_right (show S+1/2-N/(x+1)<=nu*(81/320) by linarith only [hMh]) hQ0))
    hM0).trans (mul_le_mul_of_nonneg_right hMh (mul_nonneg (mul_nonneg n0.le (by norm_num)) hQ0))
  have hq4:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hG hM0).trans
    (mul_le_mul_of_nonneg_right hMh hGW)) (div_nonneg hNp.le (pow_nonneg hs.le 3))
  obtain ⟨R,hR⟩:∃ R:ℝ,R=(2*N/(x+1)^3+y*(BP x L-(22+5*L)*(1+L)/720))/4
      -N/(x+1)^3*((N/(x+1)+nu*(81/320))*((6*x+4)/(12*N)+y*QG x L))
      -(N/(x+1)+nu*(81/320))*(nu*(81/320)*(y*Qp L)):=⟨_,rfl⟩
  have hFR:R<=(1+2*S)*A^2-S*(1+S)*B:=by
    rw [hFeq,hR];linarith only [hq2,hq4,mul_nonneg hM0 (by positivity:(0:ℝ)<=2*(N/(x+1)^2-A)^2),hBl]
  have hc:=certW x nu (nu*L) (nu*L^2) (nu*L^3) w h2 h3 n0.le n1 l0 l1
    (mul_nonneg n0.le (sq_nonneg L)) (hb _ _ hk) (mul_nonneg n0.le (pow_nonneg hL0 3)) (hb _ _ hm) w0 wt
  have hext:0<=(x+1)^4*(w*(nu^2*(1/25-nu^2)*(nu*Qp L))):=
    mul_nonneg (pow_nonneg hs.le 4) (mul_nonneg w0 (mul_nonneg (mul_nonneg (sq_nonneg nu)
      (by linarith only [mul_le_mul n1 n1 n0.le (by norm_num:(0:ℝ)<=1/5)])) (mul_nonneg n0.le hQp)))
  have key:1411200000000000*4*nu*(x+1)^4*R=A0E.denote (cx x nu (nu*L) (nu*L^2) (nu*L^3))
      +w*DE.denote (cx x nu (nu*L) (nu*L^2) (nu*L^3))
      +1411200000000000*4*(81/320)^2*((x+1)^4*(w*(nu^2*(1/25-nu^2)*(nu*Qp L)))):=by
    obtain ⟨d0,d1,d2,d3,d4⟩:=dV x nu (nu*L) (nu*L^2) (nu*L^3)
    simp only [A0E,DE,pl,mo,hx,lf,dA,dM,dP,dN,d0,d1,d2,d3,d4]
    push_cast
    have:=n0.ne'
    rw [hR,show N=1/nu by rw [hnu,one_div_one_div],hy]
    unfold BP QG GP Qp pz
    field_simp
    ring
  have hR0:0<=R:=(mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (by norm_num) n0) (pow_pos hs 4)
    :(0:ℝ)<1411200000000000*4*nu*(x+1)^4)).mp (by linarith only [key,hc,hext])
  linarith only [hFR,hR0]
theorem strip23 (n:ℕ) (hn:4<=n) (x:ℝ) (h2:2<=x) (h3:x<=3):0<=WCM107534W.Fnf n x:=by
  unfold WCM107534W.Fnf
  have hN:(0:ℝ)<n+1:=by positivity
  have hn5:(5:ℝ)<=n+1:=by
    have:(4:ℝ)<=n:=by exact_mod_cast hn
    linarith
  obtain ⟨L,hL⟩:∃ L,L=log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL]
  have hL8:8/5<=L:=by rw [hL];exact le_trans log_five_ge (Real.log_le_log (by norm_num) hn5)
  have hL0:0<=L:=by linarith
  have hE:exp L=n+1:=by rw [hL,Real.exp_log hN]
  have hch:((n:ℝ)+1)^2*exp (-(x*L))<=3-x+(x-2)/(n+1):=by
    have h:=chord x L h2 h3
    rw [Real.exp_neg,hE] at h
    rw [ <-hE,sq,<-Real.exp_add,<-Real.exp_add,show L+L+-(x*L)=L*(2-x) by ring,hE]
    linarith [show (x-2)*((n:ℝ)+1)⁻¹=(x-2)/(n+1) by ring]
  have l1:=Lb L _ hE hL0 1 one_pos
  have l2:=Lb L _ hE hL0 2 two_pos
  have l3:=Lb L _ hE hL0 3 three_pos
  norm_num at l1 l2 l3
  have hl:L<=3/8*(n+1):=by linarith
  have hk:L^2<=14/25*(n+1):=by linarith
  have hm:L^3<=27/20*(n+1):=by linarith
  set S:=∑ k∈Icc 1 n,exp (x*(log k-L)) with hSdef
  set A:=∑ k∈Icc 1 n,exp (x*(log k-L))*(L-log k) with hAdef
  set B:=∑ k∈Icc 1 n,exp (x*(log k-L))*(L-log k)^2 with hBdef
  have fS:∑ k∈Icc 1 n,fam x L x 1 0 0 k=S:=by
    rw [hSdef];apply sum_congr rfl;intro k _;simp only [fam];congr 1<;>ring_nf
  have fA:∑ k∈Icc 1 n,fam x L x 0 1 0 k=A:=by
    rw [hAdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*log k-x*L=x*(log k-L) by ring];ring
  have fB:∑ k∈Icc 1 n,fam x L x 0 0 1 k=B:=by
    rw [hBdef];apply sum_congr rfl;intro k _;simp only [fam]
    rw [show x*log k-x*L=x*(log k-L) by ring];ring
  have fG:∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k=2*S-4*(x+1)*A+(x+1)^2*B:=by
    rw [ <-fS,<-fA,<-fB,mul_sum,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib]
    apply sum_congr rfl;intro k _;simp only [fam];ring
  have hs:x+1≠0:=(by linarith:(0:ℝ)<x+1).ne'
  have hd1:((1:ℝ),(0:ℝ),(0:ℝ))=nx (x+1) (1/(x+1),0,0):=by
    simp only [nx,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>first | (field_simp;ring1) | field_simp
  have hd2:((0:ℝ),(0:ℝ),(1:ℝ))=nx (x+1) (2/(x+1)^3,2/(x+1)^2,1/(x+1)):=by
    simp only [nx,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>first | (field_simp;ring1) | field_simp
  refine assemble x (n+1) L _ S A B h2 h3 hn5 hL8 (exp_pos _).le hch hl hk hm
    (sum_nonneg fun k _=>(exp_pos _).le) ?_ ?_ ?_
  · obtain ⟨a,b⟩:=em3 x L n h3 hL (1,0,0) (1/(x+1),0,0) (-1) 0 hd1 (by norm_num) le_rfl
      (fun v _ _=>gM x v h2 h3)
    simp only [eT,bq,nx,fP,fS] at a b
    unfold pz
    exact ⟨(le_of_eq (by first | ring1 | (field_simp;ring1))).trans (le_sub_iff_add_le.mp a),(sub_le_iff_le_add.mp b).trans (le_of_eq (by first | ring1 | (field_simp;ring1)))⟩
  · obtain ⟨a,b⟩:=em3 x L n h3 hL (0,0,1) (2/(x+1)^3,2/(x+1)^2,1/(x+1))
      (-(2+12*L+L^2)) (22+5*L) hd2
      (by linarith only [sq_nonneg L,hL0]) (by linarith only [hL0]) (fun v h0 h1=>gB x L v h2 h3 h0 h1)
    simp only [eT,bq,nx,fP,fB] at a b
    unfold BP pz
    exact ⟨le_trans (le_of_eq (by first | ring1 | (field_simp;ring1))) ((le_sub_iff_add_le.mp a).trans (le_of_eq (by ring1))),
      le_trans (le_of_eq (by ring1)) ((sub_le_iff_le_add.mp b).trans (le_of_eq (by first | ring1 | (field_simp;ring1))))⟩
  · have b:=(em3 x L n h3 hL (2,-4*(x+1),(x+1)^2) (0,-2,x+1) (-GP x L) (448+60*L)
      (by simp only [nx,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>ring) (by linarith only [gGn x L h2 h3 hL8])
      (by linarith only [hL0]) (fun v h0 h1=>gG x L v h2 h3 hL8 h0 h1)).2
    simp only [eT,bq,nx,fP,fG] at b
    unfold QG
    exact (sub_le_iff_le_add.mp b).trans (le_of_eq (by first | ring1 | (field_simp;ring1)))
end WCP107534S23
namespace WCP107534Fill
theorem slot_23 (n:ℕ) (hn:4<=n) (x:ℝ) (hx2:2<=x) (hx3:x<=3):
    0<=WCM107534W.Fnf n x:=
  WCP107534S23.strip23 n hn x hx2 hx3
end WCP107534Fill
namespace WCP107534C
open Set Finset
lemma slope_bounds (f g:ℝ->ℝ) (a b:ℝ) (hf:∀ t∈Icc a b,HasDerivAt f (g t) t)
    (hg:MonotoneOn g (Icc a b)) (s t:ℝ) (hs:a<=s) (hst:s<=t) (ht:t<=b):
    (t-s)*g s<=f t-f s∧f t-f s<=(t-s)*g t:=by
  rcases eq_or_lt_of_le hst with h | h
  ·subst h;simp
  · have hc:ContinuousOn f (Icc s t):=fun u hu=>
      (hf u ⟨by linarith [hu.1],by linarith [hu.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨c,hc1,hc2⟩:=exists_hasDerivAt_eq_slope f g h hc
      (fun u hu=>hf u ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    have hpos:0<t-s:=by linarith
    have e:f t-f s=(t-s)*g c:=by rw [hc2];field_simp
    have h1:g s<=g c:=hg ⟨hs,by linarith⟩ ⟨by linarith [hc1.1],by linarith [hc1.2]⟩ hc1.1.le
    have h2:g c<=g t:=hg ⟨by linarith [hc1.1],by linarith [hc1.2]⟩ ⟨by linarith,ht⟩ hc1.2.le
    constructor
    ·rw [e];exact mul_le_mul_of_nonneg_left h1 hpos.le
    ·rw [e];exact mul_le_mul_of_nonneg_left h2 hpos.le
lemma trap_cell (F f g:ℝ->ℝ) (a b:ℝ) (hab:a<=b)
    (hF:∀ t∈Icc a b,HasDerivAt F (f t) t) (hf:∀ t∈Icc a b,HasDerivAt f (g t) t)
    (hg:MonotoneOn g (Icc a b)):
    F b-F a<=(b-a)*(f a+f b)/2:=by
  have hder:∀ t∈Icc a b,HasDerivAt (fun t=>(t-a)*(f a+f t)/2-(F t-F a))
      ((f a+f t)/2+(t-a)*g t/2-f t) t:=by
    intro t ht
    have h1:HasDerivAt (fun t=>t-a) 1 t:=(hasDerivAt_id t).sub_const a
    have h2:HasDerivAt (fun t=>f a+f t) (g t) t:=(hf t ht).const_add (f a)
    have h3:=((h1.mul h2).div_const 2).sub ((hF t ht).sub_const (F a))
    exact h3.congr_deriv (by ring)
  have hmono:MonotoneOn (fun t=>(t-a)*(f a+f t)/2-(F t-F a)) (Icc a b):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    ·exact fun t ht=>(hder t ht).continuousAt.continuousWithinAt
    · intro t ht;rw [interior_Icc] at ht
      exact (hder t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt
    · intro t ht;rw [interior_Icc] at ht
      have:=(slope_bounds f g a b hf hg a t le_rfl ht.1.le ht.2.le).2
      linarith
  have h:=hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  simp only [sub_self,zero_mul,zero_div] at h
  linarith
lemma mid_cell (F f g:ℝ->ℝ) (a b:ℝ) (hab:a<=b)
    (hF:∀ t∈Icc a b,HasDerivAt F (f t) t) (hf:∀ t∈Icc a b,HasDerivAt f (g t) t)
    (hg:MonotoneOn g (Icc a b)):
    (b-a)*f ((a+b)/2)<=F b-F a:=by
  set m:=(a+b)/2 with hm
  set H:=(b-a)/2 with hH
  have hH0:0<=H:=by rw [hH];linarith
  have memp:∀ h∈Icc 0 H,m+h∈Icc a b:=fun h hh=>
    ⟨by rw [hm];linarith [hh.1],by rw [hm];linarith [hh.2,hH]⟩
  have memm:∀ h∈Icc 0 H,m-h∈Icc a b:=fun h hh=>
    ⟨by rw [hm];linarith [hh.2,hH],by rw [hm];linarith [hh.1]⟩
  have hder:∀ h∈Icc 0 H,HasDerivAt (fun h=>F (m+h)-F (m-h)-2*h*f m)
      (f (m+h)+f (m-h)-2*f m) h:=by
    intro h hh
    have d1:HasDerivAt (fun h=>F (m+h)) (f (m+h)) h:=
      ((hF (m+h) (memp h hh)).comp h ((hasDerivAt_id h).const_add m)).congr_deriv (by simp)
    have d2:HasDerivAt (fun h=>F (m-h)) (-f (m-h)) h:=
      ((hF (m-h) (memm h hh)).comp h ((hasDerivAt_id h).const_sub m)).congr_deriv (by simp)
    have d3:HasDerivAt (fun h=>2*h*f m) (2*f m) h:=by
      have:=((hasDerivAt_id h).const_mul 2).mul_const (f m)
      simpa using this
    exact ((d1.sub d2).sub d3).congr_deriv (by ring)
  have hmono:MonotoneOn (fun h=>F (m+h)-F (m-h)-2*h*f m) (Icc 0 H):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H)
    ·exact fun h hh=>(hder h hh).continuousAt.continuousWithinAt
    · intro h hh;rw [interior_Icc] at hh
      exact (hder h ⟨hh.1.le,hh.2.le⟩).hasDerivWithinAt
    · intro h hh;rw [interior_Icc] at hh
      have hp:=memp h ⟨hh.1.le,hh.2.le⟩
      have hq:=memm h ⟨hh.1.le,hh.2.le⟩
      have hma:a<=m:=by rw [hm];linarith
      have hmb:m<=b:=by rw [hm];linarith
      have s1:=(slope_bounds f g a b hf hg m (m+h) hma (by linarith [hh.1]) hp.2).1
      have s2:=(slope_bounds f g a b hf hg (m-h) m hq.1 (by linarith [hh.1]) hmb).2
      have e1:m+h-m=h:=by ring
      have e2:m-(m-h)=h:=by ring
      rw [e1] at s1;rw [e2] at s2
      linarith
  have h:=hmono ⟨le_rfl,hH0⟩ ⟨hH0,le_rfl⟩ hH0
  have e0:m+H=b:=by rw [hm,hH];ring
  have e1:m-H=a:=by rw [hm,hH];ring
  simp only [add_zero,sub_zero,mul_zero,zero_mul,sub_self] at h
  rw [e0,e1] at h
  have e2:2*H=b-a:=by rw [hH];ring
  rw [ <-e2];linarith
lemma trap_sum (F f g:ℝ->ℝ) (p q:ℕ) (hpq:p<=q)
    (hF:∀ t∈Icc (p:ℝ) q,HasDerivAt F (f t) t) (hf:∀ t∈Icc (p:ℝ) q,HasDerivAt f (g t) t)
    (hg:MonotoneOn g (Icc (p:ℝ) q)):
    F q-F p+(f p+f q)/2<=∑ k∈Finset.Icc p q,f k:=by
  induction q,hpq using Nat.le_induction with
  | base=>simp
  | succ r hpr ih=>
    have hsub:Icc (p:ℝ) r⊆Icc (p:ℝ) (r+1:ℕ):=by
      push_cast;exact Set.Icc_subset_Icc le_rfl (by linarith)
    have ih':=ih (fun t ht=>hF t (hsub ht)) (fun t ht=>hf t (hsub ht)) (hg.mono hsub)
    have hsub2:Icc (r:ℝ) (r+1:ℕ)⊆Icc (p:ℝ) (r+1:ℕ):=by
      apply Set.Icc_subset_Icc (by exact_mod_cast hpr) le_rfl
    have hc:=trap_cell F f g r (r+1:ℕ) (by push_cast;linarith)
      (fun t ht=>hF t (hsub2 ht)) (fun t ht=>hf t (hsub2 ht)) (hg.mono hsub2)
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast at hc ⊢
    nlinarith
lemma mid_sum (F f g:ℝ->ℝ) (p q:ℕ) (hpq:p<=q)
    (hF:∀ t∈Icc ((p:ℝ)-1/2) (q+1/2),HasDerivAt F (f t) t)
    (hf:∀ t∈Icc ((p:ℝ)-1/2) (q+1/2),HasDerivAt f (g t) t)
    (hg:MonotoneOn g (Icc ((p:ℝ)-1/2) (q+1/2))):
    ∑ k∈Finset.Icc p q,f k<=F ((q:ℝ)+1/2)-F ((p:ℝ)-1/2):=by
  induction q,hpq using Nat.le_induction with
  | base=>
    simp only [Finset.Icc_self,Finset.sum_singleton]
    have hc:=mid_cell F f g ((p:ℝ)-1/2) ((p:ℝ)+1/2) (by linarith) hF hf hg
    have e:((p:ℝ)-1/2+((p:ℝ)+1/2))/2=p:=by ring
    rw [e] at hc;linarith
  | succ r hpr ih=>
    have hsub:Icc ((p:ℝ)-1/2) (r+1/2)⊆Icc ((p:ℝ)-1/2) ((r+1:ℕ)+1/2):=by
      push_cast;exact Set.Icc_subset_Icc le_rfl (by linarith)
    have ih':=ih (fun t ht=>hF t (hsub ht)) (fun t ht=>hf t (hsub ht)) (hg.mono hsub)
    have hsub2:Icc ((r:ℝ)+1/2) ((r+1:ℕ)+1/2)⊆
        Icc ((p:ℝ)-1/2) ((r+1:ℕ)+1/2):=by
      have hpr':(p:ℝ)<=r:=by exact_mod_cast hpr
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have hc:=mid_cell F f g ((r:ℝ)+1/2) ((r+1:ℕ)+1/2) (by push_cast;linarith)
      (fun t ht=>hF t (hsub2 ht)) (fun t ht=>hf t (hsub2 ht)) (hg.mono hsub2)
    have e:((r:ℝ)+1/2+((r+1:ℕ)+1/2))/2=((r+1:ℕ):ℝ):=by push_cast;ring
    rw [e] at hc
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e2:((r+1:ℕ):ℝ)+1/2-((r:ℝ)+1/2)=1:=by push_cast;ring
    rw [e2,one_mul] at hc
    linarith
end WCP107534C
namespace WCP107534KE
open Finset WCJ107534R3 WCP107534C
lemma mono_of_deriv (g g':ℝ->ℝ) (a b:ℝ) (hd:∀ t∈Set.Icc a b,HasDerivAt g (g' t) t)
    (hn:∀ t∈Set.Icc a b,0<=g' t):MonotoneOn g (Set.Icc a b):=by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
  ·exact fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  ·intro t ht;rw [interior_Icc] at ht;exact (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt
  ·intro t ht;rw [interior_Icc] at ht;exact hn t ⟨ht.1.le,ht.2.le⟩
lemma fam0 (L a c0 c1 c2 t:ℝ):
    fam 0 L a c0 c1 c2 t=Real.exp (a*Real.log t)*(c0+c1*(L-Real.log t)+c2*(L-Real.log t)^2):=by
  simp [fam]
lemma exp_neg_log (k:ℝ) (hk:0<k):Real.exp (-1*Real.log k)=1/k:=by
  rw [show-1*Real.log k=-Real.log k by ring,Real.exp_neg,Real.exp_log hk,one_div]
lemma fd (L a c0 c1 c2 b0 b1 b2 t:ℝ) (ht:0<t) (h0:b0=a*c0-c1) (h1:b1=a*c1-2*c2)
    (h2:b2=a*c2):HasDerivAt (fam 0 L a c0 c1 c2) (fam 0 L (a-1) b0 b1 b2 t) t:=by
  subst h0 h1 h2;exact fam_deriv 0 L a c0 c1 c2 t ht
lemma cast_pos' (k:ℕ) (hk:1<=k):(0:ℝ)<k:=by exact_mod_cast (by omega:0<k)
variable (n:ℕ) (hn:4<=n) (L:ℝ) (hL:L=Real.log ((n:ℝ)+1))
include hn hL
lemma ell_nonneg (t:ℝ) (ht0:0<t) (ht:t<=(n:ℝ)+1):0<=L-Real.log t:=by
  rw [hL];linarith [Real.log_le_log ht0 ht]
lemma bA : L + (L - Real.log 2)^2/2+(L-Real.log 2)/4<=
    ∑ k∈Icc 1 n,(L-Real.log k)/k:=by
  have hN:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
  have pos:∀ t∈Set.Icc ((2:ℕ):ℝ) ((n+1:ℕ):ℝ),0<t:=fun t ht=>by
    have:=ht.1;push_cast at this;linarith
  have tr := trap_sum (fam 0 L 0 0 0 (-1/2)) (fam 0 L (-1) 0 1 0) (fam 0 L (-2) (-1) (-1) 0) 2 (n+1)
    (by omega)
    (fun t ht => by have:=fd L 0 0 0 (-1/2) 0 1 0 t (pos t ht) (by ring) (by ring) (by ring)
                    rwa [show (0:ℝ)-1=-1 by ring] at this)
    (fun t ht => by have:=fd L (-1) 0 1 0 (-1) (-1) 0 t (pos t ht) (by ring) (by ring) (by ring)
                    rwa [show (-1:ℝ)-1=-2 by ring] at this)
    (mono_of_deriv _ (fam 0 L (-3) 3 2 0) _ _
      (fun t ht => by have:=fd L (-2) (-1) (-1) 0 3 2 0 t (pos t ht) (by ring) (by ring) (by ring)
                      rwa [show (-2:ℝ)-1=-3 by ring] at this)
      (fun t ht=>by
        rw [fam0]
        have h1:=ell_nonneg n hn L hL t (pos t ht) (by have:=ht.2;rw [hN] at this;exact this)
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith)))
  have hLN:Real.log ((n:ℝ)+1)=L:=hL.symm
  have eFN:fam 0 L 0 0 0 (-1/2) ((n+1:ℕ):ℝ)=0:=by rw [fam0,hN,hLN];ring
  have efN:fam 0 L (-1) 0 1 0 ((n+1:ℕ):ℝ)=0:=by rw [fam0,hN,hLN];ring
  have eF2:fam 0 L 0 0 0 (-1/2) ((2:ℕ):ℝ)=-(L-Real.log 2)^2/2:=by
    rw [fam0];push_cast;simp;ring
  have ef2:fam 0 L (-1) 0 1 0 ((2:ℕ):ℝ)=(L-Real.log 2)/2:=by
    rw [fam0];push_cast;rw [exp_neg_log 2 (by norm_num)];ring
  have hsum:∑ k∈Icc 2 (n+1),fam 0 L (-1) 0 1 0 (k:ℝ)=∑ k∈Icc 2 n,(L-Real.log k)/k:=by
    rw [sum_Icc_succ_top (by omega),efN,add_zero]
    apply sum_congr rfl;intro k hk
    have hk0:(0:ℝ)<k:=by have:=(mem_Icc.mp hk).1;exact_mod_cast (by omega:0<k)
    rw [fam0,exp_neg_log k hk0];ring
  have hsplit:∑ k∈Icc 1 n,(L-Real.log k)/k=L+∑ k∈Icc 2 n,(L-Real.log k)/k:=by
    rw [ <-Finset.insert_Icc_add_one_left_eq_Icc (by omega:1<=n),sum_insert (by simp)]
    simp
  rw [eFN,efN,eF2,ef2,hsum] at tr
  rw [hsplit];linarith
lemma split3 (f:ℕ->ℝ):∑ k∈Icc 1 n,f k=f 1+f 2+∑ k∈Icc 3 n,f k:=by
  rw [ <-Finset.insert_Icc_add_one_left_eq_Icc (by omega:1<=n),sum_insert (by simp),
     <-Finset.insert_Icc_add_one_left_eq_Icc (by omega:1+1<=n),sum_insert (by simp)]
  ring
lemma bB:∑ k∈Icc 1 n,(L-Real.log k)^2/k<=
    L^2+(L-Real.log 2)^2/2+(L-Real.log (5/2))^3/3:=by
  have pos:∀ t∈Set.Icc (((3:ℕ):ℝ)-1/2) ((n:ℝ)+1/2),0<t:=fun t ht=>by
    have:=ht.1;push_cast at this;linarith
  have tle:∀ t∈Set.Icc (((3:ℕ):ℝ)-1/2) ((n:ℝ)+1/2),t<=(n:ℝ)+1:=fun t ht=>by
    linarith [ht.2]
  have hFd:∀ t∈Set.Icc (((3:ℕ):ℝ)-1/2) ((n:ℝ)+1/2),
      HasDerivAt (fun t=>-(L-Real.log t)^3/3) (fam 0 L (-1) 0 0 1 t) t:=by
    intro t ht
    have h0:=pos t ht
    have hv:HasDerivAt (fun t=>L-Real.log t) (-t⁻¹) t:=(Real.hasDerivAt_log h0.ne').const_sub L
    have h:=((hv.pow 3).neg).div_const 3
    refine h.congr_deriv ?_
    rw [fam0,show-1*Real.log t=-Real.log t by ring,Real.exp_neg,Real.exp_log h0]
    norm_num
    try ring
  have ms:=mid_sum (fun t=>-(L-Real.log t)^3/3) (fam 0 L (-1) 0 0 1) (fam 0 L (-2) 0 (-2) (-1))
    3 n (by omega) hFd
    (fun t ht => by have:=fd L (-1) 0 0 1 0 (-2) (-1) t (pos t ht) (by ring) (by ring) (by ring)
                    rwa [show (-1:ℝ)-1=-2 by ring] at this)
    (mono_of_deriv _ (fam 0 L (-3) 2 6 2) _ _
      (fun t ht => by have:=fd L (-2) 0 (-2) (-1) 2 6 2 t (pos t ht) (by ring) (by ring) (by ring)
                      rwa [show (-2:ℝ)-1=-3 by ring] at this)
      (fun t ht=>by
        rw [fam0]
        have h1:=ell_nonneg n hn L hL t (pos t ht) (tle t ht)
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith)))
  have hsum:∑ k∈Icc 3 n,fam 0 L (-1) 0 0 1 (k:ℝ)=∑ k∈Icc 3 n,(L-Real.log k)^2/k:=by
    apply sum_congr rfl;intro k hk
    rw [fam0,exp_neg_log k (cast_pos' k (by have:=(mem_Icc.mp hk).1;omega))];ring
  beta_reduce at ms
  rw [hsum] at ms
  have hnn:0<=L-Real.log ((n:ℝ)+1/2):=
    ell_nonneg n hn L hL _ (by positivity) (by linarith)
  have e52:((3:ℕ):ℝ)-1/2=5/2:=by norm_num
  rw [e52] at ms
  have hc:0<=(L-Real.log ((n:ℝ)+1/2))^3:=pow_nonneg hnn 3
  rw [split3 n hn L hL]
  simp only [Nat.cast_one,Real.log_one,sub_zero,div_one,Nat.cast_ofNat]
  linarith
end WCP107534KE
namespace WCP107534KE
open Finset WCJ107534R3 WCP107534C
variable (n:ℕ) (hn:4<=n) (L:ℝ) (hL:L=Real.log ((n:ℝ)+1))
include hn hL
lemma inv_sq_id (s:ℝ) (hs:s≠0):(0:ℝ)=s*(1/s*(1/s))-1/s:=by
  rw [ <-mul_assoc,mul_one_div_cancel hs,one_mul,sub_self]
lemma bS (s:ℝ) (hs0:0<s) (hs1:s<=1):∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k)<=
    1+Real.exp ((s-1)*Real.log 2)+(Real.exp (s*L)-Real.exp (s*Real.log (5/2)))/s:=by
  have hs':s≠0:=hs0.ne'
  have pos:∀ t∈Set.Icc (((3:ℕ):ℝ)-1/2) ((n:ℝ)+1/2),0<t:=fun t ht=>by
    have:=ht.1;push_cast at this;linarith
  have ms :=mid_sum (fam 0 L s (1/s) 0 0) (fam 0 L (s-1) 1 0 0) (fam 0 L (s-1-1) (s-1) 0 0)
    3 n (by omega)
    (fun t ht=>fd L s (1/s) 0 0 1 0 0 t (pos t ht) (by rw [mul_one_div_cancel hs'];ring) (by ring)
      (by ring))
    (fun t ht=>fd L (s-1) 1 0 0 (s-1) 0 0 t (pos t ht) (by ring) (by ring) (by ring))
    (mono_of_deriv _ (fam 0 L (s-1-1-1) ((s-1-1)*(s-1)) 0 0) _ _
      (fun t ht=>fd L (s-1-1) (s-1) 0 0 ((s-1-1)*(s-1)) 0 0 t (pos t ht)
        (by ring) (by ring) (by ring))
      (fun t ht=>by
        rw [fam0]
        exact mul_nonneg (Real.exp_pos _).le
          (by nlinarith [mul_nonneg (by linarith:(0:ℝ)<=1-s) (by linarith:(0:ℝ)<=2-s)])))
  have hsum:∑ k∈Icc 3 n,fam 0 L (s-1) 1 0 0 (k:ℝ)=
      ∑ k∈Icc 3 n,Real.exp ((s-1)*Real.log k):=by
    apply sum_congr rfl;intro k _;rw [fam0];ring
  have e52:((3:ℕ):ℝ)-1/2=5/2:=by norm_num
  have eT:fam 0 L s (1/s) 0 0 ((n:ℝ)+1/2)=Real.exp (s*Real.log ((n:ℝ)+1/2))*(1/s):=by
    rw [fam0];ring
  have eB:fam 0 L s (1/s) 0 0 (5/2)=Real.exp (s*Real.log (5/2))*(1/s):=by
    rw [fam0];ring
  rw [hsum,e52,eT,eB] at ms
  have htop:Real.exp (s*Real.log ((n:ℝ)+1/2))<=Real.exp (s*L):=by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hs0.le
    rw [hL];exact Real.log_le_log (by positivity) (by linarith)
  have h2:Real.exp (s*Real.log ((n:ℝ)+1/2))*(1/s)<=Real.exp (s*L)*(1/s):=
    mul_le_mul_of_nonneg_right htop (by positivity)
  rw [split3 n hn L hL]
  simp only [Nat.cast_one,Real.log_one,mul_zero,Real.exp_zero,Nat.cast_ofNat]
  have e3:(Real.exp (s*L)-Real.exp (s*Real.log (5/2)))/s
      =Real.exp (s*L)*(1/s)-Real.exp (s*Real.log (5/2))*(1/s):=by ring
  rw [e3];linarith
lemma bT (s:ℝ) (hs0:0<s) (hs1:s<=1):
    (Real.exp (s*L)-1)/s<=∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k):=by
  have hs':s≠0:=hs0.ne'
  have hN:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
  have pos:∀ t∈Set.Icc ((1:ℕ):ℝ) ((n+1:ℕ):ℝ),0<t:=fun t ht=>by
    have:=ht.1;push_cast at this;linarith
  have tr :=trap_sum (fam 0 L s (1/s) 0 0) (fam 0 L (s-1) 1 0 0) (fam 0 L (s-1-1) (s-1) 0 0)
    1 (n+1) (by omega)
    (fun t ht=>fd L s (1/s) 0 0 1 0 0 t (pos t ht) (by rw [mul_one_div_cancel hs'];ring) (by ring)
      (by ring))
    (fun t ht=>fd L (s-1) 1 0 0 (s-1) 0 0 t (pos t ht) (by ring) (by ring) (by ring))
    (mono_of_deriv _ (fam 0 L (s-1-1-1) ((s-1-1)*(s-1)) 0 0) _ _
      (fun t ht=>fd L (s-1-1) (s-1) 0 0 ((s-1-1)*(s-1)) 0 0 t (pos t ht)
        (by ring) (by ring) (by ring))
      (fun t ht=>by
        rw [fam0]
        exact mul_nonneg (Real.exp_pos _).le
          (by nlinarith [mul_nonneg (by linarith:(0:ℝ)<=1-s) (by linarith:(0:ℝ)<=2-s)])))
  have hLN:Real.log ((n:ℝ)+1)=L:=hL.symm
  rw [sum_Icc_succ_top (by omega)] at tr
  have hsum:∑ k∈Icc 1 n,fam 0 L (s-1) 1 0 0 (k:ℝ)=
      ∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k):=by
    apply sum_congr rfl;intro k _;rw [fam0];ring
  have eFN:fam 0 L s (1/s) 0 0 ((n+1:ℕ):ℝ)=Real.exp (s*L)*(1/s):=by
    rw [fam0,hN,hLN];ring
  have eF1:fam 0 L s (1/s) 0 0 ((1:ℕ):ℝ)=1/s:=by
    rw [fam0];push_cast;rw [Real.log_one,mul_zero,Real.exp_zero];ring
  have ef1:fam 0 L (s-1) 1 0 0 ((1:ℕ):ℝ)=1:=by
    rw [fam0];push_cast;rw [Real.log_one,mul_zero,Real.exp_zero];ring
  have efN:fam 0 L (s-1) 1 0 0 ((n+1:ℕ):ℝ)=Real.exp ((s-1)*L):=by
    rw [fam0,hN,hLN];ring
  rw [hsum,eFN,eF1,ef1,efN] at tr
  have hL0:0<=L:=by rw [hL];exact Real.log_nonneg (by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)])
  have hx1:Real.exp ((s-1)*L)<=1:=by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0
  have e1:(Real.exp (s*L)-1)/s=Real.exp (s*L)*(1/s)-1/s:=by ring
  rw [e1]
  linarith
lemma bA1 (s:ℝ) (hs0:0<s) (hs1:s<=1):
    L +Real.exp ((s-1)*Real.log 2)*(L-Real.log 2)/2+Real.exp (s*L)*(1/s*(1/s))
      -Real.exp (s*Real.log 2)*(1/s*(1/s)+1/s*(L-Real.log 2))<=
    ∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k)*(L-Real.log k):=by
  have hs':s≠0:=hs0.ne'
  have hN:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
  have pos:∀ t∈Set.Icc ((2:ℕ):ℝ) ((n+1:ℕ):ℝ),0<t:=fun t ht=>by
    have:=ht.1;push_cast at this;linarith
  have tr :=trap_sum (fam 0 L s (1/s*(1/s)) (1/s) 0) (fam 0 L (s-1) 0 1 0)
    (fam 0 L (s-1-1) (-1) (s-1) 0) 2 (n+1) (by omega)
    (fun t ht=>fd L s (1/s*(1/s)) (1/s) 0 0 1 0 t (pos t ht) (inv_sq_id n hn L hL s hs')
      (by rw [mul_one_div_cancel hs'];ring) (by ring))
    (fun t ht=>fd L (s-1) 0 1 0 (-1) (s-1) 0 t (pos t ht) (by ring) (by ring) (by ring))
    (mono_of_deriv _ (fam 0 L (s-1-1-1) ((s-1-1)*(-1)-(s-1)) ((s-1-1)*(s-1)) 0) _ _
      (fun t ht=>fd L (s-1-1) (-1) (s-1) 0 ((s-1-1)*(-1)-(s-1)) ((s-1-1)*(s-1)) 0
        t (pos t ht) (by ring) (by ring) (by ring))
      (fun t ht=>by
        rw [fam0]
        have hN':t<=(n:ℝ)+1:=by have:=ht.2;rw [hN] at this;exact this
        have h1:=ell_nonneg n hn L hL t (pos t ht) hN'
        have h2:0<=(s-1-1)*(s-1)*(L-Real.log t):=
          mul_nonneg (by nlinarith) h1
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith)))
  have hLN:Real.log ((n:ℝ)+1)=L:=hL.symm
  rw [sum_Icc_succ_top (by omega)] at tr
  have hsum:∑ k∈Icc 2 n,fam 0 L (s-1) 0 1 0 (k:ℝ)=
      ∑ k∈Icc 2 n,Real.exp ((s-1)*Real.log k)*(L-Real.log k):=by
    apply sum_congr rfl;intro k _;rw [fam0];ring
  have eHN:fam 0 L s (1/s*(1/s)) (1/s) 0 ((n+1:ℕ):ℝ)=Real.exp (s*L)*(1/s*(1/s)):=by
    rw [fam0,hN,hLN];ring
  have eH2:fam 0 L s (1/s*(1/s)) (1/s) 0 ((2:ℕ):ℝ)=
      Real.exp (s*Real.log 2)*(1/s*(1/s)+1/s*(L-Real.log 2)):=by
    rw [fam0];push_cast;ring
  have eh2:fam 0 L (s-1) 0 1 0 ((2:ℕ):ℝ)=Real.exp ((s-1)*Real.log 2)*(L-Real.log 2):=by
    rw [fam0];push_cast;ring
  have ehN:fam 0 L (s-1) 0 1 0 ((n+1:ℕ):ℝ)=0:=by
    rw [fam0,hN,hLN];ring
  rw [ehN,hsum,eHN,eH2,eh2] at tr
  have hsplit:∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k)*(L-Real.log k)=
      L+∑ k∈Icc 2 n,Real.exp ((s-1)*Real.log k)*(L-Real.log k):=by
    rw [ <-Finset.insert_Icc_add_one_left_eq_Icc (by omega:1<=n),sum_insert (by simp)]
    simp
  rw [hsplit]
  linarith
end WCP107534KE
namespace WCP107534KE
noncomputable def kAlo (L:ℝ):ℝ:=L+(L-(693148/1000000:ℝ))^2/2+(L-(693148/1000000:ℝ))/4
noncomputable def kBhi (L:ℝ):ℝ:=L^2+(L-(693147/1000000:ℝ))^2/2+(L-(9162/10000:ℝ))^3/3
noncomputable def kE2hi (L:ℝ):ℝ:=1+(693148/1000000:ℝ)/L+((693148/1000000:ℝ)/L)^2/2+((693148/1000000:ℝ)/L)^3/6
  +((693148/1000000:ℝ)/L)^4*(5/96)
noncomputable def kE25lo (L:ℝ):ℝ:=1+(9162/10000:ℝ)/L+((9162/10000:ℝ)/L)^2/2
noncomputable def kShi (L:ℝ):ℝ:=1+kE2hi L/2+((2718282/1000000:ℝ)-kE25lo L)*L
noncomputable def kA1lo (L:ℝ):ℝ:=L+(2718281/1000000:ℝ)*L^2-kE2hi L*((L-(693147/1000000:ℝ))*(L-1/4)+L^2)
set_option maxHeartbeats 4000000 in
lemma kend_poly (L:ℝ) (hL:8/5<=L):6*kBhi L*kShi L<=11*kAlo L*kA1lo L:=by
  obtain ⟨v,hv⟩:∃ v,v=1/L:=⟨_,rfl⟩
  have hL0:0<L:=by linarith
  have hv0:0<=v:=by rw [hv];positivity
  have hv1:v<=5/8:=by rw [hv,div_le_iff₀ hL0];linarith
  have h58:0<=5/8-v:=by linarith
  have hvpos:0<v:=by rw [hv];positivity
  have hLv:L=1/v:=by rw [hv];field_simp
  have key:v^4*(11*kAlo L*kA1lo L-6*kBhi L*kShi L)=(1027963/2000000:ℝ)*v^0+(69005158983/250000000000:ℝ)*v^1+(66637722054511579/125000000000000000:ℝ)*v^2+(82355262823074901/1500000000000000000:ℝ)*v^3+(-171266471016667242721889/375000000000000000000000:ℝ)*v^4+(-222927746356308335806576913219/750000000000000000000000000000:ℝ)*v^5+(-4173253960862049113197316310911573/93750000000000000000000000000000000:ℝ)*v^6+(-132034622377576497473515717699270926647/9375000000000000000000000000000000000000:ℝ)*v^7+(-11902252742391827369541864834584499451/12500000000000000000000000000000000000000:ℝ)*v^8:=by
    rw [hLv];simp only [kAlo,kA1lo,kBhi,kShi,kE2hi,kE25lo];field_simp;ring
  have bern:(1027963/2000000:ℝ)*v^0+(69005158983/250000000000:ℝ)*v^1+(66637722054511579/125000000000000000:ℝ)*v^2+(82355262823074901/1500000000000000000:ℝ)*v^3+(-171266471016667242721889/375000000000000000000000:ℝ)*v^4+(-222927746356308335806576913219/750000000000000000000000000000:ℝ)*v^5+(-4173253960862049113197316310911573/93750000000000000000000000000000000:ℝ)*v^6+(-132034622377576497473515717699270926647/9375000000000000000000000000000000000000:ℝ)*v^7+(-11902252742391827369541864834584499451/12500000000000000000000000000000000000000:ℝ)*v^8=(134737166336/6103515625:ℝ)*(v^0*(5/8-v)^8)+(3509751723997184/19073486328125:ℝ)*(v^1*(5/8-v)^7)+(40466726818874492632/59604644775390625:ℝ)*(v^2*(5/8-v)^6)+(1034299278705296444009/715255737304687500:ℝ)*(v^3*(5/8-v)^5)+(36976748143671178820026037/19073486328125000000000:ℝ)*(v^4*(5/8-v)^4)+(305235603418133065000233243886781/183105468750000000000000000000:ℝ)*(v^5*(5/8-v)^3)+(32662272083309911060422802775757688427/36621093750000000000000000000000000:ℝ)*(v^6*(5/8-v)^2)+(525654925487662059610518074997928341904451/1953125000000000000000000000000000000000:ℝ)*(v^7*(5/8-v)^1)+(2166022095759196052436176491737660436365177/62500000000000000000000000000000000000000:ℝ)*(v^8*(5/8-v)^0):=by ring
  have hG:0<=v^4*(11*kAlo L*kA1lo L-6*kBhi L*kShi L):=by
    rw [key,bern]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 0) (pow_nonneg h58 8))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 1) (pow_nonneg h58 7)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 2) (pow_nonneg h58 6)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 3) (pow_nonneg h58 5)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 4) (pow_nonneg h58 4)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 5) (pow_nonneg h58 3)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 6) (pow_nonneg h58 2)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 7) (pow_nonneg h58 1)))) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hv0 8) (pow_nonneg h58 0)))
  have h4:0<v^4:=by positivity
  have:=(mul_nonneg_iff_of_pos_left h4).mp hG
  linarith
end WCP107534KE
namespace WCP107534KE
open Finset WCP107534K
lemma l25_ge:(9162/10000:ℝ)<=Real.log (5/2):=by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h:=Real.exp_bound' (x:=9162/10000) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith
lemma e2_le (L:ℝ) (hL:8/5<=L):Real.exp (Real.log 2/L)<=kE2hi L:=by
  have hL0:0<L:=by linarith
  have hl2:=Real.log_two_gt_d9
  have hl2':=Real.log_two_lt_d9
  set y:=Real.log 2/L with hy
  have hy0:0<=y:=div_nonneg (by linarith) hL0.le
  have hy1:y<=1:=by rw [hy,div_le_one hL0];linarith
  have hyb:y<=(693148/1000000:ℝ)/L:=div_le_div_of_nonneg_right (by linarith) hL0.le
  have h:=Real.exp_bound' hy0 hy1 (n:=4) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  set z:=(693148/1000000:ℝ)/L with hz
  have h2:y^2<=z^2:=pow_le_pow_left₀ hy0 hyb 2
  have h3:y^3<=z^3:=pow_le_pow_left₀ hy0 hyb 3
  have h4:y^4<=z^4:=pow_le_pow_left₀ hy0 hyb 4
  unfold kE2hi
  rw [ <-hz]
  linarith
lemma e25_ge (L:ℝ) (hL:8/5<=L):kE25lo L<=Real.exp (Real.log (5/2)/L):=by
  have hL0:0<L:=by linarith
  have hl:=l25_ge
  set z:=Real.log (5/2)/L with hzd
  have hz:(9162/10000:ℝ)/L<=z:=div_le_div_of_nonneg_right hl hL0.le
  have hz0:0<=(9162/10000:ℝ)/L:=by positivity
  have h:=Real.quadratic_le_exp_of_nonneg (le_trans hz0 hz)
  have h2:((9162/10000:ℝ)/L)^2<=z^2:=pow_le_pow_left₀ hz0 hz 2
  unfold kE25lo
  linarith
theorem endpoint (n:ℕ) (hn:4<=n):
    kB n (Real.log ((n:ℝ)+1)) (-1)*kS n (Real.log ((n:ℝ)+1)) (-1+1/Real.log ((n:ℝ)+1))*
        (1+kS n (Real.log ((n:ℝ)+1)) (-1+1/Real.log ((n:ℝ)+1)))<=
      kA n (Real.log ((n:ℝ)+1)) (-1)*kA n (Real.log ((n:ℝ)+1)) (-1+1/Real.log ((n:ℝ)+1))*
        (1+2*kS n (Real.log ((n:ℝ)+1)) (-1+1/Real.log ((n:ℝ)+1))):=by
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL]
  have hn4:(4:ℝ)<=n:=by exact_mod_cast hn
  have hn5:(5:ℝ)<=(n:ℝ)+1:=by linarith
  have hL8:8/5<=L:=by
    rw [hL];exact le_trans WCJ107534R3.log_five_ge (Real.log_le_log (by norm_num) hn5)
  have hL0:0<L:=by linarith
  have hexpL:Real.exp L=(n:ℝ)+1:=by rw [hL,Real.exp_log (by linarith)]
  obtain ⟨s,hs⟩:∃ s,s=1/L:=⟨_,rfl⟩
  have hs0:0<s:=by rw [hs];positivity
  have hs1:s<=1:=by rw [hs,div_le_one hL0];linarith
  have hsL:s*L=1:=by rw [hs,one_div_mul_cancel hL0.ne']
  have hx1:-1+1/L=s-1:=by rw [hs];ring
  rw [hx1]
  set A':=∑ k∈Icc 1 n,(L-Real.log k)/k with hA'
  set B':=∑ k∈Icc 1 n,(L-Real.log k)^2/k with hB'
  set S1:=∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k) with hS1
  set A1:=∑ k∈Icc 1 n,Real.exp ((s-1)*Real.log k)*(L-Real.log k) with hA1
  set c:=Real.exp (-((s-1)*L)) with hc
  have hkpos:∀ k∈Icc 1 n,(0:ℝ)<k:=fun k hk=>cast_pos' k (mem_Icc.mp hk).1
  have eAm:kA n L (-1)=((n:ℝ)+1)*A':=by
    unfold kA;rw [hA',mul_sum];apply sum_congr rfl;intro k hk
    rw [show-1*(Real.log k-L)=L-Real.log k by ring,Real.exp_sub,hexpL,
      Real.exp_log (hkpos k hk)];ring
  have eBm:kB n L (-1)=((n:ℝ)+1)*B':=by
    unfold kB;rw [hB',mul_sum];apply sum_congr rfl;intro k hk
    rw [show-1*(Real.log k-L)=L-Real.log k by ring,Real.exp_sub,hexpL,
      Real.exp_log (hkpos k hk)];ring
  have eS:kS n L (s-1)=c*S1:=by
    unfold kS;rw [hS1,mul_sum];apply sum_congr rfl;intro k _
    rw [hc,<-Real.exp_add];congr 1;ring
  have eA:kA n L (s-1)=c*A1:=by
    unfold kA;rw [hA1,mul_sum];apply sum_congr rfl;intro k _
    rw [hc,<-mul_assoc,<-Real.exp_add];congr 2;ring
  rw [eAm,eBm,eS,eA]
  have bA0:=bA n hn L hL
  have bB0:=bB n hn L hL
  have bS0:=bS n hn L hL s hs0 hs1
  have bT0:=bT n hn L hL s hs0 hs1
  have bA10:=bA1 n hn L hL s hs0 hs1
  rw [ <-hA'] at bA0;rw [ <-hB'] at bB0;rw [ <-hS1] at bS0 bT0;rw [ <-hA1] at bA10
  have he1:=Real.exp_one_gt_d9
  have he2:=Real.exp_one_lt_d9
  have hl1:=Real.log_two_gt_d9
  have hl2:=Real.log_two_lt_d9
  have hl25:=l25_ge
  have hl25b:Real.log (5/2)<=L:=by
    rw [hL];exact Real.log_le_log (by norm_num) (by linarith)
  have hE2:=e2_le L hL8
  have hE25:=e25_ge L hL8
  have eE:Real.exp (s*L)=Real.exp 1:=by rw [hsL]
  have eE2:Real.exp (s*Real.log 2)=Real.exp (Real.log 2/L):=by rw [hs];congr 1;ring
  have eE25:Real.exp (s*Real.log (5/2))=Real.exp (Real.log (5/2)/L):=by rw [hs];congr 1;ring
  have eE2h:Real.exp ((s-1)*Real.log 2)=Real.exp (Real.log 2/L)/2:=by
    rw [show (s-1)*Real.log 2=s*Real.log 2+-Real.log 2 by ring,Real.exp_add,Real.exp_neg,
      Real.exp_log (by norm_num),eE2];ring
  have einv:1/s=L:=by rw [hs,one_div_one_div]
  have hsL':∀ a:ℝ,a/s=a*L:=fun a=>by rw [div_eq_mul_one_div,einv]
  rw [eE,eE25,eE2h,hsL'] at bS0
  rw [eE,hsL'] at bT0
  rw [eE,eE2,eE2h,einv] at bA10
  set E2:=Real.exp (Real.log 2/L) with hE2d
  set E25:=Real.exp (Real.log (5/2)/L) with hE25d
  have hE2pos:0<E2:=Real.exp_pos _
  have cA:kAlo L<=A':=by
    unfold kAlo
    have h0:0<=L-(693148/1000000:ℝ):=by linarith
    have h1:(L-(693148/1000000:ℝ))^2<=(L-Real.log 2)^2:=pow_le_pow_left₀ h0 (by linarith) 2
    linarith
  have cB:B'<=kBhi L:=by
    unfold kBhi
    have h1:(L-Real.log 2)^2<=(L-(693147/1000000:ℝ))^2:=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2:(L-Real.log (5/2))^3<=(L-(9162/10000:ℝ))^3:=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  have cS:S1<=kShi L:=by
    unfold kShi
    have h1:(Real.exp 1-E25)*L<=((2718282/1000000:ℝ)-kE25lo L)*L:=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    linarith
  have cA1:kA1lo L<=A1:=by
    unfold kA1lo
    have hX0:0<=(L-Real.log 2)*(L-1/4)+L^2:=by
      have:=mul_nonneg (by linarith:(0:ℝ)<=L-Real.log 2) (by linarith:(0:ℝ)<=L-1/4)
      have:=sq_nonneg L
      linarith
    have hX:(L-Real.log 2)*(L-1/4)+L^2<=(L-(693147/1000000:ℝ))*(L-1/4)+L^2:=by
      have:=mul_le_mul_of_nonneg_right (by linarith:L-Real.log 2<=L-(693147/1000000:ℝ))
        (by linarith:(0:ℝ)<=L-1/4)
      linarith
    have hk0:0<=kE2hi L:=le_trans hE2pos.le hE2
    have p1:E2*((L-Real.log 2)*(L-1/4)+L^2)<=kE2hi L*((L-Real.log 2)*(L-1/4)+L^2):=
      mul_le_mul_of_nonneg_right hE2 hX0
    have p2:kE2hi L*((L-Real.log 2)*(L-1/4)+L^2)<=
        kE2hi L*((L-(693147/1000000:ℝ))*(L-1/4)+L^2):=mul_le_mul_of_nonneg_left hX hk0
    have p3:(2718281/1000000:ℝ)*L^2<=Real.exp 1*L^2:=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    have e:L+E2/2*(L-Real.log 2)/2+Real.exp 1*(L*L)-E2*(L*L+L*(L-Real.log 2))
        =L+Real.exp 1*L^2-E2*((L-Real.log 2)*(L-1/4)+L^2):=by ring
    linarith
  have hB'0:0<=B':=sum_nonneg fun k hk=>div_nonneg (sq_nonneg _) (hkpos k hk).le
  have hS10:0<=S1:=sum_nonneg fun k _=>(Real.exp_pos _).le
  have hP:=kend_poly L hL8
  have hAlo0:0<kAlo L:=by
    unfold kAlo
    have:=sq_nonneg (L-(693148/1000000:ℝ))
    linarith
  have hBhi0:0<=kBhi L:=le_trans hB'0 cB
  have hShi0:0<=kShi L:=le_trans hS10 cS
  have hA1lo0:0<=kA1lo L:=by
    have:0<=11*kAlo L*kA1lo L:=le_trans (by positivity) hP
    have h11:0<11*kAlo L:=by positivity
    exact (mul_nonneg_iff_of_pos_left h11).mp (by linarith)
  have hQ:B'*S1<=kBhi L*kShi L:=mul_le_mul cB cS hS10 hBhi0
  have hPP:kAlo L*kA1lo L<=A'*A1:=mul_le_mul cA cA1 hA1lo0 (le_trans hAlo0.le cA)
  have h6:6*(B'*S1)<=11*(A'*A1):=by linarith
  have hPnn:0<=A'*A1:=le_trans (mul_nonneg hAlo0.le hA1lo0) hPP
  have hc_eq:c=((n:ℝ)+1)/Real.exp 1:=by
    rw [hc,show-((s-1)*L)=L-1 by rw [show (s-1)*L=s*L-L by ring,hsL];ring,
      Real.exp_sub,hexpL]
  have hT:5<=c*S1:=by
    rw [hc_eq]
    have hep:0<Real.exp 1:=Real.exp_pos 1
    rw [div_mul_eq_mul_div,le_div_iff₀ hep]
    have hS1lo':(Real.exp 1-1)*(8/5)<=S1:=
      le_trans (mul_le_mul_of_nonneg_left hL8 (by linarith)) bT0
    have h2:5*S1<=((n:ℝ)+1)*S1:=mul_le_mul_of_nonneg_right hn5 hS10
    linarith
  have hcpos:0<c:=Real.exp_pos _
  set T:=c*S1 with hTd
  have hN0:0<(n:ℝ)+1:=by linarith
  have key:B'*S1*(1+T)<=A'*A1*(1+2*T):=by
    have q1:6*(B'*S1)*(1+T)<=11*(A'*A1)*(1+T):=
      mul_le_mul_of_nonneg_right h6 (by linarith)
    have q2:0<=A'*A1*(T-5):=mul_nonneg hPnn (by linarith)
    linarith
  have hfac:0<=((n:ℝ)+1)*c:=by positivity
  have:=mul_le_mul_of_nonneg_left key hfac
  calc ((n:ℝ)+1)*B'*(c*S1)*(1+c*S1)=((n:ℝ)+1)*c*(B'*S1*(1+T)):=by ring
    _<=((n:ℝ)+1)*c*(A'*A1*(1+2*T)):=this
    _=((n:ℝ)+1)*A'*(c*A1)*(1+2*(c*S1)):=by ring
end WCP107534KE
namespace WCP107534KE
theorem fnfK_adapt (n:ℕ) (hn:1<=n) (x1:ℝ)
    (hx1:-1+1/Real.log ((n:ℝ)+1)<=x1)
    (hEP:WCP107534K.kB n (Real.log ((n:ℝ)+1)) (-1)*WCP107534K.kS n (Real.log ((n:ℝ)+1)) x1*
        (1+WCP107534K.kS n (Real.log ((n:ℝ)+1)) x1)<=
      WCP107534K.kA n (Real.log ((n:ℝ)+1)) (-1)*WCP107534K.kA n (Real.log ((n:ℝ)+1)) x1*
        (1+2*WCP107534K.kS n (Real.log ((n:ℝ)+1)) x1))
    (x:ℝ) (hx:-1<x) (hc:(x+1)*Real.log ((n:ℝ)+1)<=1):
    0<=WCM107534W.Fnf n x:=by
  unfold WCM107534W.Fnf
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL] at hEP hx1 hc ⊢
  have hn1:(1:ℝ)<=n:=by exact_mod_cast hn
  have hLpos:0<L:=by rw [hL];exact Real.log_pos (by linarith)
  have hl:∀ k∈Icc 1 n,0<=L-Real.log k:=by
    intro k hk
    have hk1:(1:ℝ)<=k:=by exact_mod_cast (mem_Icc.mp hk).1
    have hkn:(k:ℝ)<=n:=by exact_mod_cast (mem_Icc.mp hk).2
    have:Real.log k<=L:=by rw [hL];exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have h1mem:1∈Icc 1 n:=mem_Icc.mpr ⟨le_refl 1,hn⟩
  have hS1:0<WCP107534K.kS n L x1:=by
    unfold WCP107534K.kS
    exact Finset.sum_pos (fun k _=>Real.exp_pos _) ⟨1,h1mem⟩
  have hA0:0<WCP107534K.kA n L (-1):=by
    unfold WCP107534K.kA
    apply Finset.sum_pos'
    · intro k hk
      exact mul_nonneg (Real.exp_pos _).le (hl k hk)
    · refine ⟨1,h1mem,mul_pos (Real.exp_pos _) ?_⟩
      rw [Nat.cast_one,Real.log_one,sub_zero]
      exact hLpos
  have hB0:0<=WCP107534K.kB n L (-1):=by
    unfold WCP107534K.kB
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  set A:=WCP107534K.kA n L (-1) with hAdef
  set B:=WCP107534K.kB n L (-1) with hBdef
  set S1:=WCP107534K.kS n L x1 with hS1def
  set A1:=WCP107534K.kA n L x1 with hA1def
  have hLA:0<L*A:=mul_pos hLpos hA0
  obtain ⟨κ,hκ⟩:∃ κ,κ=B/(L*A):=⟨_,rfl⟩
  have hκ0:0<=κ:=by rw [hκ];exact div_nonneg hB0 hLA.le
  have hκL:κ*L*A=B:=by
    have e:κ*L*A=B/(L*A)*(L*A):=by rw [hκ];ring
    rw [e]
    exact div_mul_cancel₀ B hLA.ne'
  have h1:B<=κ*L*A:=le_of_eq hκL.symm
  have h2:κ*L*S1*(1+S1)<=A1*(1+2*S1):=by
    have key:κ*L*S1*(1+S1)*A=B*S1*(1+S1):=by
      rw [ <-hκL];ring
    have key2:A1*(1+2*S1)*A=A*A1*(1+2*S1):=by ring
    have h':κ*L*S1*(1+S1)*A<=A1*(1+2*S1)*A:=by
      rw [key,key2];exact hEP
    exact le_of_mul_le_mul_right h' hA0
  have hxx:x<=x1:=by
    have:x+1<=1/L:=by rw [le_div_iff₀ hLpos];exact hc
    linarith
  exact WCP107534K.F_of_K n L κ hκ0 hLpos.le hl x1 hS1 h1 h2 x hx.le hxx
end WCP107534KE
namespace WCP107534Fill
theorem slot_K (n:ℕ) (hn:4<=n) (x:ℝ) (hx:-1<x)
    (hc:(x+1)*Real.log ((n:ℝ)+1)<=1):0<=WCM107534W.Fnf n x:=
  WCP107534KE.fnfK_adapt n (by omega) _ le_rfl (WCP107534KE.endpoint n hn) x hx hc
end WCP107534Fill
namespace WCP107534H6
open Finset WCJ107534R3
noncomputable def D1 (a:ℝ) (c:ℝ×ℝ×ℝ):ℝ×ℝ×ℝ:=
  (a*c.1-c.2.1,a*c.2.1-2*c.2.2,a*c.2.2)
noncomputable def D4 (x:ℝ) (c:ℝ×ℝ×ℝ):ℝ×ℝ×ℝ:=
  D1 (x-1-1-1) (D1 (x-1-1) (D1 (x-1) (D1 x c)))
noncomputable def fP (x L a:ℝ) (c:ℝ×ℝ×ℝ) (t:ℝ):ℝ:=fam x L a c.1 c.2.1 c.2.2 t
noncomputable def gM (x:ℝ):ℝ:=x*(x-1)*(x-2)*(x-3)
noncomputable def gA (x:ℝ):ℝ:=-2*(2*x-3)*(x^2-3*x+1)
noncomputable def gB (x:ℝ):ℝ:=2*(6*x^2-18*x+11)
noncomputable def hB (x:ℝ):ℝ:=-4*(2*x-3)*(x^2-3*x+1)
noncomputable def G0 (x:ℝ):ℝ:=2*(15*x^4-40*x^3+30*x-1)
noncomputable def G1 (x:ℝ):ℝ:=-4*(x+1)*(3*x^4-13*x^3+13*x^2+2*x-3)
noncomputable def G2 (x:ℝ):ℝ:=gM x*(x+1)^2
noncomputable def be (x:ℝ):ℝ:=x^2/2-4*x/3+1/6
noncomputable def QG (x L:ℝ):ℝ:=-((x-3)*(x-2)*(x+1))/12*L^2+be x*L+(2/3-x/2)
noncomputable def pp (x:ℝ):ℝ:=1/2-1/(x+1)-x/12
noncomputable def CT (x N eB eG ρ:ℝ):ℝ:=(2*N/(x+1)^3-eB)/4-N/(x+1)^3*
  ((N/(x+1)+x/(12*N))*((6*x+4)/(12*N)+eG))+2*(N/(x+1))*ρ^2
noncomputable def TII (x ν κ:ℝ):ℝ:=1-3/2*(x+1)^4*ν*(ν^3*κ*x/12+ν^4
  +ν^3*1078/720+32*ν^2*κ/720)-ν^2*6000/120-(x+1)*x*(3*x+2)*ν^2/12
  -(x+1)*x*ν^4*6000/1440+12*(x+1)^3*(ν/12-ν^4/12-ν^3*3382/720)^2
noncomputable def TI (x ν l κ μ:ℝ):ℝ:=1-3/2*(x+1)^4*ν*(ν^2*κ*x/12+ν^3
  +(ν^3+ν^2*l)*gB x/720+(ν^2*κ+ν^2*μ)*gM x/720)-(6*ν*be x*l
  +(ν^2+ν*l)*-G0 x/120+(ν*l+ν*κ)*-G1 x/120)-(x+1)*x*(3*x+2)*ν^2/12
  -(x+1)*x*ν*(ν^2*be x*l+(ν^3+ν^2*l)*-G0 x/720
  +(ν^2*l+ν^2*κ)*-G1 x/720)/2
noncomputable def P1 (x l κ:ℝ):ℝ:=6*be x*l+(l+κ)*-G1 x/120
noncomputable def P3 (x l κ μ:ℝ):ℝ:=(x+1)*x/2*(be x*l+(l+κ)*-G1 x/720)
  +3/2*(x+1)^4*(κ*x/12+l*gB x/720+(κ+μ)*gM x/720)
noncomputable def P4 (x:ℝ):ℝ:=3/2*(x+1)^4*(1+gB x/720)
lemma fP_d (x L a σ:ℝ) (c:ℝ×ℝ×ℝ) (t:ℝ) (ht:1<=t):
    HasDerivAt (fun t=>σ*fP x L a c t) (σ*fP x L (a-1) (D1 a c) t) t:=
  (fam_deriv x L a c.1 c.2.1 c.2.2 t (by linarith)).const_mul σ
lemma em (σ x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (c d:ℝ×ℝ×ℝ)
    (hd:D1 (x+1) d=c) (m:ℕ->ℝ) (hm:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),
      m k<=σ*fP x L (x-1-1-1-1) (D4 x c) t):
    σ * ((∑ k∈Icc 1 n,fP x L x c k)+c.1/2-(((n:ℝ)+1)*d.1
      -Real.exp (-(x*L))*(d.1+d.2.1*L+d.2.2*L^2)
      +Real.exp (-(x*L))*(c.1+c.2.1*L+c.2.2*L^2)/2
      + ((D1 x c).1/((n:ℝ)+1)
        -Real.exp (-(x*L))*((D1 x c).1+(D1 x c).2.1*L+(D1 x c).2.2*L^2))/12))
       <=-(∑ k∈Icc 1 n,m k)/720:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hH:∀ t,1<=t->HasDerivAt (fun t=>σ*fP x L (x+1) d t) (σ*fP x L x c t) t:=by
    intro t ht
    have h:=fP_d x L (x+1) σ d t ht
    rwa [hd,show x+1-1=x by ring] at h
  have h:=em_sum_le (fun t=>σ*fP x L x c t) (fun t=>σ*fP x L (x-1) (D1 x c) t)
    (fun t=>σ*fP x L (x-1-1) (D1 (x-1) (D1 x c)) t)
    (fun t=>σ*fP x L (x-1-1-1) (D1 (x-1-1) (D1 (x-1) (D1 x c))) t)
    (fun t=>σ*fP x L (x-1-1-1-1) (D4 x c) t) (fun t=>σ*fP x L (x+1) d t) hH
    (fun t ht=>fP_d _ _ _ _ _ t ht) (fun t ht=>fP_d _ _ _ _ _ t ht)
    (fun t ht=>fP_d _ _ _ _ _ t ht) (fun t ht=>fP_d _ _ _ _ _ t ht) m n hm
  have hexpL:Real.exp L=(n:ℝ)+1:=by rw [hL,Real.exp_log hN]
  have v1:fP x L x c ((n:ℝ)+1)=c.1:=by
    simp only [fP];rw [fam_top x L x _ _ _ _ hL];simp
  have v2:fP x L (x+1) d ((n:ℝ)+1)=((n:ℝ)+1)*d.1:=by
    simp only [fP];rw [fam_top x L _ _ _ _ _ hL,show x+1-x=1 by ring,one_mul,hexpL]
  have v3:fP x L (x-1) (D1 x c) ((n:ℝ)+1)=(D1 x c).1/((n:ℝ)+1):=by
    simp only [fP]
    rw [fam_top x L _ _ _ _ _ hL,show x-1-x=-1 by ring,neg_one_mul,Real.exp_neg,hexpL]
    ring
  rw [ <-Finset.mul_sum,v1,v2,v3] at h
  simp only [fP,fam_one] at h ⊢
  refine le_trans (le_of_eq ?_) h
  ring
lemma famM (σ x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hs:0<x+1) (m:ℕ->ℝ)
    (hm:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=σ*fam x L (x-1-1-1-1) (gM x) 0 0 t):
    σ *((∑ k∈Icc 1 n,fam x L x 1 0 0 k)+1/2-(((n:ℝ)+1)/(x+1)
      +Real.exp (-(x*L))*pp x+x/(12*((n:ℝ)+1))))<=-(∑ k∈Icc 1 n,m k)/720:=by
  have hs':=hs.ne'
  have e4:D4 x (1,0,0)=(gM x,0,0):=by
    simp only [D4,D1,gM,Prod.mk.injEq];refine ⟨by ring,by ring,by ring⟩
  refine le_trans (le_of_eq ?_) (em σ x L n hL (1,0,0) (1/(x+1),0,0) (by
    simp only [D1,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>first | ring1 | (field_simp;ring1) | field_simp)
    m (by rw [e4];exact hm))
  simp only [fP,D1,pp];field_simp;ring
lemma famA (σ x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hs:0<x+1) (m:ℕ->ℝ)
    (hm:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=σ*fam x L (x-1-1-1-1) (gA x) (gM x) 0 t):
    σ *((∑ k∈Icc 1 n,fam x L x 0 1 0 k)-(((n:ℝ)+1)/(x+1)^2-1/(12*((n:ℝ)+1))
      -Real.exp (-(x*L))*(1/(x+1)^2-1/12-L*pp x)))<=-(∑ k∈Icc 1 n,m k)/720:=by
  have hs':=hs.ne'
  have e4:D4 x (0,1,0)=(gA x,gM x,0):=by
    simp only [D4,D1,gA,gM,Prod.mk.injEq];refine ⟨by ring,by ring,by ring⟩
  refine le_trans (le_of_eq ?_) (em σ x L n hL (0,1,0) (1/(x+1)^2,1/(x+1),0) (by
    simp only [D1,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>first | ring1 | (field_simp;ring1) | field_simp)
    m (by rw [e4];exact hm))
  simp only [fP,D1,pp];field_simp;ring
lemma famB (σ x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hs:0<x+1) (m:ℕ->ℝ)
    (hm:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=σ*fam x L (x-1-1-1-1) (gB x) (hB x) (gM x) t):
    σ *((∑ k∈Icc 1 n,fam x L x 0 0 1 k)-(2*((n:ℝ)+1)/(x+1)^3+Real.exp (-(x*L))*
      (L^2*pp x+L*(1/6-2/(x+1)^2)-2/(x+1)^3)))<=-(∑ k∈Icc 1 n,m k)/720:=by
  have hs':=hs.ne'
  have e4:D4 x (0,0,1)=(gB x,hB x,gM x):=by
    simp only [D4,D1,gB,hB,gM,Prod.mk.injEq];refine ⟨by ring,by ring,by ring⟩
  refine le_trans (le_of_eq ?_) (em σ x L n hL (0,0,1) (2/(x+1)^3,2/(x+1)^2,1/(x+1)) (by
    simp only [D1,Prod.mk.injEq];refine ⟨?_,?_,?_⟩<;>first | ring1 | (field_simp;ring1) | field_simp)
    m (by rw [e4];exact hm))
  simp only [fP,D1,pp];field_simp;ring
lemma famG (σ x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hs:0<x+1) (m:ℕ->ℝ)
    (hm:∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),m k<=σ*fam x L (x-1-1-1-1) (G0 x) (G1 x) (G2 x) t):
    σ *((∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k)+2/2
      -((6*x+4)/(12*((n:ℝ)+1))+Real.exp (-(x*L))*QG x L))<=-(∑ k∈Icc 1 n,m k)/720:=by
  have hs':=hs.ne'
  have e4:D4 x (2,-4*(x+1),(x+1)^2)=(G0 x,G1 x,G2 x):=by
    simp only [D4,D1,G0,G1,G2,gM,Prod.mk.injEq];refine ⟨by ring,by ring,by ring⟩
  refine le_trans (le_of_eq ?_) (em σ x L n hL (2,-4*(x+1),(x+1)^2) (0,-2,x+1) (by
    simp only [D1,Prod.mk.injEq];refine ⟨by ring,by ring,by ring⟩) m (by rw [e4];exact hm))
  simp only [fP,D1,QG,be];field_simp;ring
lemma cell (L:ℝ) (n k:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hk:k∈Icc 1 n) (t:ℝ)
    (ht:t∈Set.Icc (k:ℝ) (k+1)):
    (1:ℝ)<=k∧0<=L-Real.log t∧L-Real.log t<=L∧Real.log k<=Real.log t:=by
  have hk1:(1:ℝ)<=k:=by exact_mod_cast (mem_Icc.mp hk).1
  have hkn:(k:ℝ)<=n:=by exact_mod_cast (mem_Icc.mp hk).2
  have ht0:0<t:=by linarith [ht.1]
  have h1:=Real.log_le_log (by linarith) ht.1
  refine ⟨hk1,?_,by linarith [Real.log_nonneg hk1],h1⟩
  rw [hL];linarith [Real.log_le_log ht0 (show t<=(n:ℝ)+1 by linarith [ht.2])]
lemma cII (x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (g0 g1 g2 C:ℝ)
    (hC:∀ v,0<=v->v<=L->Real.exp (-((x-4)*v))*(g0+g1*v+g2*v^2)<=C):
    ∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),
      fam x L (x-1-1-1-1) g0 g1 g2 t<=1/((n:ℝ)+1)^4*C:=by
  intro k hk t ht
  obtain ⟨-,hv0,hv1,-⟩:=cell L n k hL hk t ht
  have e:fam x L (x-1-1-1-1) g0 g1 g2 t=Real.exp (-(4*L))*(Real.exp (-((x-4)*
      (L-Real.log t)))*(g0+g1*(L-Real.log t)+g2*(L-Real.log t)^2)):=by
    simp only [fam];rw [ <-mul_assoc,<-Real.exp_add];congr 2;ring
  have e4:Real.exp (-(4*L))=1/((n:ℝ)+1)^4:=by
    rw [Real.exp_neg,show (4:ℝ)*L=((4:ℕ):ℝ)*L by norm_num,Real.exp_nat_mul,hL,
      Real.exp_log (by positivity),one_div]
  rw [e,e4]
  exact mul_le_mul_of_nonneg_left (hC _ hv0 hv1) (by positivity)
lemma cI (x L:ℝ) (n:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hx:3<=x) (g0 g1 g2 C:ℝ)
    (hC0:0<=C) (hC:∀ v,0<=v->v<=L->g0+g1*v+g2*v^2<=C):
    ∀ k∈Icc 1 n,∀ t∈Set.Icc (k:ℝ) (k+1),
      fam x L (x-1-1-1-1) g0 g1 g2 t<=1/((n:ℝ)+1)^3*C/k:=by
  intro k hk t ht
  obtain ⟨hk1,hv0,hv1,hlt⟩:=cell L n k hL hk t ht
  have hw:Real.exp ((x-1-1-1-1)*Real.log t-x*L)<=Real.exp (-(3*L))/k:=by
    rw [le_div_iff₀ (by linarith),<-Real.exp_log (show (0:ℝ)<k by linarith),<-Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show (0:ℝ)<=x-3 by linarith) hv0]
  have e3:Real.exp (-(3*L))=1/((n:ℝ)+1)^3:=by
    rw [Real.exp_neg,show (3:ℝ)*L=((3:ℕ):ℝ)*L by norm_num,Real.exp_nat_mul,hL,
      Real.exp_log (by positivity),one_div]
  rw [e3] at hw
  simp only [fam]
  calc _<=Real.exp ((x-1-1-1-1)*Real.log t-x*L)*C:=
        mul_le_mul_of_nonneg_left (hC _ hv0 hv1) (Real.exp_pos _).le
    _<=1/((n:ℝ)+1)^3/k*C:=mul_le_mul_of_nonneg_right hw hC0
    _=_:=by ring
lemma harm (n:ℕ):∑ k∈Icc 1 n,(1:ℝ)/(k:ℝ)<=1+Real.log ((n:ℝ)+1):=by
  have key:∀ n:ℕ,1<=n->∑ k∈Icc 1 n,(1:ℝ)/(k:ℝ)<=1+Real.log n:=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base=>norm_num
    | succ m hm ih=>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have hm0:(1:ℝ)<=m:=by exact_mod_cast hm
      have h1:=Real.log_le_sub_one_of_pos (show (0:ℝ)<(m:ℝ)/((m:ℝ)+1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have h2:(m:ℝ)/((m:ℝ)+1)-1=-(1/((m:ℝ)+1)):=by field_simp;ring
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·norm_num
  · have h:=key n hn
    have:Real.log (n:ℝ)<=Real.log ((n:ℝ)+1):=Real.log_le_log (by exact_mod_cast hn) (by linarith)
    linarith
lemma sII (n:ℕ) (C:ℝ) (hC:0<=C):
    -(∑ k∈Icc 1 n,-(1/((n:ℝ)+1)^4*C))<=C/((n:ℝ)+1)^3:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  rw [sum_neg_distrib,neg_neg,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [show C/((n:ℝ)+1)^3=((n:ℝ)+1)*(1/((n:ℝ)+1)^4*C) by
    first | (field_simp;ring1) | field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hC)
lemma sI (n:ℕ) (C:ℝ) (hC:0<=C):-(∑ k∈Icc 1 n,-(1/((n:ℝ)+1)^3*C/k))
     <=C/((n:ℝ)+1)^3*(1+Real.log ((n:ℝ)+1)):=by
  rw [sum_neg_distrib,neg_neg]
  have e:∑ k∈Icc 1 n,1/((n:ℝ)+1)^3*C/(k:ℝ)=
      C/((n:ℝ)+1)^3*∑ k∈Icc 1 n,(1:ℝ)/k:=by
    rw [mul_sum];exact sum_congr rfl (fun k _=>by ring)
  rw [e];exact mul_le_mul_of_nonneg_left (harm n) (div_nonneg hC (by positivity))
lemma setup (n:ℕ) (hn:22<=n):(23:ℝ)<=(n:ℝ)+1∧3<=Real.log ((n:ℝ)+1)∧
    Real.log ((n:ℝ)+1)<=3/20*((n:ℝ)+1)∧Real.log ((n:ℝ)+1)^2<=9/20*((n:ℝ)+1)∧
    Real.log ((n:ℝ)+1)^3<=27/20*((n:ℝ)+1):=by
  have hN23:(23:ℝ)<=(n:ℝ)+1:=by
    have:(22:ℝ)<=n:=by exact_mod_cast hn
    linarith
  have hN:(0:ℝ)<(n:ℝ)+1:=by linarith
  have e3:Real.exp 3=Real.exp 1^3:=by rw [ <-Real.exp_nat_mul];norm_num
  have he1:=Real.exp_one_gt_d9
  have he2:=Real.exp_one_lt_d9
  have h3lo:(20079/1000:ℝ)<=Real.exp 3:=by
    rw [e3];nlinarith [pow_le_pow_left₀ (by norm_num) he1.le 3]
  have h3hi:Real.exp 3<=23:=by
    rw [e3];nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le he2.le 3]
  have hL3:3<=Real.log ((n:ℝ)+1):=by rw [Real.le_log_iff_exp_le hN];linarith
  obtain ⟨d,hd⟩:∃ d,d=Real.log ((n:ℝ)+1)-3:=⟨_,rfl⟩
  have hd0:0<=d:=by linarith
  have hed:=Real.sum_le_exp_of_nonneg hd0 4
  simp only [sum_range_succ,sum_range_zero,Nat.factorial] at hed
  norm_num at hed
  have hNd:(n:ℝ)+1=Real.exp 3*Real.exp d:=by
    rw [ <-Real.exp_add,show 3+d=Real.log ((n:ℝ)+1) by linarith,Real.exp_log hN]
  have hP:20079/1000*(1+d+d^2/2+d^3/6)<=(n:ℝ)+1:=by
    rw [hNd];exact mul_le_mul h3lo (by linarith) (by positivity) (by positivity)
  have hLd:Real.log ((n:ℝ)+1)=d+3:=by linarith
  have q2:=sq_nonneg d
  have q3:=pow_nonneg hd0 3
  refine ⟨hN23,hL3,?_,?_,?_⟩<;>rw [hLd]<;>nlinarith
lemma fnf_eq (n:ℕ) (x:ℝ):WCM107534W.Fnf n x=
    (1+2*∑ k∈Icc 1 n,fam x (Real.log ((n:ℝ)+1)) x 1 0 0 k)*
      (∑ k∈Icc 1 n,fam x (Real.log ((n:ℝ)+1)) x 0 1 0 k)^2-
    (∑ k∈Icc 1 n,fam x (Real.log ((n:ℝ)+1)) x 1 0 0 k)*
      (1+∑ k∈Icc 1 n,fam x (Real.log ((n:ℝ)+1)) x 1 0 0 k)*
      (∑ k∈Icc 1 n,fam x (Real.log ((n:ℝ)+1)) x 0 0 1 k):=by
  unfold WCM107534W.Fnf
  have e:∀ c0 c1 c2:ℝ,∀ k:ℕ,fam x (Real.log ((n:ℝ)+1)) x c0 c1 c2 k=
      Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*(c0+c1*(Real.log ((n:ℝ)+1)
        -Real.log k)+c2*(Real.log ((n:ℝ)+1)-Real.log k)^2):=by
    intro c0 c1 c2 k;simp only [fam];congr 2;ring
  simp only [e];congr 1<;>congr 1<;>simp
lemma famG_sum (n:ℕ) (x L:ℝ):∑ k∈Icc 1 n,fam x L x 2 (-4*(x+1)) ((x+1)^2) k=
    2 *∑ k∈Icc 1 n,fam x L x 1 0 0 k-4*(x+1)*∑ k∈Icc 1 n,fam x L x 0 1 0 k
      +(x+1)^2*∑ k∈Icc 1 n,fam x L x 0 0 1 k:=by
  rw [mul_sum,mul_sum,mul_sum,<-sum_sub_distrib,<-sum_add_distrib]
  exact sum_congr rfl (fun k _=>by simp only [fam];ring)
lemma core (x N S A B ρ eB eG:ℝ) (hx:0<=x) (hN:0<N) (hS:0<=S)
    (hMu:S+1/2<=N/(x+1)+x/(12*N)) (hMl:N/(x+1)<=S+1/2)
    (hρ:ρ^2<=(N/(x+1)^2-A)^2) (hB:2*N/(x+1)^3-eB<=B) (heB:0<=eB)
    (hG:2*S-4*(x+1)*A+(x+1)^2*B+1<=(6*x+4)/(12*N)+eG) (heG:0<=eG)
    (hq:(N/(x+1)+x/(12*N))*(x/(12*N))<=1/4) (hT:0<=CT x N eB eG ρ):
    0<=(1+2*S)*A^2-S*(1+S)*B:=by
  unfold CT at hT
  have hs:0<x+1:=by linarith
  have hNs:0<N/(x+1):=div_pos hN hs
  obtain ⟨P,hP⟩:∃ P,P=(S+1/2)*(S+1/2-N/(x+1)):=⟨_,rfl⟩
  have hP0:0<=P:=by rw [hP];exact mul_nonneg (by linarith) (by linarith)
  have hP1:P<=1/4:=by
    rw [hP];exact le_trans (mul_le_mul hMu (by linarith) (by linarith) (by positivity)) hq
  have key:(1+2*S)*A^2-S*(1+S)*B=2*(S+1/2)*(N/(x+1)^2-A)^2
      -N/(x+1)^3*((S+1/2)*(2*S-4*(x+1)*A+(x+1)^2*B+1))
      +B*(1/4-P)+2*P*(N/(x+1)^3):=by
    rw [hP];field_simp;ring
  have t1:=mul_le_mul (show 2*(N/(x+1))<=2*(S+1/2) by linarith) hρ (sq_nonneg _)
    (by linarith)
  have hGh:0<=(6*x+4)/(12*N)+eG:=add_nonneg (by positivity) heG
  have t2:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hG (by linarith)).trans
    (mul_le_mul_of_nonneg_right hMu hGh)) (show 0<=N/(x+1)^3 by positivity)
  have t3:=mul_le_mul_of_nonneg_right hB (show 0<=1/4-P by linarith)
  have t4:(2*N/(x+1)^3-eB)*(1/4-P)+2*P*(N/(x+1)^3)=
      (2*N/(x+1)^3-eB)/4+P*eB:=by ring
  have t5:=mul_nonneg hP0 heB
  rw [key];linarith
lemma pf (x L:ℝ) (hx:3<=x) (hL:0<=L):pp x<=0∧-(x/12)<=pp x∧
    -(L^2*x/12+1)<=L^2*pp x+L*(1/6-2/(x+1)^2)-2/(x+1)^3∧
    -(1/12)<=1/(x+1)^2-1/12-L*pp x∧QG x L<=be x*L:=by
  have hs:(0:ℝ)<x+1:=by linarith
  have h0:pp x<=0:=by
    have:(6-x)/12<=1/(x+1):=by rw [div_le_div_iff₀ (by norm_num) hs];nlinarith
    unfold pp;linarith
  have h1:-(x/12)<=pp x:=by
    have:1/(x+1)<=1/2:=by rw [div_le_div_iff₀ hs (by norm_num)];linarith
    unfold pp;linarith
  have h2:0<=1/6-2/(x+1)^2:=by
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  have h3:2/(x+1)^3<=1:=by
    rw [div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num:(0:ℝ)<=4) (by linarith:4<=x+1) 3]
  refine ⟨h0,h1,by linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_nonneg hL h2],
    by linarith [mul_nonneg hL (neg_nonneg.mpr h0),show 0<=1/(x+1)^2 by positivity],?_⟩
  unfold QG
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=x-3) (by linarith:(0:ℝ)<=x-2))
    (by linarith:(0:ℝ)<=x+1)) (sq_nonneg L)]
lemma hqL (x N:ℝ) (hx:0<=x) (hx11:x<=11) (hN:23<=N):
    (N/(x+1)+x/(12*N))*(x/(12*N))<=1/4:=by
  rw [show (N/(x+1)+x/(12*N))*(x/(12*N))=x/(12*(x+1))+x^2/(144*N^2) by
    first | (field_simp;ring1) | field_simp]
  have:x/(12*(x+1))<=1/12:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have:x^2/(144*N^2)<=1/12:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  linarith
lemma gM0 (x:ℝ) (h3:3<=x):0<=gM x:=
  mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
lemma gMb (x b:ℝ) (h3:3<=x) (hb:x<=b):gM x<=x*((b-1)*(b-2)*(b-3)):=by
  have h:=mul_le_mul (mul_le_mul (by linarith:x-1<=b-1) (by linarith:x-2<=b-2) (by linarith)
    (by linarith)) (by linarith:x-3<=b-3) (by linarith) (by nlinarith)
  unfold gM;nlinarith [mul_le_mul_of_nonneg_left h (by linarith:(0:ℝ)<=x)]
lemma ey (x L:ℝ) (n j:ℕ) (hL:L=Real.log ((n:ℝ)+1)) (hx:(j:ℝ)<=x):
    Real.exp (-(x*L))<=1/((n:ℝ)+1)^j:=by
  have hN:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hL0:0<=L:=by rw [hL];exact Real.log_nonneg (by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)])
  rw [one_div,<-Real.exp_log hN,<-Real.exp_nat_mul,<-Real.exp_neg,<-hL,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hx hL0]
lemma tQa (x:ℝ) (ha:4<=x):0<=9*((x-3)*(x-2)*(x+1)/12)-3*(x^2/2-4*x/3+1/6)-(2/3-x/2):=by
  have hu:0<=x-4:=by linarith
  rw [show 9*((x-3)*(x-2)*(x+1)/12)-3*(x^2/2-4*x/3+1/6)-(2/3-x/2)=(1/3:ℝ)*(x-4)^0+(21/4:ℝ)*(x-4)^1+(9/2:ℝ)*(x-4)^2+(3/4:ℝ)*(x-4)^3 by ring]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3)))
lemma tQb (x:ℝ) (ha:4<=x):0<=6*((x-3)*(x-2)*(x+1)/12)-(x^2/2-4*x/3+1/6):=by
  have hu:0<=x-4:=by linarith
  rw [show 6*((x-3)*(x-2)*(x+1)/12)-(x^2/2-4*x/3+1/6)=(13/6:ℝ)*(x-4)^0+(35/6:ℝ)*(x-4)^1+(7/2:ℝ)*(x-4)^2+(1/2:ℝ)*(x-4)^3 by ring]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3)))
lemma cBB (x:ℝ) (ha:4<=x) (hb:x<=11):0<=539*(x-4)^2+32-gM x:=by
  unfold gM
  nlinarith [mul_nonneg (sq_nonneg (x-4)) (show (0:ℝ)<=425-10*(x-4)-(x-4)^2 by
    nlinarith [mul_nonneg (by linarith:(0:ℝ)<=x-4) (by linarith:(0:ℝ)<=11-x)]),
    sq_nonneg (x-4-25/79)]
lemma cDG (x:ℝ) (ha:4<=x) (hb:x<=11):0<=4*(6000+G0 x)*(3000*(x-4)^2+G2 x)-(6000*(x-4)+G1 x)^2:=by
  refine WCM107534D4.nn_of 282475249 (by norm_num) (S:=WCM107534D4.bb1 (x-4) (11-x) 10 [12234800,571775440,12398878168,114177991904,585517698864,1833437626608,3576930852432,4250916817536,2845123468416,853776519552,26118192384] 0) ?_
    (WCM107534D4.bb1_nn (by linarith) (by linarith) 10 _ 0)
  simp only [G0,G1,G2,gM,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma cT2 (x:ℝ) (ha:4<=x) (hb:x<=11):0<=1-(1/23)^2*((x+1)*(2*x^2-1)/12+50)-(1/23)^3*((x+1)^4*(9/20)/15)-(1/23)^4*((x+1)^4*(9/20*x/8+1078/480)+(x+1)*x*6000/1440+(x+1)^3*3382/360)-(1/23)^5*(3/2*(x+1)^4+(x+1)^3/6):=by
  refine WCM107534D4.nn_of 778864440967200 (by norm_num) (S:=WCM107534D4.bb1 (x-4) (11-x) 5 [40287707350,192994856225,354468913000,298628612400,102661371816,5637966336] 0) ?_
    (WCM107534D4.bb1_nn (by linarith) (by linarith) 5 _ 0)
  simp only [WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma tG1 (x:ℝ) (ha:3<=x):0<=3*x^4-13*x^3+13*x^2+2*x-3:=by
  have hu:0<=x-3:=by linarith
  rw [show 3*x^4-13*x^3+13*x^2+2*x-3=(12:ℝ)*(x-3)^0+(53:ℝ)*(x-3)^1+(58:ℝ)*(x-3)^2+(23:ℝ)*(x-3)^3+(3:ℝ)*(x-3)^4 by ring]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3))) (mul_nonneg (by norm_num) (pow_nonneg hu 4)))
lemma tbe (x:ℝ) (ha:3<=x):0<=be x:=by
  have hu:0<=x-3:=by linarith
  rw [show be x=(2/3:ℝ)*(x-3)^0+(5/3:ℝ)*(x-3)^1+(1/2:ℝ)*(x-3)^2 by simp only [be];ring]
  exact (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2)))
lemma tG0 (x:ℝ) (ha:3<=x):0<=15*x^4-40*x^3+30*x-1:=by
  have hu:0<=x-3:=by linarith
  rw [show 15*x^4-40*x^3+30*x-1=(224:ℝ)*(x-3)^0+(570:ℝ)*(x-3)^1+(450:ℝ)*(x-3)^2+(140:ℝ)*(x-3)^3+(15:ℝ)*(x-3)^4 by ring]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3))) (mul_nonneg (by norm_num) (pow_nonneg hu 4)))
lemma tK2 (x:ℝ) (ha:3<=x):0<=2*G0 x-5*((x+1)*x*(3*x+2)):=by
  have hu:0<=x-3:=by linarith
  rw [show 2*G0 x-5*((x+1)*x*(3*x+2))=(236:ℝ)*(x-3)^0+(1715:ℝ)*(x-3)^1+(1640:ℝ)*(x-3)^2+(545:ℝ)*(x-3)^3+(60:ℝ)*(x-3)^4 by simp only [G0];ring]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3))) (mul_nonneg (by norm_num) (pow_nonneg hu 4)))
lemma tG03 (x:ℝ) (ha:3<=x):0<=-(G0 x+3*G1 x):=by
  have hu:0<=x-3:=by linarith
  rw [show-(G0 x+3*G1 x)=(128:ℝ)*(x-3)^0+(1548:ℝ)*(x-3)^1+(2520:ℝ)*(x-3)^2+(1520:ℝ)*(x-3)^3+(390:ℝ)*(x-3)^4+(36:ℝ)*(x-3)^5 by simp only [G0,G1];ring]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (mul_nonneg (by norm_num) (pow_nonneg hu 1))) (mul_nonneg (by norm_num) (pow_nonneg hu 2))) (mul_nonneg (by norm_num) (pow_nonneg hu 3))) (mul_nonneg (by norm_num) (pow_nonneg hu 4))) (mul_nonneg (by norm_num) (pow_nonneg hu 5)))
lemma cT1 (x:ℝ) (ha:3<=x) (hb:x<=4):0<=1-1/23*P1 x (3/20) (9/20)-(1/23)^3*P3 x (3/20) (9/20) (27/20)-(1/23)^4*P4 x:=by
  refine WCM107534D4.nn_of 1343236800 (by norm_num) (S:=WCM107534D4.bb1 (x-3) (4-x) 8 [1245094976,9601258704,31979391368,59795891212,68133361799,47839606900,19750370082,4164198028,292736205] 0) ?_
    (WCM107534D4.bb1_nn (by linarith) (by linarith) 8 _ 0)
  simp only [P1,P3,P4,be,G1,gB,gM,WCM107534D4.bb1,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceSub,Nat.reduceAdd]
  ring
lemma phiII (x L v:ℝ) (hx4:4<=x) (hx11:x<=11) (hv0:0<=v) (hvL:v<=L):
    Real.exp (-((x-4)*v))*(gM x+0*v+0*v^2)<=gM x∧
    Real.exp (-((x-4)*v))*(-gA x+-gM x*v+-0*v^2)<=3382∧
    Real.exp (-((x-4)*v))*(gB x+hB x*v+gM x*v^2)<=1078+32*L^2∧
    Real.exp (-((x-4)*v))*(-G0 x+-G1 x*v+-G2 x*v^2)<=6000:=by
  have ha:0<=(x-4)*v:=mul_nonneg (by linarith) hv0
  have he:=Real.quadratic_le_exp_of_nonneg ha
  have he1:Real.exp (-((x-4)*v))<=1:=Real.exp_le_one_iff.mpr (by linarith)
  have he0:=(Real.exp_pos (-((x-4)*v))).le
  have hM:=gM0 x (by linarith)
  have hq:0<=(2*x-3)*(x^2-3*x+1):=mul_nonneg (by linarith) (by nlinarith)
  refine ⟨?_,?_,?_,?_⟩
  ·simp only [zero_mul,add_zero];exact mul_le_of_le_one_left hM he1
  · have h1:(2*x-3)*(x^2-3*x+1)<=19*89:=
      mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by norm_num)
    calc _<=Real.exp (-((x-4)*v))*(-gA x):=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hM hv0]) he0
      _<=-gA x:=mul_le_of_le_one_left (by unfold gA;linarith) he1
      _<=3382:=by unfold gA;linarith
  · rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have c2:=cBB x hx4 hx11
    have c0:0<=1078-gB x:=by
      unfold gB;nlinarith [mul_nonneg (by linarith:(0:ℝ)<=11-x) (by linarith:(0:ℝ)<=x+8)]
    have c1:0<=-hB x:=by unfold hB;linarith
    have h2:=mul_le_mul_of_nonneg_right (Real.one_le_exp ha) (show (0:ℝ)<=32*L^2 by positivity)
    have h3:=pow_le_pow_left₀ hv0 hvL 2
    nlinarith [mul_nonneg (add_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=1078) (by linarith:(0:ℝ)<=x-4))
      c1) hv0,mul_nonneg c2 (sq_nonneg v)]
  · rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have hD:=cDG x hx4 hx11
    have hG2:0<G2 x:=by
      unfold G2 gM
      exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (by positivity)
    obtain ⟨q0,h0⟩:∃ q,q=6000+G0 x:=⟨_,rfl⟩
    obtain ⟨q1,h1⟩:∃ q,q=6000*(x-4)+G1 x:=⟨_,rfl⟩
    obtain ⟨q2,h2⟩:∃ q,q=3000*(x-4)^2+G2 x:=⟨_,rfl⟩
    rw [ <-h0,<-h1,<-h2] at hD
    have hq2:0<q2:=by rw [h2];positivity
    have key:4*q2*(q0+q1*v+q2*v^2)=(2*q2*v+q1)^2+(4*q0*q2-q1^2):=by ring
    have hQ:0<=q0+q1*v+q2*v^2:=
      (mul_nonneg_iff_of_pos_left (by positivity:(0:ℝ)<4*q2)).mp (by rw [key];positivity)
    rw [h0,h1,h2] at hQ
    nlinarith [hQ,he]
lemma finII (x ν κ:ℝ) (hx4:4<=x) (hx11:x<=11) (hν0:0<ν) (hν:ν<=1/23) (hκ0:0<=κ)
    (hκ:κ<=9/20):0<=TII x ν κ:=by
  have hs:0<x+1:=by linarith
  have e:TII x ν κ=1-ν^2*((x+1)*(2*x^2-1)/12+50)-ν^3*((x+1)^4*κ/15)
      -ν^4*((x+1)^4*(κ*x/8+1078/480)+(x+1)*x*6000/1440+(x+1)^3*3382/360)
      -ν^5*(3/2*(x+1)^4+(x+1)^3/6)+12*(x+1)^3*(ν^4/12+ν^3*3382/720)^2:=by
    unfold TII;ring
  rw [e]
  have k2:0<=(x+1)*(2*x^2-1)/12+50:=by
    nlinarith [mul_nonneg hs.le (show (0:ℝ)<=2*x^2-1 by nlinarith)]
  have b2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν0.le hν 2) k2
  have b3:=mul_le_mul (pow_le_pow_left₀ hν0.le hν 3)
    (show (x+1)^4*κ/15<=(x+1)^4*(9/20)/15 by gcongr) (by positivity) (by positivity)
  have b4:=mul_le_mul (pow_le_pow_left₀ hν0.le hν 4) (show (x+1)^4*(κ*x/8+1078/480)
    +(x+1)*x*6000/1440+(x+1)^3*3382/360<=(x+1)^4*(9/20*x/8+1078/480)
    +(x+1)*x*6000/1440+(x+1)^3*3382/360 by gcongr) (by positivity) (by positivity)
  have b5:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν0.le hν 5)
    (show (0:ℝ)<=3/2*(x+1)^4+(x+1)^3/6 by positivity)
  have c:=cT2 x hx4 hx11
  have hsq:0<=12*(x+1)^3*(ν^4/12+ν^3*3382/720)^2:=by positivity
  linarith
lemma convII (x N L:ℝ) (hN:0<N) (hx:0<=x):CT x N ((L^2*x/12+1)*(1/N^4)
    +(1078+32*L^2)/N^3/720) (6000/N^3/720) (1/(12*N)-1/12*(1/N^4)
    -3382/N^3/720)=N/(6*(x+1)^4)*TII x (1/N) (L^2/N):=by
  have hs:(x+1)≠0:=by positivity
  have hN':=hN.ne'
  unfold CT TII
  field_simp
  ring
lemma convI (x N L:ℝ) (hN:0<N) (hx:0<=x):CT x N ((L^2*x/12+1)*(1/N^3)
    +(gB x+gM x*L^2)/N^3*(1+L)/720) (be x*L*(1/N^3)
    +(-G0 x+-G1 x*L)/N^3*(1+L)/720) 0
    =N/(6*(x+1)^4)*TI x (1/N) (L/N) (L^2/N) (L^3/N):=by
  have hs:(x+1)≠0:=by positivity
  have hN':=hN.ne'
  unfold CT TI
  field_simp
  ring
set_option maxHeartbeats 2000000 in
theorem stripII (n:ℕ) (hn:22<=n) (x:ℝ) (hx4:4<=x) (hx11:x<=11):
    0<=WCM107534W.Fnf n x:=by
  obtain ⟨hN23,hL3,hl1,hl2,-⟩:=setup n hn
  rw [fnf_eq]
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL] at hL3 hl1 hl2 ⊢
  have hN:(0:ℝ)<(n:ℝ)+1:=by linarith
  have hs:(0:ℝ)<x+1:=by linarith
  obtain ⟨hp0,hp1,hBp,hAp,-⟩:=pf x L (by linarith) (by linarith)
  have hy0:0<=Real.exp (-(x*L)):=(Real.exp_pos _).le
  have hy:=ey x L n 4 hL (by push_cast;linarith)
  have hM:=gM0 x (by linarith)
  have hMu:=famM 1 x L n hL hs (fun _=>0) (fun k _ t _=>by
    simp only [fam,one_mul,zero_mul,add_zero];exact mul_nonneg (Real.exp_pos _).le hM)
  have hMl:=famM (-1) x L n hL hs (fun _=>-(1/((n:ℝ)+1)^4*gM x)) (fun k hk t ht=>by
    have:=cII x L n hL _ 0 0 _ (fun v h0 h1=>(phiII x L v hx4 hx11 h0 h1).1) k hk t ht
    beta_reduce;linarith)
  have hAu:=famA 1 x L n hL hs (fun _=>-(1/((n:ℝ)+1)^4*3382)) (fun k hk t ht=>by
    have:=cII x L n hL _ _ _ _ (fun v h0 h1=>(phiII x L v hx4 hx11 h0 h1).2.1) k hk t ht
    rw [fam_neg] at this;beta_reduce;linarith)
  have hBl:=famB (-1) x L n hL hs (fun _=>-(1/((n:ℝ)+1)^4*(1078+32*L^2)))
    (fun k hk t ht=>by
      have:=cII x L n hL _ _ _ _ (fun v h0 h1=>(phiII x L v hx4 hx11 h0 h1).2.2.1) k hk t ht
      beta_reduce;linarith)
  have hGu:=famG 1 x L n hL hs (fun _=>-(1/((n:ℝ)+1)^4*6000)) (fun k hk t ht=>by
    have:=cII x L n hL _ _ _ _ (fun v h0 h1=>(phiII x L v hx4 hx11 h0 h1).2.2.2) k hk t ht
    rw [fam_neg] at this;beta_reduce;linarith)
  have s1:=sII n _ hM
  have s2:=sII n 3382 (by norm_num)
  have s3:=sII n (1078+32*L^2) (by positivity)
  have s4:=sII n 6000 (by norm_num)
  rw [famG_sum] at hGu
  obtain ⟨N,hNd⟩:∃ N,N=(n:ℝ)+1:=⟨_,rfl⟩
  rw [ <-hNd] at hMu hMl hAu hBl hGu s1 s2 s3 s4 hy hN23 hl1 hl2 hN
  simp only [sum_const_zero,neg_zero,zero_div] at hMu
  set S:=∑ k∈Icc 1 n,fam x L x 1 0 0 k
  set A:=∑ k∈Icc 1 n,fam x L x 0 1 0 k
  set B:=∑ k∈Icc 1 n,fam x L x 0 0 1 k
  have hS0:0<=S:=sum_nonneg (fun k _=>by
    simp only [fam,mul_one,zero_mul,add_zero];exact (Real.exp_pos _).le)
  have hQG:QG x L<=0:=by
    unfold QG be
    nlinarith [tQa x hx4,mul_nonneg (by linarith:(0:ℝ)<=L-3) (add_nonneg (mul_nonneg
      (show (0:ℝ)<=(x-3)*(x-2)*(x+1)/12 by
        have:=mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=x-3) (by linarith:(0:ℝ)<=x-2))
          (by linarith:(0:ℝ)<=x+1)
        linarith) (by linarith:(0:ℝ)<=L-3)) (tQb x hx4))]
  have hyQ:=mul_le_mul_of_nonneg_left hQG hy0
  have hyp:=mul_le_mul_of_nonneg_left hp0 hy0
  have hyp1:=mul_le_mul_of_nonneg_left hp1 hy0
  have hyx:=mul_le_mul_of_nonneg_left hy (show 0<=x/12 by linarith)
  have hyB:=mul_le_mul_of_nonneg_left hBp hy0
  have hyB2:=mul_le_mul_of_nonneg_left hy (show 0<=L^2*x/12+1 by positivity)
  have hyA:=mul_le_mul_of_nonneg_left hAp hy0
  have hρ0:0<=1/(12*N)-1/12*(1/N^4)-3382/N^3/720:=by
    rw [show 1/(12*N)-1/12*(1/N^4)-3382/N^3/720=
      (60*N^3-60-3382*N)/(720*N^4) by first | (field_simp;ring1) | field_simp]
    exact div_nonneg (by nlinarith [mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=N-23) hN.le) hN.le])
      (by positivity)
  have hr:0<=x/(12*N)-x/12*(1/N^4)-gM x/N^3/720:=by
    rw [show x/(12*N)-x/12*(1/N^4)-gM x/N^3/720=
      (60*x*N^3-60*x-gM x*N)/(720*N^4) by first | (field_simp;ring1) | field_simp]
    have hg':gM x<=720*x:=by nlinarith [gMb x 11 (by linarith) hx11]
    have hN3:0<=N^3-12*N-1:=by
      nlinarith [mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=N-23) hN.le) hN.le]
    exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hg' hN.le,mul_nonneg (by linarith:(0:ℝ)<=x) hN3])
      (by positivity)
  apply core x N S A B (1/(12*N)-1/12*(1/N^4)-3382/N^3/720)
    ((L^2*x/12+1)*(1/N^4)+(1078+32*L^2)/N^3/720) (6000/N^3/720)
    (by linarith) hN hS0 (by linarith) (by linarith)
    (pow_le_pow_left₀ hρ0 (by linarith) 2) (by linarith) (by positivity) (by linarith) (by positivity)
    (hqL x N (by linarith) hx11 hN23)
  have h:=finII x (1/N) (L^2/N) hx4 hx11 (by positivity)
    (by rw [div_le_div_iff₀ hN (by norm_num)];linarith) (by positivity) (by rw [div_le_iff₀ hN];linarith)
  rw [convII x N L hN (by linarith)]
  exact mul_nonneg (by positivity) h
lemma phiI (x L v:ℝ) (hx3:3<=x) (hv0:0<=v) (hvL:v<=L):
    gB x+hB x*v+gM x*v^2<=gB x+gM x*L^2∧
    -G0 x+-G1 x*v+-G2 x*v^2<=-G0 x+-G1 x*L:=by
  have hM:=gM0 x hx3
  have hq:0<=(2*x-3)*(x^2-3*x+1):=mul_nonneg (by linarith) (by nlinarith)
  have hG1:=tG1 x hx3
  constructor
  ·unfold hB;nlinarith [mul_nonneg hq hv0,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvL 2) hM]
  · unfold G1 G2
    nlinarith [mul_le_mul_of_nonneg_left hvL (mul_nonneg (by linarith:(0:ℝ)<=x+1) hG1),
      mul_nonneg (mul_nonneg hM (sq_nonneg (x+1))) (sq_nonneg v)]
set_option maxHeartbeats 1000000 in
lemma finI (x ν l κ μ:ℝ) (hx3:3<=x) (hx4:x<=4) (hν0:0<ν) (hν:ν<=1/23) (hl0:3*ν<=l)
    (hl:l<=3/20) (hκ0:0<=κ) (hκ:κ<=9/20) (hμ0:0<=μ) (hμ:μ<=27/20):0<=TI x ν l κ μ:=by
  have e:TI x ν l κ μ=1-ν*P1 x l κ+ν*l*G0 x/120-ν^2*((x+1)*x*(3*x+2)/12
      -G0 x/120)-ν^3*P3 x l κ μ+ν^3*((x+1)*x/2)*l*G0 x/720-ν^4*P4 x
      +ν^4*(x+1)*x*G0 x/1440:=by
    unfold TI P1 P3 P4;ring
  rw [e]
  have hl':0<=l:=by linarith
  have hG0:0<=G0 x:=by have:=tG0 x hx3;unfold G0;linarith
  have hG1:0<=-G1 x:=by have:=tG1 x hx3;unfold G1;nlinarith [mul_nonneg (by linarith:(0:ℝ)<=x+1) this]
  have hbe:=tbe x hx3
  have hM:=gM0 x hx3
  have hB0:0<=gB x:=by unfold gB;nlinarith
  have hs4:0<=(x+1)^4:=by positivity
  have hsx:0<=(x+1)*x:=by positivity
  have p1:P1 x l κ<=P1 x (3/20) (9/20):=by
    unfold P1
    nlinarith [mul_nonneg hbe (by linarith:(0:ℝ)<=3/20-l),mul_nonneg hG1 (by linarith:(0:ℝ)<=3/5-l-κ)]
  have p3:P3 x l κ μ<=P3 x (3/20) (9/20) (27/20):=by
    unfold P3
    nlinarith [mul_nonneg (mul_nonneg hsx hbe) (by linarith:(0:ℝ)<=3/20-l),
      mul_nonneg (mul_nonneg hsx hG1) (by linarith:(0:ℝ)<=3/5-l-κ),
      mul_nonneg (mul_nonneg hs4 (by linarith:(0:ℝ)<=x)) (by linarith:(0:ℝ)<=9/20-κ),
      mul_nonneg (mul_nonneg hs4 hB0) (by linarith:(0:ℝ)<=3/20-l),
      mul_nonneg (mul_nonneg hs4 hM) (by linarith:(0:ℝ)<=9/5-κ-μ)]
  have hP1:0<=P1 x l κ:=by unfold P1;positivity
  have hP3:0<=P3 x l κ μ:=by unfold P3;positivity
  have hP4:0<=P4 x:=by unfold P4;positivity
  have b1:=mul_le_mul hν p1 hP1 (by norm_num)
  have b2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl0 hν0.le) hG0
  have b3:=mul_nonneg (sq_nonneg ν) (tK2 x hx3)
  have b4:=mul_le_mul (pow_le_pow_left₀ hν0.le hν 3) p3 hP3 (by norm_num)
  have b5:0<=ν^3*((x+1)*x/2)*l*G0 x/720:=by positivity
  have b6:0<=ν^4*(x+1)*x*G0 x/1440:=by positivity
  have b7:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν0.le hν 4) hP4
  have c:=cT1 x hx3 hx4
  linarith
set_option maxHeartbeats 2000000 in
theorem stripI (n:ℕ) (hn:22<=n) (x:ℝ) (hx3:3<=x) (hx4:x<=4):
    0<=WCM107534W.Fnf n x:=by
  obtain ⟨hN23,hL3,hl1,hl2,hl3⟩:=setup n hn
  rw [fnf_eq]
  obtain ⟨L,hL⟩:∃ L,L=Real.log ((n:ℝ)+1):=⟨_,rfl⟩
  rw [ <-hL] at hL3 hl1 hl2 hl3 ⊢
  have hN:(0:ℝ)<(n:ℝ)+1:=by linarith
  have hs:(0:ℝ)<x+1:=by linarith
  obtain ⟨hp0,hp1,hBp,-,hQ⟩:=pf x L hx3 (by linarith)
  have hy0:0<=Real.exp (-(x*L)):=(Real.exp_pos _).le
  have hy:=ey x L n 3 hL (by push_cast;linarith)
  have hM:=gM0 x hx3
  have hg:gM x<=24:=by nlinarith [gMb x 4 hx3 hx4]
  have hG1:0<=-G1 x:=by have:=tG1 x hx3;unfold G1;nlinarith [mul_nonneg (by linarith:(0:ℝ)<=x+1) this]
  have hC:0<=-G0 x+-G1 x*L:=by
    have:=tG03 x hx3;nlinarith [mul_le_mul_of_nonneg_left hL3 hG1]
  have hB0:0<=gB x:=by unfold gB;nlinarith
  have hMu:=famM 1 x L n hL hs (fun _=>0) (fun k _ t _=>by
    simp only [fam,one_mul,zero_mul,add_zero];exact mul_nonneg (Real.exp_pos _).le hM)
  have hMl:=famM (-1) x L n hL hs (fun k=>-(1/((n:ℝ)+1)^3*gM x/k)) (fun k hk t ht=>by
    have:=cI x L n hL hx3 (gM x) 0 0 (gM x) hM (fun v _ _=>by simp) k hk t ht
    beta_reduce;linarith)
  have hBl:=famB (-1) x L n hL hs (fun k=>-(1/((n:ℝ)+1)^3*(gB x+gM x*L^2)/k))
    (fun k hk t ht=>by
      have:=cI x L n hL hx3 _ _ _ _ (by positivity) (fun v h0 h1=>(phiI x L v hx3 h0 h1).1) k hk t ht
      beta_reduce;linarith)
  have hGu:=famG 1 x L n hL hs (fun k=>-(1/((n:ℝ)+1)^3*(-G0 x+-G1 x*L)/k))
    (fun k hk t ht=>by
      have:=cI x L n hL hx3 _ _ _ _ hC (fun v h0 h1=>(phiI x L v hx3 h0 h1).2) k hk t ht
      rw [fam_neg] at this;beta_reduce;linarith)
  have s1:=sI n _ hM
  have s3:=sI n (gB x+gM x*L^2) (by positivity)
  have s4:=sI n _ hC
  rw [famG_sum] at hGu
  rw [ <-hL] at s1 s3 s4
  obtain ⟨N,hNd⟩:∃ N,N=(n:ℝ)+1:=⟨_,rfl⟩
  rw [ <-hNd] at hMu hMl hBl hGu s1 s3 s4 hy hN23 hl1 hl2 hl3 hN
  simp only [sum_const_zero,neg_zero,zero_div] at hMu
  set S:=∑ k∈Icc 1 n,fam x L x 1 0 0 k
  set A:=∑ k∈Icc 1 n,fam x L x 0 1 0 k
  set B:=∑ k∈Icc 1 n,fam x L x 0 0 1 k
  have hS0:0<=S:=sum_nonneg (fun k _=>by
    simp only [fam,mul_one,zero_mul,add_zero];exact (Real.exp_pos _).le)
  have hbe:=tbe x hx3
  have hyp:=mul_le_mul_of_nonneg_left hp0 hy0
  have hyp1:=mul_le_mul_of_nonneg_left hp1 hy0
  have hyx:=mul_le_mul_of_nonneg_left hy (show 0<=x/12 by linarith)
  have hyB:=mul_le_mul_of_nonneg_left hBp hy0
  have hyB2:=mul_le_mul_of_nonneg_left hy (show 0<=L^2*x/12+1 by positivity)
  have hyQ:=mul_le_mul_of_nonneg_left hQ hy0
  have hyQ2:=mul_le_mul_of_nonneg_left hy (show 0<=be x*L by positivity)
  have hr:0<=x/(12*N)-x/12*(1/N^3)-gM x/N^3*(1+L)/720:=by
    rw [show x/(12*N)-x/12*(1/N^3)-gM x/N^3*(1+L)/720=
      (60*x*N^2-60*x-gM x*(1+L))/(720*N^3) by first | (field_simp;ring1) | field_simp]
    exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hg (by linarith:(0:ℝ)<=1+L),
      mul_le_mul_of_nonneg_right hx3 (sq_nonneg N)]) (by positivity)
  apply core x N S A B 0 ((L^2*x/12+1)*(1/N^3)+(gB x+gM x*L^2)/N^3*(1+L)/720)
    (be x*L*(1/N^3)+(-G0 x+-G1 x*L)/N^3*(1+L)/720)
    (by linarith) hN hS0 (by linarith) (by linarith) (le_of_eq_of_le (by norm_num) (sq_nonneg _)) (by linarith)
    (by positivity) (by linarith) (by positivity) (hqL x N (by linarith) (by linarith) hN23)
  have h:=finI x (1/N) (L/N) (L^2/N) (L^3/N) hx3 hx4 (by positivity)
    (by rw [div_le_div_iff₀ hN (by norm_num)];linarith)
    (by rw [mul_one_div,div_le_div_iff₀ hN hN];nlinarith) (by rw [div_le_iff₀ hN];linarith)
    (by positivity) (by rw [div_le_iff₀ hN];linarith) (by positivity) (by rw [div_le_iff₀ hN];linarith)
  rw [convI x N L hN (by linarith)]
  exact mul_nonneg (by positivity) h
end WCP107534H6
namespace WCP107534Fill
theorem slot_s3 (n:ℕ) (hn:22<=n) (x:ℝ) (hx3:3<=x) (hxX:x<=10):
    0<=WCM107534W.Fnf n x:=by
  rcases le_total x 4 with h | h
  ·exact WCP107534H6.stripI n hn x hx3 h
  ·exact WCP107534H6.stripII n hn x h (by linarith)
end WCP107534Fill
namespace WCP107534H8
open Finset
noncomputable def ev:List ℤ->ℝ->ℝ
  | [],_=>0
  | c::cs,x=>(c:ℝ)+x*ev cs x
noncomputable def padd (p:List ℤ):List ℤ->List ℤ:=
  List.rec (motive:=fun _=>List ℤ->List ℤ) (fun q=>q)
    (fun a p ih q=>List.rec (motive:=fun _=>List ℤ) (a::p) (fun b q _=>Int.add a b::ih q) q) p
noncomputable def psm (k:ℤ) (p:List ℤ):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) [] (fun a _ ih=>Int.mul k a::ih) p
noncomputable def pmul (p q:List ℤ):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) [] (fun a _ ih=>padd (psm a q) (Int.ofNat 0::ih)) p
noncomputable def psq (p:List ℤ):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) []
    (fun a r ih=>Int.mul a a::padd (psm (Int.add a a) r) (Int.ofNat 0::ih)) p
noncomputable def psub (p q:List ℤ):List ℤ:=padd p (psm (Int.negSucc 0) q)
noncomputable def nsum (p:List ℤ):ℤ:=
  List.rec (motive:=fun _=>ℤ) (Int.ofNat 0)
    (fun c _ ih=>Int.casesOn (motive:=fun _=>ℤ) c (fun _=>ih) (fun _=>Int.add c ih)) p
noncomputable def nnb (v:ℤ):Bool:=Int.casesOn (motive:=fun _=>Bool) v (fun _=>true) (fun _=>false)
noncomputable def posb (v:ℤ):Bool:=
  Int.casesOn (motive:=fun _=>Bool) v (fun k=>Nat.casesOn (motive:=fun _=>Bool) k false (fun _=>true))
    (fun _=>false)
noncomputable def okL (p:List ℤ):Bool:=
  List.rec (motive:=fun _=>Bool) true (fun c cs _=>nnb (Int.add c (nsum cs))) p
noncomputable def okS (p:List ℤ):Bool:=
  List.rec (motive:=fun _=>Bool) false (fun c cs _=>posb (Int.add c (nsum cs))) p
lemma nnb_sound (v:ℤ) (h:nnb v=true):0<=v:=by
  cases v with
  | ofNat k=>exact Int.natCast_nonneg k
  | negSucc k=>simp [nnb] at h
lemma posb_sound (v:ℤ) (h:posb v=true):0<v:=by
  cases v with
  | ofNat k=>cases k with
    | zero=>simp [posb] at h
    | succ k=>exact Int.natCast_pos.mpr (Nat.succ_pos k)
  | negSucc k=>simp [posb] at h
lemma ev_padd:∀ (p q:List ℤ) (x:ℝ),ev (padd p q) x=ev p x+ev q x
  | [],q,x=>by simp [padd,ev]
  | a::p,[],x=>by simp [padd,ev]
  | a::p,b::q,x=>by
    have e:padd (a::p) (b::q)=Int.add a b::padd p q:=rfl
    rw [e];simp only [ev,ev_padd p q x,Int.add_def];push_cast;ring
lemma ev_psm (k:ℤ):∀ (p:List ℤ) (x:ℝ),ev (psm k p) x=k*ev p x
  | [],x=>by simp [psm,ev]
  | a::p,x=>by
    have e:psm k (a::p)=Int.mul k a::psm k p:=rfl
    rw [e];simp only [ev,ev_psm k p x,Int.mul_def];push_cast;ring
lemma ev_pmul:∀ (p q:List ℤ) (x:ℝ),ev (pmul p q) x=ev p x*ev q x
  | [],q,x=>by simp [pmul,ev]
  | a::p,q,x=>by
    have e:pmul (a::p) q=padd (psm a q) (Int.ofNat 0::pmul p q):=rfl
    rw [e];simp only [ev_padd,ev_psm,ev,ev_pmul p q x];push_cast;ring
lemma ev_psq:∀ (p:List ℤ) (x:ℝ),ev (psq p) x=ev p x^2
  | [],x=>by simp [psq,ev]
  | a::p,x=>by
    have e:psq (a::p)=Int.mul a a::padd (psm (Int.add a a) p) (Int.ofNat 0::psq p):=rfl
    rw [e];simp only [ev,ev_padd,ev_psm,ev_psq p x,Int.mul_def,Int.add_def];push_cast;ring
lemma ev_psub (p q:List ℤ) (x:ℝ):ev (psub p q) x=ev p x-ev q x:=by
  simp only [psub,ev_padd,ev_psm];push_cast;ring
lemma nsum_cons (c:ℤ) (cs:List ℤ):nsum (c::cs)=min c 0+nsum cs:=by
  cases c with
  | ofNat k=>
    have e:nsum (Int.ofNat k::cs)=nsum cs:=rfl
    rw [e,Int.ofNat_eq_coe,min_eq_right (Int.natCast_nonneg k)];simp
  | negSucc k=>
    have e:nsum (Int.negSucc k::cs)=Int.add (Int.negSucc k) (nsum cs):=rfl
    rw [e,min_eq_left (Int.negSucc_lt_zero k).le,Int.add_def]
lemma nsum_nonpos:∀ p:List ℤ,nsum p<=0
  | []=>le_of_eq rfl
  | c::cs=>by rw [nsum_cons];have:=min_le_right c 0;have:=nsum_nonpos cs;omega
lemma nsum_le (s:ℝ) (h0:0<=s) (h1:s<=1):∀ p:List ℤ,((nsum p:ℤ):ℝ)<=ev p s
  | []=>by simp [ev];exact le_of_eq (by exact_mod_cast (rfl:nsum []=0))
  | c::cs=>by
    have ih:=nsum_le s h0 h1 cs
    have hn:((nsum cs:ℤ):ℝ)<=0:=by exact_mod_cast nsum_nonpos cs
    rw [nsum_cons];simp only [ev];push_cast
    have h4:s*((nsum cs:ℤ):ℝ)<=s*ev cs s:=mul_le_mul_of_nonneg_left ih h0
    have h5:((nsum cs:ℤ):ℝ)<=s*((nsum cs:ℤ):ℝ):=by nlinarith
    have h6:min (c:ℝ) 0<=(c:ℝ):=min_le_left _ _
    linarith
lemma ev_ge (p:List ℤ) (s:ℝ) (h0:0<=s) (h1:s<=1):
    ∀ c:ℤ,((Int.add c (nsum p):ℤ):ℝ)<=ev (c::p) s:=by
  intro c
  have:=nsum_le s h0 h1 p
  have hn:((nsum p:ℤ):ℝ)<=0:=by exact_mod_cast nsum_nonpos p
  have h5:((nsum p:ℤ):ℝ)<=s*((nsum p:ℤ):ℝ):=by nlinarith
  have h4:s*((nsum p:ℤ):ℝ)<=s*ev p s:=mul_le_mul_of_nonneg_left this h0
  simp only [ev,Int.add_def];push_cast;linarith
lemma okL_sound (p:List ℤ) (h:okL p=true) (s:ℝ) (h0:0<=s) (h1:s<=1):0<=ev p s:=by
  cases p with
  | nil=>simp [ev]
  | cons c cs=>
    have h':0<=Int.add c (nsum cs):=nnb_sound _ h
    have:=ev_ge cs s h0 h1 c
    have:(0:ℝ)<=((Int.add c (nsum cs):ℤ):ℝ):=by exact_mod_cast h'
    linarith
lemma okS_sound (p:List ℤ) (h:okS p=true) (s:ℝ) (h0:0<=s) (h1:s<=1):0<ev p s:=by
  cases p with
  | nil=>exact absurd h (by simp [okS])
  | cons c cs=>
    have h':0<Int.add c (nsum cs):=posb_sound _ h
    have:=ev_ge cs s h0 h1 c
    have:(0:ℝ)<((Int.add c (nsum cs):ℤ):ℝ):=by exact_mod_cast h'
    linarith
lemma ev_append:∀ (l1 l2:List ℤ) (t:ℝ),ev (l1++l2) t=ev l1 t+t^l1.length*ev l2 t
  | [],l2,t=>by simp [ev]
  | c::l1,l2,t=>by simp only [List.cons_append,ev,ev_append l1 l2 t,List.length_cons];ring
lemma ev_mapRange (f:ℕ->ℤ) (t:ℝ):∀ n:ℕ,
    ev ((List.range n).map f) t=∑ k∈range n,(f k:ℝ)*t^k
  | 0=>by simp [ev]
  | n+1=>by
    rw [List.range_succ,List.map_append,ev_append,ev_mapRange f t n,Finset.sum_range_succ]
    simp [ev];ring
def ecoef (σ c cd:ℤ) (n k:ℕ):ℤ:=σ^k*c^k*cd^(n-k)*((n:ℤ)*(Nat.descFactorial n (n-k):ℤ))
def epoly (σ c cd:ℤ) (n:ℕ) (ε:ℤ):List ℤ:=
  (List.range n).map (ecoef σ c cd n)++[ε*((n:ℤ)+1)*c^n]
lemma ev_epoly (σ c cd:ℤ) (n:ℕ) (hn:0<n) (ε:ℤ) (hcd:(cd:ℝ)≠0) (t:ℝ):
    ev (epoly σ c cd n ε) t=(n*n.factorial*(cd:ℝ)^n)*
      (∑ k∈range n,(σ*c*t/cd)^k/k.factorial+
        ε*((c*t/cd)^n*(((n:ℝ)+1)/(n.factorial*n)))):=by
  rw [epoly,ev_append,ev_mapRange,List.length_map,List.length_range,
    mul_add (↑n*↑n.factorial*(cd:ℝ)^n),Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk':k<=n:=(Finset.mem_range.mp hk).le
    have hf:(k.factorial:ℝ)*(Nat.descFactorial n (n-k):ℝ)=n.factorial:=by
      have:=Nat.factorial_mul_descFactorial (show n-k<=n by omega)
      rw [show n-(n-k)=k by omega] at this
      exact_mod_cast this
    have hkf:(k.factorial:ℝ)≠0:=by positivity
    have hcdk:(cd:ℝ)^n=(cd:ℝ)^(n-k)*(cd:ℝ)^k:=by
      rw [ <-pow_add];congr 1;omega
    simp only [ecoef];push_cast
    rw [hcdk,div_pow,mul_pow,mul_pow,<-hf]
    field_simp
  · simp [ev]
    have hn':(n:ℝ)≠0:=by exact_mod_cast hn.ne'
    have hnf:(n.factorial:ℝ)≠0:=by positivity
    rw [div_pow,mul_pow]
    field_simp
lemma exp_epoly (σ c cd:ℤ) (n:ℕ) (hn:0<n) (hσ:σ=1∨σ=-1) (hc:0<=c) (hcd:0<cd)
    (hccd:c<=cd) (t:ℝ) (ht0:0<=t) (ht1:t<=1):
    ev (epoly σ c cd n (-1)) t/(n*n.factorial*(cd:ℝ)^n)<=Real.exp (σ*c*t/cd)∧
    Real.exp (σ*c*t/cd)<=ev (epoly σ c cd n 1) t/(n*n.factorial*(cd:ℝ)^n):=by
  have hcd':(0:ℝ)<cd:=by exact_mod_cast hcd
  have hc':(0:ℝ)<=c:=by exact_mod_cast hc
  have hD:(0:ℝ)<n*n.factorial*(cd:ℝ)^n:=by positivity
  have hay: |(σ:ℝ)*c*t/cd| =c*t/cd:=by
    rcases hσ with h | h<;>subst h<;>push_cast
    ·rw [one_mul,abs_of_nonneg (by positivity)]
    ·rw [show (-1:ℝ)*c*t/cd=-(c*t/cd) by ring,abs_neg,abs_of_nonneg (by positivity)]
  have hy1: |(σ:ℝ)*c*t/cd| <=1:=by
    rw [hay,div_le_one hcd']
    have:(c:ℝ)<=cd:=by exact_mod_cast hccd
    nlinarith
  have hb:=Real.exp_bound hy1 hn
  rw [hay] at hb
  have hb':=abs_le.mp hb
  rw [ev_epoly _ _ _ _ hn _ hcd'.ne',ev_epoly _ _ _ _ hn _ hcd'.ne',mul_div_cancel_left₀ _ hD.ne',
    mul_div_cancel_left₀ _ hD.ne']
  push_cast at hb' ⊢
  constructor<;>linarith [hb'.1,hb'.2]
end WCP107534H8
namespace WCP107534H8
open Finset WCM107534I
noncomputable def Dv (E Q qh ah:ℝ):ℝ:=E*qh+ah*Q
noncomputable def P1r (βh ql qh al ah E Q:ℝ):ℝ:=
  ((Dv E Q qh ah+βh*(Dv E Q qh ah-E*qh))^2+(Dv E Q qh ah-E*(ql+al))*Dv E Q qh ah
    -βh^2*((Dv E Q qh ah+E)*(Dv E Q qh ah-E*ql)))^2
  -4*(Dv E Q qh ah+βh*(Dv E Q qh ah-E*qh))^2*(Dv E Q qh ah-E*(ql+al))*Dv E Q qh ah
noncomputable def P2r (βh ql qh ah E Q:ℝ):ℝ:=
  (Dv E Q qh ah+βh*(Dv E Q qh ah-E*qh))^2-βh^2*((Dv E Q qh ah+E)*(Dv E Q qh ah-E*ql))
lemma aux12 (j:ℝ) (hj:3<=j):0<=12*j^2-12*j-1:=by nlinarith
set_option maxHeartbeats 1000000 in
theorem econd_cert (x:ℝ) (j:ℕ) (hj:3<=j) (hx:3<=x) (βh ql qh al ah:ℝ)
    (hβ:Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=βh)
    (hql0:0<ql) (hql:ql<=((j:ℝ)+1)^x/((j:ℝ)+2)^x)
    (hqh:((j:ℝ)+1)^x/((j:ℝ)+2)^x<=qh) (hal0:0<=al)
    (hal:al<=(j:ℝ)^x/((j:ℝ)+2)^x) (hah:(j:ℝ)^x/((j:ℝ)+2)^x<=ah)
    (E Q:ℝ) (hE0:0<E) (hQW:E*(1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ))))<=Q)
    (hP1:0<=P1r βh ql qh al ah E Q) (hP2:0<P2r βh ql qh ah E Q):
    Econd x j:=by
  simp only [P1r,P2r,Dv] at hP1 hP2
  set D:=E*qh+ah*Q with hD
  have hj0:(0:ℝ)<j:=by exact_mod_cast (show 0<j by omega)
  have hj3:(3:ℝ)<=j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hc0:0<((j:ℝ)+2)^x:=Real.rpow_pos_of_pos hN x
  set a1:=((j:ℝ)+1)^x/((j:ℝ)+2)^x with ha1def
  set a2:=(j:ℝ)^x/((j:ℝ)+2)^x with ha2def
  have ha1:0<a1:=div_pos (Real.rpow_pos_of_pos (by positivity) x) hc0
  have ha2:0<a2:=div_pos (Real.rpow_pos_of_pos hj0 x) hc0
  have hx1:(0:ℝ)<x+1:=by linarith
  set W2:=(j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ)) with hW2
  have hW0:0<=W2:=by
    have e:W2=((x+1)^2-(6*j+1)*(x+1)+12*j^2)/(12*j*(x+1)):=by
      rw [hW2];field_simp;ring
    rw [e];apply div_nonneg _ (by positivity)
    have e2:(x+1)^2-(6*j+1)*(x+1)+12*j^2=(x+1-(6*j+1)/2)^2+(12*j^2-12*j-1)/4:=by ring
    have h12:(0:ℝ)<=12*j^2-12*j-1:=aux12 (j:ℝ) hj3
    rw [e2];have:=sq_nonneg (x+1-(6*j+1)/2);linarith
  have hqa:0<qh:=lt_of_lt_of_le ha1 hqh
  have hah0:0<ah:=lt_of_lt_of_le ha2 hah
  have hQW':1+W2<=Q/E:=by rw [le_div_iff₀ hE0,mul_comm];exact hQW
  have hQ0:0<Q:=lt_of_lt_of_le (by positivity) hQW
  have hD0:0<D:=by rw [hD];positivity
  set Su:=D/E with hSu
  have hSu0:0<Su:=by positivity
  have hSue':Su=qh+ah*(Q/E):=by rw [hSu,hD];field_simp
  have hSue:qh+ah*(1+W2)<=Su:=by
    rw [hSue'];linarith [mul_le_mul_of_nonneg_left hQW' hah0.le]
  have hS:σ x (j+1)<=Su*((j:ℝ)+2)^x:=by
    have h:=WCO107534S.S_ems2 x hx j (by omega)
    have e:((j:ℝ)+1)^x+(j:ℝ)^x*(1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ))))=
        (a1+a2*(1+W2))*((j:ℝ)+2)^x:=by
      rw [ha1def,ha2def,hW2];field_simp
    rw [e] at h
    refine le_trans h (mul_le_mul_of_nonneg_right ?_ hc0.le)
    linarith [mul_le_mul_of_nonneg_right hah (show (0:ℝ)<=1+W2 by linarith)]
  set τ:=1/Su with hτ
  have hτ0:0<τ:=by positivity
  have hτE:τ=E/D:=by rw [hτ,hSu];field_simp
  have hqhS:qh<=Su:=by linarith [mul_nonneg hah0.le (show (0:ℝ)<=1+W2 by linarith)]
  have hSτ:Su*τ=1:=by rw [hτ];field_simp
  have hqτ:qh*τ<=1:=by linarith [mul_le_mul_of_nonneg_right hqhS hτ0.le]
  have hql1:ql<=qh:=le_trans hql hqh
  have hβ0:0<=βh:=by
    have h1:0<=Real.log (((j:ℝ)+1)/j):=Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith)
    have h2:0<Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=
      Real.log_pos (by rw [lt_div_iff₀ (by positivity)];linarith)
    exact le_trans (div_nonneg h1 h2.le) hβ
  set A:=(1+τ)*(1-ql*τ) with hA
  set B:=1-(ql+al)*τ with hB
  set C:=1+βh*(1-qh*τ) with hC
  have hXe:C=(D+βh*(D-E*qh))/D:=by rw [hC,hτE];field_simp
  have hYe:B=(D-E*(ql+al))/D:=by rw [hB,hτE];field_simp
  have hZe:A=((D+E)*(D-E*ql))/D^2:=by rw [hA,hτE];field_simp
  have hA0:0<=A:=by
    rw [hA];apply mul_nonneg (by linarith)
    linarith [mul_le_mul_of_nonneg_right hql1 hτ0.le]
  have hB0:0<=B:=by
    rw [hB,sub_nonneg]
    have:(ql+al)<=Su:=by
      linarith [mul_nonneg hah0.le hW0,le_trans hal hah]
    linarith [mul_le_mul_of_nonneg_right this hτ0.le]
  have hB1:B<1:=by rw [hB];linarith [mul_pos (show 0<ql+al by linarith) hτ0]
  have hC1:1<=C:=by rw [hC];linarith [mul_nonneg hβ0 (show 0<=1-qh*τ by linarith)]
  have hD4:0<D^4:=by positivity
  have hP :0<=(C^2+B-βh^2*A)^2-4*C^2*B:=by
    have e:(C^2+B-βh^2*A)^2-4*C^2*B=
        (((D+βh*(D-E*qh))^2+(D-E*(ql+al))*D-βh^2*((D+E)*(D-E*ql)))^2
          -4*(D+βh*(D-E*qh))^2*(D-E*(ql+al))*D)/D^4:=by
      rw [hXe,hYe,hZe];first | (field_simp;ring) | field_simp
    rw [e];exact div_nonneg hP1 hD4.le
  have hCA:βh*Real.sqrt A<C:=by
    have hC2:βh^2*A<C^2:=by
      have e:C^2-βh^2*A=((D+βh*(D-E*qh))^2-βh^2*((D+E)*(D-E*ql)))/D^2:=by
        rw [hXe,hZe];field_simp
      have:0<C^2-βh^2*A:=by rw [e];exact div_pos hP2 (by positivity)
      linarith
    have h1:βh*Real.sqrt A=Real.sqrt (βh^2*A):=by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hβ0]
    rw [h1,<-Real.sqrt_sq (by linarith:(0:ℝ)<=C)]
    exact Real.sqrt_lt_sqrt (by positivity) hC2
  have hF3:0<C+Real.sqrt B-βh*Real.sqrt A:=by
    have:=Real.sqrt_nonneg B;linarith
  have hG:=WCO107534Pi.gen_of_pol βh A B C hβ0 hA0 hB0 hB1 hC1 hP hF3
  have hG2:=le_trans hG (WCO107534Pi.Gam_split βh a1 ql qh al τ hβ0 hτ0.le hql hqh)
  have hG3:=le_trans hG2 (WCO107534Pi.Gam_mono _ βh a1 a2 al τ ha1.le hτ0.le
    (by linarith [mul_le_mul_of_nonneg_right hqh hτ0.le]) hβ hal)
  have hSu2:a1+a2<=Su:=by linarith [mul_nonneg hah0.le hW0]
  have hbN:0<Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)];linarith)
  have hbn:0<=Real.log (((j:ℝ)+1)/j):=Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith)
  rw [hτ] at hG3
  exact WCN107534E.econd_of_Sup x j (by omega) Su hS
    (WCO107534Pi.hU_of_Gam_Su _ _ a1 a2 Su hbN hbn ha1 ha2 hSu2 hG3)
end WCP107534H8
namespace WCP107534H8
open Finset WCM107534I
lemma at_lo (w:ℝ) (hw0:0<=w) (hw1:w<1) (K:ℕ):
    ∑ k∈range K,2*(1/(2*(k:ℝ)+1))*w^(2*k+1)<=Real.log (1+w)-Real.log (1-w):=by
  have h:=Real.hasSum_log_sub_log_of_abs_lt_one (show |w| <1 by rw [abs_of_nonneg hw0];exact hw1)
  exact sum_le_hasSum (range K) (fun i _=>by positivity) h
lemma at_hi (w:ℝ) (hw0:0<=w) (hw1:w<1) (K:ℕ):
    Real.log (1+w)-Real.log (1-w)<=∑ k∈range K,2*(1/(2*(k:ℝ)+1))*w^(2*k+1)
      +2*(1/(2*(K:ℝ)+1))*w^(2*K+1)*(1-w^2)⁻¹:=by
  have h:=Real.hasSum_log_sub_log_of_abs_lt_one (show |w| <1 by rw [abs_of_nonneg hw0];exact hw1)
  set f:=fun k:ℕ=>(2:ℝ)*(1/(2*k+1))*w^(2*k+1) with hf
  have ht:=(hasSum_nat_add_iff' K).mpr h
  have hw2:w^2<1:=by nlinarith
  have hg:=(hasSum_geometric_of_lt_one (sq_nonneg w) hw2).mul_left (2*(1/(2*(K:ℝ)+1))*w^(2*K+1))
  have hle:∀ k:ℕ,f (k+K)<=2*(1/(2*(K:ℝ)+1))*w^(2*K+1)*(w^2)^k:=by
    intro k
    simp only [hf]
    have e:w^(2*(k+K)+1)=w^(2*K+1)*(w^2)^k:=by
      rw [ <-pow_mul,<-pow_add];ring_nf
    rw [e]
    have h1:1/(2*((k+K:ℕ):ℝ)+1)<=1/(2*(K:ℝ)+1):=by
      apply one_div_le_one_div_of_le (by positivity);push_cast;linarith [(Nat.cast_nonneg k:(0:ℝ)<=k)]
    have h2:0<=w^(2*K+1)*(w^2)^k:=by positivity
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have:=hasSum_le hle ht hg
  linarith
def CD:ℤ:=1099511627776
lemma CD_pos:(0:ℝ)<(CD:ℝ):=by norm_num [CD]
def atS (w:ℚ) (K:ℕ):ℚ:=∑ k∈range K,2*(1/(2*(k:ℚ)+1))*w^(2*k+1)
def atT (w:ℚ) (K:ℕ):ℚ:=2*(1/(2*(K:ℚ)+1))*w^(2*K+1)*(1-w^2)⁻¹
def brl (w:ℚ):ℤ:=⌊atS w 12*CD⌋
def brh (w:ℚ):ℤ:=⌈(atS w 12+atT w 12)*CD⌉
lemma br_ok (w:ℚ) (hw0:0<=w) (hw1:w<1):
    ((brl w:ℤ):ℝ)/CD<=Real.log (1+w)-Real.log (1-w)∧
    Real.log (1+w)-Real.log (1-w)<=((brh w:ℤ):ℝ)/CD:=by
  have hw0':(0:ℝ)<=w:=by exact_mod_cast hw0
  have hw1':(w:ℝ)<1:=by exact_mod_cast hw1
  have hCD:(0:ℝ)<CD:=CD_pos
  have eS:((atS w 12:ℚ):ℝ)=∑ k∈range 12,2*(1/(2*(k:ℝ)+1))*(w:ℝ)^(2*k+1):=by
    simp only [atS];push_cast;rfl
  have eT:((atT w 12:ℚ):ℝ)=2*(1/(2*((12:ℕ):ℝ)+1))*(w:ℝ)^(2*12+1)*(1-(w:ℝ)^2)⁻¹:=by
    simp only [atT];push_cast;ring
  constructor
  · have h1:=Int.floor_le (atS w 12*CD)
    have h1':((brl w:ℤ):ℝ)<=((atS w 12:ℚ):ℝ)*CD:=by
      have:=(Rat.cast_le (K:=ℝ)).mpr h1;push_cast at this;simpa [brl] using this
    rw [div_le_iff₀ hCD]
    have:=at_lo (w:ℝ) hw0' hw1' 12
    rw [ <-eS] at this;nlinarith
  · have h1:=Int.le_ceil ((atS w 12+atT w 12)*CD)
    have h1':(((atS w 12:ℚ):ℝ)+((atT w 12:ℚ):ℝ))*CD<=((brh w:ℤ):ℝ):=by
      have:=(Rat.cast_le (K:=ℝ)).mpr h1;push_cast at this;simpa [brh] using this
    rw [le_div_iff₀ hCD]
    have:=at_hi (w:ℝ) hw0' hw1' 12
    rw [ <-eS,<-eT] at this;nlinarith
lemma rpow_split (p m:ℝ) (hp:0<p) (hm:0< m) (x:ℝ) (xe:ℕ):
    p^x/m^x=p^xe/m^xe*Real.exp (-(x-xe)*Real.log (m/p)):=by
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hm,Real.log_div hm.ne' hp.ne']
  rw [ <-Real.exp_log hp,<-Real.exp_log hm,<-Real.exp_nat_mul,<-Real.exp_nat_mul,Real.log_exp,Real.log_exp]
  rw [ <-Real.exp_sub,<-Real.exp_sub,<-Real.exp_add]
  congr 1;ring
def sg (l:Bool):ℤ:=if l then-1 else 1
noncomputable def QLp (j n xe L:ℕ) (l:Bool) (bl bh:ℤ):List ℤ:=psm (((j:ℤ)+1)^xe) (epoly (sg l) (L*(if l then bh else bl)) CD n (-1))
noncomputable def QHp (j n xe L:ℕ) (l:Bool) (bl bh:ℤ):List ℤ:=psm (((j:ℤ)+1)^xe) (epoly (sg l) (L*(if l then bl else bh)) CD n 1)
noncomputable def ALp (j n xe L:ℕ) (l:Bool) (bl bh:ℤ):List ℤ:=psm ((j:ℤ)^xe) (epoly (sg l) (L*(if l then bh else bl)) CD n (-1))
noncomputable def AHp (j n xe L:ℕ) (l:Bool) (bl bh:ℤ):List ℤ:=psm ((j:ℤ)^xe) (epoly (sg l) (L*(if l then bl else bh)) CD n 1)
def Ddn (j n xe:ℕ):ℤ:=((j:ℤ)+2)^xe*((n:ℤ)*(n.factorial:ℤ)*CD^n)
def XPp (xe L:ℕ) (l:Bool):List ℤ:=[(xe:ℤ),(if l then (L:ℤ) else-(L:ℤ))]
noncomputable def EPp (j xe L:ℕ) (l:Bool):List ℤ:=psm (12*j) (padd (XPp xe L l) [1])
noncomputable def QPp (j xe L:ℕ) (l:Bool):List ℤ:=
  padd (psm (6*j) (padd (XPp xe L l) [1])) (padd [12*(j:ℤ)^2] (pmul (XPp xe L l) (padd (XPp xe L l) [1])))
noncomputable def certP (Dd b:ℤ) (E Q QL QH AL AH:List ℤ):List ℤ×List ℤ:=
  let AQ:=pmul AH Q
  let DI:=padd (pmul E QH) AQ
  let XI:=padd (psm CD DI) (psm b AQ)
  let YI:=psub DI (pmul E (padd QL AL))
  let ZI:=pmul (padd DI (psm Dd E)) (psub DI (pmul E QL))
  let X2:=psq XI
  let YD:=pmul YI DI
  let M:=padd (padd X2 (psm (CD^2) YD)) (psm (-(b^2)) ZI)
  (psub (psq M) (psm (4*CD^2) (pmul X2 YD)),psub X2 (psm (b^2) ZI))
def cstOK (j:ℕ) (bl bh cl ch bt:ℤ):Bool:=
  decide (bl<=brl (1/(2*j+3)))&&decide (brh (1/(2*j+3))<=bh)&&decide (cl<=brl (2/(2*j+2)))&&
  decide (brh (2/(2*j+2))<=ch)&&decide (0<bl)&&decide (0<=cl)&&
  decide ((((ch-bl:ℤ):ℚ)/(bl:ℚ))*CD<=bt)
noncomputable def ivOK (j n xe L:ℕ) (l:Bool) (bl bh cl ch bt:ℤ):Bool:=
  decide (0<n)&&decide ((L:ℤ)*bh<=CD)&&decide ((L:ℤ)*ch<=CD)&&
  okS (QLp j n xe L l bl bh)&&okL (ALp j n xe L l cl ch)&&
  (match certP (Ddn j n xe) bt (EPp j xe L l) (QPp j xe L l) (QLp j n xe L l bl bh) (QHp j n xe L l bl bh)
      (ALp j n xe L l cl ch) (AHp j n xe L l cl ch) with
    | (P1,P2)=>okL P1&&okS P2)
end WCP107534H8
namespace WCP107534H8
open Finset WCM107534I
lemma bN_ok (j:ℕ):((brl (1/(2*j+3)):ℤ):ℝ)/CD<=Real.log (((j:ℝ)+2)/((j:ℝ)+1))∧
    Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=((brh (1/(2*j+3)):ℤ):ℝ)/CD:=by
  have hw0:(0:ℚ)<=1/(2*j+3):=by positivity
  have hw1:(1:ℚ)/(2*j+3)<1:=by rw [div_lt_one (by positivity)];linarith [(Nat.cast_nonneg j:(0:ℚ)<=j)]
  have hj:(0:ℝ)<=j:=Nat.cast_nonneg j
  have hw1':(1:ℝ)/(2*j+3)<1:=by rw [div_lt_one (by positivity)];linarith
  have e:Real.log (((j:ℝ)+2)/((j:ℝ)+1))=
      Real.log (1+((1/(2*j+3):ℚ):ℝ))-Real.log (1-((1/(2*j+3):ℚ):ℝ)):=by
    push_cast
    rw [ <-Real.log_div (by positivity) (ne_of_gt (by linarith))]
    congr 1
    rw [div_eq_div_iff (by positivity) (ne_of_gt (by linarith))]
    field_simp;ring
  rw [e];exact br_ok _ hw0 hw1
lemma b2_ok (j:ℕ) (hj:1<=j):((brl (2/(2*j+2)):ℤ):ℝ)/CD<=Real.log (((j:ℝ)+2)/j)∧
    Real.log (((j:ℝ)+2)/j)<=((brh (2/(2*j+2)):ℤ):ℝ)/CD:=by
  have hj1:(1:ℚ)<=j:=by exact_mod_cast hj
  have hw0:(0:ℚ)<=2/(2*j+2):=by positivity
  have hw1:(2:ℚ)/(2*j+2)<1:=by rw [div_lt_one (by positivity)];linarith
  have hj':(1:ℝ)<=j:=by exact_mod_cast hj
  have hw1':(2:ℝ)/(2*j+2)<1:=by rw [div_lt_one (by positivity)];linarith
  have e:Real.log (((j:ℝ)+2)/j)=
      Real.log (1+((2/(2*j+2):ℚ):ℝ))-Real.log (1-((2/(2*j+2):ℚ):ℝ)):=by
    push_cast
    rw [ <-Real.log_div (by positivity) (ne_of_gt (by linarith))]
    congr 1
    rw [div_eq_div_iff (by positivity) (ne_of_gt (by linarith))]
    field_simp;ring
  rw [e];exact br_ok _ hw0 hw1
lemma beta_ok (j:ℕ) (hj:1<=j) (bl ch bt:ℤ) (h0:0<bl)
    (hbl:(bl:ℝ)/CD<=Real.log (((j:ℝ)+2)/((j:ℝ)+1)))
    (hch:Real.log (((j:ℝ)+2)/j)<=(ch:ℝ)/CD) (hbt:(((ch-bl:ℤ):ℚ)/(bl:ℚ))*CD<=bt):
    Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=(bt:ℝ)/CD:=by
  have hj0:(0:ℝ)<j:=by exact_mod_cast hj
  have hC:=CD_pos
  have hl0:(0:ℝ)<bl:=by exact_mod_cast h0
  set u:=Real.log (((j:ℝ)+2)/((j:ℝ)+1))
  set v:=Real.log (((j:ℝ)+2)/j)
  have e:Real.log (((j:ℝ)+1)/j)=v-u:=by
    simp only [u,v]
    rw [ <-Real.log_div (by positivity) (by positivity)];congr 1;field_simp
  have hu:0<u:=lt_of_lt_of_le (by positivity) hbl
  have hq':(((ch:ℝ)-bl)/bl)*CD<=(bt:ℝ):=by
    have:=(Rat.cast_le (K:=ℝ)).mpr hbt;push_cast at this;exact this
  have hq2:((ch:ℝ)-bl)*CD<=(bt:ℝ)*bl:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl0] at hq';exact hq'
  rw [e,div_le_div_iff₀ hu hC]
  have hu':(bl:ℝ)<=u*CD:=by rwa [div_le_iff₀ hC] at hbl
  have hv':v*CD<=(ch:ℝ):=by rwa [le_div_iff₀ hC] at hch
  have hv0:0<=v:=Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith)
  have hvu:u<=v:=Real.log_le_log (by positivity) (by gcongr;linarith)
  have hb0:(0:ℝ)<=CD+bt:=by
    have:(0:ℝ)<=(ch:ℝ)-bl:=by nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu' hb0]
lemma rb_gen (p m:ℝ) (hp:0<p) (hm:0< m) (bl bh:ℤ) (hbl:(bl:ℝ)/CD<=Real.log (m/p))
    (hbh:Real.log (m/p)<=(bh:ℝ)/CD) (hbl0:0<=bl) (n xe L:ℕ) (hn:0<n)
    (hL:(L:ℤ)*bh<=CD) (l:Bool) (t:ℝ) (ht0:0<=t) (ht1:t<=1) (x:ℝ)
    (hx:x=xe+(if l then (L:ℝ) else-(L:ℝ))*t) (P M:ℤ) (hP:(P:ℝ)=p^xe) (hM:(M:ℝ)=m^xe):
    ev (psm P (epoly (sg l) (L*(if l then bh else bl)) CD n (-1))) t/(M*((n:ℤ)*(n.factorial:ℤ)*CD^n):ℤ)
       <=p^x/m^x∧
    p^x/m^x<=ev (psm P (epoly (sg l) (L*(if l then bl else bh)) CD n 1)) t/(M*((n:ℤ)*(n.factorial:ℤ)*CD^n):ℤ):=by
  have hC:=CD_pos
  have hbb:(bl:ℝ)<=bh:=by
    have:=le_trans hbl hbh;rwa [div_le_div_iff_of_pos_right hC] at this
  have hbl0':(0:ℝ)<=bl:=by exact_mod_cast hbl0
  have hbh0:0<=bh:=by exact_mod_cast le_trans hbl0' hbb
  have hblh:bl<=bh:=by exact_mod_cast hbb
  have hCi:0<CD:=by simp [CD]
  have hL0:(0:ℤ)<=L:=Int.natCast_nonneg L
  have hLl:(L:ℤ)*bl<=CD:=le_trans (mul_le_mul_of_nonneg_left hblh hL0) hL
  have hsg:sg l=1∨sg l=-1:=by cases l<;>simp [sg]
  have hD:(0:ℝ)<n*n.factorial*(CD:ℝ)^n:=by positivity
  have hpm:(0:ℝ)<p^xe/m^xe:=by positivity
  rw [rpow_split p m hp hm x xe]
  set lg:=Real.log (m/p)
  have key:∀ (c:ℤ),0<=c->c<=CD->
      ev (epoly (sg l) c CD n (-1)) t/(n*n.factorial*(CD:ℝ)^n)<=Real.exp (sg l*c*t/CD)∧
      Real.exp (sg l*c*t/CD)<=ev (epoly (sg l) c CD n 1) t/(n*n.factorial*(CD:ℝ)^n):=
    fun c hc0 hc1=>exp_epoly (sg l) c CD n hn hsg hc0 hCi hc1 t ht0 ht1
  have hlo:=(key (L*(if l then bh else bl)) (by split_ifs<;>positivity)
    (by split_ifs;exact hL;exact hLl)).1
  have hhi:=(key (L*(if l then bl else bh)) (by split_ifs<;>positivity)
    (by split_ifs;exact hLl;exact hL)).2
  have hLt:(0:ℝ)<=L*t:=by positivity
  have key1:(L:ℝ)*t*((bl:ℝ)/CD)<=L*t*lg:=mul_le_mul_of_nonneg_left hbl hLt
  have key2:(L:ℝ)*t*lg<=L*t*((bh:ℝ)/CD):=mul_le_mul_of_nonneg_left hbh hLt
  have hxx:-(x-xe)*lg=if l then-((L:ℝ)*t*lg) else (L:ℝ)*t*lg:=by
    rw [hx];split_ifs<;>ring
  have hE1:((sg l:ℤ):ℝ)*(((L:ℤ)*(if l then bh else bl):ℤ):ℝ)*t/CD=
      if l then-((L:ℝ)*t*((bh:ℝ)/CD)) else (L:ℝ)*t*((bl:ℝ)/CD):=by
    cases l<;>simp only [sg,if_true,if_false,Bool.false_eq_true]<;>push_cast<;>ring
  have hE2:((sg l:ℤ):ℝ)*(((L:ℤ)*(if l then bl else bh):ℤ):ℝ)*t/CD=
      if l then-((L:ℝ)*t*((bl:ℝ)/CD)) else (L:ℝ)*t*((bh:ℝ)/CD):=by
    cases l<;>simp only [sg,if_true,if_false,Bool.false_eq_true]<;>push_cast<;>ring
  have hmono1:Real.exp (sg l*((L*(if l then bh else bl):ℤ):ℝ)*t/CD)<=Real.exp (-(x-xe)*lg):=by
    apply Real.exp_le_exp.mpr
    rw [hE1,hxx];cases l<;>simp only [if_true,if_false,Bool.false_eq_true]<;>linarith
  have hmono2:Real.exp (-(x-xe)*lg)<=Real.exp (sg l*((L*(if l then bl else bh):ℤ):ℝ)*t/CD):=by
    apply Real.exp_le_exp.mpr
    rw [hE2,hxx];cases l<;>simp only [if_true,if_false,Bool.false_eq_true]<;>linarith
  have e1:∀ c:ℤ,∀ ε:ℤ,ev (psm P (epoly (sg l) c CD n ε)) t/(M*((n:ℤ)*(n.factorial:ℤ)*CD^n):ℤ)=
      p^xe/m^xe*(ev (epoly (sg l) c CD n ε) t/(n*n.factorial*(CD:ℝ)^n)):=by
    intro c ε;rw [ev_psm,hP];push_cast;rw [hM];field_simp
  rw [e1,e1]
  constructor
  ·exact mul_le_mul_of_nonneg_left (le_trans hlo hmono1) hpm.le
  ·exact mul_le_mul_of_nonneg_left (le_trans hmono2 hhi) hpm.le
lemma certP_ev (Dd b:ℤ) (E Q QL QH AL AH:List ℤ) (t:ℝ) (hDd:(Dd:ℝ)≠0):
    ev (certP Dd b E Q QL QH AL AH).1 t=(CD:ℝ)^4*(Dd:ℝ)^4*
      P1r (b/CD) (ev QL t/Dd) (ev QH t/Dd) (ev AL t/Dd) (ev AH t/Dd) (ev E t) (ev Q t)∧
    ev (certP Dd b E Q QL QH AL AH).2 t=(CD:ℝ)^2*(Dd:ℝ)^2*
      P2r (b/CD) (ev QL t/Dd) (ev QH t/Dd) (ev AH t/Dd) (ev E t) (ev Q t):=by
  have hC:(CD:ℝ)≠0:=CD_pos.ne'
  simp only [certP,P1r,P2r,Dv,ev_padd,ev_pmul,ev_psq,ev_psm,ev_psub,ev]
  push_cast
  constructor<;>field_simp<;>ring
def chainOK (j:ℕ):List (ℕ×ℕ×Bool)->ℕ->Bool
  | [],a=>decide (3*(j+2)<=a)
  | (a',b,_)::rest,a=>(a'==a)&&decide (a<b)&&chainOK j rest b
def nth:List (ℕ×ℕ×Bool)->ℕ->Option (ℕ×ℕ×Bool)
  | [],_=>none
  | e::_,0=>some e
  | _::l,k+1=>nth l k
noncomputable def ivAt (j:ℕ) (c:ℤ×ℤ×ℤ×ℤ×ℤ) (pl:List (ℕ×ℕ×Bool)) (k:ℕ):Bool:=
  match nth pl k with
  | some (a,b,l)=>ivOK j 6 (if l then a else b) (b-a) l c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  | none=>true
theorem iv_sound (j n a b:ℕ) (l:Bool) (bl bh cl ch bt:ℤ) (hj:3<=j) (hab:a<b)
    (hc:cstOK j bl bh cl ch bt=true)
    (h:ivOK j n (if l then a else b) (b-a) l bl bh cl ch bt=true) (x:ℝ) (hx3:3<=x) (ha:(a:ℝ)<=x)
    (hb:x<=b):Econd x j:=by
  have hab':(a:ℝ)<b:=by exact_mod_cast hab
  simp only [cstOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hc1,hc2⟩,hc3⟩,hc4⟩,hc5⟩,hc6⟩,hc7⟩:=hc
  have hL:((b-a:ℕ):ℝ)=b-a:=by push_cast [hab.le];ring
  set xe:=(if l then a else b) with hxe
  set L:=b-a with hLdef
  simp only [ivOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hLN⟩,hL2⟩,hQL⟩,hAL⟩,hcc⟩:=h
  generalize hcp:certP (Ddn j n xe) bt (EPp j xe L l) (QPp j xe L l) (QLp j n xe L l bl bh) (QHp j n xe L l bl bh)
    (ALp j n xe L l cl ch) (AHp j n xe L l cl ch)=cp at hcc
  obtain ⟨P1,P2⟩:=cp
  simp only [Bool.and_eq_true] at hcc
  obtain ⟨hP1,hP2⟩:=hcc
  set t:ℝ:=if l then (x-a)/(b-a) else (b-x)/(b-a) with ht
  have ht0:0<=t:=by rw [ht];split_ifs<;>apply div_nonneg<;>linarith
  have ht1:t<=1:=by rw [ht];split_ifs<;>rw [div_le_one (by linarith)]<;>linarith
  have hba:(b:ℝ)-a≠0:=by linarith
  have hxt:x=xe+(if l then (L:ℝ) else-(L:ℝ))*t:=by
    rw [hL,ht];cases l<;>simp only [hxe,if_true,if_false,Bool.false_eq_true]<;>field_simp<;>ring
  have hj1:1<=j:=by omega
  have hj0:(0:ℝ)<j:=by exact_mod_cast hj1
  have hC:=CD_pos
  obtain ⟨hN1,hN2⟩:=bN_ok j
  obtain ⟨h21,h22⟩:=b2_ok j hj1
  have hbl:(bl:ℝ)/CD<=Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc1) hC.le) hN1
  have hbh:Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=(bh:ℝ)/CD:=
    le_trans hN2 (div_le_div_of_nonneg_right (by exact_mod_cast hc2) hC.le)
  have hcl:(cl:ℝ)/CD<=Real.log (((j:ℝ)+2)/j):=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc3) hC.le) h21
  have hch:Real.log (((j:ℝ)+2)/j)<=(ch:ℝ)/CD:=
    le_trans h22 (div_le_div_of_nonneg_right (by exact_mod_cast hc4) hC.le)
  have hq:=rb_gen ((j:ℝ)+1) ((j:ℝ)+2) (by positivity) (by positivity) bl bh hbl hbh hc5.le n xe L hn hLN
    l t ht0 ht1 x hxt (((j:ℤ)+1)^xe) (((j:ℤ)+2)^xe) (by push_cast;ring) (by push_cast;ring)
  have ha2:=rb_gen ((j:ℝ)) ((j:ℝ)+2) (by positivity) (by positivity) cl ch hcl hch hc6 n xe L hn hL2
    l t ht0 ht1 x hxt ((j:ℤ)^xe) (((j:ℤ)+2)^xe) (by push_cast;ring) (by push_cast;ring)
  have hDd:(0:ℝ)<(Ddn j n xe:ℤ):=by simp only [Ddn];push_cast;positivity
  have hcv:=certP_ev (Ddn j n xe) bt (EPp j xe L l) (QPp j xe L l) (QLp j n xe L l bl bh) (QHp j n xe L l bl bh)
    (ALp j n xe L l cl ch) (AHp j n xe L l cl ch) t hDd.ne'
  rw [hcp] at hcv
  obtain ⟨e1,e2⟩:=hcv
  change ev P1 t=_ at e1
  change ev P2 t=_ at e2
  have hE:ev (EPp j xe L l) t=12*j*(x+1):=by
    rw [hxt];simp only [EPp,XPp,ev_psm,ev_padd,ev];push_cast;split_ifs<;>push_cast<;>ring
  have hQ:ev (QPp j xe L l) t=6*j*(x+1)+12*j^2+x*(x+1):=by
    rw [hxt];simp only [QPp,XPp,ev_psm,ev_padd,ev_pmul,ev];push_cast;split_ifs<;>push_cast<;>ring
  have h1:=okL_sound _ hP1 t ht0 ht1
  have h2:=okS_sound _ hP2 t ht0 ht1
  rw [e1] at h1;rw [e2] at h2
  have hC4:(0:ℝ)<(CD:ℝ)^4*(Ddn j n xe:ℝ)^4:=by positivity
  have hC2:(0:ℝ)<(CD:ℝ)^2*(Ddn j n xe:ℝ)^2:=by positivity
  have hQL0:=okS_sound _ hQL t ht0 ht1
  have hAL0:=okL_sound _ hAL t ht0 ht1
  have hx1:(0:ℝ)<x+1:=by linarith
  exact econd_cert x j hj hx3 ((bt:ℝ)/CD) (ev (QLp j n xe L l bl bh) t/(Ddn j n xe:ℝ))
    (ev (QHp j n xe L l bl bh) t/(Ddn j n xe:ℝ)) (ev (ALp j n xe L l cl ch) t/(Ddn j n xe:ℝ))
    (ev (AHp j n xe L l cl ch) t/(Ddn j n xe:ℝ)) (beta_ok j hj1 bl ch bt hc5 hbl hch hc7)
    (div_pos hQL0 hDd) hq.1 hq.2 (div_nonneg hAL0 hDd.le) ha2.1 ha2.2 (ev (EPp j xe L l) t) (ev (QPp j xe L l) t)
    (by rw [hE];positivity) (le_of_eq (by rw [hE,hQ];field_simp;ring))
    ((mul_nonneg_iff_of_pos_left hC4).mp h1) ((mul_pos_iff_of_pos_left hC2).mp h2)
theorem cover (j:ℕ) (c:ℤ×ℤ×ℤ×ℤ×ℤ) (hj:3<=j)
    (hc:cstOK j c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2=true):
    ∀ (pl:List (ℕ×ℕ×Bool)) (a:ℕ),(∀ k,ivAt j c pl k=true)->chainOK j pl a=true->3<=a->
    ∀ x:ℝ,(a:ℝ)<=x->x<3*((j:ℝ)+2)->Econd x j
  | [],a,_,h,_,x,hxa,hx=>by
    simp only [chainOK,decide_eq_true_eq] at h
    have:(3*(j+2):ℝ)<=a:=by exact_mod_cast h
    linarith
  | (a',b,l)::rest,a,hw,h,ha,x,hxa,hx=>by
    simp only [chainOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨h1,h2⟩,h4⟩:=h
    subst h1
    have h3:ivOK j 6 (if l then a' else b) (b-a') l c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2=true:=hw 0
    have hx3:(3:ℝ)<=x:=le_trans (by exact_mod_cast ha) hxa
    by_cases hxb:x<=b
    ·exact iv_sound j 6 a' b l _ _ _ _ _ hj h2 hc h3 x hx3 hxa hxb
    ·exact cover j c hj hc rest b (fun k=>hw (k+1)) h4 (by omega) x (by push_neg at hxb;exact hxb.le) hx
end WCP107534H8
namespace WCP107534H8
def K:ℕ->ℤ×ℤ×ℤ×ℤ×ℤ
  | 3=>(245348929333,245348929334,561658713096,561658713097,1417517028395)
  | 4=>(200464671689,200464671690,445813601022,445813601023,1345693475027)
  | 5=>(169490464899,169490464900,369955136588,369955136589,1300446238158)
  | 6=>(146819318863,146819318864,316309783763,316309783764,1269293022193)
  | 7=>(129503817258,129503817259,276323136122,276323136123,1246523474692)
  | 8=>(115845112074,115845112075,245348929333,245348929334,1229149425207)
  | 9=>(104794650940,104794650941,220639763014,220639763015,1215453714526)
  | 10=>(95670020748,95670020749,200464671689,200464671690,1204378721136)
  | 11=>(88007887805,88007887806,183677908554,183677908555,1195237186891)
  | 12=>(81482577093,81482577094,169490464899,169490464900,1187563027976)
  | 13=>(75858464433,75858464434,157341041527,157341041528,1181028928634)
  | 14=>(70960854430,70960854431,146819318863,146819318864,1175398244292)
  | 15=>(66657476616,66657476617,137618331046,137618331047,1170495622169)
  | 16=>(62846340642,62846340643,129503817258,129503817259,1166188355120)
  | 17=>(59447538468,59447538469,122293879110,122293879111,1162374155111)
  | 18=>(56397573606,56397573607,115845112074,115845112075,1158972906281)
  | 19=>(53645352825,53645352826,110042926431,110042926432,1155920964143)
  | 20=>(51149298114,51149298115,104794650940,104794650941,1153167128081)
  | _=>(0,0,0,0,0)
def P:ℕ->List (ℕ×ℕ×Bool)
  | 3=>[(3,4,true),(4,5,true),(5,6,true),(6,7,true),(7,8,true),(8,9,true),(9,10,true),(10,11,true),(11,12,true),(12,13,true),(13,14,true),(14,15,true)]
  | 4=>[(3,5,false),(5,7,false),(7,9,true),(9,11,true),(11,13,false),(13,15,true),(15,17,true),(17,18,true)]
  | 5=>[(3,5,true),(5,7,true),(7,9,true),(9,11,true),(11,13,true),(13,15,true),(15,17,true),(17,19,true),(19,21,true)]
  | 6=>[(3,6,false),(6,9,false),(9,12,false),(12,15,false),(15,18,false),(18,21,false),(21,24,false)]
  | 7=>[(3,6,false),(6,9,true),(9,12,true),(12,15,true),(15,18,false),(18,21,false),(21,24,false),(24,27,false)]
  | 8=>[(3,6,false),(6,10,false),(10,14,false),(14,18,false),(18,22,false),(22,26,false),(26,30,false)]
  | 9=>[(3,6,false),(6,10,false),(10,14,false),(14,18,false),(18,22,false),(22,26,false),(26,30,false),(30,33,true)]
  | 10=>[(3,6,false),(6,11,false),(11,16,false),(16,21,false),(21,26,false),(26,31,false),(31,36,false)]
  | 11=>[(3,6,false),(6,11,false),(11,16,false),(16,21,false),(21,26,false),(26,31,false),(31,36,false),(36,39,true)]
  | 12=>[(3,6,false),(6,11,false),(11,17,false),(17,23,false),(23,29,false),(29,35,false),(35,41,false),(41,42,true)]
  | 13=>[(3,6,false),(6,12,false),(12,18,false),(18,24,false),(24,30,false),(30,36,false),(36,42,false),(42,45,true)]
  | 14=>[(3,6,false),(6,12,false),(12,19,false),(19,26,false),(26,33,false),(33,40,false),(40,47,false),(47,48,true)]
  | 15=>[(3,6,false),(6,12,false),(12,19,false),(19,26,false),(26,33,false),(33,40,false),(40,47,false),(47,51,false)]
  | 16=>[(3,6,false),(6,12,false),(12,20,false),(20,28,false),(28,36,false),(36,44,false),(44,52,false),(52,54,true)]
  | 17=>[(3,6,true),(6,13,false),(13,21,false),(21,29,false),(29,37,false),(37,45,false),(45,53,false),(53,57,false)]
  | 18=>[(3,6,true),(6,13,false),(13,22,false),(22,31,false),(31,40,false),(40,49,false),(49,58,false),(58,60,true)]
  | 19=>[(3,6,true),(6,13,false),(13,22,false),(22,31,false),(31,40,false),(40,49,false),(49,58,false),(58,63,false)]
  | 20=>[(3,6,true),(6,13,false),(13,22,false),(22,32,false),(32,42,false),(42,52,false),(52,61,false),(61,66,false)]
  | _=>[]
abbrev T (j k:ℕ):Prop:=ivAt j (K j) (P j) k=true
abbrev C (j:ℕ):Prop:=cstOK j (K j).1 (K j).2.1 (K j).2.2.1 (K j).2.2.2.1 (K j).2.2.2.2=true
theorem c3:C 3:=by decide+kernel
theorem w3_0:T 3 0:=by decide+kernel
theorem w3_1:T 3 1:=by decide+kernel
theorem w3_2:T 3 2:=by decide+kernel
theorem w3_3:T 3 3:=by decide+kernel
theorem w3_4:T 3 4:=by decide+kernel
theorem w3_5:T 3 5:=by decide+kernel
theorem w3_6:T 3 6:=by decide+kernel
theorem w3_7:T 3 7:=by decide+kernel
theorem w3_8:T 3 8:=by decide+kernel
theorem w3_9:T 3 9:=by decide+kernel
theorem w3_10:T 3 10:=by decide+kernel
theorem w3_11:T 3 11:=by decide+kernel
theorem c4:C 4:=by decide+kernel
theorem w4_0:T 4 0:=by decide+kernel
theorem w4_1:T 4 1:=by decide+kernel
theorem w4_2:T 4 2:=by decide+kernel
theorem w4_3:T 4 3:=by decide+kernel
theorem w4_4:T 4 4:=by decide+kernel
theorem w4_5:T 4 5:=by decide+kernel
theorem w4_6:T 4 6:=by decide+kernel
theorem w4_7:T 4 7:=by decide+kernel
theorem c5:C 5:=by decide+kernel
theorem w5_0:T 5 0:=by decide+kernel
theorem w5_1:T 5 1:=by decide+kernel
theorem w5_2:T 5 2:=by decide+kernel
theorem w5_3:T 5 3:=by decide+kernel
theorem w5_4:T 5 4:=by decide+kernel
theorem w5_5:T 5 5:=by decide+kernel
theorem w5_6:T 5 6:=by decide+kernel
theorem w5_7:T 5 7:=by decide+kernel
theorem w5_8:T 5 8:=by decide+kernel
theorem c6:C 6:=by decide+kernel
theorem w6_0:T 6 0:=by decide+kernel
theorem w6_1:T 6 1:=by decide+kernel
theorem w6_2:T 6 2:=by decide+kernel
theorem w6_3:T 6 3:=by decide+kernel
theorem w6_4:T 6 4:=by decide+kernel
theorem w6_5:T 6 5:=by decide+kernel
theorem w6_6:T 6 6:=by decide+kernel
theorem c7:C 7:=by decide+kernel
theorem w7_0:T 7 0:=by decide+kernel
theorem w7_1:T 7 1:=by decide+kernel
theorem w7_2:T 7 2:=by decide+kernel
theorem w7_3:T 7 3:=by decide+kernel
theorem w7_4:T 7 4:=by decide+kernel
theorem w7_5:T 7 5:=by decide+kernel
theorem w7_6:T 7 6:=by decide+kernel
theorem w7_7:T 7 7:=by decide+kernel
theorem c8:C 8:=by decide+kernel
theorem w8_0:T 8 0:=by decide+kernel
theorem w8_1:T 8 1:=by decide+kernel
theorem w8_2:T 8 2:=by decide+kernel
theorem w8_3:T 8 3:=by decide+kernel
theorem w8_4:T 8 4:=by decide+kernel
theorem w8_5:T 8 5:=by decide+kernel
theorem w8_6:T 8 6:=by decide+kernel
theorem c9:C 9:=by decide+kernel
theorem w9_0:T 9 0:=by decide+kernel
theorem w9_1:T 9 1:=by decide+kernel
theorem w9_2:T 9 2:=by decide+kernel
theorem w9_3:T 9 3:=by decide+kernel
theorem w9_4:T 9 4:=by decide+kernel
theorem w9_5:T 9 5:=by decide+kernel
theorem w9_6:T 9 6:=by decide+kernel
theorem w9_7:T 9 7:=by decide+kernel
theorem c10:C 10:=by decide+kernel
theorem w10_0:T 10 0:=by decide+kernel
theorem w10_1:T 10 1:=by decide+kernel
theorem w10_2:T 10 2:=by decide+kernel
theorem w10_3:T 10 3:=by decide+kernel
theorem w10_4:T 10 4:=by decide+kernel
theorem w10_5:T 10 5:=by decide+kernel
theorem w10_6:T 10 6:=by decide+kernel
theorem c11:C 11:=by decide+kernel
theorem w11_0:T 11 0:=by decide+kernel
theorem w11_1:T 11 1:=by decide+kernel
theorem w11_2:T 11 2:=by decide+kernel
theorem w11_3:T 11 3:=by decide+kernel
theorem w11_4:T 11 4:=by decide+kernel
theorem w11_5:T 11 5:=by decide+kernel
theorem w11_6:T 11 6:=by decide+kernel
theorem w11_7:T 11 7:=by decide+kernel
theorem c12:C 12:=by decide+kernel
theorem w12_0:T 12 0:=by decide+kernel
theorem w12_1:T 12 1:=by decide+kernel
theorem w12_2:T 12 2:=by decide+kernel
theorem w12_3:T 12 3:=by decide+kernel
theorem w12_4:T 12 4:=by decide+kernel
theorem w12_5:T 12 5:=by decide+kernel
theorem w12_6:T 12 6:=by decide+kernel
theorem w12_7:T 12 7:=by decide+kernel
theorem c13:C 13:=by decide+kernel
theorem w13_0:T 13 0:=by decide+kernel
theorem w13_1:T 13 1:=by decide+kernel
theorem w13_2:T 13 2:=by decide+kernel
theorem w13_3:T 13 3:=by decide+kernel
theorem w13_4:T 13 4:=by decide+kernel
theorem w13_5:T 13 5:=by decide+kernel
theorem w13_6:T 13 6:=by decide+kernel
theorem w13_7:T 13 7:=by decide+kernel
theorem c14:C 14:=by decide+kernel
theorem w14_0:T 14 0:=by decide+kernel
theorem w14_1:T 14 1:=by decide+kernel
theorem w14_2:T 14 2:=by decide+kernel
theorem w14_3:T 14 3:=by decide+kernel
theorem w14_4:T 14 4:=by decide+kernel
theorem w14_5:T 14 5:=by decide+kernel
theorem w14_6:T 14 6:=by decide+kernel
theorem w14_7:T 14 7:=by decide+kernel
theorem c15:C 15:=by decide+kernel
theorem w15_0:T 15 0:=by decide+kernel
theorem w15_1:T 15 1:=by decide+kernel
theorem w15_2:T 15 2:=by decide+kernel
theorem w15_3:T 15 3:=by decide+kernel
theorem w15_4:T 15 4:=by decide+kernel
theorem w15_5:T 15 5:=by decide+kernel
theorem w15_6:T 15 6:=by decide+kernel
theorem w15_7:T 15 7:=by decide+kernel
theorem c16:C 16:=by decide+kernel
theorem w16_0:T 16 0:=by decide+kernel
theorem w16_1:T 16 1:=by decide+kernel
theorem w16_2:T 16 2:=by decide+kernel
theorem w16_3:T 16 3:=by decide+kernel
theorem w16_4:T 16 4:=by decide+kernel
theorem w16_5:T 16 5:=by decide+kernel
theorem w16_6:T 16 6:=by decide+kernel
theorem w16_7:T 16 7:=by decide+kernel
theorem c17:C 17:=by decide+kernel
theorem w17_0:T 17 0:=by decide+kernel
theorem w17_1:T 17 1:=by decide+kernel
theorem w17_2:T 17 2:=by decide+kernel
theorem w17_3:T 17 3:=by decide+kernel
theorem w17_4:T 17 4:=by decide+kernel
theorem w17_5:T 17 5:=by decide+kernel
theorem w17_6:T 17 6:=by decide+kernel
theorem w17_7:T 17 7:=by decide+kernel
theorem c18:C 18:=by decide+kernel
theorem w18_0:T 18 0:=by decide+kernel
theorem w18_1:T 18 1:=by decide+kernel
theorem w18_2:T 18 2:=by decide+kernel
theorem w18_3:T 18 3:=by decide+kernel
theorem w18_4:T 18 4:=by decide+kernel
theorem w18_5:T 18 5:=by decide+kernel
theorem w18_6:T 18 6:=by decide+kernel
theorem w18_7:T 18 7:=by decide+kernel
theorem c19:C 19:=by decide+kernel
theorem w19_0:T 19 0:=by decide+kernel
theorem w19_1:T 19 1:=by decide+kernel
theorem w19_2:T 19 2:=by decide+kernel
theorem w19_3:T 19 3:=by decide+kernel
theorem w19_4:T 19 4:=by decide+kernel
theorem w19_5:T 19 5:=by decide+kernel
theorem w19_6:T 19 6:=by decide+kernel
theorem w19_7:T 19 7:=by decide+kernel
theorem c20:C 20:=by decide+kernel
theorem w20_0:T 20 0:=by decide+kernel
theorem w20_1:T 20 1:=by decide+kernel
theorem w20_2:T 20 2:=by decide+kernel
theorem w20_3:T 20 3:=by decide+kernel
theorem w20_4:T 20 4:=by decide+kernel
theorem w20_5:T 20 5:=by decide+kernel
theorem w20_6:T 20 6:=by decide+kernel
theorem w20_7:T 20 7:=by decide+kernel
theorem region_a (x:ℝ) (j:ℕ) (hj:3<=j) (hj20:j<=20) (hx3:3<=x) (hxN:x<3*((j:ℝ)+2)):
    WCM107534I.Econd x j:=by
  have h3:((3:ℕ):ℝ)<=x:=by push_cast;exact hx3
  interval_cases j
  ·exact cover 3 (K 3) (by norm_num) c3 (P 3) 3 (fun k=>match k with | 0=>w3_0 | 1=>w3_1 | 2=>w3_2 | 3=>w3_3 | 4=>w3_4 | 5=>w3_5 | 6=>w3_6 | 7=>w3_7 | 8=>w3_8 | 9=>w3_9 | 10=>w3_10 | 11=>w3_11 | _+12=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 4 (K 4) (by norm_num) c4 (P 4) 3 (fun k=>match k with | 0=>w4_0 | 1=>w4_1 | 2=>w4_2 | 3=>w4_3 | 4=>w4_4 | 5=>w4_5 | 6=>w4_6 | 7=>w4_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 5 (K 5) (by norm_num) c5 (P 5) 3 (fun k=>match k with | 0=>w5_0 | 1=>w5_1 | 2=>w5_2 | 3=>w5_3 | 4=>w5_4 | 5=>w5_5 | 6=>w5_6 | 7=>w5_7 | 8=>w5_8 | _+9=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 6 (K 6) (by norm_num) c6 (P 6) 3 (fun k=>match k with | 0=>w6_0 | 1=>w6_1 | 2=>w6_2 | 3=>w6_3 | 4=>w6_4 | 5=>w6_5 | 6=>w6_6 | _+7=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 7 (K 7) (by norm_num) c7 (P 7) 3 (fun k=>match k with | 0=>w7_0 | 1=>w7_1 | 2=>w7_2 | 3=>w7_3 | 4=>w7_4 | 5=>w7_5 | 6=>w7_6 | 7=>w7_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 8 (K 8) (by norm_num) c8 (P 8) 3 (fun k=>match k with | 0=>w8_0 | 1=>w8_1 | 2=>w8_2 | 3=>w8_3 | 4=>w8_4 | 5=>w8_5 | 6=>w8_6 | _+7=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 9 (K 9) (by norm_num) c9 (P 9) 3 (fun k=>match k with | 0=>w9_0 | 1=>w9_1 | 2=>w9_2 | 3=>w9_3 | 4=>w9_4 | 5=>w9_5 | 6=>w9_6 | 7=>w9_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 10 (K 10) (by norm_num) c10 (P 10) 3 (fun k=>match k with | 0=>w10_0 | 1=>w10_1 | 2=>w10_2 | 3=>w10_3 | 4=>w10_4 | 5=>w10_5 | 6=>w10_6 | _+7=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 11 (K 11) (by norm_num) c11 (P 11) 3 (fun k=>match k with | 0=>w11_0 | 1=>w11_1 | 2=>w11_2 | 3=>w11_3 | 4=>w11_4 | 5=>w11_5 | 6=>w11_6 | 7=>w11_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 12 (K 12) (by norm_num) c12 (P 12) 3 (fun k=>match k with | 0=>w12_0 | 1=>w12_1 | 2=>w12_2 | 3=>w12_3 | 4=>w12_4 | 5=>w12_5 | 6=>w12_6 | 7=>w12_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 13 (K 13) (by norm_num) c13 (P 13) 3 (fun k=>match k with | 0=>w13_0 | 1=>w13_1 | 2=>w13_2 | 3=>w13_3 | 4=>w13_4 | 5=>w13_5 | 6=>w13_6 | 7=>w13_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 14 (K 14) (by norm_num) c14 (P 14) 3 (fun k=>match k with | 0=>w14_0 | 1=>w14_1 | 2=>w14_2 | 3=>w14_3 | 4=>w14_4 | 5=>w14_5 | 6=>w14_6 | 7=>w14_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 15 (K 15) (by norm_num) c15 (P 15) 3 (fun k=>match k with | 0=>w15_0 | 1=>w15_1 | 2=>w15_2 | 3=>w15_3 | 4=>w15_4 | 5=>w15_5 | 6=>w15_6 | 7=>w15_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 16 (K 16) (by norm_num) c16 (P 16) 3 (fun k=>match k with | 0=>w16_0 | 1=>w16_1 | 2=>w16_2 | 3=>w16_3 | 4=>w16_4 | 5=>w16_5 | 6=>w16_6 | 7=>w16_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 17 (K 17) (by norm_num) c17 (P 17) 3 (fun k=>match k with | 0=>w17_0 | 1=>w17_1 | 2=>w17_2 | 3=>w17_3 | 4=>w17_4 | 5=>w17_5 | 6=>w17_6 | 7=>w17_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 18 (K 18) (by norm_num) c18 (P 18) 3 (fun k=>match k with | 0=>w18_0 | 1=>w18_1 | 2=>w18_2 | 3=>w18_3 | 4=>w18_4 | 5=>w18_5 | 6=>w18_6 | 7=>w18_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 19 (K 19) (by norm_num) c19 (P 19) 3 (fun k=>match k with | 0=>w19_0 | 1=>w19_1 | 2=>w19_2 | 3=>w19_3 | 4=>w19_4 | 5=>w19_5 | 6=>w19_6 | 7=>w19_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
  ·exact cover 20 (K 20) (by norm_num) c20 (P 20) 3 (fun k=>match k with | 0=>w20_0 | 1=>w20_1 | 2=>w20_2 | 3=>w20_3 | 4=>w20_4 | 5=>w20_5 | 6=>w20_6 | 7=>w20_7 | _+8=>rfl) (by decide) le_rfl x h3 hxN
end WCP107534H8
namespace WCP107534Fill
theorem slot_es_Ba (x:ℝ) (j:ℕ) (hj:3<=j) (hj20:j<=20) (hx3:3<=x) (hxN:x<3*((j:ℝ)+2)):
    WCM107534I.Econd x j:=
  WCP107534H8.region_a x j hj hj20 hx3 hxN
end WCP107534Fill
namespace WCP107534H10b
open Finset WCP107534H8
noncomputable def eg {R:Type} [CommRing R]:List ℤ->R->R
  | [],_=>0
  | c::cs,x=>(c:R)+x*eg cs x
lemma eg_padd {R:Type} [CommRing R]:∀ (p q:List ℤ) (x:R),eg (padd p q) x=eg p x+eg q x
  | [],q,x=>by simp [padd,eg]
  | a::p,[],x=>by simp [padd,eg]
  | a::p,b::q,x=>by
    have e:padd (a::p) (b::q)=Int.add a b::padd p q:=rfl
    rw [e];simp only [eg,eg_padd p q x,Int.add_def];push_cast;ring
lemma eg_psm {R:Type} [CommRing R] (k:ℤ):∀ (p:List ℤ) (x:R),eg (psm k p) x=k*eg p x
  | [],x=>by simp [psm,eg]
  | a::p,x=>by
    have e:psm k (a::p)=Int.mul k a::psm k p:=rfl
    rw [e];simp only [eg,eg_psm k p x,Int.mul_def];push_cast;ring
lemma eg_pmul {R:Type} [CommRing R]:∀ (p q:List ℤ) (x:R),eg (pmul p q) x=eg p x*eg q x
  | [],q,x=>by simp [pmul,eg]
  | a::p,q,x=>by
    have e:pmul (a::p) q=padd (psm a q) (Int.ofNat 0::pmul p q):=rfl
    rw [e];simp only [eg_padd,eg_psm,eg,eg_pmul p q x];push_cast;ring
lemma eg_ev:∀ (p:List ℤ) (x:ℝ),eg p x=ev p x
  | [],x=>by simp [eg,ev]
  | c::cs,x=>by simp only [eg,ev,eg_ev cs x]
noncomputable def e2 {R:Type} [CommRing R]:List (List ℤ)->R->R->R
  | [],_,_=>0
  | f::F,s,t=>eg f s+t*e2 F s t
noncomputable def add2 (F:List (List ℤ)):List (List ℤ)->List (List ℤ):=
  List.rec (motive:=fun _=>List (List ℤ)->List (List ℤ)) (fun G=>G)
    (fun f F ih G=>List.rec (motive:=fun _=>List (List ℤ)) (f::F) (fun g G _=>padd f g::ih G) G) F
noncomputable def sm2 (k:ℤ) (F:List (List ℤ)):List (List ℤ):=
  List.rec (motive:=fun _=>List (List ℤ)) [] (fun f _ ih=>psm k f::ih) F
noncomputable def mS (g:List ℤ) (F:List (List ℤ)):List (List ℤ):=
  List.rec (motive:=fun _=>List (List ℤ)) [] (fun f _ ih=>pmul g f::ih) F
noncomputable def mul2 (F G:List (List ℤ)):List (List ℤ):=
  List.rec (motive:=fun _=>List (List ℤ)) [] (fun f _ ih=>add2 (mS f G) ([]::ih)) F
noncomputable def sub2 (F G:List (List ℤ)):List (List ℤ):=add2 F (sm2 (-1) G)
lemma add2_nil (F:List (List ℤ)):add2 F []=F:=by cases F<;>rfl
lemma add2_cons (f g:List ℤ) (F G:List (List ℤ)):add2 (f::F) (g::G)=padd f g::add2 F G:=rfl
lemma e2_add2 {R:Type} [CommRing R]:∀ (F G:List (List ℤ)) (s t:R),e2 (add2 F G) s t=e2 F s t+e2 G s t
  | [],G,s,t=>by simp [add2,e2]
  | f::F,[],s,t=>by rw [add2_nil];simp [e2]
  | f::F,g::G,s,t=>by rw [add2_cons];simp only [e2,eg_padd,e2_add2 F G s t];ring
lemma e2_sm2 {R:Type} [CommRing R] (k:ℤ):∀ (F:List (List ℤ)) (s t:R),e2 (sm2 k F) s t=k*e2 F s t
  | [],s,t=>by simp [sm2,e2]
  | f::F,s,t=>by
    have e:sm2 k (f::F)=psm k f::sm2 k F:=rfl
    rw [e];simp only [e2,eg_psm,e2_sm2 k F s t];ring
lemma e2_mS {R:Type} [CommRing R] (g:List ℤ):∀ (F:List (List ℤ)) (s t:R),e2 (mS g F) s t=eg g s*e2 F s t
  | [],s,t=>by simp [mS,e2]
  | f::F,s,t=>by
    have e:mS g (f::F)=pmul g f::mS g F:=rfl
    rw [e];simp only [e2,eg_pmul,e2_mS g F s t];ring
lemma e2_mul2 {R:Type} [CommRing R]:∀ (F G:List (List ℤ)) (s t:R),e2 (mul2 F G) s t=e2 F s t*e2 G s t
  | [],G,s,t=>by simp [mul2,e2]
  | f::F,G,s,t=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e];simp only [e2_add2,e2_mS,e2,eg,e2_mul2 F G s t];ring
lemma e2_sub2 {R:Type} [CommRing R] (F G:List (List ℤ)) (s t:R):e2 (sub2 F G) s t=e2 F s t-e2 G s t:=by
  simp only [sub2,e2_add2,e2_sm2];push_cast;ring
noncomputable def pk (X:ℤ) (p:List ℤ):ℤ:=
  List.rec (motive:=fun _=>ℤ) (Int.ofNat 0) (fun c _ ih=>Int.add c (Int.mul X ih)) p
noncomputable def pk2 (X Y:ℤ) (F:List (List ℤ)):ℤ:=
  List.rec (motive:=fun _=>ℤ) (Int.ofNat 0) (fun f _ ih=>Int.add (pk X f) (Int.mul Y ih)) F
lemma pk_eq (X:ℤ):∀ p:List ℤ,pk X p=eg p X
  | []=>rfl
  | c::cs=>by
    have e:pk X (c::cs)=Int.add c (Int.mul X (pk X cs)):=rfl
    rw [e,pk_eq X cs];simp [eg]
lemma pk2_eq (X Y:ℤ):∀ F:List (List ℤ),pk2 X Y F=e2 F X Y
  | []=>rfl
  | f::F=>by
    have e:pk2 X Y (f::F)=Int.add (pk X f) (Int.mul Y (pk2 X Y F)):=rfl
    rw [e,pk2_eq X Y F,pk_eq];simp [e2]
noncomputable def nm (p:List ℤ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun c _ ih=>Int.natAbs c+ih) p
noncomputable def nm2 (F:List (List ℤ)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun f _ ih=>nm f+ih) F
lemma nm_cons (c:ℤ) (p:List ℤ):nm (c::p)=c.natAbs+nm p:=rfl
lemma nm2_cons (f:List ℤ) (F:List (List ℤ)):nm2 (f::F)=nm f+nm2 F:=rfl
lemma nm_padd:∀ p q:List ℤ,nm (padd p q)<=nm p+nm q
  | [],q=>by simp [padd,nm]
  | a::p,[]=>by simp [padd,nm]
  | a::p,b::q=>by
    have e:padd (a::p) (b::q)=Int.add a b::padd p q:=rfl
    rw [e,nm_cons,nm_cons,nm_cons]
    have:=nm_padd p q
    have h2:(Int.add a b).natAbs<=a.natAbs+b.natAbs:=Int.natAbs_add_le a b
    omega
lemma nm_psm (k:ℤ):∀ p:List ℤ,nm (psm k p)=k.natAbs*nm p
  | []=>by simp [psm,nm]
  | a::p=>by
    have e:psm k (a::p)=Int.mul k a::psm k p:=rfl
    rw [e,nm_cons,nm_cons,nm_psm k p]
    have:(Int.mul k a).natAbs=k.natAbs*a.natAbs:=Int.natAbs_mul k a
    rw [this];ring
lemma nm_pmul:∀ p q:List ℤ,nm (pmul p q)<=nm p*nm q
  | [],q=>by simp [pmul,nm]
  | a::p,q=>by
    have e:pmul (a::p) q=padd (psm a q) (Int.ofNat 0::pmul p q):=rfl
    rw [e]
    have h1:=nm_padd (psm a q) (Int.ofNat 0::pmul p q)
    rw [nm_psm,nm_cons] at h1
    have h2:=nm_pmul p q
    rw [nm_cons]
    have h3:(Int.ofNat 0).natAbs=0:=rfl
    rw [h3] at h1
    nlinarith
lemma nm2_add2:∀ F G:List (List ℤ),nm2 (add2 F G)<=nm2 F+nm2 G
  | [],G=>by simp [add2,nm2]
  | f::F,[]=>by rw [add2_nil];simp [nm2]
  | f::F,g::G=>by
    rw [add2_cons,nm2_cons,nm2_cons,nm2_cons]
    have:=nm2_add2 F G;have:=nm_padd f g;omega
lemma nm2_sm2 (k:ℤ):∀ F:List (List ℤ),nm2 (sm2 k F)=k.natAbs*nm2 F
  | []=>by simp [sm2,nm2]
  | f::F=>by
    have e:sm2 k (f::F)=psm k f::sm2 k F:=rfl
    rw [e,nm2_cons,nm2_cons,nm2_sm2 k F,nm_psm];ring
lemma nm2_mS (g:List ℤ):∀ F:List (List ℤ),nm2 (mS g F)<=nm g*nm2 F
  | []=>by simp [mS,nm2]
  | f::F=>by
    have e:mS g (f::F)=pmul g f::mS g F:=rfl
    rw [e,nm2_cons,nm2_cons]
    have:=nm2_mS g F;have:=nm_pmul g f;nlinarith
lemma nm2_mul2:∀ F G:List (List ℤ),nm2 (mul2 F G)<=nm2 F*nm2 G
  | [],G=>by simp [mul2,nm2]
  | f::F,G=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e]
    have h1:=nm2_add2 (mS f G) ([]::mul2 F G)
    rw [nm2_cons] at h1
    have h0:nm ([]:List ℤ)=0:=rfl
    have:=nm2_mS f G;have:=nm2_mul2 F G
    rw [nm2_cons];nlinarith
lemma nm2_sub2 (F G:List (List ℤ)):nm2 (sub2 F G)<=nm2 F+nm2 G:=by
  have:=nm2_add2 F (sm2 (-1) G);rw [nm2_sm2] at this;simpa [sub2] using this
def RL (m:ℕ) (F:List (List ℤ)):Prop:=∀ f∈F,f.length<=m
lemma len_padd:∀ p q:List ℤ,(padd p q).length=max p.length q.length
  | [],q=>by simp [padd]
  | a::p,[]=>by simp [padd]
  | a::p,b::q=>by
    have e:padd (a::p) (b::q)=Int.add a b::padd p q:=rfl
    rw [e];simp [len_padd p q,Nat.succ_max_succ]
lemma len_psm (k:ℤ):∀ p:List ℤ,(psm k p).length=p.length
  | []=>rfl
  | a::p=>by
    have e:psm k (a::p)=Int.mul k a::psm k p:=rfl
    rw [e];simp [len_psm k p]
lemma len_pmul:∀ p q:List ℤ,(pmul p q).length<=p.length+q.length
  | [],q=>by simp [pmul]
  | a::p,q=>by
    have e:pmul (a::p) q=padd (psm a q) (Int.ofNat 0::pmul p q):=rfl
    rw [e,len_padd,len_psm];have:=len_pmul p q;simp;omega
lemma RL_mono {m m':ℕ} (h:m<=m') {F:List (List ℤ)} (hF:RL m F):RL m' F:=
  fun f hf=>le_trans (hF f hf) h
lemma RL_add2 {m:ℕ}:∀ F G:List (List ℤ),RL m F->RL m G->RL m (add2 F G)
  | [],G,_,hG=>by simpa [add2] using hG
  | f::F,[],hF,_=>by rw [add2_nil];exact hF
  | f::F,g::G,hF,hG=>by
    rw [add2_cons];intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    ·rw [len_padd];exact max_le (hF f (by simp)) (hG g (by simp))
    ·exact RL_add2 F G (fun v hv=>hF v (by simp [hv])) (fun v hv=>hG v (by simp [hv])) u hu
lemma RL_sm2 {m:ℕ} (k:ℤ):∀ F:List (List ℤ),RL m F->RL m (sm2 k F)
  | [],_=>by simp [sm2,RL]
  | f::F,hF=>by
    have e:sm2 k (f::F)=psm k f::sm2 k F:=rfl
    rw [e];intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    ·rw [len_psm];exact hF f (by simp)
    ·exact RL_sm2 k F (fun v hv=>hF v (by simp [hv])) u hu
lemma RL_mS {a b:ℕ} (g:List ℤ) (hg:g.length<=a):∀ F:List (List ℤ),RL b F->RL (a+b) (mS g F)
  | [],_=>by simp [mS,RL]
  | f::F,hF=>by
    have e:mS g (f::F)=pmul g f::mS g F:=rfl
    rw [e];intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    ·have:=len_pmul g f;have:=hF f (by simp);omega
    ·exact RL_mS g hg F (fun v hv=>hF v (by simp [hv])) u hu
lemma RL_mul2 {a b:ℕ}:∀ F G:List (List ℤ),RL a F->RL b G->RL (a+b) (mul2 F G)
  | [],G,_,_=>by simp [mul2,RL]
  | f ::F,G,hF,hG=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e]
    apply RL_add2
    ·exact RL_mS f (hF f (by simp)) G hG
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      ·simp
      ·exact RL_mul2 F G (fun v hv=>hF v (by simp [hv])) hG u hu
lemma RL_sub2 {m:ℕ} (F G:List (List ℤ)) (hF:RL m F) (hG:RL m G):RL m (sub2 F G):=
  RL_add2 F _ hF (RL_sm2 _ G hG)
lemma len_add2:∀ F G:List (List ℤ),(add2 F G).length=max F.length G.length
  | [],G=>by simp [add2]
  | f::F,[]=>by rw [add2_nil];simp
  | f::F,g::G=>by rw [add2_cons];simp [len_add2 F G,Nat.succ_max_succ]
lemma len_sm2 (k:ℤ):∀ F:List (List ℤ),(sm2 k F).length=F.length
  | []=>rfl
  | f::F=>by
    have e:sm2 k (f::F)=psm k f::sm2 k F:=rfl
    rw [e];simp [len_sm2 k F]
lemma len_mS (g:List ℤ):∀ F:List (List ℤ),(mS g F).length=F.length
  | []=>rfl
  | f::F=>by
    have e:mS g (f::F)=pmul g f::mS g F:=rfl
    rw [e];simp [len_mS g F]
lemma len_mul2:∀ F G:List (List ℤ),(mul2 F G).length<=F.length+G.length
  | [],G=>by simp [mul2]
  | f::F,G=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e,len_add2,len_mS];have:=len_mul2 F G;simp;omega
lemma len_sub2 (F G:List (List ℤ)):(sub2 F G).length=max F.length G.length:=by
  simp [sub2,len_add2,len_sm2]
lemma len_pmul_le:∀ (p q:List ℤ) (a b:ℕ),p.length<=a->q.length<=b->1<=b->(pmul p q).length<=a+b-1
  | [],q,a,b,_,_,_=>by simp [pmul]
  | c::p,q,a,b,hp,hq,hb=>by
    have e:pmul (c::p) q=padd (psm c q) (Int.ofNat 0::pmul p q):=rfl
    rw [e,len_padd,len_psm]
    have:=len_pmul_le p q (a-1) b (by simp at hp;omega) hq hb
    simp at hp ⊢;omega
lemma RL_mul2' {a b:ℕ} (ha:1<=a) (hb:1<=b):∀ F G:List (List ℤ),RL a F->RL b G->RL (a+b-1) (mul2 F G)
  | [],G,_,_=>by simp [mul2,RL]
  | f ::F,G,hF,hG=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e]
    apply RL_add2
    · intro u hu
      have hf:=hF f (by simp)
      clear e
      induction G with
      | nil=>simp [mS] at hu
      | cons g G ih=>
        have e2:mS f (g::G)=pmul f g::mS f G:=rfl
        rw [e2] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        ·exact len_pmul_le f g a b hf (hG g (by simp)) hb
        ·exact ih (fun v hv=>hG v (by simp [hv])) hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      ·simp
      ·exact RL_mul2' ha hb F G (fun v hv=>hF v (by simp [hv])) hG u hu
lemma len_mul2_le:∀ (F G:List (List ℤ)) (a b:ℕ),F.length<=a->G.length<=b->1<=b->(mul2 F G).length<=a+b-1
  | [],G,a,b,_,_,_=>by simp [mul2]
  | f::F,G,a,b,hF,hG,hb=>by
    have e:mul2 (f::F) G=add2 (mS f G) ([]::mul2 F G):=rfl
    rw [e,len_add2,len_mS]
    have:=len_mul2_le F G (a-1) b (by simp at hF;omega) hG hb
    simp at hF ⊢;omega
noncomputable def wd (F:List (List ℤ)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun f _ ih=>max f.length ih) F
lemma RL_wd:∀ F:List (List ℤ),RL (wd F) F
  | []=>by simp [RL]
  | f::F=>by
    have e:wd (f::F)=max f.length (wd F):=rfl
    intro u hu;rw [e]
    rcases List.mem_cons.mp hu with rfl | hu
    ·exact le_max_left _ _
    ·exact le_trans (RL_wd F u hu) (le_max_right _ _)
end WCP107534H10b
namespace WCP107534H10b
open Finset WCP107534H8
noncomputable def pkS (B:ℕ) (p:List ℤ):ℤ:=
  List.rec (motive:=fun _=>ℤ) (Int.ofNat 0) (fun c _ ih=>Int.add c (ih<<<B)) p
noncomputable def pk2S (B C:ℕ) (F:List (List ℤ)):ℤ:=
  List.rec (motive:=fun _=>ℤ) (Int.ofNat 0) (fun f _ ih=>Int.add (pkS B f) (ih<<<C)) F
lemma pkS_eq (B:ℕ):∀ p:List ℤ,pkS B p=eg p ((2^B:ℕ):ℤ)
  | []=>rfl
  | c::cs=>by
    have e:pkS B (c::cs)=Int.add c (pkS B cs<<<B):=rfl
    rw [e,pkS_eq B cs,Int.shiftLeft_eq'];simp [eg];ring
lemma pk2S_eq (B C:ℕ):∀ F:List (List ℤ),pk2S B C F=e2 F ((2^B:ℕ):ℤ) ((2^C:ℕ):ℤ)
  | []=>rfl
  | f::F=>by
    have e:pk2S B C (f::F)=Int.add (pkS B f) (pk2S B C F<<<C):=rfl
    rw [e,pk2S_eq B C F,pkS_eq,Int.shiftLeft_eq'];simp [e2];ring
lemma e2_t0 {R:Type} [CommRing R] (s:R):∀ F:List (List ℤ),e2 F s 0=eg (F.headD []) s
  | []=>by simp [e2,eg]
  | f::F=>by simp [e2]
noncomputable def dRowN (B M:ℕ) (v:ℕ):List ℤ:=
  Nat.rec (motive:=fun _=>ℕ->List ℤ) (fun _=>[])
    (fun _ ih v=>Int.subNatNat (v&&&(2^B-1)) (2^(B-1))::ih (v>>>B)) M v
noncomputable def dRowsN (B M R:ℕ) (v:ℕ):List (List ℤ):=
  Nat.rec (motive:=fun _=>ℕ->List (List ℤ)) (fun _=>[])
    (fun _ ih v=>dRowN B M (v&&&(2^(B*M)-1))::ih (v>>>(B*M))) R v
noncomputable def bRow (B M:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun _ ih=>2^(B-1)+(ih<<<B)) M
noncomputable def bAll (B M R:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun _ ih=>bRow B M+(ih<<<(B*M))) R
noncomputable def decZ (B M R:ℕ) (V:ℤ):List (List ℤ):=dRowsN B M R (V+(bAll B M R:ℤ)).toNat
lemma dRowN_succ (B m v:ℕ):dRowN B (m+1) v=((v %2^B:ℕ)-2^(B-1):ℤ)::dRowN B m (v/2^B):=by
  have e:dRowN B (m+1) v=Int.subNatNat (v&&&(2^B-1)) (2^(B-1))::dRowN B m (v>>>B):=rfl
  rw [e,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Int.subNatNat_eq_coe];push_cast;rfl
lemma dRowsN_succ (B M r v:ℕ):
    dRowsN B M (r+1) v=dRowN B M (v %2^(B*M))::dRowsN B M r (v/2^(B*M)):=by
  have e:dRowsN B M (r+1) v=dRowN B M (v&&&(2^(B*M)-1))::dRowsN B M r (v>>>(B*M)):=rfl
  rw [e,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
lemma bRow_eq (B:ℕ) (m:ℕ):(bRow B (m+1):ℤ)=2^(B-1)+((2^B:ℕ):ℤ)*bRow B m:=by
  have e:bRow B (m+1)=2^(B-1)+(bRow B m<<<B):=rfl
  rw [e,Nat.shiftLeft_eq];push_cast;ring
lemma bAll_eq (B M r:ℕ):(bAll B M (r+1):ℤ)=bRow B M+((2^(B*M):ℕ):ℤ)*bAll B M r:=by
  have e:bAll B M (r+1)=bRow B M+(bAll B M r<<<(B*M)):=rfl
  rw [e,Nat.shiftLeft_eq];push_cast;ring
lemma split_nat (a b:ℤ) (Y:ℕ) (hY:0<Y) (ha0:0<=a) (ha1:a<Y) (hb:0<=b):
    (a+(Y:ℤ)*b).toNat %Y=a.toNat∧(a+(Y:ℤ)*b).toNat/Y=b.toNat:=by
  obtain ⟨d,rfl⟩:∃ d:ℕ,(d:ℤ)=a:=⟨a.toNat,Int.toNat_of_nonneg ha0⟩
  obtain ⟨w,rfl⟩:∃ w:ℕ,(w:ℤ)=b:=⟨b.toNat,Int.toNat_of_nonneg hb⟩
  have hd:d<Y:=by exact_mod_cast ha1
  have e:(d:ℤ)+(Y:ℤ)*(w:ℤ)=((d+Y*w:ℕ):ℤ):=by push_cast;ring
  rw [e,Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  constructor
  ·rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  ·rw [Nat.add_mul_div_left _ _ hY,Nat.div_eq_of_lt hd,zero_add]
lemma row_dec (B:ℕ) (hB:1<=B):∀ (M:ℕ) (f:List ℤ),f.length<=M->(∀ c∈f,2* |c| <((2^B:ℕ):ℤ))->
    0<=eg f ((2^B:ℕ):ℤ)+bRow B M∧eg f ((2^B:ℕ):ℤ)+bRow B M<((2^B:ℕ):ℤ)^M∧
    dRowN B M (eg f ((2^B:ℕ):ℤ)+bRow B M).toNat=f++List.replicate (M-f.length) 0
  | 0,f,hl,_=>by
    have:f=[]:=List.eq_nil_of_length_eq_zero (by omega)
    subst this;simp [eg,bRow,dRowN]
  | m + 1,f,hl,h=>by
    have hX:((2^B:ℕ):ℤ)=2*2^(B-1):=by
      push_cast;rw [ <-pow_succ'];congr 1;omega
    have hh:(0:ℤ)<2^(B-1):=by positivity
    obtain ⟨c,cs,hc,hcs,hlen,hev,hpad⟩:∃ c cs,(2* |c| <((2^B:ℕ):ℤ))∧
        (∀ d∈cs,2* |d| <((2^B:ℕ):ℤ))∧
        cs.length<=m∧eg f ((2^B:ℕ):ℤ)=c+((2^B:ℕ):ℤ)*eg cs ((2^B:ℕ):ℤ)∧
        f++List.replicate (m+1-f.length) 0=c::(cs++List.replicate (m-cs.length) 0):=by
      cases f with
      | nil=>exact ⟨0,[],by rw [hX];simp only [abs_zero,mul_zero];positivity,by simp,by simp,
          by simp [eg],by simp [List.replicate_succ]⟩
      | cons c cs=>exact ⟨c,cs,h c (by simp),fun d hd=>h d (by simp [hd]),by simp at hl;omega,
          by simp [eg],by simp<;>omega⟩
    obtain ⟨hcs1,hcs2,hcs3⟩:=row_dec B hB m cs hlen hcs
    rw [hev,hpad,bRow_eq]
    have hc':-2^(B-1)<c∧c<2^(B-1):=by
      rw [hX] at hc
      have h1:=neg_abs_le c;have h2:=le_abs_self c
      constructor<;>linarith
    set v:=eg cs ((2^B:ℕ):ℤ)+bRow B m with hv
    have hsum:c+((2^B:ℕ):ℤ)*eg cs ((2^B:ℕ):ℤ)+(2^(B-1)+((2^B:ℕ):ℤ)*bRow B m)=
        (c+2^(B-1))+((2^B:ℕ):ℤ)*v:=by rw [hv];ring
    rw [hsum]
    have hd0:0<=c+2^(B-1):=by linarith
    have hd1:c+2^(B-1)<((2^B:ℕ):ℤ):=by rw [hX];linarith
    have hXpos:(0:ℤ)<((2^B:ℕ):ℤ):=by rw [hX];positivity
    refine ⟨by positivity,?_,?_⟩
    · rw [pow_succ']
      have:((2^B:ℕ):ℤ)*v<=((2^B:ℕ):ℤ)*(((2^B:ℕ):ℤ)^m-1):=
        mul_le_mul_of_nonneg_left (by linarith) hXpos.le
      nlinarith
    · obtain ⟨s1,s2⟩:=split_nat (c+2^(B-1)) v (2^B) (by positivity) hd0 hd1 hcs1
      rw [dRowN_succ,s1,s2,hcs3]
      congr 1
      rw [Int.toNat_of_nonneg hd0];ring
lemma rows_dec (B M:ℕ) (hB:1<=B):∀ (R:ℕ) (F:List (List ℤ)),F.length<=R->RL M F->
    (∀ f∈F,∀ c∈f,2* |c| <((2^B:ℕ):ℤ))->
    0<=e2 F ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)+bAll B M R∧
    dRowsN B M R (e2 F ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)+bAll B M R).toNat=
      F.map (fun f=>f++List.replicate (M-f.length) 0)++List.replicate (R-F.length) (List.replicate M 0)
  | 0,F,hl,_,_=>by
    have:F=[]:=List.eq_nil_of_length_eq_zero (by omega)
    subst this;simp [e2,bAll,dRowsN]
  | r + 1,F,hl,hM,h=>by
    obtain ⟨f,G,hfG1,hfG2,hG1,hG2,hG3,hev,hpad⟩:∃ f G,f.length<=M∧(∀ c∈f,2* |c| <((2^B:ℕ):ℤ))∧
        G.length<=r∧RL M G∧(∀ g∈G,∀ c∈g,2* |c| <((2^B:ℕ):ℤ))∧
        e2 F ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)=
          eg f ((2^B:ℕ):ℤ)+((2^(B*M):ℕ):ℤ)*e2 G ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)∧
        F.map (fun f=>f++List.replicate (M-f.length) 0)++List.replicate (r+1-F.length) (List.replicate M 0)=
          (f++List.replicate (M-f.length) 0)::
            (G.map (fun f=>f++List.replicate (M-f.length) 0)++List.replicate (r-G.length) (List.replicate M 0)):=by
      cases F with
      | nil=>exact ⟨[],[],by simp,by simp,by simp,by simp [RL],by simp,by simp [e2,eg],
          by simp [List.replicate_succ]⟩
      | cons f G=>exact ⟨f,G,hM f (by simp),h f (by simp),by simp at hl;omega,
          fun g hg=>hM g (by simp [hg]),fun g hg=>h g (by simp [hg]),by simp [e2],by simp<;>omega⟩
    obtain ⟨ih1,ih2⟩:=rows_dec B M hB r G hG1 hG2 hG3
    obtain ⟨r1,r2,r3⟩:=row_dec B hB M f hfG1 hfG2
    rw [hev,hpad,bAll_eq]
    set a:=eg f ((2^B:ℕ):ℤ)+bRow B M with ha
    set b:=e2 G ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)+bAll B M r with hb
    have hsum:eg f ((2^B:ℕ):ℤ)+((2^(B*M):ℕ):ℤ)*e2 G ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)+
        (bRow B M+((2^(B*M):ℕ):ℤ)*bAll B M r)=a+((2^(B*M):ℕ):ℤ)*b:=by
      rw [ha,hb];ring
    rw [hsum]
    have hY:((2^(B*M):ℕ):ℤ)=((2^B:ℕ):ℤ)^M:=by push_cast;rw [pow_mul]
    refine ⟨by positivity,?_⟩
    obtain ⟨s1,s2⟩:=split_nat a b (2^(B*M)) (by positivity) r1 (by rw [hY];exact r2) ih1
    rw [dRowsN_succ,s1,s2,r3,ih2]
lemma eg_pad (s:ℝ):∀ (f:List ℤ) (k:ℕ),eg (f++List.replicate k 0) s=eg f s
  | [],k=>by
    induction k with
    | zero=>rfl
    | succ k ih=>simp only [List.nil_append,List.replicate_succ,eg] at ih ⊢;rw [ih];simp
  | c::cs,k=>by simp only [List.cons_append,eg,eg_pad s cs k]
lemma e2_zrows (s t:ℝ) (M:ℕ):∀ k:ℕ,e2 (List.replicate k (List.replicate M (0:ℤ))) s t=0
  | 0=>rfl
  | k+1=>by
    simp only [List.replicate_succ,e2,e2_zrows s t M k,mul_zero,add_zero]
    have:=eg_pad s [] M;simpa [eg] using this
lemma e2_padded (s t:ℝ) (M k:ℕ):∀ F:List (List ℤ),
    e2 (F.map (fun f=>f++List.replicate (M-f.length) 0)++List.replicate k (List.replicate M 0)) s t=e2 F s t
  | []=>by simp only [List.map_nil,List.nil_append];rw [e2_zrows];rfl
  | f::F=>by simp only [List.map_cons,List.cons_append,e2,eg_pad,e2_padded s t M k F]
noncomputable def zpre (m:ℕ) (f:List ℤ):Bool:=
  Nat.rec (motive:=fun _=>List ℤ->Bool) (fun _=>true)
    (fun _ ih f=>List.rec (motive:=fun _=>Bool) true (fun c cs _=>decide (c=0)&&ih cs) f) m f
noncomputable def dropN (m:ℕ) (f:List ℤ):List ℤ:=
  Nat.rec (motive:=fun _=>List ℤ->List ℤ) (fun f=>f) (fun _ ih f=>ih f.tail) m f
noncomputable def negp (f:List ℤ):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) [] (fun c _ ih=>Int.casesOn (motive:=fun _=>ℤ) c (fun _=>0) (fun _=>c)::ih) f
noncomputable def accN (m:ℕ) (F:List (List ℤ)):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) [] (fun g _ ih=>padd (negp (dropN m g)) ih) F
noncomputable def colG (m:ℕ) (F:List (List ℤ)):List ℤ:=
  List.rec (motive:=fun _=>List ℤ) [] (fun f G _=>padd (dropN m f) (accN m G)) F
noncomputable def allZ (m:ℕ) (F:List (List ℤ)):Bool:=
  List.rec (motive:=fun _=>Bool) true (fun f _ ih=>zpre m f&&ih) F
noncomputable def tst (strict:Bool) (m:ℕ) (rows:List (List ℤ)):Bool:=
  allZ m rows&&(if strict then okS (colG m rows) else okL (colG m rows))
lemma dropN_eq:∀ (m:ℕ) (f:List ℤ),dropN m f=f.drop m
  | 0,f=>rfl
  | m+1,f=>by
    have e:dropN (m+1) f=dropN m f.tail:=rfl
    rw [e,dropN_eq m f.tail];cases f<;>simp
lemma eg_negp (s:ℝ) (hs:0<=s):∀ f:List ℤ,eg (negp f) s<=eg f s∧eg (negp f) s<=0
  | []=>by simp [negp,eg]
  | c ::cs=>by
    have ih:=eg_negp s hs cs
    have e:negp (c::cs)=Int.casesOn (motive:=fun _=>ℤ) c (fun _=>0) (fun _=>c)::negp cs:=rfl
    have hm:Int.casesOn (motive:=fun _=>ℤ) c (fun _=>0) (fun _=>c)=min c 0:=by
      cases c with
      | ofNat k=>simp
      | negSucc k=>simp [Int.negSucc_lt_zero k |>.le]
    rw [e,hm];simp only [eg]
    have h1:((min c 0:ℤ):ℝ)<=c:=by exact_mod_cast min_le_left c 0
    have h2:((min c 0:ℤ):ℝ)<=0:=by exact_mod_cast min_le_right c 0
    constructor
    ·nlinarith [mul_le_mul_of_nonneg_left ih.1 hs]
    ·nlinarith [mul_nonpos_of_nonneg_of_nonpos hs ih.2]
lemma eg_zpre (s:ℝ):∀ (m:ℕ) (f:List ℤ),zpre m f=true->eg f s=s^m*eg (f.drop m) s
  | 0,f,_=>by simp
  | m+1,[],_=>by simp [eg]
  | m+1,c::cs,h=>by
    have e:zpre (m+1) (c::cs)=(decide (c=0)&&zpre m cs):=rfl
    rw [e,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩:=h
    have hc':c=0:=of_decide_eq_true hc
    have ih:=eg_zpre s m cs h
    subst hc'
    simp only [eg,List.drop_succ_cons,ih];push_cast;ring
lemma accN_le (s:ℝ) (hs:0<=s) (m:ℕ):∀ (F:List (List ℤ)) (u t:ℝ),0<=u->u<=1->0<=t->t<=1->
    eg (accN m F) s<=u*e2 (F.map (List.drop m)) s t
  | [],u,t,_,_,_,_=>by simp [accN,eg,e2]
  | g::F,u,t,hu0,hu1,ht0,ht1=>by
    have e:accN m (g::F)=padd (negp (dropN m g)) (accN m F):=rfl
    rw [e,eg_padd,dropN_eq]
    have ih:=accN_le s hs m F (u*t) t (mul_nonneg hu0 ht0) (by nlinarith) ht0 ht1
    obtain ⟨n1,n2⟩:=eg_negp s hs (g.drop m)
    simp only [List.map_cons,e2]
    nlinarith [mul_le_mul_of_nonneg_left n1 hu0]
lemma tst_sound (strict:Bool) (m:ℕ) (P:List (List ℤ)) (h:tst strict m P=true) (s t:ℝ)
    (hs0:0<=s) (hs1:s<=1) (ht0:0<=t) (ht1:t<=1):
    0<=e2 P s t∧(strict=true->m=0->0<e2 P s t):=by
  have e:tst strict m P=(allZ m P&&(if strict then okS (colG m P) else okL (colG m P))):=rfl
  rw [e,Bool.and_eq_true] at h
  obtain ⟨hz,hc⟩:=h
  have hP:e2 P s t=s^m*e2 (P.map (List.drop m)) s t:=by
    clear hc e
    induction P with
    | nil=>simp [e2]
    | cons f F ih=>
      have e1:allZ m (f::F)=(zpre m f&&allZ m F):=rfl
      rw [e1,Bool.and_eq_true] at hz
      simp only [List.map_cons,e2]
      rw [eg_zpre s m f hz.1,ih hz.2];ring
  have hG:eg (colG m P) s<=e2 (P.map (List.drop m)) s t:=by
    cases P with
    | nil=>simp [colG,eg,e2]
    | cons f F=>
      have e1:colG m (f::F)=padd (dropN m f) (accN m F):=rfl
      rw [e1,eg_padd,dropN_eq];simp only [List.map_cons,e2]
      have:=accN_le s hs0 m F t t ht0 ht1 ht0 ht1
      linarith
  have hsm:0<=s^m:=pow_nonneg hs0 m
  cases strict with
  | false=>
    simp only [Bool.false_eq_true,if_false] at hc
    have h0:=okL_sound _ hc s hs0 hs1
    rw [ <-eg_ev] at h0
    refine ⟨?_,fun h=>absurd h (by simp)⟩
    rw [hP];exact mul_nonneg hsm (le_trans h0 hG)
  | true=>
    simp only [if_true] at hc
    have h0:=okS_sound _ hc s hs0 hs1
    rw [ <-eg_ev] at h0
    refine ⟨?_,fun _ hm=>?_⟩
    ·rw [hP];exact mul_nonneg hsm (le_trans h0.le hG)
    ·subst hm;rw [hP,pow_zero,one_mul];exact lt_of_lt_of_le h0 hG
lemma coef_le_nm2:∀ (F:List (List ℤ)),∀ f∈F,∀ c∈f,c.natAbs<=nm2 F
  | [],f,hf,_,_=>by simp at hf
  | g ::F,f,hf,c,hc=>by
    rw [nm2_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · have:∀ p:List ℤ,∀ c∈p,c.natAbs<=nm p:=by
        intro p;induction p with
        | nil=>simp
        | cons d p ih=>
          intro c hc;rw [nm_cons]
          rcases List.mem_cons.mp hc with rfl | hc
          ·omega
          ·have:=ih c hc;omega
      have:=this f c hc;omega
    ·have:=coef_le_nm2 F f hf c hc;omega
theorem dec_sound (B M R m:ℕ) (strict:Bool) (F:List (List ℤ)) (V:ℤ) (hB1:1<=B)
    (hV:V=e2 F ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ)) (hR:F.length<=R) (hM:RL M F)
    (hB:2*nm2 F<2^B) (h:tst strict m (decZ B M R V)=true) (s t:ℝ)
    (hs0:0<=s) (hs1:s<=1) (ht0:0<=t) (ht1:t<=1):
    0<=e2 F s t∧(strict=true->m=0->0<e2 F s t):=by
  have hc:∀ f∈F,∀ c∈f,2* |c| <((2^B:ℕ):ℤ):=by
    intro f hf c hc
    have h1:=coef_le_nm2 F f hf c hc
    have h2:(2*c.natAbs:ℤ)<((2^B:ℕ):ℤ):=by exact_mod_cast (by omega:2*c.natAbs<2^B)
    rw [Int.abs_eq_natAbs];exact h2
  rw [decZ,hV,(rows_dec B M hB1 R F hR hM hc).2] at h
  have:=tst_sound strict m _ h s t hs0 hs1 ht0 ht1
  rwa [e2_padded] at this
end WCP107534H10b
namespace WCP107534H10b
open Finset WCP107534H8
noncomputable def certG {R:Type} [CommRing R] (dQ dB:ℤ) (BL QL QH AL AH E Q:R):R×R:=
  let Dn:=E*QH+AH*Q
  let Xn:=(dB:R)*Dn+BL*(Dn-E*QH)
  let Yn:=Dn-E*(QL+AL)
  let Zn:=(Dn+(dQ:R)*E)*(Dn-E*QL)
  let X2:=Xn*Xn
  let YD:=Yn*Dn
  let Mn:=X2+(dB:R)^2*YD-BL*BL*Zn
  (Mn*Mn-4*(dB:R)^2*(X2*YD),X2-BL*BL*Zn)
noncomputable def certL (dQ dB:ℤ) (BL QL QH AL AH E Q:List (List ℤ)):List (List ℤ)×List (List ℤ):=
  let Dn:=add2 (mul2 E QH) (mul2 AH Q)
  let Xn:=add2 (sm2 dB Dn) (mul2 BL (sub2 Dn (mul2 E QH)))
  let Yn:=sub2 Dn (mul2 E (add2 QL AL))
  let Zn:=mul2 (add2 Dn (sm2 dQ E)) (sub2 Dn (mul2 E QL))
  let X2:=mul2 Xn Xn
  let YD:=mul2 Yn Dn
  let Mn:=sub2 (add2 X2 (sm2 (dB^2) YD)) (mul2 (mul2 BL BL) Zn)
  (sub2 (mul2 Mn Mn) (sm2 (4*dB^2) (mul2 X2 YD)),sub2 X2 (mul2 (mul2 BL BL) Zn))
noncomputable def certN (dQ dB:ℤ) (bl ql qh al ah e q:ℕ):ℕ×ℕ:=
  let d:=e*qh+ah*q
  let x:=dB.natAbs*d+bl*(d+e*qh)
  let y:=d+e*(ql+al)
  let z:=(d+dQ.natAbs*e)*(d+e*ql)
  let x2:=x*x
  let yd:=y*d
  let mm:=x2+dB.natAbs^2*yd+bl*bl*z
  (mm*mm+4*dB.natAbs^2*(x2*yd),x2+bl*bl*z)
noncomputable def certW (bl ql qh al ah e q:ℕ):ℕ×ℕ:=
  let d:=max (e+qh-1) (ah+q-1)
  let x:=max d (bl+max d (e+qh-1)-1)
  let y:=max d (e+max ql al-1)
  let z:=max d e+max d (e+ql-1)-1
  let x2:=x+x-1
  let yd:=y+d-1
  let mm:=max (max x2 yd) (bl+bl-1+z-1)
  (max (mm+mm-1) (x2+yd-1),max x2 (bl+bl-1+z-1))
lemma e2_certL {R:Type} [CommRing R] (dQ dB:ℤ) (BL QL QH AL AH E Q:List (List ℤ)) (s t:R):
    e2 (certL dQ dB BL QL QH AL AH E Q).1 s t=
      (certG dQ dB (e2 BL s t) (e2 QL s t) (e2 QH s t) (e2 AL s t) (e2 AH s t) (e2 E s t) (e2 Q s t)).1∧
    e2 (certL dQ dB BL QL QH AL AH E Q).2 s t=
      (certG dQ dB (e2 BL s t) (e2 QL s t) (e2 QH s t) (e2 AL s t) (e2 AH s t) (e2 E s t) (e2 Q s t)).2:=by
  refine ⟨?_,?_⟩<;>simp only [certL,certG,e2_add2,e2_mul2,e2_sub2,e2_sm2]<;>push_cast<;>rfl
lemma certG_real (dQ dB:ℤ) (hQ:(dQ:ℝ)≠0) (hB:(dB:ℝ)≠0) (BL QL QH AL AH E Q:ℝ):
    (certG dQ dB BL QL QH AL AH E Q).1=(dB:ℝ)^4*(dQ:ℝ)^4*
      P1r (BL/dB) (QL/dQ) (QH/dQ) (AL/dQ) (AH/dQ) E Q∧
    (certG dQ dB BL QL QH AL AH E Q).2=(dB:ℝ)^2*(dQ:ℝ)^2*
      P2r (BL/dB) (QL/dQ) (QH/dQ) (AH/dQ) E Q:=by
  simp only [certG,P1r,P2r,Dv]
  constructor<;>field_simp<;>ring
lemma nm2_certL (dQ dB:ℤ) (BL QL QH AL AH E Q:List (List ℤ)):
    nm2 (certL dQ dB BL QL QH AL AH E Q).1<=(certN dQ dB (nm2 BL) (nm2 QL) (nm2 QH) (nm2 AL) (nm2 AH) (nm2 E) (nm2 Q)).1∧
    nm2 (certL dQ dB BL QL QH AL AH E Q).2<=(certN dQ dB (nm2 BL) (nm2 QL) (nm2 QH) (nm2 AL) (nm2 AH) (nm2 E) (nm2 Q)).2:=by
  simp only [certL,certN]
  have hEQH:nm2 (mul2 E QH)<=nm2 E*nm2 QH:=nm2_mul2 _ _
  have hD:nm2 (add2 (mul2 E QH) (mul2 AH Q))<=nm2 E*nm2 QH+nm2 AH*nm2 Q:=
    le_trans (nm2_add2 _ _) (add_le_add hEQH (nm2_mul2 _ _))
  set D:=add2 (mul2 E QH) (mul2 AH Q)
  set d:=nm2 E*nm2 QH+nm2 AH*nm2 Q
  have hX:nm2 (add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH))))<=dB.natAbs*d+nm2 BL*(d+nm2 E*nm2 QH):=by
    refine le_trans (nm2_add2 _ _) (add_le_add ?_ ?_)
    ·rw [nm2_sm2];exact Nat.mul_le_mul_left _ hD
    ·exact le_trans (nm2_mul2 _ _) (Nat.mul_le_mul_left _ (le_trans (nm2_sub2 _ _) (add_le_add hD hEQH)))
  set X:=add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH)))
  set x:=dB.natAbs*d+nm2 BL*(d+nm2 E*nm2 QH)
  have hY:nm2 (sub2 D (mul2 E (add2 QL AL)))<=d+nm2 E*(nm2 QL+nm2 AL):=
    le_trans (nm2_sub2 _ _) (add_le_add hD (le_trans (nm2_mul2 _ _) (Nat.mul_le_mul_left _ (nm2_add2 _ _))))
  set Y:=sub2 D (mul2 E (add2 QL AL))
  set y:=d+nm2 E*(nm2 QL+nm2 AL)
  have hZ:nm2 (mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL)))<=(d+dQ.natAbs*nm2 E)*(d+nm2 E*nm2 QL):=by
    refine le_trans (nm2_mul2 _ _) (Nat.mul_le_mul ?_ ?_)
    ·refine le_trans (nm2_add2 _ _) (add_le_add hD ?_);rw [nm2_sm2]
    ·exact le_trans (nm2_sub2 _ _) (add_le_add hD (nm2_mul2 _ _))
  set Z:=mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL))
  set z:=(d+dQ.natAbs*nm2 E)*(d+nm2 E*nm2 QL)
  have hX2:nm2 (mul2 X X)<=x*x:=le_trans (nm2_mul2 _ _) (Nat.mul_le_mul hX hX)
  have hYD:nm2 (mul2 Y D)<=y*d:=le_trans (nm2_mul2 _ _) (Nat.mul_le_mul hY hD)
  have hBZ:nm2 (mul2 (mul2 BL BL) Z)<=nm2 BL*nm2 BL*z:=
    le_trans (nm2_mul2 _ _) (Nat.mul_le_mul (nm2_mul2 _ _) hZ)
  have hM:nm2 (sub2 (add2 (mul2 X X) (sm2 (dB^2) (mul2 Y D))) (mul2 (mul2 BL BL) Z))<=
      x*x+dB.natAbs^2*(y*d)+nm2 BL*nm2 BL*z:=by
    refine le_trans (nm2_sub2 _ _) (add_le_add (le_trans (nm2_add2 _ _) (add_le_add hX2 ?_)) hBZ)
    rw [nm2_sm2,Int.natAbs_pow];exact Nat.mul_le_mul_left _ hYD
  constructor
  · refine le_trans (nm2_sub2 _ _) (add_le_add (le_trans (nm2_mul2 _ _) (Nat.mul_le_mul hM hM)) ?_)
    rw [nm2_sm2]
    have:(4*dB^2).natAbs=4*dB.natAbs^2:=by rw [Int.natAbs_mul,Int.natAbs_pow];rfl
    rw [this];exact Nat.mul_le_mul_left _ (le_trans (nm2_mul2 _ _) (Nat.mul_le_mul hX2 hYD))
  ·exact le_trans (nm2_sub2 _ _) (add_le_add hX2 hBZ)
lemma RL_certL (dQ dB:ℤ) (BL QL QH AL AH E Q:List (List ℤ)) (bl ql qh al ah e q:ℕ)
    (h1:1<=bl) (h2:1<=ql) (h3:1<=qh) (h4:1<=al) (h5:1<=ah) (h6:1<=e) (h7:1<=q)
    (rBL:RL bl BL) (rQL:RL ql QL) (rQH:RL qh QH) (rAL:RL al AL) (rAH:RL ah AH) (rE:RL e E) (rQ:RL q Q):
    RL (certW bl ql qh al ah e q).1 (certL dQ dB BL QL QH AL AH E Q).1∧
    RL (certW bl ql qh al ah e q).2 (certL dQ dB BL QL QH AL AH E Q).2:=by
  simp only [certL,certW]
  have hEQH:=RL_mul2' h6 h3 E QH rE rQH
  have hD:RL (max (e+qh-1) (ah+q-1)) (add2 (mul2 E QH) (mul2 AH Q)):=
    RL_add2 _ _ (RL_mono (le_max_left _ _) hEQH) (RL_mono (le_max_right _ _) (RL_mul2' h5 h7 AH Q rAH rQ))
  set D:=add2 (mul2 E QH) (mul2 AH Q)
  set d:=max (e+qh-1) (ah+q-1)
  have hd:1<=d:=le_trans (by omega) (le_max_left _ _)
  have hX:RL (max d (bl+max d (e+qh-1)-1)) (add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH)))):=by
    refine RL_add2 _ _ (RL_mono (le_max_left _ _) (RL_sm2 _ _ hD)) (RL_mono (le_max_right _ _) ?_)
    exact RL_mul2' h1 (le_trans hd (le_max_left _ _)) _ _ rBL
      (RL_sub2 _ _ (RL_mono (le_max_left _ _) hD) (RL_mono (le_max_right _ _) hEQH))
  set X:=add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH)))
  set x:=max d (bl+max d (e+qh-1)-1)
  have hx:1<=x:=le_trans hd (le_max_left _ _)
  have hY:RL (max d (e+max ql al-1)) (sub2 D (mul2 E (add2 QL AL))):=
    RL_sub2 _ _ (RL_mono (le_max_left _ _) hD) (RL_mono (le_max_right _ _) (RL_mul2' h6 (le_trans h2 (le_max_left _ _))
      _ _ rE (RL_add2 _ _ (RL_mono (le_max_left _ _) rQL) (RL_mono (le_max_right _ _) rAL))))
  set Y:=sub2 D (mul2 E (add2 QL AL))
  set y:=max d (e+max ql al-1)
  have hy:1<=y:=le_trans hd (le_max_left _ _)
  have hZ:RL (max d e+max d (e+ql-1)-1) (mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL))):=
    RL_mul2' (le_trans hd (le_max_left _ _)) (le_trans hd (le_max_left _ _)) _ _
      (RL_add2 _ _ (RL_mono (le_max_left _ _) hD) (RL_mono (le_max_right _ _) (RL_sm2 _ _ rE)))
      (RL_sub2 _ _ (RL_mono (le_max_left _ _) hD) (RL_mono (le_max_right _ _) (RL_mul2' h6 h2 _ _ rE rQL)))
  set Z:=mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL))
  set z:=max d e+max d (e+ql-1)-1
  have hz:1<=z:=by have:=le_max_left d e;have:=le_max_left d (e+ql-1);omega
  have hX2:=RL_mul2' hx hx X X hX hX
  have hYD:=RL_mul2' hy hd Y D hY hD
  have hBB:=RL_mul2' h1 h1 BL BL rBL rBL
  have hBZ:=RL_mul2' (show 1<=bl+bl-1 by omega) hz _ _ hBB hZ
  have hM:RL (max (max (x+x-1) (y+d-1)) (bl+bl-1+z-1))
      (sub2 (add2 (mul2 X X) (sm2 (dB^2) (mul2 Y D))) (mul2 (mul2 BL BL) Z)):=
    RL_sub2 _ _ (RL_mono (le_max_left _ _) (RL_add2 _ _ (RL_mono (le_max_left _ _) hX2)
      (RL_mono (le_max_right _ _) (RL_sm2 _ _ hYD)))) (RL_mono (le_max_right _ _) hBZ)
  set m:=max (max (x+x-1) (y+d-1)) (bl+bl-1+z-1)
  have hm:1<=m:=le_trans (show 1<=x+x-1 by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  constructor
  ·exact RL_sub2 _ _ (RL_mono (le_max_left _ _) (RL_mul2' hm hm _ _ hM hM))
      (RL_mono (le_max_right _ _) (RL_sm2 _ _ (RL_mul2' (by omega) (by omega) _ _ hX2 hYD)))
  ·exact RL_sub2 _ _ (RL_mono (le_max_left _ _) hX2) (RL_mono (le_max_right _ _) hBZ)
lemma len_certL (dQ dB:ℤ) (BL QL QH AL AH E Q:List (List ℤ)) (bl ql qh al ah e q:ℕ)
    (h1:1<=bl) (h2:1<=ql) (h3:1<=qh) (h4:1<=al) (h5:1<=ah) (h6:1<=e) (h7:1<=q)
    (rBL:BL.length<=bl) (rQL:QL.length<=ql) (rQH:QH.length<=qh) (rAL:AL.length<=al) (rAH:AH.length<=ah)
    (rE:E.length<=e) (rQ:Q.length<=q):
    (certL dQ dB BL QL QH AL AH E Q).1.length<=(certW bl ql qh al ah e q).1∧
    (certL dQ dB BL QL QH AL AH E Q).2.length<=(certW bl ql qh al ah e q).2:=by
  simp only [certL,certW,len_add2,len_sub2,len_sm2]
  have hEQH:=len_mul2_le E QH e qh rE rQH h3
  have hD:(add2 (mul2 E QH) (mul2 AH Q)).length<=max (e+qh-1) (ah+q-1):=by
    rw [len_add2];exact max_le_max hEQH (len_mul2_le AH Q ah q rAH rQ h7)
  set D:=add2 (mul2 E QH) (mul2 AH Q)
  set d:=max (e+qh-1) (ah+q-1)
  have hd:1<=d:=le_trans (by omega) (le_max_left _ _)
  have hX:(add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH)))).length<=max d (bl+max d (e+qh-1)-1):=by
    rw [len_add2,len_sm2]
    exact max_le_max hD (len_mul2_le _ _ _ _ rBL (by rw [len_sub2];exact max_le_max hD hEQH)
      (le_trans hd (le_max_left _ _)))
  set X:=add2 (sm2 dB D) (mul2 BL (sub2 D (mul2 E QH)))
  set x:=max d (bl+max d (e+qh-1)-1)
  have hx:1<=x:=le_trans hd (le_max_left _ _)
  have hY:(sub2 D (mul2 E (add2 QL AL))).length<=max d (e+max ql al-1):=by
    rw [len_sub2]
    exact max_le_max hD (len_mul2_le _ _ _ _ rE (by rw [len_add2];exact max_le_max rQL rAL)
      (le_trans h2 (le_max_left _ _)))
  set Y:=sub2 D (mul2 E (add2 QL AL))
  set y:=max d (e+max ql al-1)
  have hy:1<=y:=le_trans hd (le_max_left _ _)
  have hZ:(mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL))).length<=max d e+max d (e+ql-1)-1:=by
    refine len_mul2_le _ _ _ _ (by rw [len_add2,len_sm2];exact max_le_max hD rE)
      (by rw [len_sub2];exact max_le_max hD (len_mul2_le _ _ _ _ rE rQL h2)) (le_trans hd (le_max_left _ _))
  set Z:=mul2 (add2 D (sm2 dQ E)) (sub2 D (mul2 E QL))
  set z:=max d e+max d (e+ql-1)-1
  have hz:1<=z:=by have:=le_max_left d e;have:=le_max_left d (e+ql-1);omega
  have hX2:=len_mul2_le X X x x hX hX hx
  have hYD:=len_mul2_le Y D y d hY hD hd
  have hBB:=len_mul2_le BL BL bl bl rBL rBL h1
  have hBZ:=len_mul2_le _ _ _ _ hBB hZ hz
  have hM:(sub2 (add2 (mul2 X X) (sm2 (dB^2) (mul2 Y D))) (mul2 (mul2 BL BL) Z)).length<=
      max (max (x+x-1) (y+d-1)) (bl+bl-1+z-1):=by
    rw [len_sub2,len_add2,len_sm2];exact max_le_max (max_le_max hX2 hYD) hBZ
  set m:=max (max (x+x-1) (y+d-1)) (bl+bl-1+z-1)
  have hm:1<=m:=le_trans (show 1<=x+x-1 by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  constructor
  ·exact max_le_max (len_mul2_le _ _ _ _ hM hM hm) (len_mul2_le _ _ _ _ hX2 hYD (by omega))
  ·exact max_le_max hX2 hBZ
end WCP107534H10b
namespace WCP107534H10b
open Finset WCP107534H8
def cc:ℤ:=400000
def dBc:ℤ:=12*cc^4
def cDn:ℤ:=2^128
def dqc:ℤ:=152064000000000000000000000000
def dac:ℤ:=1008000000000000000000000000
def sE (n:ℕ):ℤ:=n*n.factorial*100^n
noncomputable def tm1 (k0 k1 k2 k3 k4 k5 k6:ℤ) (Θ N W:List (List ℤ)):List (List ℤ):=
  add2 (add2 (add2 (add2 (add2 (add2 [[k0]] (sm2 k1 (mul2 Θ N))) (sm2 k2 (mul2 Θ (mul2 N N))))
    (sm2 k3 (mul2 (mul2 Θ Θ) (mul2 N N)))) (sm2 k4 (mul2 (mul2 (mul2 Θ Θ) (mul2 N N)) W)))
    (sm2 k5 (mul2 (mul2 (mul2 Θ Θ) (mul2 N N)) (mul2 W W)))) (sm2 k6 (mul2 (mul2 Θ (mul2 Θ Θ)) (mul2 N (mul2 N N))))
noncomputable def tm2 (k0 k1 k2 k3 k4 k5 k6:ℤ) (Θ N:List (List ℤ)):List (List ℤ):=
  add2 (add2 (add2 (add2 (add2 (add2 [[k0]] (sm2 k1 (mul2 Θ N))) (sm2 k2 (mul2 Θ (mul2 N N))))
    (sm2 k3 (mul2 Θ (mul2 N (mul2 N N))))) (sm2 k4 (mul2 (mul2 Θ Θ) (mul2 N N))))
    (sm2 k5 (mul2 (mul2 Θ Θ) (mul2 N (mul2 N N))))) (sm2 k6 (mul2 (mul2 Θ (mul2 Θ Θ)) (mul2 N (mul2 N N))))
lemma e2_one {R:Type} [CommRing R] (k:ℤ) (s t:R):e2 [[k]] s t=k:=by simp [e2,eg]
lemma e2_tm1 {R:Type} [CommRing R] (k0 k1 k2 k3 k4 k5 k6:ℤ) (Θ N W:List (List ℤ)) (s t:R):
    e2 (tm1 k0 k1 k2 k3 k4 k5 k6 Θ N W) s t=k0+k1*(e2 Θ s t*e2 N s t)+k2*(e2 Θ s t*e2 N s t^2)+
      k3*(e2 Θ s t^2*e2 N s t^2)+k4*(e2 Θ s t^2*e2 N s t^2*e2 W s t)+
      k5*(e2 Θ s t^2*e2 N s t^2*e2 W s t^2)+k6*(e2 Θ s t^3*e2 N s t^3):=by
  simp only [tm1,e2_add2,e2_sm2,e2_mul2,e2_one];ring
lemma e2_tm2 {R:Type} [CommRing R] (k0 k1 k2 k3 k4 k5 k6:ℤ) (Θ N:List (List ℤ)) (s t:R):
    e2 (tm2 k0 k1 k2 k3 k4 k5 k6 Θ N) s t=k0+k1*(e2 Θ s t*e2 N s t)+k2*(e2 Θ s t*e2 N s t^2)+
      k3*(e2 Θ s t*e2 N s t^3)+k4*(e2 Θ s t^2*e2 N s t^2)+
      k5*(e2 Θ s t^2*e2 N s t^3)+k6*(e2 Θ s t^3*e2 N s t^3):=by
  simp only [tm2,e2_add2,e2_sm2,e2_mul2,e2_one];ring
noncomputable def Θl (a b:ℕ):List (List ℤ):=[[(a:ℤ),(b:ℤ)]]
noncomputable def Nl (a b P:ℕ):List (List ℤ):=mul2 (Θl a b) [[],[(P:ℤ)]]
noncomputable def Wl (a b P:ℕ):List (List ℤ):=sm2 P (Θl a b)
noncomputable def BLl (N W:List (List ℤ)):List (List ℤ):=
  add2 (add2 (add2 [[12*cc^4]] (sm2 (12*cc^3) N)) (sm2 (18*cc^2) (mul2 N N)))
    (mul2 (add2 [[29*cc]] (sm2 60 W)) (mul2 N (mul2 N N)))
noncomputable def qfl (Θ N W:List (List ℤ)):List (List ℤ):=
  tm1 152064000000000000000000000000 (-1900800000000000000000) (-3168000000000000) 11880000000000 39600000 33 88000 Θ N W
noncomputable def qlfl (Θ N:List (List ℤ)):List (List ℤ):=
  tm2 152064000000000000000000000000 (-1900800000000000000000) (-3168000000000000) (-6210000000) 11880000000000 39600000
    (-88000) Θ N
noncomputable def afl (Θ N W:List (List ℤ)):List (List ℤ):=
  tm1 1008000000000000000000000000 (-50400000000000000000) (-168000000000000) 1260000000000 8400000 14 34125 Θ N W
noncomputable def alfl (Θ N:List (List ℤ)):List (List ℤ):=
  tm2 1008000000000000000000000000 (-50400000000000000000) (-168000000000000) (-690000000) 1260000000000 8400000
    (-34125) Θ N
noncomputable def El (Θ N:List (List ℤ)):List (List ℤ):=sm2 (252*cc^2) (add2 (sm2 4000 Θ) N)
noncomputable def Ql (Θ N:List (List ℤ)):List (List ℤ):=
  add2 (add2 (sm2 (126*cc^2) (add2 (sm2 4000 Θ) N)) (sm2 (252*cc^2) (add2 [[cc]] (sm2 (-2) N))))
    (mul2 (mul2 (sm2 4000 Θ) (add2 (sm2 4000 Θ) N)) (add2 [[21*cc]] (sm2 46 N)))
noncomputable def dQf (n n2:ℕ):ℤ:=cDn^2*sE n*sE n2*dqc*dac
noncomputable def pcs (a b P n n2:ℕ) (cL cH:ℤ):List (List (List ℤ)):=
  [BLl (Nl a b P) (Wl a b P),
   sm2 (cL*cDn*sE n2*dac) (mS (epoly (-1) b 100 n (-1)) (qlfl (Θl a b) (Nl a b P))),
   sm2 (cH*cDn*sE n2*dac) (mS (epoly (-1) b 100 n 1) (qfl (Θl a b) (Nl a b P) (Wl a b P))),
   sm2 (cL^2*sE n*dqc) (mS (epoly (-1) (2*b) 100 n2 (-1)) (alfl (Θl a b) (Nl a b P))),
   sm2 (cH^2*sE n*dqc) (mS (epoly (-1) (2*b) 100 n2 1) (afl (Θl a b) (Nl a b P) (Wl a b P))),
   El (Θl a b) (Nl a b P),Ql (Θl a b) (Nl a b P)]
noncomputable def gP (L:List (List (List ℤ))) (i:ℕ):List (List ℤ):=L.getD i []
noncomputable def P1G (L:List (List (List ℤ))) (dQ:ℤ):List (List ℤ):=
  (certL dQ dBc (gP L 0) (gP L 1) (gP L 2) (gP L 3) (gP L 4) (gP L 5) (gP L 6)).1
noncomputable def P2G (L:List (List (List ℤ))) (dQ:ℤ):List (List ℤ):=
  (certL dQ dBc (gP L 0) (gP L 1) (gP L 2) (gP L 3) (gP L 4) (gP L 5) (gP L 6)).2
noncomputable def CpG (L:List (List (List ℤ))) (dQ:ℤ) (P:ℕ) (T2:List (List ℤ)):List (List ℤ):=
  add2 (sm2 (100*P) [(P1G L dQ).headD []]) (mul2 T2 (P1G L dQ).tail)
noncomputable def nbG (L:List (List (List ℤ))) (dQ:ℤ):ℕ×ℕ:=
  certN dQ dBc (nm2 (gP L 0)) (nm2 (gP L 1)) (nm2 (gP L 2)) (nm2 (gP L 3)) (nm2 (gP L 4)) (nm2 (gP L 5)) (nm2 (gP L 6))
noncomputable def wbG (L:List (List (List ℤ))):ℕ×ℕ:=
  certW (wd (gP L 0)) (wd (gP L 1)) (wd (gP L 2)) (wd (gP L 3)) (wd (gP L 4)) (wd (gP L 5)) (wd (gP L 6))
noncomputable def hbG (L:List (List (List ℤ))):ℕ×ℕ:=
  certW (gP L 0).length (gP L 1).length (gP L 2).length (gP L 3).length (gP L 4).length (gP L 5).length (gP L 6).length
noncomputable def V1G (L:List (List (List ℤ))) (dQ:ℤ) (B M:ℕ):ℤ:=
  (certG dQ dBc (pk2S B (B*M) (gP L 0)) (pk2S B (B*M) (gP L 1)) (pk2S B (B*M) (gP L 2)) (pk2S B (B*M) (gP L 3))
    (pk2S B (B*M) (gP L 4)) (pk2S B (B*M) (gP L 5)) (pk2S B (B*M) (gP L 6))).1
noncomputable def V10G (L:List (List (List ℤ))) (dQ:ℤ) (B:ℕ):ℤ:=
  (certG dQ dBc (pkS B ((gP L 0).headD [])) (pkS B ((gP L 1).headD [])) (pkS B ((gP L 2).headD []))
    (pkS B ((gP L 3).headD [])) (pkS B ((gP L 4).headD [])) (pkS B ((gP L 5).headD [])) (pkS B ((gP L 6).headD []))).1
noncomputable def V2G (L:List (List (List ℤ))) (dQ:ℤ) (B2 M2:ℕ):ℤ:=
  (certG dQ dBc (pk2S B2 (B2*M2) (gP L 0)) (pk2S B2 (B2*M2) (gP L 1)) (pk2S B2 (B2*M2) (gP L 2))
    (pk2S B2 (B2*M2) (gP L 3)) (pk2S B2 (B2*M2) (gP L 4)) (pk2S B2 (B2*M2) (gP L 5)) (pk2S B2 (B2*M2) (gP L 6))).2
noncomputable def pos7 (L:List (List (List ℤ))):Bool:=
  decide (1<=wd (gP L 0))&&decide (1<=wd (gP L 1))&&decide (1<=wd (gP L 2))&&decide (1<=wd (gP L 3))&&
  decide (1<=wd (gP L 4))&&decide (1<=wd (gP L 5))&&decide (1<=wd (gP L 6))&&
  decide (1<=(gP L 0).length)&&decide (1<=(gP L 1).length)&&decide (1<=(gP L 2).length)&&
  decide (1<=(gP L 3).length)&&decide (1<=(gP L 4).length)&&decide (1<=(gP L 5).length)&&
  decide (1<=(gP L 6).length)
noncomputable def okB (L:List (List (List ℤ))) (dQ:ℤ) (P B M R B2 M2 R2:ℕ) (T2:List (List ℤ)):Bool:=
  decide (1<=B)&&decide (1<=B2)&&pos7 L&&decide (1<=wd T2)&&decide (T2.length<=1)&&decide (1<=P)&&
  decide (1<=(wbG L).1)&&
  decide (2*(100*P*(nbG L dQ).1+nm2 T2*(nbG L dQ).1)<2^B)&&decide (2*(nbG L dQ).2<2^B2)&&
  decide (max (wbG L).1 (wd T2+(wbG L).1-1)<=M)&&decide (max 1 (hbG L).1<=R)&&
  decide ((wbG L).2<=M2)&&decide ((hbG L).2<=R2)
noncomputable def okC (L:List (List (List ℤ))) (dQ:ℤ) (P B M R m:ℕ) (T2:List (List ℤ)):Bool:=
  tst false m (decZ B M R ((100*P:ℤ)*V10G L dQ B+
    pk2S B (B*M) T2*((V1G L dQ B M-V10G L dQ B)>>>(B*M))))
noncomputable def okR (L:List (List (List ℤ))) (dQ:ℤ) (B M m:ℕ):Bool:=tst false m (decZ B M 1 (-V10G L dQ B))
noncomputable def okP (L:List (List (List ℤ))) (dQ:ℤ) (B2 M2 R2:ℕ):Bool:=
  tst true 0 (decZ B2 M2 R2 (V2G L dQ B2 M2))
noncomputable def okCell (a b P n n2:ℕ) (cL cH:ℤ) (B M R B2 M2 R2 m:ℕ):Bool:=
  okB (pcs a b P n n2 cL cH) (dQf n n2) P B M R B2 M2 R2 (mul2 (Θl a b) (Θl a b))&&
  okC (pcs a b P n n2 cL cH) (dQf n n2) P B M R m (mul2 (Θl a b) (Θl a b))&&
  okR (pcs a b P n n2 cL cH) (dQf n n2) B M m&&okP (pcs a b P n n2 cL cH) (dQf n n2) B2 M2 R2&&
  tst true 0 (gP (pcs a b P n n2 cL cH) 1)&&tst false 0 (gP (pcs a b P n n2 cL cH) 3)
lemma e2_head_tail {R:Type} [CommRing R] (F:List (List ℤ)) (s t:R):
    e2 F s t=eg (F.headD []) s+t*e2 F.tail s t:=by
  cases F<;>simp [e2,eg]
lemma nm2_head (F:List (List ℤ)):nm (F.headD [])<=nm2 F:=by
  cases F with
  | nil=>simp [nm]
  | cons f F=>simp only [List.headD_cons];rw [nm2_cons];omega
lemma nm2_tail (F:List (List ℤ)):nm2 F.tail<=nm2 F:=by
  cases F with
  | nil=>simp
  | cons f F=>simp only [List.tail_cons];rw [nm2_cons];omega
lemma RL_head {M:ℕ} (F:List (List ℤ)) (h:RL M F):(F.headD []).length<=M:=by
  cases F with
  | nil=>simp
  | cons f F=>exact h f (by simp)
theorem cellG_sound (L:List (List (List ℤ))) (dQ:ℤ) (P B M R B2 M2 R2 m:ℕ) (T2:List (List ℤ))
    (hb:okB L dQ P B M R B2 M2 R2 T2=true) (hc:okC L dQ P B M R m T2=true) (hr:okR L dQ B M m=true)
    (hp:okP L dQ B2 M2 R2=true) (s t:ℝ) (hs0:0<=s) (hs1:s<=1) (ht0:0<=t) (ht1:t<=1):
    0<=e2 (CpG L dQ P T2) s t∧0<=-e2 (P1G L dQ) s 0∧0<e2 (P2G L dQ) s t:=by
  simp only [okB,pos7,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1,hB2⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w0,w1⟩,w2⟩,w3⟩,w4⟩,w5⟩,w6⟩,l0⟩,l1⟩,l2⟩,l3⟩,l4⟩,l5⟩,l6⟩⟩,wT⟩,lT⟩,hP1⟩,wb1⟩,hNB⟩,hNB2⟩,hM⟩,hR⟩,hM2⟩,hR2⟩:=hb
  obtain ⟨n1,n2⟩:=nm2_certL dQ dBc (gP L 0) (gP L 1) (gP L 2) (gP L 3) (gP L 4) (gP L 5) (gP L 6)
  obtain ⟨r1,r2⟩:=RL_certL dQ dBc (gP L 0) (gP L 1) (gP L 2) (gP L 3) (gP L 4) (gP L 5) (gP L 6) _ _ _ _ _ _ _
    w0 w1 w2 w3 w4 w5 w6 (RL_wd _) (RL_wd _) (RL_wd _) (RL_wd _) (RL_wd _) (RL_wd _) (RL_wd _)
  obtain ⟨h1,h2⟩:=len_certL dQ dBc (gP L 0) (gP L 1) (gP L 2) (gP L 3) (gP L 4) (gP L 5) (gP L 6) _ _ _ _ _ _ _
    l0 l1 l2 l3 l4 l5 l6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  change nm2 (P1G L dQ)<=(nbG L dQ).1 at n1
  change nm2 (P2G L dQ)<=(nbG L dQ).2 at n2
  change RL (wbG L).1 (P1G L dQ) at r1
  change RL (wbG L).2 (P2G L dQ) at r2
  change (P1G L dQ).length<=(hbG L).1 at h1
  change (P2G L dQ).length<=(hbG L).2 at h2
  have eV1:V1G L dQ B M=e2 (P1G L dQ) ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ):=by
    simp only [V1G,P1G,pk2S_eq];exact ((e2_certL _ _ _ _ _ _ _ _ _ _ _).1).symm
  have eV10:V10G L dQ B=eg ((P1G L dQ).headD []) ((2^B:ℕ):ℤ):=by
    rw [ <-e2_t0];simp only [V10G,P1G,pkS_eq,<-e2_t0];exact ((e2_certL _ _ _ _ _ _ _ _ _ _ _).1).symm
  have eV2:V2G L dQ B2 M2=e2 (P2G L dQ) ((2^B2:ℕ):ℤ) ((2^(B2*M2):ℕ):ℤ):=by
    simp only [V2G,P2G,pk2S_eq];exact ((e2_certL _ _ _ _ _ _ _ _ _ _ _).2).symm
  have hYpos:(0:ℤ)<((2^(B*M):ℕ):ℤ):=by positivity
  have eSh:(V1G L dQ B M-V10G L dQ B)>>>(B*M)=
      e2 (P1G L dQ).tail ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ):=by
    rw [eV1,eV10,Int.shiftRight_eq_div_pow,e2_head_tail (P1G L dQ),add_sub_cancel_left]
    have:(2:ℤ)^(B*M)=((2^(B*M):ℕ):ℤ):=by push_cast;rfl
    first | exact Int.mul_ediv_cancel_left _ hYpos.ne' | (rw [this];exact Int.mul_ediv_cancel_left _ hYpos.ne')
  have c1:(100*P:ℤ)*V10G L dQ B+pk2S B (B*M) T2*((V1G L dQ B M-V10G L dQ B)>>>(B*M))=
      e2 (CpG L dQ P T2) ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ):=by
    rw [eSh,eV10,pk2S_eq,CpG,e2_add2,e2_sm2,e2_mul2];simp [e2]
  have cl:(CpG L dQ P T2).length<=R:=by
    rw [CpG,len_add2,len_sm2]
    have:=len_mul2 T2 (P1G L dQ).tail
    simp only [List.length_cons,List.length_nil,List.length_tail] at this ⊢
    omega
  have cw:RL M (CpG L dQ P T2):=by
    rw [CpG]
    refine RL_add2 _ _ (RL_sm2 _ _ ?_) ?_
    · intro u hu
      simp only [List.mem_singleton] at hu;subst hu
      exact le_trans (RL_head _ r1) (le_trans (le_max_left _ _) hM)
    · refine RL_mono hM (RL_mono (le_max_right _ _) (RL_mul2' wT wb1 _ _ (RL_wd _) ?_))
      intro u hu;exact r1 u (List.mem_of_mem_tail hu)
  have cn:2*nm2 (CpG L dQ P T2)<2^B:=by
    rw [CpG]
    have e1:=nm2_add2 (sm2 (100*P) [(P1G L dQ).headD []]) (mul2 T2 (P1G L dQ).tail)
    rw [nm2_sm2] at e1
    have e2h:nm2 [(P1G L dQ).headD []]=nm ((P1G L dQ).headD []):=by simp [nm2]
    have e3:=nm2_mul2 T2 (P1G L dQ).tail
    have e4:=nm2_head (P1G L dQ)
    have e5:=nm2_tail (P1G L dQ)
    have e6:((100*P:ℤ)).natAbs=100*P:=by
      have:((100*P:ℕ):ℤ)=(100*P:ℤ):=by push_cast;rfl
      rw [ <-this,Int.natAbs_natCast]
    rw [e2h,e6] at e1
    have f1:nm2 T2*nm2 (P1G L dQ).tail<=nm2 T2*(nbG L dQ).1:=Nat.mul_le_mul_left _ (le_trans e5 n1)
    have f2:100*P*nm ((P1G L dQ).headD [])<=100*P*(nbG L dQ).1:=Nat.mul_le_mul_left _ (le_trans e4 n1)
    omega
  have hC:=(dec_sound B M R m false _ _ hB1 c1 cl cw cn hc s t hs0 hs1 ht0 ht1).1
  have r0e:-V10G L dQ B=e2 [psm (-1) ((P1G L dQ).headD [])] ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ):=by
    rw [eV10];simp [e2,eg_psm]
  have r0w:RL M [psm (-1) ((P1G L dQ).headD [])]:=by
    intro u hu;simp only [List.mem_singleton] at hu;subst hu;rw [len_psm]
    exact le_trans (RL_head _ r1) (le_trans (le_max_left _ _) hM)
  have r0n:2*nm2 [psm (-1) ((P1G L dQ).headD [])]<2^B:=by
    have:nm2 [psm (-1) ((P1G L dQ).headD [])]=nm ((P1G L dQ).headD []):=by simp [nm2,nm_psm]
    rw [this];have:=le_trans (nm2_head (P1G L dQ)) n1
    have:(nbG L dQ).1<=100*P*(nbG L dQ).1:=Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hR0:=(dec_sound B M 1 m false _ _ hB1 r0e (by simp) r0w r0n hr s t hs0 hs1 ht0 ht1).1
  have hR0':e2 [psm (-1) ((P1G L dQ).headD [])] s t=-e2 (P1G L dQ) s 0:=by simp [e2,eg_psm,e2_t0]
  rw [hR0'] at hR0
  have hP2c:=(dec_sound B2 M2 R2 0 true (P2G L dQ) _ hB2 eV2 (le_trans h2 hR2) (RL_mono hM2 r2)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 n2) hNB2) hp s t hs0 hs1 ht0 ht1).2 rfl rfl
  exact ⟨hC,hR0,hP2c⟩
theorem cell_cert (a b P n n2:ℕ) (cL cH:ℤ) (B M R B2 M2 R2 m:ℕ)
    (h:okCell a b P n n2 cL cH B M R B2 M2 R2 m=true) (s t:ℝ) (hs0:0<=s) (hs1:s<=1) (ht0:0<=t)
    (ht1:t<=1):
    0<=e2 (CpG (pcs a b P n n2 cL cH) (dQf n n2) P (mul2 (Θl a b) (Θl a b))) s t∧
    0<=-e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s 0∧0<e2 (P2G (pcs a b P n n2 cL cH) (dQf n n2)) s t∧
    0<e2 (gP (pcs a b P n n2 cL cH) 1) s t∧0<=e2 (gP (pcs a b P n n2 cL cH) 3) s t:=by
  have e:okCell a b P n n2 cL cH B M R B2 M2 R2 m=
    (okB (pcs a b P n n2 cL cH) (dQf n n2) P B M R B2 M2 R2 (mul2 (Θl a b) (Θl a b))&&
     okC (pcs a b P n n2 cL cH) (dQf n n2) P B M R m (mul2 (Θl a b) (Θl a b))&&
     okR (pcs a b P n n2 cL cH) (dQf n n2) B M m&&okP (pcs a b P n n2 cL cH) (dQf n n2) B2 M2 R2&&
     tst true 0 (gP (pcs a b P n n2 cL cH) 1)&&tst false 0 (gP (pcs a b P n n2 cL cH) 3)):=rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb,hc⟩,hr⟩,hp⟩,hq⟩,ha⟩:=h
  obtain ⟨c1,c2,c3⟩:=cellG_sound _ _ _ _ _ _ _ _ _ _ _ hb hc hr hp s t hs0 hs1 ht0 ht1
  exact ⟨c1,c2,c3,(tst_sound true 0 _ hq s t hs0 hs1 ht0 ht1).2 rfl rfl,
    (tst_sound false 0 _ ha s t hs0 hs1 ht0 ht1).1⟩
end WCP107534H10b
namespace WCP107534H10b
open Finset WCP107534H8 WCM107534I
lemma nlog_lo (y:ℝ) (h0:0<=y) (h1:y<1) (K:ℕ):
    ∑ k∈range K,y^(k+1)/((k:ℝ)+1)<=-Real.log (1-y):=
  sum_le_hasSum (range K) (fun i _=>by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0];exact h1))
lemma nlog_hi (y:ℝ) (h0:0<=y) (h1:y<1) (K:ℕ):
    -Real.log (1-y)<=∑ k∈range K,y^(k+1)/((k:ℝ)+1)+y^(K+1)/((K:ℝ)+1)*(1-y)⁻¹:=by
  have h:=Real.hasSum_pow_div_log_of_abs_lt_one (show |y| <1 by rw [abs_of_nonneg h0];exact h1)
  set f:=fun k:ℕ=>y^(k+1)/((k:ℝ)+1) with hf
  have ht:=(hasSum_nat_add_iff' K).mpr h
  have hg:=(hasSum_geometric_of_lt_one h0 h1).mul_left (y^(K+1)/((K:ℝ)+1))
  have hle:∀ k:ℕ,f (k+K)<=y^(K+1)/((K:ℝ)+1)*y^k:=by
    intro k
    simp only [hf]
    have e:y^(k+K+1)=y^(K+1)*y^k:=by rw [ <-pow_add];ring_nf
    rw [e]
    have h1:1/(((k+K:ℕ):ℝ)+1)<=1/((K:ℝ)+1):=by
      apply one_div_le_one_div_of_le (by positivity);push_cast;linarith [(Nat.cast_nonneg k:(0:ℝ)<=k)]
    have h2:0<=y^(K+1)*y^k:=by positivity
    push_cast at h1 ⊢
    rw [div_eq_mul_one_div,div_eq_mul_one_div (y^(K+1))]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have:=hasSum_le hle ht hg
  linarith
lemma L1b (ν:ℝ) (h0:0<ν) (h1:ν<=1/23):
    ν+ν^2/2+ν^3/3+ν^4/4+ν^5/5+ν^6/6<=-Real.log (1-ν)∧
    -Real.log (1-ν)<=ν+ν^2/2+ν^3/3+23/88*ν^4:=by
  constructor
  · have:=nlog_lo ν h0.le (by linarith) 6
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at this;norm_num at this;linarith
  · have:=nlog_hi ν h0.le (by linarith) 3
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at this;norm_num at this
    have h2:ν^4/4*(1-ν)⁻¹<=23/88*ν^4:=by
      rw [ <-div_eq_mul_inv,div_le_iff₀ (by linarith)];nlinarith [pow_pos h0 4]
    linarith
lemma L2b (ν:ℝ) (h0:0<ν) (h1:ν<=1/23):
    2*ν+2*ν^2+8/3*ν^3<=-Real.log (1-2*ν)∧
    -Real.log (1-2*ν)<=2*ν+2*ν^2+8/3*ν^3+92/21*ν^4∧
    -Real.log (1-2*ν)<=2*ν+2*ν^2+8/3*ν^3+4*ν^4+32/5*ν^5+32/3*ν^6+
      2944/147*ν^7:=by
  refine ⟨?_,?_,?_⟩
  · have:=nlog_lo (2*ν) (by linarith) (by linarith) 3
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at this;norm_num at this;nlinarith
  · have:=nlog_hi (2*ν) (by linarith) (by linarith) 3
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at this;norm_num at this
    have h2:(2*ν)^4/4*(1-2*ν)⁻¹<=92/21*ν^4:=by
      rw [ <-div_eq_mul_inv,div_le_iff₀ (by linarith)];nlinarith [pow_pos h0 4]
    nlinarith
  · have:=nlog_hi (2*ν) (by linarith) (by linarith) 6
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at this;norm_num at this
    have h2:(2*ν)^7/7*(1-2*ν)⁻¹<=2944/147*ν^7:=by
      rw [ <-div_eq_mul_inv,div_le_iff₀ (by linarith)];nlinarith [pow_pos h0 7]
    nlinarith
lemma beta_bd (ν w:ℝ) (h0:0<ν) (h1:ν<=1/23) (hw:ν<=w):
    (-Real.log (1-2*ν)- -Real.log (1-ν))/ -Real.log (1-ν)<=1+ν+3/2*ν^2+(29/12+5*w)*ν^3:=by
  obtain ⟨a1,_⟩:=L1b ν h0 h1
  obtain ⟨_,_,b3⟩:=L2b ν h0 h1
  set L1:=-Real.log (1-ν)
  set L2:=-Real.log (1-2*ν)
  have hl0:0<ν+ν^2/2+ν^3/3+ν^4/4+ν^5/5+ν^6/6:=by positivity
  have hL1:0<L1:=lt_of_lt_of_le hl0 a1
  rw [div_le_iff₀ hL1]
  have hpoly:2*ν+2*ν^2+8/3*ν^3+4*ν^4+32/5*ν^5+32/3*ν^6+2944/147*ν^7<=
      (2+ν+3/2*ν^2+29/12*ν^3+5*ν^4)*
        (ν+ν^2/2+ν^3/3+ν^4/4+ν^5/5+ν^6/6):=by
    have e:(2+ν+3/2*ν^2+29/12*ν^3+5*ν^4)*
        (ν+ν^2/2+ν^3/3+ν^4/4+ν^5/5+ν^6/6)-
        (2*ν+2*ν^2+8/3*ν^3+4*ν^4+32/5*ν^5+32/3*ν^6+2944/147*ν^7)=
        ν ^5*((600*ν^5+1010*ν^4+1428*ν^3+1971*ν^2-4646*ν+690)/720-
          2944/147*ν^2):=by ring
    have hg:0<=(600*ν^5+1010*ν^4+1428*ν^3+1971*ν^2-4646*ν+690)/720-
        2944/147*ν^2:=by nlinarith [pow_pos h0 2,pow_pos h0 3,pow_pos h0 4,pow_pos h0 5]
    nlinarith [mul_nonneg (pow_pos h0 5).le hg]
  have hw3:5*ν^4<=5*w*ν^3:=by nlinarith [pow_pos h0 3]
  nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ)<=2+ν+3/2*ν^2+29/12*ν^3+5*ν^4 by positivity),
    mul_le_mul_of_nonneg_right hw3 hL1.le,mul_le_mul_of_nonneg_right hw3 hl0.le]
lemma expu (u:ℝ) (h0:0<=u) (h1:u<=1):
    1-u+u^2/2-2/9*u^3<=Real.exp (-u)∧Real.exp (-u)<=1-u+u^2/2+2/9*u^3:=by
  have h:=Real.exp_bound (x:=-u) (by rw [abs_neg,abs_of_nonneg h0];exact h1) (n:=3) (by norm_num)
  rw [abs_neg,abs_of_nonneg h0] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have h2:=abs_le.mp h
  constructor<;>nlinarith [h2.1,h2.2]
noncomputable def qfv (θ ν w:ℝ):ℝ:=1-θ*ν/2-θ*ν^2/3+θ^2*ν^2*(1/8+w/6+w^2/18)+θ^3*ν^3/27
noncomputable def qlfv (θ ν:ℝ):ℝ:=
  1-θ*ν/2-θ*ν^2/3-23/88*θ*ν^3+θ^2*ν^2/8+θ^2*ν^3/6-θ^3*ν^3/27
noncomputable def afv (θ ν w:ℝ):ℝ:=
  1-2*θ*ν-8/3*θ*ν^2+θ^2*ν^2*(2+16*w/3+32*w^2/9)+13/6*θ^3*ν^3
noncomputable def alfv (θ ν:ℝ):ℝ:=
  1 -2*θ*ν-8/3*θ*ν^2-92/21*θ*ν^3+2*θ^2*ν^2+16/3*θ^2*ν^3-
    13/6*θ^3*ν^3
lemma rpow_exp (p m x:ℝ) (hp:0<p) (hm:0< m):p^x/m^x=Real.exp (-(x*Real.log (m/p))):=by
  have:=rpow_split p m hp hm x 0
  simp only [pow_zero,div_one,Nat.cast_zero,sub_zero,one_mul] at this
  rw [this];ring_nf
lemma a1_bd (θ ν w x:ℝ) (j:ℕ) (hν:ν=1/((j:ℝ)+2)) (hx:x=θ/ν) (h0:0<ν) (h1:ν<=1/23)
    (hw:ν<=w) (hθ0:0<θ) (hθ1:θ<=2):
    Real.exp (-θ)*qlfv θ ν<=((j:ℝ)+1)^x/((j:ℝ)+2)^x∧
    ((j:ℝ)+1)^x/((j:ℝ)+2)^x<=Real.exp (-θ)*qfv θ ν w:=by
  have hj:(0:ℝ)<=j:=Nat.cast_nonneg j
  have hlog:Real.log (((j:ℝ)+2)/((j:ℝ)+1))=-Real.log (1-ν):=by
    have h1':1-ν=((j:ℝ)+1)/((j:ℝ)+2):=by
      rw [hν];have:(j:ℝ)+2≠0:=by positivity
      field_simp;ring
    rw [h1',<-inv_div,Real.log_inv]
  obtain ⟨l1,l2⟩:=L1b ν h0 h1
  have hxl:x*-Real.log (1-ν)=θ+θ*(-Real.log (1-ν)/ν-1):=by rw [hx];field_simp;ring
  have he:((j:ℝ)+1)^x/((j:ℝ)+2)^x=Real.exp (-θ)*Real.exp (-(θ*(-Real.log (1-ν)/ν-1))):=by
    rw [rpow_exp _ _ _ (by positivity) (by positivity),hlog,hxl,<-Real.exp_add];ring_nf
  rw [he]
  set L1:=-Real.log (1-ν) with hL1
  set u:=θ*(L1/ν-1) with hu
  set ul:=θ*(ν/2+ν^2/3) with hul'
  have hul:ul<=u:=by
    rw [hu,hul'];apply mul_le_mul_of_nonneg_left _ hθ0.le
    rw [le_sub_iff_add_le,le_div_iff₀ h0];nlinarith [l1,pow_pos h0 4,pow_pos h0 5,pow_pos h0 6]
  have huh:u<=θ*(ν/2+ν^2/3+23/88*ν^3):=by
    rw [hu];apply mul_le_mul_of_nonneg_left _ hθ0.le
    rw [sub_le_iff_le_add,div_le_iff₀ h0];nlinarith [l2]
  have hul0:0<=ul:=by positivity
  have hu0:0<=u:=le_trans hul0 hul
  have hc:θ*(ν/2+ν^2/3+23/88*ν^3)<=11/20*(θ*ν):=by
    have:ν/2+ν^2/3+23/88*ν^3<=11/20*ν:=by nlinarith [pow_pos h0 2,pow_pos h0 3]
    nlinarith
  have hθν:0<θ*ν:=by positivity
  have hθν1:θ*ν<=2/23:=by nlinarith
  have hu1:u<=1:=by linarith
  obtain ⟨e1,e2⟩:=expu u hu0 hu1
  have hE:=Real.exp_pos (-θ)
  have hu3:u^3<=(11/20*(θ*ν))^3:=pow_le_pow_left₀ hu0 (le_trans huh hc) 3
  have hcub:2/9*u^3<=θ^3*ν^3/27:=by
    have e:(11/20*(θ*ν))^3=1331/8000*(θ^3*ν^3):=by ring
    have:0<=θ^3*ν^3:=by positivity
    rw [e] at hu3;linarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ hE.le
    refine le_trans ?_ e1
    have hsq:ul^2<=u^2:=pow_le_pow_left₀ hul0 hul 2
    have es:ul^2=θ^2*ν^2/4+θ^2*ν^3/3+θ^2*ν^4/9:=by rw [hul'];ring
    have h4:0<=θ^2*ν^4:=by positivity
    simp only [qlfv]
    linarith
  · apply mul_le_mul_of_nonneg_left _ hE.le
    refine le_trans e2 ?_
    have hdec:-u+u^2/2<=-ul+ul^2/2:=by
      have h2:0<=2-u-ul:=by linarith
      have key:-u+u^2/2-(-ul+ul^2/2)=-((u-ul)*(2-u-ul))/2:=by ring
      have:=mul_nonneg (sub_nonneg.2 hul) h2
      linarith
    have hsq:ul^2/2<=θ^2*ν^2*(1/8+w/6+w^2/18):=by
      have h3:(1/2+ν/3)^2<=(1/2+w/3)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e1':ul^2=θ^2*ν^2*(1/2+ν/3)^2:=by rw [hul'];ring
      have e2':θ^2*ν^2*(1/8+w/6+w^2/18)=θ^2*ν^2*(1/2+w/3)^2/2:=by ring
      rw [e1',e2']
      have:=mul_le_mul_of_nonneg_left h3 (show 0<=θ^2*ν^2 by positivity)
      linarith
    have eul:ul=θ*ν/2+θ*ν^2/3:=by rw [hul'];ring
    simp only [qfv]
    linarith
lemma a2_bd (θ ν w x:ℝ) (j:ℕ) (hν:ν=1/((j:ℝ)+2)) (hx:x=θ/ν) (h0:0<ν) (h1:ν<=1/23)
    (hw:ν<=w) (hθ0:0<θ) (hθ1:θ<=2) (hj1:1<=j):
    Real.exp (-θ)^2*alfv θ ν<=(j:ℝ)^x/((j:ℝ)+2)^x∧
    (j:ℝ)^x/((j:ℝ)+2)^x<=Real.exp (-θ)^2*afv θ ν w:=by
  have hj:(1:ℝ)<=j:=by exact_mod_cast hj1
  have hlog:Real.log (((j:ℝ)+2)/(j:ℝ))=-Real.log (1-2*ν):=by
    have h1':1-2*ν=(j:ℝ)/((j:ℝ)+2):=by
      rw [hν];have:(j:ℝ)+2≠0:=by positivity
      field_simp;ring
    rw [h1',<-inv_div,Real.log_inv]
  obtain ⟨l1,l2,_⟩:=L2b ν h0 h1
  have hxl:x*-Real.log (1-2*ν)=2*θ+θ*(-Real.log (1-2*ν)/ν-2):=by rw [hx];field_simp;ring
  have he:(j:ℝ)^x/((j:ℝ)+2)^x=
      Real.exp (-θ)^2*Real.exp (-(θ*(-Real.log (1-2*ν)/ν-2))):=by
    rw [rpow_exp _ _ _ (by positivity) (by positivity),hlog,hxl,sq,<-Real.exp_add,<-Real.exp_add];ring_nf
  rw [he]
  set L2:=-Real.log (1-2*ν) with hL2
  set u:=θ*(L2/ν-2) with hu
  set ul:=θ*(2*ν+8/3*ν^2) with hul'
  have hul:ul<=u:=by
    rw [hu,hul'];apply mul_le_mul_of_nonneg_left _ hθ0.le
    rw [le_sub_iff_add_le,le_div_iff₀ h0];nlinarith [l1]
  have huh:u<=θ*(2*ν+8/3*ν^2+92/21*ν^3):=by
    rw [hu];apply mul_le_mul_of_nonneg_left _ hθ0.le
    rw [sub_le_iff_le_add,div_le_iff₀ h0];nlinarith [l2]
  have hul0:0<=ul:=by positivity
  have hu0:0<=u:=le_trans hul0 hul
  have hc:θ*(2*ν+8/3*ν^2+92/21*ν^3)<=213/100*(θ*ν):=by
    have:2*ν+8/3*ν^2+92/21*ν^3<=213/100*ν:=by nlinarith [pow_pos h0 2,pow_pos h0 3]
    nlinarith
  have hθν:0<θ*ν:=by positivity
  have hθν1:θ*ν<=2/23:=by nlinarith
  have hu1:u<=1:=by linarith
  obtain ⟨e1,e2⟩:=expu u hu0 hu1
  have hE:0<Real.exp (-θ)^2:=by positivity
  have hu3:u^3<=(213/100*(θ*ν))^3:=pow_le_pow_left₀ hu0 (le_trans huh hc) 3
  have hcub:2/9*u^3<=13/6*θ^3*ν^3:=by
    have e:(213/100*(θ*ν))^3=9663597/1000000*(θ^3*ν^3):=by ring
    have:0<=θ^3*ν^3:=by positivity
    rw [e] at hu3;nlinarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ hE.le
    refine le_trans ?_ e1
    have hsq:ul^2<=u^2:=pow_le_pow_left₀ hul0 hul 2
    have es:ul^2=4*θ^2*ν^2+32/3*θ^2*ν^3+64/9*θ^2*ν^4:=by rw [hul'];ring
    have h4:0<=θ^2*ν^4:=by positivity
    simp only [alfv]
    linarith
  · apply mul_le_mul_of_nonneg_left _ hE.le
    refine le_trans e2 ?_
    have hdec:-u+u^2/2<=-ul+ul^2/2:=by
      have h2:0<=2-u-ul:=by linarith
      have key:-u+u^2/2-(-ul+ul^2/2)=-((u-ul)*(2-u-ul))/2:=by ring
      have:=mul_nonneg (sub_nonneg.2 hul) h2
      linarith
    have hsq:ul^2/2<=θ^2*ν^2*(2+16*w/3+32*w^2/9):=by
      have h3:(2+8/3*ν)^2<=(2+8/3*w)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e1':ul^2=θ^2*ν^2*(2+8/3*ν)^2:=by rw [hul'];ring
      have e2':θ^2*ν^2*(2+16*w/3+32*w^2/9)=θ^2*ν^2*(2+8/3*w)^2/2:=by ring
      rw [e1',e2']
      have:=mul_le_mul_of_nonneg_left h3 (show 0<=θ^2*ν^2 by positivity)
      linarith
    have eul:ul=2*θ*ν+8/3*θ*ν^2:=by rw [hul'];ring
    simp only [afv]
    linarith
end WCP107534H10b
namespace WCP107534H10b
open Finset WCP107534H8 WCM107534I
noncomputable def sumL (p:List ℤ):ℤ:=List.rec (motive:=fun _=>ℤ) 0 (fun c _ ih=>c+ih) p
lemma ev_one:∀ p:List ℤ,ev p 1=(sumL p:ℝ)
  | []=>by simp [ev,sumL]
  | c::cs=>by
    have e:sumL (c::cs)=c+sumL cs:=rfl
    rw [e];simp only [ev,ev_one cs];push_cast;ring
def sEa:ℤ:=36*(Nat.factorial 36:ℤ)*100^36
noncomputable def expOK (a:ℕ) (cL cH:ℤ):Bool:=
  decide (cL*sEa<=cDn*sumL (epoly (-1) a 100 36 (-1)))&&decide (cDn*sumL (epoly (-1) a 100 36 1)<=cH*sEa)&&
  decide (0<cL)
lemma exp_a (a:ℕ) (ha:a<=100) (cL cH:ℤ) (h:expOK a cL cH=true):
    (cL:ℝ)/cDn<=Real.exp (-((a:ℝ)/100))∧Real.exp (-((a:ℝ)/100))<=(cH:ℝ)/cDn∧(0:ℝ)<cL:=by
  simp only [expOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩,h3⟩:=h
  have hb:=exp_epoly (-1) a 100 36 (by norm_num) (Or.inr rfl) (by positivity) (by norm_num) (by exact_mod_cast ha) 1
    (by norm_num) le_rfl
  rw [ev_one,ev_one] at hb
  have e:((-1:ℤ):ℝ)*((a:ℤ):ℝ)*1/((100:ℤ):ℝ)=-((a:ℝ)/100):=by push_cast;ring
  rw [e] at hb
  have hS:((36:ℕ):ℝ)*((Nat.factorial 36:ℕ):ℝ)*((100:ℤ):ℝ)^36=(sEa:ℝ):=by
    simp only [sEa];push_cast;ring
  rw [hS] at hb
  have hSp:(0:ℝ)<sEa:=by simp only [sEa];positivity
  have hD:(0:ℝ)<cDn:=by simp only [cDn];positivity
  have h1':(cL:ℝ)*sEa<=cDn*(sumL (epoly (-1) a 100 36 (-1)):ℝ):=by exact_mod_cast h1
  have h2':(cDn:ℝ)*(sumL (epoly (-1) a 100 36 1):ℝ)<=cH*sEa:=by exact_mod_cast h2
  refine ⟨?_,?_,by exact_mod_cast h3⟩
  · refine le_trans ?_ hb.1
    rw [div_le_div_iff₀ hD hSp];linarith
  · refine le_trans hb.2 ?_
    rw [div_le_div_iff₀ hSp hD];linarith
lemma e2_Θl {R:Type} [CommRing R] (a b:ℕ) (s t:R):e2 (Θl a b) s t=(a:R)+b*s:=by
  simp [Θl,e2,eg];ring
lemma e2_Nl {R:Type} [CommRing R] (a b P:ℕ) (s t:R):e2 (Nl a b P) s t=((a:R)+b*s)*(P*t):=by
  simp [Nl,e2_mul2,e2_Θl,e2,eg];ring
lemma e2_Wl {R:Type} [CommRing R] (a b P:ℕ) (s t:R):e2 (Wl a b P) s t=P*((a:R)+b*s):=by
  simp [Wl,e2_sm2,e2_Θl]
lemma qlfv_pos (θ ν:ℝ) (h0:0<ν) (h1:ν<=1/23) (hθ0:0<θ) (hθ1:θ<=2):0<=qlfv θ ν:=by
  have hθν:θ*ν<=2/23:=by nlinarith
  have hp:0<θ*ν:=by positivity
  simp only [qlfv];nlinarith [mul_pos hp h0,mul_pos (mul_pos hp h0) h0,mul_pos (mul_pos hp hp) hp]
lemma qfv_pos (θ ν w:ℝ) (h0:0<ν) (h1:ν<=1/23) (hθ0:0<θ) (hθ1:θ<=2) (hw:0<=w):0<=qfv θ ν w:=by
  have hθν:θ*ν<=2/23:=by nlinarith
  have hp:0<θ*ν:=by positivity
  simp only [qfv];nlinarith [mul_pos hp h0,sq_nonneg (θ*ν),mul_nonneg (sq_nonneg (θ*ν)) hw]
lemma alfv_pos (θ ν:ℝ) (h0:0<ν) (h1:ν<=1/23) (hθ0:0<θ) (hθ1:θ<=2):0<=alfv θ ν:=by
  have hθν:θ*ν<=2/23:=by nlinarith
  have hp:0<θ*ν:=by positivity
  simp only [alfv];nlinarith [mul_pos hp h0,mul_pos (mul_pos hp h0) h0,mul_pos (mul_pos hp hp) hp]
lemma afv_pos (θ ν w:ℝ) (h0:0<ν) (h1:ν<=1/23) (hθ0:0<θ) (hθ1:θ<=2) (hw:0<=w):0<=afv θ ν w:=by
  have hθν:θ*ν<=2/23:=by nlinarith
  have hp:0<θ*ν:=by positivity
  simp only [afv];nlinarith [mul_pos hp h0,sq_nonneg (θ*ν),mul_nonneg (sq_nonneg (θ*ν)) hw]
lemma prod_lo (A B lA lB:ℝ) (hA:lA<=A) (hB:lB<=B) (hlA:0<lA) (hB0:0<B):lA*lB<=A*B:=by
  rcases le_or_gt lB 0 with h | h
  ·nlinarith [mul_pos (lt_of_lt_of_le hlA hA) hB0]
  ·nlinarith [mul_le_mul hA hB h.le (le_trans hlA.le hA)]
lemma prod_hi (A B uA uB:ℝ) (hA:A<=uA) (hB:B<=uB) (hA0:0<A) (hB0:0<B):A*B<=uA*uB:=
  mul_le_mul hA hB hB0.le (le_trans hA0.le hA)
lemma qw_bd (θ ν x:ℝ) (j:ℕ) (hν:ν=1/((j:ℝ)+2)) (hxθ:x=θ/ν) (hν0:0<ν) (hν1:ν<=1/23)
    (hθ0:0<θ):
    252*400000^3*(θ+ν)*(1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ))))<=
      21*400000^3*(6*(θ+ν)+12*(1-2*ν)+θ*(θ+ν)*(1+46/21*ν)):=by
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have h12:0<1-2*ν:=by linarith
  have hθν:0<θ+ν:=by positivity
  have hνne:ν≠0:=hν0.ne'
  have h12ne:1-2*ν≠0:=h12.ne'
  have hθνne:θ+ν≠0:=hθν.ne'
  have hjν:(j:ℝ)=(1-2*ν)/ν:=by rw [hν];field_simp;ring
  have hx1:x+1=(θ+ν)/ν:=by rw [hxθ];field_simp
  have key:1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ)))=
      (6*(θ+ν)+12*(1-2*ν)+θ*(θ+ν)/(1-2*ν))/(12*(θ+ν)):=by
    rw [hx1,hjν,hxθ];field_simp;ring
  rw [key]
  have hdiv:θ*(θ+ν)/(1-2*ν)<=θ*(θ+ν)*(1+46/21*ν):=by
    rw [div_le_iff₀ h12]
    have hA:0<θ*(θ+ν):=mul_pos hθ0 hθν
    have hB:0<=4*ν*(1-23*ν)/21:=by
      apply div_nonneg _ (by norm_num);apply mul_nonneg (by linarith);linarith
    have:=mul_nonneg hA.le hB
    nlinarith [this]
  have e3:(252:ℝ)*400000^3*(θ+ν)*((6*(θ+ν)+12*(1-2*ν)+θ*(θ+ν)/(1-2*ν))/
      (12*(θ+ν)))=21*400000^3*(6*(θ+ν)+12*(1-2*ν)+θ*(θ+ν)/(1-2*ν)):=by
    field_simp;ring
  rw [e3];nlinarith [hdiv]
lemma ktrick (Ft F0 Tl Θ2 Pt t:ℝ) (hF:Ft=F0+t*Tl) (hC:0<=100*Pt*F0+Θ2*Tl) (hR:0<=-F0)
    (hΘ:Θ2<=100*Pt*t) (ht:0<=t) (hΘ0:0<Θ2):0<=Ft:=by
  have h1:0<=Θ2*Ft:=by
    rw [hF];nlinarith [mul_nonneg ht hC,mul_nonneg hR (sub_nonneg.2 hΘ)]
  exact nonneg_of_mul_nonneg_right (by linarith [mul_comm Θ2 Ft]) hΘ0
set_option maxHeartbeats 4000000 in
theorem cell_econd (a b P n n2:ℕ) (cL cH:ℤ) (B M R B2 M2 R2 m:ℕ)
    (hok:okCell a b P n n2 cL cH B M R B2 M2 R2 m=true) (hex:expOK a cL cH=true)
    (hb0:0<b) (hb2:2*b<=100) (ha:a<=100) (hn:0<n) (hn2:0<n2)
    (x:ℝ) (j:ℕ) (hj:21<=j) (hx10:10<=x) (hθ3:(x/((j:ℝ)+2))^3<=40/((j:ℝ)+2))
    (hθa:(a:ℝ)/100<=x/((j:ℝ)+2)) (hθb:x/((j:ℝ)+2)<=((a:ℝ)+b)/100)
    (hpP:40/x<=(P:ℝ)/100):Econd x j:=by
  have hj0:(21:ℝ)<=j:=by exact_mod_cast hj
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hNne:(j:ℝ)+2≠0:=hN.ne'
  have hN1:(j:ℝ)+1≠0:=by positivity
  have hjne:(j:ℝ)≠0:=by positivity
  have hx0:0<x:=by linarith
  have hxne:x≠0:=hx0.ne'
  obtain ⟨ν,hν⟩:∃ ν:ℝ,ν=1/((j:ℝ)+2):=⟨_,rfl⟩
  obtain ⟨θ,hθ⟩:∃ θ:ℝ,θ=x/((j:ℝ)+2):=⟨_,rfl⟩
  obtain ⟨p,hp⟩:∃ p:ℝ,p=40/x:=⟨_,rfl⟩
  rw [ <-hθ] at hθ3 hθa hθb
  rw [ <-hp] at hpP
  have hν0:0<ν:=by rw [hν];positivity
  have hν1:ν<=1/23:=by rw [hν];apply one_div_le_one_div_of_le (by norm_num);linarith
  have hθ0:0<θ:=by rw [hθ];positivity
  have hθ1:θ<=2:=by
    have h1:(a:ℝ)<=100:=by exact_mod_cast ha
    have h2:2*(b:ℝ)<=100:=by exact_mod_cast hb2
    rw [le_div_iff₀ (by norm_num)] at hθb;linarith
  have hxθ:x=θ/ν:=by rw [hθ,hν];field_simp
  have hθp:θ*p=40*ν:=by rw [hθ,hp,hν];field_simp
  have hp0:0<p:=by rw [hp];positivity
  have hθ2:θ^2<=p:=by
    have h1:θ^3<=40*ν:=by rw [hν];calc θ^3<=40/((j:ℝ)+2):=hθ3
      _=40*(1/((j:ℝ)+2)):=by ring
    rw [ <-hθp] at h1
    nlinarith [pow_pos hθ0 2]
  have hP0:(0:ℝ)<P:=by
    have:(0:ℝ)<(P:ℝ)/100:=lt_of_lt_of_le hp0 hpP
    linarith
  have hPne:(P:ℝ)≠0:=hP0.ne'
  have hb0':(0:ℝ)<b:=by exact_mod_cast hb0
  have hbne:(b:ℝ)≠0:=hb0'.ne'
  have h100P:100*p<=P:=by linarith
  obtain ⟨s,hs⟩:∃ s:ℝ,s=(100*θ-a)/b:=⟨_,rfl⟩
  obtain ⟨t,ht⟩:∃ t:ℝ,t=100*p/P:=⟨_,rfl⟩
  have hs0:0<=s:=by rw [hs];apply div_nonneg _ hb0'.le;rw [div_le_iff₀ (by norm_num)] at hθa;linarith
  have hs1:s<=1:=by rw [hs,div_le_one hb0'];rw [le_div_iff₀ (by norm_num)] at hθb;linarith
  have ht0:0<=t:=by rw [ht];positivity
  have ht1:t<=1:=by rw [ht,div_le_one hP0];exact h100P
  have hΘ:(a:ℝ)+b*s=100*θ:=by rw [hs];field_simp;ring
  have hPt:(P:ℝ)*t=100*p:=by rw [ht];field_simp
  have hcc:((cc:ℤ):ℝ)=400000:=by simp [cc]
  have hNv:((a:ℝ)+b*s)*(P*t)=(cc:ℝ)*ν:=by
    rw [hΘ,hPt,hcc];linarith [hθp]
  obtain ⟨w,hw⟩:∃ w:ℝ,w=P*θ/4000:=⟨_,rfl⟩
  have hWv:(P:ℝ)*((a:ℝ)+b*s)=(cc:ℝ)*w:=by rw [hΘ,hcc,hw];ring
  have hwν:ν<=w:=by
    have:ν=θ*p/40:=by linarith [hθp]
    rw [this,hw,div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h100P hθ0.le]
  have hw0:0<=w:=le_trans hν0.le hwν
  have hθt:(100*θ)^2<=100*P*t:=by nlinarith [hPt]
  have hj1:(1:ℝ)<=j:=by linarith
  obtain ⟨cC,cR,cP2,cQL,cAL⟩:=cell_cert a b P n n2 cL cH B M R B2 M2 R2 m hok s t hs0 hs1 ht0 ht1
  have hcD:(0:ℝ)<(cDn:ℤ):=by simp only [cDn];norm_num
  have hsE:(0:ℝ)<(sE n:ℤ):=by
    simp only [sE];push_cast
    exact mul_pos (mul_pos (by exact_mod_cast hn) (by exact_mod_cast Nat.factorial_pos n)) (pow_pos (by norm_num) n)
  have hsE2:(0:ℝ)<(sE n2:ℤ):=by
    simp only [sE];push_cast
    exact mul_pos (mul_pos (by exact_mod_cast hn2) (by exact_mod_cast Nat.factorial_pos n2)) (pow_pos (by norm_num) n2)
  have hdqc:(0:ℝ)<(dqc:ℤ):=by simp only [dqc];norm_num
  have hdac:(0:ℝ)<(dac:ℤ):=by simp only [dac];norm_num
  have edQ:((dQf n n2:ℤ):ℝ)=(cDn:ℝ)^2*(sE n:ℝ)*(sE n2:ℝ)*(dqc:ℝ)*(dac:ℝ):=by
    simp only [dQf];push_cast;ring
  have hdQ0:(0:ℝ)<(dQf n n2:ℤ):=by
    rw [edQ];exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hcD 2) hsE) hsE2) hdqc) hdac
  have hdB0:(0:ℝ)<(dBc:ℤ):=by simp only [dBc,cc];norm_num
  have hcDne:=hcD.ne'
  have hsEne:=hsE.ne'
  have hsE2ne:=hsE2.ne'
  have hdqcne:=hdqc.ne'
  have hdacne:=hdac.ne'
  have eqlf:e2 (qlfl (Θl a b) (Nl a b P)) s t=(dqc:ℝ)*qlfv θ ν:=by
    simp only [qlfl,e2_tm2,e2_Θl,e2_Nl];rw [hNv,hΘ,hcc];simp only [qlfv,dqc];push_cast;ring
  have eqf:e2 (qfl (Θl a b) (Nl a b P) (Wl a b P)) s t=(dqc:ℝ)*qfv θ ν w:=by
    simp only [qfl,e2_tm1,e2_Θl,e2_Nl,e2_Wl];rw [hNv,hWv,hΘ,hcc];simp only [qfv,dqc];push_cast;ring
  have ealf:e2 (alfl (Θl a b) (Nl a b P)) s t=(dac:ℝ)*alfv θ ν:=by
    simp only [alfl,e2_tm2,e2_Θl,e2_Nl];rw [hNv,hΘ,hcc];simp only [alfv,dac];push_cast;ring
  have eaf:e2 (afl (Θl a b) (Nl a b P) (Wl a b P)) s t=(dac:ℝ)*afv θ ν w:=by
    simp only [afl,e2_tm1,e2_Θl,e2_Nl,e2_Wl];rw [hNv,hWv,hΘ,hcc];simp only [afv,dac];push_cast;ring
  have p0:gP (pcs a b P n n2 cL cH) 0=BLl (Nl a b P) (Wl a b P):=rfl
  have p1:gP (pcs a b P n n2 cL cH) 1=
      sm2 (cL*cDn*sE n2*dac) (mS (epoly (-1) b 100 n (-1)) (qlfl (Θl a b) (Nl a b P))):=rfl
  have p2:gP (pcs a b P n n2 cL cH) 2=
      sm2 (cH*cDn*sE n2*dac) (mS (epoly (-1) b 100 n 1) (qfl (Θl a b) (Nl a b P) (Wl a b P))):=rfl
  have p3:gP (pcs a b P n n2 cL cH) 3=
      sm2 (cL^2*sE n*dqc) (mS (epoly (-1) (2*b) 100 n2 (-1)) (alfl (Θl a b) (Nl a b P))):=rfl
  have p4:gP (pcs a b P n n2 cL cH) 4=
      sm2 (cH^2*sE n*dqc) (mS (epoly (-1) (2*b) 100 n2 1) (afl (Θl a b) (Nl a b P) (Wl a b P))):=rfl
  have p5:gP (pcs a b P n n2 cL cH) 5=El (Θl a b) (Nl a b P):=rfl
  have p6:gP (pcs a b P n n2 cL cH) 6=Ql (Θl a b) (Nl a b P):=rfl
  have eG0:e2 (gP (pcs a b P n n2 cL cH) 0) s t=(dBc:ℝ)*(1+ν+3/2*ν^2+(29/12+5*w)*ν^3):=by
    rw [p0];simp only [BLl,e2_add2,e2_sm2,e2_mul2,e2_one,e2_Nl,e2_Wl]
    rw [hNv,hWv];simp only [dBc];push_cast;rw [hcc];ring
  have eG1:e2 (gP (pcs a b P n n2 cL cH) 1) s t=
      ((cL*cDn*sE n2*dac:ℤ):ℝ)*(eg (epoly (-1) b 100 n (-1)) s*((dqc:ℝ)*qlfv θ ν)):=by
    rw [p1,e2_sm2,e2_mS,eqlf]
  have eG2:e2 (gP (pcs a b P n n2 cL cH) 2) s t=
      ((cH*cDn*sE n2*dac:ℤ):ℝ)*(eg (epoly (-1) b 100 n 1) s*((dqc:ℝ)*qfv θ ν w)):=by
    rw [p2,e2_sm2,e2_mS,eqf]
  have eG3:e2 (gP (pcs a b P n n2 cL cH) 3) s t=
      ((cL^2*sE n*dqc:ℤ):ℝ)*(eg (epoly (-1) (2*b) 100 n2 (-1)) s*((dac:ℝ)*alfv θ ν)):=by
    rw [p3,e2_sm2,e2_mS,ealf]
  have eG4:e2 (gP (pcs a b P n n2 cL cH) 4) s t=
      ((cH^2*sE n*dqc:ℤ):ℝ)*(eg (epoly (-1) (2*b) 100 n2 1) s*((dac:ℝ)*afv θ ν w)):=by
    rw [p4,e2_sm2,e2_mS,eaf]
  have eG5:e2 (gP (pcs a b P n n2 cL cH) 5) s t=252*400000^3*(θ+ν):=by
    rw [p5];simp only [El,e2_sm2,e2_add2,e2_Θl,e2_Nl]
    rw [hNv,hΘ];push_cast;rw [hcc];ring
  have eG6:e2 (gP (pcs a b P n n2 cL cH) 6) s t=
      21*400000^3*(6*(θ+ν)+12*(1-2*ν)+θ*(θ+ν)*(1+46/21*ν)):=by
    rw [p6];simp only [Ql,e2_sm2,e2_add2,e2_mul2,e2_one,e2_Θl,e2_Nl]
    rw [hNv,hΘ];push_cast;rw [hcc];ring
  obtain ⟨xa1,xa2,xa3⟩:=exp_a a ha cL cH hex
  have hb100:((b:ℤ))<=100:=by omega
  have hEe:=exp_epoly (-1) b 100 n hn (Or.inr rfl) (by positivity) (by norm_num) hb100 s hs0 hs1
  have hEe2:=exp_epoly (-1) (2*b) 100 n2 hn2 (Or.inr rfl) (by positivity) (by norm_num) (by omega) s hs0 hs1
  rw [ <-eg_ev,<-eg_ev] at hEe hEe2
  have hsE':((n:ℝ)*(n.factorial:ℝ)*((100:ℤ):ℝ)^n)=(sE n:ℝ):=by simp [sE]
  have hsE2':((n2:ℝ)*(n2.factorial:ℝ)*((100:ℤ):ℝ)^n2)=(sE n2:ℝ):=by simp [sE]
  rw [hsE'] at hEe;rw [hsE2'] at hEe2
  have hc1:((-1:ℤ):ℝ)*((b:ℤ):ℝ)*s/((100:ℤ):ℝ)=-((b:ℝ)*s/100):=by
    simp only [Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_ofNat];ring
  have hc2:((-1:ℤ):ℝ)*((2*(b:ℤ):ℤ):ℝ)*s/((100:ℤ):ℝ)=-(2*((b:ℝ)*s/100)):=by
    simp only [Int.cast_neg,Int.cast_one,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat];ring
  have hsplit:Real.exp (-θ)=Real.exp (-((a:ℝ)/100))*
      Real.exp (((-1:ℤ):ℝ)*((b:ℤ):ℝ)*s/((100:ℤ):ℝ)):=by
    rw [hc1,<-Real.exp_add];congr 1;linarith [hΘ]
  have hsplit2:Real.exp (-θ)^2=Real.exp (-((a:ℝ)/100))^2*
      Real.exp (((-1:ℤ):ℝ)*((2*(b:ℤ):ℤ):ℝ)*s/((100:ℤ):ℝ)):=by
    rw [hc2,<-Real.exp_nat_mul,<-Real.exp_nat_mul,<-Real.exp_add];congr 1;push_cast;linarith [hΘ]
  have hexp_lo:(cL:ℝ)/cDn*(eg (epoly (-1) b 100 n (-1)) s/(sE n:ℝ))<=Real.exp (-θ):=by
    rw [hsplit];exact prod_lo _ _ _ _ xa1 hEe.1 (div_pos xa3 hcD) (Real.exp_pos _)
  have hexp_hi:Real.exp (-θ)<=(cH:ℝ)/cDn*(eg (epoly (-1) b 100 n 1) s/(sE n:ℝ)):=by
    rw [hsplit];exact prod_hi _ _ _ _ xa2 hEe.2 (Real.exp_pos _) (Real.exp_pos _)
  have hexp2_lo:((cL:ℝ)/cDn)^2*(eg (epoly (-1) (2*b) 100 n2 (-1)) s/(sE n2:ℝ))<=Real.exp (-θ)^2:=by
    rw [hsplit2]
    exact prod_lo _ _ _ _ (pow_le_pow_left₀ (div_pos xa3 hcD).le xa1 2) hEe2.1 (pow_pos (div_pos xa3 hcD) 2)
      (Real.exp_pos _)
  have hexp2_hi:Real.exp (-θ)^2<=((cH:ℝ)/cDn)^2*(eg (epoly (-1) (2*b) 100 n2 1) s/(sE n2:ℝ)):=by
    rw [hsplit2]
    exact prod_hi _ _ _ _ (pow_le_pow_left₀ (Real.exp_pos _).le xa2 2) hEe2.2 (by positivity) (Real.exp_pos _)
  have vql:e2 (gP (pcs a b P n n2 cL cH) 1) s t/((dQf n n2:ℤ):ℝ)=
      (cL:ℝ)/cDn*(eg (epoly (-1) b 100 n (-1)) s/(sE n:ℝ))*qlfv θ ν:=by
    rw [eG1,edQ];push_cast;field_simp
  have vqh:e2 (gP (pcs a b P n n2 cL cH) 2) s t/((dQf n n2:ℤ):ℝ)=
      (cH:ℝ)/cDn*(eg (epoly (-1) b 100 n 1) s/(sE n:ℝ))*qfv θ ν w:=by
    rw [eG2,edQ];push_cast;field_simp
  have val:e2 (gP (pcs a b P n n2 cL cH) 3) s t/((dQf n n2:ℤ):ℝ)=
      ((cL:ℝ)/cDn)^2*(eg (epoly (-1) (2*b) 100 n2 (-1)) s/(sE n2:ℝ))*alfv θ ν:=by
    rw [eG3,edQ];push_cast;field_simp
  have vah:e2 (gP (pcs a b P n n2 cL cH) 4) s t/((dQf n n2:ℤ):ℝ)=
      ((cH:ℝ)/cDn)^2*(eg (epoly (-1) (2*b) 100 n2 1) s/(sE n2:ℝ))*afv θ ν w:=by
    rw [eG4,edQ];push_cast;field_simp
  obtain ⟨a1l,a1h⟩:=a1_bd θ ν w x j hν hxθ hν0 hν1 hwν hθ0 hθ1
  obtain ⟨a2l,a2h⟩:=a2_bd θ ν w x j hν hxθ hν0 hν1 hwν hθ0 hθ1 (by omega)
  have q0:=qlfv_pos θ ν hν0 hν1 hθ0 hθ1
  have q1:=qfv_pos θ ν w hν0 hν1 hθ0 hθ1 hw0
  have q2:=alfv_pos θ ν hν0 hν1 hθ0 hθ1
  have q3:=afv_pos θ ν w hν0 hν1 hθ0 hθ1 hw0
  have hql:e2 (gP (pcs a b P n n2 cL cH) 1) s t/((dQf n n2:ℤ):ℝ)<=((j:ℝ)+1)^x/((j:ℝ)+2)^x:=by
    rw [vql];exact le_trans (mul_le_mul_of_nonneg_right hexp_lo q0) a1l
  have hqh:((j:ℝ)+1)^x/((j:ℝ)+2)^x<=e2 (gP (pcs a b P n n2 cL cH) 2) s t/((dQf n n2:ℤ):ℝ):=by
    rw [vqh];exact le_trans a1h (mul_le_mul_of_nonneg_right hexp_hi q1)
  have hal:e2 (gP (pcs a b P n n2 cL cH) 3) s t/((dQf n n2:ℤ):ℝ)<=(j:ℝ)^x/((j:ℝ)+2)^x:=by
    rw [val];exact le_trans (mul_le_mul_of_nonneg_right hexp2_lo q2) a2l
  have hah:(j:ℝ)^x/((j:ℝ)+2)^x<=e2 (gP (pcs a b P n n2 cL cH) 4) s t/((dQf n n2:ℤ):ℝ):=by
    rw [vah];exact le_trans a2h (mul_le_mul_of_nonneg_right hexp2_hi q3)
  have hql0:0<e2 (gP (pcs a b P n n2 cL cH) 1) s t/((dQf n n2:ℤ):ℝ):=div_pos cQL hdQ0
  have hal0:0<=e2 (gP (pcs a b P n n2 cL cH) 3) s t/((dQf n n2:ℤ):ℝ):=div_nonneg cAL hdQ0.le
  have hβ:Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=
      e2 (gP (pcs a b P n n2 cL cH) 0) s t/(dBc:ℝ):=by
    rw [eG0,mul_div_cancel_left₀ _ hdB0.ne']
    have e1v:1-ν=((j:ℝ)+1)/((j:ℝ)+2):=by rw [hν];field_simp;ring
    have e2v:1-2*ν=(j:ℝ)/((j:ℝ)+2):=by rw [hν];field_simp;ring
    have l1:Real.log (((j:ℝ)+2)/((j:ℝ)+1))=-Real.log (1-ν):=by
      rw [e1v,<-inv_div,Real.log_inv]
    have l2:Real.log (((j:ℝ)+1)/j)=-Real.log (1-2*ν)- -Real.log (1-ν):=by
      have e1:((j:ℝ)+1)/j=(((j:ℝ)+2)/j)/(((j:ℝ)+2)/((j:ℝ)+1)):=by field_simp
      rw [e1,Real.log_div (by positivity) (by positivity),l1,e2v,<-inv_div,Real.log_inv]
    rw [l1,l2];exact beta_bd ν w hν0 hν1 hwν
  have hE0:0<e2 (gP (pcs a b P n n2 cL cH) 5) s t:=by
    rw [eG5];exact mul_pos (by norm_num) (add_pos hθ0 hν0)
  have hQW:e2 (gP (pcs a b P n n2 cL cH) 5) s t*(1+((j:ℝ)/(x+1)-1/2+x/(12*(j:ℝ))))<=
      e2 (gP (pcs a b P n n2 cL cH) 6) s t:=by
    rw [eG5,eG6];exact qw_bd θ ν x j hν hxθ hν0 hν1 hθ0
  have eP1:=e2_certL (dQf n n2) dBc (gP (pcs a b P n n2 cL cH) 0) (gP (pcs a b P n n2 cL cH) 1)
    (gP (pcs a b P n n2 cL cH) 2) (gP (pcs a b P n n2 cL cH) 3) (gP (pcs a b P n n2 cL cH) 4)
    (gP (pcs a b P n n2 cL cH) 5) (gP (pcs a b P n n2 cL cH) 6) s t
  have eRe:=certG_real (dQf n n2) dBc hdQ0.ne' hdB0.ne' (e2 (gP (pcs a b P n n2 cL cH) 0) s t)
    (e2 (gP (pcs a b P n n2 cL cH) 1) s t) (e2 (gP (pcs a b P n n2 cL cH) 2) s t) (e2 (gP (pcs a b P n n2 cL cH) 3) s t)
    (e2 (gP (pcs a b P n n2 cL cH) 4) s t) (e2 (gP (pcs a b P n n2 cL cH) 5) s t) (e2 (gP (pcs a b P n n2 cL cH) 6) s t)
  have hP1e:e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s t=_:=eP1.1.trans eRe.1
  have hP2e:e2 (P2G (pcs a b P n n2 cL cH) (dQf n n2)) s t=_:=eP1.2.trans eRe.2
  have hT2:e2 (mul2 (Θl a b) (Θl a b)) s t=(100*θ)^2:=by rw [e2_mul2,e2_Θl,hΘ];ring
  have hCp:e2 (CpG (pcs a b P n n2 cL cH) (dQf n n2) P (mul2 (Θl a b) (Θl a b))) s t=
      (100*P:ℝ)*e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s 0+
        (100*θ)^2*e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)).tail s t:=by
    rw [CpG,e2_add2,e2_sm2,e2_mul2,hT2,e2_t0];simp [e2]
  have hF:e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s t=e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s 0+
      t*e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)).tail s t:=by
    rw [e2_head_tail,e2_t0]
  rw [hCp] at cC
  have hFpos:0<=e2 (P1G (pcs a b P n n2 cL cH) (dQf n n2)) s t:=
    ktrick _ _ _ _ _ _ hF cC cR hθt ht0 (pow_pos (mul_pos (by norm_num) hθ0) 2)
  have hK:(0:ℝ)<(dBc:ℝ)^4*((dQf n n2:ℤ):ℝ)^4:=mul_pos (pow_pos hdB0 4) (pow_pos hdQ0 4)
  have hK2:(0:ℝ)<(dBc:ℝ)^2*((dQf n n2:ℤ):ℝ)^2:=mul_pos (pow_pos hdB0 2) (pow_pos hdQ0 2)
  rw [hP1e] at hFpos
  rw [hP2e] at cP2
  exact econd_cert x j (by omega) (by linarith) _ _ _ _ _ hβ hql0 hql hqh hal0 hal hah _ _ hE0 hQW
    ((mul_nonneg_iff_of_pos_left hK).mp hFpos) ((mul_pos_iff_of_pos_left hK2).mp cP2)
end WCP107534H10b
namespace WCP107534H10b
open WCP107534H8 WCM107534I
set_option maxRecDepth 100000 in
theorem kc0:okCell 0 15 400 7 9 340282366920938463463374607431768211456 340282366920938463463374607431768211456 2936 91 33 1461 45 17 6=true:=by decide+kernel
theorem kx0:expOK 0 340282366920938463463374607431768211456 340282366920938463463374607431768211456=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc1:okCell 15 5 400 7 9 292883747445649973630230705657693181152 292883747445649973630230705657693181153 2934 91 33 1460 45 17 0=true:=by decide+kernel
theorem kx1:expOK 15 292883747445649973630230705657693181152 292883747445649973630230705657693181153=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc2:okCell 20 10 400 7 9 278599638528338091103131441305499556619 278599638528338091103131441305499556620 2935 91 33 1460 45 17 0=true:=by decide+kernel
theorem kx2:expOK 20 278599638528338091103131441305499556619 278599638528338091103131441305499556620=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc3:okCell 30 15 400 7 9 252087377591733082269999339811587231192 252087377591733082269999339811587231193 2936 91 33 1460 45 17 0=true:=by decide+kernel
theorem kx3:expOK 30 252087377591733082269999339811587231192 252087377591733082269999339811587231193=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc4:okCell 45 15 387 7 9 216973616649280043522112143653288948889 216973616649280043522112143653288948890 2936 91 33 1460 45 17 0=true:=by decide+kernel
theorem kx4:expOK 45 216973616649280043522112143653288948889 216973616649280043522112143653288948890=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc5:okCell 60 30 290 7 9 186750922523828057836605002064978305977 186750922523828057836605002064978305978 2937 91 33 1461 45 17 0=true:=by decide+kernel
theorem kx5:expOK 60 186750922523828057836605002064978305977 186750922523828057836605002064978305978=true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem kc6:okCell 90 31 194 7 9 138348486134771649781534906192425685513 138348486134771649781534906192425685514 2936 91 33 1461 45 17 0=true:=by decide+kernel
theorem kx6:expOK 90 138348486134771649781534906192425685513 138348486134771649781534906192425685514=true:=by decide+kernel
theorem region_b (x:ℝ) (j:ℕ) (hj:21<=j) (hX:10<=x)
    (hθ:(x/((j:ℝ)+2))^3<=40/((j:ℝ)+2)):Econd x j:=by
  have hN:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hj0:(21:ℝ)<=j:=by exact_mod_cast hj
  have hx0:0<x:=by linarith
  have hθ0:0<x/((j:ℝ)+2):=by positivity
  have h23:40/((j:ℝ)+2)<=40/23:=by
    rw [div_le_div_iff₀ hN (by norm_num)];linarith
  have hθ1:x/((j:ℝ)+2)<=121/100:=by
    by_contra hc;push_neg at hc
    have:(121/100:ℝ)^3<(x/((j:ℝ)+2))^3:=pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    norm_num at this;linarith
  have hpx:40/x*(x/((j:ℝ)+2))<=40/23:=by
    have e:40/x*(x/((j:ℝ)+2))=40/((j:ℝ)+2):=by field_simp
    rw [e];exact h23
  have hp0:0<40/x:=by positivity
  have hp4:40/x<=((400:ℕ):ℝ)/100:=by
    rw [div_le_iff₀ hx0];push_cast;linarith
  rcases le_or_gt (x/((j:ℝ)+2)) (15/100) with h0 | h0
  ·exact cell_econd 0 15 400 7 9 340282366920938463463374607431768211456 340282366920938463463374607431768211456 2936 91 33 1461 45 17 6 kc0 kx0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (le_trans (by norm_num) hθ0.le) (by push_cast;linarith) hp4
  rcases le_or_gt (x/((j:ℝ)+2)) (20/100) with h1 | h1
  ·exact cell_econd 15 5 400 7 9 292883747445649973630230705657693181152 292883747445649973630230705657693181153 2934 91 33 1460 45 17 0 kc1 kx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) hp4
  rcases le_or_gt (x/((j:ℝ)+2)) (30/100) with h2 | h2
  ·exact cell_econd 20 10 400 7 9 278599638528338091103131441305499556619 278599638528338091103131441305499556620 2935 91 33 1460 45 17 0 kc2 kx2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) hp4
  rcases le_or_gt (x/((j:ℝ)+2)) (45/100) with h3 | h3
  ·exact cell_econd 30 15 400 7 9 252087377591733082269999339811587231192 252087377591733082269999339811587231193 2936 91 33 1460 45 17 0 kc3 kx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) hp4
  rcases le_or_gt (x/((j:ℝ)+2)) (60/100) with h4 | h4
  ·exact cell_econd 45 15 387 7 9 216973616649280043522112143653288948889 216973616649280043522112143653288948890 2936 91 33 1460 45 17 0 kc4 kx4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) (by push_cast;nlinarith [mul_le_mul_of_nonneg_left (show ((45:ℝ)/100)<=x/((j:ℝ)+2) by linarith) hp0.le])
  rcases le_or_gt (x/((j:ℝ)+2)) (90/100) with h5 | h5
  ·exact cell_econd 60 30 290 7 9 186750922523828057836605002064978305977 186750922523828057836605002064978305978 2937 91 33 1461 45 17 0 kc5 kx5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) (by push_cast;nlinarith [mul_le_mul_of_nonneg_left (show ((60:ℝ)/100)<=x/((j:ℝ)+2) by linarith) hp0.le])
  exact cell_econd 90 31 194 7 9 138348486134771649781534906192425685513 138348486134771649781534906192425685514 2936 91 33 1461 45 17 0 kc6 kx6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x j hj hX hθ (by push_cast;linarith) (by push_cast;linarith) (by push_cast;nlinarith [mul_le_mul_of_nonneg_left (show ((90:ℝ)/100)<=x/((j:ℝ)+2) by linarith) hp0.le])
end WCP107534H10b
namespace WCP107534Fill
theorem slot_es_Bb (x:ℝ) (j:ℕ) (hj:21<=j) (hx3:3<=x) (hxN:x<3*((j:ℝ)+2))
    (hθ:(x/((j:ℝ)+2))^3<=40/((j:ℝ)+2)) (hX:10<=x):WCM107534I.Econd x j:=
  WCP107534H10b.region_b x j hj hX hθ
end WCP107534Fill
namespace WCP107534UG
open Finset WCM107534I
lemma log_step (k:ℕ) (u:ℝ) (hu0:0<=u) (hk:((k:ℝ)+1)*u<1):
    Real.log (1-((k:ℝ)+1)*u)-Real.log (1-(k:ℝ)*u)<=
      Real.log (1-u)-(k:ℝ)*u^2-(k:ℝ)*((k:ℝ)+1)*u^3:=by
  have hk0:(0:ℝ)<=k:=Nat.cast_nonneg k
  have hu1:u<1:=by nlinarith
  have ha:0<1-(k:ℝ)*u:=by nlinarith
  have hb:0<1-((k:ℝ)+1)*u:=by linarith
  have hc:0<1-u:=by linarith
  have hac:0<(1-(k:ℝ)*u)*(1-u):=by positivity
  have hz:0<(1-((k:ℝ)+1)*u)/((1-(k:ℝ)*u)*(1-u)):=by positivity
  have hlog:Real.log ((1-((k:ℝ)+1)*u)/((1-(k:ℝ)*u)*(1-u)))=
      Real.log (1-((k:ℝ)+1)*u)-Real.log (1-(k:ℝ)*u)-Real.log (1-u):=by
    rw [Real.log_div hb.ne' hac.ne',Real.log_mul ha.ne' hc.ne'];ring
  have h1:=Real.log_le_sub_one_of_pos hz
  rw [hlog] at h1
  have hz1:(1-((k:ℝ)+1)*u)/((1-(k:ℝ)*u)*(1-u))-1<=
      -((k:ℝ)*u^2)-(k:ℝ)*((k:ℝ)+1)*u^3:=by
    rw [div_sub_one hac.ne',div_le_iff₀ hac]
    have hp:0<=(k:ℝ)*u^2*(u^2*((k:ℝ)^2+k+1-(k:ℝ)*((k:ℝ)+1)*u)):=by
      apply mul_nonneg (by positivity)
      apply mul_nonneg (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hu1.le (by positivity:(0:ℝ)<=(k:ℝ)*((k:ℝ)+1))]
    have e:(-((k:ℝ)*u^2)-(k:ℝ)*((k:ℝ)+1)*u^3)*((1-(k:ℝ)*u)*(1-u))
        -((1-((k:ℝ)+1)*u)-(1-(k:ℝ)*u)*(1-u))=
        (k:ℝ)*u^2*(u^2*((k:ℝ)^2+k+1-(k:ℝ)*((k:ℝ)+1)*u)):=by ring
    linarith
  linarith
lemma log_tail (u:ℝ) (hu0:0<=u):∀ k:ℕ,(k:ℝ)*u<1->
    Real.log (1-(k:ℝ)*u)<=(k:ℝ)*Real.log (1-u)
      -((k:ℝ)^2-k)*u^2/2-((k:ℝ)^3-k)*u^3/3:=by
  intro k
  induction k with
  | zero=>intro _;simp
  | succ k ih=>
    intro hk
    push_cast at hk ⊢
    have hk0:(0:ℝ)<=k:=Nat.cast_nonneg k
    have hk':(k:ℝ)*u<1:=by nlinarith
    have h1:=ih hk'
    have h2:=log_step k u hu0 hk
    linarith
lemma term_le (x u:ℝ) (hx:0<=x) (hu0:0<=u) (K:ℕ) (hK1:1<=K) (hK:(K:ℝ)*u<1):
    (1-(K:ℝ)*u)^x<=((1-u)^x)^K*
      Real.exp (-(x*(((K:ℝ)^2-K)*u^2/2+((K:ℝ)^3-K)*u^3/3))):=by
  have hK1':(1:ℝ)<=K:=by exact_mod_cast hK1
  have hu1:u<1:=by nlinarith
  have ha:0<1-(K:ℝ)*u:=by linarith
  have hc:0<1-u:=by linarith
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hc,<-Real.exp_nat_mul,<-Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h:=log_tail u hu0 K hK
  have h2:=mul_le_mul_of_nonneg_left h hx
  linarith
lemma exp_neg_le (v:ℝ) (hv:0<=v):Real.exp (-v)<=1-v+v^2/2:=by
  have h:=Real.sum_le_exp_of_nonneg hv 4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at h
  norm_num at h
  have hq:0<1-v+v^2/2:=by nlinarith [sq_nonneg (v-1)]
  have key:1<=(1-v+v^2/2)*Real.exp v:=by
    have h2:=mul_le_mul_of_nonneg_left h hq.le
    nlinarith [pow_nonneg hv 3,pow_nonneg hv 4,pow_nonneg hv 5]
  have e:Real.exp (-v)=1/Real.exp v:=by rw [Real.exp_neg,one_div]
  rw [e,div_le_iff₀ (Real.exp_pos v)]
  linarith
noncomputable def V (l m:ℝ) (n:ℕ):ℝ:=
  l*(((n:ℝ)+3)^2-((n:ℝ)+3))+m*(((n:ℝ)+3)^3-((n:ℝ)+3))
noncomputable def Tug (q l m:ℝ):ℝ:=
  q ^3*((2*l^2+12*l*m-2*l+18*m^2-6*m+1)/(1-q)
    +2*(l+3*m)*(l+3*m-1)/(1-q)^2
    +2*(l+3*m)*(l+3*m-1)/(1-q)^3
    +6*m*(2*l+3*m-1)/(1-q)^4
    +12*(l^2-2*l*m+3*m^2)/(1-q)^5
    +60*m*(2*l-3*m)/(1-q)^6
    +360*m^2/(1-q)^7)
lemma cast_choose (n k:ℕ):((n+k).choose k:ℝ)*(k.factorial:ℝ)=((n+1).ascFactorial k:ℝ):=by
  rw [Nat.ascFactorial_eq_factorial_mul_choose];push_cast;ring
lemma ch1 (n:ℕ):((n+1).choose 1:ℝ)=(n:ℝ)+1:=by
  simp
lemma ch2 (n:ℕ):((n+2).choose 2:ℝ)=((n:ℝ)+1)*((n:ℝ)+2)/2:=by
  have h:=cast_choose n 2
  simp [Nat.ascFactorial,Nat.factorial] at h
  linarith
lemma ch3 (n:ℕ):((n+3).choose 3:ℝ)=((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)/6:=by
  have h:=cast_choose n 3
  simp [Nat.ascFactorial,Nat.factorial] at h
  linarith
lemma ch4 (n:ℕ):((n+4).choose 4:ℝ)=
    ((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*((n:ℝ)+4)/24:=by
  have h:=cast_choose n 4
  simp [Nat.ascFactorial,Nat.factorial] at h
  linarith
lemma ch5 (n:ℕ):((n+5).choose 5:ℝ)=
    ((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*((n:ℝ)+4)*((n:ℝ)+5)/120:=by
  have h:=cast_choose n 5
  simp [Nat.ascFactorial,Nat.factorial] at h
  linarith
lemma ch6 (n:ℕ):((n+6).choose 6:ℝ)=
    ((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*((n:ℝ)+4)*((n:ℝ)+5)*((n:ℝ)+6)/720:=by
  have h:=cast_choose n 6
  simp [Nat.ascFactorial,Nat.factorial] at h
  linarith
lemma hasSum_T (q l m:ℝ) (hq0:0<=q) (hq1:q<1):
    HasSum (fun n:ℕ=>q^(n+3)*(1-V l m n+V l m n^2/2)) (Tug q l m):=by
  have hq: ‖q‖ <1:=by rw [Real.norm_eq_abs,abs_of_nonneg hq0];exact hq1
  have H:∀ k:ℕ,HasSum (fun n:ℕ=>((n+k).choose k:ℝ)*q^n) (1/(1-q)^(k+1)):=
    fun k=>hasSum_choose_mul_geometric_of_norm_lt_one k hq
  have S0:=(H 0).mul_left (q^3*(2*l^2+12*l*m-2*l+18*m^2-6*m+1))
  have S1:=S0.add ((H 1).mul_left (q^3*(2*(l+3*m)*(l+3*m-1))))
  have S2:=S1.add ((H 2).mul_left (q^3*(2*(l+3*m)*(l+3*m-1))))
  have S3:=S2.add ((H 3).mul_left (q^3*(6*m*(2*l+3*m-1))))
  have S4:=S3.add ((H 4).mul_left (q^3*(12*(l^2-2*l*m+3*m^2))))
  have S5:=S4.add ((H 5).mul_left (q^3*(60*m*(2*l-3*m))))
  have Hs:=S5.add ((H 6).mul_left (q^3*(360*m^2)))
  convert Hs using 1
  all_goals first
    | rfl
    | (funext n
       simp only [add_zero,Nat.choose_zero_right,Nat.cast_one]
       rw [ch1,ch2,ch3,ch4,ch5,ch6]
       unfold V
       ring)
    | (unfold Tug;ring)
end WCP107534UG
namespace WCP107534UG
open Finset WCM107534I
theorem S_ug (x:ℝ) (hx:0<x) (j:ℕ) (hj:2<=j) (l m:ℝ) (hl0:0<=l) (hm0:0<=m)
    (hl:l<=x/((j:ℝ)+2)^2/2) (hm:m<=x/((j:ℝ)+2)^3/3):
    σ x (j+1)<=(((j:ℝ)+1)^x/((j:ℝ)+2)^x+(j:ℝ)^x/((j:ℝ)+2)^x
      +Tug (((j:ℝ)+1)^x/((j:ℝ)+2)^x) l m)*((j:ℝ)+2)^x:=by
  obtain ⟨i,rfl⟩:∃ i,j=i+2:=⟨j-2,by omega⟩
  push_cast at hl hm ⊢
  have hi0:(0:ℝ)<=i:=Nat.cast_nonneg i
  have hN:(0:ℝ)<(i:ℝ)+2+2:=by linarith
  set N:ℝ:=(i:ℝ)+2+2 with hNdef
  set u:ℝ:=1/N with hudef
  have hu0:0<=u:=by positivity
  have hNu:N*u=1:=by rw [hudef];field_simp
  have hc0:0<N^x:=Real.rpow_pos_of_pos hN x
  have h1u:(1:ℝ)-u=((i:ℝ)+2+1)/N:=by rw [hudef];field_simp;ring
  have ha1:((i:ℝ)+2+1)^x/N^x=(1-u)^x:=by
    rw [h1u,Real.div_rpow (by positivity) hN.le]
  set q:ℝ:=((i:ℝ)+2+1)^x/N^x with hqdef
  have hq0:0<=q:=by rw [ha1];exact Real.rpow_nonneg (by rw [h1u];positivity) x
  have hq1:q<1:=by
    rw [hqdef,div_lt_one hc0]
    exact Real.rpow_lt_rpow (by positivity) (by linarith) hx
  set f:ℕ->ℝ:=fun n=>q^(n+3)*(1-V l m n+V l m n^2/2) with hfdef
  have hV0:∀ n:ℕ,0<=V l m n:=by
    intro n;unfold V
    have hn:(0:ℝ)<=n:=Nat.cast_nonneg n
    have h2:0<=((n:ℝ)+3)^2-((n:ℝ)+3):=by nlinarith
    have h3:0<=((n:ℝ)+3)^3-((n:ℝ)+3):=by nlinarith
    positivity
  have hf0:∀ n:ℕ,0<=f n:=by
    intro n
    have:0<1-V l m n+V l m n^2/2:=by nlinarith [sq_nonneg (V l m n-1)]
    exact mul_nonneg (pow_nonneg hq0 _) this.le
  have hterm:∀ n:ℕ,n<=i->(((i-n:ℕ):ℝ)+1)^x<=N^x*f n:=by
    intro n hn
    have hcast:((i-n:ℕ):ℝ)+1=N*(1-((n+3:ℕ):ℝ)*u):=by
      rw [Nat.cast_sub hn,mul_sub,mul_one,<-mul_assoc,mul_comm N,mul_assoc,hNu]
      push_cast;rw [hNdef];ring
    have hK:((n+3:ℕ):ℝ)*u<1:=by
      rw [hudef];push_cast
      rw [mul_one_div,div_lt_one hN]
      have:(n:ℝ)<=i:=by exact_mod_cast hn
      linarith
    have hKpos:0<=1-((n+3:ℕ):ℝ)*u:=by linarith
    rw [hcast,Real.mul_rpow hN.le hKpos]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have ht:=term_le x u hx.le hu0 (n+3) (by omega) hK
    rw [ <-ha1] at ht
    refine le_trans ht ?_
    rw [hfdef]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq0 _)
    have hVle:V l m n<=x*((((n+3:ℕ):ℝ)^2-((n+3:ℕ):ℝ))*u^2/2
        +(((n+3:ℕ):ℝ)^3-((n+3:ℕ):ℝ))*u^3/3):=by
      unfold V;push_cast
      have hn0:(0:ℝ)<=n:=Nat.cast_nonneg n
      have h2:0<=((n:ℝ)+3)^2-((n:ℝ)+3):=by nlinarith
      have h3:0<=((n:ℝ)+3)^3-((n:ℝ)+3):=by nlinarith
      have hl':l<=x*u^2/2:=by
        rw [hudef];rw [div_pow,one_pow];calc l<=x/N^2/2:=hl
          _=x*(1/N^2)/2:=by ring
      have hm':m<=x*u^3/3:=by
        rw [hudef];rw [div_pow,one_pow];calc m<=x/N^3/3:=hm
          _=x*(1/N^3)/3:=by ring
      nlinarith [mul_le_mul_of_nonneg_right hl' h2,mul_le_mul_of_nonneg_right hm' h3]
    calc Real.exp (-(x*((((n+3:ℕ):ℝ)^2-((n+3:ℕ):ℝ))*u^2/2
          +(((n+3:ℕ):ℝ)^3-((n+3:ℕ):ℝ))*u^3/3)))
         <=Real.exp (-(V l m n)):=Real.exp_le_exp.mpr (by linarith)
      _<=1-V l m n+V l m n^2/2:=exp_neg_le _ (hV0 n)
  have hlow:σ x (i+1)<=N^x*Tug q l m:=by
    have hs:σ x (i+1)=∑ t∈range (i+1),(((i-t:ℕ):ℝ)+1)^x:=by
      unfold σ
      rw [ <-Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
      rw [show i+1+1-1=i+1 by omega]
      rw [ <-Finset.sum_range_reflect]
      apply sum_congr rfl
      intro t ht
      have ht':=Finset.mem_range.mp ht
      congr 1
      rw [show i+1-1-t=i-t by omega]
      push_cast;ring
    rw [hs]
    calc ∑ t∈range (i+1),(((i-t:ℕ):ℝ)+1)^x<=∑ t∈range (i+1),N^x*f t:=
          sum_le_sum (fun t ht=>hterm t (by have:=Finset.mem_range.mp ht;omega))
      _=N^x*∑ t∈range (i+1),f t:=by rw [mul_sum]
      _<=N^x*Tug q l m:=by
          apply mul_le_mul_of_nonneg_left _ hc0.le
          exact sum_le_hasSum _ (fun n _=>hf0 n) (hasSum_T q l m hq0 hq1)
  have e1:σ x (i+2+1)=σ x (i+1)+((i:ℝ)+2)^x+((i:ℝ)+2+1)^x:=by
    rw [σ_succ x (i+2),show i+2=(i+1)+1 by omega,σ_succ x (i+1)]
    push_cast;ring
  rw [e1]
  have hq':q*N^x=((i:ℝ)+2+1)^x:=by rw [hqdef];field_simp
  have ha2:((i:ℝ)+2)^x/N^x*N^x=((i:ℝ)+2)^x:=by field_simp
  nlinarith [hlow,hq',ha2]
end WCP107534UG
namespace WCP107534UGF
open WCP107534H8 WCP107534H10b
structure PK where
  V:ℕ->ℕ->ℤ
  n:ℕ
  a:ℕ
  b:ℕ
  e:ℕ
noncomputable def zp:ℕ->List (List ℤ)
  | 0=>[[1]]
  | k+1=>mul2 [[1,1]] (zp k)
noncomputable def yp:ℕ->List (List ℤ)
  | 0=>[[1]]
  | k+1=>mul2 [[1],[1]] (yp k)
lemma zp_e2 {R:Type} [CommRing R] (x y:R):∀ k,e2 (zp k) x y=(x+1)^k
  | 0=>by simp [zp,e2,eg]
  | k+1=>by rw [zp,e2_mul2,zp_e2 x y k];simp [e2,eg];ring
lemma yp_e2 {R:Type} [CommRing R] (x y:R):∀ k,e2 (yp k) x y=(y+1)^k
  | 0=>by simp [yp,e2,eg]
  | k+1=>by rw [yp,e2_mul2,yp_e2 x y k];simp [e2,eg];ring
lemma zp_nm:∀ k,nm2 (zp k)<=2^k
  | 0=>le_of_eq rfl
  | k+1=>by rw [zp,pow_succ'];exact le_trans (nm2_mul2 _ _) (Nat.mul_le_mul (le_of_eq rfl) (zp_nm k))
lemma yp_nm:∀ k,nm2 (yp k)<=2^k
  | 0=>le_of_eq rfl
  | k+1=>by rw [yp,pow_succ'];exact le_trans (nm2_mul2 _ _) (Nat.mul_le_mul (le_of_eq rfl) (yp_nm k))
lemma zp_RL:∀ k,RL (k+1) (zp k)
  | 0=>by intro f hf;simp [zp] at hf;subst hf;simp
  | k +1=>by
    rw [zp]
    exact RL_mono (by omega) (RL_mul2' (a:=2) (by norm_num) (by omega) _ _
      (by intro f hf;simp at hf;subst hf;simp) (zp_RL k))
lemma yp_RL:∀ k,RL 1 (yp k)
  | 0=>by intro f hf;simp [yp] at hf;subst hf;simp
  | k +1=>by
    rw [yp]
    exact RL_mul2' (a:=1) (b:=1) le_rfl le_rfl _ _ (by intro f hf;simp at hf;rcases hf with rfl | rfl<;>simp)
      (yp_RL k)
lemma zp_len:∀ k,(zp k).length<=1
  | 0=>by simp [zp]
  | k+1=>by rw [zp];exact le_trans (len_mul2_le _ _ 1 1 (by simp) (zp_len k) le_rfl) (by norm_num)
lemma yp_len:∀ k,(yp k).length<=k+1
  | 0=>by simp [yp]
  | k+1=>by rw [yp];exact le_trans (len_mul2_le _ _ 2 (k+1) (by simp) (yp_len k) (by omega)) (by omega)
def Rep (k:PK) (g:ℝ->ℝ->ℝ):Prop:=
  ∃ G:List (List ℤ),(∀ B M:ℕ,k.V B M=e2 G ((2^B:ℕ):ℤ) ((2^(B*M):ℕ):ℤ))∧nm2 G<=k.n∧
    RL (k.a+1) G∧G.length<=k.b+1∧
    ∀ s t:ℝ,0<s->0<t->g s t*2^k.e=s^k.a*t^k.b*e2 G (1/s-1) (1/t-1)
noncomputable def PK.lift (x:PK) (a b e:ℕ):PK:=
  ⟨fun B M=>x.V B M*((2^(e-x.e)*(2^B+1)^(a-x.a)*(2^(B*M)+1)^(b-x.b):ℕ):ℤ),
    x.n*2^(e-x.e+(a-x.a)+(b-x.b)),a,b,e⟩
noncomputable def PK.add2 (x y:PK):PK:=⟨fun B M=>x.V B M+y.V B M,x.n+y.n,x.a,x.b,x.e⟩
noncomputable def PK.add (x y:PK):PK:=
  PK.add2 (x.lift (max x.a y.a) (max x.b y.b) (max x.e y.e)) (y.lift (max x.a y.a) (max x.b y.b) (max x.e y.e))
noncomputable def PK.neg (x:PK):PK:=⟨fun B M=>-x.V B M,x.n,x.a,x.b,x.e⟩
noncomputable def PK.mul (x y:PK):PK:=⟨fun B M=>x.V B M*y.V B M,x.n*y.n,x.a+y.a,x.b+y.b,x.e+y.e⟩
lemma rep_lift {x:PK} {g:ℝ->ℝ->ℝ} (hx:Rep x g) {a b e:ℕ} (ha:x.a<=a) (hb:x.b<=b)
    (he:x.e<=e):Rep (x.lift a b e) g:=by
  obtain ⟨G,hV,hn,hRL,hlen,hg⟩:=hx
  refine ⟨mul2 (mul2 (sm2 (2^(e-x.e)) G) (zp (a-x.a))) (yp (b-x.b)),fun B M=>?_,?_,?_,?_,
    fun s t hs ht=>?_⟩
  ·simp only [PK.lift,e2_mul2,e2_sm2,zp_e2,yp_e2,hV];push_cast;ring
  · show _<=x.n*2^(e-x.e+(a-x.a)+(b-x.b))
    calc nm2 _<=nm2 (mul2 (sm2 (2^(e-x.e)) G) (zp (a-x.a)))*nm2 (yp (b-x.b)):=nm2_mul2 _ _
      _<=(2^(e-x.e)*x.n*2^(a-x.a))*2^(b-x.b):=by
          refine Nat.mul_le_mul (le_trans (nm2_mul2 _ _) (Nat.mul_le_mul ?_ (zp_nm _))) (yp_nm _)
          rw [nm2_sm2,Int.natAbs_pow];exact Nat.mul_le_mul (le_of_eq (by norm_num)) hn
      _=_:=by rw [pow_add,pow_add];ring
  · show RL (a+1) _
    exact RL_mono (by omega) (RL_mul2' (by omega) le_rfl _ _
      (RL_mul2' (by omega) (by omega) _ _ (RL_sm2 _ G hRL) (zp_RL (a-x.a))) (yp_RL (b-x.b)))
  · show _<=b+1
    exact le_trans (len_mul2_le _ _ _ _ (len_mul2_le _ _ _ _ (show (sm2 (2^(e-x.e)) G).length<=x.b+1 by rw [len_sm2];exact hlen) (zp_len _) le_rfl)
      (yp_len _) (by omega)) (by omega)
  · simp only [PK.lift,e2_mul2,e2_sm2,zp_e2,yp_e2]
    have h:=hg s t hs ht
    obtain ⟨da,rfl⟩:∃ d,a=x.a+d:=⟨a-x.a,by omega⟩
    obtain ⟨db,rfl⟩:∃ d,b=x.b+d:=⟨b-x.b,by omega⟩
    obtain ⟨de,rfl⟩:∃ d,e=x.e+d:=⟨e-x.e,by omega⟩
    simp only [Nat.add_sub_cancel_left,pow_add]
    rw [show 1/s-1+1=1/s by ring,show 1/t-1+1=1/t by ring]
    rw [show g s t*(2^x.e*2^de)=(g s t*2^x.e)*2^de by ring,h]
    have hs':=hs.ne';have ht':=ht.ne'
    push_cast;rw [one_div_pow,one_div_pow];field_simp;try ring
lemma rep_add2 {x y:PK} {f g:ℝ->ℝ->ℝ} (hx:Rep x f) (hy:Rep y g) (ha:x.a=y.a) (hb:x.b=y.b)
    (he:x.e=y.e):Rep (x.add2 y) (fun s t=>f s t+g s t):=by
  obtain ⟨G,hV,hn,hRL,hlen,hg⟩:=hx
  obtain ⟨H,hV',hn',hRL',hlen',hg'⟩:=hy
  refine ⟨add2 G H,fun B M=>?_,le_trans (nm2_add2 _ _) (Nat.add_le_add hn hn'),
    RL_add2 _ _ hRL (by rw [show x.add2 y=⟨_,_,x.a,_,_⟩ from rfl,ha];exact hRL'),
    by rw [len_add2];exact max_le hlen (by rw [show (x.add2 y).b=x.b from rfl,hb];exact hlen'),
    fun s t hs ht=>?_⟩
  ·simp only [PK.add2,e2_add2,hV,hV']
  · simp only [PK.add2,e2_add2]
    rw [add_mul,hg s t hs ht,show x.e=y.e from he,hg' s t hs ht,ha,hb];ring
lemma rep_add {x y:PK} {f g:ℝ->ℝ->ℝ} (hx:Rep x f) (hy:Rep y g):
    Rep (x.add y) (fun s t=>f s t+g s t):=
  rep_add2 (rep_lift hx (le_max_left _ _) (le_max_left _ _) (le_max_left _ _))
    (rep_lift hy (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)) rfl rfl rfl
lemma rep_neg {x:PK} {g:ℝ->ℝ->ℝ} (hx:Rep x g):Rep x.neg (fun s t=>-g s t):=by
  obtain ⟨G,hV,hn,hRL,hlen,hg⟩:=hx
  refine ⟨sm2 (-1) G,fun B M=>?_,by show nm2 (sm2 (-1) G)<=x.n;rw [nm2_sm2];simpa using hn,RL_sm2 _ G hRL,
    by rw [len_sm2];exact hlen,fun s t hs ht=>?_⟩
  ·simp only [PK.neg,e2_sm2,hV];ring
  ·simp only [PK.neg,e2_sm2];rw [neg_mul,hg s t hs ht];push_cast;ring
lemma rep_sub {x y:PK} {f g:ℝ->ℝ->ℝ} (hx:Rep x f) (hy:Rep y g):
    Rep (x.add y.neg) (fun s t=>f s t-g s t):=by
  have h:=rep_add hx (rep_neg hy)
  simp only [ <-sub_eq_add_neg] at h;exact h
lemma rep_mul {x y:PK} {f g:ℝ->ℝ->ℝ} (hx:Rep x f) (hy:Rep y g):
    Rep (x.mul y) (fun s t=>f s t*g s t):=by
  obtain ⟨G,hV,hn,hRL,hlen,hg⟩:=hx
  obtain ⟨H,hV',hn',hRL',hlen',hg'⟩:=hy
  refine ⟨mul2 G H,fun B M=>?_,le_trans (nm2_mul2 _ _) (Nat.mul_le_mul hn hn'),
    RL_mono (by simp only [PK.mul];omega) (RL_mul2' (by omega) (by omega) _ _ hRL hRL'),
    le_trans (len_mul2_le _ _ _ _ hlen hlen' (by omega)) (by simp only [PK.mul];omega),fun s t hs ht=>?_⟩
  ·simp only [PK.mul,e2_mul2,hV,hV']
  · simp only [PK.mul,e2_mul2,pow_add]
    rw [show f s t*g s t*(2^x.e*2^y.e)=(f s t*2^x.e)*(g s t*2^y.e) by ring,
      hg s t hs ht,hg' s t hs ht];ring
lemma rep_c (z:ℤ) (k:ℕ):Rep ⟨fun _ _=>z,z.natAbs,0,0,k⟩ (fun _ _=>(z:ℝ)/2^k):=
  ⟨[[z]],fun B M=>by simp [e2,eg],le_of_eq (by simp [nm2,nm]),by intro f hf;simp at hf;subst hf;simp,
    by simp,fun s t _ _=>by simp [e2,eg]⟩
lemma rep_s:Rep ⟨fun _ _=>1,1,1,0,0⟩ (fun s _=>s):=
  ⟨[[1]],fun B M=>by simp [e2,eg],le_of_eq rfl,by intro f hf;simp at hf;subst hf;simp,
    by simp,fun s t _ _=>by simp [e2,eg]⟩
lemma rep_t:Rep ⟨fun _ _=>1,1,0,1,0⟩ (fun _ t=>t):=
  ⟨[[1]],fun B M=>by simp [e2,eg],le_of_eq rfl,by intro f hf;simp at hf;subst hf;simp,
    by simp,fun s t _ _=>by simp [e2,eg]⟩
abbrev DP:Type:={x:PK×(ℝ->ℝ->ℝ)//Rep x.1 x.2}
noncomputable instance:Add DP:=⟨fun x y=>⟨(x.1.1.add y.1.1,fun s t=>x.1.2 s t+y.1.2 s t),rep_add x.2 y.2⟩⟩
noncomputable instance:Sub DP:=
  ⟨fun x y=>⟨(x.1.1.add y.1.1.neg,fun s t=>x.1.2 s t-y.1.2 s t),rep_sub x.2 y.2⟩⟩
noncomputable instance:Mul DP:=⟨fun x y=>⟨(x.1.1.mul y.1.1,fun s t=>x.1.2 s t*y.1.2 s t),rep_mul x.2 y.2⟩⟩
noncomputable def dc (z:ℤ) (k:ℕ):DP:=⟨(⟨fun _ _=>z,z.natAbs,0,0,k⟩,fun _ _=>(z:ℝ)/2^k),rep_c z k⟩
noncomputable def sV:DP:=⟨(⟨fun _ _=>1,1,1,0,0⟩,fun s _=>s),rep_s⟩
noncomputable def tV:DP:=⟨(⟨fun _ _=>1,1,0,1,0⟩,fun _ t=>t),rep_t⟩
noncomputable def evd (x:DP) (s t:ℝ):ℝ:=x.1.2 s t
lemma evd_add (x y:DP) (s t:ℝ):evd (x+y) s t=evd x s t+evd y s t:=rfl
lemma evd_sub (x y:DP) (s t:ℝ):evd (x-y) s t=evd x s t-evd y s t:=rfl
lemma evd_mul (x y:DP) (s t:ℝ):evd (x*y) s t=evd x s t*evd y s t:=rfl
lemma evd_dc (z:ℤ) (k:ℕ) (s t:ℝ):evd (dc z k) s t=z/2^k:=rfl
lemma evd_sv (s t:ℝ):evd sV s t=s:=rfl
lemma evd_tv (s t:ℝ):evd tV s t=t:=rfl
lemma evd_one (s t:ℝ):evd (dc 1 0) s t=1:=by simp [evd_dc]
def pw {α:Type} [Mul α] (one a:α):ℕ->α
  | 0=>one
  | n+1=>a*pw one a n
lemma evd_pw1 (a:DP) (s t:ℝ):∀ n:ℕ,evd (pw (dc 1 0) a n) s t=evd a s t^n
  | 0=>by simp [pw,evd_one]
  | n+1=>by simp only [pw];rw [evd_mul,evd_pw1 a s t n,pow_succ];ring
noncomputable def allnn (p:List ℤ):Bool:=List.rec (motive:=fun _=>Bool) true (fun c _ ih=>nnb c&&ih) p
noncomputable def allL (F:List (List ℤ)):Bool:=
  List.rec (motive:=fun _=>Bool) true (fun f _ ih=>allnn f&&ih) F
noncomputable def chk (B M:ℕ) (x:DP):Bool:=
  Nat.ble 1 B&&Nat.ble (2*x.1.1.n+1) (2^B)&&Nat.ble (x.1.1.a+1) M&&
    allL (decZ B M (x.1.1.b+1) (x.1.1.V B M))
lemma eg_nn (z:ℝ) (hz:0<=z):∀ p:List ℤ,allnn p=true->0<=eg p z
  | [],_=>by simp [eg]
  | c::cs,h=>by
    have e:allnn (c::cs)=(nnb c&&allnn cs):=rfl
    rw [e,Bool.and_eq_true] at h
    have hc:(0:ℝ)<=c:=by exact_mod_cast nnb_sound c h.1
    simp only [eg];exact add_nonneg hc (mul_nonneg hz (eg_nn z hz cs h.2))
lemma e2_nn (z y:ℝ) (hz:0<=z) (hy:0<=y):∀ F:List (List ℤ),allL F=true->0<=e2 F z y
  | [],_=>by simp [e2]
  | f::F,h=>by
    have e:allL (f::F)=(allnn f&&allL F):=rfl
    rw [e,Bool.and_eq_true] at h
    simp only [e2];exact add_nonneg (eg_nn z hz f h.1) (mul_nonneg hy (e2_nn z y hz hy F h.2))
theorem chk_sound (B M:ℕ) (x:DP) (h:chk B M x=true) (s t:ℝ) (hs0:0<s) (hs1:s<=1)
    (ht0:0<t) (ht1:t<=1):0<=evd x s t:=by
  obtain ⟨G,hV,hn,hRL,hlen,hg⟩:=x.2
  have e:chk B M x=(Nat.ble 1 B&&Nat.ble (2*x.1.1.n+1) (2^B)&&Nat.ble (x.1.1.a+1) M&&
      allL (decZ B M (x.1.1.b+1) (x.1.1.V B M))):=rfl
  rw [e] at h
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨hB1,hBn⟩,hM⟩,hall⟩:=h
  have hc:∀ f∈G,∀ c∈f,2* |c| <((2^B:ℕ):ℤ):=by
    intro f hf c hc
    have h1:=coef_le_nm2 G f hf c hc
    have h2:(2*c.natAbs:ℤ)<((2^B:ℕ):ℤ):=by exact_mod_cast (by omega:2*c.natAbs<2^B)
    rw [Int.abs_eq_natAbs];exact h2
  rw [decZ,hV,(rows_dec B M hB1 _ G hlen (RL_mono hM hRL) hc).2] at hall
  have hz:0<=1/s-1:=by rw [sub_nonneg,le_div_iff₀ hs0];linarith
  have hy:0<=1/t-1:=by rw [sub_nonneg,le_div_iff₀ ht0];linarith
  have h1:=e2_nn _ _ hz hy _ hall
  rw [e2_padded] at h1
  have h3:0<=evd x s t*2^x.1.1.e:=by
    show 0<=x.1.2 s t*2^x.1.1.e
    rw [hg s t hs0 ht0];exact mul_nonneg (mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg ht0.le _)) h1
  by_contra hneg;push Not at hneg
  have:evd x s t*2^x.1.1.e<0:=mul_neg_of_neg_of_pos hneg (by positivity)
  linarith
end WCP107534UGF
namespace WCP107534UGF
section F
variable {α:Type} [Add α] [Mul α] [Sub α] (c:ℤ->ℕ->α)
def hq (Q O:α):List ℤ->ℕ->α
  | [],_=>c 0 0
  | a::cs,d=>c a 0*pw (c 1 0) O d+Q*hq Q O cs (d-1)
def fD (ν:α):α:=ν+c 105 6*(ν*ν)
def fdl (ν:α):α:=ν+c 3 1*(ν*ν)
def fg (ν:α):α:=c 1 0-c 1 1*ν-c 3 5*(ν*ν)
def fl (ν Llo:α):α:=c 1 1*(Llo*(ν*fg c ν))
def fm (ν Llo:α):α:=c 85 8*(Llo*(ν*(ν*fg c ν)))
def fEp (ν Llo:α):α:=fdl c ν*Llo-c 1 1*((fdl c ν*Llo)*(fdl c ν*Llo))
def fTtN (P O l m:α):α:=
  (c 2 0*(l*l)+c 12 0*(l*m)-c 2 0*l+c 18 0*(m*m)-c 6 0*m)*pw (c 1 0) P 6
  +c 2 0*((l+c 3 0*m)*(l+c 3 0*m-c 1 0))*(pw (c 1 0) P 5*O+pw (c 1 0) P 4*(O*O))
  +c 6 0*(m*(c 2 0*l+c 3 0*m-c 1 0))*(pw (c 1 0) P 3*pw (c 1 0) O 3)
  +c 12 0*(l*l-c 2 0*(l*m)+c 3 0*(m*m))*(P*P*pw (c 1 0) O 4)
  +c 60 0*(m*(c 2 0*l-c 3 0*m))*(P*pw (c 1 0) O 5)
  +c 360 0*(m*m)*pw (c 1 0) O 6
def fSigN (Q P O ν Llo:α):α:=
  c 256 0*(pw (c 1 0) Q 3*pw (c 1 0) P 7)*fEp c ν Llo
  -c 256 0*pw (c 1 0) Q 4*fTtN c P O (fl c ν Llo) (fm c ν Llo)
def fn2 (Q O D T:α):α:=
  c 4 0*(D*D)*hq c Q O [1,7,-1,1] 3+c 4 0*(D*T)*hq c Q O [-1,5,3,1] 3
  +(T*T)*hq c Q O [1,-5,11,1] 3
def fn3 (Q O D T:α):α:=
  (D*(D*D))*hq c Q O [-8,64,216,-128,168,-64,8] 6
  +(D*(D*T))*hq c Q O [12,-64,212,64,212,-64,12] 6
  +(D*(T*T))*hq c Q O [-6,40,-94,96,158,-8,6] 6
  +(T*(T*T))*hq c Q O [1,-12,47,-88,79,4,1] 6
def fSNN (Q P O D T:α):α:=
  c 128 0*(Q*Q*(P*P)*(O*O))*(c 2 0*D+T)-c 8 0*(Q*P*O)*fn2 c Q O D T+fn3 c Q O D T
def fPB (Q P O ν Llo Lhi:α):α:=
  fSigN c Q P O ν Llo-Q*pw (c 1 0) P 3*fSNN c Q P O (fD c ν) (fD c ν*Lhi)
  -c 512 0*(pw (c 1 0) Q 3*pw (c 1 0) P 4)*pw (c 1 0) (fD c ν+fD c ν*Lhi) 4*pw (c 1 0) O 3
def fS2 (Q P O ν Llo:α):α:=c 64 0*(pw (c 1 0) Q 3*pw (c 1 0) P 7)-fSigN c Q P O ν Llo
def fS3 (Q P O ν Llo Lhi:α):α:=
  c 240 0*(pw (c 1 0) Q 4*pw (c 1 0) P 5*(O*O))-(O+Q)*fSigN c Q P O ν Llo
  +c 256 0*(pw (c 1 0) Q 3*pw (c 1 0) P 6*(O*O))*(fD c ν*Lhi)
def fS4 (Q P O ν Llo Lhi:α):α:=
  c 240 0*(pw (c 1 0) Q 4*pw (c 1 0) P 5*(O*O))+(O+Q)*fSigN c Q P O ν Llo
  -c 256 0*(pw (c 1 0) Q 3*pw (c 1 0) P 6*(O*O))*(fD c ν*Lhi)
def fh (D T:α):α:=D+c 1 1*T
def fVn (Q P O D T:α):α:=fh c D T*(O+Q)-T*(P+Q*fh c D T)
def fA0 (Q P O D T:α):α:=
  c 16 0*(Q*Q)*(c 0 0-D*P*O-Q*fh c D T*(c 1 0+D)*O
    + (c 1 0+D)*(c 1 1*(fh c D T*(P+Q*fh c D T)*O)
      +c 1 3*((fh c D T*(P+Q*fh c D T))*(fh c D T*(P+Q*fh c D T))))
    +c 1 1*(fVn c Q P O D T*O))
  +c 2 0*Q*(fVn c Q P O D T*fVn c Q P O D T)*O+fVn c Q P O D T*(fVn c Q P O D T*fVn c Q P O D T)*O
def fA1 (Q P O D T:α):α:=
  c 0 0-c 16 0*pw (c 1 0) Q 3*(c 1 0+D)*O
  + c 16 0*(Q*Q)*(c 1 0+D)*(P+c 2 0*Q*fh c D T)
      *(c 1 1*O+c 1 2*(fh c D T*(P+Q*fh c D T)))
  +(O+Q-T*Q)*(c 8 0*(Q*Q)+c 4 0*Q*fVn c Q P O D T+c 3 0*(fVn c Q P O D T*fVn c Q P O D T))*O
def fF32 (Q P O D T:α):α:=c 2 0*fA0 c Q P O D T-c 2 0*fh c D T*fA1 c Q P O D T
def fH32 (Q P O D T:α):α:=
  c 2 0*P*(P+Q*fh c D T)*fA1 c Q P O D T-c 2 0*(P*Q)*fA0 c Q P O D T
def fA1N (Q P O D T:α):α:=
  c 256 0*(Q*Q*pw (c 1 0) P 4*(O*O))*fF32 c Q P O D T+fH32 c Q P O D T*fSNN c Q P O D T
  +c 8192 0*(pw (c 1 0) Q 4*pw (c 1 0) P 4*pw (c 1 0) O 4)*pw (c 1 0) (D+T) 4
def fA2N (Q P O D T:α):α:=fH32 c Q P O D T-c 16 0*(Q*Q*pw (c 1 0) P 3*O)
def fS5N (Q P O D T:α):α:=fVn c Q P O D T+c 1 1*Q
end F
end WCP107534UGF
namespace WCP107534UGF
noncomputable def cR (z:ℤ) (k:ℕ):ℝ:=(z:ℝ)/2^k
lemma cR_eq (z:ℤ) (k:ℕ):cR z k=(z:ℝ)/2^k:=rfl
lemma pwR (a:ℝ):∀ n:ℕ,pw (cR 1 0) a n=a^n
  | 0=>by simp [pw,cR]
  | n+1=>by simp only [pw,pwR a n,pow_succ];ring
lemma pwR' (a:ℝ) (n:ℕ):pw (((1:ℤ):ℝ)/2^0) a n=a^n:=by rw [ <-cR_eq];exact pwR a n
lemma pw1R' (a:ℝ):∀ n:ℕ,pw (1:ℝ) a n=a^n
  | 0=>by simp [pw]
  | n+1=>by simp only [pw,pw1R' a n,pow_succ];ring
lemma sqrt_le2 (u:ℝ) (h0:0<=u) (h1:u<=1):Real.sqrt (1-u)<=1-u/2-u^2/8:=by
  have hR:0<=1-u/2-u^2/8:=by nlinarith
  calc Real.sqrt (1-u)<=Real.sqrt ((1-u/2-u^2/8)^2):=
        Real.sqrt_le_sqrt (by nlinarith [pow_nonneg h0 3,pow_nonneg h0 4])
    _=_:=Real.sqrt_sq hR
lemma sqrt_le3 (u:ℝ) (h0:-1<=u) (h1:u<=1):
    Real.sqrt (1-u)<=1-u/2-u^2/8-u^3/16:=by
  have hR:0<=1-u/2-u^2/8-u^3/16:=by nlinarith [sq_nonneg u,sq_nonneg (u+1)]
  have hk:(1-u/2-u^2/8-u^3/16)^2-(1-u)=u^4/256*(20+4*u+u^2):=by ring
  have hp:0<=u^4/256*(20+4*u+u^2):=by
    apply mul_nonneg (by positivity);nlinarith [sq_nonneg (u+2)]
  calc Real.sqrt (1-u)<=Real.sqrt ((1-u/2-u^2/8-u^3/16)^2):=
        Real.sqrt_le_sqrt (by linarith)
    _=_:=Real.sqrt_sq hR
noncomputable def G3 (q D η u1 u2:ℝ):ℝ:=
  -D*(1-q)-η*(1+D)+(1+D)*(u1/2+u1^2/8)+q*(u2/2+u2^2/8+u2^3/16)
lemma gam_ge_G3 (q D T η:ℝ) (hq0:0<q) (hD:0<=D)
    (hu1a:0<=η*(1-q+η)/q) (hu1b:η*(1-q+η)/q<=1)
    (hu2a:-1<=(η*(1+q)-T*q*(1-q+η))/q^2)
    (hu2b:(η*(1+q)-T*q*(1-q+η))/q^2<=1):
    G3 q D η (η*(1-q+η)/q) ((η*(1+q)-T*q*(1-q+η))/q^2)
       <=WCO107534Pi.Gam (1+D) q (q^2*(1-T)) ((1-q+η)/q):=by
  set u1:=η*(1-q+η)/q with hu1
  set u2:=(η*(1+q)-T*q*(1-q+η))/q^2 with hu2
  have hq:q≠0:=hq0.ne'
  have e1:(1+(1-q+η)/q)*(1-q*((1-q+η)/q))=1-u1:=by
    rw [hu1];field_simp;ring
  have e2:1-(q+q^2*(1-T))*((1-q+η)/q)=q^2*(1-u2):=by
    rw [hu2];field_simp;ring
  have e3:1-q*((1-q+η)/q)=q-η:=by field_simp;ring
  unfold WCO107534Pi.Gam
  rw [e1,e2,e3,Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq0.le]
  have s1:=sqrt_le2 u1 hu1a hu1b
  have s2:=sqrt_le3 u2 hu2a hu2b
  have h1:(1+D)*Real.sqrt (1-u1)<=(1+D)*(1-u1/2-u1^2/8):=
    mul_le_mul_of_nonneg_left s1 (by linarith)
  have h2:q*Real.sqrt (1-u2)<=q*(1-u2/2-u2^2/8-u2^3/16):=
    mul_le_mul_of_nonneg_left s2 hq0.le
  unfold G3
  nlinarith [h1,h2]
lemma G3_taylor (q D η η1 u1 u10 U0 U1 a b:ℝ) (hq:0<q) (hD:0<=D) (hu10:0<=u10)
    (hU0:-1/2<=U0) (hU1:-1<=U1)
    (h1:u1=u10+a*(η-η1)+(η-η1)^2/q) (h2:U1=U0+b*(η-η1)):
    G3 q D η1 u10 U0+(-(1+D)+(1+D)*(a*(1/2+u10/4))+q*(b*(1/2+U0/4+3*U0^2/16)))
      *(η-η1)<=G3 q D η u1 U1:=by
  have key:G3 q D η u1 U1-(G3 q D η1 u10 U0+(-(1+D)+(1+D)*(a*(1/2+u10/4))
      +q*(b*(1/2+U0/4+3*U0^2/16)))*(η-η1))=
      (1+D)*((η-η1)^2/q*(1/2+u10/4)+(u1-u10)^2/8)
      +q*((U1-U0)^2*(2+2*U0+U1)/16):=by
    unfold G3;rw [h1,h2];field_simp;ring
  have p1:0<=(1+D)*((η-η1)^2/q*(1/2+u10/4)+(u1-u10)^2/8):=by
    apply mul_nonneg (by linarith)
    have:0<=(η-η1)^2/q:=div_nonneg (sq_nonneg _) hq.le
    nlinarith [sq_nonneg (u1-u10)]
  have p2:0<=q*((U1-U0)^2*(2+2*U0+U1)/16):=by
    apply mul_nonneg hq.le;apply div_nonneg _ (by norm_num)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have h:=add_nonneg p1 p2
  rw [ <-key] at h
  linarith
lemma alg_final (q p S SNN F H D T:ℝ) (hp:0<p) (hq:0<q)
    (hA1:0<=256*(q^2*p^4)*(32*q^2*F)+32*q^2*H*SNN+8192*(q^4*p^4)*(D+T)^4)
    (hA2:0<=32*q^2*H-16*(q^2*p^3))
    (hB:0<=256*(q^3*p^7)*S-q*p^3*SNN-512*(q^3*p^4)*(D+T)^4):
    0<=F+H*S:=by
  set X:=SNN/(256*q^2*p^4) with hX
  have hq2:0<q^2:=by positivity
  have hp3:0<p^3:=by positivity
  have hp4:0<p^4:=by positivity
  have hH:p^3/2<=H:=by nlinarith
  have hA1':0<=F+H*X+(D+T)^4:=by
    have e:256*(q^2*p^4)*(32*q^2*F)+32*q^2*H*SNN+8192*(q^4*p^4)*(D+T)^4
        =8192*(q^4*p^4)*(F+H*X+(D+T)^4):=by rw [hX];field_simp;ring
    rw [e] at hA1
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity:(0:ℝ)<8192*(q^4*p^4))
  have hB':X+2*(D+T)^4/p^3<=S:=by
    have e:256*(q^3*p^7)*S-q*p^3*SNN-512*(q^3*p^4)*(D+T)^4
        =256*(q^3*p^7)*(S-X-2*(D+T)^4/p^3):=by rw [hX];field_simp;ring
    rw [e] at hB
    have:=nonneg_of_mul_nonneg_right hB (by positivity:(0:ℝ)<256*(q^3*p^7))
    linarith
  have hD4:0<=(D+T)^4:=by positivity
  have h3:(D+T)^4<=H*(2*(D+T)^4/p^3):=by
    rw [mul_div_assoc',le_div_iff₀ hp3];nlinarith
  have hH0:0<=H:=by linarith [div_pos hp3 (by norm_num:(0:ℝ)<2)]
  have h4:H*(X+2*(D+T)^4/p^3)<=H*S:=mul_le_mul_of_nonneg_left hB' hH0
  nlinarith
end WCP107534UGF
namespace WCP107534UGF
lemma pw1R (a:ℝ):∀ n:ℕ,pw (1:ℝ) a n=a^n
  | 0=>by simp [pw]
  | n+1=>by simp only [pw,pw1R a n,pow_succ];ring
lemma fA0_eq (q D T:ℝ) (hq:0<q):
    fA0 cR q (1-q) 1 D T=16*q^2*
      G3 q D (q*(D+T/2)) ((D+T/2)*((1-q)+q*(D+T/2)))
        (((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q):=by
  have hq':q≠0:=hq.ne'
  simp only [fA0,fh,fVn,cR_eq,Int.cast_ofNat,Int.cast_one,Int.cast_zero,pow_zero,div_one]
  unfold G3
  field_simp
  ring
lemma fA1_eq (q D T:ℝ) (hq:0<q):
    fA1 cR q (1-q) 1 D T=16*q^3*
      (-(1+D)+(1+D)*(((1-q)+2*(q*(D+T/2)))/q*(1/2+(D+T/2)*((1-q)+q*(D+T/2))/4))
        + q*((1+q-T*q)/q^2*(1/2+(((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q)/4
          +3*(((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q)^2/16))):=by
  have hq':q≠0:=hq.ne'
  simp only [fA1,fh,fVn,cR_eq,Int.cast_ofNat,Int.cast_one,Int.cast_zero,pow_zero,div_one,pw1R]
  field_simp
  ring
lemma fTug_eq (q l m:ℝ) (hq1:q<1):
    WCP107534UG.Tug q l m=q^3/(1-q)+q^3*fTtN cR (1-q) 1 l m/(1-q)^7:=by
  have hp:(1-q)≠0:=by linarith
  simp only [WCP107534UG.Tug,fTtN,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R]
  field_simp
  ring
section E
variable (q ν Llo Lhi D T:ℝ)
lemma eSigN:fSigN cR q (1-q) 1 ν Llo=
    256*q^3*(1-q)^7*fEp cR ν Llo-256*q^4*fTtN cR (1-q) 1 (fl cR ν Llo) (fm cR ν Llo):=by
  simp only [fSigN,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
lemma eS2:fS2 cR q (1-q) 1 ν Llo=64*(q^3*(1-q)^7)-fSigN cR q (1-q) 1 ν Llo:=by
  simp only [fS2,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R]
lemma eS3:fS3 cR q (1-q) 1 ν Llo Lhi=
    240*(q^4*(1-q)^5)-(1+q)*fSigN cR q (1-q) 1 ν Llo+256*(q^3*(1-q)^6)*(fD cR ν*Lhi):=by
  simp only [fS3,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
lemma eS4:fS4 cR q (1-q) 1 ν Llo Lhi=
    240*(q^4*(1-q)^5)+(1+q)*fSigN cR q (1-q) 1 ν Llo-256*(q^3*(1-q)^6)*(fD cR ν*Lhi):=by
  simp only [fS4,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
lemma eS5:fS5N cR q (1-q) 1 D T=((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))+q/2:=by
  simp only [fS5N,fVn,fh,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one];ring
lemma eF32:fF32 cR q (1-q) 1 D T=2*fA0 cR q (1-q) 1 D T-2*(D+T/2)*fA1 cR q (1-q) 1 D T:=by
  simp only [fF32,fh,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one];ring
lemma eH32:fH32 cR q (1-q) 1 D T=2*(1-q)*((1-q)+q*(D+T/2))*fA1 cR q (1-q) 1 D T
    -2*((1-q)*q)*fA0 cR q (1-q) 1 D T:=by
  simp only [fH32,fh,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one];ring
lemma eA1N:fA1N cR q (1-q) 1 D T=256*(q^2*(1-q)^4)*fF32 cR q (1-q) 1 D T
    +fH32 cR q (1-q) 1 D T*fSNN cR q (1-q) 1 D T+8192*(q^4*(1-q)^4)*(D+T)^4:=by
  simp only [fA1N,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
lemma eA2N:fA2N cR q (1-q) 1 D T=fH32 cR q (1-q) 1 D T-16*(q^2*(1-q)^3):=by
  simp only [fA2N,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
lemma ePB:fPB cR q (1-q) 1 ν Llo Lhi=fSigN cR q (1-q) 1 ν Llo
    -q*(1-q)^3*fSNN cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi)
    -512*(q^3*(1-q)^4)*(fD cR ν+fD cR ν*Lhi)^4:=by
  simp only [fPB,cR_eq,Int.cast_ofNat,Int.cast_one,pow_zero,div_one,pw1R];ring
end E
lemma sig_part (q S T K:ℝ) (hq0:0<q) (hq1:q<1) (hS0:0<=S) (hS14:S<=1/4)
    (hw3:(1-q)*((1-q)*S*(1+q)-T)<=15/16*q)
    (hw4:-(15/16*q)<=(1-q)*((1-q)*S*(1+q)-T)) (hK:K=1-(1-q)*q*S):
    15/16<=K∧0<=(1-q)*(1-K)/K∧
      0<=(1-q)*(1-K)/K*(1-q+(1-q)*(1-K)/K)/q∧
      (1-q)*(1-K)/K*(1-q+(1-q)*(1-K)/K)/q<=1∧
      -1<=((1-q)*(1-K)/K*(1+q)-T*q*(1-q+(1-q)*(1-K)/K))/q^2∧
      ((1-q)*(1-K)/K*(1+q)-T*q*(1-q+(1-q)*(1-K)/K))/q^2<=1:=by
  have hp0:0<1-q:=by linarith
  have hpq:(1-q)*q<=1/4:=by nlinarith [sq_nonneg (1-2*q)]
  have hpqS:(1-q)*q*S<=1/16:=by nlinarith
  have h1K:1-K=(1-q)*q*S:=by rw [hK];ring
  have hK15:15/16<=K:=by linarith
  have hK0:0<K:=by linarith
  have hKne:K≠0:=hK0.ne'
  have hq':q≠0:=hq0.ne'
  have hp':1-q≠0:=hp0.ne'
  have h1K0:0<=1-K:=by rw [h1K];positivity
  have hu1:(1-q)*(1-K)/K*(1-q+(1-q)*(1-K)/K)/q=(1-q)^3*S/K^2:=by
    have e:(1-q)*(1-K)/K*(1-q+(1-q)*(1-K)/K)/q=(1-q)^2*(1-K)/(q*K^2):=by
      field_simp;ring
    rw [e,h1K];first | (field_simp;ring) | field_simp
  have hu2:((1-q)*(1-K)/K*(1+q)-T*q*(1-q+(1-q)*(1-K)/K))/q^2
      =(1-q)*((1-q)*S*(1+q)-T)/(q*K):=by
    have e:((1-q)*(1-K)/K*(1+q)-T*q*(1-q+(1-q)*(1-K)/K))/q^2
        =(1-q)*((1-K)*(1+q)-T*q)/(q^2*K):=by field_simp;ring
    rw [e,h1K];first | (field_simp;ring) | field_simp
  have hqK0:0<q*K:=by positivity
  have hqK:15/16*q<=q*K:=by nlinarith
  refine ⟨hK15,div_nonneg (mul_nonneg hp0.le h1K0) hK0.le,?_,?_,?_,?_⟩
  ·rw [hu1];positivity
  · rw [hu1,div_le_one (by positivity)]
    have h3:(1-q)^3<=1:=pow_le_one₀ hp0.le (by linarith)
    have h4:(1-q)^3*S<=1/4:=by nlinarith [pow_nonneg hp0.le 3]
    nlinarith
  ·rw [hu2,le_div_iff₀ hqK0];linarith
  ·rw [hu2,div_le_iff₀ hqK0];linarith
lemma chain_abs (q D T Ep Tt SigN SNN A0 A1:ℝ) (hq0:0<q) (hq1:q<1) (hD0:0<=D) (hT0:0<=T)
    (hSN:SigN=256*q^3*(1-q)^7*Ep-256*q^4*Tt)
    (hS1:0<=SigN) (hS2:0<=64*(q^3*(1-q)^7)-SigN)
    (hS3:0<=240*(q^4*(1-q)^5)-(1+q)*SigN+256*(q^3*(1-q)^6)*T)
    (hS4:0<=240*(q^4*(1-q)^5)+(1+q)*SigN-256*(q^3*(1-q)^6)*T)
    (hB:0<=SigN-q*(1-q)^3*SNN-512*(q^3*(1-q)^4)*(D+T)^4)
    (hA1:0<=256*(q^2*(1-q)^4)*(2*(16*q^2*A0)-2*(D+T/2)*(16*q^3*A1))
      +(2*(1-q)*((1-q)+q*(D+T/2))*(16*q^3*A1)-2*((1-q)*q)*(16*q^2*A0))*SNN
      +8192*(q^4*(1-q)^4)*(D+T)^4)
    (hA2:0<=(2*(1-q)*((1-q)+q*(D+T/2))*(16*q^3*A1)-2*((1-q)*q)*(16*q^2*A0))
      -16*(q^2*(1-q)^3))
    (hA5:0<=((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))+q/2)
    (hA0:A0=G3 q D (q*(D+T/2)) ((D+T/2)*((1-q)+q*(D+T/2)))
        (((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q))
    (hA1d :A1=-(1+D)+(1+D)*(((1-q)+2*(q*(D+T/2)))/q
          *(1/2+(D+T/2)*((1-q)+q*(D+T/2))/4))
        + q*((1+q-T*q)/q^2*(1/2+(((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q)/4
          +3*(((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q)^2/16))):
    0<=WCO107534Pi.Gam (1+D) q (q^2*(1-T))
      (1/(q+q^2*(1-Ep)+(q^3/(1-q)+q^3*Tt/(1-q)^7))):=by
  have hp0:0<1-q:=by linarith
  have hq':q≠0:=hq0.ne'
  have hp':(1-q)≠0:=hp0.ne'
  have hpos:0<256*q^3*(1-q)^7:=by positivity
  obtain ⟨S,hSdef⟩:∃ S,S=SigN/(256*q^3*(1-q)^7):=⟨_,rfl⟩
  have hSigS:SigN=256*q^3*(1-q)^7*S:=by rw [hSdef];field_simp
  have hS0:0<=S:=by rw [hSdef];exact div_nonneg hS1 hpos.le
  have hS14:S<=1/4:=by rw [hSdef,div_le_iff₀ hpos];linarith
  rw [hSigS] at hS3 hS4 hB
  have hq3p5:0<256*q^3*(1-q)^5:=by positivity
  have hw3:(1-q)*((1-q)*S*(1+q)-T)<=15/16*q:=by
    have e:240*(q^4*(1-q)^5)-(1+q)*(256*q^3*(1-q)^7*S)+256*(q^3*(1-q)^6)*T
        =256*q^3*(1-q)^5*(15/16*q-(1-q)*((1-q)*S*(1+q)-T)):=by ring
    rw [e] at hS3;linarith [nonneg_of_mul_nonneg_right hS3 hq3p5]
  have hw4:-(15/16*q)<=(1-q)*((1-q)*S*(1+q)-T):=by
    have e:240*(q^4*(1-q)^5)+(1+q)*(256*q^3*(1-q)^7*S)-256*(q^3*(1-q)^6)*T
        =256*q^3*(1-q)^5*(15/16*q+(1-q)*((1-q)*S*(1+q)-T)):=by ring
    rw [e] at hS4;linarith [nonneg_of_mul_nonneg_right hS4 hq3p5]
  obtain ⟨K,hK⟩:∃ K,K=1-(1-q)*q*S:=⟨_,rfl⟩
  obtain ⟨hK15,hη0,hu1a,hu1b,hu2a,hu2b⟩:=sig_part q S T K hq0 hq1 hS0 hS14 hw3 hw4 hK
  have hK0:0<K:=by linarith
  have hKne:K≠0:=hK0.ne'
  obtain ⟨η,hη⟩:∃ η,η=(1-q)*(1-K)/K:=⟨_,rfl⟩
  rw [ <-hη] at hη0 hu1a hu1b hu2a hu2b
  have h1K:1-K=(1-q)*q*S:=by rw [hK];ring
  have hτ:1/(q+q^2*(1-Ep)+(q^3/(1-q)+q^3*Tt/(1-q)^7))=(1-q+η)/q:=by
    have e2:Ep=(SigN+256*q^4*Tt)/(256*q^3*(1-q)^7):=by
      rw [hSN];field_simp;ring
    have hSu:q+q^2*(1-Ep)+(q^3/(1-q)+q^3*Tt/(1-q)^7)=q/(1-q)*K:=by
      rw [e2,hK,hSdef];field_simp;ring
    rw [hSu,hη];field_simp;ring
  rw [hτ]
  have hG:=gam_ge_G3 q D T η hq0 hD0 hu1a hu1b hu2a hu2b
  have hh0:0<=D+T/2:=by linarith
  have hqh:0<=q*(D+T/2):=mul_nonneg hq0.le hh0
  have hu10n:0<=(D+T/2)*((1-q)+q*(D+T/2)):=mul_nonneg hh0 (by linarith)
  have hU0n:-1/2<=((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q:=by
    rw [le_div_iff₀ hq0];linarith
  have hL1:η*(1-q+η)/q=(D+T/2)*((1-q)+q*(D+T/2))
      +((1-q)+2*(q*(D+T/2)))/q*(η-q*(D+T/2))+(η-q*(D+T/2))^2/q:=by
    field_simp;ring
  have hL2:(η*(1+q)-T*q*(1-q+η))/q^2=
      ((D+T/2)*(1+q)-T*((1-q)+q*(D+T/2)))/q+(1+q-T*q)/q^2*(η-q*(D+T/2)):=by
    field_simp;ring
  have hTay:=G3_taylor q D η (q*(D+T/2)) _ _ _ _ _ _ hq0 hD0 hu10n hU0n hu2a hL1 hL2
  rw [ <-hA0,<-hA1d] at hTay
  have hA1':0<=256*(q^2*(1-q)^4)*(32*q^2*(A0-A1*(q*(D+T/2))))
      +32*q^2*((1-q)*q*(A1*((1-q)+q*(D+T/2))-A0))*SNN
      +8192*(q^4*(1-q)^4)*(D+T)^4:=by linarith
  have hA2':0<=32*q^2*((1-q)*q*(A1*((1-q)+q*(D+T/2))-A0))-16*(q^2*(1-q)^3):=by
    linarith
  have hB':0<=256*(q^3*(1-q)^7)*S-q*(1-q)^3*SNN-512*(q^3*(1-q)^4)*(D+T)^4:=by
    linarith
  have hFH:=alg_final q (1-q) S SNN (A0-A1*(q*(D+T/2))) ((1-q)*q*(A1*((1-q)+q*(D+T/2))-A0))
    D T hp0 hq0 hA1' hA2' hB'
  have hMain:(A0+A1*(η-q*(D+T/2)))*K
      =(A0-A1*(q*(D+T/2)))+(1-q)*q*(A1*((1-q)+q*(D+T/2))-A0)*S:=by
    have e:(1-q)*q*(A1*((1-q)+q*(D+T/2))-A0)*S
        =(A1*((1-q)+q*(D+T/2))-A0)*(1-K):=by rw [h1K];ring
    rw [e,hη];field_simp;ring
  have hM0:0<=A0+A1*(η-q*(D+T/2)):=by
    have h:=hFH;rw [ <-hMain] at h
    exact nonneg_of_mul_nonneg_left h hK0
  linarith
theorem chainG (q ν Llo Lhi:ℝ) (hq0:0<q) (hq1:q<1) (hν:0<=ν) (hLhi:0<=Lhi)
    (hB:0<=fPB cR q (1-q) 1 ν Llo Lhi)
    (hS1:0<=fSigN cR q (1-q) 1 ν Llo)
    (hS2:0<=fS2 cR q (1-q) 1 ν Llo)
    (hS3:0<=fS3 cR q (1-q) 1 ν Llo Lhi)
    (hS4:0<=fS4 cR q (1-q) 1 ν Llo Lhi)
    (hA1:0<=fA1N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi))
    (hA2:0<=fA2N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi))
    (hA5:0<=fS5N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi)):
    0<=WCO107534Pi.Gam (1+fD cR ν) q (q^2*(1-fD cR ν*Lhi))
      (1/(q+q^2*(1-fEp cR ν Llo)+WCP107534UG.Tug q (fl cR ν Llo) (fm cR ν Llo))):=by
  have hD0:0<=fD cR ν:=by simp only [fD,cR_eq];push_cast;positivity
  rw [eS2] at hS2;rw [eS3] at hS3;rw [eS4] at hS4;rw [ePB] at hB
  rw [eA1N,eF32,eH32] at hA1;rw [eA2N,eH32] at hA2;rw [eS5] at hA5
  rw [fA0_eq _ _ _ hq0,fA1_eq _ _ _ hq0] at hA1 hA2
  rw [fTug_eq _ _ _ hq1]
  exact chain_abs q (fD cR ν) (fD cR ν*Lhi) (fEp cR ν Llo) _ (fSigN cR q (1-q) 1 ν Llo) _ _ _ hq0 hq1 hD0
    (mul_nonneg hD0 hLhi) (eSigN q ν Llo) hS1 hS2 hS3 hS4 hB hA1 hA2 hA5 rfl rfl
end WCP107534UGF
namespace WCP107534UGF
open Finset WCP107534H8 WCP107534H10b
noncomputable def cf (up:Bool) (k:ℕ):ℤ:=
  Bool.casesOn (motive:=fun _=>ℤ) up (Int.ofNat (2^65/(2*k+1))) (Int.ofNat ((2^65+2*k)/(2*k+1)))
noncomputable def serL (up:Bool):ℕ->List ℤ
  | 0=>[]
  | k+1=>serL up k++[Int.ofNat 0,cf up k]
lemma len_serL (up:Bool):∀ K,(serL up K).length=2*K
  | 0=>rfl
  | k+1=>by simp [serL,len_serL up k];ring
lemma ev_serL (up:Bool) (w:ℝ):∀ K,ev (serL up K) w=∑ k∈range K,(cf up k:ℝ)*w^(2*k+1)
  | 0=>by simp [serL,ev]
  | k+1=>by
    rw [serL,ev_append,ev_serL up w k,len_serL,sum_range_succ]
    simp [ev];ring
lemma cf_lo (k:ℕ):(cf false k:ℝ)<=2^64*(2*(1/(2*(k:ℝ)+1))):=by
  have h:(2^65/(2*k+1))*(2*k+1)<=2^65:=Nat.div_mul_le_self _ _
  have h':((2^65/(2*k+1):ℕ):ℝ)*(2*(k:ℝ)+1)<=2^65:=by exact_mod_cast h
  simp only [cf,Int.ofNat_eq_natCast,Int.cast_natCast]
  rw [show (2:ℝ)^64*(2*(1/(2*(k:ℝ)+1)))=2^65/(2*k+1) by first | (field_simp;ring) | field_simp]
  rw [le_div_iff₀ (by positivity)];exact h'
lemma cf_hi (k:ℕ):2^64*(2*(1/(2*(k:ℝ)+1)))<=(cf true k:ℝ):=by
  have h:2^65<=((2^65+2*k)/(2*k+1))*(2*k+1):=by
    have:=Nat.lt_div_mul_add (a:=2^65+2*k) (b:=2*k+1) (by omega)
    omega
  have h':(2:ℝ)^65<=(((2^65+2*k)/(2*k+1):ℕ):ℝ)*(2*(k:ℝ)+1):=by exact_mod_cast h
  simp only [cf,Int.ofNat_eq_natCast,Int.cast_natCast]
  rw [show (2:ℝ)^64*(2*(1/(2*(k:ℝ)+1)))=2^65/(2*k+1) by first | (field_simp;ring) | field_simp]
  rw [div_le_iff₀ (by positivity)];exact h'
lemma serL_lo (w:ℝ) (hw:0<=w) (K:ℕ):
    ev (serL false K) w/2^64<=∑ k∈range K,2*(1/(2*(k:ℝ)+1))*w^(2*k+1):=by
  rw [ev_serL,div_le_iff₀ (by positivity),sum_mul]
  apply sum_le_sum;intro k _
  have:=cf_lo k
  have hp:0<=w^(2*k+1):=pow_nonneg hw _
  nlinarith
lemma serL_hi (w:ℝ) (hw:0<=w) (K:ℕ):
    ∑ k∈range K,2*(1/(2*(k:ℝ)+1))*w^(2*k+1)<=ev (serL true K) w/2^64:=by
  rw [ev_serL,le_div_iff₀ (by positivity),sum_mul]
  apply sum_le_sum;intro k _
  have:=cf_hi k
  have hp:0<=w^(2*k+1):=pow_nonneg hw _
  nlinarith
noncomputable def hsF (a b:DP) (cs:List ℤ):DP->DP->DP:=
  List.rec (motive:=fun _=>DP->DP->DP) (fun P _=>P)
    (fun c _ ih P A=>ih (b*P+dc c 64*(a*A)) (a*A)) cs
lemma evd_hsF (a b:DP) (s t:ℝ) (hb:evd b s t≠0):∀ (cs:List ℤ) (P A:DP),
    evd (hsF a b cs P A) s t=evd b s t^cs.length*
      (evd P s t+evd A s t*(evd a s t/evd b s t)*(ev cs (evd a s t/evd b s t)/2^64))
  | [],P,A=>by simp [hsF,ev]
  | c::cs,P,A=>by
    have e:hsF a b (c::cs) P A=hsF a b cs (b*P+dc c 64*(a*A)) (a*A):=rfl
    rw [e,evd_hsF a b s t hb cs,evd_add,evd_mul,evd_mul,evd_dc,evd_mul]
    simp only [ev,List.length_cons,pow_succ]
    field_simp
    ring
noncomputable def hser (a b:DP) (cl:List ℤ):DP:=
  List.rec (motive:=fun _=>DP) (dc 0 0) (fun c cs _=>hsF a b cs (dc c 64) (dc 1 0)) cl
lemma evd_hser (a b:DP) (s t:ℝ) (hb:evd b s t≠0) (cl:List ℤ) (hcl:cl≠[]):
    evd (hser a b cl) s t=evd b s t^(cl.length-1)*(ev cl (evd a s t/evd b s t)/2^64):=by
  cases cl with
  | nil=>exact absurd rfl hcl
  | cons c cs=>
    have e:hser a b (c::cs)=hsF a b cs (dc c 64) (dc 1 0):=rfl
    rw [e,evd_hsF a b s t hb,evd_dc,evd_dc]
    simp only [ev,List.length_cons,Nat.add_sub_cancel]
    push_cast;ring
end WCP107534UGF
namespace WCP107534UGF
noncomputable def QB (a b:ℤ):DP:=dc a 8+dc b 8*sV
noncomputable def PQ (a b:ℤ):DP:=dc 1 0-QB a b
noncomputable def LL (l:List ℤ):DP:=List.rec (motive:=fun _=>DP) (dc 0 0) (fun c _ ih=>dc c 24+sV*ih) l
noncomputable def chkBn (B M:ℕ) (Q N L H:DP):Bool:=
  chk B M (fPB dc Q (dc 1 0-Q) (dc 1 0) N L H)&&chk B M (fSigN dc Q (dc 1 0-Q) (dc 1 0) N L)
  &&chk B M (fS2 dc Q (dc 1 0-Q) (dc 1 0) N L)&&chk B M (fS3 dc Q (dc 1 0-Q) (dc 1 0) N L H)
  &&chk B M (fS4 dc Q (dc 1 0-Q) (dc 1 0) N L H)
noncomputable def chkAn (B M:ℕ) (Q Dd H:DP):Bool:=
  chk B M (fA1N dc Q (dc 1 0-Q) (dc 1 0) Dd (Dd*H))&&chk B M (fA2N dc Q (dc 1 0-Q) (dc 1 0) Dd (Dd*H))
  &&chk B M (fS5N dc Q (dc 1 0-Q) (dc 1 0) Dd (Dd*H))
noncomputable def chkLc (B M:ℕ) (Q L H:DP) (K:ℕ) (z:ℤ):Bool:=
  chk B M L&&chk B M (hser (dc 1 0-Q) (dc 1 0+Q) (serL false K)-pw (dc 1 0) (dc 1 0+Q) (2*K-1)*L)
  &&chk B M (pw (dc 1 0) (dc 1 0+Q) (2*K-1)*H-hser (dc 1 0-Q) (dc 1 0+Q) (serL true K)
    -dc z 48*pw (dc 1 0) (dc 1 0+Q) (2*K-1))
end WCP107534UGF
namespace WCP107534UGF
open WCP107534H8
lemma evd_QB (a b:ℤ) (s t:ℝ):evd (QB a b) s t=(a+b*s)/256:=by
  simp only [QB,evd_add,evd_mul,evd_dc,evd_sv];norm_num;ring
lemma evd_PQ (a b:ℤ) (s t:ℝ):evd (PQ a b) s t=1-(a+b*s)/256:=by
  rw [PQ,evd_sub,evd_one,evd_QB]
lemma evd_LL (s t:ℝ):∀ l:List ℤ,evd (LL l) s t=ev l s/2^24
  | []=>by simp [LL,evd_dc,ev]
  | c::cs=>by
    show evd (dc c 24+sV*LL cs) s t=_
    rw [evd_add,evd_mul,evd_dc,evd_sv,evd_LL s t cs];simp only [ev];ring
end WCP107534UGF
namespace WCP107534UGF
theorem box_sound (BB MB BA MA:ℕ) (Q N L H Dd:DP) (s t t':ℝ)
    (hs0:0<s) (hs1:s<=1) (ht0:0<t) (ht1:t<=1) (ht0':0<t') (ht1':t'<=1)
    (hQ:∀ u,evd Q s u=evd Q s t) (hHs:∀ u,evd H s u=evd H s t)
    (cB:chkBn BB MB Q N L H=true) (cA:chkAn BA MA Q Dd H=true):
    let q:=evd Q s t
    let ν:=evd N s t
    let D:=evd Dd s t'
    0<=fPB cR q (1-q) 1 ν (evd L s t) (evd H s t)∧0<=fSigN cR q (1-q) 1 ν (evd L s t)∧
    0<=fS2 cR q (1-q) 1 ν (evd L s t)∧0<=fS3 cR q (1-q) 1 ν (evd L s t) (evd H s t)∧
    0<=fS4 cR q (1-q) 1 ν (evd L s t) (evd H s t)∧
    0<=fA1N cR q (1-q) 1 D (D*evd H s t)∧0<=fA2N cR q (1-q) 1 D (D*evd H s t)∧
    0<=fS5N cR q (1-q) 1 D (D*evd H s t):=by
  intro q ν D
  simp only [chkBn,chkAn,Bool.and_eq_true] at cB cA
  obtain ⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩:=cB
  obtain ⟨⟨c6,c7⟩,c8⟩:=cA
  have hP:∀ u,evd (dc 1 0-Q) s u=1-q:=fun u=>by rw [evd_sub,evd_one,hQ]
  have hO:∀ u,evd (dc 1 0) s u=1:=fun u=>evd_one s u
  have h1:0<=fPB cR (evd Q s t) (evd (dc 1 0-Q) s t) (evd (dc 1 0) s t) ν (evd L s t) (evd H s t):=
    chk_sound _ _ _ c1 s t hs0 hs1 ht0 ht1
  have h2:0<=fSigN cR (evd Q s t) (evd (dc 1 0-Q) s t) (evd (dc 1 0) s t) ν (evd L s t):=
    chk_sound _ _ _ c2 s t hs0 hs1 ht0 ht1
  have h3:0<=fS2 cR (evd Q s t) (evd (dc 1 0-Q) s t) (evd (dc 1 0) s t) ν (evd L s t):=
    chk_sound _ _ _ c3 s t hs0 hs1 ht0 ht1
  have h4:0<=fS3 cR (evd Q s t) (evd (dc 1 0-Q) s t) (evd (dc 1 0) s t) ν (evd L s t) (evd H s t):=
    chk_sound _ _ _ c4 s t hs0 hs1 ht0 ht1
  have h5:0<=fS4 cR (evd Q s t) (evd (dc 1 0-Q) s t) (evd (dc 1 0) s t) ν (evd L s t) (evd H s t):=
    chk_sound _ _ _ c5 s t hs0 hs1 ht0 ht1
  have h6:0<=fA1N cR (evd Q s t') (evd (dc 1 0-Q) s t') (evd (dc 1 0) s t') D (D*evd H s t'):=
    chk_sound _ _ _ c6 s t' hs0 hs1 ht0' ht1'
  have h7:0<=fA2N cR (evd Q s t') (evd (dc 1 0-Q) s t') (evd (dc 1 0) s t') D (D*evd H s t'):=
    chk_sound _ _ _ c7 s t' hs0 hs1 ht0' ht1'
  have h8:0<=fS5N cR (evd Q s t') (evd (dc 1 0-Q) s t') (evd (dc 1 0) s t') D (D*evd H s t'):=
    chk_sound _ _ _ c8 s t' hs0 hs1 ht0' ht1'
  rw [hP,hO] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [hQ t',hHs t'] at h6 h7 h8
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
end WCP107534UGF
namespace WCP107534UGF
open Finset WCP107534H10b
section V
variable {α:Type} [Add α] [Mul α] [Sub α] (c:ℤ->ℕ->α)
def fL1 (ν:α):α:=c 60 0*ν+c 30 0*pw (c 1 0) ν 2+c 20 0*pw (c 1 0) ν 3+c 15 0*pw (c 1 0) ν 4
  +c 12 0*pw (c 1 0) ν 5+c 10 0*pw (c 1 0) ν 6
def fU2 (ν:α):α:=c 120 0*ν+c 120 0*pw (c 1 0) ν 2+c 160 0*pw (c 1 0) ν 3+c 240 0*pw (c 1 0) ν 4
  +c 384 0*pw (c 1 0) ν 5+c 640 0*pw (c 1 0) ν 6
def fdh (ν:α):α:=c 7 0*(c 1 0-c 2 0*ν)*((c 2 0+fD c ν)*fL1 c ν-fU2 c ν)-c 7680 0*pw (c 1 0) ν 7
def fdlo (ν:α):α:=
  c 7 0*(c 1 0-ν)*fU2 c ν-(c 2 0+fdl c ν)*(c 7 0*(c 1 0-ν)*fL1 c ν+c 60 0*pw (c 1 0) ν 7)
def fgg (ν:α):α:=c 420 0*((c 1 0-ν)*ν)-fg c ν*(c 7 0*(c 1 0-ν)*fL1 c ν+c 60 0*pw (c 1 0) ν 7)
end V
noncomputable def Sv:DP:=dc 45 10*sV
set_option maxRecDepth 100000 in
theorem vall:chk 112 10 (fdh dc Sv)=true∧chk 107 10 (fdlo dc Sv)=true∧chk 110 10 (fgg dc Sv)=true:=by decide+kernel
noncomputable def B (t:ℝ):ℝ:=-Real.log (1-t)
lemma B_lo (t:ℝ) (h0:0<=t) (h1:t<1):fL1 cR t/60<=B t:=by
  have h:=nlog_lo t h0 h1 6
  simp only [sum_range_succ,sum_range_zero] at h
  have e:fL1 cR t/60=0+t^(0+1)/((0:ℕ)+1:ℝ)+t^(1+1)/((1:ℕ)+1:ℝ)
      +t^(2+1)/((2:ℕ)+1:ℝ)+t^(3+1)/((3:ℕ)+1:ℝ)+t^(4+1)/((4:ℕ)+1:ℝ)
      +t^(5+1)/((5:ℕ)+1:ℝ):=by
    simp only [fL1,cR_eq,pwR,pwR',pw1R'];push_cast;ring
  rw [e];unfold B;linarith
lemma B_hi (t:ℝ) (h0:0<=t) (h1:t<1):
    B t<=(7*(1-t)*fL1 cR t+60*t^7)/(420*(1-t)):=by
  have h:=nlog_hi t h0 h1 6
  simp only [sum_range_succ,sum_range_zero] at h
  have hp:0<1-t:=by linarith
  have e:(7*(1-t)*fL1 cR t+60*t^7)/(420*(1-t))=0+t^(0+1)/((0:ℕ)+1:ℝ)
      +t^(1+1)/((1:ℕ)+1:ℝ)+t^(2+1)/((2:ℕ)+1:ℝ)+t^(3+1)/((3:ℕ)+1:ℝ)
      +t^(4+1)/((4:ℕ)+1:ℝ)+t^(5+1)/((5:ℕ)+1:ℝ)
      +t^(6+1)/((6:ℕ)+1:ℝ)*(1-t)⁻¹:=by
    simp only [fL1,cR_eq,pwR,pwR',pw1R'];push_cast;field_simp;ring
  rw [e];unfold B;linarith
lemma B2_hi (t:ℝ) (h0:0<=t) (h1:t<1/2):
    B (2*t)<=(7*(1-2*t)*fU2 cR t+7680*t^7)/(420*(1-2*t)):=by
  have h:=nlog_hi (2*t) (by linarith) (by linarith) 6
  simp only [sum_range_succ,sum_range_zero] at h
  have hp:0<1-2*t:=by linarith
  have e:(7*(1-2*t)*fU2 cR t+7680*t^7)/(420*(1-2*t))=0+(2*t)^(0+1)/((0:ℕ)+1:ℝ)
      +(2*t)^(1+1)/((1:ℕ)+1:ℝ)+(2*t)^(2+1)/((2:ℕ)+1:ℝ)+(2*t)^(3+1)/((3:ℕ)+1:ℝ)
      +(2*t)^(4+1)/((4:ℕ)+1:ℝ)+(2*t)^(5+1)/((5:ℕ)+1:ℝ)
      +(2*t)^(6+1)/((6:ℕ)+1:ℝ)*(1-2*t)⁻¹:=by
    simp only [fU2,cR_eq,pwR,pwR',pw1R'];push_cast;field_simp;ring
  rw [e];unfold B;linarith
lemma B2_lo (t:ℝ) (h0:0<=t) (h1:t<1/2):fU2 cR t/60<=B (2*t):=by
  have h:=nlog_lo (2*t) (by linarith) (by linarith) 6
  simp only [sum_range_succ,sum_range_zero] at h
  have e:fU2 cR t/60=0+(2*t)^(0+1)/((0:ℕ)+1:ℝ)+(2*t)^(1+1)/((1:ℕ)+1:ℝ)
      +(2*t)^(2+1)/((2:ℕ)+1:ℝ)+(2*t)^(3+1)/((3:ℕ)+1:ℝ)+(2*t)^(4+1)/((4:ℕ)+1:ℝ)
      +(2*t)^(5+1)/((5:ℕ)+1:ℝ):=by
    simp only [fU2,cR_eq,pwR,pwR',pw1R'];push_cast;ring
  rw [e];unfold B;linarith
end WCP107534UGF
namespace WCP107534UGF
open Finset WCM107534I
lemma evd_Sv (s t:ℝ):evd Sv s t=45/1024*s:=by
  unfold Sv;rw [evd_mul,evd_dc,evd_sv];norm_num
lemma fg_nonneg (ν:ℝ) (h0:0<=ν) (h1:ν<=1):0<=fg cR ν:=by
  simp only [fg,cR_eq];norm_num;nlinarith
lemma vpos {F:DP->DP} {G:ℝ->ℝ} {B M:ℕ} (hFG:∀ s t,evd (F Sv) s t=G (45/1024*s))
    (h:chk B M (F Sv)=true) (ν:ℝ) (h0:0<ν) (h1:ν<=45/1024):0<=G ν:=by
  have:=chk_sound _ _ _ h (ν*1024/45) 1 (by positivity) (by linarith) one_pos le_rfl
  rw [hFG] at this;convert this using 2;ring
lemma Bfacts (ν:ℝ) (h0:0<ν) (h1:ν<=45/1024):
    B (2*ν)<=(2+fD cR ν)*B ν∧(2+fdl cR ν)*B ν<=B (2*ν)∧fg cR ν*B ν<=ν∧ν<=B ν∧0<B ν:=by
  have hdh:=vpos (G:=fdh cR) (fun s t=>by rw [show evd (fdh dc Sv) s t=fdh cR (evd Sv s t) from rfl,evd_Sv]) vall.1 ν h0 h1
  have hdl:=vpos (G:=fdlo cR) (fun s t=>by rw [show evd (fdlo dc Sv) s t=fdlo cR (evd Sv s t) from rfl,evd_Sv]) vall.2.1 ν h0 h1
  have hgg:=vpos (G:=fgg cR) (fun s t=>by rw [show evd (fgg dc Sv) s t=fgg cR (evd Sv s t) from rfl,evd_Sv]) vall.2.2 ν h0 h1
  have hn1:ν<1/2:=by linarith
  have hB1:=B_lo ν h0.le (by linarith)
  have hB2:=B_hi ν h0.le (by linarith)
  have hB3:=B2_hi ν h0.le hn1
  have hB4:=B2_lo ν h0.le hn1
  have hp1:0<1-ν:=by linarith
  have hp2:0<1-2*ν:=by linarith
  have hL1:ν<=fL1 cR ν/60:=by
    simp only [fL1,cR_eq,pwR,pwR',pw1R'];push_cast;nlinarith [pow_pos h0 2,pow_pos h0 3,pow_pos h0 4,pow_pos h0 5,pow_pos h0 6]
  have hD0:0<=2+fD cR ν:=by simp only [fD,cR_eq];push_cast;positivity
  have hdl0:0<=2+fdl cR ν:=by simp only [fdl,cR_eq];push_cast;positivity
  have hg0:0<=fg cR ν:=by simp only [fg,cR_eq];push_cast;nlinarith
  simp only [fdh,fdlo,fgg,cR_eq,pwR,pwR',pw1R'] at hdh hdl hgg
  norm_num at hdh hdl hgg
  refine ⟨?_,?_,?_,by linarith,by linarith⟩
  ·
    have h1':(7*(1-2*ν)*fU2 cR ν+7680*ν^7)/(420*(1-2*ν))<=(2+fD cR ν)*(fL1 cR ν/60):=by
      rw [div_le_iff₀ (by positivity)];nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hB1 hD0]
  · have h2':(2+fdl cR ν)*((7*(1-ν)*fL1 cR ν+60*ν^7)/(420*(1-ν)))<=fU2 cR ν/60:=by
      rw [mul_div_assoc',div_le_iff₀ (by positivity)];nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hB2 hdl0]
  · have h3':fg cR ν*((7*(1-ν)*fL1 cR ν+60*ν^7)/(420*(1-ν)))<=ν:=by
      rw [mul_div_assoc',div_le_iff₀ (by positivity)];nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hB2 hg0]
end WCP107534UGF
namespace WCP107534UGF
open Finset WCM107534I
lemma pos_quad (v:ℝ):0<1-v+v^2/2:=by nlinarith [sq_nonneg (v-1)]
set_option maxHeartbeats 1000000 in
theorem econd_from (x:ℝ) (j:ℕ) (hj:21<=j) (hx0:0<x) (Llo Lhi:ℝ)
    (hLlo0:0<=Llo) (hLlo:Llo<=-Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x))
    (hLhi:-Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x)<=Lhi)
    (hfacts:let q:=((j:ℝ)+1)^x/((j:ℝ)+2)^x
      let ν:=1/((j:ℝ)+2)
      0<=fPB cR q (1-q) 1 ν Llo Lhi∧0<=fSigN cR q (1-q) 1 ν Llo∧
      0<=fS2 cR q (1-q) 1 ν Llo∧0<=fS3 cR q (1-q) 1 ν Llo Lhi∧0<=fS4 cR q (1-q) 1 ν Llo Lhi∧
      0<=fA1N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi)∧0<=fA2N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi)∧
      0<=fS5N cR q (1-q) 1 (fD cR ν) (fD cR ν*Lhi)):
    Econd x j:=by
  obtain ⟨hB,hS1,hS2,hS3,hS4,hA1,hA2,hA5⟩:=hfacts
  have hj0:(0:ℝ)<j:=by exact_mod_cast (show 0<j by omega)
  have hj21:(21:ℝ)<=j:=by exact_mod_cast hj
  set N:ℝ:=(j:ℝ)+2 with hN
  set ν:ℝ:=1/N with hνdef
  have hN0:0<N:=by positivity
  have hν0:0<ν:=by positivity
  have hν1:ν<=45/1024:=by rw [hνdef,div_le_iff₀ hN0];linarith
  have hν23:ν<1/2:=by linarith
  set q:=((j:ℝ)+1)^x/N^x with hqdef
  set a2:=(j:ℝ)^x/N^x with ha2def
  have hcN:0<N^x:=Real.rpow_pos_of_pos hN0 x
  have h1ν:(1:ℝ)-ν=((j:ℝ)+1)/N:=by rw [hνdef];field_simp;ring
  have h2ν:(1:ℝ)-2*ν=(j:ℝ)/N:=by rw [hνdef];field_simp;ring
  have hq_eq:q=(1-ν)^x:=by rw [hqdef,h1ν,Real.div_rpow (by positivity) hN0.le]
  have ha2_eq:a2=(1-2*ν)^x:=by rw [ha2def,h2ν,Real.div_rpow hj0.le hN0.le]
  have hq0:0<q:=by rw [hq_eq];exact Real.rpow_pos_of_pos (by linarith) x
  have ha20:0<a2:=by rw [ha2_eq];exact Real.rpow_pos_of_pos (by linarith) x
  have hq1:q<1:=by
    rw [hq_eq];exact Real.rpow_lt_one (by linarith) (by linarith) hx0
  have hL:-Real.log q=x*B ν:=by
    rw [hq_eq,Real.log_rpow (by linarith)];unfold B;ring
  have hbN:Real.log (((j:ℝ)+2)/((j:ℝ)+1))=B ν:=by
    unfold B;rw [h1ν,<-Real.log_inv,inv_div]
  have hbn:Real.log (((j:ℝ)+1)/j)=B (2*ν)-B ν:=by
    unfold B
    rw [show ((j:ℝ)+1)/j=(1-ν)/(1-2*ν) by rw [h1ν,h2ν];field_simp,
      Real.log_div (by linarith) (by linarith)];ring
  obtain ⟨hBa,hBb,hBg,hBn,hB0⟩:=Bfacts ν hν0 hν1
  set D:=fD cR ν with hDdef
  set dl:=fdl cR ν with hdldef
  have hL0:0<=(-Real.log q):=by rw [hL];positivity
  set d:=(B (2*ν)-B ν)/B ν-1 with hd
  have hdD:d<=D:=by rw [hd,sub_le_iff_le_add,div_le_iff₀ hB0];linarith
  have hddl:dl<=d:=by rw [hd,le_sub_iff_add_le,le_div_iff₀ hB0];linarith
  have hdl0:0<=dl:=by rw [hdldef];simp only [fdl,cR_eq];push_cast;positivity
  have hd0:0<=d:=le_trans hdl0 hddl
  have hBne:B ν≠0:=hB0.ne'
  have ha2q:a2=q^2*Real.exp (-(d*(-Real.log q))):=by
    have e1:d*(-Real.log q)=x*(B (2*ν)-2*B ν):=by
      rw [hd,hL];field_simp;ring
    rw [e1,ha2_eq,hq_eq]
    rw [ <-Real.rpow_natCast,<-Real.rpow_mul (by linarith)]
    rw [Real.rpow_def_of_pos (by linarith),Real.rpow_def_of_pos (by linarith),<-Real.exp_add]
    congr 1;unfold B;push_cast;ring
  have hT:q^2*(1-D*Lhi)<=a2:=by
    rw [ha2q]
    have h1:d*(-Real.log q)<=D*Lhi:=mul_le_mul hdD hLhi hL0 (by linarith)
    have h2:1-d*(-Real.log q)<=Real.exp (-(d*(-Real.log q))):=by linarith [Real.add_one_le_exp (-(d*(-Real.log q)))]
    have h3:0<=q^2:=by positivity
    nlinarith
  have hEp:a2<=q^2*(1-fEp cR ν Llo):=by
    rw [ha2q]
    have ht0:0<=dl*Llo:=mul_nonneg hdl0 hLlo0
    have ht:dl*Llo<=d*(-Real.log q):=mul_le_mul hddl hLlo hLlo0 hd0
    have h1:Real.exp (-(d*(-Real.log q)))<=Real.exp (-(dl*Llo)):=Real.exp_le_exp.mpr (by linarith)
    have h2:=WCP107534UG.exp_neg_le (dl*Llo) ht0
    have e:fEp cR ν Llo=dl*Llo-(dl*Llo)^2/2:=by
      rw [hdldef];simp only [fEp,cR_eq];push_cast;ring
    rw [e]
    have h3:0<=q^2:=by positivity
    have h4:Real.exp (-(d*(-Real.log q)))<=1-(dl*Llo-(dl*Llo)^2/2):=by linarith
    exact mul_le_mul_of_nonneg_left h4 h3
  have hg0:0<=fg cR ν:=fg_nonneg ν hν0.le (by linarith)
  have hl0:0<=fl cR ν Llo:=by simp only [fl,cR_eq];push_cast;positivity
  have hm0:0<=fm cR ν Llo:=by simp only [fm,cR_eq];push_cast;positivity
  have hgν:fg cR ν<=ν/B ν:=by rw [le_div_iff₀ hB0];exact hBg
  have hLx:Llo<=x*B ν:=by rw [ <-hL];exact hLlo
  have hl:fl cR ν Llo<=x/N^2/2:=by
    have e:x/N^2/2=1/2*((x*B ν)*(ν*(ν/B ν))):=by
      have hb:=hBne;rw [hνdef] at hb ⊢;field_simp
    have ef:fl cR ν Llo=1/2*(Llo*(ν*fg cR ν)):=by simp only [fl,cR_eq];norm_num
    rw [e,ef]
    have h1:Llo*(ν*fg cR ν)<=(x*B ν)*(ν*(ν/B ν)):=
      mul_le_mul hLx (mul_le_mul_of_nonneg_left hgν hν0.le) (by positivity) (by positivity)
    linarith
  have hm:fm cR ν Llo<=x/N^3/3:=by
    have e:x/N^3/3=1/3*((x*B ν)*(ν*(ν*(ν/B ν)))):=by
      have hb:=hBne;rw [hνdef] at hb ⊢;field_simp
    have ef:fm cR ν Llo=85/256*(Llo*(ν*(ν*fg cR ν))):=by simp only [fm,cR_eq];norm_num
    rw [e,ef]
    have h1:Llo*(ν*(ν*fg cR ν))<=(x*B ν)*(ν*(ν*(ν/B ν))):=
      mul_le_mul hLx (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgν hν0.le) hν0.le)
        (by positivity) (by positivity)
    have h2:0<=Llo*(ν*(ν*fg cR ν)):=by positivity
    linarith
  set Su:=q+q^2*(1-fEp cR ν Llo)+WCP107534UG.Tug q (fl cR ν Llo) (fm cR ν Llo) with hSu
  have hTug0:0<=WCP107534UG.Tug q (fl cR ν Llo) (fm cR ν Llo):=by
    apply (WCP107534UG.hasSum_T q _ _ hq0.le hq1).nonneg
    intro n
    have:=pos_quad (WCP107534UG.V (fl cR ν Llo) (fm cR ν Llo) n)
    positivity
  have hSuge:q+a2<=Su:=by rw [hSu];linarith
  have hSu0:0<Su:=by linarith
  have hS:σ x (j+1)<=Su*((j:ℝ)+2)^x:=by
    have h:=WCP107534UG.S_ug x hx0 j (by omega) _ _ hl0 hm0 hl hm
    have h2:(((j:ℝ)+1)^x/((j:ℝ)+2)^x+(j:ℝ)^x/((j:ℝ)+2)^x
        +WCP107534UG.Tug (((j:ℝ)+1)^x/((j:ℝ)+2)^x) (fl cR ν Llo) (fm cR ν Llo))<=Su:=by
      rw [hSu];linarith
    calc σ x (j+1)<=_:=h
      _<=Su*((j:ℝ)+2)^x:=mul_le_mul_of_nonneg_right h2 hcN.le
  have hG:=chainG q ν Llo Lhi hq0 hq1 hν0.le (le_trans hL0 hLhi) hB hS1 hS2 hS3 hS4 hA1 hA2 hA5
  have hβ:Real.log (((j:ℝ)+1)/j)/Real.log (((j:ℝ)+2)/((j:ℝ)+1))<=1+D:=by
    rw [hbn,hbN,div_le_iff₀ hB0];linarith
  have hτ0:0<=1/Su:=by positivity
  have hY:0<=1-q*(1/Su):=by
    rw [show 1-q*(1/Su)=(Su-q)/Su by field_simp];exact div_nonneg (by linarith) hSu0.le
  have hG2:=le_trans hG (WCO107534Pi.Gam_mono _ _ q a2 (q^2*(1-D*Lhi)) (1/Su) hq0.le hτ0 hY hβ hT)
  have hbNp:0<Real.log (((j:ℝ)+2)/((j:ℝ)+1)):=by rw [hbN];exact hB0
  have hbn0:0<=Real.log (((j:ℝ)+1)/j):=Real.log_nonneg (by rw [le_div_iff₀ hj0];linarith)
  have hU:=WCO107534Pi.hU_of_Gam_Su _ _ q a2 Su hbNp hbn0 hq0 ha20 hSuge hG2
  exact WCN107534E.econd_of_Sup x j (by omega) Su hS hU
end WCP107534UGF
namespace WCP107534UGF
open Finset WCM107534I WCP107534H8
theorem lcert (B M:ℕ) (Q L H:DP) (K:ℕ) (hK:0<K) (τ:ℝ) (s t:ℝ) (hs0:0<s) (hs1:s<=1) (ht0:0<t) (ht1:t<=1)
    (q:ℝ) (hQ:evd Q s t=q) (hq0:0<q) (hq1:q<1)
    (htau:2*(1/(2*(K:ℝ)+1))*((1-q)/(1+q))^(2*K+1)*(1-((1-q)/(1+q))^2)⁻¹<=τ)
    (z:ℤ) (hze:(z:ℝ)/2^48=τ)
    (c2 :chk B M (pw (dc 1 0) (dc 1 0+Q) (2*K-1)*H-hser (dc 1 0-Q) (dc 1 0+Q) (serL true K)
        -dc z 48*pw (dc 1 0) (dc 1 0+Q) (2*K-1))=true)
    (c1:chk B M (hser (dc 1 0-Q) (dc 1 0+Q) (serL false K)-pw (dc 1 0) (dc 1 0+Q) (2*K-1)*L)=true):
    evd L s t<=-Real.log q∧-Real.log q<=evd H s t:=by
  set w:=(1-q)/(1+q) with hw
  have hb:evd (dc 1 0+Q) s t=1+q:=by rw [evd_add,evd_one,hQ]
  have ha:evd (dc 1 0-Q) s t=1-q:=by rw [evd_sub,evd_one,hQ]
  have hb0:(1:ℝ)+q≠0:=by linarith
  have hw0:0<=w:=by rw [hw];apply div_nonneg<;>linarith
  have hw1:w<1:=by rw [hw,div_lt_one (by linarith)];linarith
  have hlog:Real.log (1+w)-Real.log (1-w)=-Real.log q:=by
    have e1:1+w=2/(1+q):=by rw [hw];field_simp;ring
    have e2:1-w=2*q/(1+q):=by rw [hw];field_simp;ring
    rw [e1,e2,<-Real.log_div (by positivity) (by positivity)]
    rw [show 2/(1+q)/(2*q/(1+q))=q⁻¹ by field_simp,Real.log_inv]
  have hne:serL false K≠[]:=by
    intro h;have:=len_serL false K;rw [h] at this;simp at this;omega
  have hne':serL true K≠[]:=by
    intro h;have:=len_serL true K;rw [h] at this;simp at this;omega
  have hlen:(serL false K).length-1=2*K-1:=by rw [len_serL]
  have hlen':(serL true K).length-1=2*K-1:=by rw [len_serL]
  have hbn:0<(1+q)^(2*K-1):=by positivity
  constructor
  · have h:=chk_sound _ _ _ c1 s t hs0 hs1 ht0 ht1
    rw [evd_sub,evd_hser _ _ s t (by rw [hb];exact hb0) _ hne,evd_mul,evd_pw1,hb,ha,hlen,<-hw] at h
    have h2:evd L s t<=ev (serL false K) w/2^64:=by
      have:0<=(1+q)^(2*K-1)*(ev (serL false K) w/2^64-evd L s t):=by linarith
      nlinarith [nonneg_of_mul_nonneg_right this hbn]
    linarith [serL_lo w hw0 K,at_lo w hw0 hw1 K]
  · have h:=chk_sound _ _ _ c2 s t hs0 hs1 ht0 ht1
    rw [evd_sub,evd_sub,evd_mul,evd_pw1,evd_hser _ _ s t (by rw [hb];exact hb0) _ hne',evd_mul,evd_dc,evd_pw1,
      hb,ha,hlen',<-hw,hze] at h
    have h2:ev (serL true K) w/2^64+τ<=evd H s t:=by
      have:0<=(1+q)^(2*K-1)*(evd H s t-ev (serL true K) w/2^64-τ):=by linarith
      nlinarith [nonneg_of_mul_nonneg_right this hbn]
    linarith [serL_hi w hw0 K,at_hi w hw0 hw1 K]
lemma tail_mono (K:ℕ) (q qa:ℝ) (hqa:0<qa) (hq:qa<=q) (hq1:q<1):
    2*(1/(2*(K:ℝ)+1))*((1-q)/(1+q))^(2*K+1)*(1-((1-q)/(1+q))^2)⁻¹<=
    2*(1/(2*(K:ℝ)+1))*((1-qa)/(1+qa))^(2*K+1)*(1-((1-qa)/(1+qa))^2)⁻¹:=by
  have hw:(1-q)/(1+q)<=(1-qa)/(1+qa):=by
    rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
  have hw0:0<=(1-q)/(1+q):=div_nonneg (by linarith) (by linarith)
  have hwa1:(1-qa)/(1+qa)<1:=by rw [div_lt_one (by linarith)];linarith
  have h1:((1-q)/(1+q))^(2*K+1)<=((1-qa)/(1+qa))^(2*K+1):=pow_le_pow_left₀ hw0 hw _
  have h2:((1-q)/(1+q))^2<=((1-qa)/(1+qa))^2:=pow_le_pow_left₀ hw0 hw _
  have h3:0<1-((1-qa)/(1+qa))^2:=by nlinarith
  have h4:(1-((1-q)/(1+q))^2)⁻¹<=(1-((1-qa)/(1+qa))^2)⁻¹:=
    inv_anti₀ h3 (by linarith)
  have h5:0<2*(1/(2*(K:ℝ)+1)):=by positivity
  have hwa0:0<=(1-qa)/(1+qa):=div_nonneg (by linarith) (by linarith)
  have h6:0<=(1-((1-q)/(1+q))^2)⁻¹:=inv_nonneg.mpr (by nlinarith)
  apply mul_le_mul (mul_le_mul_of_nonneg_left h1 h5.le) h4 h6 (mul_nonneg h5.le (pow_nonneg hwa0 _))
end WCP107534UGF
namespace WCP107534UGF
open Finset WCM107534I
lemma theta_reg (x:ℝ) (j:ℕ) (hj:21<=j) (hx0:0<x)
    (hθ:40/((j:ℝ)+2)<=(x/((j:ℝ)+2))^3):
    40*(1/((j:ℝ)+2))<=(-Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x))^3:=by
  have hN0:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hν0:0<1/((j:ℝ)+2):=by positivity
  have hj21:(21:ℝ)<=j:=by exact_mod_cast hj
  have hν1:1/((j:ℝ)+2)<=45/1024:=by rw [div_le_iff₀ hN0];linarith
  obtain ⟨_,_,_,hBn,_⟩:=Bfacts _ hν0 hν1
  have h1ν:(1:ℝ)-1/((j:ℝ)+2)=((j:ℝ)+1)/((j:ℝ)+2):=by field_simp;ring
  have hL:-Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x)=x*B (1/((j:ℝ)+2)):=by
    rw [ <-Real.div_rpow (by positivity) hN0.le,<-h1ν,Real.log_rpow (by rw [h1ν];positivity)];unfold B;ring
  rw [hL]
  have h2:x/((j:ℝ)+2)<=x*B (1/((j:ℝ)+2)):=by
    rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left hBn hx0.le
  have h3:(x/((j:ℝ)+2))^3<=(x*B (1/((j:ℝ)+2)))^3:=pow_le_pow_left₀ (by positivity) h2 3
  have:40/((j:ℝ)+2)=40*(1/((j:ℝ)+2)):=by ring
  linarith
lemma hF_one (s u:ℝ):evd (dc 1 0) s u=evd (dc 1 0) s 1∧0<evd (dc 1 0) s 1∧evd (dc 1 0) s 1<=1:=by
  rw [evd_one,evd_one];norm_num
lemma hF_rho (qa h:ℕ) (hqh:qa+h<=256) (s u:ℝ) (hs0:0<s) (hq:(qa+h*s)/256<1):
    evd (pw (dc 1 0) (PQ qa h) 3) s u=evd (pw (dc 1 0) (PQ qa h) 3) s 1∧0<evd (pw (dc 1 0) (PQ qa h) 3) s 1∧
    evd (pw (dc 1 0) (PQ qa h) 3) s 1<=(1-(qa:ℝ)/256)^3:=by
  rw [evd_pw1,evd_pw1,evd_PQ,evd_PQ];push_cast
  refine ⟨rfl,by apply pow_pos;linarith,pow_le_pow_left₀ (by linarith) ?_ 3⟩
  have:(0:ℝ)<=h*s:=by positivity
  linarith
lemma reg_chk (BR MR tn te:ℕ) (c:ℤ) (hc:(c:ℝ)=40*tn) (F H:DP)
    (hk:chk BR MR (dc c te*F-H*H*H)=true) (s:ℝ) (hs0:0<s) (hs1:s<=1):
    evd H s 1^3<=40*((tn:ℝ)/2^te)*evd F s 1∨(45:ℝ)/1024<=(tn:ℝ)/2^te*evd F s 1:=by
  left
  have h:=chk_sound _ _ _ hk s 1 hs0 hs1 one_pos le_rfl
  rw [evd_sub,evd_mul,evd_mul,evd_mul,evd_dc,hc] at h
  have e:40*(tn:ℝ)/2^te*evd F s 1=40*((tn:ℝ)/2^te)*evd F s 1:=by ring
  nlinarith
set_option maxHeartbeats 1000000 in
theorem econd_box (qa h tn te dn BB MB BA MA:ℕ) (F L H:DP) (fm:ℝ) (hh:0<h) (hqa:0<qa)
    (hF:∀ s u:ℝ,0<s->(qa+h*s)/256<1->
      evd F s u=evd F s 1∧0<evd F s 1∧evd F s 1<=fm)
    (hLr:∀ s u,evd L s u=evd L s 1) (hHr:∀ s u,evd H s u=evd H s 1)
    (cB:chkBn BB MB (QB qa h) (dc tn te*tV*F) L H=true)
    (cA:chkAn BA MA (QB qa h) (dc dn 12*tV*F) H=true)
    (hreg:∀ s:ℝ,0<s->s<=1->
      evd H s 1^3<=40*((tn:ℝ)/2^te)*evd F s 1∨(45:ℝ)/1024<=(tn:ℝ)/2^te*evd F s 1)
    (hDb:(tn:ℝ)/2^te*(1+105/64*((tn:ℝ)/2^te)*fm)<=(dn:ℝ)/2^12)
    (x:ℝ) (j:ℕ) (hj:21<=j) (hx0:0<x) (hθ:40/((j:ℝ)+2)<=(x/((j:ℝ)+2))^3)
    (hq1:(qa:ℝ)/256<((j:ℝ)+1)^x/((j:ℝ)+2)^x)
    (hq2:((j:ℝ)+1)^x/((j:ℝ)+2)^x<=((qa:ℝ)+h)/256)
    (hLb:∀ s:ℝ,0<s->s<=1->(qa+h*s)/256=((j:ℝ)+1)^x/((j:ℝ)+2)^x->
      0<=evd L s 1∧evd L s 1<=-Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x)∧
      -Real.log (((j:ℝ)+1)^x/((j:ℝ)+2)^x)<=evd H s 1):Econd x j:=by
  set q:=((j:ℝ)+1)^x/((j:ℝ)+2)^x with hqdef
  set ν:=1/((j:ℝ)+2) with hνdef
  have hN0:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hν0:0<ν:=by positivity
  have hj21:(21:ℝ)<=j:=by exact_mod_cast hj
  have hν23:ν<=45/1024:=by rw [hνdef,div_le_iff₀ hN0];linarith
  have hqa0:(0:ℝ)<qa:=by exact_mod_cast hqa
  have hh0:(0:ℝ)<h:=by exact_mod_cast hh
  have hq0:0<q:=by linarith [div_pos hqa0 (by norm_num:(0:ℝ)<256)]
  have hq1':q<1:=by
    rw [hqdef,div_lt_one (Real.rpow_pos_of_pos hN0 x)]
    exact Real.rpow_lt_rpow (by positivity) (by linarith) hx0
  set s:=(256*q-qa)/h with hsdef
  have hs0:0<s:=by rw [hsdef];apply div_pos _ hh0;linarith
  have hs1:s<=1:=by rw [hsdef,div_le_one hh0];linarith
  have hqs:(qa+h*s)/256=q:=by rw [hsdef];field_simp;ring
  have hQ:∀ u,evd (QB qa h) s u=q:=by intro u;rw [evd_QB];push_cast;exact hqs
  obtain ⟨hFt,hF0,hFm⟩:=hF s 1 hs0 (by rw [hqs];exact hq1')
  have hFr:∀ u,evd F s u=evd F s 1:=fun u=>(hF s u hs0 (by rw [hqs];exact hq1')).1
  obtain ⟨hLlo0,hLlo,hLhi⟩:=hLb s hs0 hs1 hqs
  set f:=evd F s 1 with hfdef
  set tb:=(tn:ℝ)/2^te with htb
  have hreg2:=theta_reg x j hj hx0 hθ
  rw [ <-hqdef,<-hνdef] at hreg2
  have hνb:ν<=tb*f:=by
    rcases hreg s hs0 hs1 with hr | hr
    · have hL0:0<=-Real.log q:=by linarith
      have h4:(-Real.log q)^3<=evd H s 1^3:=pow_le_pow_left₀ hL0 hLhi 3
      nlinarith
    ·linarith
  have htb0:0<tb*f:=lt_of_lt_of_le hν0 hνb
  have htn0:0<tb:=by by_contra hc;push Not at hc;nlinarith
  set t:=ν/(tb*f) with htdef
  have ht0:0<t:=div_pos hν0 htb0
  have ht1:t<=1:=by rw [htdef,div_le_one htb0];exact hνb
  have hN:evd (dc tn te*tV*F) s t=ν:=by
    rw [evd_mul,evd_mul,evd_dc,evd_tv,hFr t,htdef];push_cast;rw [ <-htb];field_simp
  set D:=fD cR ν with hDdef
  have hD0:0<D:=by rw [hDdef];simp only [fD,cR_eq];push_cast;positivity
  have hDle:D<=(dn:ℝ)/2^12*f:=by
    have e1:D=ν*(1+105/64*ν):=by rw [hDdef];simp only [fD,cR_eq];push_cast;ring
    have h5:ν<=tb*fm:=le_trans hνb (mul_le_mul_of_nonneg_left hFm htn0.le)
    have h6:1+105/64*ν<=1+105/64*tb*fm:=by nlinarith
    rw [e1]
    calc ν*(1+105/64*ν)<=(tb*f)*(1+105/64*tb*fm):=mul_le_mul hνb h6 (by positivity) htb0.le
      _=tb*(1+105/64*tb*fm)*f:=by ring
      _<=(dn:ℝ)/2^12*f:=mul_le_mul_of_nonneg_right hDb hF0.le
  have hdb0:(0:ℝ)<(dn:ℝ)/2^12*f:=lt_of_lt_of_le hD0 hDle
  set t':=D/((dn:ℝ)/2^12*f) with ht'def
  have ht'0:0<t':=div_pos hD0 hdb0
  have ht'1:t'<=1:=by rw [ht'def,div_le_one hdb0];exact hDle
  have hdn:(dn:ℝ)≠0:=by intro h0;rw [h0] at hdb0;simp at hdb0
  have hDv:evd (dc dn 12*tV*F) s t'=D:=by
    rw [evd_mul,evd_mul,evd_dc,evd_tv,hFr t',ht'def];push_cast;field_simp
  have hbox:=box_sound BB MB BA MA (QB qa h) _ L H _ s t t' hs0 hs1 ht0 ht1 ht'0 ht'1
    (fun u=>by rw [hQ u,hQ t]) (fun u=>by rw [hHr s u,hHr s t]) cB cA
  simp only [hQ t,hN,hDv,hLr s t,hHr s t] at hbox
  exact econd_from x j hj hx0 _ _ hLlo0 hLlo hLhi hbox
end WCP107534UGF
namespace WCP107534UGF
open WCM107534I WCP107534H8
lemma lb_series (qa h K BL ML:ℕ) (lo hi:List ℤ) (z:ℤ) (hK:0<K) (hqab:qa+h<256) (hqa:0<qa)
    (cL:chkLc BL ML (QB qa h) (LL lo) (LL hi) K z=true)
    (htau:2*(1/(2*(K:ℝ)+1))*((1-(qa:ℝ)/256)/(1+(qa:ℝ)/256))^(2*K+1)
        *(1-((1-(qa:ℝ)/256)/(1+(qa:ℝ)/256))^2)⁻¹<=(z:ℝ)/2^48)
    (q s:ℝ) (hs0:0<s) (hs1:s<=1) (hqs:(qa+h*s)/256=q):
    0<=evd (LL lo) s 1∧evd (LL lo) s 1<=-Real.log q∧-Real.log q<=evd (LL hi) s 1:=by
  simp only [chkLc,Bool.and_eq_true] at cL
  obtain ⟨⟨cL0,cL1⟩,cL2⟩:=cL
  have hqab':(qa:ℝ)+h<256:=by exact_mod_cast hqab
  have hh0:(0:ℝ)<=h:=Nat.cast_nonneg h
  have hqa0:(0:ℝ)<=qa:=Nat.cast_nonneg qa
  have hq1:q<1:=by rw [ <-hqs,div_lt_one (by norm_num)];nlinarith
  have hqq:(qa:ℝ)/256<=q:=by rw [ <-hqs];apply div_le_div_of_nonneg_right _ (by norm_num);nlinarith
  have hQ:evd (QB qa h) s 1=q:=by rw [evd_QB];push_cast;exact hqs
  have hqa1:(0:ℝ)<qa:=by exact_mod_cast hqa
  have hq0:0<q:=lt_of_lt_of_le (by positivity) hqq
  have htau':=le_trans (tail_mono K q ((qa:ℝ)/256) (by positivity) hqq hq1) htau
  obtain ⟨h1,h2⟩:=lcert BL ML (QB qa h) (LL lo) (LL hi) K hK _ s 1 hs0 hs1 one_pos le_rfl q hQ hq0 hq1
    htau' z rfl cL2 cL1
  exact ⟨chk_sound _ _ _ cL0 s 1 hs0 hs1 one_pos le_rfl,h1,h2⟩
end WCP107534UGF
namespace WCP107534UGF
lemma q_low (x:ℝ) (j:ℕ) (hj:21<=j) (hx0:0<x) (hxN:x<3*((j:ℝ)+2)):
    (10:ℝ)/256<((j:ℝ)+1)^x/((j:ℝ)+2)^x:=by
  have hN0:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hj21:(21:ℝ)<=j:=by exact_mod_cast hj
  have hr0:(0:ℝ)<((j:ℝ)+1)/((j:ℝ)+2):=by positivity
  rw [ <-Real.div_rpow (by positivity) hN0.le,Real.rpow_def_of_pos hr0]
  have hlog:-(1/((j:ℝ)+1))<=Real.log (((j:ℝ)+1)/((j:ℝ)+2)):=by
    have h:=Real.one_sub_inv_le_log_of_pos hr0
    have e:1-(((j:ℝ)+1)/((j:ℝ)+2))⁻¹=-(1/((j:ℝ)+1)):=by field_simp;ring
    linarith
  have hneg:Real.log (((j:ℝ)+1)/((j:ℝ)+2))<=0:=
    Real.log_nonpos hr0.le (by rw [div_le_one hN0];linarith)
  have h1:-(3137/1000:ℝ)<=Real.log (((j:ℝ)+1)/((j:ℝ)+2))*x:=by
    have h2:Real.log (((j:ℝ)+1)/((j:ℝ)+2))*(3*((j:ℝ)+2))
         <=Real.log (((j:ℝ)+1)/((j:ℝ)+2))*x:=mul_le_mul_of_nonpos_left hxN.le hneg
    have h3:-(1/((j:ℝ)+1))*(3*((j:ℝ)+2))<=Real.log (((j:ℝ)+1)/((j:ℝ)+2))*(3*((j:ℝ)+2)):=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have h4:-(3137/1000:ℝ)<=-(1/((j:ℝ)+1))*(3*((j:ℝ)+2)):=by
      rw [show-(1/((j:ℝ)+1))*(3*((j:ℝ)+2))=-(3*((j:ℝ)+2)/((j:ℝ)+1)) by ring,
        neg_le_neg_iff,div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have he :Real.exp (3137/1000)<256/10:=by
    have e1:Real.exp (3137/1000)=Real.exp 1^3*Real.exp (137/1000):=by
      rw [ <-Real.exp_nat_mul,<-Real.exp_add];norm_num
    have h5:=Real.exp_one_lt_d9
    have h6:=Real.exp_bound_div_one_sub_of_interval' (x:=137/1000) (by norm_num) (by norm_num)
    have h7:Real.exp 1^3<(2.7182818286:ℝ)^3:=pow_lt_pow_left₀ h5 (Real.exp_pos 1).le (by norm_num)
    rw [e1]
    have h8:0<Real.exp (137/1000):=Real.exp_pos _
    calc Real.exp 1^3*Real.exp (137/1000)<(2.7182818286:ℝ)^3*(1/(1-137/1000)):=by
          apply mul_lt_mul'' h7 h6 (by positivity) h8.le
      _<256/10:=by norm_num
  have h9:Real.exp (-(3137/1000))<=Real.exp (Real.log (((j:ℝ)+1)/((j:ℝ)+2))*x):=Real.exp_le_exp.mpr h1
  have h10:(10:ℝ)/256<Real.exp (-(3137/1000)):=by
    rw [Real.exp_neg,lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    calc Real.exp (3137/1000)<256/10:=he
      _=((10:ℝ)/256)⁻¹:=by norm_num
  linarith
end WCP107534UGF
namespace WCP107534UGF
open WCM107534I WCP107534H8 WCP107534H10b
noncomputable def Lc:DP:=dc 1099511627776 40*pw (dc 1 0) (PQ 230 26) 1+dc 549755813888 40*pw (dc 1 0) (PQ 230 26) 2+dc 366503875925 40*pw (dc 1 0) (PQ 230 26) 3+dc 274877906944 40*pw (dc 1 0) (PQ 230 26) 4
noncomputable def Hc:DP:=dc 1099511627776 40*pw (dc 1 0) (PQ 230 26) 1+dc 549755813888 40*pw (dc 1 0) (PQ 230 26) 2+dc 6224591 24*pw (dc 1 0) (PQ 230 26) 3
lemma lb_corner (s:ℝ) (hs0:0<s) (hs1:s<=1) (q:ℝ) (hqs:((230:ℕ)+((26:ℕ):ℝ)*s)/256=q):
    0<=evd Lc s 1∧evd Lc s 1<=-Real.log q∧-Real.log q<=evd Hc s 1:=by
  have hP:evd (PQ 230 26) s 1=1-q:=by rw [evd_PQ];push_cast at hqs ⊢;rw [ <-hqs]
  simp only [Lc,Hc,evd_add,evd_mul,evd_dc,evd_pw1,hP]
  push_cast at hqs
  have hq1:q<=1:=by rw [ <-hqs];linarith
  have hqlo:(230:ℝ)/256<q:=by rw [ <-hqs];nlinarith
  set p:=1-q with hp
  have hp0:0<=p:=by linarith
  have hp1:p<1:=by linarith
  have hlo:=nlog_lo p hp0 hp1 4
  have hhi:=nlog_hi p hp0 hp1 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hlo hhi
  rw [show (1:ℝ)-p=q by rw [hp];ring] at hlo hhi
  have hp2:=pow_nonneg hp0 2;have hp3:=pow_nonneg hp0 3;have hp4:=pow_nonneg hp0 4
  have hpinv:q⁻¹<=(256/230:ℝ):=by rw [inv_le_comm₀ (by linarith) (by norm_num),inv_div];linarith
  have hq3:p^3/3*q⁻¹<=p^3/3*(256/230:ℝ):=mul_le_mul_of_nonneg_left hpinv (by positivity)
  refine ⟨by positivity,?_,?_⟩
  ·push_cast at hlo ⊢;norm_num at hlo ⊢;nlinarith
  ·push_cast at hhi ⊢;norm_num at hhi hq3 ⊢;nlinarith [hq3]
set_option maxRecDepth 100000 in
theorem k0:chkBn 645 44 (QB 230 26) (dc 31 10*tV*(pw (dc 1 0) (PQ 230 26) 3)) Lc Hc=true∧chkAn 1025 67 (QB 230 26) (dc 125 12*tV*(pw (dc 1 0) (PQ 230 26) 3)) Hc=true∧chk 187 10 (dc 1240 10*(pw (dc 1 0) (PQ 230 26) 3)-Hc*Hc*Hc)=true:=by decide+kernel
noncomputable def lo1:List ℤ:=[7267677,-6468209,1246192,-318002,87341,-21407,3189]
noncomputable def hi1:List ℤ:=[7271958,-6441018,1159727,-188861]
set_option maxRecDepth 100000 in
theorem k1:chkBn 484 50 (QB 166 64) (dc 3 6*tV*(pw (dc 1 0) (PQ 166 64) 3)) (LL lo1) (LL hi1)=true∧chkAn 741 76 (QB 166 64) (dc 193 12*tV*(pw (dc 1 0) (PQ 166 64) 3)) (LL hi1)=true∧chkLc 655 67 (QB 166 64) (LL lo1) (LL hi1) 30 1=true∧chk 89 13 (dc 120 6*(pw (dc 1 0) (PQ 166 64) 3)-(LL hi1)*(LL hi1)*(LL hi1))=true:=by decide+kernel
noncomputable def lo2:List ℤ:=[15437405,-10524929,3290223,-1337255,551199,-182966,33190]
noncomputable def hi2:List ℤ:=[15474394,-10383518,2827488,-609290]
set_option maxRecDepth 100000 in
theorem k2:chkBn 507 50 (QB 102 64) (dc 47 9*tV*(pw (dc 1 0) (PQ 102 64) 3)) (LL lo2) (LL hi2)=true∧chkAn 738 76 (QB 102 64) (dc 389 12*tV*(pw (dc 1 0) (PQ 102 64) 3)) (LL hi2)=true∧chkLc 642 67 (QB 102 64) (LL lo2) (LL hi2) 30 1=true∧chk 89 13 (dc 1880 9*(pw (dc 1 0) (PQ 102 64) 3)-(LL hi2)*(LL hi2)*(LL hi2))=true:=by decide+kernel
noncomputable def lo3:List ℤ:=[18497318,-3355442,335532,-44700,6629,-970,101]
noncomputable def hi3:List ℤ:=[18497557,-3352922,327730,-33613]
set_option maxRecDepth 100000 in
theorem k3:chkBn 496 50 (QB 85 17) (dc 29 8*tV*(pw (dc 1 0) (PQ 85 17) 3)) (LL lo3) (LL hi3)=true∧chkAn 735 76 (QB 85 17) (dc 490 12*tV*(pw (dc 1 0) (PQ 85 17) 3)) (LL hi3)=true∧chkLc 633 67 (QB 85 17) (LL lo3) (LL hi3) 30 1=true∧chk 89 13 (dc 1160 8*(pw (dc 1 0) (PQ 85 17) 3)-(LL hi3)*(LL hi3)*(LL hi3))=true:=by decide+kernel
noncomputable def lo4:List ℤ:=[19306016,-828505,20456,-674,24,-1,0]
noncomputable def hi4:List ℤ:=[19306019,-828492,20422,-625]
set_option maxRecDepth 100000 in
theorem k4:chkBn 267 26 (QB 81 4) (dc 5 7*tV*(dc 1 0)) (LL lo4) (LL hi4)=true∧chkAn 487 49 (QB 81 4) (dc 171 12*tV*(dc 1 0)) (LL hi4)=true∧chkLc 630 67 (QB 81 4) (LL lo4) (LL hi4) 30 1=true∧chk 87 13 (dc 200 7*(dc 1 0)-(LL hi4)*(LL hi4)*(LL hi4))=true:=by decide+kernel
noncomputable def lo5:List ℤ:=[19725468,-424740,5376,-91,1,-1,0]
noncomputable def hi5:List ℤ:=[19725471,-424738,5374,-87]
set_option maxRecDepth 100000 in
theorem k5:chkBn 283 26 (QB 79 2) (dc 21 9*tV*(dc 1 0)) (LL lo5) (LL hi5)=true∧chkAn 487 49 (QB 79 2) (dc 180 12*tV*(dc 1 0)) (LL hi5)=true∧chkLc 629 67 (QB 79 2) (LL lo5) (LL hi5) 30 1=true∧chk 87 13 (dc 840 9*(dc 1 0)-(LL hi5)*(LL hi5)*(LL hi5))=true:=by decide+kernel
noncomputable def lo6:List ℤ:=[23522370,-4260872,541010,-91426,17065,-3049,366]
noncomputable def hi6:List ℤ:=[23523049,-4254784,522005,-64000]
set_option maxRecDepth 100000 in
theorem k6:chkBn 291 26 (QB 63 16) (dc 45 10*tV*(dc 1 0)) (LL lo6) (LL hi6)=true∧chkAn 487 49 (QB 63 16) (dc 193 12*tV*(dc 1 0)) (LL hi6)=true∧chkLc 627 67 (QB 63 16) (LL lo6) (LL hi6) 30 1=true:=by decide+kernel
noncomputable def lo7:List ℤ:=[35387680,-17291462,8762894,-5491278,3173107,-1326528,278536]
noncomputable def hi7:List ℤ:=[35728992,-16635174,6536171,-1765041]
set_option maxRecDepth 100000 in
theorem k7:chkBn 289 26 (QB 31 32) (dc 45 10*tV*(dc 1 0)) (LL lo7) (LL hi7)=true∧chkAn 484 49 (QB 31 32) (dc 193 12*tV*(dc 1 0)) (LL hi7)=true∧chkLc 621 67 (QB 31 32) (LL lo7) (LL hi7) 30 8542402=true:=by decide+kernel
noncomputable def lo8:List ℤ:=[47556674,-17864008,9337330,-6006081,3537266,-1497351,316899]
noncomputable def hi8:List ℤ:=[47956756,-17142627,6883527,-1882673]
set_option maxRecDepth 100000 in
theorem k8:chkBn 285 26 (QB 15 16) (dc 45 10*tV*(dc 1 0)) (LL lo8) (LL hi8)=true∧chkAn 480 49 (QB 15 16) (dc 193 12*tV*(dc 1 0)) (LL hi8)=true∧chkLc 614 67 (QB 15 16) (LL lo8) (LL hi8) 30 34403305527=true:=by decide+kernel
noncomputable def lo9:List ℤ:=[54369149,-8388072,2093796,-687195,236223,-68720,11453]
noncomputable def hi9:List ℤ:=[54447267,-8321499,1879049,-357913]
set_option maxRecDepth 100000 in
theorem k9:chkBn 282 26 (QB 10 5) (dc 45 10*tV*(dc 1 0)) (LL lo9) (LL hi9)=true∧chkAn 477 49 (QB 10 5) (dc 193 12*tV*(dc 1 0)) (LL hi9)=true∧chkLc 611 67 (QB 10 5) (LL lo9) (LL hi9) 30 541832396181=true:=by decide+kernel
theorem slot_main (x:ℝ) (j:ℕ) (hj:21<=j) (hx3:3<=x) (hxN:x<3*((j:ℝ)+2))
    (hθ:40/((j:ℝ)+2)<=(x/((j:ℝ)+2))^3):Econd x j:=by
  have hx0:0<x:=by linarith
  have hlow:=q_low x j hj hx0 hxN
  have hN0:(0:ℝ)<(j:ℝ)+2:=by positivity
  have hqone:((j:ℝ)+1)^x/((j:ℝ)+2)^x<1:=by
    rw [div_lt_one (Real.rpow_pos_of_pos hN0 x)];exact Real.rpow_lt_rpow (by positivity) (by linarith) hx0
  rcases lt_or_ge (((230:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h0 | h0
  ·exact econd_box 230 26 31 10 125 645 44 1025 67 (pw (dc 1 0) (PQ 230 26) 3) Lc Hc _ (by norm_num) (by norm_num) (hF_rho 230 26 (by norm_num)) (fun _ _=>rfl) (fun _ _=>rfl) k0.1 k0.2.1 (reg_chk 187 10 31 10 1240 (by norm_num) _ _ k0.2.2) (by norm_num) x j hj hx0 hθ h0 (by push_cast;linarith)
      (fun s hs0 hs1 hqs=>lb_corner s hs0 hs1 _ hqs)
  rcases lt_or_ge (((166:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h1 | h1
  ·exact econd_box 166 64 3 6 193 484 50 741 76 (pw (dc 1 0) (PQ 166 64) 3) (LL lo1) (LL hi1) _ (by norm_num) (by norm_num) (hF_rho 166 64 (by norm_num)) (fun _ _=>rfl) (fun _ _=>rfl) k1.1 k1.2.1 (reg_chk 89 13 3 6 120 (by norm_num) _ _ k1.2.2.2) (by norm_num) x j hj hx0 hθ h1 (by push_cast;push_cast at h0;linarith)
      (fun s hs0 hs1 hqs=>lb_series 166 64 30 655 67 lo1 hi1 1 (by norm_num) (by norm_num) (by norm_num) k1.2.2.1 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((102:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h2 | h2
  ·exact econd_box 102 64 47 9 389 507 50 738 76 (pw (dc 1 0) (PQ 102 64) 3) (LL lo2) (LL hi2) _ (by norm_num) (by norm_num) (hF_rho 102 64 (by norm_num)) (fun _ _=>rfl) (fun _ _=>rfl) k2.1 k2.2.1 (reg_chk 89 13 47 9 1880 (by norm_num) _ _ k2.2.2.2) (by norm_num) x j hj hx0 hθ h2 (by push_cast;push_cast at h1;linarith)
      (fun s hs0 hs1 hqs=>lb_series 102 64 30 642 67 lo2 hi2 1 (by norm_num) (by norm_num) (by norm_num) k2.2.2.1 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((85:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h3 | h3
  ·exact econd_box 85 17 29 8 490 496 50 735 76 (pw (dc 1 0) (PQ 85 17) 3) (LL lo3) (LL hi3) _ (by norm_num) (by norm_num) (hF_rho 85 17 (by norm_num)) (fun _ _=>rfl) (fun _ _=>rfl) k3.1 k3.2.1 (reg_chk 89 13 29 8 1160 (by norm_num) _ _ k3.2.2.2) (by norm_num) x j hj hx0 hθ h3 (by push_cast;push_cast at h2;linarith)
      (fun s hs0 hs1 hqs=>lb_series 85 17 30 633 67 lo3 hi3 1 (by norm_num) (by norm_num) (by norm_num) k3.2.2.1 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((81:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h4 | h4
  ·exact econd_box 81 4 5 7 171 267 26 487 49 (dc 1 0) (LL lo4) (LL hi4) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k4.1 k4.2.1 (reg_chk 87 13 5 7 200 (by norm_num) _ _ k4.2.2.2) (by norm_num) x j hj hx0 hθ h4 (by push_cast;push_cast at h3;linarith)
      (fun s hs0 hs1 hqs=>lb_series 81 4 30 630 67 lo4 hi4 1 (by norm_num) (by norm_num) (by norm_num) k4.2.2.1 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((79:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h5 | h5
  ·exact econd_box 79 2 21 9 180 283 26 487 49 (dc 1 0) (LL lo5) (LL hi5) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k5.1 k5.2.1 (reg_chk 87 13 21 9 840 (by norm_num) _ _ k5.2.2.2) (by norm_num) x j hj hx0 hθ h5 (by push_cast;push_cast at h4;linarith)
      (fun s hs0 hs1 hqs=>lb_series 79 2 30 629 67 lo5 hi5 1 (by norm_num) (by norm_num) (by norm_num) k5.2.2.1 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((63:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h6 | h6
  ·exact econd_box 63 16 45 10 193 291 26 487 49 (dc 1 0) (LL lo6) (LL hi6) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k6.1 k6.2.1 (fun s _ _=>Or.inr (by rw [evd_one];norm_num)) (by norm_num) x j hj hx0 hθ h6 (by push_cast;push_cast at h5;linarith)
      (fun s hs0 hs1 hqs=>lb_series 63 16 30 627 67 lo6 hi6 1 (by norm_num) (by norm_num) (by norm_num) k6.2.2 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((31:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h7 | h7
  ·exact econd_box 31 32 45 10 193 289 26 484 49 (dc 1 0) (LL lo7) (LL hi7) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k7.1 k7.2.1 (fun s _ _=>Or.inr (by rw [evd_one];norm_num)) (by norm_num) x j hj hx0 hθ h7 (by push_cast;push_cast at h6;linarith)
      (fun s hs0 hs1 hqs=>lb_series 31 32 30 621 67 lo7 hi7 8542402 (by norm_num) (by norm_num) (by norm_num) k7.2.2 (by norm_num) _ s hs0 hs1 hqs)
  rcases lt_or_ge (((15:ℕ):ℝ)/256) (((j:ℝ)+1)^x/((j:ℝ)+2)^x) with h8 | h8
  ·exact econd_box 15 16 45 10 193 285 26 480 49 (dc 1 0) (LL lo8) (LL hi8) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k8.1 k8.2.1 (fun s _ _=>Or.inr (by rw [evd_one];norm_num)) (by norm_num) x j hj hx0 hθ h8 (by push_cast;push_cast at h7;linarith)
      (fun s hs0 hs1 hqs=>lb_series 15 16 30 614 67 lo8 hi8 34403305527 (by norm_num) (by norm_num) (by norm_num) k8.2.2 (by norm_num) _ s hs0 hs1 hqs)
  ·exact econd_box 10 5 45 10 193 282 26 477 49 (dc 1 0) (LL lo9) (LL hi9) 1 (by norm_num) (by norm_num) (fun s u _ _=>hF_one s u) (fun _ _=>rfl) (fun _ _=>rfl) k9.1 k9.2.1 (fun s _ _=>Or.inr (by rw [evd_one];norm_num)) (by norm_num) x j hj hx0 hθ (by push_cast;linarith) (by push_cast;push_cast at h8;linarith)
      (fun s hs0 hs1 hqs=>lb_series 10 5 30 611 67 lo9 hi9 541832396181 (by norm_num) (by norm_num) (by norm_num) k9.2.2 (by norm_num) _ s hs0 hs1 hqs)
end WCP107534UGF
namespace WCP107534Fill
theorem slot_ug (x:ℝ) (j:ℕ) (hj:21<=j) (hx3:3<=x) (hxN:x<3*((j:ℝ)+2))
    (hθ:40/((j:ℝ)+2)<=(x/((j:ℝ)+2))^3):WCM107534I.Econd x j:=
  WCP107534UGF.slot_main x j hj hx3 hxN hθ
end WCP107534Fill


/-! ## Final assembly (h5, 6 Dec): the region split, the four open slots, and `OMA.solution`. -/

namespace WCP107534Final

open Finset

/-- `G ≥ 0` at `N = n + 1` gives `Fnf n x ≥ 0` (`G x (n+1) = c³ Fnf n x`, `c > 0`). -/
theorem fnf_of_G (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (h : 0 ≤ WCM107534I.G x (n + 1)) :
    0 ≤ WCM107534W.Fnf n x := by
  rw [WCM107534A.G_eq_Fnf n hn x] at h
  have hc : 0 < Real.exp (x * Real.log ((n : ℝ) + 1)) ^ 3 := by positivity
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hc hneg
  linarith

/-- `Fnf m x ≥ 0` for every `m ≥ 4` at one `x` gives `G x N ≥ 0` for every `N ≥ 2` (`D_3`, `D_4` below). -/
theorem G_of_fnf4 (x : ℝ) (hF : ∀ m, 4 ≤ m → 0 ≤ WCM107534W.Fnf m x) :
    ∀ N, 2 ≤ N → 0 ≤ WCM107534I.G x N := by
  apply WCM107534A.C_all' x 4
  · intro j hj hj4
    right
    have hj2 : j ≤ 2 := by omega
    interval_cases j
    · exact WCM107534Fin.D3_sum x
    · exact WCM107534Fin.D4_sum x
  · intro N hN3 hN4
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [WCM107534A.G_eq_Fnf m (by omega) x]
    exact mul_nonneg (by positivity) (hF m (by omega))

/-- Adapter: `E_N` for every `N ≥ 5` at one `x` gives `Fnf n x ≥ 0` for every `n ≥ 2`. -/
theorem fnf_of_E (x : ℝ) (hE : ∀ j, 3 ≤ j → WCM107534I.Econd x j) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ WCM107534W.Fnf n x :=
  fnf_of_G n (by omega) x (WCN107534E.G_all_of_E x hE (n + 1) (by omega))

/-- Adapter for the Khintchine route (`WCP107534K.F_of_K` with `κ = B(-1)/(L A(-1))`): the endpoint
inequality `B(-1) S(x1) (1 + S(x1)) ≤ A(-1) A(x1) (1 + 2 S(x1))` at some `x1 ≥ -1 + 1/L`, `L = log(n+1)`,
gives `Fnf n x ≥ 0` on `-1 < x`, `(x+1) L ≤ 1`. -/
theorem fnfK_of_endpoint (n : ℕ) (hn : 1 ≤ n) (x1 : ℝ)
    (hx1 : -1 + 1 / Real.log ((n : ℝ) + 1) ≤ x1)
    (hEP : WCP107534K.kB n (Real.log ((n : ℝ) + 1)) (-1) * WCP107534K.kS n (Real.log ((n : ℝ) + 1)) x1 *
        (1 + WCP107534K.kS n (Real.log ((n : ℝ) + 1)) x1) ≤
      WCP107534K.kA n (Real.log ((n : ℝ) + 1)) (-1) * WCP107534K.kA n (Real.log ((n : ℝ) + 1)) x1 *
        (1 + 2 * WCP107534K.kS n (Real.log ((n : ℝ) + 1)) x1))
    (x : ℝ) (hx : -1 < x) (hc : (x + 1) * Real.log ((n : ℝ) + 1) ≤ 1) :
    0 ≤ WCM107534W.Fnf n x := by
  unfold WCM107534W.Fnf
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hL] at hEP hx1 hc ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLpos : 0 < L := by rw [hL]; exact Real.log_pos (by linarith)
  have hl : ∀ k ∈ Icc 1 n, 0 ≤ L - Real.log k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
    have : Real.log k ≤ L := by rw [hL]; exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have h1mem : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn⟩
  have hS1 : 0 < WCP107534K.kS n L x1 := by
    unfold WCP107534K.kS
    exact Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨1, h1mem⟩
  have hA0 : 0 < WCP107534K.kA n L (-1) := by
    unfold WCP107534K.kA
    apply Finset.sum_pos'
    · intro k hk
      exact mul_nonneg (Real.exp_pos _).le (hl k hk)
    · refine ⟨1, h1mem, mul_pos (Real.exp_pos _) ?_⟩
      rw [Nat.cast_one, Real.log_one, sub_zero]
      exact hLpos
  have hB0 : 0 ≤ WCP107534K.kB n L (-1) := by
    unfold WCP107534K.kB
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  set A := WCP107534K.kA n L (-1) with hAdef
  set B := WCP107534K.kB n L (-1) with hBdef
  set S1 := WCP107534K.kS n L x1 with hS1def
  set A1 := WCP107534K.kA n L x1 with hA1def
  have hLA : 0 < L * A := mul_pos hLpos hA0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = B / (L * A) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg hB0 hLA.le
  have hκL : κ * L * A = B := by
    have e : κ * L * A = B / (L * A) * (L * A) := by rw [hκ]; ring
    rw [e]
    exact div_mul_cancel₀ B hLA.ne'
  have h1 : B ≤ κ * L * A := le_of_eq hκL.symm
  have h2 : κ * L * S1 * (1 + S1) ≤ A1 * (1 + 2 * S1) := by
    have key : κ * L * S1 * (1 + S1) * A = B * S1 * (1 + S1) := by
      rw [← hκL]; ring
    have key2 : A1 * (1 + 2 * S1) * A = A * A1 * (1 + 2 * S1) := by ring
    have h' : κ * L * S1 * (1 + S1) * A ≤ A1 * (1 + 2 * S1) * A := by
      rw [key, key2]; exact hEP
    exact le_of_mul_le_mul_right h' hA0
  have hxx : x ≤ x1 := by
    have : x + 1 ≤ 1 / L := by rw [le_div_iff₀ hLpos]; exact hc
    linarith
  exact WCP107534K.F_of_K n L κ hκ0 hLpos.le hl x1 hS1 h1 h2 x hx.le hxx

/-! ### OPEN SLOTS (the only unproved steps of this draft). `N = j + 2`, `θ = x/N`, `ν = 1/N`. -/

/-- SLOT 1 (h2): the F-route strip `2 ≤ x ≤ 3`, every `n ≥ 4` (`N = n + 1 ≥ 5`). An `E_N` proof on `[2, 3]`
fills it through `fnf_of_E`. -/
theorem slot_23 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    0 ≤ WCM107534W.Fnf n x := by
  exact WCP107534Fill.slot_23 n hn x hx2 hx3

/-- SLOT 2 (h3): `E_N` in the UG+ region `N ≥ 23`, `3 ≤ x < 3N`, `θ³ ≥ 40ν` (that is `x³ ≥ 40 N²`). -/
theorem slot_ug (x : ℝ) (j : ℕ) (hj : 21 ≤ j) (hx3 : 3 ≤ x) (hxN : x < 3 * ((j : ℝ) + 2))
    (hθ : 40 / ((j : ℝ) + 2) ≤ (x / ((j : ℝ) + 2)) ^ 3) : WCM107534I.Econd x j := by
  exact WCP107534Fill.slot_ug x j hj hx3 hxN hθ

/-- SLOT 4 (wCP, Khintchine): near `x = -1`: `-1 < x`, `(x+1) log(n+1) ≤ 1`, every `n ≥ 4`
(`fnfK_of_endpoint` reduces it to the endpoint inequality). -/
theorem slot_K (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx : -1 < x)
    (hc : (x + 1) * Real.log ((n : ℝ) + 1) ≤ 1) : 0 ≤ WCM107534W.Fnf n x := by
  exact WCP107534Fill.slot_K n hn x hx hc

/-- SLOT 5 (h6, route B): the F-route strip `3 ≤ x ≤ 10`, every `n ≥ 22` (`N = n + 1 ≥ 23`). -/
theorem slot_s3 (n : ℕ) (hn : 22 ≤ n) (x : ℝ) (hx3 : 3 ≤ x) (hxX : x ≤ 10) :
    0 ≤ WCM107534W.Fnf n x := by
  exact WCP107534Fill.slot_s3 n hn x hx3 hxX

/-- SLOT 3Ba (h10, route B): region (a) of `slot_es_B`, `N = j + 2 ≤ 22`, every `3 ≤ x < 3N`. -/
theorem slot_es_Ba (x : ℝ) (j : ℕ) (hj : 3 ≤ j) (hj20 : j ≤ 20) (hx3 : 3 ≤ x) (hxN : x < 3 * ((j : ℝ) + 2)) :
    WCM107534I.Econd x j := by
  exact WCP107534Fill.slot_es_Ba x j hj hj20 hx3 hxN

/-- SLOT 3Bb (h10, route B): region (b) of `slot_es_B`, `N ≥ 23`, `θ³ ≤ 40ν`, `x ≥ 10`. -/
theorem slot_es_Bb (x : ℝ) (j : ℕ) (hj : 21 ≤ j) (hx3 : 3 ≤ x) (hxN : x < 3 * ((j : ℝ) + 2))
    (hθ : (x / ((j : ℝ) + 2)) ^ 3 ≤ 40 / ((j : ℝ) + 2)) (hX : 10 ≤ x) :
    WCM107534I.Econd x j := by
  exact WCP107534Fill.slot_es_Bb x j hj hx3 hxN hθ hX

/-- SLOT 3B (route B): `slot_es` restricted to `x ≥ 10` or `N ≤ 22`, from `slot_es_Ba` and `slot_es_Bb`. -/
theorem slot_es_B (x : ℝ) (j : ℕ) (hj : 3 ≤ j) (hx3 : 3 ≤ x) (hxN : x < 3 * ((j : ℝ) + 2))
    (hθ : (x / ((j : ℝ) + 2)) ^ 3 ≤ 40 / ((j : ℝ) + 2) ∨ j ≤ 20) (hX : 10 ≤ x ∨ j ≤ 20) :
    WCM107534I.Econd x j := by
  rcases le_or_gt j 20 with hj20 | hj20
  · exact slot_es_Ba x j hj hj20 hx3 hxN
  · exact slot_es_Bb x j (by omega) hx3 hxN (hθ.resolve_right (by omega)) (hX.resolve_right (by omega))

/-! ### The region split. -/

/-- `-1 ≤ x ≤ 0`, `n ≥ 4`: `stripBand` for `(x+1) L ≥ 1`, `fnf_neg` at `x = -1`, `slot_K` otherwise. -/
theorem fnf_band (x : ℝ) (h1 : -1 ≤ x) (h0 : x ≤ 0) (m : ℕ) (hm : 4 ≤ m) :
    0 ≤ WCM107534W.Fnf m x := by
  rcases le_total 1 ((x + 1) * Real.log ((m : ℝ) + 1)) with hc | hc
  · exact WCP107534Band.stripBand m hm x h0 hc
  rcases eq_or_lt_of_le h1 with he | hlt
  · exact WCO107534Neg.fnf_neg m hm x (le_of_eq he.symm)
  · exact slot_K m hm x hlt hc

/-- Route B, `x ≥ 10`: `E_N` (`N = j + 2 ≥ 5`) from `econd_chi`, `slot_ug`, `slot_es_B`. -/
theorem econd_geX (x : ℝ) (hxX : 10 ≤ x) (j : ℕ) (hj : 3 ≤ j) : WCM107534I.Econd x j := by
  have hx3 : (3 : ℝ) ≤ x := by linarith
  rcases le_or_gt (3 * ((j : ℝ) + 2)) x with hchi | hxN
  · exact WCN107534Chi.econd_chi x j hj hchi
  rcases le_or_gt j 20 with hsmall | hbig
  · exact slot_es_B x j hj hx3 hxN (Or.inr hsmall) (Or.inr hsmall)
  rcases le_total (40 / ((j : ℝ) + 2)) ((x / ((j : ℝ) + 2)) ^ 3) with hθ | hθ
  · exact slot_ug x j (by omega) hx3 hxN hθ
  · exact slot_es_B x j hj hx3 hxN (Or.inl hθ) (Or.inl hxX)

/-- Route B, `3 ≤ x ≤ 10`: `D_3`, `D_4`, `E_N` for `5 ≤ N ≤ 22` (`slot_es_B`), `slot_s3` for `N ≥ 23`. -/
theorem G_s3 (x : ℝ) (hx3 : 3 ≤ x) (hxX : x ≤ 10) : ∀ N, 2 ≤ N → 0 ≤ WCM107534I.G x N := by
  apply WCM107534A.C_all' x 22
  · intro j hj hj22
    rcases lt_or_ge j 3 with h | h
    · right
      interval_cases j
      · exact WCM107534Fin.D3_sum x
      · exact WCM107534Fin.D4_sum x
    · left
      have hjr : (3 : ℝ) ≤ j := by exact_mod_cast h
      exact slot_es_B x j h hx3 (by linarith) (Or.inr (by omega)) (Or.inr (by omega))
  · intro N hN3 hN22
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [WCM107534A.G_eq_Fnf m (by omega) x]
    exact mul_nonneg (by positivity) (slot_s3 m (by omega) x hx3 hxX)

/-- The normal form is nonnegative for every `n ≥ 2` and every real `x`. -/
theorem fnf_all (n : ℕ) (hn : 2 ≤ n) (x : ℝ) : 0 ≤ WCM107534W.Fnf n x := by
  rcases le_total x (-1) with h1 | h1
  · exact fnf_of_G n (by omega) x (WCO107534Neg.G_neg x h1 (n + 1) (by omega))
  rcases le_total x 0 with h0 | h0
  · exact fnf_of_G n (by omega) x (G_of_fnf4 x (fnf_band x h1 h0) (n + 1) (by omega))
  rcases le_total x 2 with h2 | h2
  · exact WCM107534Fin.fnf_02 n hn x h0 h2
  rcases le_total x 3 with h3 | h3
  · exact fnf_of_G n (by omega) x
      (G_of_fnf4 x (fun m hm => slot_23 m hm x h2 h3) (n + 1) (by omega))
  rcases le_total x 10 with hX | hX
  · exact fnf_of_G n (by omega) x (G_s3 x h3 hX (n + 1) (by omega))
  · exact fnf_of_E x (econd_geX x hX) n hn

end WCP107534Final

theorem OMA.solution : type_of% @OMA.S_mo_107534.main :=
  WCM107534W.main_of_Fnf WCP107534Final.fnf_all
