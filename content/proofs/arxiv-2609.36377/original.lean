/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 6a6f50b1e6de7d876fc26f8ea160d7ac576cdc53).
Proof from @aliuyar1234 (PR #183552, commit d0664930b31b905ac7457e187baedc6da1d55b8b).
Source: https://github.com/aliuyar1234/open-math-agents/blob/d0664930b31b905ac7457e187baedc6da1d55b8b/proofs/arxiv-2609.36377.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2609_36377

/- Integer interval arithmetic. A box stores endpoints scaled by a positive integer. -/
namespace Fletcher
abbrev Box := Int × Int
def scale : Int := (10 ^ 100) ^ 3
def stretchK : Int := 100000000
def point (x : Int) : Box := (x, x)
def boxAdd (a b : Box) : Box := (a.1+b.1, a.2+b.2)
def boxNeg (a : Box) : Box := (-a.2,-a.1)
def ceilDiv (a b : Int) := -((-a)/b)
def boxMul (d : Int) (a b : Box) : Box :=
  let p := a.1*b.1
  let q := a.1*b.2
  let r := a.2*b.1
  let s := a.2*b.2
  (min (min p q) (min r s) / d, ceilDiv (max (max p q) (max r s)) d)
def boxSquare (d : Int) (a : Box) := boxMul d a a
def Holds (d : Int) (b : Box) (x : ℝ) := b.1 ≤ x*d ∧ x*d ≤ b.2
theorem hadd {d a b x y} (h : Holds d a x) (g : Holds d b y) :
    Holds d (boxAdd a b) (x+y) := by
  unfold Holds boxAdd at *
  push_cast
  constructor <;> linarith
theorem hneg {d a x} (h : Holds d a x) : Holds d (boxNeg a) (-x) := by
  unfold Holds boxNeg at *
  push_cast
  constructor <;> linarith
theorem corner {l h x t u : ℝ} (a : l ≤ x) (b : x ≤ h) (c : u ≤ l*t) (e : u ≤ h*t) :
    u ≤ x*t := by
  rcases le_total 0 t with hp|hn
  · exact c.trans (mul_le_mul_of_nonneg_right a hp)
  · exact e.trans (mul_le_mul_of_nonpos_right b hn)
theorem lower {l h m n x y t : ℝ} (a : l ≤ x ∧ x ≤ h) (b : m ≤ y ∧ y ≤ n)
    (c : t ≤ l*m) (e : t ≤ l*n) (f : t ≤ h*m) (g : t ≤ h*n) : t ≤ x*y := by
  apply corner a.1 a.2
  · rw [mul_comm]; apply corner b.1 b.2 <;> linarith
  · rw [mul_comm]; apply corner b.1 b.2 <;> linarith
theorem hmul {d : Int} (hd : 0 < d) {a b x y} (h : Holds d a x) (g : Holds d b y) :
    Holds d (boxMul d a b) (x*y) := by
  let l := min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2))
  let r := max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2))
  have hl : (l : ℝ) ≤ (x*d)*(y*d) := by
    apply lower h g <;> exact_mod_cast (by dsimp [l]; omega : _)
  have hr : -(r : ℝ) ≤ (-(x*d))*(y*d) := by
    apply lower (l := -(a.2 : ℝ)) (h := -(a.1 : ℝ)) ⟨neg_le_neg h.2,neg_le_neg h.1⟩ g <;>
      rw [neg_mul, neg_le_neg_iff] <;> exact_mod_cast (by dsimp [r]; omega : _)
  have divbound (k : Int) : ((k / d : Int) : ℝ)*d ≤ k := by
    exact_mod_cast Int.ediv_mul_le k hd.ne'
  have dd : (0 : ℝ) < d := by exact_mod_cast hd
  change ((l / d : Int) : ℝ) ≤ x*y*d ∧ x*y*d ≤ ((-((-r)/d) : Int) : ℝ)
  push_cast
  constructor
  · apply (mul_le_mul_iff_left₀ dd).mp
    calc
      _ ≤ (l : ℝ) := divbound l
      _ ≤ _ := hl.trans_eq (by ring)
  · apply (mul_le_mul_iff_left₀ dd).mp
    have H := divbound (-r)
    push_cast at H
    linarith only [H,hr]
end Fletcher

/- Finite certificates for the parameter strip and the trapping box. -/
namespace Fletcher
def signs : List Bool := [true,false,false,true,true,false,true,false,false,true]
abbrev dB : Int := 10000000000
def bStep (b p : Box) (s : Bool) :=
  let q := boxSquare dB p
  boxAdd (boxAdd b (-1600,1600)) (if s then q else boxNeg q)
def bCheck (b p : Box) : List Bool → Bool
  | [] => true
  | s::ss => decide (300000000 < p.1 ∨ p.2 < -300000000) && bCheck b (bStep b p s) ss
def cell (i : ℕ) : Box := (6990000000+i*1000000,6990000000+i*1000000+1000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allCells : (List.range 235).all (fun i => bCheck (cell i) (cell i) signs) = true := by decide
def endCheck (j : Int) := decide (15000000000 < (signs.foldl (bStep (point j)) (point j)).1)
set_option maxRecDepth 100000 in
theorem ends : endCheck 6990000000 = true ∧ endCheck 7225000000 = true := by decide
def aNum : Int := 710389521468162990081226339466026271798635900241394416512758127023867740701379571402661004622997864302722048025777590789990296847359270133775519086623712512740802248637442277719056967570721641250283333018265040947406812873222329624638868438636754458439972461235483012492818277083622650122745824695260
def bNum : Int := 710389548572058346718035319530886269856402090517078503475055401747673163874920016195134708679994340649998546245655900766643569457648639939054951950206518722401500821572144411398847594038155893570883147516634966235378187834211111092846345001969571494760943721853539080374632899003596939007877195347041
def rad : Int := (10 ^ 100)*(10 ^ 75)
def startBox : Box := (-rad,rad)
def orbitStep (p : Box × Box) : Box × Box :=
  let t := boxAdd (boxSquare scale p.1) (boxNeg (boxSquare scale p.2))
  (boxAdd (point aNum) (50000000*t.1,50000000*t.2), boxAdd (point bNum) (boxMul scale p.1 p.2))
def wCheck (p : Box × Box) : List Bool → Bool
  | [] =>
    let q := orbitStep (orbitStep (orbitStep p))
    decide (-rad ≤ min q.1.1 q.2.1 ∧ max q.1.2 q.2.2 ≤ rad)
  | s::ss =>
    let q := orbitStep p
    let r := boxMul scale q.1 q.2
    (if s then decide (0 < r.1) else decide (r.2 < 0)) && wCheck q ss
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessOK : wCheck (startBox,startBox) signs = true ∧
    6990*scale < 10000*bNum ∧ 10000*bNum < 7225*scale := by decide
end Fletcher

/- Escape estimates for the stretched quadratic map. -/
namespace Fletcher
open OMA.S_arxiv_2609_36377 Filter
abbrev K : ℝ := 100000000
noncomputable def z (c : ℂ) (n : ℕ) := (iterateMap K 0 c)^[n] 0
noncomputable def u (c : ℂ) (n : ℕ) := 2*K*(z c n).re
noncomputable def v (c : ℂ) (n : ℕ) := 2*(z c n).im
noncomputable def A (c : ℂ) := 2*K*c.re
noncomputable def B (c : ℂ) := 2*c.im
theorem hs (w : ℂ) : stretch K 0 w = ⟨K*w.re,w.im⟩ := by
  apply Complex.ext <;> norm_num [stretch, Complex.mul_re, Complex.mul_im, K] <;> ring
theorem zsucc (c : ℂ) (n : ℕ) : z c (n+1) = (stretch K 0 (z c n))^2+c :=
  Function.iterate_succ_apply' _ _ _
theorem z1 (c : ℂ) : z c 1 = c := by simp [z,iterateMap,stretch]
theorem us (c : ℂ) (n : ℕ) : u c (n+1) = A c + K/2*((u c n)^2-(v c n)^2) := by
  simp [u,v,A,zsucc,hs,pow_two,Complex.mul_re]; ring
theorem vs (c : ℂ) (n : ℕ) : v c (n+1) = B c + u c n*v c n := by
  simp [u,v,B,zsucc,hs,pow_two,Complex.mul_im]; ring
theorem cz (n : ℕ) : Continuous (fun c => z c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [zsucc,stretch]
    fun_prop
theorem sn (w : ℂ) : ‖w‖ ≤ ‖stretch K 0 w‖ := by
  rw [hs]
  have h := Complex.sq_norm w
  have g := Complex.sq_norm (⟨K*w.re,w.im⟩ : ℂ)
  simp only [Complex.normSq_apply] at h g
  nlinarith [sq_nonneg w.re, norm_nonneg (⟨K*w.re,w.im⟩ : ℂ)]
theorem stepnorm (c : ℂ) (n : ℕ) : ‖z c n‖^2 ≤ ‖z c (n+1)‖+‖c‖ := by
  have h := norm_sub_le (z c (n+1)) c
  rw [show z c (n+1)-c = (stretch K 0 (z c n))^2 by rw [zsucc,add_sub_cancel_right],norm_pow] at h
  nlinarith [sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _)) (sn (z c n))]
theorem escape {c : ℂ} {n : ℕ} (h : 2 < ‖z c n‖) (g : ‖c‖ ≤ ‖z c n‖) :
    c ∉ mandelbrot K 0 := by
  let r := ‖z c n‖
  let e := r*(r-2)
  have he : 0 < e := mul_pos (lt_trans (by norm_num) h) (sub_pos.mpr h)
  change ‖c‖ ≤ r at g
  have H (k : ℕ) : r + k*e ≤ ‖z c (n+k)‖ := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hr : r ≤ ‖z c (n+k)‖ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]
      have h' := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ‖z c (n+k)‖ + r - 1 by linarith [show 2 < r from h])
      push_cast
      dsimp [e] at *
      rw [← Nat.add_assoc]
      nlinarith [stepnorm c (n+k)]
  intro hm
  apply hm
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-r)/e)
  filter_upwards [eventually_ge_atTop (n+k)] with m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  have ht := H (k+i)
  rw [Nat.cast_add] at ht
  change b ≤ ‖z c (n+k+i)‖
  rw [Nat.add_assoc]
  nlinarith [(div_lt_iff₀ he).mp hk, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) he.le]
theorem zb {c : ℂ} (hm : c ∈ mandelbrot K 0) : ∀ n, ‖z c n‖ ≤ 2 := by
  have hc : ‖c‖ ≤ 2 := by
    by_contra! h
    exact escape (n := 1) (by rwa [z1]) (by rw [z1]) hm
  intro n
  by_contra! h
  exact escape h (hc.trans h.le) hm
theorem bounds {c : ℂ} (hm : c ∈ mandelbrot K 0) (n : ℕ) :
    |u c n| ≤ 4 ∧ |v c n| ≤ 4 := by
  have h := norm_sub_le (z c (n+1)) c
  rw [show z c (n+1)-c = (stretch K 0 (z c n))^2 by rw [zsucc,add_sub_cancel_right],norm_pow,hs] at h
  have hc := zb hm 1
  rw [z1] at hc
  let w : ℂ := ⟨K*(z c n).re,(z c n).im⟩
  change ‖w‖^2 ≤ _ at h
  have hw : ‖w‖ ≤ 2 := by nlinarith [zb hm (n+1)]
  have hu := (Complex.abs_re_le_norm w).trans hw
  have hv := (Complex.abs_im_le_norm w).trans hw
  change |K*(z c n).re| ≤ 2 at hu
  change |(z c n).im| ≤ 2 at hv
  constructor
  · rw [u,mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hu]
  · rw [v,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hv]
noncomputable abbrev err : ℝ := 16/100000000
theorem diff {c : ℂ} (hm : c ∈ mandelbrot K 0) (n : ℕ) :
    |(u c n)^2-(v c n)^2| ≤ err := by
  have h := (bounds hm (n+1)).1
  have g := (bounds hm 1).1
  rw [u,z1] at g
  change |A c| ≤ 4 at g
  rw [us,abs_le] at h
  rw [abs_le] at g ⊢
  norm_num [K,err] at h ⊢
  constructor <;> linarith
noncomputable def sgn (s : Bool) : ℝ := if s then 1 else -1
theorem signError {c : ℂ} (hm : c ∈ mandelbrot K 0) (n : ℕ) (s : Bool)
    (hg : 0 ≤ sgn s*u c n*v c n) :
    |u c n*v c n-sgn s*(v c n)^2| ≤ err := by
  let x := sgn s*u c n
  let y := v c n
  have hxy : 0 ≤ x*y := hg
  have H := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x^2+2*x*y by nlinarith [sq_nonneg x])
  have ht : (x*y-y^2)^2 ≤ (x^2-y^2)^2 := by nlinarith only [H]
  have ht' := (sq_le_sq).mp ht
  apply le_trans _ (diff hm n)
  cases s <;> simp [x,y,sgn] at ht' ⊢ <;> first | exact ht' | (convert ht' using 1; grind [abs_neg])
end Fletcher

/- On the bounded parameter set the weak itinerary inequalities are strict. -/
namespace Fletcher
open OMA.S_arxiv_2609_36377
def tests (P : ℝ → Prop) (c : ℂ) (n : ℕ) : List Bool → Prop
  | [] => True
  | s::ss => P (sgn s*u c n*v c n) ∧ tests P c (n+1) ss
theorem smallV {c : ℂ} (hm : c ∈ mandelbrot K 0)
    (bl : 6990/10000 ≤ B c) (br : B c ≤ 7225/10000) (n : ℕ) : |v c n| < 3/2 := by
  by_contra! h
  have step (i : ℕ) (hi : 3/2 ≤ |v c i|) : |v c i| + 1/50 ≤ |v c (i+1)| := by
    have H : (v c i)^2 ≤ |v c (i+1)| + 7225/10000 + err := by
      by_cases hp : 0 ≤ u c i*v c i
      · have he := (abs_le.mp (signError hm i true (by simpa [sgn] using hp))).1
        simp only [sgn,if_true,one_mul] at he
        calc
          _ ≤ u c i*v c i + err := by linarith only [he]
          _ ≤ v c (i+1) + 7225/10000 + err := by rw [vs]; linarith only [bl]
          _ ≤ _ := by gcongr; exact le_abs_self _
      · have he := (abs_le.mp (signError hm i false (by simp [sgn]; linarith))).2
        norm_num [sgn] at he
        linarith [vs c i,neg_le_abs (v c (i+1))]
    unfold err at H
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ |v c i|+1/2 by positivity), sq_abs (v c i)]
  have hg (j : ℕ) : 3/2+(j:ℝ)/50 ≤ |v c (n+j)| := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have t := step (n+j) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      push_cast; rw [← Nat.add_assoc]; linarith
  have := hg 200
  norm_num at this
  linarith [(bounds hm (n+200)).2]
theorem bStepSound {c : ℂ} (hm : c ∈ mandelbrot K 0) {n : ℕ} {s : Bool}
    (hsig : 0 ≤ sgn s*u c n*v c n) {b p} (hb : Holds dB b (B c)) (hv : Holds dB p (v c n)) :
    Holds dB (bStep b p s) (v c (n+1)) := by
  have h := abs_le.mp (signError hm n s hsig)
  have he : Holds dB (-1600,1600) (u c n*v c n - sgn s*(v c n)^2) := by
    unfold err at h
    unfold Holds; norm_num; constructor <;> linarith
  have hq := hmul (by decide : 0 < dB) hv hv
  rw [vs]
  cases s
  · convert hadd (hadd hb he) (hneg hq) using 1 <;> first | rfl | simp [sgn]; ring
  · convert hadd (hadd hb he) hq using 1 <;> first | rfl | simp [sgn]; ring
theorem walkB {c : ℂ} (hm : c ∈ mandelbrot K 0) {b} (hb : Holds dB b (B c))
    (ss : List Bool) {n p} (hv : Holds dB p (v c n)) (hw : tests (0 ≤ ·) c n ss) :
    Holds dB (ss.foldl (bStep b) p) (v c (n+ss.length)) ∧
    (bCheck b p ss = true → tests (0 < ·) c n ss) := by
  induction ss generalizing n p with
  | nil => exact ⟨hv,fun _ => trivial⟩
  | cons s ss ih =>
    obtain ⟨hl,hr⟩ := ih (bStepSound hm hw.1 hb hv) hw.2
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl,?_⟩
    intro h
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨lt_of_le_of_ne hw.1 ?_,hr h1⟩
    intro hz
    have hgap := of_decide_eq_true h0
    have hz' : u c n = 0 ∨ v c n = 0 := by
      cases s <;> simp [sgn,mul_eq_zero] at hz <;> tauto
    have ht := abs_le.mp (diff hm n)
    rcases hv with ⟨l,r⟩
    norm_num at l r
    unfold err at ht
    rcases hgap with g|g <;>
      have gg := (Int.cast_lt.mpr g : (_ : ℝ) < _) <;>
      norm_num at gg <;> rcases hz' with h|h <;> simp only [h,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,zero_sub] at ht l r <;>
      first | linarith | nlinarith [sq_nonneg (v c n - 3/100),sq_nonneg (v c n + 3/100)]
theorem cover (m : ℕ) (x : ℝ) (hl : 6990000000 ≤ x)
    (hr : x ≤ 6990000000+(m:ℝ)*1000000) (hm : 0 < m) :
    ∃ i < m, ((cell i).1 : ℝ) ≤ x ∧ x ≤ ((cell i).2 : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 6990000000+(m:ℝ)*1000000 ≤ x
    · refine ⟨m,by omega,?_,?_⟩ <;> simp [cell] <;> push_cast at hr <;> linarith
    · obtain ⟨i,hi,hh⟩ := ih (le_of_not_ge h) (by by_contra! hh; simp_all; linarith)
      exact ⟨i,by omega,hh⟩
def Weak (c : ℂ) := (6990/10000 ≤ B c ∧ B c ≤ 7225/10000) ∧ tests (0 ≤ ·) c 1 signs
def Strong (c : ℂ) := (6990/10000 < B c ∧ B c < 7225/10000) ∧ tests (0 < ·) c 1 signs
theorem sharpen {c : ℂ} (hm : c ∈ mandelbrot K 0) (hw : Weak c) : Strong c := by
  obtain ⟨⟨hl,hr⟩,ht⟩ := hw
  have hv : v c 1 = B c := by rw [v,z1,B]
  have finish (j : Int) (hj : endCheck j = true) (h : B c * dB = (j:ℝ)) : False := by
    have hb : Holds dB (point j) (B c) := ⟨h.ge,h.le⟩
    have hg := (walkB hm hb signs (hv ▸ hb : Holds dB (point j) (v c 1)) ht).1.1
    have he : 15000000000 < (signs.foldl (bStep (point j)) (point j)).1 := of_decide_eq_true hj
    have he' : (15000000000:ℝ) < _ := Int.cast_lt.mpr he
    have hs := (abs_lt.mp (smallV hm hl hr (1+signs.length))).2
    norm_num only [Int.cast_ofNat] at hg he'
    linarith
  obtain ⟨i,hi,hb⟩ := cover 235 (B c*dB) (by norm_num; linarith) (by norm_num; linarith) (by decide)
  have hC := List.all_eq_true.mp allCells i (List.mem_range.mpr hi)
  refine ⟨⟨lt_of_le_of_ne hl (fun e => finish _ ends.1 (by rw [← e]; norm_num)),
    lt_of_le_of_ne hr (fun e => finish _ ends.2 (by rw [e]; norm_num))⟩,?_⟩
  exact (walkB hm (b := cell i) hb signs (hv ▸ hb : Holds dB (cell i) (v c 1)) ht).2 hC
end Fletcher

/- The rational parameter returns to the trapping box every thirteen steps. -/
namespace Fletcher
open OMA.S_arxiv_2609_36377 Filter
theorem dpos : 0 < scale := by decide
theorem dposR : (0 : ℝ) < scale := by exact_mod_cast dpos
noncomputable def w : ℂ := ⟨(aNum:ℝ)/scale/(2*K),(bNum:ℝ)/scale/2⟩
theorem Aw : A w = (aNum:ℝ)/scale := by unfold A w; dsimp; ring
theorem Bw : B w = (bNum:ℝ)/scale := by unfold B w; dsimp; ring
def InBox (n : ℕ) (p : Box × Box) := Holds scale p.1 (u w n) ∧ Holds scale p.2 (v w n)
theorem pointH (a : Int) : Holds scale (point a) ((a:ℝ)/scale) := by
  simp [Holds,point, dposR.ne']
theorem stepW {n p} (h : InBox n p) : InBox (n+1) (orbitStep p) := by
  have t := hadd (hmul dpos h.1 h.1) (hneg (hmul dpos h.2 h.2))
  let q := boxAdd (boxSquare scale p.1) (boxNeg (boxSquare scale p.2))
  have hh : Holds scale (50000000*q.1,50000000*q.2)
      (K/2*((u w n)^2-(v w n)^2)) := by
    change (q.1 : ℝ) ≤ _ ∧ _ ≤ (q.2 : ℝ) at t
    unfold Holds; push_cast
    constructor <;> linarith
  constructor
  · rw [us,Aw]; exact hadd (pointH _) hh
  · rw [vs,Bw]; exact hadd (pointH _) (hmul dpos h.1 h.2)
theorem walkW (ss : List Bool) {n p} (h : InBox n p) (hw : wCheck p ss = true) :
    tests (0 < ·) w (n+1) ss ∧ InBox (n+ss.length+3) (startBox,startBox) := by
  induction ss generalizing n p with
  | nil =>
    have hh := stepW (stepW (stepW h))
    let q := orbitStep (orbitStep (orbitStep p))
    have ht : -rad ≤ min q.1.1 q.2.1 ∧ max q.1.2 q.2.2 ≤ rad := of_decide_eq_true hw
    rw [le_min_iff,max_le_iff] at ht
    have widen {b : Box} {x} (hb : Holds scale b x) (l : -rad ≤ b.1) (r : b.2 ≤ rad) :
        Holds scale startBox x :=
      ⟨(Int.cast_le.mpr l).trans hb.1,hb.2.trans (Int.cast_le.mpr r)⟩
    exact ⟨trivial,widen hh.1 ht.1.1 ht.2.1,widen hh.2 ht.1.2 ht.2.2⟩
  | cons s ss ih =>
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp hw
    have hh := stepW h
    obtain ⟨hl,hr⟩ := ih hh ht
    refine ⟨⟨?_,hl⟩,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hr⟩
    have hm := hmul dpos hh.1 hh.2
    cases s
    · have hp' := of_decide_eq_true hp
      have hh' := hm.2.trans_lt (Int.cast_lt.mpr hp')
      norm_num only [Int.cast_zero] at hh'
      simp only [sgn,Bool.false_eq_true,if_false,neg_mul,one_mul,Left.neg_pos_iff]
      exact neg_of_mul_neg_left hh' dposR.le
    · have hp' := of_decide_eq_true hp
      have hh' := lt_of_lt_of_le (Int.cast_lt.mpr hp') hm.1
      norm_num only [Int.cast_zero] at hh'
      simp [sgn]; exact pos_of_mul_pos_left hh' dposR.le
theorem initW : InBox 0 (startBox,startBox) := by
  have hr : 0 ≤ rad := by decide
  simp [InBox,Holds,startBox,u,v,z,hr]
theorem wstrong : Strong w := by
  have ha : (6990:ℝ)*scale < 10000*bNum := by exact_mod_cast witnessOK.2.1
  have hb : (10000:ℝ)*bNum < 7225*scale := by exact_mod_cast witnessOK.2.2
  refine ⟨?_,(walkW signs initW witnessOK.1).1⟩
  rw [Bw]
  constructor
  · apply (lt_div_iff₀ dposR).2; linarith
  · apply (div_lt_iff₀ dposR).2; linarith
theorem wmem : w ∈ mandelbrot K 0 := by
  have H (k : ℕ) : InBox (13*k) (startBox,startBox) := by
    induction k with
    | zero => exact initW
    | succ k ih =>
      have hh := (walkW signs ih witnessOK.1).2
      simpa [Nat.mul_succ,signs,Nat.add_assoc] using hh
  intro ht
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((tendsto_atTop.1 ht) 5)
  have hg := hk (13*k) (by omega)
  change 5 ≤ ‖z w (13*k)‖ at hg
  have hr : rad ≤ scale := by decide
  have hr' : (rad:ℝ) ≤ scale := Int.cast_le.mpr hr
  have bound {x : ℝ} (hx : Holds scale startBox x) : |x| ≤ 1 := by
    obtain ⟨l,r⟩ := hx
    change ((-rad:Int):ℝ) ≤ _ at l
    change _ ≤ (rad:ℝ) at r
    push_cast at l
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ dposR).mp <;> linarith
  have hu := abs_le.mp (bound (H k).1)
  have hv := abs_le.mp (bound (H k).2)
  unfold u at hu
  unfold v at hv
  have h := Complex.norm_le_abs_re_add_abs_im (z w (13*k))
  rcases abs_cases (z w (13*k)).re with h1|h1 <;> rcases abs_cases (z w (13*k)).im with h2|h2 <;> linarith
end Fletcher

/- The itinerary and its complement separate the parameter set. -/
namespace Fletcher
open OMA.S_arxiv_2609_36377 Filter
theorem prodCont (s : Bool) (n : ℕ) : Continuous (fun c => sgn s*u c n*v c n) := by
  unfold u v
  have hz := cz n
  fun_prop
theorem topTests (ss : List Bool) (n : ℕ) :
    IsOpen {c | tests (0 < ·) c n ss} ∧ IsClosed {c | tests (0 ≤ ·) c n ss} := by
  induction ss generalizing n with
  | nil => exact ⟨isOpen_univ,isClosed_univ⟩
  | cons s ss ih =>
    exact ⟨(isOpen_lt continuous_const (prodCont s n)).inter (ih (n+1)).1,
      (isClosed_le continuous_const (prodCont s n)).inter (ih (n+1)).2⟩
theorem excl : ¬ IsConnected (mandelbrot K 0) := by
  intro hc
  have cb : Continuous B := by unfold B; fun_prop
  have ho : IsOpen {c | Strong c} :=
    ((isOpen_lt continuous_const cb).inter (isOpen_lt cb continuous_const)).inter (topTests signs 1).1
  have hf : IsClosed {c | Weak c} :=
    ((isClosed_le continuous_const cb).inter (isClosed_le cb continuous_const)).inter (topTests signs 1).2
  have weakOf (ss : List Bool) (n : ℕ) (c : ℂ) (h : tests (0 < ·) c n ss) :
      tests (0 ≤ ·) c n ss := by
    induction ss generalizing n with
    | nil => trivial
    | cons s ss ih => exact ⟨h.1.le,ih _ h.2⟩
  have h0 : (0 : ℂ) ∈ mandelbrot K 0 := by
    have hz (n : ℕ) : z 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [zsucc,ih,stretch]
    intro he
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((tendsto_atTop.1 he) 1)
    have hh := hn n le_rfl
    change 1 ≤ ‖z 0 n‖ at hh
    norm_num [hz] at hh
  have outside : ¬ Weak 0 := by
    intro h
    have := h.1.1
    norm_num [B] at this
  obtain ⟨c,_,hu,hf'⟩ := hc.2 _ _ ho hf.isOpen_compl
    (fun c h => by by_cases hw : Weak c; exact Or.inl (sharpen h hw); exact Or.inr hw)
    ⟨w,wmem,wstrong⟩ ⟨0,h0,outside⟩
  exact hf' ⟨⟨hu.1.1.le,hu.1.2.le⟩,weakOf signs 1 c hu.2⟩
end Fletcher
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_36377.main) := by
  intro h
  exact Fletcher.excl (h _ 0 (by norm_num [Fletcher.K])
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
