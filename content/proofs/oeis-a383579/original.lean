import OMAStatements.S_oeis_a383579

/-!
# OEIS A383579

Some arithmetic certificates are definitions to bound concurrent kernel work.
The lower bound constructs the weights and checks that each residue has a short
representative. The upper bound obtains two opposite lattice triangles from a
hypothetical improvement. At large radii a determinant estimate constrains their
edges. At smaller radii we use integral inequalities and kernel-checked finite
comparisons. All three arguments refer to the same polynomial maximum.
-/

namespace OMA.S_oeis_a383579

private def cost (x h d : ℤ) : ℤ := |x| + max |h| |d|

private theorem cost_ge {t x h d : ℤ} (h1 : t ≤ cost x h d) :
    t ≤ x+h ∨ t ≤ x-h ∨ t ≤ x+d ∨ t ≤ x-d ∨
    t ≤ -x+h ∨ t ≤ -x-h ∨ t ≤ -x+d ∨ t ≤ -x-d := by
  unfold cost at h1
  simp only [abs_eq_max_neg] at h1
  omega

private theorem cost_eq {t x h d : ℤ} (hx : 0 ≤ x) (hh : cost x h d = t) :
    h ≤ t-x ∧ x-t ≤ h ∧ d ≤ t-x ∧ x-t ≤ d ∧ (h=t-x ∨ h=x-t ∨ d=t-x ∨ d=x-t) := by
  unfold cost at hh
  simp only [abs_eq_max_neg] at hh
  omega

private theorem corner {t r x h d : ℤ} (hr : 4 ≤ r) (ht : 2*r-2 ≤ t)
    (hx : 0 ≤ x) (hp : (h-d)%2=0) (he : r%2=0)
    (hc : cost x h d = t)
    (hu : t ≤ cost (x-r) (h+1) (d-(2*t-r-1)))
    (hv : t ≤ cost (x-r+1) (h+1) (d+(2*t-r-1)))
    (hw : t ≤ cost (x-2*r+1) (h+2) d)
    (hu' : t ≤ cost (x+r) (h-1) (d+(2*t-r-1)))
    (hv' : t ≤ cost (x+r-1) (h-1) (d-(2*t-r-1))) :
    (x=r ∧ h=t-r ∧ d ≤ h-2) ∨
    (1 ≤ x ∧ x < r ∧ t-r+1 ≤ h) ∨
    (x=0 ∧ t-r+2 ≤ h) ∨
    (x ≤ r-2 ∧ h ≤ -(t-r+2)) := by
  replace hc := cost_eq hx hc
  have xr : x ≤ r := by
    by_contra! hxr
    clear hu hv hu' hv'
    replace hw := cost_ge hw
    omega
  rcases eq_or_lt_of_le xr with eq | lt
  · left
    clear hv hu' hv'
    replace hw := cost_ge hw
    replace hu := cost_ge hu
    omega
  right
  by_cases hd : d=t-x ∨ d=x-t
  · have hh : t-r+x ≤ h ∨ h ≤ -(t-r+x+2) := by
      clear hw hu' hv'
      replace hu := cost_ge hu
      replace hv := cost_ge hv
      omega
    rcases hh with pos | neg
    · by_cases z : x = 0
      · clear hu hv hw
        replace hu' := cost_ge hu'
        replace hv' := cost_ge hv'
        omega
      · exact Or.inl ⟨by omega, lt, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · clear hu hv hu' hv'
    replace hw := cost_ge hw
    omega

private theorem corner_value {t r x h d a b : ℤ} (hr : 4 ≤ r) (ht : 2*r-2 ≤ t)
    (ha : a=2*t-r-1) (hb : 2*b=(2*r-1)*a-1)
    (hx : 0 ≤ x) (hd : |d| ≤ t-x)
    (g : (x=r ∧ h=t-r ∧ d ≤ h-2) ∨
    (1 ≤ x ∧ x < r ∧ t-r+1 ≤ h) ∨
    (x=0 ∧ t-r+2 ≤ h) ∨
    (x ≤ r-2 ∧ h ≤ -(t-r+2))) :
    2*(a*r+b*(t-r)+1) ≤ |2*a*x+(2*b+1)*h-d| := by
  have ap : r+1 ≤ a := by omega
  have bp : a+1 ≤ b := by nlinarith
  have dd := abs_le.mp hd
  rcases g with ⟨rfl,rfl,h1⟩ | ⟨x1,_,h1⟩ | ⟨xz,h1⟩ | ⟨x2,h1⟩
  · apply le_trans _ (le_abs_self _); nlinarith
  · apply le_trans _ (le_abs_self _); nlinarith [mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ h-(t-r+1) by omega)]
  · apply le_trans _ (le_abs_self _); subst x; nlinarith [mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ h-(t-r+2) by omega)]
  · apply le_trans _ (neg_le_abs _); nlinarith [mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ -h-(t-r+2) by omega),
      mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ r-2-x by omega)]

private def reach (a b t q : ℤ) : Prop :=
  ∃ x h d : ℤ, (h-d)%2=0 ∧ cost x h d < t ∧ 2*a*x+(2*b+1)*h-d=2*q

private theorem boundary {t r x h d a b q : ℤ} (hr : 4 ≤ r) (ht : 2*r-2 ≤ t)
    (ha : a=2*t-r-1) (hb : 2*b=(2*r-1)*a-1) (he : r%2=0)
    (hp : (h-d)%2=0) (hc : cost x h d ≤ t)
    (hv : 2*a*x+(2*b+1)*h-d=2*q)
    (hq : |q| < a*r+b*(t-r)+1) : reach a b t q := by
  suffices pos : ∀ X H D Q : ℤ, 0 ≤ X → (H-D)%2=0 → cost X H D ≤ t →
      2*a*X+(2*b+1)*H-D=2*Q → |Q| < a*r+b*(t-r)+1 → reach a b t Q by
    rcases le_total 0 x with hx|hx
    · exact pos x h d q hx hp hc hv hq
    · obtain ⟨i,j,k,hp',hc',hv'⟩ := pos (-x) (-h) (-d) (-q) (by omega) (by omega)
        (by simpa [cost] using hc) (by linarith) (by simpa only [abs_neg] using hq)
      exact ⟨-i,-j,-k,by omega,by simpa [cost] using hc',by linarith⟩
  clear hp hc hv hq x h d q
  intro x h d q hx hp hc hv hq
  by_contra none
  have lo : ∀ i j k : ℤ, (j-k)%2=0 → 2*a*i+(2*b+1)*j-k=2*q → t ≤ cost i j k := by
    intro i j k e v
    exact le_of_not_gt fun lt => none ⟨i,j,k,e,lt,v⟩
  have eq := le_antisymm hc (lo x h d hp hv)
  have cv := corner hr ht hx hp he eq
    (lo _ _ _ (by omega) (by linarith))
    (lo _ _ _ (by omega) (by linarith))
    (lo _ _ _ (by omega) (by linarith))
    (lo _ _ _ (by omega) (by linarith))
    (lo _ _ _ (by omega) (by linarith))
  have d1 := cost_eq hx eq
  have bound := corner_value hr ht ha hb hx (abs_le.mpr ⟨by omega,by omega⟩) cv
  rw [hv] at bound
  simp only [abs_eq_max_neg] at hq bound
  omega

private theorem build_reach {t r a b : ℤ} (hr : 4 ≤ r) (ht : 2*r-2 ≤ t)
    (ha : a=2*t-r-1) (hb : 2*b=(2*r-1)*a-1) (he : r%2=0)
    (q : ℕ) (hq : (q : ℤ) ≤ a*r+b*(t-r)) : reach a b t q := by
  have ap : r+1 ≤ a := by omega
  have bp : a+1 ≤ b := by nlinarith
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases zero : q=0
    · subst q; exact ⟨0,0,0,by decide,by simp [cost]; omega,by simp⟩
    by_cases small : (q:ℤ)<a
    · obtain ⟨x,h,d,par,co,eq⟩ := ih (q-1) (by omega) (by omega)
      have step : reach a b t ((q:ℤ)+b) := by
        apply boundary (x:=x) (h:=h+1) (d:=d-1) hr ht ha hb he (by omega)
        · simp only [cost,abs_eq_max_neg] at co ⊢
          omega
        · have : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by omega
          linarith
        · rw [abs_of_nonneg (by omega : 0 ≤ (q:ℤ)+b)]
          nlinarith [mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ t-r-1 by omega)]
      obtain ⟨i,j,k,hp,hc,hv⟩ := step
      apply boundary (x:=i) (h:=j-1) (d:=k-1) hr ht ha hb he (by omega)
      · simp only [cost,abs_eq_max_neg] at hc ⊢
        omega
      · linarith
      · rw [abs_of_nonneg (by omega : 0 ≤ (q:ℤ))]; omega
    · obtain ⟨x,h,d,par,co,eq⟩ := ih (q-a.toNat) (by omega) (by omega)
      apply boundary (x:=x+1) (h:=h) (d:=d) hr ht ha hb he par
      · simp only [cost,abs_eq_max_neg] at co ⊢
        omega
      · have : ((q-a.toNat:ℕ):ℤ) = (q:ℤ)-a := by omega
        linarith
      · rw [abs_of_nonneg (by omega : 0 ≤ (q:ℤ))]; omega

theorem prescribed (n m : ℕ) (hn : 5<n) (hm : 1≤ m) (hu : 4*m<n) :
    let a := 2*((n:ℤ)+1)-(2*(m:ℤ)+2)-1
    let b := 4*(n:ℤ)*m-4*(m:ℤ)^2+3*n-5*m-2
    ∀ q : ℕ, q≤(P n m).toNat → ∃ x y z : ℤ, x*a+y*b+z*(b+1)=q ∧ |x|+|y|+|z|≤(n:ℤ) := by
  dsimp only
  let t : ℤ := n+1
  let r : ℤ := 2*m+2
  let a : ℤ := 2*t-r-1
  let b : ℤ := 4*(n:ℤ)*m-4*(m:ℤ)^2+3*n-5*m-2
  have hr : 4 ≤ r := by unfold r; omega
  have ht : 2*r-2 ≤ t := by unfold r t; omega
  have he : r%2=0 := by unfold r; omega
  have hb : 2*b=(2*r-1)*a-1 := by unfold b a t r; ring
  have ha : a=2*t-r-1 := rfl
  have ap : r+1 ≤ a := by omega
  have bp : a+1 ≤ b := by nlinarith
  have ep : P n m=a*r+b*(t-r) := by unfold P b a t r; ring
  have pos : 0 ≤ P n m := by
    rw [ep]
    exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
  intro q hq
  obtain ⟨x,h,d,par,co,eq⟩ := build_reach hr ht ha hb he q (by omega)
  let y := (h+d)/2
  let z := (h-d)/2
  have e : h=y+z := by unfold y z; omega
  have f : d=y-z := by unfold y z; omega
  refine ⟨x,y,z,?_,?_⟩
  · rw [e,f] at eq
    linarith
  · simp only [cost,abs_eq_max_neg] at co ⊢
    unfold t at co
    omega

theorem attainable (n m : ℕ) (hn : 5<n) (hm : 1≤ m) (hu : 4*m<n) :
    (P n m).toNat ∈ S n := by
  exact ⟨_,_,_,prescribed n m hn hm hu⟩

private theorem param_bound {n m : ℤ} (hn : 6 ≤ n) (hm : 0 ≤ m) (hu : m < n) :
    (0 < m ∧ 4*m<n) ∨ P n m < P n 1 ∨ P n m < P n (m-1) := by
  by_cases h0 : m=0
  · right; left; subst m; unfold P; nlinarith
  by_cases hl : 4*m<n
  · exact Or.inl ⟨by omega,hl⟩
  right
  by_cases h2 : 2*m ≤ n
  · right; unfold P
    nlinarith [mul_nonneg (show 0≤4*m-n by omega) (show 0≤3*n-4*m by omega)]
  · left
    have h3 : 4*m*(n-m)*(n-2*m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by omega) (by omega)) (by omega)
    unfold P
    nlinarith [mul_nonneg (show 0≤n-m by omega) (show 0≤10*m-n by omega)]

private theorem set_bounded (n : ℕ) : BddAbove (S n) := by
  let T := Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1)
  refine ⟨Fintype.card T, ?_⟩
  rintro t ⟨i,j,k,h⟩
  have rep (q : Fin (t+1)) : ∃ x y z : ℤ, x*i+y*j+z*k=q.val ∧ |x|+|y|+|z|≤(n:ℤ) :=
    h q.val (by omega)
  choose x y z eq bd using rep
  have enc (q : Fin (t+1)) : ∃ v : T, ((v.1.val:ℤ)=x q+n ∧
      (v.2.1.val:ℤ)=y q+n ∧ (v.2.2.val:ℤ)=z q+n) := by
    have b := bd q
    simp only [abs_eq_max_neg] at b
    exact ⟨(⟨(x q+n).toNat,by omega⟩,⟨(y q+n).toNat,by omega⟩,⟨(z q+n).toNat,by omega⟩),
      by simp only; omega,by simp only; omega,by simp only; omega⟩
  choose f ef using enc
  have inj : Function.Injective f := by
    intro q r e
    have c := ef q
    rw [e] at c
    have c' := ef r
    have hq := eq q
    rw [show x q=x r by omega,show y q=y r by omega,show z q=z r by omega,eq r] at hq
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at this
  exact Nat.le_of_succ_le this

theorem best_param (n : ℕ) (hn : 5<n) :
    ∃ m : ℕ, 1≤ m ∧ 4*m<n ∧ (Finset.range n).sup (fun j => (P n j).toNat)=(P n m).toNat := by
  obtain ⟨m,mem,top⟩ := Finset.exists_max_image (Finset.range n) (fun j => P n j)
    ⟨1,Finset.mem_range.mpr (by omega)⟩
  have lt := Finset.mem_range.mp mem
  have good : 0 < (m:ℤ) ∧ 4*(m:ℤ)<n := by
    rcases param_bound (m:=m) (n:=n) (by omega) (by omega) (by omega) with g|g|g
    · exact g
    · have := top 1 (Finset.mem_range.mpr (by omega))
      norm_num at this
      omega
    · have h : m ≠ 0 := by
        intro h; subst m
        have := top 1 (Finset.mem_range.mpr (by omega))
        norm_num [P] at this
        nlinarith
      have := top (m-1) (Finset.mem_range.mpr (by omega))
      rw [show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega] at this
      omega
  refine ⟨m,by omega,by omega,le_antisymm ?_ (Finset.le_sup (f:=fun j : ℕ => (P n j).toNat) mem)⟩
  exact Finset.sup_le fun j hj => Int.toNat_le_toNat (top j hj)

theorem lower (n : ℕ) (hn : 5 < n) :
    (Finset.range n).sup (fun m => (P n m).toNat) ≤ a n := by
  obtain ⟨m,hm,hu,e⟩ := best_param n hn
  rw [e]
  exact le_csSup (set_bounded n) (attainable n m hn hm hu)

private theorem diamond_inj {n : ℕ} {x d u v : ℤ}
    (h : |x|+|d|≤(n:ℤ)) (g : |u|+|v|≤(n:ℤ))
    (e : (n:ℤ)*(x+d)+x = (n:ℤ)*(u+v)+u) : x=u ∧ d=v := by
  have eq : (n:ℤ)*((x+d)-(u+v))=u-x := by linarith
  have eq' : ((n:ℤ)+1)*((x+d)-(u+v))=d-v := by linarith
  simp only [abs_eq_max_neg] at h g
  rcases lt_trichotomy ((x+d)-(u+v)) 0 with a|a|a
  · have b := mul_le_mul_of_nonneg_left (show x+d-(u+v)≤-1 by omega) (Int.natCast_nonneg n)
    have c := mul_le_mul_of_nonneg_left (show x+d-(u+v)≤-1 by omega) (show (0:ℤ)≤n+1 by omega)
    linarith [le_max_left x (-x),le_max_right d (-d),le_max_right u (-u),le_max_left v (-v)]
  · rw [a,mul_zero] at eq
    omega
  · have b := mul_le_mul_of_nonneg_left (show x+d-(u+v)≥1 by omega) (Int.natCast_nonneg n)
    have c := mul_le_mul_of_nonneg_left (show x+d-(u+v)≥1 by omega) (show (0:ℤ)≤n+1 by omega)
    linarith [le_max_right x (-x),le_max_left d (-d),le_max_left u (-u),le_max_right v (-v)]

private theorem diamond_code {n : ℕ} {x d : ℤ} (h : |x|+|d|≤(n:ℤ)) :
    ∃ i : Fin (2*n*(n+1)+1), (i.val:ℤ)=(n:ℤ)*(x+d)+x+n*(n+1) := by
  simp only [abs_eq_max_neg] at h
  have a := mul_le_mul_of_nonneg_left (show x+d≤(n:ℤ) by omega) (Int.natCast_nonneg n)
  have b := mul_le_mul_of_nonneg_left (show -(n:ℤ)≤x+d by omega) (Int.natCast_nonneg n)
  let y := (n:ℤ)*(x+d)+x+n*(n+1)
  have l : 0 ≤ y := by unfold y; linarith [show -(n:ℤ)≤x by omega]
  have r : y ≤ ((2*n*(n+1):ℕ):ℤ) := by
    unfold y
    push_cast
    linarith [show x≤(n:ℤ) by omega]
  exact ⟨⟨y.toNat, by omega⟩,Int.toNat_of_nonneg l⟩

theorem pair_bound {n t : ℕ} {i j k : ℤ} (big : 2*n*(n+1)+1 ≤ t)
    (h : ∀ m : ℕ, m ≤ t → ∃ x y z : ℤ, x*i+y*j+z*k=m ∧ |x|+|y|+|z|≤(n:ℤ)) :
    |j+k| ≤ ((2*n*(n+1)+1:ℕ):ℤ) := by
  let N := 2*n*(n+1)+1
  have rep (q : Fin (N+1)) : ∃ x y z : ℤ, x*i+y*j+z*k=q.val ∧ |x|+|y|+|z|≤(n:ℤ) :=
    h q.val (Nat.le_trans (Nat.le_of_lt_succ q.isLt) big)
  choose x y z eq bd using rep
  have g (q : Fin (N+1)) : |x q|+|y q-z q|≤(n:ℤ) := by
    have b := bd q
    simp only [abs_eq_max_neg] at b ⊢
    omega
  choose f ef using fun q => diamond_code (g q)
  have hn : ¬Function.Injective f := by
    intro inj
    have hh := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    unfold N at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨q,r,e,neq⟩ := hn
  have c := ef q
  rw [e] at c
  obtain ⟨xx,dd⟩ := diamond_inj (g q) (g r) (by have := ef r; omega)
  have mul : (q.val:ℤ)-r.val=(j+k)*(z q-z r) := by
    rw [← eq q,← eq r,xx,show y q=y r+(z q-z r) by omega]
    ring
  have pos : z q-z r ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at mul
    exact neq (Fin.ext (by omega))
  have step := mul_le_mul_of_nonneg_left (show 1≤|z q-z r| by simp only [abs_eq_max_neg]; omega) (abs_nonneg (j+k))
  rw [mul_one,← abs_mul,← mul] at step
  change |j+k| ≤ (N:ℤ)
  simp only [abs_eq_max_neg] at step ⊢; omega

theorem pair_abs_bound {n t : ℕ} {i j k : ℤ} (big : 2*n*(n+1)+1 ≤ t)
    (h : ∀ m : ℕ, m ≤ t → ∃ x y z : ℤ, x*i+y*j+z*k=m ∧ |x|+|y|+|z|≤(n:ℤ)) :
    |j|+|k| ≤ ((2*n*(n+1)+1:ℕ):ℤ) := by
  have u := pair_bound big h
  have v := pair_bound (i:=i) (j:=j) (k:=-k) big (by
    intro m hm
    obtain ⟨x,y,z,e,b⟩ := h m hm
    exact ⟨x,y,-z,by rw [neg_mul_neg]; exact e,by rw [abs_neg]; exact b⟩)
  simp only [abs_eq_max_neg] at u v ⊢
  omega

def shortened (n : ℕ) (i j k q : ℤ) : Prop :=
  ∃ x y z : ℤ, x*i+y*j+z*k=q ∧ |x|+|y|+|z|≤(n:ℤ)

def shell_ok (n t : ℕ) (i j k : ℤ) : Prop :=
  ∀ x y z : ℤ, |x|+|y|+|z|=(n:ℤ)+1 → |x*i+y*j+z*k|≤(t:ℤ) →
    shortened n i j k (x*i+y*j+z*k)

private theorem step_coord {x i q T : ℤ} (hi : |i|≤T) (hq : |q|≤T)
    (sg : (0<q ∧ 0<x*i) ∨ (q<0 ∧ x*i<0)) :
    ∃ d : ℤ, |d|=1 ∧ |x-d|+1=|x| ∧ |q-d*i|≤T := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · refine ⟨-1,by decide,by simp only [abs_eq_max_neg]; omega,?_⟩
    rw [neg_mul,one_mul]
    simp only [abs_eq_max_neg] at hi hq ⊢
    rcases sg with ⟨_,h⟩|⟨_,h⟩
    · have : i<0 := lt_of_not_ge fun a => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx.le a)) h
      omega
    · have : 0< i := lt_of_not_ge fun a => (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hx.le a)) h
      omega
  · subst x; simp at sg
  · refine ⟨1,by decide,by simp only [abs_eq_max_neg]; omega,?_⟩
    rw [one_mul]
    simp only [abs_eq_max_neg] at hi hq ⊢
    rcases sg with ⟨_,h⟩|⟨_,h⟩
    · have : 0< i := lt_of_not_ge fun a => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le a)) h
      omega
    · have : i<0 := lt_of_not_ge fun a => (not_lt_of_ge (mul_nonneg hx.le a)) h
      omega

private theorem shell_step {n t : ℕ} {i j k q : ℤ} (g : shell_ok n t i j k) (hq : |q|≤(t:ℤ))
    {a b c : ℤ} (unit : |a|+|b|+|c|=1)
    (r : shortened n i j k (q-(a*i+b*j+c*k))) : shortened n i j k q := by
  obtain ⟨x,y,z,e,h⟩ := r
  have bd : |x+a|+|y+b|+|z+c|≤(n:ℤ)+1 := by
    linarith [abs_add_le x a,abs_add_le y b,abs_add_le z c]
  have eq : (x+a)*i+(y+b)*j+(z+c)*k=q := by linarith
  rcases lt_or_eq_of_le bd with lt|eq'
  · exact ⟨x+a,y+b,z+c,eq,by omega⟩
  · rw [← eq] at hq ⊢
    exact g _ _ _ eq' hq

theorem shell_suffices {n t : ℕ} {i j k : ℤ} (hi : |i|≤(t:ℤ)) (hj : |j|≤(t:ℤ))
    (hk : |k|≤(t:ℤ)) (g : shell_ok n t i j k) (one : shortened n i j k 1) :
    ∀ m : ℕ, m≤t → shortened n i j k m := by
  have aux (r : ℕ) (x y z q : ℤ) (len : |x|+|y|+|z|≤(r:ℤ))
      (val : x*i+y*j+z*k=q) (hq : |q|≤(t:ℤ)) : shortened n i j k q := by
    induction r generalizing x y z q with
    | zero =>
      simp only [Nat.cast_zero,abs_eq_max_neg] at len
      rw [show x=0 by omega,show y=0 by omega,show z=0 by omega] at val
      exact ⟨0,0,0,val,by simp⟩
    | succ r ih =>
      by_cases h : q=0
      · exact ⟨0,0,0,by simp [h],by simp⟩
      have pick : ((0<q ∧ 0<x*i) ∨ (q<0 ∧ x*i<0)) ∨
          ((0<q ∧ 0<y*j) ∨ (q<0 ∧ y*j<0)) ∨ ((0<q ∧ 0<z*k) ∨ (q<0 ∧ z*k<0)) := by omega
      rcases pick with p|p|p
      · obtain ⟨d,u,e,b⟩ := step_coord hi hq p
        apply shell_step (a:=d) (b:=0) (c:=0) g hq (by simpa using u)
        simpa only [zero_mul,add_zero] using ih (x-d) y z (q-d*i) (by omega) (by linarith) b
      · obtain ⟨d,u,e,b⟩ := step_coord hj hq p
        apply shell_step (a:=0) (b:=d) (c:=0) g hq (by simpa using u)
        simpa only [zero_mul,add_zero,zero_add] using ih x (y-d) z (q-d*j) (by omega) (by linarith) b
      · obtain ⟨d,u,e,b⟩ := step_coord hk hq p
        apply shell_step (a:=0) (b:=0) (c:=d) g hq (by simpa using u)
        simpa only [zero_mul,zero_add] using ih x y (z-d) (q-d*k) (by omega) (by linarith) b
  intro m hm
  obtain ⟨x,y,z,e,_⟩ := one
  let r := |(m:ℤ)*x|+|(m:ℤ)*y|+|(m:ℤ)*z|
  exact aux r.toNat (m*x) (m*y) (m*z) m (by unfold r; omega)
    (by linarith [congrArg (fun a : ℤ => (m:ℤ)*a) e]) (by simp only [abs_eq_max_neg]; omega)

def small_triple (n : ℕ) (i j k : ℤ) : Prop :=
  let b : ℤ := ((2*n*(n+1)+1 : ℕ) : ℤ)
  |i|+|j|≤b ∧ |i|+|k|≤b ∧ |j|+|k|≤b

theorem exact_reduction (n : ℕ) (hn : 5<n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
    ∀ i j k : ℤ, small_triple n i j k → shortened n i j k 1 →
      ¬shell_ok n ((Finset.range n).sup (fun m => (P n m).toNat)+1) i j k := by
  let M := (Finset.range n).sup (fun m => (P n m).toNat)
  have big : 2*n*(n+1)+1 ≤ M+1 := by
    have h : (P n 0).toNat ≤ M := Finset.le_sup (f:=fun m : ℕ => (P n m).toNat)
      (Finset.mem_range.mpr (show 0<n by omega))
    have hh : ((2*n*(n+1):ℕ):ℤ) ≤ P n 0 := by
      unfold P
      push_cast
      nlinarith
    omega
  constructor
  · intro eq i j k sm one ok
    change a n=M at eq
    simp only [small_triple,abs_eq_max_neg] at sm
    have cov := shell_suffices (i:=i) (j:=j) (k:=k) (by simp only [abs_eq_max_neg]; omega)
      (by simp only [abs_eq_max_neg]; omega) (by simp only [abs_eq_max_neg]; omega) ok one
    have bad : M+1 ≤ a n := le_csSup (set_bounded n) (show M+1 ∈ S n from ⟨i,j,k,cov⟩)
    omega
  · intro forbid
    refine le_antisymm (csSup_le ?_ ?_) (lower n hn)
    · exact ⟨0,0,0,0,by intro m h; exact ⟨0,0,0,by simp [show m=0 by omega],by simp⟩⟩
    rintro t ⟨i,j,k,h⟩
    change t≤M
    by_contra bad
    have b : 2*n*(n+1)+1≤t := by omega
    have sm : small_triple n i j k := by
      refine ⟨pair_abs_bound (i:=k) b ?_,pair_abs_bound (i:=j) b ?_,pair_abs_bound b h⟩
      · intro m hm
        obtain ⟨x,y,z,e,c⟩ := h m hm
        exact ⟨z,x,y,by linarith,by omega⟩
      · intro m hm
        obtain ⟨x,y,z,e,c⟩ := h m hm
        exact ⟨y,x,z,by linarith,by omega⟩
    apply forbid i j k sm (by simpa [shortened] using h 1 (by omega))
    intro x y z _ val
    let q := x*i+y*j+z*k
    change |q|≤((M+1:ℕ):ℤ) at val
    change shortened n i j k q
    simp only [abs_eq_max_neg] at val
    rcases le_total 0 q with hq|hq
    · simpa [shortened,Int.toNat_of_nonneg hq] using h q.toNat (by omega)
    · obtain ⟨u,v,w,e,c⟩ := h (-q).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at e
      exact ⟨-u,-v,-w,by linarith,by simpa using c⟩

theorem cube_round {a b c x y z : ℝ} (ha : 0≤a) (hb : a≤b) (hc : b≤ c)
    (hx : 0≤x) (ux : x≤1) (hy : 0≤y) (uy : y≤1) (hz : 0≤z) (uz : z≤1) :
    ∃ i j k : ℤ, |(i:ℝ)-x|+|(j:ℝ)-y|+|(k:ℝ)-z|≤3/2 ∧
      ((i:ℝ)-x)*a+(j-y)*b+(k-z)*c≤|a+b-c|/2 := by
  have h₁ := ha.trans hb
  have h₂ := h₁.trans hc
  have nn := abs_nonneg (a+b-c)
  rcases le_total (x+y+z) (3/2) with h|h
  · refine ⟨0,0,0,?_⟩
    simp only [Int.cast_zero,zero_sub,abs_neg,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz]
    exact ⟨h,by linarith only [nn,mul_nonneg hx ha,mul_nonneg hy h₁,mul_nonneg hz h₂]⟩
  by_cases u : y+z-x≤1/2
  · refine ⟨1,0,0,?_⟩
    simp only [Int.cast_zero,Int.cast_one,zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonneg hz,
      abs_of_nonneg (sub_nonneg.mpr ux)]
    exact ⟨by linarith,by linarith only [nn,mul_le_mul_of_nonneg_right (show 1-x≤y+z by linarith) ha,
      mul_le_mul_of_nonneg_left hb hy,mul_le_mul_of_nonneg_left (hb.trans hc) hz]⟩
  by_cases v : x+z-y≤1/2
  · refine ⟨0,1,0,?_⟩
    simp only [Int.cast_zero,Int.cast_one,zero_sub,abs_neg,abs_of_nonneg hx,abs_of_nonneg hz,
      abs_of_nonneg (sub_nonneg.mpr uy)]
    exact ⟨by linarith,by linarith only [nn,mul_nonneg hx ha,
      mul_le_mul_of_nonneg_right (show 1-y≤z by linarith) h₁,mul_le_mul_of_nonneg_left hc hz]⟩
  by_cases w : x+y-z≤1/2
  · refine ⟨0,0,1,?_⟩
    simp only [Int.cast_zero,Int.cast_one,zero_sub,abs_neg,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg (sub_nonneg.mpr uz)]
    refine ⟨by linarith,?_⟩
    have g := mul_le_mul_of_nonneg_left (neg_le_abs (a+b-c)) (sub_nonneg.mpr uz)
    linarith only [g,mul_le_mul_of_nonneg_right (show 1-z≤x by linarith) ha,
      mul_le_mul_of_nonneg_right (show 1-z≤y by linarith) h₁,
      mul_le_mul_of_nonneg_right (show 1-z≤1/2 by linarith) nn]
  refine ⟨1,1,0,?_⟩
  simp only [Int.cast_zero,Int.cast_one,zero_sub,abs_neg,abs_of_nonneg hz,
    abs_of_nonneg (sub_nonneg.mpr ux),abs_of_nonneg (sub_nonneg.mpr uy)]
  refine ⟨by linarith,?_⟩
  linarith only [le_abs_self (a+b-c),mul_le_mul_of_nonneg_right (show 1/2≤x by linarith) ha,
    mul_le_mul_of_nonneg_right (show 1/2≤y by linarith) h₁,
    mul_le_mul_of_nonneg_right (show 1/2≤z by linarith) h₂]

theorem joint_round {a b c : ℝ} (ha : 0≤a) (hb : a≤b) (hc : b≤ c) (x y z : ℝ) :
    ∃ u v w : ℤ, |(u:ℝ)-x|+|(v:ℝ)-y|+|(w:ℝ)-z|≤3/2 ∧
      -(3/2)*c≤((u:ℝ)-x)*a+(v-y)*b+(w-z)*c ∧
      ((u:ℝ)-x)*a+(v-y)*b+(w-z)*c≤|a+b-c|/2 := by
  have lo (x : ℝ) : 0≤x-⌊x⌋ := sub_nonneg.mpr (Int.floor_le x)
  have hi (x : ℝ) : x-⌊x⌋≤1 := by linarith [Int.lt_floor_add_one x]
  obtain ⟨i,j,k,p,q⟩ := cube_round ha hb hc (lo x) (hi x) (lo y) (hi y) (lo z) (hi z)
  have h₁ := ha.trans hb
  have h₂ := h₁.trans hc
  have g {a : ℝ} (x : ℝ) (h : 0≤a) (u : a≤ c) : -(|x| * c)≤x*a := by
    linarith only [mul_le_mul_of_nonneg_right (neg_le_abs x) h,mul_le_mul_of_nonneg_left u (abs_nonneg x)]
  refine ⟨i+⌊x⌋,j+⌊y⌋,k+⌊z⌋,?_⟩
  simp only [Int.cast_add,add_sub_right_comm]
  rw [show (i:ℝ)-x+⌊x⌋=i-(x-⌊x⌋) by ring,show (j:ℝ)-y+⌊y⌋=j-(y-⌊y⌋) by ring,
      show (k:ℝ)-z+⌊z⌋=k-(z-⌊z⌋) by ring]
  rw [← add_sub_right_comm a b c]
  refine ⟨p,?_,q⟩
  linarith only [mul_le_mul_of_nonneg_right p h₂,g (i-(x-⌊x⌋)) ha (hb.trans hc),
    g (j-(y-⌊y⌋)) h₁ hc,g (k-(z-⌊z⌋)) h₂ le_rfl]

theorem round_both {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (ac : a≤ c) (bc : b≤ c) (x y z : ℝ) :
    ∃ u v w : ℤ, |(u:ℝ)-x|+|(v:ℝ)-y|+|(w:ℝ)-z|≤3/2 ∧
      -(3/2)*c≤((u:ℝ)-x)*a+(v-y)*b+(w-z)*c ∧
      ((u:ℝ)-x)*a+(v-y)*b+(w-z)*c≤|a+b-c|/2 := by
  rcases le_total a b with h|h
  · exact joint_round ha h bc x y z
  obtain ⟨v,u,w,p⟩ := joint_round hb h ac y x z
  exact ⟨u,v,w,by simpa only [add_comm a b,add_comm |(u:ℝ)-x|,add_comm (((u:ℝ)-x)*a)] using p⟩

theorem section_sharp {n t : ℕ} {a b c : ℤ}
    (ha : 0≤a) (hb : 0≤b) (hc : b≤ c) (ac : a≤ c) (size : c≤(t:ℤ))
    (cov : ∀ m : ℕ, m≤t → ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ))
    (x y z : ℝ) (level : x*a+y*b+z*c=(t:ℝ)-|(a:ℝ)+b-c|/2) :
    ∃ i j k : ℤ, i*a+j*b+k*c=0 ∧
      |x-i|+|y-j|+|z-k|≤(n:ℝ)+3/2 := by
  obtain ⟨u,v,w,h₁,pair⟩ := round_both (a:=(a:ℝ)) (b:=(b:ℝ)) (c:=(c:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast ac) (by exact_mod_cast hc) x y z
  have size' : (c:ℝ)≤(t:ℝ) := by exact_mod_cast size
  have lim : |(a:ℝ)+b-c|≤(c:ℝ) := by
    exact_mod_cast (show |a+b-c|≤ c by rw [abs_le];omega)
  have bound : |u*a+v*b+w*c|≤(t:ℤ) := by
    rw [abs_le]
    have l : -(t:ℝ)≤(u:ℝ)*a+v*b+w*c := by linarith
    have r : (u:ℝ)*a+v*b+w*c≤(t:ℝ) := by linarith
    constructor
    · exact_mod_cast l
    · exact_mod_cast r
  have both (m : ℤ) (h : |m|≤(t:ℤ)) :
      ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ) := by
    rw [abs_le] at h
    rcases le_total 0 m with pos|neg
    · simpa [Int.toNat_of_nonneg pos] using cov m.toNat (by omega)
    obtain ⟨i,j,k,e,bd⟩ := cov (-m).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤ -m)] at e
    exact ⟨-i,-j,-k,by linarith,by simpa using bd⟩
  obtain ⟨i,j,k,eq,co⟩ := both _ bound
  refine ⟨u-i,v-j,w-k,by linarith,?_⟩
  have co' : |(i:ℝ)|+|(j:ℝ)|+|(k:ℝ)|≤(n:ℝ) := by exact_mod_cast co
  have aux (X : ℝ) (U I : ℤ) : |X-((U-I:ℤ):ℝ)| ≤ |(U:ℝ)-X|+|(I:ℝ)| := by
    rw [Int.cast_sub,abs_sub_comm (U:ℝ) X,show X-((U:ℝ)-I)=X-U+I by ring]
    exact abs_add_le _ _
  linarith [aux x u i,aux y v j,aux z w k]

namespace PairGrid

abbrev V := ℤ × ℤ

def area (p q : V) : ℤ := p.1*q.2-p.2*q.1

def along (k : ℤ) (p : V) : ℤ := p.1+k*p.2

theorem along_sub (k : ℤ) (p q : V) :
    along k (p-q) = along k p - along k q := by
  simp [along]
  ring

theorem unique_third {k : ℤ} {e w z : V}
    (hw : 0 < along k w) (hw' : along k w < along k e)
    (hz : 0 < along k z) (hz' : along k z < along k e)
    (one : |area e w| = 1) (eq : area e w = area e z) : w=z := by
  have mul : (along k w-along k z)*area e w = along k e * area w z := by
    have h : (along k w)*(area e w-area e z)=0 := by rw [eq,sub_self,mul_zero]
    unfold along area at *
    linarith
  have zero : area w z=0 := by
    have pos : 0 ≤ along k e := by omega
    simp only [abs_eq_max_neg] at one
    have bound : -along k e < along k e * area w z ∧ along k e * area w z < along k e := by
      rw [← mul]
      rcases (show area e w=1 ∨ area e w= -1 by omega) with s|s <;> rw [s] <;> omega
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := mul_le_mul_of_nonneg_left (show area w z ≤ -1 by omega) pos
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ area w z by omega) pos
      omega
  have nz : area e w≠0 := by intro h; simp [h] at one
  apply Prod.ext
  · apply mul_left_cancel₀ nz
    have h := congrArg (fun x => w.1*x) eq
    have g := congrArg (fun x => e.1*x) zero
    unfold area at *
    linarith
  · apply mul_left_cancel₀ nz
    have h := congrArg (fun x => w.2*x) eq
    have g := congrArg (fun x => e.2*x) zero
    unfold area at *
    linarith

def choiceOK (fits : V → V → Prop) (k : ℤ) (e w : V) : Prop :=
  fits e w ∧ 0 < along k w ∧ along k w < along k e ∧ |area e w|=1

theorem only_choice {fits : V → V → Prop} {k : ℤ}
    (noPair : ∀ e w, choiceOK fits k e w → ¬fits e (e-w))
    {e w z : V} (a : choiceOK fits k e w) (b : choiceOK fits k e z) : w=z := by
  obtain ⟨fw,hw,hw',aw⟩ := a
  obtain ⟨fz,hz,hz',az⟩ := b
  have cases : area e w=area e z ∨ area e w= -area e z := by
    simp only [abs_eq_max_neg] at aw az
    omega
  rcases cases with eq|eq
  · exact unique_third hw hw' hz hz' aw eq
  · have g : area e (e-w)=area e z := by
      simp only [area,Prod.fst_sub,Prod.snd_sub] at eq ⊢
      linarith
    have r := unique_third hz hz' (show 0<along k (e-w) by rw [along_sub]; omega)
      (by rw [along_sub]; omega) az g.symm
    exact False.elim (noPair e w ⟨fw,hw,hw',aw⟩ (r ▸ fz))

theorem potential {fits : V → V → Prop} {k : ℤ}
    (noPair : ∀ e w, choiceOK fits k e w → ¬fits e (e-w))
    (n : ℕ) : ∃ f : V → ℤ, ∀ e w, choiceOK fits k e w → along k e ≤ n →
      f e - f w - f (e-w) = area e w := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    rintro e w ⟨_,p,q,_⟩ le
    omega
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have ext (e : V) : ∃ v : ℤ, (along k e ≤ n → v=f e) ∧
        (along k e = (n:ℤ)+1 → ∀ w, choiceOK fits k e w → v=f w+f (e-w)+area e w) := by
      by_cases h : along k e = (n:ℤ)+1
      · by_cases existsW : ∃ w, choiceOK fits k e w
        · obtain ⟨w,hw⟩ := existsW
          exact ⟨f w+f (e-w)+area e w,by omega,fun _ z hz => by rw [only_choice noPair hw hz]⟩
        · exact ⟨0,by omega,fun _ w hw => False.elim (existsW ⟨w,hw⟩)⟩
      · exact ⟨f e,fun _ => rfl,fun he => False.elim (h he)⟩
    choose g hg using ext
    refine ⟨g,?_⟩
    intro e w hw le
    have p := hw.2.1
    have q := hw.2.2.1
    rw [(hg w).1 (by omega),(hg (e-w)).1 (by rw [along_sub]; omega)]
    by_cases h : along k e ≤ n
    · rw [(hg e).1 h]
      exact hf e w hw h
    · rw [(hg e).2 (by omega) w hw]
      omega

theorem balanced_pair {α : Type} (faces : Finset α) (e w : α → V) (sg : α → ℤ)
    {fits : V → V → Prop} {k : ℤ} (n : ℕ)
    (valid : ∀ i ∈ faces, choiceOK fits k (e i) (w i))
    (bound : ∀ i ∈ faces, along k (e i) ≤ n)
    (balanced : ∀ f : V → ℤ,
      (faces.sum fun i => sg i * (f (e i)-f (w i)-f (e i-w i)))=0)
    (nonzero : (faces.sum fun i => sg i * area (e i) (w i))≠0) :
    ∃ a b, choiceOK fits k a b ∧ fits a (a-b) := by
  by_contra none
  have noPair : ∀ a b, choiceOK fits k a b → ¬fits a (a-b) :=
    fun a b h g => none ⟨a,b,h,g⟩
  obtain ⟨f,h⟩ := potential noPair n
  apply nonzero
  refine Eq.trans ?_ (balanced f)
  exact Finset.sum_congr rfl fun i hi => by rw [h (e i) (w i) (valid i hi) (bound i hi)]

def directed (f : V → ℤ) (k : ℤ) (p q : V) : ℤ :=
  area p q - (if along k p < along k q then f (q-p)
              else if along k q < along k p then -f (p-q) else 0)

theorem flip (f : V → ℤ) (k : ℤ) (p q : V) :
    directed f k p q = -directed f k q p := by
  have h : area p q = -area q p := by unfold area; ring
  unfold directed
  split_ifs <;> omega

theorem translate (f : V → ℤ) (k : ℤ) (p q t : V) :
    directed f k (p+t) (q+t) = directed f k p q + area t (q-p) := by
  have d : area (p+t) (q+t) = area p q + area t (q-p) := by
    simp [area]
    ring
  have add (x : V) : along k (x+t)=along k x+along k t := by
    simp [along]
    ring
  unfold directed
  rw [d,add,add,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  split_ifs <;> omega

def path (F : V → V → ℤ) (p : ℕ → V) : ℕ → ℤ
  | 0 => 0
  | n+1 => path F p n + F (p n) (p (n+1))

theorem path_translate (f : V → ℤ) (k : ℤ) (p q : ℕ → V) (t : V)
    (h : ∀ i, q i = p i + t) (n : ℕ) :
    path (directed f k) q n =
    path (directed f k) p n + area t (p n-p 0) := by
  induction n with
  | zero => simp [path,area]
  | succ n ih =>
    rw [path,path,ih,h n,h (n+1),translate]
    simp only [area,Prod.fst_sub,Prod.snd_sub]
    ring

theorem strip (F : V → V → ℤ) (p q : ℕ → V)
    (sq : ∀ i, F (p i) (p (i+1)) + F (p (i+1)) (q (i+1)) =
      F (p i) (q i) + F (q i) (q (i+1))) (n : ℕ) :
    path F p n + F (p n) (q n) = F (p 0) (q 0) + path F q n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,path]
    have := sq n
    omega

theorem grid_obstruction (f : V → ℤ) (k : ℤ) (g : ℕ → ℕ → V) (m : ℕ)
    (xper : ∀ j, g m j = g 0 j + (1,0))
    (yper : ∀ i, g i m = g i 0 + (0,1))
    (sq : ∀ i j, directed f k (g i j) (g (i+1) j) +
      directed f k (g (i+1) j) (g (i+1) (j+1)) =
      directed f k (g i j) (g i (j+1)) +
      directed f k (g i (j+1)) (g (i+1) (j+1))) : False := by
  let row (j : ℕ) := path (directed f k) (fun i => g i j) m
  have step (j : ℕ) : row (j+1) = row j + (g 0 (j+1)).2 - (g 0 j).2 := by
    have h := strip (directed f k) (fun i => g i j) (fun i => g i (j+1)) (fun i => sq i j) m
    rw [xper,xper,translate] at h
    simp only [area,Prod.snd_sub,one_mul,zero_mul,sub_zero] at h
    unfold row
    omega
  have total (j : ℕ) : row j = row 0 + (g 0 j).2 - (g 0 0).2 := by
    induction j with
    | zero => omega
    | succ j ih => rw [step,ih]; omega
  have t := total m
  rw [yper] at t
  have b := path_translate f k (fun i => g i 0) (fun i => g i m) (0,1) yper m
  rw [xper] at b
  simp only [Prod.snd_add] at t
  simp only [area,Prod.fst_sub,Prod.fst_add,zero_mul,one_mul] at b
  unfold row at t
  omega

def cellOK (fits : V → V → Prop) (k : ℤ) (n : ℕ) (S : V → Prop) : Prop :=
  (∀ p q, S p → S q → along k p = along k q → p=q) ∧
  ∀ p q r, S p → S q → S r → along k p < along k q → along k q < along k r →
    choiceOK fits k (r-p) (q-p) ∧ along k (r-p) ≤ n

theorem cell_closed {fits : V → V → Prop} {k : ℤ} {n : ℕ} {S : V → Prop}
    (ok : cellOK fits k n S) (f : V → ℤ)
    (pot : ∀ e w, choiceOK fits k e w → along k e ≤ n →
      f e - f w - f (e-w) = area e w)
    (a b c : V) (ha : S a) (hb : S b) (hc : S c) :
    directed f k a b + directed f k b c = directed f k a c := by
  have sorted (p q r : V) (hp : S p) (hq : S q) (hr : S r)
      (u : along k p ≤ along k q) (v : along k q ≤ along k r) :
      directed f k p q + directed f k q r = directed f k p r := by
    rcases u.eq_or_lt with h|h
    · have eq := ok.1 p q hp hq h
      rw [eq]
      have := flip f k q q
      omega
    rcases v.eq_or_lt with g|g
    · have eq := ok.1 q r hq hr g
      rw [eq]
      have := flip f k r r
      omega
    obtain ⟨choice,bound⟩ := ok.2 p q r hp hq hr h g
    have e := pot _ _ choice bound
    rw [sub_sub_sub_cancel_right] at e
    have d : area (r-p) (q-p) = area p r - area p q - area q r := by
      simp only [area,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [d] at e
    simp only [directed,if_pos h,if_pos g,if_pos (h.trans g)]
    omega
  have ab := flip f k b a
  have bc := flip f k c b
  have ca := flip f k c a
  rcases le_total (along k a) (along k b) with u|u
  · rcases le_total (along k b) (along k c) with v|v
    · exact sorted a b c ha hb hc u v
    rcases le_total (along k a) (along k c) with w|w
    · have := sorted a c b ha hc hb w v
      omega
    · have := sorted c a b hc ha hb w u
      omega
  · rcases le_total (along k a) (along k c) with v|v
    · have := sorted b a c hb ha hc u v
      omega
    rcases le_total (along k b) (along k c) with w|w
    · have := sorted b c a hb hc ha w v
      omega
    · have := sorted c b a hc hb ha w u
      omega

theorem grid_pair {fits : V → V → Prop} (k : ℤ) (n : ℕ) (g : ℕ → ℕ → V) (m : ℕ)
    (xper : ∀ j, g m j = g 0 j + (1,0))
    (yper : ∀ i, g i m = g i 0 + (0,1))
    (cells : ∀ i j, ∃ S : V → Prop, cellOK fits k n S ∧
      S (g i j) ∧ S (g (i+1) j) ∧ S (g i (j+1)) ∧ S (g (i+1) (j+1))) :
    ∃ a b, choiceOK fits k a b ∧ fits a (a-b) := by
  by_contra none
  have noPair : ∀ a b, choiceOK fits k a b → ¬fits a (a-b) :=
    fun a b h g => none ⟨a,b,h,g⟩
  obtain ⟨f,h⟩ := potential noPair n
  apply grid_obstruction f k g m xper yper
  intro i j
  obtain ⟨S,ok,a,b,c,d⟩ := cells i j
  exact (cell_closed ok f h _ _ _ a b d).trans (cell_closed ok f h _ _ _ a c d).symm

private theorem remainder_point (d : ℤ) (hd : 1<d) (e w : V) (dv : d ∣ area e w) :
    ∃ a b : ℤ, ∃ p : V, 0≤a ∧ a<d ∧ 0≤b ∧ b<d ∧ 0<a+b ∧
      d*p.1=a*e.1+b*w.1 ∧ d*p.2=a*e.2+b*w.2 := by
  obtain ⟨q,hq⟩ := dv
  unfold area at hq
  have red (x y : ℤ) (u : V)
      (hy : ¬ d ∣ y) (px : d*u.1=x*e.1+y*w.1) (py : d*u.2=x*e.2+y*w.2) :
      ∃ a b : ℤ, ∃ p : V, 0≤a ∧ a<d ∧ 0≤b ∧ b<d ∧ 0<a+b ∧
        d*p.1=a*e.1+b*w.1 ∧ d*p.2=a*e.2+b*w.2 := by
    have x0 := Int.emod_nonneg x (show d ≠ 0 by omega)
    have y0 := Int.emod_nonneg y (show d ≠ 0 by omega)
    have y1 : y%d≠0 := fun h => hy (Int.dvd_of_emod_eq_zero h)
    refine ⟨x%d,y%d,(u.1-x/d*e.1-y/d*w.1,u.2-x/d*e.2-y/d*w.2),x0,
      Int.emod_lt_of_pos x (by omega),y0,Int.emod_lt_of_pos y (by omega),by omega,?_,?_⟩
    · simp only [Int.emod_def]
      linarith
    · simp only [Int.emod_def]
      linarith
  by_cases x : d ∣ e.1
  · by_cases y : d ∣ e.2
    · obtain ⟨a,ha⟩ := x
      obtain ⟨b,hb⟩ := y
      exact ⟨1,0,(a,b),by decide,hd,by decide,by omega,by decide,by simp [ha],by simp [hb]⟩
    obtain ⟨a,b,p,h⟩ := red (-w.2) e.2 (-q,0) y (by simp only; linarith) (by simp only; ring)
    exact ⟨a,b,p,h⟩
  obtain ⟨a,b,p,h⟩ := red (-w.1) e.1 (0,q) x (by simp only; ring) (by simp only; linarith)
  exact ⟨a,b,p,h⟩

theorem triangle_point (d : ℤ) (hd : 1<d) (e w : V) (dv : d ∣ area e w) :
    ∃ a b : ℤ, ∃ p : V, 0≤a ∧ a<d ∧ 0≤b ∧ b<d ∧ 0<a+b ∧ a+b≤d ∧
      d*p.1=a*e.1+b*w.1 ∧ d*p.2=a*e.2+b*w.2 := by
  obtain ⟨a,b,p,ha,ua,hb,ub,hs,hx,hy⟩ := remainder_point d hd e w dv
  by_cases h : a+b≤d
  · exact ⟨a,b,p,ha,ua,hb,ub,hs,h,hx,hy⟩
  exact ⟨d-a,d-b,e+w-p,by omega,by omega,by omega,by omega,by omega,by omega,
    by simp only [Prod.fst_sub,Prod.fst_add]; linarith,
    by simp only [Prod.snd_sub,Prod.snd_add]; linarith⟩

def vacant (e w : V) : Prop :=
  ∀ (d a b : ℤ) (p : V), 0 ≤ a → a < d → 0 ≤ b → b < d → 0 < a+b → a+b ≤ d →
    d*p.1=a*e.1+b*w.1 → d*p.2=a*e.2+b*w.2 → False

theorem vacant_unit {k : ℤ} {e w : V} (pos : 0 < along k w)
    (lt : along k w < along k e) (h : vacant e w) : |area e w|=1 := by
  have nz : area e w ≠ 0 := by
    intro z
    apply h (along k e) (along k w) 0 w pos.le lt (by omega) (by omega) (by omega) (by omega)
    · have t := congrArg (fun a : ℤ => k*a) z
      unfold along area at *
      linarith
    · unfold along area at *
      linarith
  have one : 1 ≤ |area e w| := by simp only [abs_eq_max_neg]; omega
  by_contra bad
  have dv : |area e w| ∣ area e w := by
    rcases le_total 0 (area e w) with v|v
    · rw [abs_of_nonneg v]
    · rw [abs_of_nonpos v]
      exact ⟨-1,by ring⟩
  obtain ⟨a,b,p,ha,ua,hb,ub,hs,us,hx,hy⟩ := triangle_point |area e w| (by omega) e w dv
  exact h _ a b p ha ua hb ub hs us hx hy

theorem cell_from_vacant {fits : V → V → Prop} {k : ℤ} {n : ℕ} {S : V → Prop}
    (sep : ∀ p q, S p → S q → along k p = along k q → p=q)
    (size : ∀ p q, S p → S q → along k (q-p) ≤ n)
    (place : ∀ p q r, S p → S q → S r → fits (r-p) (q-p))
    (empty : ∀ p q r, S p → S q → S r → p≠q → p≠r → q≠r → vacant (r-p) (q-p)) :
    cellOK fits k n S := by
  refine ⟨sep,?_⟩
  intro p q r hp hq hr x y
  have u : 0<along k (q-p) := by rw [along_sub]; omega
  have v : along k (q-p)<along k (r-p) := by rw [along_sub,along_sub]; omega
  have h := empty p q r hp hq hr (by intro e; rw [e] at x; omega)
    (by intro e; rw [e] at x; omega) (by intro e; rw [e] at y; omega)
  exact ⟨⟨place p q r hp hq hr,u,v,vacant_unit u v h⟩, size p r hp hr⟩

def separated (S : V → Prop) : Prop :=
  ∀ t : V, ∃ A B : ℤ, ∀ v : V, S v → v≠t →
    0 < A*(t.1-v.1)+B*(t.2-v.2)

theorem separated_vacant {S : V → Prop} (h : separated S)
    (p q r : V) (hp : S p) (hq : S q) (hr : S r)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) : vacant (r-p) (q-p) := by
  intro d a b u ha ua hb ub hab ud hx hy
  obtain ⟨A,B,sep⟩ := h (p+u)
  let l (v : V) := A*((p+u).1-v.1)+B*((p+u).2-v.2)
  have nn (v : V) (hv : S v) : 0≤l v := by
    by_cases e : v=p+u
    · simp [l,e]
    · exact le_of_lt (sep v hv e)
  have sum : (d-a-b)*l p + b*l q + a*l r = 0 := by
    have xx := congrArg (fun x : ℤ => A*x) hx
    have yy := congrArg (fun x : ℤ => B*x) hy
    unfold l
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at xx yy ⊢
    linarith only [xx,yy]
  have n₁ := mul_nonneg (show 0≤d-a-b by omega) (nn p hp)
  have n₂ := mul_nonneg hb (nn q hq)
  have n₃ := mul_nonneg ha (nn r hr)
  have forced (v : V) (hv : S v) (w : ℤ) (hw : 0<w) (eq : w*l v=0) : v=p+u := by
    by_contra ne
    have := mul_pos hw (show 0<l v from sep v hv ne)
    omega
  by_cases poss : 0<d-a-b
  · have pe := forced p hp (d-a-b) poss (by omega)
    by_cases pa : 0<a
    · exact pr (pe.trans (forced r hr a pa (by omega)).symm)
    · exact pq (pe.trans (forced q hq b (by omega) (by omega)).symm)
  · exact qr ((forced q hq b (by omega) (by omega)).trans
      (forced r hr a (by omega) (by omega)).symm)

private theorem integer_square (a : ℤ) (h : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne h with t|t
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos t.le (show a+1≤0 by omega)]
  · nlinarith [mul_nonneg t.le (show 0≤a-1 by omega)]

private theorem shift_bound (m x i a b : ℤ) (hm : 0≤ m) (hi : i=0 ∨ i=1) :
    m*(m-2)*(a-b)^2 + 2*m*(x-m*a)*(a-b) ≤
    (x+i-m*b)^2 - (x+i-m*a)^2 := by
  have nn : 0 ≤ (a-b)^2 + i*(a-b) := by
    rcases hi with h|h
    · rw [h,zero_mul,add_zero]; exact sq_nonneg _
    rw [h,one_mul]
    by_cases z : 0≤a-b
    · exact add_nonneg (sq_nonneg _) z
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b≤0 by omega) (show a-b+1≤0 by omega)]
  linarith only [mul_nonneg hm nn]

theorem near_min_separated {S : V → Prop} (H : V → ℤ) (x y m E : ℤ)
    (hm : 2≤ m) (small : E< m*(m-2))
    (supp : ∀ t : V, ∃ A B : ℤ, ∀ v : V, A*(t.1-v.1)+B*(t.2-v.2) ≤ H v-H t)
    (localMin : ∀ v : V, S v → ∃ i j : ℤ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧
      ∀ t : V, H v+(x+i-m*v.1)^2+(y+j-m*v.2)^2 ≤
        H t+(x+i-m*t.1)^2+(y+j-m*t.2)^2+E) : separated S := by
  intro t
  obtain ⟨a,b,s⟩ := supp t
  refine ⟨-a-2*m*(x-m*t.1),-b-2*m*(y-m*t.2),?_⟩
  intro v hv ne
  obtain ⟨i,j,hi,hj,h⟩ := localMin v hv
  have dist : 1 ≤ (t.1-v.1)^2+(t.2-v.2)^2 := by
    by_cases g : t.1=v.1
    · have g' : t.2≠v.2 := fun e => ne (Prod.ext g.symm e.symm)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (integer_square _ (by omega))
    · exact le_add_of_le_of_nonneg (integer_square _ (by omega)) (sq_nonneg _)
  have pos := mul_le_mul_of_nonneg_left dist
    (mul_nonneg (show 0≤ m by omega) (show 0≤ m-2 by omega))
  linarith only [pos,small,h t,s v,shift_bound m x i t.1 v.1 (by omega) hi,
    shift_bound m y j t.2 v.2 (by omega) hj]

def offset (m x y : ℤ) (v : V) : V := (x-m*v.1,y-m*v.2)

theorem periodic_min (m : ℕ) (hm : 0< m) (score : V → ℤ) (nn : ∀ p, 0≤ score p) :
    ∃ g : ℕ → ℕ → V, (∀ j, g m j=g 0 j+(1,0)) ∧ (∀ i, g i m=g i 0+(0,1)) ∧
      ∀ i j : ℕ, ∀ t : V, score (offset m i j (g i j)) ≤ score (offset m i j t) := by
  classical
  have exist (i j : ℕ) :
      ∃ v : V, ∀ t : V, score (offset m i j v) ≤ score (offset m i j t) := by
    let P (z : ℕ) := ∃ t : V, score (offset m i j t)=z
    have has : ∃ z, P z := ⟨_,(0,0),(Int.toNat_of_nonneg (nn _)).symm⟩
    obtain ⟨v,hv⟩ := Nat.find_spec has
    refine ⟨v,?_⟩
    intro t
    have h := Nat.find_min' has (m:=(score (offset m i j t)).toNat)
      (show P _ from ⟨t,(Int.toNat_of_nonneg (nn _)).symm⟩)
    have := nn (offset m i j t)
    omega
  choose v hv using exist
  let d (i j : ℕ) : V := ((i/m:ℕ),(j/m:ℕ))
  let g (i j : ℕ) := v (i%m) (j%m) + d i j
  refine ⟨g,?_,?_,?_⟩
  · intro j
    apply Prod.ext <;> simp [g,d,Int.ediv_self (show (m:ℤ) ≠ 0 by omega)]
  · intro i
    apply Prod.ext <;> simp [g,d,Int.ediv_self (show (m:ℤ) ≠ 0 by omega)]
  intro i j t
  have shift (r : V) : offset m i j r = offset m (i%m:ℕ) (j%m:ℕ) (r-d i j) := by
    have div (a : ℕ) : ((a%m:ℕ):ℤ)+(m:ℤ)*((a/m:ℕ):ℤ)=a := by
      exact_mod_cast Nat.mod_add_div a m
    apply Prod.ext
    · simp only [offset,d,Prod.fst_sub]
      linarith only [div i]
    · simp only [offset,d,Prod.snd_sub]
      linarith only [div j]
  rw [shift,shift t]
  unfold g
  rw [add_sub_cancel_right]
  exact hv _ _ _

def squareCost (F : V → ℤ) (p : V) : ℤ := F p + p.1^2+p.2^2

def cornerMin (F : V → ℤ) (m x y : ℤ) (v : V) : Prop :=
  ∃ i j : ℤ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧
    ∀ t : V, squareCost F (offset m (x+i) (y+j) v) ≤
      squareCost F (offset m (x+i) (y+j) t)

theorem corner_separated (F : V → ℤ) (m x y L : ℤ)
    (hm : 2≤ m) (small : 2*L< m*(m-2))
    (supp : ∀ p : V, ∃ A B : ℤ, ∀ r : V, A*(r.1-p.1)+B*(r.2-p.2) ≤ F r-F p)
    (lip : ∀ p : V, ∀ i j : ℤ, (i=0 ∨ i=1) → (j=0 ∨ j=1) →
      |F (p+(i,j))-F p| ≤ L) : separated (cornerMin F m x y) := by
  apply near_min_separated (fun v => F (offset m x y v)) x y m (2*L) hm small
  · intro t
    obtain ⟨a,b,ab⟩ := supp (offset m x y t)
    refine ⟨a*m,b*m,?_⟩
    intro v
    have h := ab (offset m x y v)
    simp only [offset] at h ⊢
    linarith only [h]
  · rintro v ⟨i,j,hi,hj,h⟩
    refine ⟨i,j,hi,hj,?_⟩
    intro t
    have vary (w : V) : |F (offset m (x+i) (y+j) w)-F (offset m x y w)| ≤ L := by
      rw [show offset m (x+i) (y+j) w=offset m x y w+(i,j) from
        Prod.ext (by simp [offset]; omega) (by simp [offset]; omega)]
      exact lip _ i j hi hj
    have a := abs_le.mp (vary v)
    have b := abs_le.mp (vary t)
    have c := h t
    simp only [squareCost,offset] at a b c ⊢
    omega

theorem mesh_pair {fits : V → V → Prop} (F : V → ℤ) (m n : ℕ) (L k : ℤ)
    (hm : 2≤(m:ℤ)) (small : 2*L<(m:ℤ)*(m-2)) (nn : ∀ p, 0≤F p)
    (supp : ∀ p : V, ∃ A B : ℤ, ∀ r : V, A*(r.1-p.1)+B*(r.2-p.2) ≤ F r-F p)
    (lip : ∀ p : V, ∀ i j : ℤ, (i=0 ∨ i=1) → (j=0 ∨ j=1) →
      |F (p+(i,j))-F p| ≤ L)
    (sep : ∀ x y : ℤ, ∀ p q, cornerMin F m x y p → cornerMin F m x y q →
      along k p = along k q → p=q)
    (bound : ∀ x y : ℤ, ∀ p q, cornerMin F m x y p → cornerMin F m x y q →
      along k (q-p) ≤ n)
    (place : ∀ x y : ℤ, ∀ p q r, cornerMin F m x y p → cornerMin F m x y q →
      cornerMin F m x y r → fits (r-p) (q-p)) :
    ∃ a b, |area a b|=1 ∧ fits a b ∧ fits a (a-b) := by
  have pos (p : V) : 0≤ squareCost F p :=
    add_nonneg (add_nonneg (nn _) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨g,hx,hy,opt⟩ := periodic_min m (by omega) (squareCost F) pos
  have ok (i j : ℕ) : cellOK fits k n (cornerMin F m i j) :=
    cell_from_vacant (sep i j) (bound i j) (place i j)
      (separated_vacant (corner_separated F m i j L hm small supp lip))
  have cells : ∀ i j, ∃ S : V → Prop, cellOK fits k n S ∧ S (g i j) ∧
      S (g (i+1) j) ∧ S (g i (j+1)) ∧ S (g (i+1) (j+1)) := by
    intro i j
    refine ⟨_,ok i j,⟨0,0,Or.inl rfl,Or.inl rfl,?_⟩,
      ⟨1,0,Or.inr rfl,Or.inl rfl,?_⟩,⟨0,1,Or.inl rfl,Or.inr rfl,?_⟩,
      ⟨1,1,Or.inr rfl,Or.inr rfl,?_⟩⟩
    · simpa using opt i j
    · simpa using opt (i+1) j
    · simpa using opt i (j+1)
    · simpa using opt (i+1) (j+1)
  obtain ⟨a,b,h,v⟩ := grid_pair k n g m hx hy cells
  exact ⟨a,b,h.2.2.2,h.1,v⟩

def triangleFits (F : V → ℤ) (m B : ℤ) (e w : V) : Prop :=
  ∃ p : V, F p ≤ B ∧ F (offset m p.1 p.2 e) ≤ B ∧ F (offset m p.1 p.2 w) ≤ B

private theorem radius_bound (z : ℤ) : -z≤z^2 ∧ z≤z^2 := by
  have t (u : ℤ) : u ≤ u^2 := by
    by_cases p : u≤0
    · exact p.trans (sq_nonneg _)
    nlinarith [mul_nonneg (show 0≤u by omega) (show 0≤u-1 by omega)]
  exact ⟨by simpa using t (-z),t z⟩

private theorem projection_bound {m x B p q : ℤ} (hm : 2≤ m) (hb : 0≤B)
    (a : -B-1 ≤ x-m*p) (b : x-m*q≤B) : p-q<2*B+2 := by
  by_contra h
  have diff : m*(p-q)≤2*B+1 := by linarith
  have g := mul_le_mul_of_nonneg_right hm (show 0≤p-q by omega)
  omega

theorem covering_pair (F : V → ℤ) (m : ℕ) (L B : ℤ)
    (hm : 2≤(m:ℤ)) (small : 2*L<(m:ℤ)*(m-2)) (nn : ∀ p, 0≤F p)
    (supp : ∀ p : V, ∃ A D : ℤ, ∀ r : V, A*(r.1-p.1)+D*(r.2-p.2) ≤ F r-F p)
    (lip : ∀ p : V, ∀ i j : ℤ, (i=0 ∨ i=1) → (j=0 ∨ j=1) →
      |F (p+(i,j))-F p| ≤ L)
    (hb : 0≤B) (cover : ∀ x y : ℤ, ∃ v, squareCost F (offset m x y v) ≤ B) :
    ∃ a b, |area a b|=1 ∧ triangleFits F m (B+L) a b ∧ triangleFits F m (B+L) a (a-b) := by
  let k := 2*B+2
  have pk : 0 ≤ k := by unfold k; omega
  have close (x y : ℤ) (v : V) (hv : cornerMin F m x y v) :
      -B-1≤x-m*v.1 ∧ x-m*v.1≤B ∧ -B-1≤y-m*v.2 ∧ y-m*v.2≤B ∧
      F (offset m x y v)≤B+L := by
    obtain ⟨i,j,hi,hj,h⟩ := hv
    obtain ⟨t,ht⟩ := cover (x+i) (y+j)
    have u := (h t).trans ht
    let r := offset m (x+i) (y+j) v
    have c : F r+r.1^2+r.2^2 ≤ B := u
    have rad : -B≤ r.1 ∧ r.1≤B ∧ -B≤ r.2 ∧ r.2≤B ∧ F r≤B := by
      have := nn r
      have a := radius_bound r.1
      have b := radius_bound r.2
      omega
    have e : offset m x y v+(i,j) = r :=
      Prod.ext (by simp [r,offset]; omega) (by simp [r,offset]; omega)
    have g := abs_le.mp (lip (offset m x y v) i j hi hj)
    rw [e] at g
    have z : F (offset m x y v)≤B+L := by omega
    simp only [r,offset] at rad z ⊢
    omega
  have gap (x y : ℤ) (p q : V) (hp : cornerMin F m x y p) (hq : cornerMin F m x y q) :
      p.1-q.1<k ∧ p.2-q.2<k := by
    obtain ⟨a,_,b,_,_⟩ := close x y p hp
    obtain ⟨_,c,_,d,_⟩ := close x y q hq
    exact ⟨projection_bound hm hb a c,projection_bound hm hb b d⟩
  apply mesh_pair F m (k+k*k).toNat L k hm small nn supp lip
  · intro x y p q hp hq eq
    have u := gap x y p q hp hq
    have v := gap x y q p hq hp
    unfold along at eq
    have g : p.2=q.2 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · have := mul_le_mul_of_nonneg_left (show p.2+1≤q.2 by omega) pk
        linarith [u.1]
      · have := mul_le_mul_of_nonneg_left (show q.2+1≤p.2 by omega) pk
        linarith [v.1]
    rw [g] at eq
    exact Prod.ext (by omega) g
  · intro x y p q hp hq
    have u := gap x y q p hq hp
    have v := mul_le_mul_of_nonneg_left u.2.le pk
    simp only [along,Prod.fst_sub,Prod.snd_sub]
    omega
  · intro x y p q r hp hq hr
    have eq (t : V) : offset m (offset m x y p).1 (offset m x y p).2 (t-p)=offset m x y t :=
      Prod.ext (by simp [offset]; ring) (by simp [offset]; ring)
    refine ⟨offset m x y p,(close _ _ _ hp).2.2.2.2,?_,?_⟩
    · rw [eq]; exact (close _ _ _ hr).2.2.2.2
    · rw [eq]; exact (close _ _ _ hq).2.2.2.2

abbrev Form := ℤ × ℤ × ℤ
def lin (a : Form) (p : V) := a.1*p.1 + a.2.1*p.2 + a.2.2
def slope (a : Form) := |a.1|+|a.2.1|
def oct (a b c : Form) (p : V) := |lin a p| + |lin b p| + |lin c p|

theorem lin_support (a : Form) (p : V) :
    ∃ A D : ℤ, ∀ r : V, A*(r.1-p.1)+D*(r.2-p.2) ≤ |lin a r|-|lin a p| := by
  rcases le_total 0 (lin a p) with h|h
  · refine ⟨a.1,a.2.1,?_⟩
    intro r
    rw [abs_of_nonneg h]
    have u := le_abs_self (lin a r)
    unfold lin at u ⊢
    linarith only [u]
  · refine ⟨-a.1,-a.2.1,?_⟩
    intro r
    rw [abs_of_nonpos h]
    have u := neg_le_abs (lin a r)
    unfold lin at u ⊢
    linarith only [u]

theorem lin_lip (a : Form) (p : V) (i j : ℤ) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) :
    abs (|lin a (p+(i,j))| - |lin a p|) ≤ slope a := by
  have h : lin a (p+(i,j))-lin a p=a.1*i+a.2.1*j := by
    simp only [lin,Prod.fst_add,Prod.snd_add]
    ring
  apply le_trans (show abs (|lin a (p+(i,j))| - |lin a p|) ≤ |lin a (p+(i,j))-lin a p| by simp only [abs_eq_max_neg]; omega)
  rw [h]
  apply le_trans (abs_add_le _ _)
  unfold slope
  rcases hi with u|u <;> rcases hj with v|v <;>
    simp only [u,v,mul_zero,mul_one,abs_eq_max_neg] <;> omega

theorem oct_pair (a b c : Form) (m : ℕ) (B : ℤ)
    (hm : 2≤(m:ℤ)) (small : 2*(slope a+slope b+slope c)<(m:ℤ)*(m-2))
    (hb : 0≤B) (cover : ∀ x y : ℤ, ∃ v, squareCost (oct a b c) (offset m x y v) ≤ B) :
    ∃ e w, |area e w|=1 ∧
      triangleFits (oct a b c) m (B+(slope a+slope b+slope c)) e w ∧
      triangleFits (oct a b c) m (B+(slope a+slope b+slope c)) e (e-w) := by
  apply covering_pair (oct a b c) m (slope a+slope b+slope c) B hm small _ _ _ hb cover
  · intro p
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  · intro p
    obtain ⟨a₁,a₂,ha⟩ := lin_support a p
    obtain ⟨b₁,b₂,hb'⟩ := lin_support b p
    obtain ⟨c₁,c₂,hc⟩ := lin_support c p
    refine ⟨a₁+b₁+c₁,a₂+b₂+c₂,?_⟩
    intro r
    unfold oct
    linarith only [ha r,hb' r,hc r]
  · intro p i j hi hj
    have ua := abs_le.mp (lin_lip a p i j hi hj)
    have ub := abs_le.mp (lin_lip b p i j hi hj)
    have uc := abs_le.mp (lin_lip c p i j hi hj)
    rw [abs_le]
    unfold oct
    omega

def amplify (k : ℤ) (a : Form) : Form := (k*a.1,k*a.2.1,k*a.2.2)

private theorem amp_slope {k : ℤ} (hk : 0<k) (a : Form) :
    slope (amplify k a) = k*slope a := by
  simp only [slope,amplify,abs_mul,abs_of_pos hk,mul_add]

private theorem amp_oct {k : ℤ} (hk : 0<k) (a b c : Form) (p : V) :
    oct (amplify k a) (amplify k b) (amplify k c) p = k*oct a b c p := by
  have aux (d : Form) : lin (amplify k d) p = k*lin d p := by
    simp only [lin,amplify]
    ring
  simp only [oct,aux,abs_mul,abs_of_pos hk,mul_add]

theorem approximate_oct_pair (a b c : Form) (m : ℕ) (K D T : ℤ)
    (hm : 2≤(m:ℤ)) (hk : 0<K)
    (small : 2*K*(slope a+slope b+slope c)<(m:ℤ)*(m-2))
    (hb : 0≤T+D)
    (cover : ∀ x y : ℤ, ∃ v, let p := offset m x y v
                            oct a b c p ≤ T ∧ p.1^2+p.2^2≤K*D) :
    ∃ e w, |area e w|=1 ∧
      triangleFits (oct a b c) m (T+D+(slope a+slope b+slope c)) e w ∧
      triangleFits (oct a b c) m (T+D+(slope a+slope b+slope c)) e (e-w) := by
  have ds : slope (amplify K a) + slope (amplify K b) + slope (amplify K c) =
      K*(slope a+slope b+slope c) := by simp only [amp_slope hk,mul_add]
  have ub (x y : ℤ) : ∃ v, squareCost (oct (amplify K a) (amplify K b) (amplify K c))
      (offset m x y v) ≤ K*(T+D) := by
    obtain ⟨v,h⟩ := cover x y
    dsimp only at h
    refine ⟨v,?_⟩
    rw [squareCost,amp_oct hk]
    linarith only [mul_le_mul_of_nonneg_left h.1 hk.le,h.2]
  obtain ⟨e,w,det,g,h⟩ := oct_pair (amplify K a) (amplify K b) (amplify K c)
    m (K*(T+D)) hm (by rw [ds]; linarith) (mul_nonneg hk.le hb) ub
  refine ⟨e,w,det,?_⟩
  rw [ds,← mul_add] at g h
  simp only [triangleFits,amp_oct hk,mul_le_mul_iff_right₀ hk] at g h ⊢
  exact ⟨g,h⟩

def dilate (m : ℤ) (a : Form) : Form := (a.1,a.2.1,m*a.2.2)
def minor (a b : Form) := a.1*b.2.1-a.2.1*b.1
def factor (a b : Form) (T : ℤ) :=
  (T+|a.2.2|)*slope b + (T+|b.2.2|)*slope a

private theorem slope_nn (a : Form) : 0≤ slope a := add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem weighted_bound (x z u v m T : ℤ) (hm : 0≤ m)
    (h : |x| ≤ m*T) (hu : |u|≤v) : |(x-m*z)*u| ≤ m*((T+|z|)*v) := by
  have s := abs_sub_le x 0 (m*z)
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hm] at s
  have a : |x-m*z| ≤ m*(T+|z|) := by linarith
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul a hu (abs_nonneg _) ((abs_nonneg _).trans a)

theorem coord_bounds (a b c : Form) (p : V) {m T : ℤ} (hm : 0≤ m)
    (h : oct (dilate m a) (dilate m b) (dilate m c) p ≤ m*T) (nz : minor a b≠0) :
    |p.1|≤ m*factor a b T ∧ |p.2|≤ m*factor a b T := by
  let x := lin (dilate m a) p
  let y := lin (dilate m b) p
  have hx : |x|≤ m*T := by
    unfold x
    unfold oct at h
    linarith only [h,abs_nonneg (lin (dilate m b) p),abs_nonneg (lin (dilate m c) p)]
  have hy : |y|≤ m*T := by
    unfold y
    unfold oct at h
    linarith only [h,abs_nonneg (lin (dilate m a) p),abs_nonneg (lin (dilate m c) p)]
  have det : 1≤|minor a b| := by simp only [abs_eq_max_neg]; omega
  have aux (z u v : ℤ) (hu : |u|≤ slope b) (hv : |v|≤ slope a)
      (eq : z * minor a b=(x-m*a.2.2)*u-(y-m*b.2.2)*v) : |z|≤ m*factor a b T := by
    have l := mul_le_mul_of_nonneg_left det (abs_nonneg z)
    rw [mul_one,← abs_mul,eq] at l
    have g := abs_sub_le ((x-m*a.2.2)*u) 0 ((y-m*b.2.2)*v)
    rw [sub_zero,zero_sub,abs_neg] at g
    unfold factor
    linarith only [l,g,weighted_bound x a.2.2 u _ m T hm hx hu,
      weighted_bound y b.2.2 v _ m T hm hy hv]
  constructor
  · apply aux _ b.2.1 a.2.1
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · simp only [x,y,minor,lin,dilate]
      ring
  · apply aux _ (-b.1) (-a.1)
    · rw [abs_neg]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_neg]; exact le_add_of_nonneg_right (abs_nonneg _)
    · simp only [x,y,minor,lin,dilate]
      ring

def slack (a b c : Form) (d T : ℤ) :=
  d*(2*factor a b T ^ 2)+(slope a+slope b+slope c)

theorem scaled_grid_pair (a b c : Form) (d r : ℕ) (T : ℤ)
    (nz : minor a b ≠ 0) (tr : 0≤T) (hr : 1≤(r:ℤ))
    (hd : 2*(slope a+slope b+slope c)+3≤(d:ℤ))
    (cover : ∀ x y : ℤ, ∃ v, oct (dilate (d*r) a) (dilate (d*r) b) (dilate (d*r) c)
      (offset (d*r) x y v) ≤ (d:ℤ)*r*T) :
    let m := (d*r:ℕ)
    let F := oct (dilate m a) (dilate m b) (dilate m c)
    ∃ e w, |area e w|=1 ∧ triangleFits F m ((m:ℤ)*T+slack a b c d T) e w ∧
      triangleFits F m ((m:ℤ)*T+slack a b c d T) e (e-w) := by
  let m := d*r
  let K := (d:ℤ)*r^2
  let D := (d:ℤ)*(2*factor a b T ^ 2)
  have mp : (m:ℤ)=(d:ℤ)*r := by exact Nat.cast_mul d r
  have dp : 3≤(d:ℤ) := by linarith [slope_nn a,slope_nn b,slope_nn c]
  have hm : 2≤(m:ℤ) := by rw [mp]; nlinarith
  have hk : 0<K := mul_pos (by omega) (pow_pos (by omega) _)
  have sm : 2*K*(slope (dilate m a)+slope (dilate m b)+slope (dilate m c)) <
      (m:ℤ)*(m-2) := by
    change 2*K*(slope a+slope b+slope c) < _
    have g : 0 < (r:ℤ)*(d-2*(slope a+slope b+slope c))-2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd (show (0:ℤ)≤ r by omega)]
    rw [mp]
    unfold K
    linarith only [mul_pos (show 0<(d:ℤ)*r by omega) g]
  have hD : 0≤D := mul_nonneg (by omega) (mul_nonneg (by decide) (sq_nonneg _))
  have bnd : 0≤(m:ℤ)*T+D := add_nonneg (mul_nonneg (by omega) tr) hD
  have cov (x y : ℤ) : ∃ v, let p := offset m x y v;
                            oct (dilate m a) (dilate m b) (dilate m c) p ≤ (m:ℤ)*T ∧
                            p.1^2+p.2^2≤K*D := by
    obtain ⟨v,hv⟩ := cover x y
    let p := offset m x y v
    have h : oct (dilate m a) (dilate m b) (dilate m c) p ≤ (m:ℤ)*T := by
      unfold p
      rw [mp]
      exact hv
    obtain ⟨x₁,x₂⟩ := coord_bounds a b c p (show (0:ℤ)≤ m by omega) h nz
    have sq (z : ℤ) (u : |z|≤(m:ℤ)*factor a b T) : z^2 ≤ ((m:ℤ)*factor a b T)^2 := by
      rw [abs_le] at u
      nlinarith [mul_nonneg (show 0≤(m:ℤ)*factor a b T-z by omega)
        (show 0≤(m:ℤ)*factor a b T+z by omega)]
    have eq : K*D=2*((m:ℤ)*factor a b T)^2 := by rw [mp]; unfold K D; ring
    exact ⟨v,h,show p.1^2+p.2^2≤K*D by linarith only [sq _ x₁,sq _ x₂,eq]⟩
  have final := approximate_oct_pair (dilate m a) (dilate m b) (dilate m c)
    m K D ((m:ℤ)*T) hm hk sm bnd cov
  rw [add_assoc] at final
  exact final

abbrev Row := ℤ × ℤ
def dot (u t : Row) := u.1*t.1+u.2*t.2

theorem kernel_basis (a b c : ℤ) (hc : 0< c) :
    ∃ u v w : Row, area v w=a ∧ area w u=b ∧ area u v=c := by
  let g : ℤ := Int.gcd b c
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left b c
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right b c
  change b=g*r at hr
  change c=g*s at hs
  have gn : g≠0 := by intro eq; rw [eq,zero_mul] at hs; omega
  let x := Int.gcdA b c
  let y := Int.gcdB b c
  have comb : g=b*x+c*y := Int.gcd_eq_gcd_ab b c
  have h : r*x+s*y=1 := by
    apply mul_left_cancel₀ gn
    calc
      _ = (g*r)*x+(g*s)*y := by ring
      _ = g*1 := by rw [← hr,← hs,mul_one]; exact comb.symm
  refine ⟨(g,0),(-a*x,s),(-a*y,-r),?_,?_,?_⟩
  · simp only [area]
    linarith only [congrArg (fun t : ℤ => a*t) h]
  · simp only [area]
    linarith only [hr]
  · simp only [area]
    linarith only [hs]

theorem kernel_value {a b c : ℤ} {u v w : Row} (hu : area v w=a) (hv : area w u=b)
    (hw : area u v=c) (q : V) : dot u q*a+dot v q*b+dot w q*c=0 := by
  rw [← hu,← hv,← hw]
  unfold area dot
  ring

theorem kernel_span {a b c i j k x y z : ℤ} {u v w : Row}
    (hu : area v w=a) (hv : area w u=b) (hw : area u v=c)
    (one : i*a+j*b+k*c=1) (zero : x*a+y*b+z*c=0) :
    ∃ q : V, dot u q=x ∧ dot v q=y ∧ dot w q=z := by
  rw [← hu,← hv,← hw] at one zero
  let s := z*j-y*k
  let t := x*k-z*i
  let h := y*i-x*j
  refine ⟨(u.2*s+v.2*t+w.2*h,-(u.1*s+v.1*t+w.1*h)),?_,?_,?_⟩
  · simp only [dot,s,t,h]
    unfold area at one zero
    linarith only [congrArg (fun q : ℤ => x*q) one,congrArg (fun q : ℤ => i*q) zero]
  · simp only [dot,s,t,h]
    unfold area at one zero
    linarith only [congrArg (fun q : ℤ => y*q) one,congrArg (fun q : ℤ => j*q) zero]
  · simp only [dot,s,t,h]
    unfold area at one zero
    linarith only [congrArg (fun q : ℤ => z*q) one,congrArg (fun q : ℤ => k*q) zero]

theorem integral_section {n t : ℕ} {a b c : ℤ}
    (ha : 0≤a) (hb : 0≤b) (hc : b≤ c) (ac : a≤ c) (size : c≤(t:ℤ))
    (cov : ∀ m : ℕ, m≤t → ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ))
    (m X Y Z : ℤ) (hm : 0< m)
    (level : X*a+Y*b+Z*c=m*(2*(t:ℤ)-|a+b-c|)) :
    ∃ i j k : ℤ, i*a+j*b+k*c=0 ∧
      |X-2*m*i|+|Y-2*m*j|+|Z-2*m*k|≤ m*(2*(n:ℤ)+3) := by
  have pm : 0<(2:ℝ)*m := mul_pos (by norm_num) (by exact_mod_cast hm)
  have eq : (X:ℝ)*a+Y*b+Z*c=(m:ℝ)*(2*t-|a+b-c|) := by exact_mod_cast level
  have lev : (X:ℝ)/(2*m)*a+(Y:ℝ)/(2*m)*b+(Z:ℝ)/(2*m)*c =
      (t:ℝ)-|(a:ℝ)+b-c|/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← add_div,← add_div,div_eq_iff pm.ne']
    rw [Int.cast_abs,Int.cast_sub,Int.cast_add] at eq
    linarith only [eq]
  obtain ⟨i,j,k,h,g⟩ := section_sharp ha hb hc ac size cov _ _ _ lev
  refine ⟨i,j,k,h,?_⟩
  have q (x u : ℤ) : |(x:ℝ)-2*m*u| = (2:ℝ)*m*|(x:ℝ)/(2*m)-u| := by
    have r := abs_mul ((2:ℝ)*m) ((x:ℝ)/(2*m)-u)
    rw [mul_sub,mul_div_cancel₀ _ pm.ne',abs_of_pos pm] at r
    exact r
  have goal : |(X:ℝ)-2*m*i|+|(Y:ℝ)-2*m*j|+|(Z:ℝ)-2*m*k|≤(m:ℝ)*(2*n+3) := by
    rw [q,q,q]
    linarith only [mul_le_mul_of_nonneg_left g pm.le]
  exact_mod_cast goal

def rowForm (u : Row) (x : ℤ) : Form := (2*u.1,2*u.2,x)

theorem sites_covered {n t : ℕ} {a b c i j k : ℤ} {u v w : Row}
    (ha : 0≤a) (hb : 0≤b) (hc : b≤ c) (ac : a≤ c) (size : c≤(t:ℤ))
    (cov : ∀ m : ℕ, m≤t → ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ))
    (hu : area v w=a) (hv : area w u=b) (hw : area u v=c)
    (one : i*a+j*b+k*c=1) (m : ℤ) (hm : 0< m) :
    let h := 2*(t:ℤ)-|a+b-c|
    ∀ x y : ℤ, ∃ q, oct (dilate m (rowForm u (h*i))) (dilate m (rowForm v (h*j)))
      (dilate m (rowForm w (h*k))) (offset m x y q) ≤ m*(2*n+3) := by
  intro h x y
  let z : V := (x,y)
  let cost (r : Row) (s : ℤ) := 2*dot r z+m*h*s
  have level : cost u i*a+cost v j*b+cost w k*c=m*h := by
    unfold cost
    linarith only [kernel_value hu hv hw z,congrArg (fun e : ℤ => m*h*e) one]
  obtain ⟨A,B,C,zero,len⟩ :=
    integral_section ha hb hc ac size cov m (cost u i) (cost v j) (cost w k) hm level
  obtain ⟨q,r,s,p⟩ := kernel_span hu hv hw one zero
  have f (d : Row) (l : ℤ) :
      lin (dilate m (rowForm d (h*l))) (offset m x y q)=cost d l-2*m*dot d q := by
    simp only [lin,dilate,rowForm,offset,cost,dot,z]
    ring
  refine ⟨q,?_⟩
  rw [oct,f,f,f,r,s,p]
  exact len

def gridStatement (a b c : Form) (R : ℤ) : Prop :=
  ∃ d : ℕ, 3≤d ∧ ∀ r : ℕ, 0< r →
    let m := (d*r:ℕ)
    let F := oct (dilate m a) (dilate m b) (dilate m c)
    ∃ e w, |area e w|=1 ∧ triangleFits F m ((m:ℤ)*R+slack a b c d R) e w ∧
      triangleFits F m ((m:ℤ)*R+slack a b c d R) e (e-w)

theorem grid_of_coverage {n t : ℕ} {a b c : ℤ}
    (ha : 0≤a) (hb : 0≤b) (hc : b≤ c) (pos : 0< c) (ht : 1≤t)
    (ac : a≤ c) (size : c≤(t:ℤ))
    (cov : ∀ m : ℕ, m≤t → ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ)) :
    let h := 2*(t:ℤ)-|a+b-c|
    ∃ (u v w : Row) (i j k : ℤ), area v w=a ∧ area w u=b ∧ area u v=c ∧
      i*a+j*b+k*c=1 ∧ gridStatement (rowForm u (h*i)) (rowForm v (h*j))
        (rowForm w (h*k)) (2*n+3) := by
  intro h
  obtain ⟨i,j,k,one,_⟩ := cov 1 ht
  rw [Nat.cast_one] at one
  obtain ⟨u,v,w,hu,hv,hw⟩ := kernel_basis a b c pos
  refine ⟨u,v,w,i,j,k,hu,hv,hw,one,?_⟩
  let A := rowForm u (h*i)
  let B := rowForm v (h*j)
  let C := rowForm w (h*k)
  let d := (2*(slope A+slope B+slope C)+3).toNat
  have hd : 2*(slope A+slope B+slope C)+3≤(d:ℤ) := by unfold d; omega
  have dp : 3≤d := by
    have h₁ := slope_nn A
    have h₂ := slope_nn B
    have h₃ := slope_nn C
    omega
  have nz : minor A B ≠ 0 := by
    simp only [minor,A,B,rowForm]
    unfold area at hw
    linarith
  refine ⟨d,dp,?_⟩
  intro r hr
  exact scaled_grid_pair A B C d r (2*n+3) nz (by omega) (by omega) hd
    (sites_covered ha hb hc ac size cov hu hv hw one ((d:ℤ)*r)
      (mul_pos (by omega) (by omega)))

def covered (n t : ℕ) (a b c : ℤ) : Prop :=
  ∀ m : ℕ, m≤t → ∃ i j k : ℤ, i*a+j*b+k*c=m ∧ |i|+|j|+|k|≤(n:ℤ)

theorem rotate_cov {n t : ℕ} {a b c : ℤ} (cov : covered n t a b c) : covered n t b c a := by
  intro m h
  obtain ⟨i,j,k,v,co⟩ := cov m h
  exact ⟨j,k,i,by linarith,by omega⟩

theorem abs_cov {n t : ℕ} {a b c : ℤ} (cov : covered n t a b c) : covered n t |a| |b| |c| := by
  have adjust (i a : ℤ) : ∃ j, j*|a|=i*a ∧ |j|=|i| := by
    rcases le_total 0 a with h|h
    · exact ⟨i,by rw [abs_of_nonneg h],rfl⟩
    · exact ⟨-i,by rw [abs_of_nonpos h,neg_mul_neg],abs_neg _⟩
  intro m h
  obtain ⟨i,j,k,v,co⟩ := cov m h
  obtain ⟨x,hx,ex⟩ := adjust i a
  obtain ⟨y,hy,ey⟩ := adjust j b
  obtain ⟨z,hz,ez⟩ := adjust k c
  exact ⟨x,y,z,by rw [hx,hy,hz,v],by rw [ex,ey,ez]; exact co⟩

theorem arranged {n t : ℕ} (ht : 1≤t) (mem : t ∈ S n) :
    ∃ a b c : ℤ, 0≤a ∧ 0≤b ∧ a≤ c ∧ b≤ c ∧ 0< c ∧ covered n t a b c := by
  obtain ⟨i,j,k,cov⟩ := mem
  have g := abs_cov (n:=n) (t:=t) (a:=i) (b:=j) (c:=k) cov
  have nz : 0 < |i| ∨ 0 < |j| ∨ 0 < |k| := by
    by_contra h
    obtain ⟨u,v,w,e,_⟩ := g 1 ht
    have a := abs_nonneg i
    have b := abs_nonneg j
    have c := abs_nonneg k
    rw [show |i|=0 by omega,show |j|=0 by omega,show |k|=0 by omega] at e
    simp at e
  rcases le_total |i| |j| with h|h
  · rcases le_total |j| |k| with r|r
    · exact ⟨_,_,_,abs_nonneg _,abs_nonneg _,h.trans r,r,by omega,g⟩
    · exact ⟨_,_,_,abs_nonneg _,abs_nonneg _,r,h,by omega,rotate_cov (rotate_cov g)⟩
  · rcases le_total |i| |k| with r|r
    · exact ⟨_,_,_,abs_nonneg _,abs_nonneg _,r,h.trans r,by omega,g⟩
    · exact ⟨_,_,_,abs_nonneg _,abs_nonneg _,h,r,by omega,rotate_cov g⟩

def paired (n t : ℕ) (a b c : ℤ) : Prop :=
  let h := 2*(t:ℤ)-|a+b-c|
  ∃ (u v w : Row) (i j k : ℤ), area v w=a ∧ area w u=b ∧ area u v=c ∧
    i*a+j*b+k*c=1 ∧ gridStatement (rowForm u (h*i)) (rowForm v (h*j))
      (rowForm w (h*k)) (2*n+3)

theorem bounded_paired {n t : ℕ} (big : 2*n*(n+1)+1≤t) (mem : t ∈ S n) :
    ∃ a b c : ℤ, 0≤a ∧ 0≤b ∧ a≤ c ∧ b≤ c ∧ 0< c ∧
      a+c≤((2*n*(n+1)+1:ℕ):ℤ) ∧ b+c≤((2*n*(n+1)+1:ℕ):ℤ) ∧
      covered n t a b c ∧ paired n t a b c := by
  have ht : 1≤t := by omega
  obtain ⟨a,b,c,ha,hb,ac,bc,pc,g⟩ := arranged ht mem
  have u := pair_abs_bound big (rotate_cov g)
  have v := pair_abs_bound big g
  rw [abs_of_pos pc,abs_of_nonneg ha] at u
  rw [abs_of_nonneg hb,abs_of_pos pc] at v
  exact ⟨a,b,c,ha,hb,ac,bc,pc,by omega,v,g,grid_of_coverage ha hb bc pc ht ac (by omega) g⟩

theorem paired_reduction (n : ℕ) (hn : 5<n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
    let t := (Finset.range n).sup (fun m => (P n m).toNat)+1
    ∀ i j k : ℤ, 0≤ i → 0≤j → i≤k → j≤k → 0<k →
      i+k≤((2*n*(n+1)+1:ℕ):ℤ) → j+k≤((2*n*(n+1)+1:ℕ):ℤ) →
      paired n t i j k → shortened n i j k 1 → ¬shell_ok n t i j k := by
  let M := (Finset.range n).sup (fun m => (P n m).toNat)
  have big : 2*n*(n+1)+1 ≤ M+1 := by
    have h : (P n 0).toNat ≤ M := Finset.le_sup (f:=fun m : ℕ => (P n m).toNat)
      (Finset.mem_range.mpr (show 0<n by omega))
    have hh : ((2*n*(n+1):ℕ):ℤ) ≤ P n 0 := by
      unfold P
      push_cast
      nlinarith
    omega
  rw [exact_reduction n hn]
  dsimp only
  constructor
  · intro all i j k hi hj ik jk hk u v _ one
    refine all i j k ?_ one
    simp only [small_triple,abs_of_nonneg hi,abs_of_nonneg hj,abs_of_pos hk]
    omega
  · intro forbid i j k sm one ok
    change shell_ok n (M+1) i j k at ok
    simp only [small_triple,abs_eq_max_neg] at sm
    have mem : M+1 ∈ S n := ⟨i,j,k,shell_suffices
      (by simp only [abs_eq_max_neg]; omega) (by simp only [abs_eq_max_neg]; omega)
      (by simp only [abs_eq_max_neg]; omega) ok one⟩
    obtain ⟨x,y,z,hx,hy,xz,yz,hz,u,v,g,pair⟩ := bounded_paired big mem
    apply forbid x y z hx hy xz yz hz u v pair (by simpa [shortened] using g 1 (by omega))
    intro a b c _ val
    let q := a*x+b*y+c*z
    change |q|≤((M+1:ℕ):ℤ) at val
    change shortened n x y z q
    rw [abs_le] at val
    rcases le_total 0 q with h|h
    · simpa [shortened,Int.toNat_of_nonneg h] using g q.toNat (by omega)
    obtain ⟨r,s,t,e,co⟩ := g (-q).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at e
    exact ⟨-r,-s,-t,by linarith,by simpa using co⟩

abbrev RV := ℝ × ℝ
abbrev Frame := (V × V) × (RV × RV)
def embed (v : V) : RV := (v.1,v.2)
noncomputable def ratio (p : V) (m : ℤ) : RV := ((p.1:ℝ)/m,(p.2:ℝ)/m)
def realForm (a : Form) (p : RV) : ℝ := a.1*p.1 + a.2.1*p.2 + (a.2.2:ℝ)
def realCost (a b c : Form) (p : RV) :=
  |realForm a p| + |realForm b p| + |realForm c p|
def triangleCost (F : RV → ℝ) (p : RV) (e w : V) :=
  max (F p) (max (F (p-embed e)) (F (p-embed w)))
def frameCost (F : RV → ℝ) (f : Frame) :=
  max (triangleCost F f.2.1 f.1.1 f.1.2) (triangleCost F f.2.2 f.1.1 (f.1.1-f.1.2))

theorem continuous_cost (a b c : Form) :
    Continuous (frameCost (realCost a b c)) := by
  have E : Continuous (fun f : Frame => embed f.1.1) :=
    (show Continuous (fun t : V × V => embed t.1) from continuous_of_discreteTopology).comp
      continuous_fst
  have W : Continuous (fun f : Frame => embed f.1.2) :=
    (show Continuous (fun t : V × V => embed t.2) from continuous_of_discreteTopology).comp
      continuous_fst
  have D : Continuous (fun f : Frame => embed (f.1.1-f.1.2)) :=
    (show Continuous (fun t : V × V => embed (t.1-t.2)) from continuous_of_discreteTopology).comp
      continuous_fst
  have H (t : Form) : Continuous (realForm t) := by unfold realForm; fun_prop
  have G : Continuous (realCost a b c) := ((H a).abs.add (H b).abs).add (H c).abs
  have P : Continuous (fun f : Frame => f.2.1) := continuous_fst.comp continuous_snd
  have Q : Continuous (fun f : Frame => f.2.2) := continuous_snd.comp continuous_snd
  exact ((G.comp P).max ((G.comp (P.sub E)).max (G.comp (P.sub W)))).max
    ((G.comp Q).max ((G.comp (Q.sub E)).max (G.comp (Q.sub D))))

theorem ratio_offset (p v : V) {m : ℤ} (hm : 0< m) :
    ratio (offset m p.1 p.2 v) m = ratio p m - embed v := by
  have nz : (m:ℝ)≠0 := ne_of_gt (by exact_mod_cast hm)
  ext <;> simp [ratio,offset,embed,sub_div,mul_div_cancel_left₀ _ nz]

theorem ratio_cost (a b c : Form) (p : V) {m : ℤ} (hm : 0< m) :
    realCost a b c (ratio p m) =
      (oct (dilate m a) (dilate m b) (dilate m c) p:ℝ)/m := by
  have pos : (0:ℝ)< m := by exact_mod_cast hm
  have h (t : Form) : realForm t (ratio p m) = (lin (dilate m t) p:ℝ)/m := by
    simp only [lin,dilate,realForm,ratio]
    push_cast
    rw [add_div,add_div,mul_div_cancel_left₀ _ pos.ne',mul_div_assoc,mul_div_assoc]
  simp only [realCost,h,abs_div,abs_of_pos pos,oct,Int.cast_add,Int.cast_abs,add_div]

def boxes (B : ℤ) : Set Frame :=
  {x : V × V | x ∈ Set.Icc ((-2*B,-2*B),(-2*B,-2*B)) ((2*B,2*B),(2*B,2*B)) ∧
    |area x.1 x.2|=1} ×ˢ
    Set.Icc (((-(B:ℝ)),(-(B:ℝ))),((-(B:ℝ)),(-(B:ℝ)))) (((B:ℝ),(B:ℝ)),((B:ℝ),(B:ℝ)))

theorem boxes_compact (B : ℤ) : IsCompact (boxes B) := by
  apply IsCompact.prod _ isCompact_Icc
  apply Set.Finite.isCompact
  apply (Set.finite_Icc ((-2*B,-2*B),(-2*B,-2*B)) ((2*B,2*B),(2*B,2*B))).subset
  exact fun _ h => h.1

def within (B : ℤ) (x : RV) := (-(B:ℝ)≤x.1 ∧ -(B:ℝ)≤x.2) ∧ x.1≤B ∧ x.2≤B
def shortEdge (B : ℤ) (v : V) := (-2*B≤v.1 ∧ -2*B≤v.2) ∧ v.1≤2*B ∧ v.2≤2*B

theorem to_box (B : ℤ) {m : ℤ} (hm : 0< m) {p : V}
    (h : |p.1|≤ m*B ∧ |p.2|≤ m*B) : within B (ratio p m) := by
  have pos : (0:ℝ)< m := by exact_mod_cast hm
  have aux (x : ℤ) (hx : |x|≤ m*B) : -(B:ℝ)≤(x:ℝ)/m ∧ (x:ℝ)/m≤B := by
    have q : |(x:ℝ)|≤(m:ℝ)*B := by exact_mod_cast hx
    rw [abs_le] at q
    rw [le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> linarith
  exact ⟨⟨(aux _ h.1).1,(aux _ h.2).1⟩,(aux _ h.1).2,(aux _ h.2).2⟩

theorem short_of_within {B : ℤ} {p : RV} {v : V} (hp : within B p)
    (hq : within B (p-embed v)) : shortEdge B v := by
  simp only [within,Prod.fst_sub,Prod.snd_sub,embed] at hp hq
  have r : (-2*(B:ℝ)≤v.1 ∧ -2*(B:ℝ)≤v.2) ∧ (v.1:ℝ)≤2*B ∧ (v.2:ℝ)≤2*B := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  unfold shortEdge
  exact_mod_cast r

theorem transfer (a b c : Form) (nz : minor a b≠0) {m R S : ℤ} {ε : ℝ}
    (hm : 0< m) (hs : S ≤ m) (he : (S:ℝ)≤(m:ℝ)*ε) {e w : V}
    (fits : triangleFits (oct (dilate m a) (dilate m b) (dilate m c)) m (m*R+S) e w) :
    let B := factor a b (R+1)
    ∃ q, within B q ∧ shortEdge B e ∧ shortEdge B w ∧
      triangleCost (realCost a b c) q e w ≤ (R:ℝ)+ε := by
  intro B
  have bound (p : V) (hp : oct (dilate m a) (dilate m b) (dilate m c) p ≤ m*R+S) :
      within B (ratio p m) ∧ realCost a b c (ratio p m) ≤ (R:ℝ)+ε := by
    refine ⟨to_box B hm (coord_bounds a b c p hm.le ?_ nz),?_⟩
    · linarith
    rw [ratio_cost _ _ _ _ hm,div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)< m)]
    have g : (oct (dilate m a) (dilate m b) (dilate m c) p:ℝ) ≤ (m:ℝ)*R+S := by
      exact_mod_cast hp
    linarith
  obtain ⟨p,hp,he',hw⟩ := fits
  have P := bound p hp
  have E := bound _ he'
  have W := bound _ hw
  rw [ratio_offset p e hm] at E
  rw [ratio_offset p w hm] at W
  exact ⟨_,P.1,short_of_within P.1 E.1,short_of_within P.1 W.1,
    max_le P.2 (max_le E.2 W.2)⟩

theorem in_boxes {B : ℤ} {e w : V} {p q : RV}
    (h : |area e w|=1) (he : shortEdge B e) (hw : shortEdge B w)
    (hp : within B p) (hq : within B q) : ((e,w),(p,q)) ∈ boxes B := by
  exact ⟨⟨⟨⟨he.1,hw.1⟩,he.2,hw.2⟩,h⟩,⟨hp.1,hq.1⟩,hp.2,hq.2⟩

theorem arbitrarily_close (a b c : Form) {R : ℤ} (nz : minor a b≠0)
    (gr : gridStatement a b c R) (ε : ℝ) (he : 0<ε) (h₁ : ε≤1) :
    ∃ f ∈ boxes (factor a b (R+1)), frameCost (realCost a b c) f ≤ (R:ℝ)+ε := by
  obtain ⟨d,hd,all⟩ := gr
  let S := slack a b c d R
  obtain ⟨l,hl⟩ := exists_nat_gt ((S:ℝ)/ε)
  let m : ℤ := ↑(d*(l+1))
  have ml : (l:ℝ)< m := by
    have g : l<d*(l+1) := by nlinarith
    unfold m
    exact_mod_cast g
  have mp : 0< m := by unfold m; exact_mod_cast (show 0<d*(l+1) by nlinarith)
  have pos : (0:ℝ)< m := by exact_mod_cast mp
  have small : (S:ℝ)≤(m:ℝ)*ε := ((div_lt_iff₀ he).mp (hl.trans ml)).le
  have sm : S≤ m := by
    have t := small.trans (mul_le_of_le_one_right pos.le h₁)
    exact_mod_cast t
  obtain ⟨e,w,ar,t,u⟩ := all (l+1) (by omega)
  obtain ⟨p,hp,ee,ww,pfit⟩ := transfer a b c nz mp sm small (R:=R) t
  obtain ⟨q,hq,_,_,qfit⟩ := transfer a b c nz mp sm small (R:=R) u
  exact ⟨_,in_boxes ar ee ww hp hq,max_le pfit qfit⟩

theorem exact_grid_pair (a b c : Form) {R : ℤ} (nz : minor a b≠0)
    (gr : gridStatement a b c R) :
    ∃ (e w : V) (p q : RV), |area e w|=1 ∧
      triangleCost (realCost a b c) p e w ≤ (R:ℝ) ∧
      triangleCost (realCost a b c) q e (e-w) ≤ (R:ℝ) := by
  have near := arbitrarily_close a b c nz gr
  obtain ⟨x,hx,_⟩ := near 1 zero_lt_one le_rfl
  obtain ⟨f,hf,least⟩ :=
    (boxes_compact _).exists_isMinOn ⟨x,hx⟩ (continuous_cost a b c).continuousOn
  have h : frameCost (realCost a b c) f ≤ (R:ℝ) := by
    by_contra! bad
    let ε := min 1 ((frameCost (realCost a b c) f - (R:ℝ))/2)
    obtain ⟨y,hy,uy⟩ := near ε (lt_min zero_lt_one (by linarith)) (min_le_left _ _)
    have v : frameCost (realCost a b c) f ≤ frameCost (realCost a b c) y := least hy
    have z : ε≤(frameCost (realCost a b c) f - (R:ℝ))/2 := min_le_right _ _
    linarith
  exact ⟨f.1.1,f.1.2,f.2.1,f.2.2,hf.1.2,max_le_iff.mp h⟩

abbrev Z3 := ℤ × ℤ × ℤ
abbrev R3 := ℝ × ℝ × ℝ

def normal (E W : Z3) : Z3 :=
  (E.2.1*W.2.2-E.2.2*W.2.1, E.2.2*W.1-E.1*W.2.2, E.1*W.2.1-E.2.1*W.1)

def edge (u v w : V) (e : V) : Z3 := (dot u e,dot v e,dot w e)
def doubled (E : Z3) : R3 := (2*(E.1:ℝ),2*(E.2.1:ℝ),2*(E.2.2:ℝ))
def length3 (p : R3) := |p.1|+|p.2.1|+|p.2.2|
def level3 (a b c : ℤ) (p : R3) := p.1*a+p.2.1*b+p.2.2*c
def point (A B C : Form) (p : RV) : R3 := (realForm A p,realForm B p,realForm C p)

theorem cross_eq (u v w e f : V) :
    normal (edge u v w e) (edge u v w f) =
      (area e f*area v w,area e f*area w u,area e f*area u v) := by
  simp only [normal,edge,dot,area]
  ext <;> ring

theorem point_shift (u v w : V) (x y z : ℤ) (p : RV) (e : V) :
    point (rowForm u x) (rowForm v y) (rowForm w z) (p-embed e) =
      point (rowForm u x) (rowForm v y) (rowForm w z) p - doubled (edge u v w e) := by
  ext <;> simp only [point,realForm,rowForm,embed,doubled,edge,dot,Prod.fst_sub,Prod.snd_sub] <;>
    push_cast <;> ring

theorem point_level {u v w : V} {a b c i j k : ℤ}
    (hu : area v w=a) (hv : area w u=b) (hw : area u v=c)
    (one : i*a+j*b+k*c=1) (h : ℤ) (p : RV) :
    level3 a b c (point (rowForm u (h*i)) (rowForm v (h*j)) (rowForm w (h*k)) p) = (h:ℝ) := by
  have s : (u.1:ℝ)*a+(v.1:ℝ)*b+(w.1:ℝ)*c=0 := by
    exact_mod_cast (show u.1*a+v.1*b+w.1*c=0 by simpa [dot] using kernel_value hu hv hw (1,0))
  have t : (u.2:ℝ)*a+(v.2:ℝ)*b+(w.2:ℝ)*c=0 := by
    exact_mod_cast (show u.2*a+v.2*b+w.2*c=0 by simpa [dot] using kernel_value hu hv hw (0,1))
  have o : (i:ℝ)*a+(j:ℝ)*b+(k:ℝ)*c=1 := by exact_mod_cast one
  simp only [level3,point,rowForm,realForm]
  push_cast
  linarith only [congrArg (fun x => p.1*x) s,congrArg (fun x => p.2*x) t,
    congrArg (fun x : ℝ => (h:ℝ)*x) o]

def opposite (R : ℝ) (E W : Z3) (p q : R3) : Prop :=
  (length3 p ≤ R ∧ length3 (p-doubled E) ≤ R ∧ length3 (p-doubled W) ≤ R) ∧
  (length3 q ≤ R ∧ length3 (q+doubled E) ≤ R ∧ length3 (q+doubled W) ≤ R)

def geometric (n t : ℕ) (a b c : ℤ) : Prop :=
  let h := 2*(t:ℤ)-|a+b-c|
  ∃ (s : ℤ) (E W : Z3) (p q : R3),
    |s|=1 ∧ normal E W=(s*a,s*b,s*c) ∧
    level3 a b c p=h ∧ level3 a b c q=h ∧ opposite (2*(n:ℝ)+3) E W p q

theorem geometry_of_paired {n t : ℕ} {a b c : ℤ} (hc : 0< c) (g : paired n t a b c) :
    geometric n t a b c := by
  let h := 2*(t:ℤ)-|a+b-c|
  obtain ⟨u,v,w,i,j,k,hu,hv,hw,one,grid⟩ := g
  let A := rowForm u (h*i)
  let B := rowForm v (h*j)
  let C := rowForm w (h*k)
  have nz : minor A B≠0 := by
    simp only [A,B,rowForm,minor]
    unfold area at hw
    linarith
  obtain ⟨e,f,x,y,ar,hx,hy⟩ := exact_grid_pair A B C nz grid
  let E := edge u v w e
  let W := edge u v w f
  let P := point A B C
  have cast : ((2*(n:ℤ)+3:ℤ):ℝ)=2*(n:ℝ)+3 := by push_cast; rfl
  rw [cast] at hx hy
  have s (p : RV) (r : V) : P (p-embed r) = P p - doubled (edge u v w r) :=
    point_shift u v w (h*i) (h*j) (h*k) p r
  refine ⟨area e f,E,W,P x,P (y-embed e),ar,?_,point_level hu hv hw one h x,
    point_level hu hv hw one h (y-embed e),?_⟩
  · unfold E W
    rw [cross_eq,hu,hv,hw]
  have v₁ : P (y-embed e) + doubled E = P y := by rw [s]; exact sub_add_cancel _ _
  have v₂ : P (y-embed e) + doubled W = P (y-embed (e-f)) := by
    rw [s,s]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,doubled,W,edge,dot] <;>
      push_cast <;> ring
  have u₁ : P x - doubled E = P (x-embed e) := (s x e).symm
  have u₂ : P x - doubled W = P (x-embed f) := (s x f).symm
  unfold opposite
  rw [u₁,u₂,v₁,v₂]
  simp only [triangleCost,max_le_iff] at hx hy
  exact ⟨hx,hy.2.1,hy.1,hy.2.2⟩

theorem geometric_reduction (n : ℕ) (hn : 5<n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
    let t := (Finset.range n).sup (fun m => (P n m).toNat)+1
    ∀ i j k : ℤ, 0≤ i → 0≤j → i≤k → j≤k → 0<k →
      i+k≤((2*n*(n+1)+1:ℕ):ℤ) → j+k≤((2*n*(n+1)+1:ℕ):ℤ) →
      geometric n t i j k → shortened n i j k 1 → ¬shell_ok n t i j k := by
  let M := (Finset.range n).sup (fun m => (P n m).toNat)
  have big : 2*n*(n+1)+1 ≤ M+1 := by
    have h : (P n 0).toNat ≤ M := Finset.le_sup (f:=fun m : ℕ => (P n m).toNat)
      (Finset.mem_range.mpr (show 0<n by omega))
    have hh : ((2*n*(n+1):ℕ):ℤ) ≤ P n 0 := by
      unfold P
      push_cast
      nlinarith
    omega
  rw [exact_reduction n hn]
  dsimp only
  constructor
  · intro all i j k hi hj ik jk hk u v _ one
    refine all i j k ?_ one
    simp only [small_triple,abs_of_nonneg hi,abs_of_nonneg hj,abs_of_pos hk]
    omega
  · intro forbid
    rw [← exact_reduction n hn, paired_reduction n hn]
    dsimp only
    intro i j k hi hj ik jk hk u v pair
    exact forbid i j k hi hj ik jk hk u v (geometry_of_paired hk pair)

def width (x y : ℤ) := max 0 (max x y) + max 0 (max (-x) (-y))
def signSum (i j k : ℤ) (x : Z3) := i*x.1+j*x.2.1+k*x.2.2
def span3 (i j k : ℤ) (E W : Z3) := width (signSum i j k E) (signSum i j k W)

def peak (i j k : ℤ) (E W : Z3) := max 0 (max (signSum i j k E) (signSum i j k W))

theorem support_both (i j k : ℤ) (hi : |i|=1) (hj : |j|=1) (hk : |k|=1)
    {E W : Z3} {R : ℝ} {p q : R3} (h : opposite R E W p q) :
    level3 i j k p ≤ R - 2*peak i j k (-E) (-W) ∧
      level3 i j k q ≤ R - 2*peak i j k E W := by
  have coord (i : ℤ) (hi : |i|=1) (x : ℝ) : x*i≤|x| := by
    have g : |(i:ℝ)|=1 := by exact_mod_cast hi
    exact (le_abs_self _).trans (by rw [abs_mul,g,mul_one])
  have le (z : R3) (hz : length3 z ≤ R) : level3 i j k z ≤ R :=
    (add_le_add (add_le_add (coord _ hi z.1) (coord _ hj z.2.1)) (coord _ hk z.2.2)).trans hz
  have A (e : Z3) (he : length3 (p - doubled e) ≤ R) :
      -(signSum i j k e:ℝ) ≤ (R-level3 i j k p)/2 := by
    have g := le _ he
    simp only [level3,Prod.fst_sub,Prod.snd_sub,doubled,signSum] at g ⊢
    push_cast
    linarith
  have B (e : Z3) (he : length3 (q + doubled e) ≤ R) :
      (signSum i j k e:ℝ) ≤ (R-level3 i j k q)/2 := by
    have g := le _ he
    simp only [level3,Prod.fst_add,Prod.snd_add,doubled,signSum] at g ⊢
    push_cast
    linarith
  have U := max_le (show 0 ≤ (R-level3 i j k p)/2 by linarith [le p h.1.1])
    (max_le (A E h.1.2.1) (A W h.1.2.2))
  have V := max_le (show 0 ≤ (R-level3 i j k q)/2 by linarith [le q h.2.1])
    (max_le (B E h.2.2.1) (B W h.2.2.2))
  have neg (e : Z3) : signSum i j k (-e) = -signSum i j k e := by
    simp only [signSum,Prod.fst_neg,Prod.snd_neg]
    ring
  simp only [peak,neg]
  push_cast
  constructor <;> linarith

theorem support_sum (i j k : ℤ) (hi : |i|=1) (hj : |j|=1) (hk : |k|=1)
    {E W : Z3} {R : ℝ} {p q : R3} (h : opposite R E W p q) :
    level3 i j k p + level3 i j k q ≤ 2*(R - span3 i j k E W) := by
  have neg (e : Z3) : signSum i j k (-e) = -signSum i j k e := by
    simp only [signSum,Prod.fst_neg,Prod.snd_neg]
    ring
  have g := support_both i j k hi hj hk h
  simp only [peak,neg] at g
  unfold span3 width
  push_cast at g ⊢
  linarith

def widthLoss (a b c : ℤ) (E W : Z3) :=
  let x := span3 (-1) 1 1 E W
  let y := span3 1 (-1) 1 E W
  let z := span3 1 1 (-1) E W
  let t := span3 1 1 1 E W
  (b-a)*x+(c-b)*max (x+y) (t+z)+(a+b)*t

theorem width_bound {a b c H R : ℤ} {E W : Z3} {p q : R3}
    (ha : 0≤a) (hab : a≤b) (hbc : b≤ c) (hp : level3 a b c p=H)
    (hq : level3 a b c q=H) (fit : opposite R E W p q) :
    2*H + widthLoss a b c E W ≤ 2*c*R := by
  have X := support_sum (-1) 1 1 (by decide) (by decide) (by decide) fit
  have Y := support_sum 1 (-1) 1 (by decide) (by decide) (by decide) fit
  have Z := support_sum (-1) (-1) 1 (by decide) (by decide) (by decide) fit
  have T := support_sum 1 1 1 (by decide) (by decide) (by decide) fit
  have sym : span3 (-1) (-1) 1 E W = span3 1 1 (-1) E W := by
    have aux (e : Z3) : signSum (-1) (-1) 1 e = -signSum 1 1 (-1) e := by
      unfold signSum
      ring
    simp only [span3,aux,width,neg_neg,add_comm]
  rw [sym] at Z
  have ba : (0:ℝ)≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have cb : (0:ℝ)≤(c:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hbc)
  have ab : (0:ℝ)≤(a:ℝ)+b := by exact_mod_cast (show 0≤a+b by omega)
  suffices 2*(H:ℝ) + (widthLoss a b c E W:ℝ) ≤ 2*(c:ℝ)*R by exact_mod_cast this
  unfold widthLoss
  dsimp only
  simp only [level3,Int.cast_neg,Int.cast_one] at hp hq X Y Z T
  have U := mul_le_mul_of_nonneg_left X ba
  have V := mul_le_mul_of_nonneg_left T ab
  rcases le_total (span3 (-1) 1 1 E W + span3 1 (-1) 1 E W)
      (span3 1 1 1 E W + span3 1 1 (-1) E W) with l|l
  · rw [max_eq_right l]
    push_cast
    linarith only [hp,hq,U,V,mul_le_mul_of_nonneg_left (add_le_add T Z) cb]
  · rw [max_eq_left l]
    push_cast
    linarith only [hp,hq,U,V,mul_le_mul_of_nonneg_left (add_le_add X Y) cb]

def peakLoss (a b c : ℤ) (E W : Z3) :=
  let x := peak (-1) 1 1 E W
  let y := peak 1 (-1) 1 E W
  let z := peak (-1) (-1) 1 E W
  let t := peak 1 1 1 E W
  (b-a)*x+(c-b)*max (x+y) (t+z)+(a+b)*t

def cut (R : ℤ) (p : R3) (E W : Z3) :=
  ∀ i j k : ℤ, |i|=1 → |j|=1 → |k|=1 →
    level3 i j k p ≤ (R:ℝ)-2*peak i j k E W

theorem peak_bound {a b c H R : ℤ} {E W : Z3} {p : R3}
    (ha : 0≤a) (hab : a≤b) (hbc : b≤ c) (hp : level3 a b c p=H)
    (fit : cut R p E W) : H + peakLoss a b c E W ≤ c*R := by
  have X := fit (-1) 1 1 (by decide) (by decide) (by decide)
  have Y := fit 1 (-1) 1 (by decide) (by decide) (by decide)
  have Z := fit (-1) (-1) 1 (by decide) (by decide) (by decide)
  have T := fit 1 1 1 (by decide) (by decide) (by decide)
  have ba : (0:ℝ)≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have cb : (0:ℝ)≤(c:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hbc)
  have ab : (0:ℝ)≤(a:ℝ)+b := by exact_mod_cast (show 0≤a+b by omega)
  suffices (H:ℝ) + (peakLoss a b c E W:ℝ) ≤ (c:ℝ)*R by exact_mod_cast this
  unfold peakLoss
  dsimp only
  simp only [level3,Int.cast_neg,Int.cast_one] at hp X Y Z T
  have U := mul_le_mul_of_nonneg_left X ba
  have V := mul_le_mul_of_nonneg_left T ab
  rcases le_total (peak (-1) 1 1 E W + peak 1 (-1) 1 E W)
      (peak 1 1 1 E W + peak (-1) (-1) 1 E W) with l|l
  · rw [max_eq_right l]
    push_cast
    linarith only [hp,U,V,mul_le_mul_of_nonneg_left (add_le_add T Z) cb]
  · rw [max_eq_left l]
    push_cast
    linarith only [hp,U,V,mul_le_mul_of_nonneg_left (add_le_add X Y) cb]

def consistent (R : ℤ) (E W : Z3) :=
  peak (-1) 1 1 E W + peak 1 (-1) 1 E W + peak 1 1 (-1) E W + peak (-1) (-1) (-1) E W ≤ 2*R

theorem cut_consistent {R : ℤ} {p : R3} {E W : Z3}
    (fit : cut R p E W) : consistent R E W := by
  have X := fit (-1) 1 1 (by decide) (by decide) (by decide)
  have Y := fit 1 (-1) 1 (by decide) (by decide) (by decide)
  have Z := fit 1 1 (-1) (by decide) (by decide) (by decide)
  have T := fit (-1) (-1) (-1) (by decide) (by decide) (by decide)
  simp only [level3,Int.cast_neg,Int.cast_one] at X Y Z T
  have g : (peak (-1) 1 1 E W:ℝ) + peak 1 (-1) 1 E W +
      peak 1 1 (-1) E W + peak (-1) (-1) (-1) E W ≤ 2*(R:ℝ) := by linarith
  unfold consistent
  exact_mod_cast g

def taxicab (e : Z3) := |e.1|+|e.2.1|+|e.2.2|

theorem distance_bound {R : ℤ} {p q : R3} {e : Z3} (hp : length3 p≤R)
    (hq : length3 q≤R) (eq : p-q=doubled e) : taxicab e≤R := by
  have t (x y : ℝ) : |x-y|≤|x|+|y| := by simpa using abs_sub_le x 0 y
  have g : length3 (p-q) ≤ (R:ℝ)+R :=
    (add_le_add (add_le_add (t p.1 q.1) (t p.2.1 q.2.1)) (t p.2.2 q.2.2)).trans
      (by unfold length3 at hp hq; linarith)
  rw [eq] at g
  simp only [length3,doubled,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ)<2)] at g
  have l : (taxicab e:ℝ)≤R := by
    simp only [taxicab,Int.cast_abs,Int.cast_add]
    linarith
  exact_mod_cast l

def admissible (n t : ℕ) (a b c : ℤ) (E W : Z3) : Prop :=
  let R := 2*(n:ℤ)+3
  (∃ s : ℤ, |s|=1 ∧ normal E W=(s*a,s*b,s*c)) ∧
    taxicab E ≤ R ∧ taxicab W ≤ R ∧ taxicab (E-W) ≤ R ∧
    2*(2*(t:ℤ)-|a+b-c|) + widthLoss a b c E W ≤ 2*c*R ∧
    2*(t:ℤ)-|a+b-c| + peakLoss a b c E W ≤ c*R ∧
    2*(t:ℤ)-|a+b-c| + peakLoss a b c (-E) (-W) ≤ c*R ∧
    consistent R E W ∧ consistent R (-E) (-W)

theorem admissible_of_geometric {n t : ℕ} {a b c : ℤ} (ha : 0≤a) (ab : a≤b)
    (bc : b≤ c) (g : geometric n t a b c) : ∃ E W, admissible n t a b c E W := by
  obtain ⟨s,E,W,p,q,hs,hn,hp,hq,fit⟩ := g
  have cast : ((2*(n:ℤ)+3:ℤ):ℝ) = 2*(n:ℝ)+3 := by push_cast; rfl
  rw [← cast] at fit
  have cp : cut (2*n+3) p (-E) (-W) := fun i j k hi hj hk =>
    (support_both i j k hi hj hk fit).1
  have cq : cut (2*n+3) q E W := fun i j k hi hj hk =>
    (support_both i j k hi hj hk fit).2
  refine ⟨E,W,⟨s,hs,hn⟩,distance_bound fit.1.1 fit.1.2.1 ?_,
    distance_bound fit.1.1 fit.1.2.2 ?_,distance_bound fit.1.2.2 fit.1.2.1 ?_,
    width_bound ha ab bc hp hq fit,peak_bound ha ab bc hq cq,peak_bound ha ab bc hp cp,
    cut_consistent cq,cut_consistent cp⟩
  · exact sub_sub_cancel _ _
  · exact sub_sub_cancel _ _
  · ext <;> simp only [Prod.fst_sub,Prod.snd_sub,doubled,Int.cast_sub] <;> ring

theorem sorted_coverage {n t : ℕ} (big : 2*n*(n+1)+1≤t) (mem : t ∈ S n) :
    ∃ a b c : ℤ, 0≤a ∧ a≤b ∧ b≤ c ∧ 0< c ∧ b+c≤((2*n*(n+1)+1:ℕ):ℤ) ∧
      covered n t a b c ∧ ∃ E W, admissible n t a b c E W := by
  have ht : 1≤t := by omega
  obtain ⟨a,b,c,ha,hb,ac,bc,pc,g⟩ := arranged ht mem
  have sorted : ∃ x y : ℤ, 0≤x ∧ x≤y ∧ y≤ c ∧ covered n t x y c := by
    rcases le_total a b with h|h
    · exact ⟨_,_,ha,h,bc,g⟩
    refine ⟨b,a,hb,h,ac,?_⟩
    intro m hm
    obtain ⟨i,j,k,e,u⟩ := g m hm
    exact ⟨j,i,k,by linarith,by omega⟩
  obtain ⟨x,y,hx,xy,yc,cov⟩ := sorted
  have v := pair_abs_bound big cov
  rw [abs_of_pos pc,abs_of_nonneg (hx.trans xy)] at v
  refine ⟨x,y,c,hx,xy,yc,pc,v,cov,admissible_of_geometric hx xy yc
    (geometry_of_paired pc ?_)⟩
  exact grid_of_coverage hx (hx.trans xy) yc pc ht (xy.trans yc) (by omega) cov

theorem integer_reduction (n : ℕ) (hn : 5<n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
    let t := (Finset.range n).sup (fun m => (P n m).toNat)+1
    ∀ i j k : ℤ, 0≤ i → i≤j → j≤k → 0<k →
      j+k≤((2*n*(n+1)+1:ℕ):ℤ) →
      ∀ E W, admissible n t i j k E W → shortened n i j k 1 → ¬shell_ok n t i j k := by
  let M := (Finset.range n).sup (fun m => (P n m).toNat)
  have big : 2*n*(n+1)+1 ≤ M+1 := by
    have h : (P n 0).toNat ≤ M := Finset.le_sup (f:=fun m : ℕ => (P n m).toNat)
      (Finset.mem_range.mpr (show 0<n by omega))
    have hh : ((2*n*(n+1):ℕ):ℤ) ≤ P n 0 := by
      unfold P
      push_cast
      nlinarith
    omega
  rw [exact_reduction n hn]
  dsimp only
  constructor
  · intro all i j k hi ij jk hk v E W _ one
    refine all i j k ?_ one
    simp only [small_triple,abs_of_nonneg hi,abs_of_nonneg (hi.trans ij),abs_of_pos hk]
    omega
  · intro forbid i j k sm one ok
    change shell_ok n (M+1) i j k at ok
    simp only [small_triple,abs_eq_max_neg] at sm
    have mem : M+1 ∈ S n := ⟨i,j,k,shell_suffices
      (by simp only [abs_eq_max_neg]; omega) (by simp only [abs_eq_max_neg]; omega)
      (by simp only [abs_eq_max_neg]; omega) ok one⟩
    obtain ⟨x,y,z,hx,xy,yz,hz,v,g,E,W,adm⟩ := sorted_coverage big mem
    apply forbid x y z hx xy yz hz v E W adm (by simpa [shortened] using g 1 (by omega))
    intro a b c _ val
    let q := a*x+b*y+c*z
    change |q|≤((M+1:ℕ):ℤ) at val
    change shortened n x y z q
    rw [abs_le] at val
    rcases le_total 0 q with h|h
    · simpa [shortened,Int.toNat_of_nonneg h] using g q.toNat (by omega)
    obtain ⟨r,s,t,e,co⟩ := g (-q).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at e
    exact ⟨-r,-s,-t,by linarith,by simpa using co⟩

def radii (x H D : ℤ) := |x| + max |H| |D|

theorem no_short_shift {n : ℕ} {a b c x y z : ℤ} {u v w : V}
    (hu : area v w=a) (hv : area w u=b) (hw : area u v=c)
    (one : shortened n a b c 1)
    (all : ∀ q : V, (n:ℤ)+1 ≤ radii (x+dot u q)
      (y+z+dot v q+dot w q) (y-z+dot v q-dot w q)) :
    ¬shortened n a b c (x*a+y*b+z*c) := by
  obtain ⟨i,j,k,e,_⟩ := one
  rintro ⟨r,s,t,g,h⟩
  have diff : (r-x)*a+(s-y)*b+(t-z)*c=0 := by linarith
  obtain ⟨q,hx,hy,hz⟩ := kernel_span hu hv hw e diff
  have l := all q
  rw [hx,hy,hz] at l
  simp only [radii,abs_eq_max_neg] at l h
  omega

theorem two_layers {n : ℕ} {s r l x y z : ℤ} (large : (n:ℤ)+1≤2*s-1)
    (d : 0≤y-z) (top : y-z≤(n:ℤ)+1)
    (one : shortened n (2*s-1) ((r+l)*s-r) ((r+l)*s-l) 1)
    (zero : ∀ j : ℤ, (n:ℤ)+1 ≤ radii (x+j*(r+l)) (y+z-2*j) (y-z))
    (neg : ∀ j : ℤ, (n:ℤ)+1 ≤ |x-r+j*(r+l)| + (2*s-1)-(y-z)) :
    ¬shortened n (2*s-1) ((r+l)*s-r) ((r+l)*s-l)
      (x*(2*s-1)+y*((r+l)*s-r)+z*((r+l)*s-l)) := by
  refine no_short_shift (u:=(r+l,r)) (v:=(-1,s-1)) (w:=(-1,-s))
    (by simp only [area]; ring) (by simp only [area]; ring) (by simp only [area]; ring) one ?_
  rintro ⟨j,i⟩
  simp only [dot]
  rw [show x+((r+l)*j+r*i) = x+i*r+j*(r+l) by ring,
    show y+z+(-1*j+(s-1)*i)+(-1*j+-s*i) = y+z-i-2*j by ring,
    show y-z+(-1*j+(s-1)*i)-(-1*j+-s*i) = y-z+i*(2*s-1) by ring]
  rcases lt_trichotomy i 0 with hi|hi|hi
  · by_cases g : i = -1
    · subst i
      have h := neg j
      simp only [radii,neg_one_mul,abs_eq_max_neg] at h ⊢
      omega
    have h := mul_le_mul_of_nonneg_right (show i≤ -2 by omega) (show 0≤2*s-1 by omega)
    have h' : y-z+i*(2*s-1) ≤ -((n:ℤ)+1) := by linarith
    simp only [radii,abs_eq_max_neg]
    omega
  · subst i
    simpa using zero j
  · have h := mul_le_mul_of_nonneg_right (show 1≤ i by omega) (show 0≤2*s-1 by omega)
    have h' : (n:ℤ)+1 ≤ y-z+i*(2*s-1) := by linarith
    simp only [radii,abs_eq_max_neg]
    omega

theorem nearest_zero {x h : ℤ} (hx : 0≤x) (sm : 2*x≤h) (j : ℤ) : x≤|x+j*h| := by
  rcases le_or_gt 0 j with u|u
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg u (by omega))) (le_abs_self _)
  have v := mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (show 0≤h by omega)
  exact le_trans (by linarith : x ≤ -(x+j*h)) (neg_le_abs _)

theorem neg_layer {n s r l x D : ℤ} (xr : x≤ r) (close : r-l≤2*x)
    (h : n+1 ≤ r-x+(2*s-1)-D) (j : ℤ) :
    (n:ℤ)+1 ≤ |x-r+j*(r+l)| + (2*s-1)-D := by
  have g := nearest_zero (x:=r-x) (h:=r+l) (by omega) (by omega) (-j)
  rw [show r-x+-j*(r+l) = -(x-r+j*(r+l)) by ring,abs_neg] at g
  omega

theorem long_hole {n T : ℕ} {m r l : ℤ} (hn : 5<n) (hm : 0≤ m) (hu : 4*m<n)
    (hl : 2≤l) (lr : l< r) (wide : r-l≤2*((n:ℤ)-m)-1) (high : 2*m+3≤ r)
    (big : 2*(n:ℤ)*(n+1) ≤ T) :
    let s := (n:ℤ)-m
    shortened n (2*s-1) ((r+l)*s-r) ((r+l)*s-l) 1 →
      ¬shell_ok n T (2*s-1) ((r+l)*s-r) ((r+l)*s-l) := by
  intro s one ok
  let t : ℤ := n+1
  let d := r-l
  let u := (d+1)/2
  let x := u+(t-u)%2
  let y := (t-x)/2
  have bounds : 0≤x ∧ 2*x≤ r+l ∧ d≤2*x ∧ x≤ r ∧ 0≤y ∧ 2*y=t-x := by
    unfold y x u d t
    omega
  have large : t≤2*s-1 := by unfold t s; omega
  have miss := two_layers (r:=r) (l:=l) (x:=x) (y:=y) (z:= -y) (s:=s) (n:=n)
    large (by omega) (by unfold t at *; omega) one
    (by
      intro j
      have g := nearest_zero bounds.1 bounds.2.1 j
      simp only [radii,abs_eq_max_neg] at g ⊢
      unfold t at *
      omega)
    (neg_layer (by omega) bounds.2.2.1 (by unfold s t at *; omega))
  apply miss
  apply ok
  · simp only [abs_eq_max_neg]
    unfold t at *
    omega
  rw [show x*(2*s-1)+y*((r+l)*s-r)+ -y*((r+l)*s-l)=x*(2*s-1)-y*d by unfold d; ring]
  have u₁ : x*(2*s-1) ≤ 2*(n:ℤ)*(n+1) := by
    rw [mul_comm (2*(n:ℤ))]
    exact mul_le_mul (by unfold t at *; omega) (by unfold s; omega) (by omega) (by omega)
  have u₂ : y*d ≤ 2*(n:ℤ)*(n+1) := by
    rw [mul_comm (2*(n:ℤ))]
    exact mul_le_mul (by unfold t at *; omega) (by unfold d; omega) (by unfold d; omega) (by omega)
  have p := mul_nonneg bounds.1 (show 0≤2*s-1 by unfold t at *; omega)
  have q := mul_nonneg (show 0≤y by omega) (show 0≤d by unfold d; omega)
  rw [abs_le]
  omega

theorem hole_value (n m r l : ℤ) (hn : 6≤n) (hu : 4*m<n)
    (hl : 2≤l) (lr : l< r) (low : r≤2*m+2) :
    let s := n-m
    let X := (r+l+2)/2
    let z := m+2-(r+1)/2
    let y := n+1-X-z
    |X*(2*s-1)+y*((r+l)*s-r)+z*((r+l)*s-l)| ≤ P n m+1 := by
  intro s X z y
  let t := n+1
  let R := 2*m+2
  let a := 2*s-1
  let b := (r+l)*s-r
  let b₀ := a*X-s
  let F (x : ℤ) := 2*(a*x+(t-x)*(a*x-s))+2*m+4-x
  have cond : 1≤ s ∧ 1≤z ∧ z≤y ∧ 2*z≤2*m+4-X ∧ 0≤X ∧ X≤ r ∧ X≤R := by
    unfold s y z X R
    omega
  have pos : 0≤a := by unfold a; omega
  have bp : 0≤b := by
    unfold b
    nlinarith [mul_nonneg (show 0≤ r+l by omega) (show 0≤ s-1 by omega)]
  have cp : 0≤(r+l)*s-l := by unfold b at bp; omega
  rw [abs_of_nonneg (add_nonneg (add_nonneg (mul_nonneg (by omega) pos)
      (mul_nonneg (by omega) bp)) (mul_nonneg (by omega) cp))]
  have gap : 0≤b₀-b ∧ r-l≤1+2*(b₀-b) := by
    have e : b₀-b=(2*X-1-r-l)*s+r-X := by unfold b₀ b a; ring
    have v : 0≤2*X-1-r-l := by unfold X; omega
    have w := mul_le_mul_of_nonneg_left cond.1 v
    constructor <;> linarith [cond.2.2.2.2.2.1]
  have bound : 2*(X*a+y*b+z*((r+l)*s-l)) ≤ F X := by
    have q := mul_le_mul_of_nonneg_left gap.2 (show 0≤z by omega)
    have u := mul_nonneg (show 0≤y-z by omega) gap.1
    have h : t-X=y+z := by unfold t y; ring
    unfold F
    rw [h]
    change 2*(X*a+y*b+z*((r+l)*s-l)) ≤ 2*(a*X+(y+z)*b₀)+2*m+4-X
    have e : (r+l)*s-l=b+(r-l) := by unfold b; ring
    rw [e]
    linarith [cond.2.2.2.1]
  have mono : F X ≤ F R := by
    rcases lt_or_eq_of_le cond.2.2.2.2.2.2 with u|u
    · have w : 0≤t+1-R-X := by unfold t R at *; omega
      have v := mul_nonneg (show 0≤R-X by omega)
        (show 0≤2*a*(t+1-R-X)+2*s-1 by
          linarith [mul_nonneg pos w,cond.1])
      unfold F
      linarith
    · rw [u]
  have e : F R=2*(P n m+1) := by unfold F R a t s P; ring
  change X*a+y*b+z*((r+l)*s-l) ≤ _
  omega

theorem short_hole {n T : ℕ} {m r l : ℤ} (hn : 5<n) (hu : 4*m<n)
    (hl : 2≤l) (lr : l< r) (low : r≤2*m+2) (big : P n m+1 ≤ (T:ℤ)) :
    let s := (n:ℤ)-m
    shortened n (2*s-1) ((r+l)*s-r) ((r+l)*s-l) 1 →
      ¬shell_ok n T (2*s-1) ((r+l)*s-r) ((r+l)*s-l) := by
  intro s one ok
  let X := (r+l+2)/2
  let z := m+2-(r+1)/2
  let y := (n:ℤ)+1-X-z
  have h : 0≤X ∧ X≤ r ∧ r-l≤2*X ∧ 2*X≤ r+l+2 ∧ 1≤z ∧ z≤y ∧
      X+y+z=(n:ℤ)+1 ∧ (n:ℤ)+1≤ r-X+(2*s-1)-(y-z) := by
    unfold s y z X
    omega
  have miss := two_layers (r:=r) (l:=l) (x:=X) (y:=y) (z:=z) (s:=s) (n:=n)
    (by unfold s; omega) (by omega) (by omega) one
    (by
      intro j
      have u : 0≤j*(r+l-2) ∨ j*(r+l+2)≤ -(r+l+2) := by
        rcases le_or_gt 0 j with v|v
        · exact Or.inl (mul_nonneg v (by omega))
        · right
          linarith [mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (show 0≤ r+l+2 by omega)]
      simp only [radii,abs_eq_max_neg]
      simp only [mul_add,mul_sub] at u ⊢
      omega)
    (neg_layer (by omega) (by omega) (by omega))
  exact miss (ok _ _ _ (by simp only [abs_eq_max_neg]; omega)
    ((hole_value n m r l (by omega) hu hl lr low).trans big))

abbrev target (n : ℕ) := (Finset.range n).sup (fun j => (P n j).toNat)

def family (n : ℕ) (a b c : ℤ) : Prop :=
  ∃ m r l : ℤ, 0≤ m ∧ 4*m<n ∧ 2≤l ∧ l< r ∧
    r-l≤2*((n:ℤ)-m)-1 ∧ a=2*((n:ℤ)-m)-1 ∧ b=(r+l)*(n-m)-r ∧ c=(r+l)*(n-m)-l

theorem base_target {n : ℕ} (hn : 5<n) : 2*(n:ℤ)*(n+1)≤(target n:ℤ) := by
  have h : (P n 0).toNat ≤ target n := Finset.le_sup (f:=fun j : ℕ => (P n j).toNat)
    (Finset.mem_range.mpr (show 0<n by omega))
  have g : 2*(n:ℤ)*(n+1)≤P n 0 := by unfold P; nlinarith
  omega

theorem family_excluded {n : ℕ} {a b c : ℤ} (hn : 5<n) (fam : family n a b c)
    (one : shortened n a b c 1) : ¬shell_ok n (target n + 1) a b c := by
  obtain ⟨m,r,l,hm,hu,hl,lr,wide,rfl,rfl,rfl⟩ := fam
  rcases le_or_gt r (2*m+2) with h|h
  · have g : (P n m.toNat).toNat ≤ target n :=
      Finset.le_sup (f:=fun j : ℕ => (P n j).toNat) (Finset.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg hm] at g
    exact short_hole hn hu hl lr h (by omega) one
  · have g := base_target hn
    exact long_hole hn hm hu hl lr wide (by omega) (by omega) one

theorem shell_of_covered {n T : ℕ} {a b c : ℤ} (cov : covered n T a b c) :
    shell_ok n T a b c := by
  intro i j k _ val
  let q := i*a+j*b+k*c
  change |q|≤(T:ℤ) at val
  change shortened n a b c q
  rw [abs_le] at val
  rcases le_total 0 q with h|h
  · simpa [shortened,Int.toNat_of_nonneg h] using cov q.toNat (by omega)
  obtain ⟨r,s,t,e,co⟩ := cov (-q).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at e
  exact ⟨-r,-s,-t,by linarith,by simpa using co⟩

theorem family_upper {n T : ℕ} {a b c : ℤ} (hn : 5<n) (fam : family n a b c)
    (cov : covered n T a b c) : T≤target n := by
  by_contra! bad
  have g : covered n (target n+1) a b c := fun _ h => cov _ (by omega)
  exact family_excluded hn fam (by simpa [shortened] using g 1 (by omega)) (shell_of_covered g)

theorem sharp_weights {n m : ℕ} (hn : 5<n) (hm : 1≤ m) (hu : 4*m<n) :
    let s := (n:ℤ)-m
    let r := 2*(m:ℤ)+2
    let a := 2*s-1
    let b := (2*r-1)*s-r
    family n a b (b+1) ∧ ∀ T : ℕ, covered n T a b (b+1) ↔ T≤(P n m).toNat := by
  intro s r a b
  have high : 2≤ r-1 := by unfold r; omega
  have lr : r-1< r := by omega
  have hw : r-(r-1)≤2*((n:ℤ)-m)-1 := by omega
  have B : b=(r+(r-1))*s-r := by unfold b; ring
  have C : b+1=(r+(r-1))*s-(r-1) := by unfold b; ring
  have top : covered n (P n m).toNat a b (b+1) := by
    have e : b=4*(n:ℤ)*m-4*(m:ℤ)^2+3*n-5*m-2 := by unfold b s r; ring
    have f : a=2*((n:ℤ)+1)-(2*(m:ℤ)+2)-1 := by unfold a s; ring
    rw [e,f]
    exact prescribed n m hn hm hu
  refine ⟨⟨m,r,r-1,by omega,by omega,high,lr,hw,rfl,B,C⟩,?_⟩
  intro T
  constructor
  · intro cov
    by_contra! bad
    have g : covered n ((P n m).toNat+1) a b (b+1) := fun _ h => cov _ (by omega)
    have e : shortened n a b (b+1) 1 := by simpa [shortened] using g 1 (by omega)
    have k := shell_of_covered g
    rw [C,B] at e k
    exact short_hole (m:=m) (r:=r) (l:=r-1) (T:=(P n m).toNat+1) hn (by omega)
      high lr (by unfold r; omega) (by omega) e k
  · exact fun h _ u => top _ (u.trans h)

theorem family_sharp (n : ℕ) (hn : 5<n) :
    ∃ a b c : ℤ, family n a b c ∧ ∀ T : ℕ, covered n T a b c ↔ T ≤ target n := by
  obtain ⟨m,hm,hu,e⟩ := best_param n hn
  unfold target
  rw [e]
  exact ⟨_,_,_,sharp_weights (m:=m) hn hm hu⟩

theorem unequal_shift {t r l μ ν x D i j : ℤ}
    (hr : 0≤ r) (hu : t≤μ) (hv : t≤ν) (ht : 0≤t)
    (slope : 2*t≤2*r+l+2*μ-ν) (hgap : 0≤ r+l+μ-ν)
    (hd : -t≤x+D) (hd' : -t≤D)
    (cheap : |x+i*r+j*l|+|D+i*μ-j*ν|<t) :
    (j< i → i≤1) ∧ (1≤ i → 0≤j) := by
  have b : D+i*μ-j*ν<t := by linarith [le_abs_self (D+i*μ-j*ν),abs_nonneg (x+i*r+j*l)]
  have c : x+i*r+j*l+(D+i*μ-j*ν)<t := by
    linarith [le_abs_self (x+i*r+j*l),le_abs_self (D+i*μ-j*ν)]
  constructor
  · intro less
    by_contra! hi
    by_cases p : 1≤j
    · have a := mul_nonneg (show 0≤j-1 by omega) hgap
      have d := mul_nonneg (show 0≤ i-j-1 by omega) (show 0≤ r+μ by omega)
      linarith only [a,d,slope,hd,c]
    · have im := mul_le_mul_of_nonneg_right (show 2≤ i by omega) (show 0≤μ by omega)
      have jn := mul_nonpos_of_nonpos_of_nonneg (show j≤0 by omega) (show 0≤ν by omega)
      omega
  · intro hi
    by_contra! hj
    have im := mul_le_mul_of_nonneg_right hi (show 0≤μ by omega)
    have jn := mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (show 0≤ν by omega)
    omega

theorem equal_shift {t r l e f x H D i : ℤ}
    (enough : |e+f|≤ r+l)
    (bound : t+|x|≤2*(r+l) ∨ t+|x|+2*|e+f|≤H+2*(r+l))
    (cheap : radii (x+i*r+i*l) (H-i*e-i*f) D < t) : |i|≤1 := by
  have u := abs_sub (x+i*r+i*l) x
  rw [show x+i*r+i*l-x=i*(r+l) by ring,abs_mul,abs_of_nonneg ((abs_nonneg _).trans enough)] at u
  have w := abs_add_le (H-i*e-i*f) (i*(e+f))
  rw [show H-i*e-i*f+i*(e+f)=H by ring,abs_mul] at w
  unfold radii at cheap
  have a := le_max_left |H-i*e-i*f| |D|
  have b := abs_nonneg (H-i*e-i*f)
  by_contra! hi
  have p := mul_le_mul_of_nonneg_right (show 2≤|i| by omega) ((abs_nonneg _).trans enough)
  have q := mul_le_mul_of_nonneg_right (show 2≤|i| by omega) (sub_nonneg.mpr enough)
  rcases bound with h|h <;> linarith [le_abs_self H]

theorem long_diagonal {t h E Q K : ℤ}
    (sum : 2*Q≤h+E) (small : 3*E≤h) :
    t+(Q-K)+2*E≤t-Q-K+2*h := by omega

theorem neighbor {t r l e f μ ν x H D i j : ℤ}
    (ht : 0≤t) (hr : 0≤ r) (hl : 0≤l)
    (hu : t≤μ) (hv : t≤ν) (s₁ : 2*t≤2*r+l+2*μ-ν) (s₂ : 2*t≤2*l+r+2*ν-μ)
    (gap : |μ-ν|≤ r+l) (enough : |e+f|≤ r+l)
    (bound : t+|x|≤2*(r+l) ∨ t+|x|+2*|e+f|≤H+2*(r+l))
    (hd : |x|+|D|≤t)
    (low : radii (x+i*r+j*l) (H-i*e-j*f) (D+i*μ-j*ν)<t) :
    (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i= -1 ∧ j=0) ∨
    (i=0 ∧ j=1) ∨ (i=0 ∧ j= -1) ∨ (i=1 ∧ j=1) ∨ (i= -1 ∧ j= -1) := by
  have cheap : |x+i*r+j*l|+|D+i*μ-j*ν|<t :=
    (add_le_add (le_refl _) (le_max_right _ _)).trans_lt low
  have eq : i=j → |i|≤1 := by
    rintro rfl
    exact equal_shift enough bound low
  clear low enough bound
  rw [abs_le] at gap
  have xd := le_abs_self x
  have xd₁ := neg_le_abs x
  have dd := le_abs_self D
  have dd₁ := neg_le_abs D
  have xx := abs_nonneg x
  simp only [abs_eq_max_neg] at eq
  have a := unequal_shift hr hu hv ht s₁ (by omega) (x:=x) (D:=D) (by omega) (by omega) cheap
  have b := unequal_shift hl hv hu ht s₂ (by omega) (x:=x) (D:=-D) (i:=j) (j:=i)
    (by omega) (by omega) (by
      rw [show x+j*l+i*r=x+i*r+j*l by ring,show -D+j*ν-i*μ= -(D+i*μ-j*ν) by ring,abs_neg]
      exact cheap)
  have c := unequal_shift hr hu hv ht s₁ (by omega) (x:=-x) (D:=-D) (i:=-i) (j:=-j)
    (by omega) (by omega) (by
      rw [show -x+-i*r+-j*l= -(x+i*r+j*l) by ring,
        show -D+-i*μ- -j*ν= -(D+i*μ-j*ν) by ring,abs_neg,abs_neg]
      exact cheap)
  have d := unequal_shift hl hv hu ht s₂ (by omega) (x:=-x) (D:=D) (i:=-j) (j:=-i)
    (by omega) (by omega) (by
      rw [show -x+-j*l+-i*r= -(x+i*r+j*l) by ring,
        show D+-j*ν- -i*μ=D+i*μ-j*ν by ring,abs_neg]
      exact cheap)
  clear ht hr hl hu hv s₁ s₂ gap hd cheap xd xd₁ dd dd₁ xx
  rcases lt_trichotomy i j with k|k|k
  · have upper := b.1 k
    have := c.1 (by omega)
    omega
  · have := eq k
    omega
  · have upper := a.1 k
    have := d.1 (by omega)
    omega

def aligned (a b c r l e f μ ν : ℤ) : Prop :=
  ∃ v w : V, area v w=a ∧ area w (l,r)=b ∧ area (l,r) v=c ∧
    v.2+w.2= -e ∧ v.1+w.1= -f ∧ v.2-w.2=μ ∧ v.1-w.1= -ν

theorem weight_id {a b c r l e f μ ν : ℤ} (basis : aligned a b c r l e f μ ν) :
    2*a=μ*f+ν*e ∧ b+c=r*ν+l*μ ∧ c-b=r*f-l*e ∧ (μ-e)%2=0 ∧ (ν-f)%2=0 := by
  obtain ⟨v,w,rfl,rfl,rfl,h,k,g,d⟩ := basis
  rw [show e= -(v.2+w.2) by omega,show f= -(v.1+w.1) by omega,
      ← g,show ν= -(v.1-w.1) by omega]
  simp only [area]
  refine ⟨by ring,by ring,by ring,by omega,by omega⟩

def shape (t r l e f μ ν : ℤ) : Prop :=
  60≤t ∧ 260*t≤1000*r ∧ 260*t≤1000*l ∧ 100*r≤62*t ∧ 100*l≤62*t ∧
    1000*|r-l|≤184*t ∧ 121*t≤100*μ ∧ 121*t≤100*ν ∧ 100*μ≤169*t ∧ 100*ν≤169*t ∧
    100*|e|≤34*t ∧ 100*|f|≤34*t ∧
    644*t≤1000*(r+l) ∧ 100*(r+l)≤106*t ∧ 1000*|e+f|≤118*t ∧ 100*|μ-ν|≤27*t ∧ 3*|e+f|≤ r+l ∧ 2*t≤2*r+l+2*μ-ν ∧ 2*t≤2*l+r+2*ν-μ ∧
    157*t≤100*(r+μ) ∧ 157*t≤100*(l+ν) ∧ 49*t+100*|μ-ν|≤100*(r+l)

def expensive (t r l e f μ ν x H D : ℤ) : Prop :=
  t≤ radii x H D ∧ t≤ radii (x+r) (H-e) (D+μ) ∧ t≤ radii (x-r) (H+e) (D-μ) ∧
  t≤ radii (x+l) (H-f) (D-ν) ∧ t≤ radii (x-l) (H+f) (D+ν) ∧
  t≤ radii (x+r+l) (H-e-f) (D+μ-ν) ∧ t≤ radii (x-r-l) (H+e+f) (D-μ+ν)

theorem forced_cost {t r l e f μ ν x H D : ℤ} (sh : shape t r l e f μ ν)
    (hx' : t+|x|≤2*(r+l) ∨ t+|x|+2*|e+f|≤H+2*(r+l)) (hd : |x|+|D|≤t)
    (bad : expensive t r l e f μ ν x H D) (i j : ℤ) :
    t ≤ radii (x+i*r+j*l) (H-i*e-j*f) (D+i*μ-j*ν) := by
  by_contra! low
  obtain ⟨ht,hr,hl,_,_,_,hu,hv,pu,pv,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have g := neighbor (by omega) (by omega) (by omega) (by omega) (by omega)
    joint.2.1 joint.2.2.1 (by omega) (by omega) hx' hd low
  obtain ⟨w₀,w₁,w₂,w₃,w₄,w₅,w₆⟩ := bad
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [zero_mul,one_mul,neg_one_mul,add_zero,sub_zero,sub_neg_eq_add,← sub_eq_add_neg] at low <;>
    omega

theorem missing {n T : ℕ} {a b c r l e f μ ν x H D : ℤ} (basis : aligned a b c r l e f μ ν)
    (sh : shape (n+1) r l e f μ ν) (cov : covered n T a b c) (ht : 1≤T)
    (hx' : (n:ℤ)+1+|x|≤2*(r+l) ∨ (n:ℤ)+1+|x|+2*|e+f|≤H+2*(r+l)) (hd : |x|+|D|≤(n:ℤ)+1)
    (par : (H-D)%2=0) (bad : expensive (n+1) r l e f μ ν x H D) :
    2*(T:ℤ) < |2*a*x+(b+c)*H-(c-b)*D| := by
  obtain ⟨v,w,hu,hv,hw,g₁,g₂,g₃,g₄⟩ := basis
  let y := (H+D)/2
  let z := (H-D)/2
  have hy : y+z=H := by unfold y z; omega
  have hz : y-z=D := by unfold y z; omega
  have one : shortened n a b c 1 := by simpa [shortened] using cov 1 ht
  have miss : ¬shortened n a b c (x*a+y*b+z*c) := by
    apply no_short_shift hu hv hw one
    rintro ⟨j,i⟩
    simp only [dot,hy,hz]
    rw [show x+(l*j+r*i) = x+i*r+j*l by ring,
        show H+(v.1*j+v.2*i)+(w.1*j+w.2*i)=H-i*e-j*f by
          linarith only [congrArg (fun t : ℤ => t*i) g₁,congrArg (fun t : ℤ => t*j) g₂],
        show D+(v.1*j+v.2*i)-(w.1*j+w.2*i)=D+i*μ-j*ν by
          linarith only [congrArg (fun t : ℤ => t*i) g₃,congrArg (fun t : ℤ => t*j) g₄]]
    exact forced_cost sh hx' hd bad i j
  rw [← hy,← hz,show 2*a*x+(b+c)*(y+z)-(c-b)*(y-z)=2*(x*a+y*b+z*c) by ring,abs_mul]
  let q := x*a+y*b+z*c
  change ¬shortened n a b c q at miss
  change 2*(T:ℤ) < |(2:ℤ)| * |q|
  rw [abs_of_pos (zero_lt_two : (0:ℤ)<2)]
  by_contra! low
  rw [abs_eq_max_neg] at low
  apply miss
  rcases le_total 0 q with g|g
  · simpa [shortened,Int.toNat_of_nonneg g] using cov q.toNat (by omega)
  obtain ⟨i,j,k,eq,co⟩ := cov (-q).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at eq
  exact ⟨-i,-j,-k,by linarith,by simpa using co⟩

theorem cubic_floor {n : ℕ} (hn : 60≤(n:ℤ)+1) :
    3*((n:ℤ)+1)^3 ≤ 10*(target n:ℤ) := by
  let x : ℤ := ↑(n/5)
  let u := (n:ℤ)-5*x
  have hx : 11≤x := by unfold x; omega
  have hu : 0≤u := by unfold u x; omega
  have e : (n:ℤ)=5*x+u := by unfold u; ring
  have g : (P n x).toNat ≤ target n :=
    Finset.le_sup (f:=fun j : ℕ => (P n j).toNat) (show n/5∈Finset.range n by
      rw [Finset.mem_range]; omega)
  have lower : 48*x^3+30*x^2-2*x≤P n x := by
    rw [e]
    unfold P
    nlinarith [mul_nonneg (sq_nonneg x) hu,mul_nonneg (show 0≤x by omega) (sq_nonneg u),
      mul_nonneg (show 0≤x by omega) hu]
  have cube := pow_le_pow_left₀ (show 0≤(n:ℤ)+1 by omega)
    (show (n:ℤ)+1≤5*x+5 by unfold x; omega) 3
  have h : P n x≤(target n:ℤ) := by omega
  have a := mul_nonneg (show 0≤x-11 by omega) (sq_nonneg x)
  have b := mul_nonneg (show 0≤x-11 by omega) (show 0≤x by omega)
  linarith only [cube,h,lower,a,b,hx]

theorem weight_bounds {t a b c r l e f μ ν : ℤ}
    (basis : aligned a b c r l e f μ ν) (sh : shape t r l e f μ ν) :
    1000*a≤146*t^2 ∧ 1000*(b+c)≥779*t^2 ∧ 100*(b+c)≤210*t^2 ∧ 100*(c-b)≤37*t^2 := by
  obtain ⟨p,q,h,_,_⟩ := weight_id basis
  obtain ⟨ht,hr,hl,pr,pl,_,hu,hv,pu,pv,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  simp only [abs_eq_max_neg] at he hf
  refine ⟨?_,?_,?_,?_⟩
  · have v := mul_le_mul pu smallE (by have := abs_nonneg (e+f); omega) (by omega)
    have d := mul_le_mul smallD (show 100*|e|≤34*t by rw [abs_eq_max_neg]; omega)
      (by have := abs_nonneg e; omega) (by omega)
    rw [show 100*|μ-ν| * (100*|e|)=10000*(|μ-ν| * |e|) by ring,← abs_mul] at d
    linarith only [p,v,d,neg_le_abs ((μ-ν)*e),
      mul_le_mul_of_nonneg_left (le_abs_self (e+f)) (show 0≤μ by omega),sq_nonneg t]
  · linarith only [q,mul_le_mul_of_nonneg_right lowH (show 0≤t by omega),
      mul_le_mul_of_nonneg_left hv (show 0≤ r by omega),mul_le_mul_of_nonneg_left hu (show 0≤l by omega),sq_nonneg t]
  · linarith only [sq_nonneg t,q,mul_le_mul pr pv (by omega) (by omega),mul_le_mul pl pu (by omega) (by omega)]
  · linarith only [sq_nonneg t,h,mul_le_mul_of_nonneg_right highH (show 0≤t by omega),mul_le_mul (show 100*f≤34*t by omega) (show r≤ r by omega) (by omega) (by omega),
      mul_le_mul (show 100*(-e)≤34*t by omega) (show l≤l by omega) (by omega) (by omega)]

theorem costPH {t x H D : ℤ} (h : t≤x+(H)) : t≤ radii x H D :=
  h.trans (add_le_add (le_abs_self _)
    (le_trans (le_abs_self _) (le_max_left _ _)))

theorem costPU {t x H D : ℤ} (h : t≤x+(D)) : t≤ radii x H D :=
  h.trans (add_le_add (le_abs_self _)
    (le_trans (le_abs_self _) (le_max_right _ _)))

theorem costPV {t x H D : ℤ} (h : t≤x+(-D)) : t≤ radii x H D :=
  h.trans (add_le_add (le_abs_self _)
    (le_trans (neg_le_abs _) (le_max_right _ _)))

theorem costNH {t x H D : ℤ} (h : t≤-x+(H)) : t≤ radii x H D :=
  h.trans (add_le_add (neg_le_abs _)
    (le_trans (le_abs_self _) (le_max_left _ _)))

theorem costNU {t x H D : ℤ} (h : t≤-x+(D)) : t≤ radii x H D :=
  h.trans (add_le_add (neg_le_abs _)
    (le_trans (le_abs_self _) (le_max_right _ _)))

theorem costNV {t x H D : ℤ} (h : t≤-x+(-D)) : t≤ radii x H D :=
  h.trans (add_le_add (neg_le_abs _)
    (le_trans (neg_le_abs _) (le_max_right _ _)))

theorem costZU {t x H D : ℤ} (h : t≤D) : t≤ radii x H D :=
  h.trans ((le_abs_self D).trans ((le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))))

theorem costZV {t x H D : ℤ} (h : t≤ -D) : t≤ radii x H D :=
  h.trans ((neg_le_abs D).trans ((le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))))

set_option maxHeartbeats 500000 in
theorem edge_lengths {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) :
    r+μ≤2*(n:ℤ)+1 ∧ l+ν≤2*(n:ℤ)+1 := by
  let t : ℤ := n+1
  let x := t-2*(39*t/100)
  obtain ⟨A,_,_,C⟩ := weight_bounds basis sh
  have gap : 100*|μ-ν|≤27*t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
    exact smallD
  have sh₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,hu,hv,pu,pv,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  obtain ⟨_,_,_,jointR,jointL,Dgap⟩ := joint
  have xe : 22*t≤100*x ∧ 1000*x≤254*t ∧ (t-x)%2=0 := by unfold x t; omega
  have mid : 100*|x|≤59*t ∧ t+|x|≤2*(r+l) := by
    simp only [abs_eq_max_neg]
    unfold t at *
    omega
  have short (D : ℤ) (hD : D=t-x ∨ D= -(t-x)) :
      ¬expensive t r l e f μ ν x 0 D := by
    intro bad
    have d : |x|+|D|≤t := by
      simp only [abs_eq_max_neg]
      unfold t at *
      omega
    have par : (0-D)%2=0 := by omega
    have high := missing basis sh₀ cov (by omega) (Or.inl mid.2) d par bad
    have m := cubic_floor ht
    have L := mul_le_mul_of_nonneg_left xe.2.1 (show 0≤a by omega)
    have U : 0 ≤ 2*a*x := mul_nonneg (by omega) (by unfold t at *; omega)
    have F : (c-b)*D ≤ (c-b)*t :=
      mul_le_mul_of_nonneg_left (by unfold t at *; omega) (by omega)
    have G : (c-b)*(-D) ≤ (c-b)*t :=
      mul_le_mul_of_nonneg_left (by unfold t at *; omega) (by omega)
    have B₁ := mul_le_mul_of_nonneg_right A (show 0≤t by unfold t; omega)
    have B₂ := mul_le_mul_of_nonneg_right C (show 0≤t by unfold t; omega)
    unfold t at *
    rw [abs_eq_max_neg] at high
    push_cast at high
    rcases lt_max_iff.mp high with v|v <;>
      linarith only [v,m,L,U,F,G,B₁,B₂,pow_nonneg (show 0≤(n:ℤ)+1 by omega) 3]
  constructor
  · by_contra! h
    apply short (t-x) (Or.inl rfl)
    simp only [abs_eq_max_neg] at gap Dgap
    unfold t at *
    refine ⟨costPU ?_,costPU ?_,costNV ?_,costPV ?_,costNU ?_,costPU ?_,costNU ?_⟩ <;> omega
  · by_contra! h
    apply short (-(t-x)) (Or.inr rfl)
    simp only [abs_eq_max_neg] at gap Dgap
    unfold t at *
    refine ⟨costPV ?_,costPU ?_,costNV ?_,costPV ?_,costNU ?_,costPV ?_,costNV ?_⟩ <;> omega

def center (r l e f : ℤ) := (r+l+|e+f|)/2
def penalty (t r l e f μ ν : ℤ) :=
  max 0 (max (center r l e f-r-(2*t-r-μ+1)/2) (center r l e f-l-(2*t-l-ν+1)/2))

theorem qk_range {t r l e f μ ν : ℤ} (sh : shape t r l e f μ ν)
    (a : r+μ≤2*t-1) (b : l+ν≤2*t-1) :
    let Q := center r l e f
    let K := penalty t r l e f μ ν
    260*t≤1000*(Q-K) ∧ 100*Q≤59*t ∧ 0≤K ∧ 1000*K≤151*t ∧
    |e+f|+|r-l|≤2*K+2+(2*t-r-μ)+(2*t-l-ν) := by
  obtain ⟨ht,hr,hl,pr,pl,d,_,_,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  have ep := abs_nonneg (e+f)
  have eb : 1000*|e+f|≤118*t := smallE
  have db : 1000*(r-l)≤184*t ∧ 1000*(l-r)≤184*t := by rw [abs_eq_max_neg] at d; omega
  clear he hf d
  intro Q K
  have eq : 2*Q≤ r+l+|e+f| ∧ r+l+|e+f|≤2*Q+1 := by unfold Q center; omega
  have a₁ : 2*(Q-r-K)≤2*t-r-μ+1 := by unfold K penalty Q; omega
  have a₂ : 2*(Q-l-K)≤2*t-l-ν+1 := by unfold K penalty Q; omega
  have pick : K=0 ∨ 2*K≤2*(Q-r)-(2*t-r-μ) ∨ 2*K≤2*(Q-l)-(2*t-l-ν) := by
    unfold K penalty Q
    omega
  have kp : 0≤K := le_max_left _ _
  have ss : |e+f|+|r-l|≤2*K+2+(2*t-r-μ)+(2*t-l-ν) := by
    rw [show |r-l|=max (r-l) (-(r-l)) from abs_eq_max_neg]
    omega
  have mn : r≤Q ∨ l≤Q := by omega
  exact ⟨by omega,by omega,kp,by omega,ss⟩

theorem center_cost {t r l e f μ ν D : ℤ} (sh : shape t r l e f μ ν)
    (hd : 0≤D ∧ 100*D≤41*t ∧ D≤(if 0≤e+f then μ-t else ν-t)) :
    let Q := center r l e f
    expensive t r l e f μ ν (if 0≤e+f then Q else -Q) (t-Q) D := by
  obtain ⟨ht,hr,hl,pr,pl,_,u,v,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  intro Q
  have q : 2*Q≤ r+l+|e+f| ∧ 0≤Q ∧ 100*Q≤59*t := by
    have w : 1000*|e+f|≤118*t := smallE
    have p := abs_nonneg (e+f)
    unfold Q center
    omega
  rw [abs_eq_max_neg] at he hf
  split
  · rename_i h
    rw [abs_of_nonneg h] at q smallE
    rw [if_pos h] at hd
    refine ⟨costPH ?_,costZU ?_,costZV ?_,costPV ?_,costZU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at q smallE
    rw [if_neg h] at hd
    refine ⟨costNH ?_,costZU ?_,costNV ?_,costZV ?_,costZU ?_,costPH ?_,costNH ?_⟩ <;> omega

theorem penalty_cost {t r l e f μ ν Q K : ℤ} (sh : shape t r l e f μ ν)
    (q : Q=center r l e f) (k : K=penalty t r l e f μ ν) (pos : 0<K)
    (lo : 260*t≤1000*(Q-K)) (hi : 100*Q≤59*t) :
    let X := Q-K
    ∃ D : ℤ, |D|=t-X ∧ expensive t r l e f μ ν (if 0≤e+f then X else -X) (t-Q-K) D := by
  intro X
  have pick : 2*X-r+μ≥2*t ∨ 2*X-l+ν≥2*t := by
    unfold penalty at k
    unfold X
    rw [← q] at k
    omega
  obtain ⟨ht,hr,hl,_,_,_,u,v,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  rw [abs_eq_max_neg] at he hf
  have sum : 2*Q≤ r+l+|e+f| := by rw [q]; unfold center; omega
  have eq : X=Q-K := rfl
  rcases pick with p|p <;> split
  · rename_i h
    rw [abs_of_nonneg h] at sum smallE
    refine ⟨t-X,by rw [abs_eq_max_neg]; omega,
      costPU ?_,costPU ?_,costPV ?_,costPV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at sum smallE
    refine ⟨-(t-X),by rw [abs_eq_max_neg]; omega,
      costNV ?_,costNU ?_,costNV ?_,costPV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonneg h] at sum smallE
    refine ⟨-(t-X),by rw [abs_eq_max_neg]; omega,
      costPV ?_,costPU ?_,costNV ?_,costPV ?_,costPU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at sum smallE
    refine ⟨t-X,by rw [abs_eq_max_neg]; omega,
      costNU ?_,costPU ?_,costNV ?_,costNV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega

def defect (r l e f : ℤ) := (r+l+|e+f|)%2
def location (x e f : ℤ) := if 0≤e+f then x else -x

def adjust (e f μ ν : ℤ) (K : ℤ) := if 0≤e+f then μ-ν else if K=0 then ν-μ else 0

theorem height_estimate {t a b c r l e f μ ν K : ℤ} (ha : 0≤a) (_bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape t r l e f μ ν)
    (hk : 0≤K) (km : 1000*K≤151*t) (kx : 260*t≤1000*(center r l e f-K)) :
    let Q := center r l e f
    let δ := defect r l e f
    let x := location (Q-K) e f
    1000*(4*a*x+2*(b+c)*(t-Q-K)) ≤
      1000*((b+c)*(2*t-r-l+δ)+2*a*(|e+f|-δ))+1000*adjust e f μ ν K*(c-b)-2000*(b+c+2*a)*K := by
  intro Q δ x
  obtain ⟨A,B,_,_⟩ := weight_bounds basis sh
  obtain ⟨_,g,h,_,_⟩ := weight_id basis
  have eq : 2*a*(r+l)-(b+c)*(e+f)=(μ-ν)*(c-b) := by
    rw [g,h,(weight_id basis).1]
    ring
  have q : 2*Q=r+l+|e+f|-δ := by unfold Q δ center defect; omega
  have pos : 0≤δ := by unfold δ defect; omega
  have loss := mul_le_mul_of_nonneg_right
    (show 2000*(b+c)≤1000*(2*(b+c)) by linarith) hk
  have extra : 4*a*x-(b+c)*|e+f|-2*a*(|e+f|-δ-2*K) ≤ adjust e f μ ν K*(c-b) := by
    obtain ⟨ht,_,_,_,_,_,_,v,u,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
    unfold x location adjust
    split
    · rename_i pe
      rw [abs_of_nonneg pe] at q ⊢
      linarith only [eq,congrArg (fun z : ℤ => a*z) q,mul_nonneg ha pos,mul_nonneg ha hk]
    · have p : 0≤b+c := by linarith [sq_nonneg t]
      have uQ : 0≤Q-K := by unfold Q; omega
      split
      · rename_i h
        rw [abs_of_nonpos (by omega : e+f≤0)] at q ⊢
        have y : 0≤2*(Q-K)-(e+f)-(r+l)-δ-2*K := by
          unfold δ defect at *
          omega
        linarith only [eq,mul_nonneg ha y]
      · have y : 0≤2*(Q-K)+|e+f|-δ-2*K := by
          have := abs_nonneg (e+f)
          unfold δ defect Q at *
          omega
        linarith only [mul_nonneg ha y,mul_nonneg p (abs_nonneg (e+f))]
  linarith only [extra,loss,congrArg (fun z : ℤ => (b+c)*z) q]

def centerBound (t a b c r l e f : ℤ) :=
  (b+c)*(2*t-r-l+defect r l e f)+2*a*(|e+f|-defect r l e f)

theorem witness_bound {n : ℕ} {a b c r l e f μ ν K D : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c)
    (hk : 0≤K) (_km : 1000*K≤151*((n:ℤ)+1))
    (kx : 260*((n:ℤ)+1)≤1000*(center r l e f-K)) (hi : 100*center r l e f≤59*((n:ℤ)+1))
    (hd : center r l e f-K+|D|≤(n:ℤ)+1) (par : ((n:ℤ)+1-center r l e f-K-D)%2=0)
    (bad : expensive (n+1) r l e f μ ν (location (center r l e f-K) e f)
      ((n:ℤ)+1-center r l e f-K) D) :
    let t := (n:ℤ)+1
    4000*((target n:ℤ)+1) < 1000*centerBound t a b c r l e f +
      1000*adjust e f μ ν K*(c-b) - 2000*(b+c+2*a)*K - 2000*(c-b)*D := by
  intro t
  let Q := center r l e f
  let x := location (Q-K) e f
  let H := t-Q-K
  have x0 : |x|=Q-K := by
    unfold x location
    split <;> simp only [abs_eq_max_neg] <;> unfold Q <;> omega
  have hx : 100*|x|≤59*t := by rw [x0]; unfold Q t; omega
  have hxx : t+|x|+2*|e+f|≤H+2*(r+l) := by
    rw [x0]
    apply long_diagonal
    · unfold Q center; omega
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := sh
      exact z.1
  have m := missing basis sh cov (by omega) (Or.inr hxx) (by rw [x0];exact hd) par bad
  change 2*(((target n+1:ℕ):ℤ)) < |2*a*x+(b+c)*H-(c-b)*D| at m
  have sign : 0 ≤ 2*a*x+(b+c)*H-(c-b)*D := by
    by_contra! neg
    rw [abs_of_neg neg] at m
    push_cast at m
    have floor := cubic_floor sh.1
    obtain ⟨A,B,_,C⟩ := weight_bounds basis sh
    have ht : 0≤t := by unfold t; omega
    have g : 0≤H := by unfold H t Q; omega
    have hA := mul_le_mul (show 100*(-x)≤59*t by rw [abs_eq_max_neg] at hx; omega) A
      (by omega) (by omega)
    have hB := mul_le_mul B g (by omega) (by omega)
    have hC := mul_le_mul (show 100*D≤74*t by rw [abs_eq_max_neg] at hd; unfold t; omega) C
      (by omega) (by omega)
    unfold t at *
    linarith only [hA,hB,hC,m,floor,pow_nonneg (show 0≤(n:ℤ)+1 by omega) 3]
  rw [abs_of_nonneg sign] at m
  push_cast at m
  have bound := height_estimate ha bc basis sh hk _km kx
  change 1000*(4*a*x+2*(b+c)*H) ≤ 1000*centerBound t a b c r l e f +
    1000*adjust e f μ ν K*(c-b)-2000*(b+c+2*a)*K at bound
  linarith only [m,bound]

theorem combined_bound {U V : ℤ} {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c)
    (hu₀ : (U+67)*((n:ℤ)+1)≤1000*(μ+ν-2*((n:ℤ)+1)))
    (up : 0≤U)
    (δ₀ : 1000*|μ-ν|≤(V-1480)*((n:ℤ)+1)) (uv : U+V≤2233)
    (vp : 0≤V) :
    let t := (n:ℤ)+1
    let K := penalty t r l e f μ ν
    4000*((target n:ℤ)+1) < 1000*centerBound t a b c r l e f -
      U*(c-b)*t ∧
    4000*((target n:ℤ)+1) < 1000*centerBound t a b c r l e f +
      V*(c-b)*t - 2000*(b+c+2*a)*K := by
  intro t K
  let Q := center r l e f
  have ht : 60≤t := sh.1
  obtain ⟨h₁,h₂⟩ := edge_lengths ha bc basis sh cov
  obtain ⟨lo,hi,kp,km,_⟩ := qk_range sh (by omega) (by omega)
  change 260*t≤1000*(Q-K) at lo
  change 100*Q≤59*t at hi
  change 0≤K at kp
  change 1000*K≤151*t at km
  have nn := sub_nonneg.mpr bc
  have sh₀ := sh
  obtain ⟨_,_,_,_,_,_,hu,hv,_,_,_,_,_,_,_,δ,_⟩ := sh₀
  let cut := min (41*t/100) (if 0≤e+f then μ-t else ν-t)
  let D := cut-(cut-(t-Q))%2
  have d : 0≤D ∧ 100*D≤41*t ∧ D≤(if 0≤e+f then μ-t else ν-t) := by
    unfold D cut t; split <;> omega
  have dp : U*t+1000*adjust e f μ ν 0≤2000*D := by
    have m := mul_le_mul_of_nonneg_right uv (show 0≤(n:ℤ)+1 by omega)
    have a : U*((n:ℤ)+1)+1000*|μ-ν|≤753*((n:ℤ)+1) := by linarith only [m,δ₀]
    have l : U*((n:ℤ)+1)+67*((n:ℤ)+1)≤1000*(μ+ν-2*((n:ℤ)+1)) := by linarith only [hu₀]
    unfold D cut adjust t
    rw [abs_eq_max_neg] at a
    split_ifs <;> omega
  have par₀ : (t-Q-D)%2=0 := by unfold D;omega
  have z : 4000*((target n:ℤ)+1) < 1000*centerBound t a b c r l e f - U*(c-b)*t := by
    have z := witness_bound (K:=0) (D:=D) ha bc basis sh cov le_rfl
      (by change 1000*0≤151*t; omega) (by change 260*t≤1000*(Q-0); omega) hi
      (by change Q-0+|D|≤t; rw [abs_eq_max_neg]; omega) (by change (t-Q-0-D)%2=0; omega)
      (by simp only [sub_zero]; exact center_cost sh d)
    have g := mul_le_mul_of_nonneg_left dp nn
    unfold t at *
    linarith only [z,g]
  refine ⟨z,?_⟩
  rcases eq_or_lt_of_le kp with u|u
  · rw [← u]
    have g := mul_nonneg nn (show 0≤t by omega)
    linarith only [z,mul_nonneg up g,mul_nonneg vp g]
  obtain ⟨d',hd',bad⟩ := penalty_cost sh (Q:=Q) (K:=K) rfl rfl u lo hi
  change |d'|=t-(Q-K) at hd'
  have par : (t-Q-K-d')%2=0 := by rw [abs_eq_max_neg] at hd'; omega
  have w := witness_bound ha bc basis sh cov kp km lo hi
    (show Q-K+|d'|≤t by omega) par bad
  have v := mul_le_mul_of_nonneg_left
    (show -1000*d'≤740*t by rw [abs_eq_max_neg] at hd'; omega) nn
  have adj := mul_le_mul_of_nonneg_left
    (show 1000*adjust e f μ ν K≤(V-1480)*t by
      unfold adjust t
      split_ifs <;> linarith only [δ₀,abs_nonneg (μ-ν),le_abs_self (μ-ν),neg_le_abs (μ-ν)]) nn
  unfold t at *
  linarith only [w,v,adj]

def G8 (t h : ℤ) := h*(4*t-h-3)*(2*t-h+1)
def slopeG (t h : ℤ) := 8*t^2-2*t-3-(13*t-4)*h+3*h^2

theorem grid_compare {n : ℕ} {h : ℤ} (ht : 60≤(n:ℤ)+1)
    (hl : 644*((n:ℤ)+1)≤1000*h) (hu : 100*h≤106*((n:ℤ)+1)) :
    G8 ((n:ℤ)+1) h ≤ 8*((target n:ℤ)+1)+13*((n:ℤ)+1) := by
  let t := (n:ℤ)+1
  let m := (h-3)/4
  let d := h-(4*m+3)
  have p : 0≤d ∧ d≤3 := by unfold d m; omega
  have bd (i : ℤ) (u : m≤ i) (v : i≤ m+1) :
      G8 t (4*i+3) ≤ 8*((target n:ℤ)+1)-4*(t+1) := by
    have g : (P n i.toNat).toNat≤target n :=
      Finset.le_sup (f:=fun j : ℕ => (P n j).toNat) (Finset.mem_range.mpr (by unfold m at *; omega))
    rw [Int.toNat_of_nonneg (by unfold m at *;omega : 0≤ i)] at g
    have b : P n i≤(target n:ℤ) := by omega
    rw [show G8 t (4*i+3)=8*(P n i+1)-4*(t+1) by unfold G8 P t;ring]
    linarith
  have left := mul_le_mul_of_nonneg_left (bd m le_rfl (by omega)) (show 0≤4-d by omega)
  have right := mul_le_mul_of_nonneg_left (bd (m+1) (by omega) le_rfl) p.1
  have e : 4*G8 t h=(4-d)*G8 t (4*m+3)+d*G8 t (4*(m+1)+3)+
      4*(d*(4-d))*(6*t-6-3*h+2*d) := by unfold G8 d; ring
  have j := mul_le_mul (show d*(4-d)≤4 by nlinarith [sq_nonneg (d-2)])
    (show 6*t-6-3*h+2*d≤41*t/10 by unfold t; omega)
    (by unfold t;omega) (by decide)
  have jd : 10*(41*t/10)≤41*t := by omega
  have pt : 0≤t := by unfold t; omega
  change G8 t h≤8*((target n:ℤ)+1)+13*t
  linarith only [e,j,jd,pt,left,right]

def sumSlack (t r l μ ν : ℤ) := (2*t-r-μ)+(2*t-l-ν)
def err (t h d α β : ℤ) := 1000*(d^2+d*(α-β))*(2*t-h+1)
def loss (t h S : ℤ) := 1000*h*(2*t-h+1)*(S-3)

theorem compare_strong {U V : ℤ} {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c)
    (hu₀ : (U+67)*((n:ℤ)+1)≤1000*(μ+ν-2*((n:ℤ)+1)))
    (up : 0≤U)
    (δ₀ : 1000*|μ-ν|≤(V-1480)*((n:ℤ)+1)) (uv : U+V≤2233)
    (vp : 0≤V) (gift : ℤ)
    (g : G8 ((n:ℤ)+1) (r+l)+gift ≤ 8*((target n:ℤ)+1)+13*((n:ℤ)+1)) :
    let t := (n:ℤ)+1
    let h := r+l
    let S := sumSlack t r l μ ν
    let K := penalty t r l e f μ ν
    loss t h S + 2000*(b+c)*(1-defect r l e f) + 2*U*(c-b)*t <
      13000*t - 1000*gift + err t h (r-l) (2*t-r-μ) (2*t-l-ν) + 4000*a*(|e+f|-defect r l e f) ∧
    loss t h S + 2000*(b+c)*(1-defect r l e f) - 2*V*(c-b)*t + 4000*(b+c+2*a)*K <
      13000*t - 1000*gift + err t h (r-l) (2*t-r-μ) (2*t-l-ν) + 4000*a*(|e+f|-defect r l e f) := by
  intro t h S K
  have w := combined_bound ha bc basis sh cov hu₀ up δ₀ uv vp
  have eq : 2*(b+c) = h*(4*t-h-S)+(r-l)^2+(r-l)*((2*t-r-μ)-(2*t-l-ν)) := by
    rw [(weight_id basis).2.1]
    unfold S sumSlack h
    ring
  have expand : 2000*centerBound t a b c r l e f = 1000*G8 t h - loss t h S +
      err t h (r-l) (2*t-r-μ) (2*t-l-ν) + 4000*a*(|e+f|-defect r l e f) - 2000*(b+c)*(1-defect r l e f) := by
    have p := congrArg (fun z : ℤ => 1000*z*(2*t-h+1)) eq
    unfold centerBound G8 loss err
    unfold h at *
    linarith only [p]
  unfold h K t at *
  dsimp only at w
  constructor <;> linarith only [w,g,expand]

theorem compare_terms {U V : ℤ} {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c)
    (hu₀ : (U+67)*((n:ℤ)+1)≤1000*(μ+ν-2*((n:ℤ)+1)))
    (up : 0≤U)
    (δ₀ : 1000*|μ-ν|≤(V-1480)*((n:ℤ)+1)) (uv : U+V≤2233)
    (vp : 0≤V) :
    let t := (n:ℤ)+1
    let h := r+l
    let S := sumSlack t r l μ ν
    let K := penalty t r l e f μ ν
    loss t h S + 2000*(b+c)*(1-defect r l e f) + 2*U*(c-b)*t <
      13000*t + err t h (r-l) (2*t-r-μ) (2*t-l-ν) + 4000*a*(|e+f|-defect r l e f) ∧
    loss t h S + 2000*(b+c)*(1-defect r l e f) - 2*V*(c-b)*t + 4000*(b+c+2*a)*K <
      13000*t + err t h (r-l) (2*t-r-μ) (2*t-l-ν) + 4000*a*(|e+f|-defect r l e f) := by
  have sh₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have g := grid_compare (h:=r+l) ht (by omega) (by omega)
  simpa only [mul_zero,sub_zero] using
    compare_strong ha bc basis sh₀ cov hu₀ up δ₀ uv vp 0 (by simpa using g)

theorem slack_size {t r l e f μ ν : ℤ} (h₁ : r+μ≤2*t-1) (h₂ : l+ν≤2*t-1) :
    let K := penalty t r l e f μ ν
    let S := sumSlack t r l μ ν
    |e+f|+|r-l| ≤ 2*K+1+S ∧ |e+f|+|ν-μ| ≤ 2*K+1+S := by
  intro K S
  let Q := center r l e f
  have q : r+l+|e+f| ≤ 2*Q+1 := by unfold Q center; omega
  have u : Q-r-(2*t-r-μ+1)/2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have v : Q-l-(2*t-l-ν+1)/2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  unfold S sumSlack
  rw [abs_eq_max_neg (a:=r-l),abs_eq_max_neg (a:=ν-μ)]
  omega

theorem loss_min {t h : ℤ} (ht : 60≤t) (lo : 644*t≤1000*h) (hi : 100*h≤106*t) :
    873*t^2 ≤ 1000*h*(2*t-h+1) ∧ 1000*h*(2*t-h+1)≤1018*t^2 := by
  constructor
  · nlinarith [mul_nonneg (show 0≤1000*h-644*t by omega) (show 0≤1356*t-1000*h by omega)]
  · nlinarith [sq_nonneg (t-h)]

def excess (t a r l e f μ ν : ℤ) :=
  13000*t+err t (r+l) (r-l) (2*t-r-μ) (2*t-l-ν)+4000*a*|e+f|

theorem upper_excess {t a r l e f μ ν Z L M C P : ℤ}
    (ha : 0≤a) (pa : 0≤P) (pb : P≤32*Z)
    (sh : shape t r l e f μ ν) (id : 2*a=μ*f+ν*e)
    (j : |e+f|+|ν-μ|≤Z+1) (j₀ : |e+f|+|r-l|≤Z)
    (he : 3000*|e+f|≤L*t) (hd : 3000*|r-l|≤M*t)
    (p : 3380*L+34000≤3000*C) (q : 1373*M+680*L+68650≤3000*C) (q₀ : 1373*M+68650≤2040*C) (hc : 0≤C) :
    100*excess t a r l e f μ ν-4000*a*P ≤ (21700+C*(100*Z-P))*t^2 := by
  obtain ⟨ht,_,_,_,_,_,hu,_,pu,_,u,_,lo,hi,_⟩ := sh
  have ep := abs_nonneg (e+f)
  have dp := abs_nonneg (ν-μ)
  have tp : 0≤t := by omega
  have et := mul_nonneg tp ep
  have dt := mul_nonneg tp dp
  have t₂ := sq_nonneg t
  have y := mul_le_mul_of_nonneg_left u dp
  rw [mul_left_comm,← abs_mul] at y
  have w : 200*a≤169*t*|e+f|+34*t*|ν-μ| := by
    linarith only [id,y,le_abs_self ((ν-μ)*e),
      mul_le_mul_of_nonneg_left (le_abs_self (e+f)) (show 0≤μ by omega),
      mul_le_mul_of_nonneg_right pu ep]
  let R := Z-|e+f|
  have rd : |r-l|≤R := by unfold R;omega
  have rp : 0≤R := (abs_nonneg _).trans rd
  have jp : |ν-μ|≤R+1 := by unfold R;omega
  have z := mul_le_mul_of_nonneg_left jp (abs_nonneg (r-l))
  rw [← abs_mul] at z
  have m₁ := mul_le_mul_of_nonneg_right hd rp
  have m₂ := mul_le_mul_of_nonneg_right (show 60≤t from ht) rp
  have bd : 3000*((r-l)*(ν-μ))≤(M*t+3000)*R := by
    linarith only [z,le_abs_self ((r-l)*(ν-μ)),m₁,rd]
  have m := mul_le_mul bd (show 1000*(2*t-(r+l)+1)≤1373*t by omega) (by omega)
    (mul_nonneg (by have := abs_nonneg (r-l);omega) rp)
  have grid : 13000*t≤217*t^2 := by linarith only [mul_le_mul_of_nonneg_right ht tp,tp,t₂]
  have w₅ := mul_le_mul_of_nonneg_right m₂ tp
  have w₉ := mul_nonneg t₂ rp
  let F := 100*|e+f|-P
  by_cases small : F≤0
  · have za : 0≤Z := by omega
    have g₁ := mul_nonpos_of_nonneg_of_nonpos ha small
    have g₂ := mul_le_mul_of_nonneg_right q₀ w₉
    have g₃ := mul_le_mul_of_nonneg_right (show 68*R≤100*Z-P by unfold R;omega) (mul_nonneg hc t₂)
    unfold F at g₁
    unfold excess err; unfold R at *
    linarith only [grid,g₁,g₂,g₃,m,w₅,w₉]
  have fp : 0≤F := by omega
  have et' := mul_nonneg tp fp
  have hF : 3000*F≤100*L*t := by unfold F; linarith only [he,pa]
  have w₁ := mul_le_mul_of_nonneg_right w fp
  have w₂ := mul_le_mul_of_nonneg_right jp et'
  have w₃ := mul_le_mul_of_nonneg_right hF (mul_nonneg tp rp)
  have w₄ := mul_le_mul_of_nonneg_right he et'
  have w₆ := mul_le_mul_of_nonneg_right ht et'
  have w₇ := mul_le_mul_of_nonneg_right q w₉
  have w₈ := mul_le_mul_of_nonneg_right p (mul_nonneg t₂ fp)
  unfold excess err
  have w₀ := mul_nonneg t₂ fp
  unfold R F at *
  linarith only [grid,m,w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₀]

def forces (t h S K B C P J : ℤ) :=
  100*(loss t h S + 2000*B*(1-S%2) + J*K*t^2) <
    (21700+C*(100*(2*K+S)-P))*t^2

theorem force_numbers {t h S K B : ℤ} (ht : 60≤t) (lo : 644*t≤1000*h) (hi : 100*h≤106*t)
    (hs : 2≤S) (hk : 0≤K) (km : 1000*K≤151*t) (hb : 779*t^2≤1000*B)
    (bb : S≤5 → 1028*t^2≤1000*B)
    (v : forces t h S K B 411 0 488)
    (mid : 1000*S≤205*t → forces t h S K B 411 0 823)
    (med : S≤5 → forces t h S K B 411 0 955)
    (tiny : S≤5 → 2*K+S≤5 → forces t h S K B 294 0 955)
    (five : S=5 → forces t h S K B 411 (100+44*K) 955)
    (three : S=3 → 3≤K → forces t h S K B 411 (100+44*K) 1037)
    (two : S=3 → K=2 → forces t h S K B 411 (100+44*K) 1163)
    (one : S=3 → K=1 → forces t h S K B 294 (100+58*K) 1227) :
    S=3 ∧ K=0 := by
  obtain ⟨l,u⟩ := loss_min ht lo hi
  have p := sq_nonneg t
  have k := mul_nonneg hk p
  have b := mul_nonneg (show 0≤B by omega) (show 0≤1-S%2 by omega)
  unfold forces loss at *
  by_cases a : S=2
  · have f := med (by omega)
    subst S
    have hb := bb (by omega)
    rw [show (2:ℤ)%2=0 by decide] at f
    by_cases z : K=0
    · have j := tiny (by omega) (by omega)
      rw [show (2:ℤ)%2=0 by decide] at j
      subst K; exfalso; linarith only [j,u,p,hb]
    exfalso
    linarith only [f,u,p,hb,mul_le_mul_of_nonneg_right (show 1≤K by omega) p]
  by_cases z : S=3
  · refine ⟨z,?_⟩
    by_contra ne
    subst S
    by_cases a₁ : K=1
    · subst K; linarith only [one rfl rfl,b,p]
    by_cases a₂ : K=2
    · subst K; linarith only [two rfl rfl,b,p]
    have j : 3≤K := by omega
    linarith only [three rfl j,b,p,mul_le_mul_of_nonneg_right j p]
  exfalso
  have g := mul_le_mul_of_nonneg_right l (show 0≤S-3 by omega)
  by_cases a₄ : S=4
  · have f := med (by omega)
    subst S
    rw [show (4:ℤ)%2=0 by decide] at f
    linarith only [f,g,k,p,hb]
  by_cases a₅ : S=5
  · subst S
    by_cases q : K=0
    · subst K; linarith only [tiny (by decide) (by decide),b,g,p]
    linarith only [five rfl,b,g,p,mul_le_mul_of_nonneg_right (show 1≤K by omega) p]
  by_cases r : 1000*S≤205*t
  · have f := mid r
    by_cases h₆ : S=6
    · subst S
      rw [show (6:ℤ)%2=0 by decide] at f
      linarith only [f,g,k,p,hb]
    linarith only [f,g,k,p,b,mul_le_mul_of_nonneg_right (show 7≤S by omega) p]
  have j : 334*K+2836≤462*S := by
    by_cases e : S=13 <;> omega
  linarith only [v,g,p,b,mul_le_mul_of_nonneg_right j p]

set_option maxHeartbeats 1500000 in
theorem force_three {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) :
    let t := (n:ℤ)+1
    sumSlack t r l μ ν=3 ∧ penalty t r l e f μ ν=0 ∧ |e+f|+|r-l|≤3 := by
  intro t
  let K := penalty t r l e f μ ν
  let S := sumSlack t r l μ ν
  obtain ⟨h₁,h₂⟩ := edge_lengths ha bc basis sh cov
  obtain ⟨A,B,_,_⟩ := weight_bounds basis sh
  obtain ⟨_,_,_,p,q⟩ := weight_id basis
  have u : 1≤2*t-r-μ := by unfold t; omega
  have v : 1≤2*t-l-ν := by unfold t; omega
  obtain ⟨j,jδ⟩ := slack_size (e:=e) (f:=f) (t:=t) (r:=r) (l:=l) (μ:=μ) (ν:=ν)
    (by omega) (by omega)
  have sh₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,d,hu,hv,pu,pv,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  have lo : 644*t≤1000*(r+l) := by unfold t; omega
  have hi : 100*(r+l)≤106*t := by unfold t; omega
  have par : defect r l e f = S%2 := by unfold defect S sumSlack; rw [abs_eq_max_neg]; omega
  have js : |e+f|+|r-l|≤2*K+S := by
    unfold defect at par
    change _ ≤ 2*K+1+S at j
    rw [abs_eq_max_neg (a:=r-l)] at j ⊢
    omega
  have hk : 0≤K := le_max_left _ _
  have hs : 2≤S := by unfold S sumSlack;omega
  change |e+f|+|ν-μ|≤2*K+1+S at jδ
  have j₀ : |e+f|+|ν-μ|≤2*K+S+1 := by omega
  have km : 1000*K≤151*t := (qk_range sh₀ (by omega) (by omega)).2.2.2.1
  have bbound : 1080*t^2-620*t*S≤1000*(b+c) := by
    have v₁ := mul_le_mul_of_nonneg_right pr (show 0≤2*t-l-ν by omega)
    have v₂ := mul_le_mul_of_nonneg_right pl (show 0≤2*t-r-μ by omega)
    have v₄ := mul_nonneg (show 0≤1000*(r+l)-644*t by omega) (show 0≤3356*t-1000*(r+l) by omega)
    unfold S sumSlack t at *
    linarith only [v₁,v₂,v₄,sq_nonneg (r-l),(weight_id basis).2.1,sq_nonneg ((n:ℤ)+1)]
  have bb (h : S≤5) : 1028*t^2≤1000*(b+c) := by
    linarith only [bbound,mul_le_mul_of_nonneg_left (show 620*S≤52*t by omega) (show 0≤t by omega)]
  have ep := abs_nonneg (e+f)
  have dp := abs_nonneg (r-l)
  have kp := mul_nonneg hk (sq_nonneg t)
  have ka := mul_nonneg ha hk
  have sa := mul_nonneg ha (show 0≤S%2 by omega)
  have b₃ (h : S=3) : 1049*t^2≤1000*(b+c) := by
    linarith only [bbound,mul_le_mul_of_nonneg_left (show 620*S≤31*t by omega) (show 0≤t by omega)]
  have m₅ (h : S≤5) : 1000*|μ-ν|≤234*t := by
    rw [abs_eq_max_neg] at d ⊢; unfold S sumSlack t at *; omega
  have m₃ (h : S=3) : 1000*|μ-ν|≤201*t := by
    rw [abs_eq_max_neg] at d ⊢; unfold S sumSlack t at *; omega
  have gen (P : ℤ) (pp : 0≤P) (pl : P≤32*(2*K+S)) :=
    upper_excess (L:=354) (M:=552) (C:=411) ha pp pl sh₀ (weight_id basis).1 j₀ js
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  have tiny (P : ℤ) (pp : 0≤P) (pl : P≤32*(2*K+S)) (h : 2*K+S≤5) :=
    upper_excess (L:=250) (M:=250) (C:=294) ha pp pl sh₀ (weight_id basis).1 j₀ js
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  have w : S=3 ∧ K=0 := by
    apply force_numbers ht lo hi hs hk km B bb
    · have comp := compare_terms (U:=350) (V:=1883) ha bc basis sh₀ cov
        (by omega) (by decide) (by omega) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right B hk
      have z := gen 0 (by omega) (by omega)
      unfold forces
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim
      have mid : 952*t^2≤1000*(b+c) := by
        linarith only [bbound,mul_le_mul_of_nonneg_left lim (show 0≤t by omega),sq_nonneg t]
      have comp := compare_terms (U:=483) (V:=1750) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (by omega) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right mid hk
      have z := gen 0 (by omega) (by omega)
      unfold forces
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim
      have comp := compare_terms (U:=519) (V:=1714) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (m₅ lim) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (bb lim) hk
      have z := gen 0 (by omega) (by omega)
      unfold forces
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim sm
      have comp := compare_terms (U:=519) (V:=1714) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (m₅ lim) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (bb lim) hk
      have z := tiny 0 (by omega) (by omega) (by omega)
      unfold forces
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim
      have comp := compare_terms (U:=519) (V:=1714) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (m₅ (by omega)) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (bb (by omega)) hk
      have z := gen (100+44*K) (by omega) (by omega)
      unfold forces
      rw [show S%2=1 by omega] at comp ⊢
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim sm
      have comp := compare_terms (U:=552) (V:=1681) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (m₃ lim) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (b₃ lim) hk
      have z := gen (100+44*K) (by omega) (by omega)
      unfold forces
      rw [show S%2=1 by omega] at comp ⊢
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim sm
      have comp := compare_terms (U:=619) (V:=1614) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (by rw [abs_sub_comm];omega) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (b₃ lim) hk
      have z := gen (100+44*K) (by omega) (by omega)
      unfold forces
      rw [show S%2=1 by omega] at comp ⊢
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
    · intro lim sm
      have comp := compare_terms (U:=653) (V:=1580) ha bc basis sh₀ cov
        (by unfold S sumSlack t at *;omega) (by decide) (by rw [abs_sub_comm];omega) (by decide) (by decide)
      dsimp only at comp
      rw [par] at comp
      have bp := mul_le_mul_of_nonneg_right (b₃ lim) hk
      have z := tiny (100+58*K) (by omega) (by omega) (by omega)
      unfold forces
      rw [show S%2=1 by omega] at comp ⊢
      unfold excess K t at *
      linarith only [comp,bp,kp,ka,sa,z]
  exact ⟨w.1,w.2,by omega⟩

theorem tiny_error {t d α β : ℤ} (h : ℤ) (hh : 8*(2*t-h+1)≤11*t)
    (hu : h≤2*t) (hd : |d|≤3) (ha : 1≤α) (hb : 1≤β) (hs : α+β=3) :
    err t h d α β ≤ 5500*t*|d| := by
  have g : d^2+d*(α-β)≤4*|d| := by
    have p := mul_le_mul_of_nonneg_right hd (abs_nonneg d)
    have r := mul_le_mul_of_nonneg_left (show |α-β|≤1 by rw [abs_eq_max_neg];omega) (abs_nonneg d)
    rw [← abs_mul] at p r
    linarith only [p,r,le_abs_self (d*d),le_abs_self (d*(α-β))]
  unfold err
  linarith only [mul_le_mul_of_nonneg_right g (show 0≤2*t-h+1 by omega),
    mul_le_mul_of_nonneg_right hh (abs_nonneg d)]

theorem tiny_weight {t a e f μ ν : ℤ} (ht : 60≤t)
    (id : 2*a=μ*f+ν*e) (he : 100*|e|≤34*t) (hs : |e+f|≤3)
    (hu : 121*t≤100*μ) (hv : 100*μ≤169*t) (hd : |ν-μ|≤4-|e+f|) :
    200*a≤541*t := by
  have g : μ*(e+f)≤μ*|e+f| := mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
  have k := mul_le_mul hd he (by have := abs_nonneg e; omega) (by omega)
  rw [mul_left_comm,← abs_mul] at k
  linarith only [g,k,id,le_abs_self ((ν-μ)*e),mul_le_mul_of_nonneg_right hv (abs_nonneg (e+f)),
    mul_le_mul_of_nonneg_left hs (show 0≤t by omega)]

theorem gain_four {t h : ℤ} (ht : 60≤t) (small : 100*h≤79*t) :
    G8 t h + 36*t ≤ G8 t (h+4) := by
  unfold G8
  nlinarith [mul_nonneg (show 0≤79*t-100*h by omega) (show 0≤321*t-100*h-534 by omega),
    mul_nonneg (show 0≤t-60 by omega) (show 0≤t by omega)]

set_option maxHeartbeats 600000 in
theorem close_weights {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) : 2*(c-b)+|r-l| * |e+f|<48 ∧ 48≤ r+l := by
  let t := (n:ℤ)+1
  obtain ⟨s,k,sm⟩ := force_three ha bc basis sh cov
  obtain ⟨h₁,h₂⟩ := edge_lengths ha bc basis sh cov
  have sh₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,hu,hv,pu,_,he,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have d : |r-l|≤3 := by have := abs_nonneg (e+f); omega
  have v : |e+f|≤3 := by have := abs_nonneg (r-l); omega
  unfold sumSlack at s
  have u : |ν-μ|≤4-|e+f| := by rw [abs_eq_max_neg (a:=r-l)] at sm; rw [abs_eq_max_neg]; omega
  let gift := if 100*(r+l)≤79*t then 36*t else 0
  have g₀ : G8 t (r+l)+gift ≤ 8*((target n:ℤ)+1)+13*t := by
    unfold gift
    split
    · apply (gain_four ht (by unfold t at *;omega)).trans
      exact grid_compare ht (by omega) (by unfold t at *; omega)
    · rw [add_zero]
      exact grid_compare ht lowH highH
  let U : ℤ := if |e+f|=3 then 736 else 686
  have comp := (compare_strong (U:=U) (V:=2233-U) ha bc basis sh₀ cov
    (by unfold U;split <;> omega) (by unfold U; split <;> omega)
    (by rw [abs_sub_comm]; have := abs_nonneg (e+f); unfold U;split <;> omega)
    (by omega) (by unfold U;split <;> omega) gift g₀).1
  unfold sumSlack at comp
  rw [s] at comp
  unfold loss at comp
  have A := tiny_weight ht (weight_id basis).1 he v hu pu u
  have par : defect r l e f = 1 := by
    obtain ⟨_,_,_,p,q⟩ := weight_id basis
    unfold defect; rw [abs_eq_max_neg]; omega
  rw [par] at comp
  have G := tiny_error (t:=(n:ℤ)+1) (α:=2*t-r-μ) (β:=2*t-l-ν) (r+l)
    (by omega) (by omega) d (by unfold t; omega) (by unfold t; omega) s
  have tp : 0≤t := by unfold t;omega
  have g := mul_le_mul_of_nonneg_right sm tp
  have w : 2*U*(c-b)*t + 1000*gift < (if |e+f|=3 then 34640 else 29500)*t := by
    by_cases z : |e+f|=0
    · rw [if_neg (by omega)] 
      rw [z] at comp
      have dz := mul_le_mul_of_nonneg_right d tp
      unfold t at *
      linarith only [comp,G,dz,ha]
    have B := mul_le_mul_of_nonneg_right A (show 0≤|e+f|-1 by have := abs_nonneg (e+f);omega)
    split
    · rename_i eq
      rw [eq] at B comp g
      unfold t at *
      linarith only [comp,G,B,g]
    · rename_i ne
      have v₂ := mul_le_mul_of_nonneg_right (show |e+f|≤2 by omega) tp
      unfold t at *
      linarith only [comp,G,B,g,v₂,ht]
  have big : ¬100*(r+l)≤79*t := by
    intro small
    rw [show gift=36*t from if_pos small] at w
    have d₀ := mul_nonneg (mul_nonneg (show 0≤2*U by unfold U;split <;> omega)
      (sub_nonneg.mpr bc)) tp
    split at w <;> linarith only [w,d₀,tp]
  rw [show gift=0 from if_neg big] at w
  refine ⟨?_,by unfold t at big;omega⟩
  by_cases z : |e+f|=3
  · rw [if_pos z,show U=736 by unfold U;rw [if_pos z]] at w
    have d₀ : |r-l|=0 := by have := abs_nonneg (r-l);omega
    rw [d₀,zero_mul]
    by_contra! high
    linarith only [w,mul_le_mul_of_nonneg_right high tp,tp]
  rw [if_neg z,show U=686 by unfold U;rw [if_neg z]] at w
  have n : |r-l| * |e+f|≤2 := by
    have y := mul_le_mul_of_nonneg_right (show |r-l|≤3-|e+f| by omega) (abs_nonneg (e+f))
    have j : 4*(|r-l| * |e+f|)≤9 := by linarith only [y,sq_nonneg (2*|e+f|-3)]
    omega
  by_contra! high
  linarith only [w,mul_le_mul_of_nonneg_right (show 23≤ c-b by omega) tp,tp]

theorem equal_errors {r l e f b c : ℤ} (h : 48≤ r+l) (id : c-b=r*f-l*e)
    (bc : b≤ c) (g : 2*(c-b)+|r-l| * |e+f|<48) (sm : |e+f|+|r-l|≤3) : e=f := by
  have n : |r-l| * |e+f|≤2 := by
    have y := mul_le_mul_of_nonneg_right (show |r-l|≤3-|e+f| by omega) (abs_nonneg (e+f))
    have j : 4*(|r-l| * |e+f|)≤9 := by linarith only [y,sq_nonneg (2*|e+f|-3)]
    omega
  rw [← abs_mul,abs_le] at n
  have m := neg_le_abs ((r-l)*(e+f))
  rw [abs_mul] at m
  have p : 2*(c-b)=(r-l)*(e+f)+(r+l)*(f-e) := by rw [id]; ring
  rcases lt_trichotomy e f with q|q|q
  · have z := mul_le_mul_of_nonneg_left (show 1≤f-e by omega) (show 0≤ r+l by omega)
    linarith
  · exact q
  · have z := mul_le_mul_of_nonneg_left (show f-e≤ -1 by omega) (show 0≤ r+l by omega)
    linarith

theorem rigidity {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) :
    e=1 ∧ f=1 ∧ r=l+1 ∧ c=b+1 ∧ a=2*((n:ℤ)+1)-r-1 ∧
    ((r%2=0 ∧ μ=a ∧ ν=a) ∨ (r%2=1 ∧ μ=a-1 ∧ ν=a+1)) := by
  obtain ⟨s,_,sm⟩ := force_three ha bc basis sh cov
  obtain ⟨h₁,h₂⟩ := edge_lengths ha bc basis sh cov
  have close := close_weights ha bc basis sh cov
  obtain ⟨A,_,C,p,q⟩ := weight_id basis
  have B := (weight_bounds basis sh).2.1
  obtain ⟨ht,hr,hl,_,_,_,hu,hv,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have ef := equal_errors close.2 C bc close.1 sm
  subst f
  rw [abs_eq_max_neg,abs_eq_max_neg] at sm
  have e1 : e=1 := by
    by_contra h
    have low : e= -1 ∨ e=0 := by omega
    rcases low with z|z
    · rw [z] at A
      linarith
    rw [z] at A C
    have a0 : a=0 := by linarith
    have cb : c=b := by linarith
    obtain ⟨x,y,w,val,_⟩ := cov 1 (by omega)
    rw [a0,cb,Nat.cast_one] at val
    rw [cb] at B
    have b₂ : 2≤b := by nlinarith
    have eq : (y+w)*b=1 := by linarith
    rcases le_or_gt (y+w) 0 with g|g
    · linarith [mul_nonpos_of_nonpos_of_nonneg g (show 0≤b by omega)]
    · linarith [mul_le_mul_of_nonneg_right (show 1≤y+w by omega) (show 0≤b by omega)]
  subst e
  simp only [mul_one] at A C
  unfold sumSlack at s
  omega

theorem odd_last {n : ℕ} {a b c r l : ℤ}
    (sh : shape (n+1) r l 1 1 (a-1) (a+1)) (bc : c=b+1)
    (basis : aligned a b c r l 1 1 (a-1) (a+1))
    (rl : r=l+1) (ae : a=2*((n:ℤ)+1)-r-1)
    (cov : covered n (target n+1) a b c) : False := by
  let t := (n:ℤ)+1
  let H := t-l
  have shape₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have bad : expensive t r l 1 1 (a-1) (a+1) (-l) H (2-H) := by
    unfold H t
    refine ⟨costNH ?_,costPU ?_,costNV ?_,costNV ?_,costNU ?_,costPV ?_,costNH ?_⟩ <;> omega
  have miss := missing (x:=-l) (H:=H) (D:=2-H) basis shape₀ cov (by omega)
    (Or.inr (by unfold H t; rw [abs_eq_max_neg]; omega))
    (by unfold H t; simp only [abs_eq_max_neg]; omega) (by omega) bad
  have pos : 0≤2*a*(-l)+(b+c)*H-(c-b)*(2-H) := by
    rw [(weight_id basis).2.1,show c-b=1 by omega]
    have p : 0≤a := by omega
    have q : 3≤H := by unfold H t; omega
    have v : 0≤l := by omega
    rw [show r*(a+1)+l*(a-1)=(r+l)*a+1 by rw [rl]; ring]
    have g := mul_le_mul_of_nonneg_left q (mul_nonneg (show 0≤ r+l by omega) p)
    nlinarith [mul_nonneg (show 0≤ r by omega) p]
  rw [abs_of_nonneg pos] at miss
  have cmp := grid_compare (h:=r+l) ht (by omega) (by omega)
  have eq : 4*(2*a*(-l)+(b+c)*H-(c-b)*(2-H)) =
      G8 t (r+l) - 8*l*a + 8*H-8 := by
    rw [(weight_id basis).2.1,show c-b=1 by omega,ae,rl]
    unfold G8 H t
    ring
  have z := mul_le_mul (show 6≤l by omega) (show t≤a by unfold t; omega)
    (by unfold t; omega) (by omega)
  push_cast at miss
  have ht' : H≤t := by unfold H; omega
  unfold t at *
  linarith only [miss,cmp,eq,z,ht',ht]

theorem decrease {t h : ℤ} (ht : 60≤t) (hl : t+2≤h) (hu : 100*h≤106*t) :
    G8 t h + 32*t ≤ G8 t (h-4) := by
  unfold G8
  nlinarith [mul_nonneg (show 0≤h-t by omega) (show 0≤3*t-h by omega),
    mul_nonneg (show 0≤t-60 by omega) (show 0≤t by omega)]

theorem local_exclusion {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν) :
    ¬covered n (target n+1) a b c := by
  intro cov
  obtain ⟨rfl,rfl,rl,cb,ae,cases⟩ := rigidity ha bc basis sh cov
  rcases cases with ⟨even,hμ,hν⟩|⟨_,hμ,hν⟩ <;> subst μ ν
  · have B := (weight_id basis).2.1
    have sh₀ := sh
    obtain ⟨ht,hr,hl,pr,_,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
    let m := r/2-1
    have eq : r=2*m+2 := by unfold m; omega
    have q : a=2*((n:ℤ)-m)-1 := by omega
    have small : r+l≤(n:ℤ)+1+1 := by
      by_contra! h
      have comp := (combined_bound (U:=350) (V:=1750) ha bc basis sh₀ cov
        (by omega) (by decide) (by omega) (by decide) (by decide)).1
      have dec := decrease (h:=r+l) ht (by omega) highH
      have gr := grid_compare (h:=r+l-4) ht (by omega) (by omega)
      have id : 2*centerBound ((n:ℤ)+1) a b c r l 1 1=G8 ((n:ℤ)+1) (r+l)+4*a := by
        have par : defect r l 1 1=1 := by unfold defect; rw [abs_eq_max_neg]; omega
        unfold centerBound G8
        rw [B,par,abs_of_pos (by decide : (0:ℤ)<1+1),ae,rl]
        ring
      have g := mul_nonneg (sub_nonneg.mpr bc) (show 0≤(n:ℤ)+1 by omega)
      linarith only [id,dec,gr,comp,g,ht,show a≤2*((n:ℤ)+1) by omega]
    have fam : family n a b c := by
      refine ⟨m,r,l,by omega,by omega,by omega,by omega,by omega,q,?_,?_⟩ <;>
        rw [q] at B <;> linarith
    have g := family_upper (by omega) fam cov
    omega
  · exact odd_last sh cb basis rl ae cov

theorem only_two {n T : ℕ} {a b : ℤ} (big : 2*n*(n+1)+1 ≤ T)
    (cov : ∀ q : ℕ, q≤T → ∃ i j : ℤ, i*a+j*b=q ∧ |i|+|j|≤(n:ℤ)) : False := by
  let v : ℤ := ↑(2*n*(n+1)+1:ℕ)
  have bd := pair_abs_bound (i:=a) (j:=b) (k:=v+1) big (by
    intro q h
    obtain ⟨i,j,e,t⟩ := cov q h
    exact ⟨i,j,0,by simpa using e,by simpa using t⟩)
  have u := abs_nonneg b
  have w := le_abs_self (v+1)
  unfold v at *
  omega

theorem distinct_weights {n T : ℕ} {a b c : ℤ}
    (big : 2*n*(n+1)+1 ≤ T) (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (cov : covered n T a b c) : 0<a ∧ a<b ∧ b< c ∧ (T:ℤ)≤n*c := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    apply only_two (a:=b) (b:=c) big
    intro q v
    obtain ⟨i,j,k,g,u⟩ := cov q v
    rw [show a=0 by omega,mul_zero,zero_add] at g
    exact ⟨j,k,g,by have := abs_nonneg i; omega⟩
  · by_contra! h
    apply only_two (a:=b) (b:=c) big
    intro q v
    obtain ⟨i,j,k,g,u⟩ := cov q v
    rw [show a=b by omega] at g
    exact ⟨i+j,k,by linarith,by linarith [abs_add_le i j]⟩
  · by_contra! h
    apply only_two (a:=a) (b:=b) big
    intro q v
    obtain ⟨i,j,k,g,u⟩ := cov q v
    rw [show c=b by omega] at g
    exact ⟨i,j+k,by linarith,by linarith [abs_add_le j k]⟩
  · obtain ⟨i,j,k,g,u⟩ := cov T le_rfl
    linarith only [g,mul_le_mul_of_nonneg_right u (show 0≤ c by omega),
      mul_le_mul (le_abs_self i) (ab.trans bc) ha (abs_nonneg i),
      mul_le_mul (le_abs_self j) bc (ha.trans ab) (abs_nonneg j),
      mul_le_mul_of_nonneg_right (le_abs_self k) (show 0≤ c by omega)]

def remaining (n : ℕ) (x y z : ℤ) : Prop :=
  let T := target n+1
  0<x ∧ x<y ∧ y<z ∧ y+z≤((2*n*(n+1)+1:ℕ):ℤ) ∧ (T:ℤ)≤n*z ∧
    ¬family n x y z ∧ (∀ r l e f μ ν : ℤ, aligned x y z r l e f μ ν →
      ¬shape (n+1) r l e f μ ν) ∧ geometric n T x y z ∧
    (∃ E W, admissible n T x y z E W) ∧ shortened n x y z 1 ∧ shell_ok n T x y z

theorem remaining_iff (n : ℕ) (hn : 5<n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
      ¬∃ x y z : ℤ, remaining n x y z := by
  rw [integer_reduction n hn]
  dsimp only
  constructor
  · rintro forbid ⟨x,y,z,hx,xy,yz,b,_,_,_,_,⟨E,W,h⟩,one,ok⟩
    exact forbid x y z hx.le xy.le yz.le (by omega) b E W h one ok
  · intro clearAll x y z hx xy yz hz b E W adm one ok
    let T := target n+1
    have big : 2*n*(n+1)+1≤T := by
      have g := base_target hn
      have u : ((2*n*(n+1):ℕ):ℤ)≤(target n:ℤ) := by push_cast; exact g
      unfold T
      omega
    have cov : covered n T x y z := shell_suffices
      (by rw [abs_of_nonneg hx]; omega) (by rw [abs_of_nonneg (hx.trans xy)]; omega)
      (by rw [abs_of_pos hz]; omega) ok one
    obtain ⟨p,q,s,g⟩ := distinct_weights big hx xy yz cov
    apply clearAll
    refine ⟨x,y,z,p,q,s,b,g,?_,?_,?_,⟨E,W,adm⟩,one,ok⟩
    · exact fun fam => family_excluded hn fam one ok
    · exact fun _ _ _ _ _ _ basis sh => local_exclusion hx yz basis sh cov
    · apply geometry_of_paired hz
      exact grid_of_coverage hx (hx.trans xy) yz hz (by omega : 1≤T) (xy.trans yz) (by omega) cov

namespace Polar
abbrev Label := Z3 × Z3 × Z3 × Z3

inductive Axis where
  | A
  | B
  | C

open Axis

def dir (low : Bool) : Axis → Z3
  | A => (0,6,6)
  | B => (3,3,6)
  | C => if low then (4,4,4) else (0,0,12)

def tip (x : Label) : Axis → Z3
  | A => x.2.1
  | B => x.2.2.1
  | C => x.2.2.2

def detZ (p u v : Z3) : ℤ :=
  p.1*(u.2.1*v.2.2-u.2.2*v.2.1)+p.2.1*(u.2.2*v.1-u.1*v.2.2)+p.2.2*(u.1*v.2.1-u.2.1*v.1)

def column (low : Bool) (u v : Label) (i j k : Axis) : Z3 :=
  let p := dir low i
  (detZ p u.1 v.1, detZ p u.1 (tip v k) + detZ p (tip u j) v.1, detZ p (tip u j) (tip v k))

def sym (f : Axis → Axis → Axis → Z3) (i j k : Axis) : Z3 :=
  f i j k + f i k j + f j i k + f j k i + f k i j + f k j i

def under (x : Z3) (a b c : ℕ) : Bool :=
  decide (x.1.natAbs ≤ 288*a) && decide (x.2.1.natAbs ≤ 288*b) && decide (x.2.2.natAbs ≤ 288*c)

def code (x : Label) : V := (x.1.1, x.2.1.2.1-x.2.1.2.2)
def tagged (x y z : V) : Bool :=
  x.1 == -12 && y.1 == 0 && z.1 == 12 && x.2 == z.2 && x.2 == -y.2

def good (x y z : V) : Bool :=
  tagged x y z || tagged y z x || tagged z x y || tagged x z y || tagged z y x || tagged y x z

def core (win : Bool) (x : Z3) : Bool :=
  if win then under x 36 72 0 else under x 0 72 0 || under x 36 36 0

def other (low : Bool) (f : Axis → Axis → Axis → Z3) : Bool :=
  under (f A A B) 36 60 6 && under (f A B B) 36 51 9 && under (f B B B) 36 45 9 &&
  if low then
    (under (f A A C) 32 56 8 || under (f A A C) 36 36 12) &&
    (under (f A B C) 32 48 11 || under (f A B C) 36 36 12) &&
    (under (f A C C) 28 44 12 || under (f A C C) 36 36 12) &&
    under (f B B C) 36 43 11 &&
    (under (f B C C) 28 40 12 || under (f B C C) 36 36 12) &&
    under (f C C C) 36 36 12
  else
    under (f A A C) 48 48 0 && under (f A B C) 48 39 3 && under (f A C C) 60 24 0 &&
    under (f B B C) 48 33 3 && under (f B C C) 60 18 0 && under (f C C C) 72 0 0

def extra (win : Bool) (f : Axis → Axis → Axis → Z3) : Bool :=
  win || ((under (f A A B) 36 36 8 || under (f A A B) 0 54 6) &&
    (under (f A A C) 48 24 0 || under (f A A C) 36 36 8 || under (f A A C) 0 48 8))

def testTriple (low : Bool) (x y z : Label) : Bool :=
  let f := sym (column low (x-y) (z-y))
  core (good (code x) (code y) (code z)) (f A A A) && (other low f && extra (good (code x) (code y) (code z)) f)

def labels (low : Bool) : List Label :=
  if low then [
    ((-12,0,0),(0,-6,6),(-3,-3,6),(-4,0,4)),
    ((-12,0,0),(0,6,-6),(-3,3,0),(-4,4,0)),
    ((0,-12,0),(0,-6,6),(-3,-3,6),(0,-4,4)),
    ((0,-12,0),(0,-6,6),(3,-3,0),(4,-4,0)),
    ((0,0,-12),(0,6,-6),(3,3,-6),(0,4,-4)),
    ((0,0,-12),(0,6,-6),(3,3,-6),(4,0,-4)),
    ((0,0,12),(0,-6,6),(-3,-3,6),(-4,0,4)),
    ((0,0,12),(0,-6,6),(-3,-3,6),(0,-4,4)),
    ((0,12,0),(0,6,-6),(-3,3,0),(-4,4,0)),
    ((0,12,0),(0,6,-6),(3,3,-6),(0,4,-4)),
    ((12,0,0),(0,-6,6),(3,-3,0),(4,-4,0)),
    ((12,0,0),(0,6,-6),(3,3,-6),(4,0,-4))
  ] else [
    ((-12,0,0),(0,-6,6),(-3,-3,6),(0,0,0)),
    ((-12,0,0),(0,6,-6),(-3,3,0),(0,0,0)),
    ((0,-12,0),(0,-6,6),(-3,-3,6),(0,0,0)),
    ((0,-12,0),(0,-6,6),(3,-3,0),(0,0,0)),
    ((0,0,-12),(0,6,-6),(3,3,-6),(0,0,0)),
    ((0,0,12),(0,-6,6),(-3,-3,6),(0,0,0)),
    ((0,12,0),(0,6,-6),(-3,3,0),(0,0,0)),
    ((0,12,0),(0,6,-6),(3,3,-6),(0,0,0)),
    ((12,0,0),(0,-6,6),(3,-3,0),(0,0,0)),
    ((12,0,0),(0,6,-6),(3,3,-6),(0,0,0))
  ]

def bounds (low : Bool) : Bool :=
  (labels low).all fun x => (labels low).all fun y => (labels low).all (testTriple low x y)

def rowFor (low : Bool) (x : Label) :=
  (labels low).all fun y => (labels low).all (testTriple low x y)

set_option maxHeartbeats 2000000 in
theorem high_row_0 : rowFor false (labels false)[0]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_1 : rowFor false (labels false)[1]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_2 : rowFor false (labels false)[2]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_3 : rowFor false (labels false)[3]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_4 : rowFor false (labels false)[4]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_5 : rowFor false (labels false)[5]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_6 : rowFor false (labels false)[6]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_7 : rowFor false (labels false)[7]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_8 : rowFor false (labels false)[8]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_row_9 : rowFor false (labels false)[9]! = true := by decide +kernel

theorem high_check : bounds false = true := by
  change (labels false).all (rowFor false)=true
  rw [List.all_eq_true]
  intro i hi
  simp only [labels,if_false,Bool.false_eq_true,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_row_0
  · exact high_row_1
  · exact high_row_2
  · exact high_row_3
  · exact high_row_4
  · exact high_row_5
  · exact high_row_6
  · exact high_row_7
  · exact high_row_8
  · exact high_row_9

set_option maxHeartbeats 2000000 in
theorem low_row_0 : rowFor true (labels true)[0]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_1 : rowFor true (labels true)[1]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_2 : rowFor true (labels true)[2]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_3 : rowFor true (labels true)[3]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_4 : rowFor true (labels true)[4]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_5 : rowFor true (labels true)[5]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_6 : rowFor true (labels true)[6]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_7 : rowFor true (labels true)[7]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_8 : rowFor true (labels true)[8]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_9 : rowFor true (labels true)[9]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_10 : rowFor true (labels true)[10]! = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem low_row_11 : rowFor true (labels true)[11]! = true := by decide +kernel

theorem low_check : bounds true = true := by
  change (labels true).all (rowFor true)=true
  rw [List.all_eq_true]
  intro i hi
  simp only [labels,if_true,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low_row_0
  · exact low_row_1
  · exact low_row_2
  · exact low_row_3
  · exact low_row_4
  · exact low_row_5
  · exact low_row_6
  · exact low_row_7
  · exact low_row_8
  · exact low_row_9
  · exact low_row_10
  · exact low_row_11

theorem all_checked (b : Bool) {x y z : Label} (hx : x∈labels b)
    (hy : y∈labels b) (hz : z∈labels b) : testTriple b x y z = true := by
  have g : bounds b = true := by cases b; exact high_check; exact low_check
  simp only [bounds,List.all_eq_true] at g
  exact g x hx y hy z hz

def cubic (a b c s : ℝ) := s*(a*(1-s)^2+b*s*(1-s)+c*s^2)

theorem cubic_certificate (a b c k p L s : ℝ) (hs : 0≤ s) (hu : s≤1)
    (pos : 0<L) (left : L≤2*a-b-2*p*(a-b+c)) (right : L≤2*a-b-(2*p+1)*(a-b+c))
    (disc : (a+2*p*(b-2*a)+3*p^2*(a-b+c))^2 ≤ 4*L*(k-cubic a b c p)) :
    cubic a b c s ≤ k := by
  let d := a+2*p*(b-2*a)+3*p^2*(a-b+c)
  have h : L≤2*a-b-(2*p+s)*(a-b+c) := by
    linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left right hs]
  have q : d*(s-p)-L*(s-p)^2 ≤ k-cubic a b c p := by
    apply le_of_mul_le_mul_left _ pos
    change d^2≤_ at disc
    linarith only [disc,sq_nonneg (2*L*(s-p)-d)]
  have f := mul_le_mul_of_nonneg_right h (sq_nonneg (s-p))
  unfold d cubic at *
  linarith only [q,f]

theorem special_cap {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    s-s^3 ≤ 384901/1000000 := by
  have h := cubic_certificate 1 2 0 (384901/1000000) (57735/100000) 1 s hs hu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
  unfold cubic at h
  linarith

theorem cap_0_72_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 0 72 0 s ≤ 36*(2970/10000) := by
  apply cubic_certificate _ _ _ _ (667/1000) 24 _ hs hu <;> norm_num [cubic]

theorem cap_36_36_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 36 36 0 s ≤ 36*(2970/10000) := by
  apply cubic_certificate _ _ _ _ (500/1000) 36 _ hs hu <;> norm_num [cubic]

theorem cap_36_60_6 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 36 60 6 s ≤ 36*(3730/10000) := by
  apply cubic_certificate _ _ _ _ (624/1000) 34 _ hs hu <;> norm_num [cubic]

theorem cap_36_51_9 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 36 51 9 s ≤ 36*(3620/10000) := by
  apply cubic_certificate _ _ _ _ (667/1000) 29 _ hs hu <;> norm_num [cubic]

theorem cap_36_45_9 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 36 45 9 s ≤ 36*(3500/10000) := by
  apply cubic_certificate _ _ _ _ (667/1000) 27 _ hs hu <;> norm_num [cubic]

theorem cap_32_56_8 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 32 56 8 s ≤ 36*(3625/10000) := by
  apply cubic_certificate _ _ _ _ (667/1000) 29 _ hs hu <;> norm_num [cubic]

theorem cap_36_36_12 {s : ℝ} (_hs : 0≤ s) (hu : s≤1) :
    cubic 36 36 12 s ≤ 36*(3390/10000) := by
  unfold cubic
  linarith only [pow_nonneg (sub_nonneg.mpr hu) 3]

theorem cap_32_48_11 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 32 48 11 s ≤ 36*(3585/10000) := by
  apply cubic_certificate _ _ _ _ (742/1000) 23 _ hs hu <;> norm_num [cubic]

theorem cap_28_44_12 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 28 44 12 s ≤ 36*(3548/10000) := by
  apply cubic_certificate _ _ _ _ (826/1000) 18 _ hs hu <;> norm_num [cubic]

theorem cap_36_43_11 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 36 43 11 s ≤ 36*(3470/10000) := by
  apply cubic_certificate _ _ _ _ (731/1000) 19 _ hs hu <;> norm_num [cubic]

theorem cap_28_40_12 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 28 40 12 s ≤ 36*(3435/10000) := by
  apply cubic_certificate _ _ _ _ (875/1000) 16 _ hs hu <;> norm_num [cubic]

theorem cap_48_48_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 48 48 0 s ≤ 36*(3625/10000) := by
  apply cubic_certificate _ _ _ _ (500/1000) 48 _ hs hu <;> norm_num [cubic]

theorem cap_48_39_3 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 48 39 3 s ≤ 36*(3585/10000) := by
  apply cubic_certificate _ _ _ _ (500/1000) 33 _ hs hu <;> norm_num [cubic]

theorem cap_60_24_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 60 24 0 s ≤ 36*(3548/10000) := by
  apply cubic_certificate _ _ _ _ (405/1000) 30 _ hs hu <;> norm_num [cubic]

theorem cap_48_33_3 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 48 33 3 s ≤ 36*(3470/10000) := by
  apply cubic_certificate _ _ _ _ (479/1000) 27 _ hs hu <;> norm_num [cubic]

theorem cap_60_18_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 60 18 0 s ≤ 36*(3435/10000) := by
  apply cubic_certificate _ _ _ _ (386/1000) 27 _ hs hu <;> norm_num [cubic]

theorem cap_72_0_0 {s : ℝ} (hs : 0≤ s) (hu : s≤1) :
    cubic 72 0 0 s ≤ 36*(3390/10000) := by
  apply cubic_certificate _ _ _ _ (333/1000) 24 _ hs hu <;> norm_num [cubic]

def val (s : ℝ) (z : Z3) : ℝ := cubic z.1 z.2.1 z.2.2 s

theorem eval_bound {x : Z3} {a b c : ℕ} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : under x a b c = true) : val s x ≤ 288*cubic a b c s := by
  simp only [under,Bool.and_eq_true,decide_eq_true_eq] at g
  have h (y : ℤ) (i : ℕ) (e : y.natAbs ≤ 288*i) : (y:ℝ)≤288*i := by
    have e' : y≤288*(i:ℤ) := by omega
    exact_mod_cast e'
  unfold val cubic
  apply le_trans (b:=(s*(288*a*(1-s)^2+288*b*s*(1-s)+288*c*s^2):ℝ))
  · apply mul_le_mul_of_nonneg_left _ hs
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (h _ _ g.1.1) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h _ _ g.1.2) hs)
        (sub_nonneg.mpr hu))) (mul_le_mul_of_nonneg_right (h _ _ g.2) (sq_nonneg _))
  · exact le_of_eq (by ring)

theorem core_bound {x : Z3} {good : Bool} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : core good x = true) :
    val s x ≤ 10368*(if good then s-s^3 else 297/1000) := by
  unfold core at g
  split at g <;> rename_i hg
  · rw [if_pos hg]
    have p := eval_bound hs hu g
    norm_num [cubic] at p
    linarith
  rw [if_neg hg]
  rcases Bool.or_eq_true_iff.mp g with p|p
  · have q := eval_bound hs hu p
    norm_num at q
    linarith only [q,cap_0_72_0 hs hu]
  · have q := eval_bound hs hu p
    norm_num at q
    linarith only [q,cap_36_36_0 hs hu]

open Axis

def Rates (s : ℝ) (f : Axis → Axis → Axis → Z3) : Prop :=
  30000*val s (f A A B) ≤ 10368*11207 ∧
  30000*val s (f A B B) ≤ 10368*10867 ∧
  30000*val s (f B B B) ≤ 10368*10527 ∧
  30000*val s (f A A C) ≤ 10368*11097 ∧
  30000*val s (f A B C) ≤ 10368*10757 ∧
  30000*val s (f A C C) ≤ 10368*10647 ∧
  30000*val s (f B B C) ≤ 10368*10417 ∧
  30000*val s (f B C C) ≤ 10368*10307 ∧
  30000*val s (f C C C) ≤ 10368*10197
theorem rates {f : Axis → Axis → Axis → Z3} {low : Bool} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : other low f = true) : Rates s f := by
  cases low
  · simp only [other,Bool.false_eq_true,if_false,Bool.and_eq_true] at g
    obtain ⟨⟨⟨a,b⟩,c⟩,⟨⟨⟨⟨⟨d,e⟩,f₀⟩,g₀⟩,h⟩,i⟩⟩ := g
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have q := eval_bound hs hu a
      norm_num at q
      linarith only [q,cap_36_60_6 hs hu]
    · have q := eval_bound hs hu b
      norm_num at q
      linarith only [q,cap_36_51_9 hs hu]
    · have q := eval_bound hs hu c
      norm_num at q
      linarith only [q,cap_36_45_9 hs hu]
    · have q := eval_bound hs hu d
      norm_num at q
      linarith only [q,cap_48_48_0 hs hu]
    · have q := eval_bound hs hu e
      norm_num at q
      linarith only [q,cap_48_39_3 hs hu]
    · have q := eval_bound hs hu f₀
      norm_num at q
      linarith only [q,cap_60_24_0 hs hu]
    · have q := eval_bound hs hu g₀
      norm_num at q
      linarith only [q,cap_48_33_3 hs hu]
    · have q := eval_bound hs hu h
      norm_num at q
      linarith only [q,cap_60_18_0 hs hu]
    · have q := eval_bound hs hu i
      norm_num at q
      linarith only [q,cap_72_0_0 hs hu]
  · simp only [other,if_true,Bool.and_eq_true,Bool.or_eq_true] at g
    obtain ⟨⟨⟨a,b⟩,c⟩,⟨⟨⟨⟨⟨d,e⟩,f₀⟩,g₀⟩,h⟩,i⟩⟩ := g
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have q := eval_bound hs hu a
      norm_num at q
      linarith only [q,cap_36_60_6 hs hu]
    · have q := eval_bound hs hu b
      norm_num at q
      linarith only [q,cap_36_51_9 hs hu]
    · have q := eval_bound hs hu c
      norm_num at q
      linarith only [q,cap_36_45_9 hs hu]
    · rcases d with p|p
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_32_56_8 hs hu]
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_36_36_12 hs hu]
    · rcases e with p|p
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_32_48_11 hs hu]
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_36_36_12 hs hu]
    · rcases f₀ with p|p
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_28_44_12 hs hu]
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_36_36_12 hs hu]
    · have q := eval_bound hs hu g₀
      norm_num at q
      linarith only [q,cap_36_43_11 hs hu]
    · rcases h with p|p
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_28_40_12 hs hu]
      · have q := eval_bound hs hu p
        norm_num at q
        linarith only [q,cap_36_36_12 hs hu]
    · have q := eval_bound hs hu i
      norm_num at q
      linarith only [q,cap_36_36_12 hs hu]

open Axis

def detR (p u v : R3) : ℝ :=
  p.1*(u.2.1*v.2.2-u.2.2*v.2.1)+p.2.1*(u.2.2*v.1-u.1*v.2.2)+p.2.2*(u.1*v.2.1-u.2.1*v.1)
def real3 (x : Z3) : R3 := ((x.1:ℝ),(x.2.1:ℝ),(x.2.2:ℝ))
def mix (x y z : ℝ) (f : Axis → R3) := x • f A + y • f B + z • f C
def direction (low : Bool) (s : ℝ) (i : Axis) := s • real3 (dir low i)
def node (u : Label) (s : ℝ) (i : Axis) := (1-s) • real3 u.1 + s • real3 (tip u i)

theorem det_cast (p u v : Z3) : (detZ p u v : ℝ) = detR (real3 p) (real3 u) (real3 v) := by
  simp only [detZ,detR,real3]
  push_cast
  rfl

theorem val_add (s : ℝ) (x y : Z3) : val s (x+y) = val s x + val s y := by
  simp only [val,cubic,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem col_eval (low : Bool) (s : ℝ) (u v : Label) (i j k : Axis) :
    val s (column low u v i j k) =
      detR (direction low s i) (node u s j) (node v s k) := by
  simp only [val,column,cubic,Int.cast_add,det_cast,direction,node,detR,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

def blend (x y z : ℝ) (f : Axis → Axis → Axis → ℝ) :=
  x^3*f A A A + 3*x^2*y*f A A B + 3*x^2*z*f A A C +
    3*y^2*x*f A B B + 6*x*y*z*f A B C + 3*z^2*x*f A C C +
    y^3*f B B B + 3*y^2*z*f B B C + 3*z^2*y*f B C C + z^3*f C C C

def scalarMix (x y z : ℝ) (f : Axis → ℝ) := x*f A + y*f B + z*f C

theorem det_mix1 (x y z : ℝ) (p : Axis → R3) (u v : R3) :
    detR (mix x y z p) u v = scalarMix x y z (fun i => detR (p i) u v) := by
  simp only [detR,mix,scalarMix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem det_mix2 (x y z : ℝ) (p : R3) (u : Axis → R3) (v : R3) :
    detR p (mix x y z u) v = scalarMix x y z (fun i => detR p (u i) v) := by
  simp only [detR,mix,scalarMix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem det_mix3 (x y z : ℝ) (p u : R3) (v : Axis → R3) :
    detR p u (mix x y z v) = scalarMix x y z (fun i => detR p u (v i)) := by
  simp only [detR,mix,scalarMix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem expansion (low : Bool) (s x y z : ℝ) (u v : Label) :
    blend x y z (fun i j k => val s (sym (column low u v) i j k)) =
      6 * detR (mix x y z (direction low s)) (mix x y z (node u s)) (mix x y z (node v s)) := by
  rw [det_mix1]
  simp only [det_mix2,det_mix3,scalarMix,blend,sym,val_add,col_eval]
  ring

def tax (s : ℝ) := 384901-1000000*(s-s^3)
def penalty3 (s : ℝ) (win : Bool) : ℝ := if win then 0 else 87000-tax s

theorem mix_36_36_8 {x : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : under x 36 36 8 = true) : 1000*val s x ≤ 10368*289 := by
  have t : cubic 36 36 8 s ≤ 36*(289/1000) := by
    apply cubic_certificate _ _ _ _ (634/1000) 15 _ hs hu <;> norm_num [cubic]
  have q := eval_bound hs hu g
  norm_num at q
  linarith only [q,t]

theorem mix_0_54_6 {x : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : under x 0 54 6 = true) : 1000*val s x ≤ 10368*289 := by
  have t : cubic 0 54 6 s ≤ 36*(289/1000) := by
    apply cubic_certificate _ _ _ _ (750/1000) 15 _ hs hu <;> norm_num [cubic]
  have q := eval_bound hs hu g
  norm_num at q
  linarith only [q,t]

theorem mix_0_48_8 {x : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : under x 0 48 8 = true) : 1000*val s x ≤ 10368*289 := by
  have t : cubic 0 48 8 s ≤ 36*(289/1000) := by
    apply cubic_certificate _ _ _ _ (800/1000) 15 _ hs hu <;> norm_num [cubic]
  have q := eval_bound hs hu g
  norm_num at q
  linarith only [q,t]

theorem mix_48_24_0 {x : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (g : under x 48 24 0 = true) : 1000*val s x ≤ 10368*289 := by
  have t : cubic 48 24 0 s ≤ 36*(289/1000) := by
    apply cubic_certificate _ _ _ _ (423/1000) 15 _ hs hu <;> norm_num [cubic]
  have q := eval_bound hs hu g
  norm_num at q
  linarith only [q,t]

def fee (win : Bool) : ℝ := if win then 0 else 240000

theorem surcharge {s : ℝ} {f : Axis → Axis → Axis → Z3} {win : Bool}
    (hs : 0≤ s) (hu : s≤1) (r : Rates s f) (e : extra win f = true) :
    3000000*val s (f A A B) ≤ 10368*(3*384901-34000-fee win) ∧
    3000000*val s (f A A C) ≤ 10368*(3*384901-45000-fee win) := by
  cases win
  · simp only [extra,Bool.or_eq_true,Bool.and_eq_true,Bool.false_eq_true,false_or] at e
    unfold fee
    norm_num
    constructor
    · rcases e.1 with p|p
      · linarith only [mix_36_36_8 hs hu p]
      · linarith only [mix_0_54_6 hs hu p]
    · rcases e.2 with (p|p)|p
      · linarith only [mix_48_24_0 hs hu p]
      · linarith only [mix_36_36_8 hs hu p]
      · linarith only [mix_0_48_8 hs hu p]
  · unfold fee
    norm_num
    constructor <;> linarith only [r.1,r.2.2.2.1]

theorem combine {s x y z : ℝ} {f : Axis → Axis → Axis → Z3} {win : Bool}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (hh : core win (f A A A) = true) (r : Rates s f) (ex : extra win f = true) :
    let D := blend x y z (fun i j k => val s (f i j k))
    D ≤ 10368*max (s-s^3) (3736/10000) ∧
    1000000*D ≤ 10368*(384901-34000*y-45000*z-tax s*x^3-penalty3 s win*x^3-fee win*x*x*(y+z)) := by
  let M := max (s-s^3) (3736/10000)
  have large : 3736/10000≤M := le_max_right _ _
  have cc := core_bound hs hu hh
  have c₀ : val s (f A A A) ≤ 10368*M := by
    split at cc
    · linarith only [cc,show s-s^3≤M from le_max_left _ _]
    · linarith only [cc,large]
  have d₀ : 1000000*val s (f A A A) ≤ 10368*(384901-tax s-penalty3 s win) := by
    unfold penalty3
    split at cc <;> rename_i h
    · rw [if_pos h]
      unfold tax; linarith only [cc]
    · rw [if_neg h]
      linarith only [cc]
  obtain ⟨ab,ac⟩ := surcharge hs hu r ex
  obtain ⟨a,b,c,d,e,f₀,g,h,i⟩ := r
  have x₃ := pow_nonneg hx 3
  have m₀ := mul_le_mul_of_nonneg_left c₀ x₃
  have n₀ := mul_le_mul_of_nonneg_left d₀ x₃
  have m1 := mul_le_mul_of_nonneg_left (show val s (f A A B) ≤ 10368*M by
    linarith only [a,large]) (mul_nonneg (mul_nonneg hx hx) hy)
  have n1 := mul_le_mul_of_nonneg_left ab (mul_nonneg (mul_nonneg hx hx) hy)
  have m2 := mul_le_mul_of_nonneg_left (show val s (f A B B) ≤ 10368*M by
    linarith only [b,large]) (mul_nonneg (mul_nonneg hx hy) hy)
  have n2 := mul_le_mul_of_nonneg_left (show 3000000*val s (f A B B) ≤
      10368*(3*384901-2*34000-0*45000) by linarith only [b]) (mul_nonneg (mul_nonneg hx hy) hy)
  have m3 := mul_le_mul_of_nonneg_left (show val s (f B B B) ≤ 10368*M by
    linarith only [c,large]) (mul_nonneg (mul_nonneg hy hy) hy)
  have n3 := mul_le_mul_of_nonneg_left (show 3000000*val s (f B B B) ≤
      10368*(3*384901-3*34000-0*45000) by linarith only [c]) (mul_nonneg (mul_nonneg hy hy) hy)
  have m4 := mul_le_mul_of_nonneg_left (show val s (f A A C) ≤ 10368*M by
    linarith only [d,large]) (mul_nonneg (mul_nonneg hx hx) hz)
  have n4 := mul_le_mul_of_nonneg_left ac (mul_nonneg (mul_nonneg hx hx) hz)
  have m5 := mul_le_mul_of_nonneg_left (show val s (f A B C) ≤ 10368*M by
    linarith only [e,large]) (mul_nonneg (mul_nonneg hx hy) hz)
  have n5 := mul_le_mul_of_nonneg_left (show 3000000*val s (f A B C) ≤
      10368*(3*384901-1*34000-1*45000) by linarith only [e]) (mul_nonneg (mul_nonneg hx hy) hz)
  have m6 := mul_le_mul_of_nonneg_left (show val s (f A C C) ≤ 10368*M by
    linarith only [f₀,large]) (mul_nonneg (mul_nonneg hx hz) hz)
  have n6 := mul_le_mul_of_nonneg_left (show 3000000*val s (f A C C) ≤
      10368*(3*384901-0*34000-2*45000) by linarith only [f₀]) (mul_nonneg (mul_nonneg hx hz) hz)
  have m7 := mul_le_mul_of_nonneg_left (show val s (f B B C) ≤ 10368*M by
    linarith only [g,large]) (mul_nonneg (mul_nonneg hy hy) hz)
  have n7 := mul_le_mul_of_nonneg_left (show 3000000*val s (f B B C) ≤
      10368*(3*384901-2*34000-1*45000) by linarith only [g]) (mul_nonneg (mul_nonneg hy hy) hz)
  have m8 := mul_le_mul_of_nonneg_left (show val s (f B C C) ≤ 10368*M by
    linarith only [h,large]) (mul_nonneg (mul_nonneg hy hz) hz)
  have n8 := mul_le_mul_of_nonneg_left (show 3000000*val s (f B C C) ≤
      10368*(3*384901-1*34000-2*45000) by linarith only [h]) (mul_nonneg (mul_nonneg hy hz) hz)
  have m9 := mul_le_mul_of_nonneg_left (show val s (f C C C) ≤ 10368*M by
    linarith only [i,large]) (mul_nonneg (mul_nonneg hz hz) hz)
  have n9 := mul_le_mul_of_nonneg_left (show 3000000*val s (f C C C) ≤
      10368*(3*384901-0*34000-3*45000) by linarith only [i]) (mul_nonneg (mul_nonneg hz hz) hz)

  dsimp only [blend]
  constructor
  · have w : 10368*M*(x+y+z)^3=10368*M := by rw [eq]; ring
    change _ ≤ 10368*M
    linarith only [w,m₀,m1,m2,m3,m4,m5,m6,m7,m8,m9]
  · have w : (384901*(x+y+z)-34000*y-45000*z)*(x+y+z)^2 = 384901-34000*y-45000*z :=
      by rw [eq]; ring
    linarith only [w,n₀,n1,n2,n3,n4,n5,n6,n7,n8,n9]

def sample (s x y z : ℝ) (u : Label) := mix x y z (node u s)
def middle (low : Bool) (s x y z : ℝ) := mix x y z (direction low s)

theorem sub_sample (s x y z : ℝ) (u v : Label) :
    sample s x y z u - sample s x y z v = mix x y z (node (u-v) s) := by
  have sub (i : Axis) : tip (u-v) i = tip u i - tip v i := by cases i <;> rfl
  ext <;> simp only [sample,mix,node,sub,real3,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,smul_eq_mul] <;> ring

theorem vertex_bound {low : Bool} {u v w : Label} (p : u∈labels low)
    (q : v∈labels low) (r : w∈labels low)
    {s x y z : ℝ} (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1) :
    let X := sample s x y z
    let D := detR (middle low s x y z) (X u-X v) (X w-X v)
    D ≤ 1728*max (s-s^3) (3736/10000) ∧
    1000000*D ≤ 1728*(384901-34000*y-45000*z-tax s*x^3-penalty3 s (good (code u) (code v) (code w))*x^3-fee (good (code u) (code v) (code w))*x*x*(y+z)) := by
  have g := all_checked low p q r
  unfold testTriple at g
  dsimp only at g
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨r₁,r₂⟩ := Bool.and_eq_true_iff.mp b
  have t := combine hs hu hx hy hz eq a (rates hs hu r₁) r₂
  dsimp only at t ⊢
  rw [expansion] at t
  rw [sub_sample,sub_sample]
  unfold middle
  constructor <;> linarith only [t]

open Axis
abbrev Idx := Fin 4

def qInt (i : Idx) (u : Z3) :=
  if i=0 then -u.1+u.2.1+u.2.2 else if i=1 then u.1-u.2.1+u.2.2 else
  if i=2 then u.1+u.2.1-u.2.2 else -(u.1+u.2.1+u.2.2)

def qReal (i : Idx) (u : R3) :=
  if i=0 then -u.1+u.2.1+u.2.2 else if i=1 then u.1-u.2.1+u.2.2 else
  if i=2 then u.1+u.2.1-u.2.2 else -(u.1+u.2.1+u.2.2)

def orient (low : Bool) (i : Idx) : ℤ := if i=3 ∨ (i=2 ∧ low=false) then -1 else 1

def hit (low : Bool) (v : Label) (i : Idx) (d : ℤ) : Bool :=
  let f := fun j => d*qInt i (tip v j)+orient low i*qInt i (dir low j) == 12
  d*qInt i v.1 == 12 && f A && f B && f C

def best (low : Bool) (a b c d : Idx) (v : Label) : Bool :=
  hit low v a (-1) && hit low v d 1 && (hit low v b (-1) || hit low v c 1)

theorem sorted_hit (low : Bool) (a b c d : Idx)
    (u : a≠b) (v : a≠c) (w : a≠d) (x : b≠c) (y : b≠d) (z : c≠d) :
    ∃ r ∈ labels low, best low a b c d r = true := by
  have check : [false,true].all (fun k =>
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
      (List.finRange 4).all fun l => (List.finRange 4).all fun m =>
      i == j || i == l || i == m || j == l || j == m || l == m ||
        (labels k).any (best k i j l m)) = true := by decide +kernel
  have h := List.all_eq_true.mp check low (by cases low <;> simp)
  have p := List.all_eq_true.mp h a (by simp)
  have q := List.all_eq_true.mp p b (by simp)
  have r := List.all_eq_true.mp q c (by simp)
  have t := List.all_eq_true.mp r d (by simp)
  simpa [u,v,w,x,y,z,List.any_eq_true] using t

open Axis

theorem qcast (i : Idx) (u : Z3) : qReal i (real3 u)=(qInt i u:ℝ) := by
  unfold qReal qInt real3
  split_ifs <;> push_cast <;> rfl

theorem qadd (i : Idx) (u v : R3) : qReal i (u+v)=qReal i u+qReal i v := by
  unfold qReal
  split_ifs <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem qsmul (i : Idx) (a : ℝ) (u : R3) : qReal i (a • u)=a*qReal i u := by
  unfold qReal
  split_ifs <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem qmix (i : Idx) (x y z : ℝ) (f : Axis → R3) :
    qReal i (mix x y z f)=x*qReal i (f A)+y*qReal i (f B)+z*qReal i (f C) := by
  simp only [mix,qadd,qsmul]

theorem qsum (u : R3) : ∑ i : Idx, qReal i u = 0 := by
  rw [Fin.sum_univ_four]
  simp +decide [qReal]
  ring

theorem signed_length (i : Idx) (u : R3) :
    -length3 u ≤ qReal i u ∧ qReal i u ≤ length3 u := by
  have h (x : ℝ) := And.intro (le_abs_self x) (neg_le_abs x)
  unfold qReal length3
  split_ifs <;> constructor <;> linarith only [h u.1,h u.2.1,h u.2.2]

theorem qhit {low : Bool} {s x y z : ℝ} {u : Label} {i : Idx} {d : ℤ}
    (eq : x+y+z=1) (sat : hit low u i d = true) :
    d*qReal i (sample s x y z u)+(orient low i:ℝ)*qReal i (middle low s x y z)=12 := by
  simp only [hit,Bool.and_eq_true,beq_iff_eq] at sat
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := sat
  have h : (d:ℝ)*(qInt i u.1:ℝ)=12 := by exact_mod_cast ha
  have p (j : Axis) (g : d*qInt i (tip u j)+orient low i*qInt i (dir low j)=12) :
      d*qReal i (node u s j)+(orient low i:ℝ)*qReal i (direction low s j)=12 := by
    have k : (d:ℝ)*qInt i (tip u j)+(orient low i:ℝ)*qInt i (dir low j)=12 := by exact_mod_cast g
    simp only [node,direction,qadd,qsmul,qcast]
    linarith only [congrArg (fun a : ℝ => (1-s)*a) h,congrArg (fun a : ℝ => s*a) k]
  simp only [sample,middle,qmix]
  linarith only [congrArg (fun a : ℝ => x*a) (p A hb),congrArg (fun a : ℝ => y*a) (p B hc),
    congrArg (fun a : ℝ => z*a) (p C hd),eq]

def allowed (p u : R3) := length3 (p+u)≤12 ∧ length3 (p-u)≤12

theorem qbest {low : Bool} {s x y z : ℝ} {v : Label} {i : Idx} {d : ℤ} {u : R3}
    (eq : x+y+z=1) (hu : allowed (middle low s x y z) u)
    (hd : d=1 ∨ d= -1) (sat : hit low v i d = true) :
    d*qReal i u ≤ d*qReal i (sample s x y z v) := by
  have f := qhit (s:=s) eq sat
  let p := middle low s x y z
  have h := signed_length i (p+u)
  have k := signed_length i (p-u)
  have z₁ : qReal i (p-u)=qReal i p-qReal i u := by
    rw [sub_eq_add_neg,qadd,← neg_one_smul ℝ u,qsmul]; ring
  rw [qadd] at h
  rw [z₁] at k
  have op : orient low i=1 ∨ orient low i= -1 := by unfold orient; split <;> simp
  change length3 (p+u)≤12 ∧ length3 (p-u)≤12 at hu
  change d*qReal i (sample s x y z v)+(orient low i:ℝ)*qReal i p=12 at f
  rcases hd with rfl|rfl <;> rcases op with o|o <;> rw [o] at f <;>
    push_cast at f ⊢ <;> linarith only [f,h,k,hu]

theorem sorted_compare (a b c d : ℝ) (ab : a≤b) (bc : b≤ c) (cd : c≤d)
    {i j k l u v w z : ℝ} (s : i+j+k+l=0) (t : u+v+w+z=0)
    (hi : u≤ i) (hl : l≤z) (mid : v≤j ∨ k≤w) :
    a*i+b*j+c*k+d*l ≤ a*u+b*v+c*w+d*z := by
  have h : u+v≤ i+j := by rcases mid with r|r <;> linarith
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ab),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr bc),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr cd),
    congrArg (fun x : ℝ => c*x) s,congrArg (fun x : ℝ => c*x) t]

theorem exists_scores (f : R3 →L[ℝ] ℝ) :
    ∃ g : Idx → ℝ, ∀ u, 2*f u=∑ i, g i*qReal i u := by
  let a := f (1,0,0)
  let b := f (0,1,0)
  let c := f (0,0,1)
  refine ⟨![ -a, -b, -c, -(a+b+c)],?_⟩
  intro u
  have h : f u=u.1*a+u.2.1*b+u.2.2*c := by
    have d : u.1 • ((1,0,0):R3) + u.2.1 • ((0,1,0):R3) + u.2.2 • ((0,0,1):R3)=u := by
      ext <;> simp
    have w := congrArg f d
    rw [map_add,map_add,map_smul,map_smul,map_smul] at w
    exact w.symm
  rw [h,Fin.sum_univ_four]
  simp +decide [qReal]
  ring

theorem at_vertex {low : Bool} {s x y z : ℝ} {u : R3} (eq : x+y+z=1)
    (hu : allowed (middle low s x y z) u) (f : R3 →L[ℝ] ℝ) :
    ∃ v ∈ labels low, f u≤f (sample s x y z v) := by
  obtain ⟨g,dot⟩ := exists_scores f
  let π := Tuple.sort g
  have p : Monotone (g ∘ π) := Tuple.monotone_sort g
  have ne {i j : Idx} (h : i≠j) : π i≠π j := π.injective.ne h
  obtain ⟨v,hv,h⟩ := sorted_hit low (π 0) (π 1) (π 2) (π 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))
  refine ⟨v,hv,?_⟩
  simp only [best,Bool.and_eq_true,Bool.or_eq_true] at h
  let w := sample s x y z v
  have sum (r : R3) : qReal (π 0) r+qReal (π 1) r+qReal (π 2) r+qReal (π 3) r=0 := by
    have m := Equiv.sum_comp π (fun j => qReal j r)
    rw [qsum,Fin.sum_univ_four] at m
    exact m
  apply le_of_mul_le_mul_left _ (zero_lt_two : (0:ℝ)<2)
  rw [dot,dot,← Equiv.sum_comp π (fun i => g i*qReal i u),← Equiv.sum_comp π (fun i => g i*qReal i w),
    Fin.sum_univ_four, Fin.sum_univ_four]
  apply sorted_compare _ _ _ _
    (p (show (0:Idx)≤1 by decide)) (p (show (1:Idx)≤2 by decide)) (p (show (2:Idx)≤3 by decide))
    (sum u) (sum w)
  · simpa using qbest eq hu (Or.inr rfl) h.1.1
  · simpa using qbest eq hu (Or.inl rfl) h.1.2
  · rcases h.2 with a|a
    · left; simpa using qbest eq hu (Or.inr rfl) a
    · right; simpa using qbest eq hu (Or.inl rfl) a

theorem in_hull {low : Bool} {s x y z : ℝ} {u : R3} (eq : x+y+z=1)
    (hu : allowed (middle low s x y z) u) :
    u ∈ convexHull ℝ (sample s x y z '' {v | v ∈ labels low}) := by
  have hs := ((labels low).finite_toSet.image (sample s x y z)).isCompact_convexHull ℝ
  by_contra bad
  obtain ⟨f,w,hg,h⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _) hs.isClosed bad
  obtain ⟨v,hv,g⟩ := at_vertex eq hu f
  have mem := subset_convexHull ℝ (sample s x y z '' {v | v ∈ labels low})
    (show sample s x y z v ∈ _ from ⟨v,hv,rfl⟩)
  exact (not_lt_of_ge g) ((hg _ mem).trans h)

theorem averaging {low : Bool} {s x y z : ℝ} {u : R3} (eq : x+y+z=1)
    (hu : allowed (middle low s x y z) u) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (v : ι → Label),
      (∀ i, 0≤p i) ∧ ∑ i, p i=1 ∧ (∀ i, v i∈labels low) ∧
        ∑ i, p i • sample s x y z (v i)=u := by
  obtain ⟨ι,f,p,v,hp,h1,hv,hs⟩ := mem_convexHull_iff_exists_fintype.mp (in_hull eq hu)
  choose g hg he using hv
  refine ⟨ι,f,p,g,hp,h1,hg,?_⟩
  simp only [he,hs]

structure Law (low : Bool) where
  idx : Type
  finite : Fintype idx
  p : idx → ℝ
  tag : idx → Label
  nn : ∀ i, 0≤p i
  sum : @Finset.sum idx ℝ _ (@Finset.univ idx finite) p = 1
  mem : ∀ i, tag i ∈ labels low

namespace Law

variable {low : Bool} (U V W : Law low)

instance (U : Law low) : Fintype U.idx := U.finite

def avg (F : Label → ℝ) := ∑ i : U.idx, U.p i * F (U.tag i)
def bary (X : Label → R3) := ∑ i : U.idx, U.p i • X (U.tag i)
def tri (F : Label → Label → Label → ℝ) :=
  U.avg (fun i => V.avg (fun j => W.avg (F i j)))

theorem exists_law {s x y z : ℝ} {u : R3} (eq : x+y+z=1)
    (hu : allowed (middle low s x y z) u) :
    ∃ U : Law low, U.bary (sample s x y z)=u := by
  obtain ⟨ι,g,p,v,hp,h1,hv,hs⟩ := averaging eq hu
  exact ⟨⟨ι,g,p,v,hp,h1,hv⟩,hs⟩

theorem mono {F G : Label → ℝ} (h : ∀ i ∈ labels low, F i≤G i) :
    U.avg F ≤ U.avg G :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (U.mem i)) (U.nn i)

theorem const (r : ℝ) : U.avg (fun _ => r) = r := by
  unfold avg
  rw [← Finset.sum_mul,U.sum,one_mul]

theorem add (F G : Label → ℝ) : U.avg (fun i => F i+G i) = U.avg F + U.avg G := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem sub (F G : Label → ℝ) : U.avg (fun i => F i-G i) = U.avg F - U.avg G := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem left (r : ℝ) (F : Label → ℝ) : U.avg (fun i => r*F i) = r*U.avg F := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem right (r : ℝ) (F : Label → ℝ) : U.avg (fun i => F i*r) = U.avg F*r := by
  simp only [avg,Finset.sum_mul,mul_assoc]

theorem monotri {F G : Label → Label → Label → ℝ}
    (h : ∀ i ∈ labels low, ∀ j ∈ labels low, ∀ k ∈ labels low, F i j k≤G i j k) :
    U.tri V W F ≤ U.tri V W G := by
  unfold tri
  apply U.mono
  intro i hi
  apply V.mono
  intro j hj
  exact W.mono (h i hi j hj)

theorem triConst (r : ℝ) : U.tri V W (fun _ _ _ => r)=r := by
  simp only [tri,const]

theorem triSub (F G : Label → Label → Label → ℝ) :
    U.tri V W (fun i j k => F i j k-G i j k) = U.tri V W F - U.tri V W G := by
  simp only [tri,sub]

theorem triLeft (r : ℝ) (F : Label → Label → Label → ℝ) :
    U.tri V W (fun i j k => r*F i j k) = r*U.tri V W F := by
  simp only [tri,left]

theorem triRight (r : ℝ) (F : Label → Label → Label → ℝ) :
    U.tri V W (fun i j k => F i j k*r) = U.tri V W F*r := by
  simp only [tri,right]

theorem det_avg (p v : R3) (X : Label → R3) :
    U.avg (fun i => detR p v (X i)) = detR p v (U.bary X) := by
  let L : R3 →ₗ[ℝ] ℝ := {
    toFun := fun u => detR p v u
    map_add' := by intros; simp only [detR,Prod.fst_add,Prod.snd_add]; ring
    map_smul' := by intros; simp only [detR,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      RingHom.id_apply]; ring }
  change ∑ i : U.idx, U.p i * L (X (U.tag i)) = L (U.bary X)
  simp only [bary,map_sum,map_smul,smul_eq_mul]

theorem avg_det (p v : R3) (X : Label → R3) :
    U.avg (fun i => detR p (X i) v) = detR p (U.bary X) v := by
  have op (x : R3) : detR p x v=0-detR p v x := by unfold detR; ring
  simp only [op,sub,const,det_avg]

theorem tri_det (p : R3) (X : Label → R3) :
    U.tri V W (fun i j k => detR p (X i-X j) (X k-X j)) =
      detR p (U.bary X-V.bary X) (W.bary X-V.bary X) := by
  have op (a b c : R3) : detR p (a-b) (c-b)=detR p a c-detR p a b-detR p b c := by
    simp only [detR,Prod.fst_sub,Prod.snd_sub]
    ring
  simp only [op,tri,sub,const,avg_det,det_avg]

end Law

def fails (i j k : Label) : ℝ :=
  if good (code i) (code j) (code k) then 0 else 1

theorem full_polar_bound {low : Bool} (U V W : Law low)
    {s x y z : ℝ} (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1) :
    let X := sample s x y z
    let D := detR (middle low s x y z) (U.bary X-V.bary X) (W.bary X-V.bary X)
    D ≤ 1728*max (s-s^3) (3736/10000) ∧
    1000000*D ≤ 1728*(384901-34000*y-45000*z-tax s*x^3-((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails) := by
  intro X D
  let F := fun i j k => detR (middle low s x y z) (X i-X j) (X k-X j)
  let a := 384901-34000*y-45000*z
  have e : D=U.tri V W F := (U.tri_det V W _ _).symm
  rw [e]
  constructor
  · rw [← U.triConst V W (1728*max (s-s^3) (3736/10000))]
    apply U.monotri
    intro i hi j hj k hk
    exact (vertex_bound hi hj hk hs hu hx hy hz eq).1
  have h : U.tri V W (fun i j k => 1000000*F i j k) ≤
      U.tri V W (fun i j k => 1728*(a-tax s*x^3-((87000-tax s)*x^3+240000*x*x*(y+z))*fails i j k)) := by
    apply U.monotri
    intro i hi j hj k hk
    have v := (vertex_bound hi hj hk hs hu hx hy hz eq).2
    have t : ((87000-tax s)*x^3+240000*x*x*(y+z))*fails i j k =
        penalty3 s (good (code i) (code j) (code k))*x^3+fee (good (code i) (code j) (code k))*x*x*(y+z) := by
      unfold fails penalty3 fee
      split <;> norm_num
    rw [t,← sub_sub]
    exact v
  rw [Law.triLeft,Law.triLeft,Law.triSub,Law.triConst,Law.triLeft] at h
  exact h

theorem all_displacements {low : Bool} {s x y z : ℝ} {P A B C : R3}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (hp : P=middle low s x y z) (ha : allowed P A) (hb : allowed P B) (hc : allowed P C) :
    let D := detR P (A-B) (C-B)
    let X := sample s x y z
    ∃ U V W : Law low, U.bary X=A ∧ V.bary X=B ∧ W.bary X=C ∧
      D ≤ 1728*max (s-s^3) (3736/10000) ∧
      1000000*D ≤ 1728*(384901-34000*y-45000*z-tax s*x^3-((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails) := by
  subst P
  obtain ⟨U,rfl⟩ := Law.exists_law eq ha
  obtain ⟨V,rfl⟩ := Law.exists_law eq hb
  obtain ⟨W,rfl⟩ := Law.exists_law eq hc
  exact ⟨U,V,W,rfl,rfl,rfl,full_polar_bound U V W hs hu hx hy hz eq⟩

theorem split_direction {i j k : ℝ} (hi : 0≤ i) (ij : i≤j) (jk : j≤k)
    (h : i+j+k≤12) :
    ∃ (low : Bool) (s x y z : ℝ), 0≤ s ∧ s≤1 ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧ x+y+z=1 ∧
      (i,j,k)=middle low s x y z := by
  let s := (i+j+k)/12
  have hs : 0≤ s := by unfold s; linarith
  have hu : s≤1 := by unfold s; linarith
  rcases hs.eq_or_lt with g|g
  · have a : i=0 := by unfold s at g; linarith
    have b : j=0 := by unfold s at g; linarith
    have c : k=0 := by unfold s at g; linarith
    exact ⟨false,0,1,0,0,le_rfl,zero_le_one,zero_le_one,le_rfl,le_rfl,
      by norm_num,by simp [a,b,c,middle,mix,direction]⟩
  have cut (r : ℝ) (hr : 0≤ r) : ∃ x : ℝ, 0≤x ∧ x*s=r :=
    ⟨r/s,div_nonneg hr g.le,div_mul_cancel₀ _ g.ne'⟩
  obtain ⟨x,hx,xe⟩ := cut ((j-i)/6) (by linarith)
  have su : 12*s=i+j+k := by unfold s; ring
  rcases le_total (i+j) k with hk|hk
  · obtain ⟨y,hy,ye⟩ := cut (i/3) (by linarith)
    obtain ⟨z,hz,ze⟩ := cut ((k-i-j)/12) (by linarith)
    refine ⟨false,s,x,y,z,hs,hu,hx,hy,hz,?_,?_⟩
    · apply mul_right_cancel₀ g.ne'
      linarith only [xe,ye,ze,su]
    · ext <;> norm_num [middle,mix,direction,dir,real3] <;> linarith only [xe,ye,ze]
  · obtain ⟨y,hy,ye⟩ := cut ((k-j)/3) (by linarith)
    obtain ⟨z,hz,ze⟩ := cut ((i+j-k)/4) (by linarith)
    refine ⟨true,s,x,y,z,hs,hu,hx,hy,hz,?_,?_⟩
    · apply mul_right_cancel₀ g.ne'
      linarith only [xe,ye,ze,su]
    · ext <;> norm_num [middle,mix,direction,dir,real3] <;> linarith only [xe,ye,ze]

def magnitudes (w : Z3) := [|w.1|, |w.2.1|, |w.2.2|]

def highAt (n : ℕ) (a b c : ℤ) (q : ℤ) : Prop :=
  q*(2*(n:ℤ)+3)^3 ≤ 4000000*(2*((target n:ℤ)+1)-|a+b-c|)

def pose (τ : ℤ) (n : ℕ) (a b c : ℤ) (P A B C : R3) : Prop :=
  allowed P A ∧ allowed P B ∧ allowed P C ∧ detR A B C=0 ∧
    1728*(τ:ℝ) ≤ 1000000*|detR P (A-B) (C-B)| ∧
    ∃ E W : Z3, (2*(n:ℝ)+3) • (A-B) = (24:ℝ) • real3 E ∧
      (2*(n:ℝ)+3) • (C-B) = (24:ℝ) • real3 W ∧
      List.Perm (magnitudes (normal E W)) [a,b,c]

theorem det_normal {a b c s : ℤ} {E W : Z3} (eq : normal E W=(s*a,s*b,s*c))
    (p : R3) : detR p (doubled E) (doubled W)=4*s*level3 a b c p := by
  have aux : detR p (doubled E) (doubled W)=
      4*(p.1*(normal E W).1+p.2.1*(normal E W).2.1+p.2.2*(normal E W).2.2) := by
    simp only [detR,doubled,normal]
    push_cast
    ring
  rw [aux,eq]
  simp only [level3,Int.cast_mul]
  ring

theorem scale_det (k : ℝ) (P A B : R3) :
    detR (k • P) (k • A) (k • B)=k^3*detR P A B := by
  simp only [detR,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scale_len {k : ℝ} (hk : 0≤k) (A : R3) :
    length3 (k • A)=k*length3 A := by
  simp only [length3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg hk]
  ring

theorem build_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} (ht : highAt n a b c τ)
    (rem : remaining n a b c) : ∃ P A B C, pose τ n a b c P A B C := by
  have height := ht
  unfold highAt at height
  obtain ⟨ha,ab,bc,_,_,_,_,⟨s,E,W,p,q,sgn,eq,hp,hq,h⟩,_⟩ := rem
  let N := 2*(n:ℝ)+3
  let k := 12/N
  have np : 0<N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have kp : 0≤k := div_nonneg (by norm_num) np.le
  have kn : k*N=12 := div_mul_cancel₀ _ np.ne'
  let P := (2⁻¹:ℝ) • (p+q)
  let B := (2⁻¹:ℝ) • (p-q)
  let X := fun e : Z3 => B-doubled e
  have plus : P+B=p := by
    ext <;> simp only [P,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring
  have minus : P-B=q := by
    ext <;> simp only [P,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring
  have ok (v : R3) (x : length3 (P+v)≤N) (y : length3 (P-v)≤N) :
      allowed (k • P) (k • v) := by
    unfold allowed
    rw [← smul_add,← smul_sub,scale_len kp,scale_len kp]
    exact ⟨(mul_le_mul_of_nonneg_left x kp).trans kn.le,(mul_le_mul_of_nonneg_left y kp).trans kn.le⟩
  have good (e : Z3) (x : length3 (p-doubled e)≤N) (y : length3 (q+doubled e)≤N) :
      allowed (k • P) (k • X e) := by
    apply ok
    · unfold X; rw [← add_sub_assoc,plus]; exact x
    · unfold X; rw [sub_sub_eq_add_sub,add_sub_right_comm,minus]; exact y
  refine ⟨k • P,k • X E,k • B,k • X W,good E h.1.2.1 h.2.2.1,
    ok B (by rw [plus]; exact h.1.1) (by rw [minus]; exact h.2.1),
    good W h.1.2.2 h.2.2.2,?_,?_, -E,-W,?_,?_,?_⟩
  · have e : detR (X E) B (X W) = -detR B (doubled E) (doubled W) := by
      simp only [X,detR,Prod.fst_sub,Prod.snd_sub]
      ring
    have g : level3 a b c B=0 := by
      simp only [level3,B,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
      unfold level3 at hp hq
      linarith only [hp,hq]
    rw [scale_det,e,det_normal eq,g]
    ring
  · have e : detR P (X E-B) (X W-B) = detR P (doubled E) (doubled W) := by
      simp only [X,detR,Prod.fst_sub,Prod.snd_sub]
      ring
    have g : level3 a b c P=((2*((target n:ℤ)+1)-|a+b-c|:ℤ):ℝ) := by
      simp only [level3,P,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
      unfold level3 at hp hq
      push_cast at hp hq ⊢
      linarith only [hp,hq]
    have w : |(s:ℝ)|=1 := by exact_mod_cast sgn
    have r : (τ:ℝ)*N^3≤4000000*level3 a b c P := by rw [g]; unfold N; exact_mod_cast height
    rw [← smul_sub,← smul_sub,scale_det,e,det_normal eq,abs_mul,abs_mul,abs_mul,w,
      abs_of_nonneg (pow_nonneg kp 3),abs_of_pos (show (0:ℝ)<4 by norm_num)]
    have u := mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left
      (le_abs_self _) (by norm_num))) (pow_nonneg kp 3)
    have v := congrArg (fun x : ℝ => x^3) kn
    linarith only [u,congrArg (fun q => (τ:ℝ)*q) v]
  · change N • _ = _
    rw [← smul_sub,smul_smul,mul_comm N,kn]
    ext <;> simp only [X,doubled,real3,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_neg,Prod.snd_neg,Int.cast_neg,smul_eq_mul] <;> ring
  · change N • _ = _
    rw [← smul_sub,smul_smul,mul_comm N,kn]
    ext <;> simp only [X,doubled,real3,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_neg,Prod.snd_neg,Int.cast_neg,smul_eq_mul] <;> ring
  · have e : normal (-E) (-W)=normal E W := by
      ext <;> simp only [normal,Prod.fst_neg,Prod.snd_neg] <;> ring
    rw [e,eq]
    simp only [magnitudes,abs_mul,sgn,one_mul,abs_of_pos ha,abs_of_pos (ha.trans ab),
      abs_of_pos ((ha.trans ab).trans bc)]
    exact List.Perm.refl _

def hasPose (τ : ℤ) (n : ℕ) (a b c : ℤ) (P : R3) := ∃ A B C, pose τ n a b c P A B C

theorem transport {τ : ℤ} {n : ℕ} {a b c : ℤ} {P : R3} (h : hasPose τ n a b c P)
    (F : R3 → R3) (G : Z3 → Z3)
    (add : ∀ u v, F (u+v)=F u+F v)
    (sub : ∀ u v, F (u-v)=F u-F v)
    (scale : ∀ (k : ℝ) u, F (k • u)=k • F u)
    (cast : ∀ u, F (real3 u)=real3 (G u))
    (len : ∀ u, length3 (F u)=length3 u)
    (vol : ∀ p u v, |detR (F p) (F u) (F v)|=|detR p u v|)
    (per : ∀ u v, List.Perm (magnitudes (normal (G u) (G v))) (magnitudes (normal u v))) :
    hasPose τ n a b c (F P) := by
  obtain ⟨A,B,C,u,v,w,flat,big,E,W,e,f,p⟩ := h
  have g (X : R3) (hx : allowed P X) : allowed (F P) (F X) := by
    unfold allowed
    rw [← add,← sub,len,len]
    exact hx
  refine ⟨F A,F B,F C,g A u,g B v,g C w,?_,?_,G E,G W,?_,?_,(per E W).trans p⟩
  · apply abs_eq_zero.mp
    rw [vol,flat,abs_zero]
  · rw [← sub,← sub,vol]; exact big
  · rw [← sub,← scale,e,scale,cast]
  · rw [← sub,← scale,f,scale,cast]

def spin {α : Type} (p : α × α × α) := (p.2.1,p.2.2,p.1)
def flipX {α : Type} [Neg α] (p : α × α × α) := (-p.1,p.2.1,p.2.2)
def twist {α : Type} (p : α × α × α) := (p.1,p.2.2,p.2.1)

theorem spin_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} {P : R3} (h : hasPose τ n a b c P) :
    hasPose τ n a b c (spin P) := by
  apply transport h spin spin (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · intro u; simp only [length3,spin]; ring
  · intro p u v; congr 1; simp only [detR,spin]; ring
  · intro u v
    change List.Perm [_ ,_ ,_] [_,_,_]
    exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ [_])

theorem flip_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} {P : R3} (h : hasPose τ n a b c P) :
    hasPose τ n a b c (flipX P) := by
  apply transport h flipX flipX
  · intro u v; ext <;> simp [flipX]; ring
  · intro u v; ext <;> simp [flipX,neg_sub]; ring
  · intro k u; ext <;> simp [flipX]
  · intro u; simp [flipX,real3]
  · intro u; simp [length3,flipX]
  · intro p u v
    rw [show detR (flipX p) (flipX u) (flipX v)= -detR p u v by simp only [detR,flipX]; ring,abs_neg]
  · intro u v
    have g : normal (flipX u) (flipX v)=
        ((normal u v).1,-(normal u v).2.1,-(normal u v).2.2) := by
      ext <;> simp only [normal,flipX] <;> ring
    rw [g]
    simp [magnitudes]

theorem twist_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} {P : R3} (h : hasPose τ n a b c P) :
    hasPose τ n a b c (twist P) := by
  apply transport h twist twist (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · intro u; simp only [length3,twist]; ring
  · intro p u v
    rw [show detR (twist p) (twist u) (twist v)= -detR p u v by simp only [detR,twist]; ring,abs_neg]
  · intro u v
    have g : normal (twist u) (twist v)=
        (-(normal u v).1,-(normal u v).2.2,-(normal u v).2.1) := by
      ext <;> simp only [normal,twist] <;> ring
    rw [g]
    simp only [magnitudes,abs_neg]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])

theorem abs_spin {τ : ℤ} {n : ℕ} {a b c : ℤ} {x y z : ℝ} (h : hasPose τ n a b c (x,y,z)) :
    hasPose τ n a b c (y,z,|x|) := by
  rcases le_total 0 x with u|u
  · rw [abs_of_nonneg u]; exact spin_pose h
  · rw [abs_of_nonpos u]; exact spin_pose (flip_pose h)

theorem sorted_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} (ht : highAt n a b c τ) (rem : remaining n a b c) :
    ∃ i j k : ℝ, 0≤ i ∧ i≤j ∧ j≤k ∧ hasPose τ n a b c (i,j,k) := by
  obtain ⟨⟨x,y,z⟩,h⟩ := build_pose ht rem
  have g := abs_spin (abs_spin (abs_spin (show hasPose τ n a b c (x,y,z) from h)))
  have d {i j k : ℝ} (hp : 0≤ i) (hj : i≤j) (hk : i≤k) (f : hasPose τ n a b c (i,j,k)) :
      ∃ u v w : ℝ, 0≤u ∧ u≤v ∧ v≤w ∧ hasPose τ n a b c (u,v,w) := by
    rcases le_total j k with a|a
    · exact ⟨i,j,k,hp,hj,a,f⟩
    · exact ⟨i,k,j,hp,hk,a,twist_pose f⟩
  rcases le_total |x| |y| with xy|xy
  · rcases le_total |x| |z| with xz|xz
    · exact d (abs_nonneg _) xy xz g
    · exact d (abs_nonneg _) xz (xz.trans xy) (spin_pose (spin_pose g))
  · rcases le_total |y| |z| with yz|yz
    · exact d (abs_nonneg _) yz xy (spin_pose g)
    · exact d (abs_nonneg _) (yz.trans xy) yz (spin_pose (spin_pose g))

theorem oriented_pose {τ : ℤ} {n : ℕ} {a b c : ℤ} {P : R3} (h : hasPose τ n a b c P) :
    ∃ A B C : R3, pose τ n a b c P A B C ∧
      1728*(τ:ℝ) ≤ 1000000*detR P (A-B) (C-B) := by
  obtain ⟨A,B,C,g⟩ := h
  have v := g.2.2.2.2.1
  rcases le_total 0 (detR P (A-B) (C-B)) with u|u
  · exact ⟨A,B,C,g,by rwa [abs_of_nonneg u] at v⟩
  obtain ⟨aa,ab,ac,flat,_,E,W,w,z,p⟩ := g
  have m : detR P (C-B) (A-B)= -detR P (A-B) (C-B) := by unfold detR; ring
  refine ⟨C,B,A,⟨ac,ab,aa,?_,?_,W,E,z,w,?_⟩,?_⟩
  · rw [show detR C B A= -detR A B C by unfold detR; ring,flat,neg_zero]
  · rwa [m,abs_neg]
  · have k : normal W E= -normal E W := by
      ext <;> simp only [normal,Prod.fst_neg,Prod.snd_neg] <;> ring
    rw [k]
    simpa only [magnitudes,Prod.fst_neg,Prod.snd_neg,abs_neg] using p
  · rw [m]; rwa [abs_of_nonpos u] at v

theorem psize {i j k : ℝ} {u : R3} (g : allowed (i,j,k) u) : i+j+k≤12 := by
  have a := signed_length 3 ((i,j,k)+u)
  have b := signed_length 3 ((i,j,k)-u)
  simp +decide only [qReal,if_false,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at a b
  linarith only [a,b,g.1,g.2]

namespace Law

variable {low : Bool} (U V W : Law low)

theorem nn_avg {f : Label → ℝ} (h : ∀ i ∈ labels low, 0≤f i) :
    0≤U.avg f := (U.const 0).symm.le.trans (U.mono h)

theorem swap_avg (F : Label → Label → ℝ) :
    U.avg (fun i => V.avg (F i)) = V.avg (fun j => U.avg (fun i => F i j)) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact Finset.sum_congr rfl fun i _ => by ring

theorem min_avg (F : Label → ℝ) : ∃ i ∈ labels low, F i ≤ U.avg F := by
  have h : (labels low).toFinset.Nonempty := by
    cases low <;> simp [labels]
  obtain ⟨i,hi,t⟩ := Finset.exists_min_image _ F h
  exact ⟨i,List.mem_toFinset.mp hi,(U.const (F i)).symm.le.trans
    (U.mono (fun j hj => t j (List.mem_toFinset.mpr hj)))⟩

theorem select (F : Label → Label → Label → ℝ) :
    ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low, F i j k ≤ U.tri V W F := by
  obtain ⟨i,hi,f⟩ := U.min_avg (fun i => V.avg (fun j => W.avg (F i j)))
  obtain ⟨j,hj,g⟩ := V.min_avg (fun j => W.avg (F i j))
  obtain ⟨k,hk,h⟩ := W.min_avg (F i j)
  exact ⟨i,hi,j,hj,k,hk,h.trans (g.trans f)⟩

def pay (i j k : Label) : ℝ :=
  fails i j k + U.avg (fun p => fails p j k) + V.avg (fun p => fails i p k) + W.avg (fails i j)

theorem total_pay : U.tri V W (U.pay V W) = 4*U.tri V W fails := by
  have x (j : Label) : W.avg (fun k => U.avg (fun p => fails p j k)) =
      U.avg (fun p => W.avg (fails p j)) :=
    W.swap_avg U (fun k p => fails p j k)
  have y : V.avg (fun j => U.avg (fun p => W.avg (fails p j))) = U.tri V W fails :=
    V.swap_avg U (fun j p => W.avg (fails p j))
  have z (i : Label) : W.avg (fun k => V.avg (fun p => fails i p k)) =
      V.avg (fun p => W.avg (fails i p)) :=
    W.swap_avg V (fun k p => fails i p k)
  unfold tri pay
  simp only [add,x,z,const]
  unfold tri at y
  rw [y]
  ring

def beta := U.tri V W fails

theorem beta_nn : 0≤U.beta V W := by
  unfold beta tri
  apply U.nn_avg
  intro i _
  apply V.nn_avg
  intro j _
  apply W.nn_avg
  intro k _
  unfold fails
  split <;> norm_num

end Law

theorem good_cycle (u v w : V) : good u v w = good v w u := by
  unfold good
  simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem unique_first {u v w u' : V} (h : good u v w=true) (k : good u' v w=true) : u=u' := by
  simp only [good,tagged,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h k
  ext <;> omega

def mismatch (i j : Label) : ℝ := if code j=code i then 0 else 1

theorem single_fail {i j k : Label} (g : good (code i) (code j) (code k)=true) (u : Label) :
    fails u j k = mismatch i u := by
  unfold fails mismatch
  split
  · rename_i h
    exact (if_pos (unique_first h g)).symm
  · rename_i h
    exact (if_neg (show code u≠code i from fun e => h (e.symm ▸ g))).symm

theorem fail_cycle (i j k : Label) : fails i j k = fails j k i := by
  unfold fails
  rw [good_cycle]

theorem mismatch_cost {i j k : Label} (h : good (code i) (code j) (code k)=true)
    (u v w : Label) :
    let a := mismatch i u
    let b := mismatch j v
    let c := mismatch k w
    a+b+c-2*(a*b+b*c+c*a) ≤ fails u v w := by
  have g : 0≤fails u v w := by unfold fails; split <;> norm_num
  have q := single_fail h u
  have r := single_fail (show good (code j) (code k) (code i)=true by rwa [← good_cycle]) v
  have s := single_fail (show good (code k) (code i) (code j)=true by rwa [good_cycle]) w
  dsimp only
  unfold mismatch at q r s ⊢
  rw [← fail_cycle] at r
  rw [fail_cycle] at s
  unfold fails at q r s g ⊢
  by_cases a : code u=code i <;> by_cases b : code v=code j <;> by_cases c : code w=code k <;>
    simp [a,b,c] at q r s g ⊢ <;> (try simp [q,r,s]) <;> linarith

namespace Law
variable {low : Bool} (U V W : Law low)

def missingMass (i : Label) := U.avg (mismatch i)
theorem mass_nn (i : Label) : 0≤U.missingMass i := by
  apply U.nn_avg
  intro j _
  unfold mismatch
  split <;> norm_num

theorem choose_tags (small : U.beta V W≤128/1000) :
    ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low,
      good (code i) (code j) (code k)=true ∧
      U.missingMass i+V.missingMass j+W.missingMass k≤4*U.beta V W := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := U.select V W (U.pay V W)
  rw [total_pay] at h
  unfold pay at h
  change _ ≤ 4*U.beta V W at h
  have pos (i j k : Label) : 0≤fails i j k := by unfold fails; split <;> norm_num
  have g : good (code i) (code j) (code k)=true := by
    by_contra no
    have f : fails i j k=1 := if_neg no
    linarith only [small,f,h,U.nn_avg (fun p _ => pos p j k),
      V.nn_avg (fun p _ => pos i p k),W.nn_avg (fun p _ => pos i j p)]
  have u (p : Label) : fails i p k=mismatch j p := by
    rw [fail_cycle]
    exact single_fail (by rwa [← good_cycle]) p
  have v (p : Label) : fails i j p=mismatch k p := by
    rw [← fail_cycle]
    exact single_fail (by rwa [good_cycle]) p
  have z : fails i j k=0 := if_pos g
  refine ⟨i,hi,j,hj,k,hk,g,?_⟩
  rw [z,zero_add] at h
  change U.avg (fun p => fails p j k)+V.avg (fun p => fails i p k)+
    W.avg (fun p => fails i j p)≤4*U.beta V W at h
  simp only [single_fail g,u,v] at h
  exact h

theorem second_bound {i j k : Label} (g : good (code i) (code j) (code k)=true) :
    let a := U.missingMass i
    let b := V.missingMass j
    let c := W.missingMass k
    a+b+c-2*(a*b+b*c+c*a) ≤ U.beta V W := by
  let F := fun u v w => mismatch i u + mismatch j v + mismatch k w -
    2*(mismatch i u*mismatch j v+mismatch j v*mismatch k w+mismatch k w*mismatch i u)
  have g₁ : U.tri V W F ≤ U.beta V W :=
    U.monotri V W (fun i' _ j' _ k' _ => mismatch_cost g i' j' k')
  unfold tri F at g₁
  simp only [sub,add,left,right,const] at g₁
  exact g₁
end Law

noncomputable def px (v : R3) := v.1/12
noncomputable def ph (v : R3) := (v.2.1+v.2.2)/12
noncomputable def pd (v : R3) := (v.2.1-v.2.2)/12
noncomputable def cx (i : Label) : ℝ := (code i).1/12
noncomputable def cd (i : Label) : ℝ := (code i).2/12
noncomputable def shift (low : Bool) (s y z : ℝ) := s*(y/4+if low then z/3 else 0)
noncomputable def drift (s y z : ℝ) := s*(3*y/4+z)

def box (s d b : ℝ) (i : Label) (v : R3) : Prop :=
  |cx i|≤1 ∧ |cd i|=1 ∧
  |px v-(1-s+d)*cx i|≤d*(1-|cx i|) ∧
  |ph v|≤(1-s)*(1-|cx i|)+d ∧
  |pd v-(1-(1-s)*|cx i|)*cd i|≤b ∧ |pd v|≤1-(1-s)*|cx i| ∧ |px v+pd v|≤1 ∧ |px v-pd v|≤1

set_option maxHeartbeats 5000000 in
theorem vertex_box {low : Bool} {s x y z : ℝ} (hs : 0≤ s) (hu : s≤1)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    {i : Label} (hi : i ∈ labels low) :
    box s (shift low s y z) (drift s y z) i (sample s x y z i) := by
  have sx := mul_nonneg hs hx
  have sy := mul_nonneg hs hy
  have sz := mul_nonneg hs hz
  have e := congrArg (fun t => s*t) eq
  cases low <;> simp only [labels,if_false,if_true,Bool.false_eq_true,List.mem_cons,
    List.not_mem_nil] at hi <;> repeat' first | (rcases hi with rfl|hi) | contradiction
  all_goals
    norm_num [box,px,ph,pd,cx,cd,code,sample,mix,node,tip,real3,shift,drift,smul_eq_mul,abs_le]
    repeat' constructor
    all_goals linarith only [hu,sx,sy,sz,e,eq]

def frame (n : ℕ) (a b c : ℤ) (A B C : R3) : Prop :=
  detR A B C=0 ∧ ∃ E W : Z3,
    (2*(n:ℝ)+3) • (A-B) = (24:ℝ) • real3 E ∧
    (2*(n:ℝ)+3) • (C-B) = (24:ℝ) • real3 W ∧
    List.Perm (magnitudes (normal E W)) [a,b,c]

theorem frame.cycle {n : ℕ} {a b c : ℤ} {A B C : R3} (h : frame n a b c A B C) :
    frame n a b c B C A := by
  obtain ⟨flat,E,W,r,t,u⟩ := h
  refine ⟨?_, -W,E-W,?_,?_,?_⟩
  · rwa [show detR B C A = detR A B C by unfold detR; ring]
  · rw [← neg_sub,smul_neg,t,show real3 (-W)= -real3 W by ext <;> simp [real3],smul_neg]
  · rw [show A-C=(A-B)-(C-B) by abel,smul_sub,r,t,
      show real3 (E-W)=real3 E-real3 W by ext <;> simp [real3],smul_sub]
  · rw [show normal (-W) (E-W)=normal E W by ext <;> simp [normal] <;> ring]
    exact u

theorem frame.flip {n : ℕ} {a b c : ℤ} {A B C : R3} (h : frame n a b c A B C) :
    frame n a b c C B A := by
  obtain ⟨flat,E,W,r,t,u⟩ := h
  refine ⟨?_,W,E,t,r,?_⟩
  · rw [show detR C B A= -detR A B C by unfold detR;ring,flat,neg_zero]
  · rw [show normal W E= -normal E W by ext <;> simp [normal] <;> ring]
    simpa only [magnitudes,Prod.fst_neg,Prod.snd_neg,abs_neg] using u

theorem height_eq {A B C : R3} (w : ℝ) (flat : detR A B C=0) :
    (-px A*(w*pd C)+px C*(w*pd A))*ph B =
      ph A*((w*pd B)*px C-px B*(w*pd C))+ph C*(px B*(w*pd A)+ -px A*(w*pd B)) := by
  unfold px pd ph
  unfold detR at flat
  linear_combination (w/864)*flat

def raw (t a b c : ℤ) : Prop :=
  ∃ x y z r l e f μ ν : ℤ, aligned x y z r l e f μ ν ∧ shape t r l e f μ ν ∧
    List.Perm [|x|,|y|,|z|] [a,b,c]

theorem raw_of_edges {t a b c : ℤ} {E W : Z3} {w : ℤ}
    (hw : w=1 ∨ w= -1) (p : List.Perm (magnitudes (normal E W)) [a,b,c])
    (q : shape t W.1 (-E.1) (-(W.2.1+W.2.2)) (E.2.1+E.2.2)
      (w*(W.2.1-W.2.2)) (w*(E.2.1-E.2.2))) : raw t a b c := by
  rcases hw with rfl|rfl
  · refine ⟨-(normal E W).1,-(normal E W).2.1,-(normal E W).2.2,_,_,_,_,_,_,
      ⟨(-E.2.1,W.2.1),(-E.2.2,W.2.2),?_,?_,?_,?_,?_,?_,?_⟩,q,?_⟩
    all_goals first | simpa only [abs_neg,magnitudes] using p | (simp only [area,normal];ring)
  · refine ⟨(normal E W).1,(normal E W).2.2,(normal E W).2.1,_,_,_,_,_,_,
      ⟨(-E.2.2,W.2.2),(-E.2.1,W.2.1),?_,?_,?_,?_,?_,?_,?_⟩,q,?_⟩
    all_goals first | exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans p |
      (simp only [area,normal];ring)

theorem components {n : ℕ} {E : Z3} {A B : R3}
    (h : (2*(n:ℝ)+3) • (A-B) = (24:ℝ) • real3 E) :
    (2*((n:ℝ)+1)+1)*(px A-px B)=2*E.1 ∧
    (2*((n:ℝ)+1)+1)*(ph A-ph B)=2*((E.2.1:ℝ)+E.2.2) ∧
    (2*((n:ℝ)+1)+1)*(pd A-pd B)=2*((E.2.1:ℝ)-E.2.2) := by
  have x := congrArg Prod.fst h
  have y := congrArg (fun v => v.2.1) h
  have z := congrArg (fun v => v.2.2) h
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,real3] at x y z
  unfold px ph pd
  exact ⟨by linarith,by linarith,by linarith⟩

namespace Tilt
open Axis

def quad (p : Z3) (u v : Label) (_ j k : Axis) : Z3 :=
  (detZ p u.1 v.1, detZ p u.1 (tip v k) + detZ p (tip u j) v.1, detZ p (tip u j) (tip v k))

def envelope (x y : Z3) (d a b c : ℕ) : Bool :=
  decide (y.1.natAbs ≤ 288*d) &&
  decide (15*x.1.natAbs+(y.1+y.2.1).natAbs ≤ 288*a) &&
  decide (15*x.2.1.natAbs+(y.2.1+y.2.2).natAbs ≤ 288*b) &&
  decide (15*x.2.2.natAbs+y.2.2.natAbs ≤ 288*c)

def check (x y : Z3) : Bool :=
  envelope x y 72 702 774 144 ||
  envelope x y 72 612 1080 0 ||
  envelope x y 72 572 860 128 ||
  envelope x y 72 640 786 176 ||
  envelope x y 72 630 918 96 ||
  envelope x y 72 852 720 48 ||
  envelope x y 108 648 698 192 ||
  envelope x y 72 1152 360 0

def ten (f g : Axis → Axis → Axis → Z3) : Bool :=
  check (f A A A) (g A A A) && check (f A A B) (g A A B) &&
  check (f A A C) (g A A C) && check (f A B B) (g A B B) &&
  check (f A B C) (g A B C) && check (f A C C) (g A C C) &&
  check (f B B B) (g B B B) && check (f B B C) (g B B C) &&
  check (f B C C) (g B C C) && check (f C C C) (g C C C)

def test (low : Bool) (i j k : Label) : Bool :=
  let f := sym (column low (i-j) (k-j))
  ten f (sym (quad (12,12,-12) (i-j) (k-j))) &&
    ten f (sym (quad (-12,12,-12) (i-j) (k-j)))

def pairs (low : Bool) (i : Label) : List Label → Bool
  | [] => true
  | j::l => l.all (test low i j) && pairs low i l

def triples (low : Bool) : List Label → Bool
  | [] => true
  | i::l => pairs low i l && triples low l

theorem prepend {b : Bool} {i : Label} {l : List Label}
    (h : pairs b i l = true) (t : triples b l = true) : triples b (i::l) = true := by
  rw [triples,h,t,Bool.true_and]
set_option maxHeartbeats 5000000 in
theorem false_0 : pairs false (labels false)[0]! ((labels false).drop 1) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_1 : pairs false (labels false)[1]! ((labels false).drop 2) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_2 : pairs false (labels false)[2]! ((labels false).drop 3) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_3 : pairs false (labels false)[3]! ((labels false).drop 4) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_4 : pairs false (labels false)[4]! ((labels false).drop 5) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_5 : pairs false (labels false)[5]! ((labels false).drop 6) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_6 : pairs false (labels false)[6]! ((labels false).drop 7) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_7 : pairs false (labels false)[7]! ((labels false).drop 8) = true := by decide +kernel

theorem all_false : triples false (labels false) = true := by
  exact prepend false_0 (prepend false_1 (prepend false_2 (prepend false_3 (prepend false_4 (prepend false_5 (prepend false_6 (prepend false_7 (rfl))))))))

set_option maxHeartbeats 5000000 in
theorem true_0 : pairs true (labels true)[0]! ((labels true).drop 1) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_1 : pairs true (labels true)[1]! ((labels true).drop 2) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_2 : pairs true (labels true)[2]! ((labels true).drop 3) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_3 : pairs true (labels true)[3]! ((labels true).drop 4) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_4 : pairs true (labels true)[4]! ((labels true).drop 5) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_5 : pairs true (labels true)[5]! ((labels true).drop 6) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_6 : pairs true (labels true)[6]! ((labels true).drop 7) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_7 : pairs true (labels true)[7]! ((labels true).drop 8) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_8 : pairs true (labels true)[8]! ((labels true).drop 9) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_9 : pairs true (labels true)[9]! ((labels true).drop 10) = true := by decide +kernel

theorem all_true : triples true (labels true) = true := by
  exact prepend true_0 (prepend true_1 (prepend true_2 (prepend true_3 (prepend true_4 (prepend true_5 (prepend true_6 (prepend true_7 (prepend true_8 (prepend true_9 (rfl))))))))))

open Axis

def eva (s : ℝ) (v : Z3) : ℝ :=
  v.1*(1-s)^2+v.2.1*s*(1-s)+v.2.2*s^2

def poly (s d a b c : ℝ) := d*(1-s)^3+a*s*(1-s)^2+b*s^2*(1-s)+c*s^3

theorem bound {x y : Z3} {s : ℝ} {d a b c : ℕ} (hs : 0≤ s) (hu : s≤1)
    (h : envelope x y d a b c = true)
    (e : poly s d a b c ≤ 222) :
    15*|val s x|+|eva s y|≤288*222 := by
  simp only [envelope,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := h
  have k (u v : ℤ) (n : ℕ) (h : 15*u.natAbs+v.natAbs≤288*n) :
      15*|(u:ℝ)|+|(v:ℝ)|≤288*n := by
    exact_mod_cast (show 15*|u|+|v|≤288*(n:ℤ) by simp only [abs_eq_max_neg];omega)
  have d₀ : |(y.1:ℝ)|≤288*d := by exact_mod_cast (show |y.1|≤288*(d:ℤ) by simp only [abs_eq_max_neg];omega)
  have d₁ := k _ _ a h₁
  have d₂ := k _ _ b h₂
  have d₃ := k _ _ c h₃
  push_cast at d₁ d₂
  let z := 1-s
  have hz : 0≤z := by unfold z;linarith
  have v (p q r u : ℝ) : |p+q+r+u| ≤ |p|+|q|+|r|+|u| := by
    linarith only [abs_add_le p q,abs_add_le (p+q) r,abs_add_le (p+q+r) u]
  have u : |val s x| ≤ |(x.1:ℝ)| *(s*z^2)+|(x.2.1:ℝ)| *(s^2*z)+|(x.2.2:ℝ)| *s^3 := by
    have p := v (x.1*(s*z^2)) (x.2.1*(s^2*z)) (x.2.2*s^3) 0
    simp only [add_zero,abs_zero,abs_mul,abs_pow,abs_of_nonneg hs,abs_of_nonneg hz] at p
    convert p using 2
    unfold val cubic z
    ring
  have w := v (y.1*z^3) (((y.1:ℝ)+y.2.1)*(s*z^2))
    (((y.2.1:ℝ)+y.2.2)*(s^2*z)) (y.2.2*s^3)
  rw [show y.1*z^3+((y.1:ℝ)+y.2.1)*(s*z^2)+((y.2.1:ℝ)+y.2.2)*(s^2*z)+y.2.2*s^3 =
      eva s y by unfold eva z;ring] at w
  simp only [abs_mul,abs_pow,abs_of_nonneg hs,abs_of_nonneg hz] at w
  unfold poly at e
  change d*z^3+a*s*z^2+b*s^2*z+c*s^3≤222 at e
  linarith only [e,u,w,mul_le_mul_of_nonneg_right d₀ (show 0≤z^3 by positivity),
    mul_le_mul_of_nonneg_right d₁ (show 0≤ s*z^2 by positivity),
    mul_le_mul_of_nonneg_right d₂ (show 0≤ s^2*z by positivity),
    mul_le_mul_of_nonneg_right d₃ (show 0≤ s^3 by positivity)]

theorem point {x y : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (h : check x y = true) : 15*|val s x|+|eva s y| ≤ 288*222 := by
  simp only [check,Bool.or_eq_true] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h
  · apply bound hs hu h
    have h := cubic_certificate 486 558 72 150 (0/100) (41399/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 396 864 (-72) 150 (53/100) (50039/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 356 644 56 150 (42/100) (26287/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 424 570 104 150 (34/100) (30655/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 414 702 24 150 (46/100) (36887/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 636 504 (-24) 150 (7/100) (64487/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 324 374 84 114 (0/100) (23999/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 936 144 (-72) 150 (29/100) (59039/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]

theorem eva_add (s : ℝ) (x y : Z3) : eva s (x+y)=eva s x+eva s y := by
  simp only [eva,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem qeval (p : Z3) (s : ℝ) (u v : Label) (i j k : Axis) :
    eva s (quad p u v i j k) = detR (real3 p) (node u s j) (node v s k) := by
  simp only [eva,quad,Int.cast_add,det_cast,node,detR,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem expand (p : Z3) (s x y z : ℝ) (u v : Label) (eq : x+y+z=1) :
    blend x y z (fun i j k => eva s (sym (quad p u v) i j k)) =
      6 * detR (real3 p) (mix x y z (node u s)) (mix x y z (node v s)) := by
  have e : real3 p = mix x y z (fun _ => real3 p) := by
    ext <;> simp only [mix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      first | linear_combination -(real3 p).1*eq | linear_combination -(real3 p).2.1*eq |
        linear_combination -(real3 p).2.2*eq
  conv_rhs => rw [e,det_mix1]
  simp only [det_mix2,det_mix3,scalarMix,blend,sym,eva_add,qeval]
  ring

theorem total {x y z s : ℝ} {f g : Axis → Axis → Axis → Z3}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (q : ten f g=true) :
    15*|blend x y z (fun i j k => val s (f i j k))|+
      |blend x y z (fun i j k => eva s (g i j k))| ≤ 288*222 := by
  simp only [ten,Bool.and_eq_true] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,m⟩,n⟩,o⟩,p⟩,r⟩ := q
  have h {u v : Z3} (h : check u v=true) (k : ℝ) (h₁ : 0≤k) :
      15*|k*val s u|+|k*eva s v|≤k*(288*222) := by
    rw [abs_mul,abs_mul,abs_of_nonneg h₁]
    linarith only [mul_le_mul_of_nonneg_left (point hs hu h) h₁]
  have k₁ := h a (x^3) (by positivity)
  have k₂ := h b (3*x^2*y) (by positivity)
  have k₃ := h c (3*x^2*z) (by positivity)
  have k₄ := h d (3*y^2*x) (by positivity)
  have k₅ := h e (6*x*y*z) (by positivity)
  have k₆ := h m (3*z^2*x) (by positivity)
  have k₇ := h n (y^3) (by positivity)
  have k₈ := h o (3*y^2*z) (by positivity)
  have k₉ := h p (3*z^2*y) (by positivity)
  have k₀ := h r (z^3) (by positivity)
  have bound (F : Axis → Axis → Axis → ℝ) :
      |blend x y z F|≤blend x y z (fun i j k => |F i j k|) := by
    unfold blend
    repeat' first | apply le_trans (abs_add_le _ _); apply add_le_add | rw [abs_mul,abs_of_nonneg (by positivity)]
  have b₁ := bound (fun i j k => val s (f i j k))
  have b₂ := bound (fun i j k => eva s (g i j k))
  simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz,
    abs_of_nonneg (show (0:ℝ)≤3 by norm_num),abs_of_nonneg (show (0:ℝ)≤6 by norm_num),abs_pow] at k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₀
  unfold blend at *
  linarith only [k₁,k₂,k₃,k₄,k₅,k₆,k₇,k₈,k₉,k₀,b₁,b₂,congrArg (fun t : ℝ => t^3) eq]

theorem reorder {low : Bool} {l : List Label} {R : Label → Label → Label → Prop}
    (rep : ∀ i j, R i j j) (flip : ∀ i j k, R i j k → R i k j)
    (swap : ∀ i j k, R i j k → R j i k)
    (go : ∀ i j k, test low i j k = true → R i j k)
    (good : triples low l = true) :
    ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, R i j k := by
  have step {i : Label} {l : List Label} (q : pairs low i l=true) :
      ∀ j ∈ l, ∀ k ∈ l, R i j k := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [pairs,Bool.and_eq_true,List.all_eq_true] at q
      intro j hj k hk
      rcases List.mem_cons.mp hj with rfl|hj <;> rcases List.mem_cons.mp hk with h|hk
      · subst k; exact rep _ _
      · exact go _ _ _ (q.1 k hk)
      · subst k; exact flip _ _ _ (go _ _ _ (q.1 j hj))
      · exact ih q.2 j hj k hk
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [triples,Bool.and_eq_true] at good
    have a (j k : Label) (hj : j∈x::l) (hk : k∈x::l) : R x j k := by
      rcases List.mem_cons.mp hj with h|hj
      · subst j; exact flip _ _ _ (swap _ _ _ (rep k x))
      rcases List.mem_cons.mp hk with h|hk
      · subst k; exact swap _ _ _ (rep j x)
      exact step good.1 j hj k hk
    intro i hi j hj k hk
    rcases List.mem_cons.mp hi with h|hi
    · subst i; exact a j k hj hk
    rcases List.mem_cons.mp hj with h|hj
    · subst j; exact swap _ _ _ (a i k (List.mem_cons_of_mem _ hi) hk)
    rcases List.mem_cons.mp hk with h|hk
    · subst k; exact flip _ _ _ (swap _ _ _ (a i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj)))
    exact ih good.2 i hi j hj k hk

theorem vertices {low : Bool} {s x y z : ℝ}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (p : Z3) (hp : p=(12,12,-12) ∨ p=(-12,12,-12)) :
    let X := sample s x y z
    let P := middle low s x y z
    ∀ i ∈ labels low, ∀ j ∈ labels low, ∀ k ∈ labels low,
      15*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤10656 := by
  intro X P
  have flip (Q a b c : R3) : |detR Q (a-b) (c-b)|=|detR Q (a-c) (b-c)| := by
    rw [show detR Q (a-b) (c-b)= -detR Q (a-c) (b-c) by
      simp only [detR,Prod.fst_sub,Prod.snd_sub];ring,abs_neg]
  have swap (Q a b c : R3) : |detR Q (a-b) (c-b)|=|detR Q (b-a) (c-a)| := by
    rw [show detR Q (a-b) (c-b)= -detR Q (b-a) (c-a) by
      simp only [detR,Prod.fst_sub,Prod.snd_sub];ring,abs_neg]
  refine reorder (low:=low) (l:=labels low) (R:=fun i j k =>
    15*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤10656)
    ?_ ?_ ?_ ?_ ?_
  · intro i j; norm_num [detR]
  · intro i j k h; rwa [flip P,flip (real3 p)] at h
  · intro i j k h; rwa [swap P,swap (real3 p)] at h
  · intro i j k h
    have v : ten (sym (column low (i-j) (k-j))) (sym (quad p (i-j) (k-j))) = true := by
      rcases hp with rfl|rfl
      · exact (Bool.and_eq_true_iff.mp h).1
      · exact (Bool.and_eq_true_iff.mp h).2
    have r := total hs hu hx hy hz eq v
    rw [expansion,expand _ _ _ _ _ _ _ eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)] at r
    unfold X P middle
    rw [sub_sample,sub_sample]
    linarith only [r]
  · cases low
    · exact all_false
    · exact all_true

theorem average {low : Bool} {s x y z : ℝ} (U V W : Law low)
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (p : Z3) (hp : p=(12,12,-12) ∨ p=(-12,12,-12)) :
    let X := sample s x y z
    let P := middle low s x y z
    let A := U.bary X-V.bary X
    let B := W.bary X-V.bary X
    15*detR P A B+|detR (real3 p) A B|≤10656 := by
  intro X P A B
  have aux (w : ℝ) (hw : w=1 ∨ w= -1) :
      15*detR P A B-w*detR (real3 p) A B≤10656 := by
    unfold A B
    rw [← U.tri_det,← U.tri_det,← U.triLeft,← U.triLeft,← U.triSub,
      ← U.triConst V W 10656]
    apply U.monotri
    intro i hi j hj k hk
    have r := vertices hs hu hx hy hz eq p hp i hi j hj k hk
    change 15*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤10656 at r
    rcases hw with rfl|rfl <;> linarith only [r,le_abs_self (detR P (X i-X j) (X k-X j)),
      le_abs_self (detR (real3 p) (X i-X j) (X k-X j)),neg_le_abs (detR (real3 p) (X i-X j) (X k-X j))]
  rw [abs_eq_max_neg,add_max,max_le_iff]
  constructor <;> linarith only [aux 1 (Or.inl rfl),aux (-1) (Or.inr rfl)]

theorem scale {s : ℝ} {A B : R3} {E W : Z3} (h : s • A=(24:ℝ) • real3 E)
    (k : s • B=(24:ℝ) • real3 W) (p : Z3) :
    s^2*|detR (real3 p) A B|=576*|(detZ p E W:ℝ)| := by
  have t (r : ℝ) (X Y : R3) :
      detR (real3 p) (r • X) (r • Y)=r^2*detR (real3 p) X Y := by
    simp only [detR,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [det_cast,← abs_of_nonneg (sq_nonneg s),← abs_mul,← t,h,k,t,abs_mul]
  norm_num

theorem normal_charge {a b c : ℤ} {E W : Z3} (ap : 0<a) (ha : a<b) (hb : b< c)
    (p : List.Perm (magnitudes (normal E W)) [a,b,c]) :
    ∃ q : Z3, (q=(12,12,-12) ∨ q=(-12,12,-12)) ∧
      12*|a+b-c|≤|detZ q E W| := by
  let x := (normal E W).1
  let y := (normal E W).2.1
  let z := (normal E W).2.2
  have u : |a+b-c|≤|x|+|z-y| := by
    refine le_trans (b:=a+c-b) (by rw [abs_le];omega) ?_
    have h : a∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
    have i : b∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
    have j : c∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h i j
    have m := abs_sub_abs_le_abs_sub z y
    have n := abs_sub_abs_le_abs_sub y z
    rw [abs_sub_comm y z] at n
    have w := abs_nonneg (z-y)
    omega
  have e : detZ (12,12,-12) E W=12*x+12*y-12*z := by
    simp only [detZ,x,y,z,normal];ring
  have f : detZ (-12,12,-12) E W= -12*x+12*y-12*z := by
    simp only [detZ,x,y,z,normal];ring
  by_cases h : 12*|a+b-c|≤|detZ (12,12,-12) E W|
  · exact ⟨_,Or.inl rfl,h⟩
  refine ⟨_,Or.inr rfl,?_⟩
  rw [e] at h
  rw [f]
  simp only [abs_eq_max_neg] at u h ⊢
  omega

theorem charge {n : ℕ} {a b c τ : ℤ} (ht : highAt n a b c τ) (rem : remaining n a b c) :
    90*τ*(2*(n:ℤ)+3)^2+24000000*|a+b-c|≤37000000*(2*(n:ℤ)+3)^2 := by
  obtain ⟨i,j,k,h₁,h₂,h₃,p⟩ := sorted_pose ht rem
  obtain ⟨A,B,C,g,h⟩ := oriented_pose p
  obtain ⟨low,s,x,y,z,hs,hu,hx,hy,hz,eq,e⟩ := split_direction h₁ h₂ h₃ (psize g.1)
  obtain ⟨U,V,W,u,v,w,_,_⟩ :=
    all_displacements hs hu hx hy hz eq e g.1 g.2.1 g.2.2.1
  obtain ⟨E,F,r,l,m⟩ := g.2.2.2.2.2
  obtain ⟨q,choice,mag⟩ := normal_charge rem.1 rem.2.1 rem.2.2.1 m
  have j₀ := average U V W hs hu hx hy hz eq q choice
  dsimp only at j₀
  rw [u,v,w,← e] at j₀
  have t := scale r l q
  have sc : 12*|(a:ℝ)+b-c|≤|(detZ q E F:ℝ)| := by exact_mod_cast mag
  have pos := sq_nonneg (2*(n:ℝ)+3)
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  linarith only [mul_le_mul_of_nonneg_left j₀ pos,mul_le_mul_of_nonneg_left h pos,t,sc]

theorem charged {n : ℕ} {a b c : ℤ} (rem : remaining n a b c) :
    let N := 2*(n:ℤ)+3
    let T := (target n:ℤ)+1
    720000000*T+24000000*(N-15)*|a+b-c| ≤ 37000090*N^3 := by
  intro N T
  let H := 4000000*(2*T-|a+b-c|)
  have pos : 0<N := by unfold N;omega
  have h := pow_pos pos 3
  let τ := H/N^3
  have d : τ*N^3≤H := Int.ediv_mul_le _ h.ne'
  have v : H < (τ+1)*N^3 := by
    rw [add_mul,one_mul]
    have k := Int.emod_lt_of_pos H h
    have z := Int.emod_add_mul_ediv H (N^3)
    change H < H/N^3*N^3+N^3
    linarith only [k,z]
  have k := charge (τ:=τ) d rem
  change 90*τ*N^2+24000000*|a+b-c|≤37000000*N^2 at k
  unfold H at v
  linarith only [v,mul_le_mul_of_nonneg_right k pos.le]

theorem from_floor {n : ℕ} {a b c u : ℤ} (rem : remaining n a b c)
    (hn : 15<2*(n:ℤ)+3)
    (h : (90*u*(2*(n:ℤ)+3-15)+37000090*15)*(2*(n:ℤ)+3)^2 ≤
      720000000*((target n:ℤ)+1)) :
    highAt n a b c u := by
  have p := charged rem
  dsimp only at p
  have v : 0<2*(n:ℤ)+3 := by omega
  unfold highAt
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  linarith only [p,mul_le_mul_of_nonneg_right h v.le]

theorem grid_compare {n : ℕ} {h : ℤ} (ht : 100≤(n:ℤ)+1)
    (hl : 68*((n:ℤ)+1)≤100*h) (hu : 100*h≤100*((n:ℤ)+1)) :
    G8 ((n:ℤ)+1) h ≤ 8*((target n:ℤ)+1)+12*((n:ℤ)+1) := by
  let t := (n:ℤ)+1
  let m := (h-3)/4
  let d := h-(4*m+3)
  have p : 0≤d ∧ d≤3 := by unfold d m; omega
  have bd (i : ℤ) (u : m≤ i) (v : i≤ m+1) :
      G8 t (4*i+3) ≤ 8*((target n:ℤ)+1)-4*(t+1) := by
    have g : (P n i.toNat).toNat≤target n :=
      Finset.le_sup (f:=fun j : ℕ => (P n j).toNat) (Finset.mem_range.mpr (by unfold m at *; omega))
    rw [Int.toNat_of_nonneg (by unfold m at *;omega : 0≤ i)] at g
    have b : P n i≤(target n:ℤ) := by omega
    rw [show G8 t (4*i+3)=8*(P n i+1)-4*(t+1) by unfold G8 P t;ring]
    linarith
  have left := mul_le_mul_of_nonneg_left (bd m le_rfl (by omega)) (show 0≤4-d by omega)
  have right := mul_le_mul_of_nonneg_left (bd (m+1) (by omega) le_rfl) p.1
  have e : 4*G8 t h=(4-d)*G8 t (4*m+3)+d*G8 t (4*(m+1)+3)+
      4*(d*(4-d))*(6*t-6-3*h+2*d) := by unfold G8 d; ring
  have j := mul_le_mul (show d*(4-d)≤4 by nlinarith [sq_nonneg (d-2)])
    (show 6*t-6-3*h+2*d≤4*t by unfold t; omega)
    (by unfold t;omega) (by decide)
  change G8 t h≤8*((target n:ℤ)+1)+12*t
  linarith only [e,j,left,right]

theorem floor_poly {t h : ℤ} (ht : 100≤t) (hp : 169*t-200≤200*h) (hq : 200*h≤169*t) :
    30792*t^3-5000*t^2 ≤ 10000*(G8 t h-12*t) := by
  let j := 169*t-200*h
  have hj : 0≤j := by unfold j; omega
  have hj' : j≤200 := by unfold j; omega
  have j₂ : j^2≤40000 := by nlinarith
  have j₃ : j^3≤8000000 := by
    rw [pow_succ]
    exact mul_le_mul j₂ hj' hj (by decide)
  have big := mul_le_mul_of_nonneg_left ht (show 0≤t by omega)
  have eq : 8000000*G8 t h=(169*t-j)*(631*t+j-600)*(231*t+j+200) := by
    unfold G8 j
    ring
  have u := mul_le_mul_of_nonneg_right hj' (sq_nonneg t)
  have v := mul_le_mul_of_nonneg_right j₂ (show 0≤t by omega)
  have w := mul_le_mul_of_nonneg_right hj' (show 0≤t by omega)
  linarith only [eq,u,v,w,j₃,hj,big,ht,pow_nonneg (show 0≤t by omega) 3,sq_nonneg j]

theorem target_floor {n : ℕ} (ht : 100≤(n:ℤ)+1) :
    let t := (n:ℤ)+1
    30792*t^3-5000*t^2≤80000*((target n:ℤ)+1) := by
  intro t
  let h := 169*t/200
  have hs : 100≤t := ht
  have a := floor_poly (h:=h) hs (by unfold h; omega) (by unfold h; omega)
  have u := grid_compare (h:=h) ht (by unfold h t; omega) (by unfold h t; omega)
  unfold t at *
  linarith only [a,u]

theorem start100 {n : ℕ} {a b c : ℤ} (ht : 100≤(n:ℤ)+1)
    (rem : remaining n a b c) : highAt n a b c 375850 := by
  apply from_floor rem (by omega)
  have h := target_floor ht
  dsimp only at h
  have u := mul_le_mul_of_nonneg_left ht (show 0≤(n:ℤ)+1 by omega)
  have v := mul_le_mul_of_nonneg_left ht (sq_nonneg ((n:ℤ)+1))
  linarith only [h,u,v,ht]

theorem start80 {n : ℕ} {a b c : ℤ} (ht : 80≤(n:ℤ)+1)
    (rem : remaining n a b c) : highAt n a b c 373850 := by
  by_cases hs : 100≤(n:ℤ)+1
  · have e := start100 hs rem
    unfold highAt at *
    linarith only [e,pow_nonneg (show 0≤2*(n:ℤ)+3 by omega) 3]
  apply from_floor rem (by omega)
  have u : 79≤n := by omega
  have v : n≤98 := by omega
  interval_cases n <;> decide +kernel

theorem start60 {n : ℕ} {a b c : ℤ} (ht : 60≤(n:ℤ)+1)
    (rem : remaining n a b c) : highAt n a b c 369800 := by
  by_cases hs : 80≤(n:ℤ)+1
  · have e := start80 hs rem
    unfold highAt at *
    linarith only [e,pow_nonneg (show 0≤2*(n:ℤ)+3 by omega) 3]
  apply from_floor rem (by omega)
  have u : 59≤n := by omega
  have v : n≤78 := by omega
  interval_cases n <;> decide +kernel

end Tilt

theorem integrated_cap {x y z τ β : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (eq : x+y+z=1) (hτ : 0≤τ) (hb : 0≤β) (ub : β≤1)
    (g : 34000*y+45000*z+τ*x^3+((87000-τ)*x^3+240000*x*x*(y+z))*β ≤ 15101) :
    τ≤16500 ∧ 87000*β ≤ 15101 := by
  have h := mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr ub)
  have f := mul_nonneg (pow_nonneg hx 3) hb
  have m := mul_nonneg (mul_nonneg (sq_nonneg x) (add_nonneg hy hz)) hb
  constructor
  · by_contra! e
    have r := mul_nonneg (sq_nonneg (x-828/1000)) (show 0≤x+2*(828/1000) by linarith)
    linarith only [g,m,eq,hx,hy,hz,f,mul_le_mul_of_nonneg_right e.le h,r]
  have l : 34000*(1-x)+(87000*x^3+240000*x*x*(1-x))*β ≤ 15101 := by
    rw [show 1-x=y+z by linarith]
    linarith only [g,mul_nonneg hτ h,hz]
  have p : 0≤87000*x^3+240000*x*x*(1-x) := by
    have q : 0≤1-x := by linarith
    positivity
  have a : 555/1000≤x := by linarith only [l,mul_nonneg p hb]
  have b : 87000-90000*(1-x)≤87000*x^3+240000*x*x*(1-x) := by
    have k : 0≤3000-87000*x+153000*x^2 := by
      linarith only [sq_nonneg (x-555/1000),a]
    linarith only [mul_nonneg (show 0≤1-x by linarith) k]
  by_contra! bad
  linarith only [l,b,mul_lt_mul_of_pos_left bad (show 0<87000*x^3+240000*x*x*(1-x) by linarith),show x≤1 by linarith]

theorem s_range {s : ℝ} (hs : 0≤ s) (high : 368401≤1000000*(s-s^3)) :
    475/1000≤ s ∧ s≤674/1000 := by
  have tangent (d : ℝ) (hd : 0≤d) := mul_nonneg (sq_nonneg (s-d)) (show 0≤ s+2*d by linarith)
  constructor
  · linarith only [high,tangent (475/1000) (by norm_num)]
  · linarith only [high,tangent (674/1000) (by norm_num)]

def controlled {low : Bool} (s x y z : ℝ) (U V W : Law low) : Prop :=
  475/1000≤ s ∧ s≤674/1000 ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧ x+y+z=1 ∧
    34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 15101 ∧ tax s≤16500 ∧ 87000*U.beta V W≤15101

theorem pin {n : ℕ} {a b c : ℤ} (ht : highAt n a b c 369800) (rem : remaining n a b c) :
    ∃ (low : Bool) (s x y z : ℝ) (U V W : Law low),
      let X := sample s x y z
      controlled s x y z U V W ∧
      pose 369800 n a b c (middle low s x y z) (U.bary X) (V.bary X) (W.bary X) := by
  obtain ⟨i,j,k,h₁,h₂,h₃,p⟩ := sorted_pose ht rem
  obtain ⟨A,B,C,g,h⟩ := oriented_pose p
  obtain ⟨low,s,x,y,z,hs,hu,hx,hy,hz,eq,e⟩ := split_direction h₁ h₂ h₃ (psize g.1)
  obtain ⟨U,V,W,a₁,a₂,a₃,b₁,b₂⟩ :=
    all_displacements hs hu hx hy hz eq e g.1 g.2.1 g.2.2.1
  norm_num only [Int.cast_ofNat] at h
  have cost : 34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 15101 :=
    by linarith only [h,b₂]
  have b : U.beta V W ≤ 1 := by
    unfold Law.beta
    rw [← U.triConst V W 1]
    apply Law.monotri
    intro i _ j _ k _
    unfold fails; split <;> norm_num
  have q := integrated_cap hx hy hz eq (show 0≤tax s by unfold tax;linarith [special_cap hs hu])
    (U.beta_nn V W) b cost
  obtain ⟨sl,su⟩ := s_range hs (by unfold tax at q; linarith only [q.1])
  refine ⟨low,s,x,y,z,U,V,W,⟨sl,su,hx,hy,hz,eq,cost,q⟩,?_⟩
  rw [a₁,a₂,a₃,← e]
  exact g

namespace Law
variable {low : Bool} (U V W : Law low)
theorem choose_wide (small : U.beta V W≤174/1000) :
    ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low,
      good (code i) (code j) (code k)=true ∧
      U.missingMass i+V.missingMass j+W.missingMass k≤4*U.beta V W := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := U.select V W (U.pay V W)
  rw [total_pay] at h
  unfold pay at h
  change _ ≤ 4*U.beta V W at h
  have pos (i j k : Label) : 0≤fails i j k := by unfold fails; split <;> norm_num
  have g : good (code i) (code j) (code k)=true := by
    by_contra no
    have f : fails i j k=1 := if_neg no
    linarith only [small,f,h,U.nn_avg (fun p _ => pos p j k),
      V.nn_avg (fun p _ => pos i p k),W.nn_avg (fun p _ => pos i j p)]
  have u (p : Label) : fails i p k=mismatch j p := by
    rw [fail_cycle]
    exact single_fail (by rwa [← good_cycle]) p
  have v (p : Label) : fails i j p=mismatch k p := by
    rw [← fail_cycle]
    exact single_fail (by rwa [good_cycle]) p
  have z : fails i j k=0 := if_pos g
  refine ⟨i,hi,j,hj,k,hk,g,?_⟩
  rw [z,zero_add] at h
  change U.avg (fun p => fails p j k)+V.avg (fun p => fails i p k)+
    W.avg (fun p => fails i j p)≤4*U.beta V W at h
  simp only [single_fail g,u,v] at h
  exact h

end Law

theorem mass_cap {a b c β : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤ c)
    (small : 87000*β≤15101) (p : a+b+c≤4*β)
    (h : a+b+c-2*(a*b+b*c+c*a)≤β) : a+b+c≤201/1000 ∧ 86*(a+b+c)≤100*β := by
  let u := a+b+c
  have g : 3*u-2*u^2≤3*β := by
    unfold u
    linarith only [h,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have p₀ : 0≤u := by unfold u; linarith
  have p₁ : u≤696/1000 := by unfold u; linarith
  have w : u≤201/1000 := by
    by_contra! z
    linarith only [g,small,z,mul_nonneg (sub_nonneg.mpr z.le) (sub_nonneg.mpr p₁)]
  exact ⟨w,by change 86*u≤100*β;linarith only [g,p₀,mul_le_mul_of_nonneg_left w p₀]⟩

theorem first_pose {n : ℕ} {a b c : ℤ} (ht : 60≤(n:ℤ)+1) (rem : remaining n a b c) :
    ∃ (low : Bool) (s x y z : ℝ) (U V W : Law low),
      let X := sample s x y z
      controlled s x y z U V W ∧
      pose 369800 n a b c (middle low s x y z) (U.bary X) (V.bary X) (W.bary X) ∧
      ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low,
        good (code i) (code j) (code k)=true ∧
        U.missingMass i+V.missingMass j+W.missingMass k≤201/1000 ∧
        86*(U.missingMass i+V.missingMass j+W.missingMass k)≤100*U.beta V W := by
  obtain ⟨low,s,x,y,z,U,V,W,h,p⟩ := pin (Tilt.start60 ht rem) rem
  refine ⟨low,s,x,y,z,U,V,W,h,p,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := h
  obtain ⟨i,hi,j,hj,k,hk,g,r⟩ := U.choose_wide V W (by linarith)
  exact ⟨i,hi,j,hj,k,hk,g,mass_cap (U.mass_nn i) (V.mass_nn j) (W.mass_nn k) b r (U.second_bound V W g)⟩

theorem broad_cost {A x τ β : ℝ} (hx : 0≤x) (ux : x≤1) (ha : 34000*(1-x)≤A)
    (ht : 0≤τ) (hb : 0≤β) (ub : 87000*β≤15101)
    (g : A+τ*x^3+((87000-τ)*x^3+240000*x*x*(1-x))*β≤15101) :
    A+70000*β+27/100*τ≤16000 := by
  have hn := pow_nonneg hx 3
  have l : A+826/1000*τ*x^3+(87000*x^3+240000*x*x*(1-x))*β ≤ 15101 := by
    linarith only [g,mul_le_mul_of_nonneg_right ub (mul_nonneg ht hn),mul_nonneg ht hn]
  let C := 87000*x^3+240000*x*x*(1-x)
  change A+826/1000*τ*x^3+C*β≤15101 at l
  have p : 0≤C := by
    have q := sub_nonneg.mpr ux
    unfold C
    positivity
  have a : A≤15101 := by linarith only [l,mul_nonneg p hb,mul_nonneg ht hn]
  have b : 555/1000≤x := by linarith only [a,ha]
  have c : 87000-90000*A/34000 ≤ C := by
    have k : 0≤3000-87000*x+153000*x^2 := by
      linarith only [sq_nonneg (x-555/1000),b]
    unfold C
    linarith only [mul_nonneg (sub_nonneg.mpr ux) k,ha]
  have pos : 0≤16000-A := by linarith
  have r : 70000*(15101-A)≤(16000-A)*C := by
    linarith only [mul_le_mul_of_nonneg_left c pos,sq_nonneg (A-(100900/9)),a]
  have m : 27/100*(15101-A)≤(16000-A)*(826/1000*x^3) := by
    have h := mul_nonneg (sq_nonneg (x-618/1000)) (show 0≤x+2*(618/1000) by linarith)
    have v : 3*(618/1000)^2*(1-A/34000)-2*(618/1000)^3≤x^3 := by linarith only [h,ha]
    linarith only [mul_le_mul_of_nonneg_left v pos,sq_nonneg (A-(57599779932/4381517)),a,ha,ux]
  rcases eq_or_lt_of_le a with e|e
  · have j : 0<x^3 := pow_pos (by linarith) 3
    have k : 0<C := by linarith
    have h := (mul_eq_zero.mp (show τ*x^3=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_right j.ne'
    have u := (mul_eq_zero.mp (show C*β=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_left k.ne'
    linarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left l pos,mul_le_mul_of_nonneg_right r hb,mul_le_mul_of_nonneg_right m ht]

theorem budget60 {low : Bool} {s x y z m : ℝ} {U V W : Law low}
    (h : controlled s x y z U V W) (w : 86*m≤100*U.beta V W) :
    34000*y+45000*z+60200*m+27/100*tax s≤16000 := by
  obtain ⟨sl,su,hx,hy,hz,eq,g,_,ub⟩ := h
  have a := broad_cost (x:=x) (A:=34000*y+45000*z) (τ:=tax s) hx (by linarith) (by linarith)
    (by unfold tax;linarith [special_cap (s:=s) (by linarith) (by linarith)])
    (U.beta_nn V W) ub (by rw [show 1-x=y+z by linarith]; exact g)
  linarith only [w,a]

namespace Dual
open Axis

def quad (p : Z3) (u v : Label) (_ j k : Axis) : Z3 :=
  (detZ p u.1 v.1, detZ p u.1 (tip v k) + detZ p (tip u j) v.1, detZ p (tip u j) (tip v k))

def envelope (x y : Z3) (d a b c : ℕ) : Bool :=
  decide (y.1.natAbs ≤ 288*d) &&
  decide (10*x.1.natAbs+(y.1+y.2.1).natAbs ≤ 288*a) &&
  decide (10*x.2.1.natAbs+(y.2.1+y.2.2).natAbs ≤ 288*b) &&
  decide (10*x.2.2.natAbs+y.2.2.natAbs ≤ 288*c)

def check (x y : Z3) : Bool :=
  envelope x y 72 372 454 132 ||
  envelope x y 36 486 408 132 ||
  envelope x y 0 720 240 0 ||
  envelope x y 0 516 480 33 ||
  envelope x y 0 414 531 99 ||
  envelope x y 0 368 501 121 ||
  envelope x y 0 366 612 66 ||
  envelope x y 0 360 720 0 ||
  envelope x y 0 324 572 88 ||
  envelope x y 0 288 460 132

def ten (f g : Axis → Axis → Axis → Z3) : Bool :=
  check (f A A A) (g A A A) && check (f A A B) (g A A B) &&
  check (f A A C) (g A A C) && check (f A B B) (g A B B) &&
  check (f A B C) (g A B C) && check (f A C C) (g A C C) &&
  check (f B B B) (g B B B) && check (f B B C) (g B B C) &&
  check (f B C C) (g B C C) && check (f C C C) (g C C C)

def test (low : Bool) (i j k : Label) : Bool :=
  let f := sym (column low (i-j) (k-j))
  ten f (sym (quad (12,0,0) (i-j) (k-j)))

def pairs (low : Bool) (i : Label) : List Label → Bool
  | [] => true
  | j::l => l.all (test low i j) && pairs low i l

def triples (low : Bool) : List Label → Bool
  | [] => true
  | i::l => pairs low i l && triples low l

theorem prepend {b : Bool} {i : Label} {l : List Label}
    (h : pairs b i l = true) (t : triples b l = true) : triples b (i::l) = true := by
  rw [triples,h,t,Bool.true_and]
set_option maxHeartbeats 5000000 in
theorem false_0 : pairs false (labels false)[0]! ((labels false).drop 1) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_1 : pairs false (labels false)[1]! ((labels false).drop 2) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_2 : pairs false (labels false)[2]! ((labels false).drop 3) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_3 : pairs false (labels false)[3]! ((labels false).drop 4) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_4 : pairs false (labels false)[4]! ((labels false).drop 5) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_5 : pairs false (labels false)[5]! ((labels false).drop 6) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_6 : pairs false (labels false)[6]! ((labels false).drop 7) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem false_7 : pairs false (labels false)[7]! ((labels false).drop 8) = true := by decide +kernel

theorem all_false : triples false (labels false) = true := by
  exact prepend false_0 (prepend false_1 (prepend false_2 (prepend false_3 (prepend false_4 (prepend false_5 (prepend false_6 (prepend false_7 (rfl))))))))

set_option maxHeartbeats 5000000 in
theorem true_0 : pairs true (labels true)[0]! ((labels true).drop 1) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_1 : pairs true (labels true)[1]! ((labels true).drop 2) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_2 : pairs true (labels true)[2]! ((labels true).drop 3) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_3 : pairs true (labels true)[3]! ((labels true).drop 4) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_4 : pairs true (labels true)[4]! ((labels true).drop 5) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_5 : pairs true (labels true)[5]! ((labels true).drop 6) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_6 : pairs true (labels true)[6]! ((labels true).drop 7) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_7 : pairs true (labels true)[7]! ((labels true).drop 8) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_8 : pairs true (labels true)[8]! ((labels true).drop 9) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem true_9 : pairs true (labels true)[9]! ((labels true).drop 10) = true := by decide +kernel

theorem all_true : triples true (labels true) = true := by
  exact prepend true_0 (prepend true_1 (prepend true_2 (prepend true_3 (prepend true_4 (prepend true_5 (prepend true_6 (prepend true_7 (prepend true_8 (prepend true_9 (rfl))))))))))

open Axis

def eva (s : ℝ) (v : Z3) : ℝ :=
  v.1*(1-s)^2+v.2.1*s*(1-s)+v.2.2*s^2

def poly (s d a b c : ℝ) := d*(1-s)^3+a*s*(1-s)^2+b*s^2*(1-s)+c*s^3

theorem bound {x y : Z3} {s : ℝ} {d a b c : ℕ} (hs : 0≤ s) (hu : s≤1)
    (h : envelope x y d a b c = true)
    (e : poly s d a b c ≤ 139) :
    10*|val s x|+|eva s y|≤288*139 := by
  simp only [envelope,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := h
  have k (u v : ℤ) (n : ℕ) (h : 10*u.natAbs+v.natAbs≤288*n) :
      10*|(u:ℝ)|+|(v:ℝ)|≤288*n := by
    exact_mod_cast (show 10*|u|+|v|≤288*(n:ℤ) by simp only [abs_eq_max_neg];omega)
  have d₀ : |(y.1:ℝ)|≤288*d := by exact_mod_cast (show |y.1|≤288*(d:ℤ) by simp only [abs_eq_max_neg];omega)
  have d₁ := k _ _ a h₁
  have d₂ := k _ _ b h₂
  have d₃ := k _ _ c h₃
  push_cast at d₁ d₂
  let z := 1-s
  have hz : 0≤z := by unfold z;linarith
  have v (p q r u : ℝ) : |p+q+r+u| ≤ |p|+|q|+|r|+|u| := by
    linarith only [abs_add_le p q,abs_add_le (p+q) r,abs_add_le (p+q+r) u]
  have u : |val s x| ≤ |(x.1:ℝ)| *(s*z^2)+|(x.2.1:ℝ)| *(s^2*z)+|(x.2.2:ℝ)| *s^3 := by
    have p := v (x.1*(s*z^2)) (x.2.1*(s^2*z)) (x.2.2*s^3) 0
    simp only [add_zero,abs_zero,abs_mul,abs_pow,abs_of_nonneg hs,abs_of_nonneg hz] at p
    convert p using 2
    unfold val cubic z
    ring
  have w := v (y.1*z^3) (((y.1:ℝ)+y.2.1)*(s*z^2))
    (((y.2.1:ℝ)+y.2.2)*(s^2*z)) (y.2.2*s^3)
  rw [show y.1*z^3+((y.1:ℝ)+y.2.1)*(s*z^2)+((y.2.1:ℝ)+y.2.2)*(s^2*z)+y.2.2*s^3 =
      eva s y by unfold eva z;ring] at w
  simp only [abs_mul,abs_pow,abs_of_nonneg hs,abs_of_nonneg hz] at w
  unfold poly at e
  change d*z^3+a*s*z^2+b*s^2*z+c*s^3≤139 at e
  linarith only [e,u,w,mul_le_mul_of_nonneg_right d₀ (show 0≤z^3 by positivity),
    mul_le_mul_of_nonneg_right d₁ (show 0≤ s*z^2 by positivity),
    mul_le_mul_of_nonneg_right d₂ (show 0≤ s^2*z by positivity),
    mul_le_mul_of_nonneg_right d₃ (show 0≤ s^3 by positivity)]

theorem point {x y : Z3} {s : ℝ} (hs : 0≤ s) (hu : s≤1)
    (h : check x y = true) : 10*|val s x|+|eva s y| ≤ 288*139 := by
  simp only [check,Bool.or_eq_true] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h
  · apply bound hs hu h
    have h := cubic_certificate 156 238 60 67 (589/1000) (9990/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 378 300 96 103 (507/1000) (10555/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 720 240 0 139 (221/1000) (50783/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 516 480 33 139 (0/1000) (48299/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 414 531 99 139 (501/1000) (31502/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 368 501 121 139 (585/1000) (24903/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 366 612 66 139 (550/1000) (31799/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 360 720 0 139 (541/1000) (38951/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 324 572 88 139 (522/1000) (24303/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]
  · apply bound hs hu h
    have h := cubic_certificate 288 460 132 139 (618/1000) (16543/100) s hs hu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold cubic at h
    unfold poly
    push_cast
    linarith only [h]

theorem eva_add (s : ℝ) (x y : Z3) : eva s (x+y)=eva s x+eva s y := by
  simp only [eva,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem qeval (p : Z3) (s : ℝ) (u v : Label) (i j k : Axis) :
    eva s (quad p u v i j k) = detR (real3 p) (node u s j) (node v s k) := by
  simp only [eva,quad,Int.cast_add,det_cast,node,detR,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem expand (p : Z3) (s x y z : ℝ) (u v : Label) (eq : x+y+z=1) :
    blend x y z (fun i j k => eva s (sym (quad p u v) i j k)) =
      6 * detR (real3 p) (mix x y z (node u s)) (mix x y z (node v s)) := by
  have e : real3 p = mix x y z (fun _ => real3 p) := by
    ext <;> simp only [mix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      first | linear_combination -(real3 p).1*eq | linear_combination -(real3 p).2.1*eq |
        linear_combination -(real3 p).2.2*eq
  conv_rhs => rw [e,det_mix1]
  simp only [det_mix2,det_mix3,scalarMix,blend,sym,eva_add,qeval]
  ring

theorem total {x y z s : ℝ} {f g : Axis → Axis → Axis → Z3}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (q : ten f g=true) :
    10*|blend x y z (fun i j k => val s (f i j k))|+
      |blend x y z (fun i j k => eva s (g i j k))| ≤ 288*139 := by
  simp only [ten,Bool.and_eq_true] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,m⟩,n⟩,o⟩,p⟩,r⟩ := q
  have h {u v : Z3} (h : check u v=true) (k : ℝ) (h₁ : 0≤k) :
      10*|k*val s u|+|k*eva s v|≤k*(288*139) := by
    rw [abs_mul,abs_mul,abs_of_nonneg h₁]
    linarith only [mul_le_mul_of_nonneg_left (point hs hu h) h₁]
  have k₁ := h a (x^3) (by positivity)
  have k₂ := h b (3*x^2*y) (by positivity)
  have k₃ := h c (3*x^2*z) (by positivity)
  have k₄ := h d (3*y^2*x) (by positivity)
  have k₅ := h e (6*x*y*z) (by positivity)
  have k₆ := h m (3*z^2*x) (by positivity)
  have k₇ := h n (y^3) (by positivity)
  have k₈ := h o (3*y^2*z) (by positivity)
  have k₉ := h p (3*z^2*y) (by positivity)
  have k₀ := h r (z^3) (by positivity)
  have bound (F : Axis → Axis → Axis → ℝ) :
      |blend x y z F|≤blend x y z (fun i j k => |F i j k|) := by
    unfold blend
    repeat' first | apply le_trans (abs_add_le _ _); apply add_le_add | rw [abs_mul,abs_of_nonneg (by positivity)]
  have b₁ := bound (fun i j k => val s (f i j k))
  have b₂ := bound (fun i j k => eva s (g i j k))
  simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz,
    abs_of_nonneg (show (0:ℝ)≤3 by norm_num),abs_of_nonneg (show (0:ℝ)≤6 by norm_num),abs_pow] at k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₀
  unfold blend at *
  linarith only [k₁,k₂,k₃,k₄,k₅,k₆,k₇,k₈,k₉,k₀,b₁,b₂,congrArg (fun t : ℝ => t^3) eq]

theorem reorder {low : Bool} {l : List Label} {R : Label → Label → Label → Prop}
    (rep : ∀ i j, R i j j) (flip : ∀ i j k, R i j k → R i k j)
    (swap : ∀ i j k, R i j k → R j i k)
    (go : ∀ i j k, test low i j k = true → R i j k)
    (good : triples low l = true) :
    ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, R i j k := by
  have step {i : Label} {l : List Label} (q : pairs low i l=true) :
      ∀ j ∈ l, ∀ k ∈ l, R i j k := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [pairs,Bool.and_eq_true,List.all_eq_true] at q
      intro j hj k hk
      rcases List.mem_cons.mp hj with rfl|hj <;> rcases List.mem_cons.mp hk with h|hk
      · subst k; exact rep _ _
      · exact go _ _ _ (q.1 k hk)
      · subst k; exact flip _ _ _ (go _ _ _ (q.1 j hj))
      · exact ih q.2 j hj k hk
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [triples,Bool.and_eq_true] at good
    have a (j k : Label) (hj : j∈x::l) (hk : k∈x::l) : R x j k := by
      rcases List.mem_cons.mp hj with h|hj
      · subst j; exact flip _ _ _ (swap _ _ _ (rep k x))
      rcases List.mem_cons.mp hk with h|hk
      · subst k; exact swap _ _ _ (rep j x)
      exact step good.1 j hj k hk
    intro i hi j hj k hk
    rcases List.mem_cons.mp hi with h|hi
    · subst i; exact a j k hj hk
    rcases List.mem_cons.mp hj with h|hj
    · subst j; exact swap _ _ _ (a i k (List.mem_cons_of_mem _ hi) hk)
    rcases List.mem_cons.mp hk with h|hk
    · subst k; exact flip _ _ _ (swap _ _ _ (a i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj)))
    exact ih good.2 i hi j hj k hk

theorem vertices {low : Bool} {s x y z : ℝ}
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (p : Z3) (hp : p=(12,0,0)) :
    let X := sample s x y z
    let P := middle low s x y z
    ∀ i ∈ labels low, ∀ j ∈ labels low, ∀ k ∈ labels low,
      10*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤6672 := by
  intro X P
  have flip (Q a b c : R3) : |detR Q (a-b) (c-b)|=|detR Q (a-c) (b-c)| := by
    rw [show detR Q (a-b) (c-b)= -detR Q (a-c) (b-c) by
      simp only [detR,Prod.fst_sub,Prod.snd_sub];ring,abs_neg]
  have swap (Q a b c : R3) : |detR Q (a-b) (c-b)|=|detR Q (b-a) (c-a)| := by
    rw [show detR Q (a-b) (c-b)= -detR Q (b-a) (c-a) by
      simp only [detR,Prod.fst_sub,Prod.snd_sub];ring,abs_neg]
  refine reorder (low:=low) (l:=labels low) (R:=fun i j k =>
    10*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤6672)
    ?_ ?_ ?_ ?_ ?_
  · intro i j; norm_num [detR]
  · intro i j k h; rwa [flip P,flip (real3 p)] at h
  · intro i j k h; rwa [swap P,swap (real3 p)] at h
  · intro i j k h
    have v : ten (sym (column low (i-j) (k-j))) (sym (quad p (i-j) (k-j))) = true := by
      subst p
      exact h
    have r := total hs hu hx hy hz eq v
    rw [expansion,expand _ _ _ _ _ _ _ eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)] at r
    unfold X P middle
    rw [sub_sample,sub_sample]
    linarith only [r]
  · cases low
    · exact all_false
    · exact all_true

theorem average {low : Bool} {s x y z : ℝ} (U V W : Law low)
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (p : Z3) (hp : p=(12,0,0)) :
    let X := sample s x y z
    let P := middle low s x y z
    let A := U.bary X-V.bary X
    let B := W.bary X-V.bary X
    10*detR P A B+|detR (real3 p) A B|≤6672 := by
  intro X P A B
  have aux (w : ℝ) (hw : w=1 ∨ w= -1) :
      10*detR P A B-w*detR (real3 p) A B≤6672 := by
    unfold A B
    rw [← U.tri_det,← U.tri_det,← U.triLeft,← U.triLeft,← U.triSub,
      ← U.triConst V W 6672]
    apply U.monotri
    intro i hi j hj k hk
    have r := vertices hs hu hx hy hz eq p hp i hi j hj k hk
    change 10*|detR P (X i-X j) (X k-X j)|+|detR (real3 p) (X i-X j) (X k-X j)|≤6672 at r
    rcases hw with rfl|rfl <;> linarith only [r,le_abs_self (detR P (X i-X j) (X k-X j)),
      le_abs_self (detR (real3 p) (X i-X j) (X k-X j)),neg_le_abs (detR (real3 p) (X i-X j) (X k-X j))]
  rw [abs_eq_max_neg,add_max,max_le_iff]
  constructor <;> linarith only [aux 1 (Or.inl rfl),aux (-1) (Or.inr rfl)]

def limit (q : ℤ) (A B C : R3) : Prop :=
  17280*(q:ℝ)+1000000*|detR (real3 (12,0,0)) (A-B) (C-B)|≤6672000000

theorem limit.cycle {q : ℤ} {A B C : R3} (h : limit q A B C) : limit q B C A := by
  unfold limit at *
  rwa [show ∀ p, detR p (B-C) (A-C) = detR p (A-B) (C-B) by intro p;simp only [detR,Prod.fst_sub,Prod.snd_sub];ring]

theorem limit.flip {q : ℤ} {A B C : R3} (h : limit q A B C) : limit q C B A := by
  unfold limit at *
  rwa [show ∀ p, detR p (C-B) (A-B) = -detR p (A-B) (C-B) by intro p;unfold detR;ring,abs_neg]

theorem first_limit {q : ℤ} {low : Bool} {s x y z : ℝ} (U V W : Law low)
    (hs : 0≤ s) (hu : s≤1) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (h : 1728*(q:ℝ)≤1000000*detR (middle low s x y z)
      (U.bary (sample s x y z)-V.bary (sample s x y z)) (W.bary (sample s x y z)-V.bary (sample s x y z))) :
    limit q (U.bary (sample s x y z)) (V.bary (sample s x y z)) (W.bary (sample s x y z)) := by
  have a := average U V W hs hu hx hy hz eq (12,0,0) rfl
  dsimp only at a
  unfold limit
  linarith only [h,a]

theorem scaled {q : ℤ} {n : ℕ} {A B C : R3} {E W : Z3} (h : limit q A B C)
    (p : (2*(n:ℝ)+3) • (A-B) = (24:ℝ) • real3 E)
    (r : (2*(n:ℝ)+3) • (C-B) = (24:ℝ) • real3 W) :
    36000000*|(normal E W).1|≤ (34750000-90*q)*(2*(n:ℤ)+3)^2 := by
  have g := Tilt.scale p r (12,0,0)
  rw [show detZ (12,0,0) E W=12*(normal E W).1 by simp [detZ,normal]] at g
  push_cast at g
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)] at g
  unfold limit at h
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (2*(n:ℝ)+3)),g]

def valid (t : ℤ) : Prop := t=369800 ∨ t=373000
def info (t : ℤ) {low : Bool} (s x y z : ℝ) (U V W : Law low) : Prop :=
  controlled s x y z U V W ∧
  34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 384901-(t:ℝ)
theorem choose {t : ℤ} (vt : valid t) {n : ℕ} {a b c : ℤ} (ht : highAt n a b c t) (rem : remaining n a b c) :
    ∃ (low : Bool) (s x y z : ℝ) (U V W : Law low),
      let X := sample s x y z
      info t s x y z U V W ∧
      limit t (U.bary X) (V.bary X) (W.bary X) ∧
      pose t n a b c (middle low s x y z) (U.bary X) (V.bary X) (W.bary X) := by
  obtain ⟨i,j,k,h₁,h₂,h₃,p⟩ := sorted_pose ht rem
  obtain ⟨A,B,C,g,h⟩ := oriented_pose p
  obtain ⟨low,s,x,y,z,hs,hu,hx,hy,hz,eq,e⟩ := split_direction h₁ h₂ h₃ (psize g.1)
  obtain ⟨U,V,W,a₁,a₂,a₃,b₁,b₂⟩ :=
    all_displacements hs hu hx hy hz eq e g.1 g.2.1 g.2.2.1
  have vt₀ : (369800:ℝ)≤t := by rcases vt with rfl|rfl <;> norm_num
  have clean : 34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 384901-(t:ℝ) :=
    by linarith only [h,b₂]
  have cost : 34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 15101 :=
    by linarith only [vt₀,clean]
  have b : U.beta V W ≤ 1 := by
    unfold Law.beta
    rw [← U.triConst V W 1]
    apply Law.monotri
    intro i _ j _ k _
    unfold fails; split <;> norm_num
  have q := integrated_cap hx hy hz eq (show 0≤tax s by unfold tax;linarith [special_cap hs hu])
    (U.beta_nn V W) b cost
  obtain ⟨sl,su⟩ := s_range hs (by unfold tax at q; linarith only [q.1])
  refine ⟨low,s,x,y,z,U,V,W,⟨⟨sl,su,hx,hy,hz,eq,cost,q⟩,clean⟩,?_,?_⟩
  · apply first_limit U V W hs hu hx hy hz eq
    rwa [a₁,a₂,a₃,← e]
  rw [a₁,a₂,a₃,← e]
  exact g

theorem narrow {A x τ β : ℝ} (hx : 0≤x) (ux : x≤1) (ha : 34000*(1-x)≤A)
    (ht : 0≤τ) (hb : 0≤β) (ub : 87000*β≤15101)
    (g : A+τ*x^3+((87000-τ)*x^3+240000*x*x*(1-x))*β≤11901) :
    A+70000*β+27/100*τ≤12800 := by
  have hn := pow_nonneg hx 3
  have l : A+826/1000*τ*x^3+(87000*x^3+240000*x*x*(1-x))*β ≤ 11901 := by
    linarith only [g,mul_le_mul_of_nonneg_right ub (mul_nonneg ht hn),mul_nonneg ht hn]
  let C := 87000*x^3+240000*x*x*(1-x)
  change A+826/1000*τ*x^3+C*β≤11901 at l
  have p : 0≤C := by
    have q := sub_nonneg.mpr ux
    unfold C
    positivity
  have a : A≤11901 := by linarith only [l,mul_nonneg p hb,mul_nonneg ht hn]
  have b : 555/1000≤x := by linarith only [a,ha]
  have c : 87000-90000*A/34000 ≤ C := by
    have k : 0≤3000-87000*x+153000*x^2 := by
      linarith only [sq_nonneg (x-555/1000),b]
    unfold C
    linarith only [mul_nonneg (sub_nonneg.mpr ux) k,ha]
  have pos : 0≤12800-A := by linarith
  have r : 70000*(11901-A)≤(12800-A)*C := by
    linarith only [mul_le_mul_of_nonneg_left c pos,sq_nonneg (A-(9611)),a]
  have m : 27/100*(11901-A)≤(12800-A)*(826/1000*x^3) := by
    have h := mul_nonneg (sq_nonneg (x-618/1000)) (show 0≤x+2*(618/1000) by linarith)
    have v : 3*(618/1000)^2*(1-A/34000)-2*(618/1000)^3≤x^3 := by linarith only [h,ha]
    linarith only [mul_le_mul_of_nonneg_left v pos,sq_nonneg (A-(11546)),a,ha,ux]
  rcases eq_or_lt_of_le a with e|e
  · have j : 0<x^3 := pow_pos (by linarith) 3
    have k : 0<C := by linarith
    have h := (mul_eq_zero.mp (show τ*x^3=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_right j.ne'
    have u := (mul_eq_zero.mp (show C*β=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_left k.ne'
    linarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left l pos,mul_le_mul_of_nonneg_right r hb,mul_le_mul_of_nonneg_right m ht]

theorem joint {x A τ β C f u : ℝ} (hx : 0<x) (ux : x≤1) (ha : 34000*(1-x)≤A)
    (ht : 0≤τ) (ub : 87000*β≤15101) (hb : u≤β) (hf : 0≤f) (fu : f≤1)
    (g : A+τ*x^3+((87000-τ)*x^3+240000*x*x*(1-x))*β≤C)
    (k : C*(1+x+x^2)≤34000*(1-f)+240000*u*x^2) :
    f*A+87000*β+826/1000*τ≤C := by
  have a := sub_nonneg.mpr ux
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr fu)
  have h₂ := mul_nonneg (mul_nonneg hf (show 0≤A by linarith)) (sub_nonneg.mpr (show x^3≤1 by simpa using pow_le_pow_left₀ hx.le ux 3))
  apply le_of_mul_le_mul_right _ (pow_pos hx 3)
  linarith only [g,h₁,h₂,mul_le_mul_of_nonneg_right k a,
    mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg x) a),
    mul_le_mul_of_nonneg_right ub (mul_nonneg ht (pow_nonneg hx.le 3)),mul_nonneg ht (pow_nonneg hx.le 3)]

theorem cubic_upper {m R a b u v : ℝ} (hm : 0≤ m) (hu : m≤u) (hr : 0≤R) (he : R≤a-b*m)
    (hb : 0≤b) (pos : 3*b*u≤a) (val : u*(a-b*u)^2≤v) :
    R^2*m≤v := by
  have e := mul_nonneg (sq_nonneg (m-u)) (mul_nonneg hb (show 0≤2*a-b*(m+2*u) by
    have t := mul_le_mul_of_nonneg_left hu hb
    linarith [mul_nonneg hb hm]))
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr he 2) hm,e,
    mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (show 0≤a-b*u by linarith [mul_nonneg hb (hm.trans hu)]) (sub_nonneg.mpr pos)),val]

theorem radius {s d m r : ℝ} (su : s≤674/1000) (hd : 0≤d) (ud : d≤81/1000)
    (hm : 0≤ m) (v : (1-s+113/100*d)^2*m≤ r) :
    ((1-s+d)^2+d^2)*m≤ r := by
  have a : (1-s+d)^2+d^2≤(1-s+113/100*d)^2 := by
    linarith only [mul_le_mul_of_nonneg_right su hd,mul_le_mul_of_nonneg_right ud hd,hd]
  exact (mul_le_mul_of_nonneg_right a hm).trans v

theorem tan_tax {s : ℝ} (hs : 0≤ s) (p : ℝ) (hp : 0≤p) :
    384901-1000000*(s-3*p^2*s+2*p^3)≤tax s := by
  unfold tax
  linarith only [mul_nonneg (sq_nonneg (s-p)) (show 0≤ s+2*p by linarith)]

theorem radius₁ {s d m : ℝ} (sl : 475/1000≤ s) (su : s≤674/1000) (hd : 0≤d)
    (hm : 0≤ m) (mu : m≤201/1000) (cost : 198000*d+60200*m≤16000)
    (extra : 105/1000≤ m → 59400*d+74820*m+826/1000*tax s≤15101) :
    ((1-s+d)^2+d^2)*m≤44/1000 := by
  apply radius su hd (by linarith) hm
  rcases le_total m (105/1000) with h|h
  · apply cubic_upper (a:=62/100) (b:=34/100) hm h (by linarith) (by linarith) <;> norm_num
  have e : 1-s+113/100*d≤675/1000-11/10*m := by
    linarith only [cost,extra h,tan_tax (s:=s) (by linarith) (555/1000) (by norm_num),mu,h]
  apply cubic_upper hm mu (by linarith) e <;> norm_num

theorem radius₂ {s d m : ℝ} (sl : 475/1000≤ s) (su : s≤674/1000) (hd : 0≤d)
    (hm : 0≤ m) (mu : m≤153/1000) (cost : 198000*d+60200*m≤12800)
    (extra : 90/1000≤ m → 99000*d+78126*m+826/1000*tax s≤11901) :
    ((1-s+d)^2+d^2)*m≤305/10000 := by
  apply radius su hd (by linarith) hm
  rcases le_total m (90/1000) with h|h
  · apply cubic_upper (a:=60/100) (b:=34/100) hm h (by linarith) (by linarith) <;> norm_num
  have e : 1-s+113/100*d≤575/1000-895/1000*m := by
    linarith only [hd,extra h,tan_tax (s:=s) (by linarith) (546/1000) (by norm_num),mu,h]
  apply cubic_upper hm mu (by linarith) e <;> norm_num

def band (q : ℤ) (s d b m : ℝ) : Prop :=
  475/1000≤ s ∧ s≤674/1000 ∧ 0≤d ∧ 3*d≤b ∧ 66000*b+60200*m≤16000 ∧ m≤201/1000 ∧
    ((q=369800 ∧ 269/1000≤ s-b-105/100*m ∧ ((1-s+d)^2+d^2)*m≤44/1000) ∨
    (q=373000 ∧ 324/1000≤ s-b-105/100*m ∧ ((1-s+d)^2+d^2)*m≤305/10000))

theorem band_of_control {q : ℤ} (vt : valid q) {low : Bool} {s x y z m : ℝ} {U V W : Law low}
    (h : info q s x y z U V W) (w : m≤201/1000 ∧ 86*m≤100*U.beta V W)
    (hm : 0≤ m) (bar : 3*m-2*m^2≤3*U.beta V W) :
    band q s (shift low s y z) (drift s y z) m := by
  have cap := budget60 h.1 w.2
  obtain ⟨⟨sl,su,hx,hy,hz,eq,g,_,ub⟩,extra⟩ := h
  have e := mul_le_mul_of_nonneg_right su hy
  have f := mul_le_mul_of_nonneg_right su hz
  have hs : 0≤ s := by linarith
  have sy := mul_nonneg hs hy
  have sz := mul_nonneg hs hz
  let A := 34000*y+45000*z
  have da : 66000*drift s y z≤A := by unfold drift A;linarith
  have b : 3*shift low s y z≤drift s y z := by cases low <;> simp [shift,drift] <;> linarith
  have d : 0≤ shift low s y z := by cases low <;> simp [shift] <;> linarith
  have tp : 0≤tax s := by unfold tax; linarith [special_cap hs (by linarith)]
  change A+60200*m+27/100*tax s≤16000 at cap
  have xa : 34000*(1-x)≤A := by unfold A;linarith
  have xp : 0<x := by linarith
  have xu : x≤1 := by linarith
  rw [show y+z=1-x by linarith] at extra
  have tan := tan_tax hs (50185/100000) (by norm_num)
  refine ⟨sl,su,d,b,by linarith,w.1,?_⟩
  rcases vt with rfl|rfl
  · left
    refine ⟨rfl,by linarith only [da,cap,tan,sl,su,w.1],?_⟩
    apply radius₁ sl su d hm w.1 (by linarith)
    intro p
    norm_num at extra
    have lim := joint xp xu xa tp ub (show 90/1000≤U.beta V W by linarith) (f:=3/10) (by norm_num) (by norm_num) extra
      (by linarith only [sq_nonneg (x-1),xu])
    linarith only [lim,w.2,b,da]
  right
  norm_num at extra
  have cost := narrow hx xu xa tp (U.beta_nn V W) ub extra
  have joint₂ (p : 90/1000≤ m) : 99000*shift low s y z+87000*U.beta V W+826/1000*tax s≤11901 := by
    have l : 80/1000≤U.beta V W := by
      linarith only [bar,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr w.1),p]
    have lim := joint xp xu xa tp ub l (f:=1/2) (by norm_num) (by norm_num) extra
      (by linarith only [sq_nonneg (x-11901/14598)])
    linarith only [lim,b,da]
  have mu : m≤153/1000 := by
    by_contra! no
    linarith only [joint₂ (by linarith) ,d,tp,bar,mul_nonneg (sub_nonneg.mpr no.le) (sub_nonneg.mpr w.1),no]
  refine ⟨rfl,by linarith only [da,cost,tan,sl,su,mu,w.2],?_⟩
  apply radius₂ sl su d hm mu (by linarith)
  intro p
  linarith only [joint₂ p,bar,mul_le_mul_of_nonneg_right mu hm]

theorem signed_vertex {low : Bool} {s x y z : ℝ} (hs : 0≤ s) (hu : s≤1)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    {i : Label} (hi : i ∈ labels low) :
    let d := shift low s y z
    let v := sample s x y z i
    (cx i=0 ∧ |px v|≤d ∧ |ph v|≤1-s+d) ∨
    (px v= -(1-s+d) ∧ ph v=d) ∨ (px v=1-s+d ∧ ph v= -d) := by
  intro d v
  have sx := mul_nonneg hs hx
  have sy := mul_nonneg hs hy
  have sz := mul_nonneg hs hz
  have e := congrArg (fun t => s*t) eq
  cases low <;> simp only [labels,if_false,if_true,Bool.false_eq_true,List.mem_cons,
    List.not_mem_nil] at hi <;> repeat' first | (rcases hi with rfl|hi) | contradiction
  all_goals
    norm_num [v,d,px,ph,cx,code,sample,mix,node,tip,real3,shift,smul_eq_mul,abs_le]
    first
    | (left; repeat' apply And.intro) <;> linarith only [hu,sx,sy,sz,e,eq]
    | (right; constructor) <;> linarith only [hu,sx,sy,sz,e,eq]

def nearBox (s d b u w m : ℝ) (v : R3) : Prop :=
  |px v-(1-s+d)*u|≤d*(1-|u|)+((1-s+d)*(1+|u|))*m ∧
  |ph v|≤(1-s)*(1-|u|)+d+(1-s+d)*m ∧
  |pd v-(1-(1-s)*|u|)*w|≤b+(2-326/1000*|u|)*m ∧
  |pd v|≤1-(1-s)*|u|+525/1000*m ∧ |px v|≤1-s+d ∧ |pd v|≤1 ∧
  (|u|=1 → 1+d-b-2*m≤u*px v+w*pd v)

theorem coarse {i : Label} {s d b : ℝ} {v : R3} (h : box s d b i v)
    (hu : s≤1) (hd : 0≤d) :
    |px v|≤1-s+d ∧ |ph v|≤1-s+d ∧ |pd v|≤1 := by
  obtain ⟨a,_,x,y,_,z,_⟩ := h
  have l := abs_sub_le (px v) ((1-s+d)*cx i) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (show 0≤1-s+d by linarith)] at l
  have e := mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg (cx i))
  have f := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr a)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem near_point {i j : Label} {s d b : ℝ} {v : R3} (h : box s d b j v)
    (hi : |cx i|≤1) (wi : |cd i|=1)
    (hl : 475/1000≤ s) (hhu : s≤674/1000) (hd : 0≤d) (_dh : 390/1000≤ s-d) (hb : d≤b) :
    nearBox s d b (cx i) (cd i) (mismatch i j) v := by
  have hu : s≤1 := by linarith
  obtain ⟨xx,_,zz⟩ := coarse h hu hd
  unfold mismatch nearBox
  split
  · rename_i eq
    simp only [cx,cd,← eq,mul_zero,add_zero]
    refine ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,xx,zz,?_⟩
    change |cx j|=1 → 1+d-b-0≤ cx j*px v+cd j*pd v
    intro p
    have g := h.2.2.1
    have k := h.2.2.2.2.1
    have wi : |cd j|=1 := h.2.1
    rw [p,abs_le] at g
    rw [p,abs_le] at k
    rcases eq_or_eq_neg_of_abs_eq (p.trans abs_one.symm) with e|e <;>
      rcases eq_or_eq_neg_of_abs_eq (wi.trans abs_one.symm) with w|w <;>
        rw [e] at g ⊢ <;> rw [w] at k ⊢ <;> norm_num at g k ⊢ <;> linarith
  obtain ⟨x,y,z⟩ := coarse h hu hd
  have e := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)
  have f := mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg (cx i))
  have l := abs_sub (px v) ((1-s+d)*cx i)
  rw [abs_mul,abs_of_nonneg (show 0≤1-s+d by linarith)] at l
  have k := abs_sub (pd v) ((1-(1-s)*|cx i|)*cd i)
  rw [abs_mul,wi,abs_of_nonneg (show 0≤1-(1-s)*|cx i| by linarith)] at k
  have g := mul_nonneg (show 0≤1-s+d by linarith) (abs_nonneg (cx i))
  have j := mul_nonneg hd (sub_nonneg.mpr hi)
  have m := mul_le_mul_of_nonneg_right (show s≤674/1000 by exact hhu) (abs_nonneg (cx i))
  refine ⟨by linarith,by linarith,by linarith,by linarith,xx,zz,?_⟩
  intro p
  have q := abs_le.mp h.2.2.2.2.2.2.1
  have r := abs_le.mp h.2.2.2.2.2.2.2
  rcases eq_or_eq_neg_of_abs_eq (p.trans abs_one.symm) with e|e <;>
    rcases eq_or_eq_neg_of_abs_eq (wi.trans abs_one.symm) with w|w <;> rw [e,w,abs_one] <;> linarith

section
open OMA.S_oeis_a383579.PairGrid.Polar.Law

variable {low : Bool} (U : Law low)

theorem proj_avg (F : R3 → ℝ) (p q : R3) (h : ∀ v, F v=detR p q v) (X : Label → R3) :
    U.avg (fun i => F (X i)) = F (U.bary X) := by
  simp only [h,det_avg]

theorem abs_avg {F : Label → ℝ} {a b : ℝ} {G : Label → ℝ}
    (h : ∀ i ∈ labels low, |F i|≤a+b*G i) : |U.avg F|≤a+b*U.avg G := by
  have g := U.mono (G:=F) (F:=fun i => 0-(a+b*G i)) (fun i hi => by
    rw [zero_sub]; exact (abs_le.mp (h i hi)).1)
  have k := U.mono (F:=F) (G:=fun i => a+b*G i) (fun i hi => (abs_le.mp (h i hi)).2)
  simp only [sub,add,left,const] at g k
  rw [zero_sub] at g
  exact abs_le.mpr ⟨g,k⟩

theorem near_avg {X : Label → R3} {s d b u w : ℝ} {i : Label}
    (h : ∀ j ∈ labels low, nearBox s d b u w (mismatch i j) (X j)) :
    nearBox s d b u w (U.missingMass i) (U.bary X) := by
  have ex := proj_avg U px (0,1/12,0) (0,0,1) (by intro v; unfold px detR; ring) X
  have eh := proj_avg U ph (1/12,0,0) (0,1,-1) (by intro v; unfold ph detR; ring) X
  have ed := proj_avg U pd (1/12,0,0) (0,-1,-1) (by intro v; unfold pd detR; ring) X
  have r := abs_avg U (F:=fun j => px (X j)-(1-s+d)*u) (G:=mismatch i)
    (a:=d*(1-|u|)) (b:=(1-s+d)*(1+|u|)) (fun j m => (h j m).1)
  have k := abs_avg U (F:=fun j => ph (X j)) (G:=mismatch i)
    (a:=(1-s)*(1-|u|)+d) (b:=(1-s+d)) (fun j m => (h j m).2.1)
  have l := abs_avg U (F:=fun j => pd (X j)-(1-(1-s)*|u|)*w) (G:=mismatch i)
    (a:=b) (b:=2-326/1000*|u|) (fun j m => (h j m).2.2.1)
  have t := abs_avg U (F:=fun j => pd (X j)) (G:=mismatch i)
    (a:=1-(1-s)*|u|) (b:=525/1000) (fun j m => (h j m).2.2.2.1)
  have ax := abs_avg U (F:=fun j => px (X j)) (G:=mismatch i)
    (a:=1-s+d) (b:=0) (fun j m => by simpa using (h j m).2.2.2.2.1)
  have ad := abs_avg U (F:=fun j => pd (X j)) (G:=mismatch i)
    (a:=1) (b:=0) (fun j m => by simpa using (h j m).2.2.2.2.2.1)
  simp only [ex,ed,zero_mul,add_zero] at ax ad
  simp only [sub,const,ex,eh,ed] at r k l t
  refine ⟨r,k,l,t,ax,ad,?_⟩
  intro hu
  have p := U.mono (G:=fun j => u*px (X j)+w*pd (X j))
    (F:=fun j => 1+d-b-2*mismatch i j) (fun j m => (h j m).2.2.2.2.2.2 hu)
  simp only [add,sub,left,const,ex,ed] at p
  exact p
end

def signed (s d m : ℝ) (A : R3) : Prop :=
  |(1-s+d)*ph A+d*px A| ≤ ((1-s+d)^2+d^2)*m

theorem signed_avg {low : Bool} {s x y z : ℝ} (hs : 0≤ s) (hu : s≤1)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (eq : x+y+z=1)
    (L : Law low) (i : Label) (hi : |cx i|=1) :
    signed s (shift low s y z) (L.missingMass i) (L.bary (sample s x y z)) := by
  let X := sample s x y z
  let d := shift low s y z
  let R := 1-s+d
  have dp : 0≤d := by
    unfold d shift
    split <;> positivity
  have rp : 0≤R := by unfold R;linarith
  have ex := proj_avg L px (0,1/12,0) (0,0,1) (by intro v; unfold px detR; ring) X
  have eh := proj_avg L ph (1/12,0,0) (0,1,-1) (by intro v; unfold ph detR; ring) X
  have val (j : Label) (hj : j∈labels low) :
      |R*ph (X j)+d*px (X j)| ≤ 0+(R^2+d^2)*mismatch i j := by
    obtain h|h|h := signed_vertex hs hu hx hy hz eq hj
    · obtain ⟨e,a,b⟩ := h
      have u : code j ≠ code i := by
        intro bad
        unfold cx at e hi
        rw [bad] at e
        rw [e,abs_zero] at hi
        norm_num at hi
      rw [mismatch,if_neg u]
      have v := abs_add_le (R*ph (X j)) (d*px (X j))
      rw [abs_mul,abs_mul,abs_of_nonneg rp,abs_of_nonneg dp] at v
      change |px (X j)|≤d at a
      change |ph (X j)|≤R at b
      linarith only [v,mul_le_mul_of_nonneg_left b rp,mul_le_mul_of_nonneg_left a dp]
    · change px (X j)= -R ∧ ph (X j)=d at h
      rw [h.1,h.2,show R*d+d*(-R)=0 by ring,abs_zero]
      unfold mismatch; split <;> positivity
    · change px (X j)=R ∧ ph (X j)= -d at h
      rw [h.1,h.2,show R*(-d)+d*R=0 by ring,abs_zero]
      unfold mismatch; split <;> positivity
  have q := abs_avg L val
  simp only [Law.add,Law.left,ex,eh,zero_add] at q
  exact q

def closeTo (s d b : ℝ) (i : Label) (v : R3) (m : ℝ) : Prop :=
  0≤ m ∧ |cd i|=1 ∧ nearBox s d b (cx i) (cd i) m v ∧ (|cx i|=1 → signed s d m v)

theorem close_to_tag {Q : ℤ} {low : Bool} {s x y z : ℝ} {U V W : Law low} {m : ℝ}
    (h : controlled s x y z U V W) (_hm : 0≤ m)
    (h' : band Q s (shift low s y z) (drift s y z) m) (L : Law low)
    {i : Label} (hi : i∈labels low) :
    closeTo s (shift low s y z) (drift s y z) i (L.bary (sample s x y z)) (L.missingMass i) := by
  obtain ⟨a,c,hx,hy,hz,eq,_⟩ := h
  obtain ⟨_,_,d,b,q,_,_⟩ := h'
  have p (j : Label) (hj : j ∈ labels low) :=
    vertex_box (show 0≤ s by linarith) (show s≤1 by linarith) hx hy hz eq hj
  refine ⟨L.mass_nn i,(p i hi).2.1,near_avg L ?_,signed_avg (by linarith) (by linarith) hx hy hz eq L i⟩
  intro j hj
  exact near_point (p j hj) (p i hi).1 (p i hi).2.1 a (by linarith) d (by linarith) (by linarith)

def focused (Q : ℤ) (n : ℕ) (a b c : ℤ) : Prop :=
  ∃ (A B C : R3) (s d t i j k w : ℝ),
    frame n a b c A B C ∧ limit Q A B C ∧ band Q s d t (i+j+k) ∧
    0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ |w|=1 ∧
    nearBox s d t (-1) w i A ∧ nearBox s d t 0 (-w) j B ∧ nearBox s d t 1 w k C ∧
    signed s d i A ∧ signed s d k C

theorem focus_tags {Q : ℤ} {n : ℕ} {a b c : ℤ} {A B C : R3} {s d t i j k : ℝ}
    {u v w : Label} (h : frame n a b c A B C) (lim : limit Q A B C) (p : band Q s d t (i+j+k))
    (r : closeTo s d t u A i) (l : closeTo s d t v B j) (m : closeTo s d t w C k)
    (z : tagged (code u) (code v) (code w)=true) : focused Q n a b c := by
  simp only [tagged,Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨⟨⟨⟨f,g⟩,e⟩,q⟩,o⟩ := z
  have f' : cx u= -1 := by norm_num [cx,f]
  have g' : cx v=0 := by norm_num [cx,g]
  have e' : cx w=1 := by norm_num [cx,e]
  have q' : cd w=cd u := by rw [cd,cd,q]
  have o' : cd v= -cd u := by simp [cd,o]; ring
  refine ⟨A,B,C,s,d,t,i,j,k,cd u,h,lim,p,r.1,l.1,m.1,r.2.1,?_,?_,?_,r.2.2.2 (by simp [f']),m.2.2.2 (by simp [e'])⟩
  · rw [← f']; exact r.2.2.1
  · rw [← g',← o']; exact l.2.2.1
  · rw [← e',← q']; exact m.2.2.1

theorem focus {Q : ℤ} (vt : valid Q) {n : ℕ} {a b c : ℤ}
    (ht : highAt n a b c Q) (rem : remaining n a b c) : focused Q n a b c := by
  obtain ⟨low,s,x,y,z,U,V,W,h,lim,p⟩ := choose vt ht rem
  obtain ⟨_,_,_,_,_,_,_,_,betaCap⟩ := h.1
  obtain ⟨i,hi,j,hj,k,hk,g,r₀⟩ := U.choose_wide V W (by linarith)
  have sb := U.second_bound V W g
  have q := mass_cap (U.mass_nn i) (V.mass_nn j) (W.mass_nn k) betaCap r₀ sb
  have bar : 3*(U.missingMass i+V.missingMass j+W.missingMass k)-2*(U.missingMass i+V.missingMass j+W.missingMass k)^2 ≤ 3*U.beta V W := by
    linarith only [sb,sq_nonneg (U.missingMass i-V.missingMass j),sq_nonneg (V.missingMass j-W.missingMass k),sq_nonneg (W.missingMass k-U.missingMass i)]
  have hm := add_nonneg (add_nonneg (U.mass_nn i) (V.mass_nn j)) (W.mass_nn k)
  have bnd := band_of_control vt h q hm bar
  have r := close_to_tag h.1 hm bnd U hi
  have l := close_to_tag h.1 hm bnd V hj
  have m := close_to_tag h.1 hm bnd W hk
  have f : frame n a b c (U.bary (sample s x y z)) (V.bary (sample s x y z))
      (W.bary (sample s x y z)) := ⟨p.2.2.2.1,p.2.2.2.2.2⟩
  simp only [good,Bool.or_eq_true] at g
  rcases g with (((((g|g)|g)|g)|g)|g)
  · exact focus_tags f lim bnd r l m g
  · exact focus_tags f.cycle lim.cycle (by convert bnd using 1; ring) l m r g
  · exact focus_tags f.cycle.cycle lim.cycle.cycle (by convert bnd using 1; ring) m r l g
  · exact focus_tags f.flip.cycle.cycle lim.flip.cycle.cycle (by convert bnd using 1; ring) r m l g
  · exact focus_tags f.flip lim.flip (by convert bnd using 1; ring) m l r g
  · exact focus_tags f.flip.cycle lim.flip.cycle (by convert bnd using 1; ring) l r m g

def corner (s d b i x h u : ℝ) : Prop :=
  |x-(1-s+d)|≤(2*(1-s+d))*i ∧ |h|≤d+(1-s+d)*i ∧ |u-s|≤b+1674/1000*i ∧ |u|≤ s+525/1000*i ∧ |x|≤1-s+d ∧ 1+d-b-2*i≤x+u

def center (s d b j x u : ℝ) : Prop :=
  |x|≤d+(1-s+d)*j ∧ |u+1|≤b+2*j ∧ |u|≤1+525/1000*j ∧ |u|≤1

theorem orient_abs {w : ℝ} (hw : |w|=1) (v r : ℝ) :
    |w*v-r|=|v-r*w| := by
  have f : w*w=1 := by rw [← sq,← sq_abs,hw,one_pow]
  rw [show w*v-r=w*(v-r*w) by linear_combination r*f,abs_mul,hw,one_mul]

theorem orient_boxes {s d b i j k w : ℝ} {A B C : R3} (hw : |w|=1)
    (ha : nearBox s d b (-1) w i A) (hb : nearBox s d b 0 (-w) j B)
    (hc : nearBox s d b 1 w k C) :
    corner s d b i (-px A) (ph A) (w*pd A) ∧ center s d b j (px B) (w*pd B) ∧
    corner s d b k (px C) (ph C) (w*pd C) := by
  norm_num [nearBox] at ha hb hc
  unfold corner center
  rw [orient_abs hw,orient_abs hw (pd C),show w*pd B+1=w*pd B-(-1) by ring,orient_abs hw,
      abs_mul w,abs_mul w,abs_mul w,hw]
  rw [show -px A-(1-s+d)= -(px A+(1-s+d)) by ring,abs_neg]
  norm_num [abs_neg]
  grind

theorem bound_pair {Q : ℤ} {H : ℝ} {s d b i j k x h u z r y g v : ℝ}
    (q : band Q s d b (i+j+k)) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (a : corner s d b i x h u) (c : center s d b j z r) (f : corner s d b k y g v)
    (sa : |(1-s+d)*h-d*x|≤((1-s+d)^2+d^2)*i)
    (sf : |(1-s+d)*g+d*y|≤((1-s+d)^2+d^2)*k)
    (flat : (x*v+y*u)*H = h*(r*y-z*v)+g*(z*u+x*r)) :
    (Q=369800 ∧ |(h-H)*(y-z)+(x+z)*(g-H)|≤220/1000) ∨
    (Q=373000 ∧ |(h-H)*(y-z)+(x+z)*(g-H)|≤132/1000) := by
  obtain ⟨sl,su,hd,hb,cost,mass,cut⟩ := q
  obtain ⟨ax,ah,au,au',ax',_⟩ := a
  obtain ⟨cz,_,_,cr⟩ := c
  obtain ⟨fy,fg,fv,fv',fy',_⟩ := f
  rw [abs_le] at ax au fy fv
  have A : 0≤1-s+d := by linarith
  have B : 1-s+d≤61/100 := by linarith
  have hx : 0≤x := by linarith only [ax,mul_le_mul_of_nonneg_right (show 2*i≤1 by linarith) A]
  have hy : 0≤y := by linarith only [fy,mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) A]
  have sum : 1598/1000*(1-s+d)≤x+y := by
    linarith only [ax,fy,mul_le_mul_of_nonneg_right (show i+k≤201/1000 by linarith) A]
  have lo : 520/1000≤x+y := by linarith only [sum,su,hd]
  have xy := add_nonneg hx hy
  let S := x*v+y*u
  let T := (x+z)*(v-r)+(y-z)*(u-r)
  have cross : (s-b-1050/1000*(i+k))*(x+y)≤S := by
    have w₁ := mul_le_mul_of_nonneg_left (show 1674/1000*x≤1050/1000*(x+y) by linarith only [sum,ax',le_abs_self x,xy]) hk
    have w₂ := mul_le_mul_of_nonneg_left (show 1674/1000*y≤1050/1000*(x+y) by linarith only [sum,fy',le_abs_self y,xy]) hi
    unfold S
    linarith only [w₁,w₂,mul_le_mul_of_nonneg_left fv.1 hx,mul_le_mul_of_nonneg_left au.1 hy,mul_nonneg hj xy]
  have mg : 269/1000≤ s-b-105/100*(i+j+k) := by rcases cut with a|a <;> linarith [a.2.1]
  have pos : 0<S := by linarith only [cross,mul_le_mul_of_nonneg_right mg xy,lo,mul_nonneg hj xy]
  have u₂ : |v-u|≤400/1000 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self u,le_abs_self v]
  have u₃ := mul_le_mul cz u₂ (abs_nonneg _) ((abs_nonneg _).trans cz)
  rw [← abs_mul] at u₃
  have small : d≤81/1000 := by linarith
  have rough : |T|≤S+107/100*(x+y)+j*(x+y) := by
    unfold T S
    unfold S at pos
    rw [abs_le]
    constructor <;> linarith only [pos,lo,abs_le.mp u₃,mul_le_mul_of_nonneg_left cr xy,
      mul_le_mul_of_nonneg_left (le_abs_self r) xy,mul_le_mul_of_nonneg_left (neg_le_abs r) xy,
      small,mul_le_mul_of_nonneg_left sum hj,mul_nonneg hj xy]
  have ratio : |T|≤5*S := by
    linarith only [rough,cross,mul_le_mul_of_nonneg_right mg xy,mul_nonneg hj xy,xy]
  have cap : |h*y+x*g|≤((1-s+d)^2+d^2)*(i+j+k) := by
    have hp : 0<1-s+d := by linarith only [su,hd]
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    rw [show (1-s+d)*(h*y+x*g)=((1-s+d)*h-d*x)*y+x*((1-s+d)*g+d*y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul sa fy' (abs_nonneg _) ((abs_nonneg _).trans sa),
      mul_le_mul ax' sf (abs_nonneg _) A,
      mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg (1-s+d)) (sq_nonneg d)) A) hj]
  have c₂ : ((h-H)*(y-z)+(x+z)*(g-H))*S=(h*y+x*g)*T := by
    unfold S T
    linear_combination -(x+y)*flat
  have eq : |(h-H)*(y-z)+(x+z)*(g-H)| *S=|h*y+x*g| *|T| := by
    simpa only [abs_mul,abs_of_pos pos] using congrArg abs c₂
  rcases cut with ⟨e,_,rad⟩|⟨e,mg₂,rad⟩
  · refine Or.inl ⟨e,le_of_mul_le_mul_right ?_ pos⟩
    linarith only [eq,mul_le_mul (cap.trans rad) ratio (abs_nonneg _) (by norm_num)]
  · have ratio₂ : |T|≤432/100*S := by
      linarith only [rough,cross,mul_le_mul_of_nonneg_right mg₂ xy,mul_nonneg hj xy,xy]
    refine Or.inr ⟨e,le_of_mul_le_mul_right ?_ pos⟩
    linarith only [eq,mul_le_mul (cap.trans rad) ratio₂ (abs_nonneg _) (by norm_num),pos]

theorem least_sign {a b c x y z : ℤ} (ha : 0<a) (ab : a<b) (bc : b< c)
    (p : List.Perm [|x|,|y|,|z|] [a,b,c]) :
    |a+b-c|≤ max |x| |y-z| := by
  have h : a∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
  have i : b∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
  have j : c∈[|x|,|y|,|z|] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h i j
  have m := abs_sub_abs_le_abs_sub y z
  have n := abs_sub_abs_le_abs_sub z y
  rw [abs_sub_comm] at n
  rw [abs_le]
  constructor <;> omega

theorem normal_scale {n : ℕ} {A B C : R3} {E W : Z3} {L : ℤ}
    (p : (2*(n:ℝ)+3) • (A-B) = (24:ℝ) • real3 E)
    (r : (2*(n:ℝ)+3) • (C-B) = (24:ℝ) • real3 W)
    (v : |(ph A-ph B)*(px C-px B)+(px B+ -px A)*(ph C-ph B)|≤(L:ℝ)/1000) :
    4000*|(normal E W).2.1-(normal E W).2.2|≤L*(2*(n:ℤ)+3)^2 := by
  obtain ⟨x,y,z⟩ := components p
  obtain ⟨x',y',z'⟩ := components r
  let N := 2*((n:ℝ)+1)+1
  have f : N^2*((ph A-ph B)*(px C-px B)+(px B+ -px A)*(ph C-ph B)) =
      4*(((normal E W).2.1:ℝ)-(normal E W).2.2) := by
    unfold normal N
    push_cast
    rw [show px B+ -px A= -(px A-px B) by ring,neg_mul,← sub_eq_add_neg]
    rw [show ∀ a b c d N : ℝ, N^2*(a*b-c*d)=(N*a)*(N*b)-(N*c)*(N*d) by intros;ring]
    rw [y,x',x,y']
    ring
  have l := congrArg abs f
  rw [abs_mul,abs_of_nonneg (sq_nonneg N),abs_mul] at l
  norm_num at l
  have nv := mul_le_mul_of_nonneg_left v (sq_nonneg N)
  unfold N at *
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  linarith only [l,nv]

theorem sharpen {Q : ℤ} (vt : valid Q) {n : ℕ} {a b c : ℤ}
    (ht : highAt n a b c Q) (rem : remaining n a b c) :
    (Q=369800 ∧ 4000*|a+b-c|≤220*(2*(n:ℤ)+3)^2) ∨
    (Q=373000 ∧ 4000*|a+b-c|≤132*(2*(n:ℤ)+3)^2) := by
  obtain ⟨A,B,C,s,d,t,i,j,k,w,⟨flat,E,W,p,r,u⟩,lim,q,hi,hj,hk,hw,ha,hb,hc,sa,sf⟩ := focus vt ht rem
  obtain ⟨f,g,l⟩ := orient_boxes hw ha hb hc
  have e := bound_pair q hi hj hk f g l (by unfold signed at sa;simpa only [mul_neg,sub_neg_eq_add,neg_neg] using sa) sf (height_eq w flat)
  have h₁ := scaled lim p r
  have z := least_sign (x:=(normal E W).1) (y:=(normal E W).2.1)
    (z:=(normal E W).2.2) rem.1 rem.2.1 rem.2.2.1 u
  have pos := sq_nonneg (2*(n:ℤ)+3)
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩
  · have h₂ := normal_scale (L:=220) p r (by push_cast; rwa [add_comm (px B)])
    norm_num at h₁
    omega
  · have h₂ := normal_scale (L:=132) p r (by push_cast; rwa [add_comm (px B)])
    norm_num at h₁
    omega

theorem restart {n : ℕ} {a b c : ℤ} (ht : 60≤(n:ℤ)+1) (rem : remaining n a b c) :
    highAt n a b c 373850 := by
  by_cases hs : 80≤(n:ℤ)+1
  · exact Tilt.start80 hs rem
  have u : 59≤n := by omega
  have v : n≤78 := by omega
  have g : 373000*(2*(n:ℤ)+3)^3+220000*(2*(n:ℤ)+3)^2≤8000000*((target n:ℤ)+1) ∧
      373850*(2*(n:ℤ)+3)^3+132000*(2*(n:ℤ)+3)^2≤8000000*((target n:ℤ)+1) := by
    interval_cases n <;> decide +kernel
  have z := sharpen (Or.inl rfl) (Tilt.start60 ht rem) rem
  have e : highAt n a b c 373000 := by
    unfold highAt
    rcases z with ⟨_,r⟩|⟨x,_⟩
    · linarith only [g.1,r]
    · contradiction
  have p := sharpen (Or.inr rfl) e rem
  unfold highAt
  rcases p with ⟨x,_⟩|⟨_,r⟩
  · contradiction
  · linarith only [g.2,r]

end Dual
namespace Final

theorem s_range {s : ℝ} (hs : 0≤ s) (high : 373850≤1000000*(s-s^3)) :
    495/1000≤ s ∧ s≤656/1000 := by
  have tangent (d : ℝ) (hd : 0≤d) := mul_nonneg (sq_nonneg (s-d)) (show 0≤ s+2*d by linarith)
  constructor
  · linarith only [high,tangent (495/1000) (by norm_num)]
  · linarith only [high,tangent (656/1000) (by norm_num)]

def controlled {low : Bool} (s x y z : ℝ) (U V W : Law low) : Prop :=
  495/1000≤ s ∧ s≤656/1000 ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧ x+y+z=1 ∧
    34000*y+45000*z+tax s*x^3+((87000-tax s)*x^3+240000*x*x*(y+z))*U.tri V W fails ≤ 11051 ∧ tax s≤11051

theorem pin {n : ℕ} {a b c : ℤ} (ht : highAt n a b c 373850) (rem : remaining n a b c) :
    ∃ (low : Bool) (s x y z : ℝ) (U V W : Law low),
      let X := sample s x y z
      controlled s x y z U V W ∧
      pose 373850 n a b c (middle low s x y z) (U.bary X) (V.bary X) (W.bary X) := by
  obtain ⟨i,j,k,h₁,h₂,h₃,p⟩ := sorted_pose ht rem
  obtain ⟨A,B,C,g,h⟩ := oriented_pose p
  obtain ⟨low,s,x,y,z,hs,hu,hx,hy,hz,eq,e⟩ := split_direction h₁ h₂ h₃ (psize g.1)
  obtain ⟨U,V,W,a₁,a₂,a₃,b₁,b₂⟩ :=
    all_displacements hs hu hx hy hz eq e g.1 g.2.1 g.2.2.1
  norm_num only [Int.cast_ofNat] at h
  have q : 373850≤1000000*(s-s^3) := by
    rcases le_total (s-s^3) (3736/10000) with l|l
    · rw [max_eq_right l] at b₁; linarith only [h,b₁]
    · rw [max_eq_left l] at b₁; linarith only [h,b₁]
  obtain ⟨sl,su⟩ := s_range hs q
  refine ⟨low,s,x,y,z,U,V,W,⟨sl,su,hx,hy,hz,eq,?_⟩,?_⟩
  · constructor
    · linarith only [h,b₂]
    · unfold tax;linarith only [q]
  · rw [a₁,a₂,a₃,← e]
    exact g

theorem costs {A u τ β : ℝ} (ha : 34000*u≤A) (hu : 0≤u) (hx : u≤1)
    (ht : 0≤τ) (ht' : τ≤11051) (hb : 0≤β)
    (g : A+τ*(1-u)^3+((87000-τ)*(1-u)^3+240000*(1-u)*(1-u)*u)*β≤11051) :
    A+74500*β+1/2*τ≤11690 ∧ 87000*β+872/1000*τ≤11051 := by
  have hn := pow_nonneg (sub_nonneg.mpr hx) 3
  have a : A≤11051 := by
    have k := mul_nonneg (mul_nonneg (show (0:ℝ)≤240000 by norm_num) (sq_nonneg (1-u))) hu
    have l := mul_nonneg (show 0≤87000-τ by linarith) hn
    linarith only [g,mul_nonneg (mul_nonneg ht hn) (show (0:ℝ)≤1 by norm_num),
      mul_nonneg (add_nonneg k l) hb]
  have w : u≤326/1000 := by linarith
  let C := (87000-τ)*(1-u)^3+240000*(1-u)*(1-u)*u
  have c : 75949-54000*u ≤ C := by
    have r : 0≤66153-252153*u+164051*u^2 := by
      linarith only [w,sq_nonneg (u-326/1000)]
    unfold C
    linarith only [mul_nonneg hu r,mul_le_mul_of_nonneg_right ht' hn]
  change A+τ*(1-u)^3+C*β≤11051 at g
  have p : 0≤11690-A := by linarith
  constructor
  · have r : 74500*(11051-A)≤(11690-A)*C := by
      have cc : 75949-54000*A/34000≤C := by linarith
      linarith only [mul_le_mul_of_nonneg_left cc p,sq_nonneg (A-6301),a,ha,hu]
    have t : 1/2*(11051-A)≤(11690-A)*(1-u)^3 := by
      have h := mul_nonneg (sq_nonneg (1-u-730/1000)) (show 0≤1-u+2*(730/1000) by linarith)
      have v : 3*(730/1000)^2*(1-A/34000)-2*(730/1000)^3≤(1-u)^3 :=
        by linarith only [h,ha]
      linarith only [mul_le_mul_of_nonneg_left v p,sq_nonneg (A-9255),a,ha,hu]
    rcases eq_or_lt_of_le a with e|e
    · have j : 0<(1-u)^3 := pow_pos (by linarith) 3
      have k : 0<C := by linarith
      have z := (mul_eq_zero.mp (show τ*(1-u)^3=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_right j.ne'
      have b := (mul_eq_zero.mp (show C*β=0 by linarith [mul_nonneg k.le hb,mul_nonneg ht hn])).resolve_left k.ne'
      linarith
    apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
    linarith only [mul_le_mul_of_nonneg_left g p,mul_le_mul_of_nonneg_left r hb,
      mul_le_mul_of_nonneg_left t ht]
  have b : β≤1 := by
    by_contra! h
    linarith only [g,mul_nonneg ht hn,c,w,ha,hu,mul_lt_mul_of_pos_left h (show 0<C by linarith)]
  have j : A+87000*β*(1-u)^3≤11051 := by
    have k := mul_nonneg (mul_nonneg (sq_nonneg (1-u)) hu) hb
    unfold C at g
    linarith only [g,k,mul_nonneg (mul_nonneg ht hn) (sub_nonneg.mpr b)]
  have tan : 1-3*u≤(1-u)^3 := by
    linarith only [mul_nonneg (sq_nonneg u) (show 0≤3-u by linarith)]
  have bb : β≤128/1000 := by
    by_contra! h
    linarith only [j,ha,hu,tan,mul_le_mul_of_nonneg_right h.le hn]
  have d : A+(87000*β+872/1000*τ)*(1-u)^3≤11051 := by
    have k := mul_nonneg (mul_nonneg (sq_nonneg (1-u)) hu) hb
    unfold C at g
    linarith only [g,k,mul_nonneg (mul_nonneg ht hn) (sub_nonneg.mpr bb)]
  by_contra! h
  linarith only [d,ha,hu,tan,mul_lt_mul_of_pos_right h (show 0<(1-u)^3 by exact pow_pos (by linarith) 3)]
theorem sharpen {a b c β : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤ c)
    (small : β≤128/1000) (p : a+b+c≤4*β)
    (h : a+b+c-2*(a*b+b*c+c*a)≤β) : 67000*(a+b+c)≤74500*β := by
  let u := a+b+c
  have g : 3*u-2*u^2≤3*β := by
    unfold u
    linarith only [h,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have p₀ : 0≤u := by unfold u; linarith
  have p₁ : u≤512/1000 := by unfold u; linarith
  have k := mul_le_mul_of_nonneg_left p₁ p₀
  have p₂ : u≤195/1000 := by linarith only [g,k,small]
  have j := mul_le_mul_of_nonneg_left p₂ p₀
  have p₃ : u≤148/1000 := by linarith only [g,j,small]
  have i := mul_le_mul_of_nonneg_left p₃ p₀
  change 67000*u≤74500*β
  have p₄ : u≤143/1000 := by linarith only [g,i,small]
  linarith only [g,mul_le_mul_of_nonneg_left p₄ p₀,p₀]

theorem concentration {low : Bool} {s x y z : ℝ} {U V W : Law low}
    (c : controlled s x y z U V W) :
    ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low,
      good (code i) (code j) (code k)=true ∧
      34000*y+45000*z+67000*(U.missingMass i+V.missingMass j+W.missingMass k)+1/2*tax s≤11690 ∧
        U.missingMass i+V.missingMass j+W.missingMass k+tax s/92000≤142/1000 := by
  obtain ⟨sl,su,hx,hy,hz,eq,g,gt⟩ := c
  have tax₀ : 0≤tax s := by unfold tax;linarith [special_cap (s:=s) (by linarith) (by linarith)]
  let β := U.beta V W
  have nn : 0≤β := U.beta_nn V W
  have j := costs (A:=34000*y+45000*z) (u:=y+z) (by linarith) (by linarith)
    (by linarith) tax₀ gt nn (by rw [show 1-(y+z)=x by linarith]; exact g)
  obtain ⟨est,diff⟩ := j
  have small : U.beta V W ≤ 128/1000 := by
    change β≤128/1000
    linarith only [diff,tax₀]
  change 34000*y+45000*z+74500*U.beta V W+1/2*tax s≤11690 at est
  change 87000*U.beta V W+_≤_ at diff
  obtain ⟨i,hi,j,hj,k,hk,h,p⟩ := U.choose_tags V W (by linarith only [small])
  have w := sharpen (U.mass_nn i) (V.mass_nn j) (W.mass_nn k) small p (U.second_bound V W h)
  exact ⟨i,hi,j,hj,k,hk,h,by linarith only [est,w,diff,tax₀],by linarith only [w,diff,tax₀]⟩

theorem concentrated_pose {n : ℕ} {a b c : ℤ} (ht : highAt n a b c 373850)
    (rem : remaining n a b c) :
    ∃ (low : Bool) (s x y z : ℝ) (U V W : Law low),
      let X := sample s x y z
      controlled s x y z U V W ∧
      pose 373850 n a b c (middle low s x y z) (U.bary X) (V.bary X) (W.bary X) ∧
      ∃ i ∈ labels low, ∃ j ∈ labels low, ∃ k ∈ labels low,
        good (code i) (code j) (code k)=true ∧
        34000*y+45000*z+67000*(U.missingMass i+V.missingMass j+W.missingMass k)+1/2*tax s≤11690 ∧
        U.missingMass i+V.missingMass j+W.missingMass k+tax s/92000≤142/1000 := by
  obtain ⟨low,s,x,y,z,U,V,W,h,p⟩ := pin ht rem
  exact ⟨low,s,x,y,z,U,V,W,h,p,concentration h⟩

theorem offset {low : Bool} {s x y z : ℝ} {U V W : Law low}
    (q : controlled s x y z U V W) : 478/1000 ≤ s - shift low s y z := by
  obtain ⟨sl,su,hx,hy,hz,eq,g,gt⟩ := q
  let A := 34000*y+45000*z
  have a₀ : 0≤A := by unfold A;linarith
  have t₀ : 0≤tax s := by unfold tax;linarith [special_cap (s:=s) (by linarith) (by linarith)]
  have c : 0≤(87000-tax s)*x^3+240000*x*x*(y+z) := by
    have h : 0≤87000-tax s := by linarith
    positivity
  have e : A+tax s*x^3≤11051 := by
    unfold A
    exact le_trans (le_add_of_nonneg_right (mul_nonneg c (U.beta_nn V W))) g
  have a : A≤11051 := by linarith [mul_nonneg t₀ (pow_nonneg hx 3)]
  rcases le_total s (55/100) with h|h
  · have b : shift low s y z≤55/13500000*A := by
      unfold A
      have v := mul_le_mul_of_nonneg_right h hy
      have w := mul_le_mul_of_nonneg_right h hz
      cases low <;> simp [shift] <;> linarith
    by_contra! k
    have r : 15031-958/1000*A≤tax s := by
      unfold tax
      linarith only [k,b,a₀,mul_nonneg (sq_nonneg (s-505/1000)) (show 0≤ s+2*(505/1000) by linarith)]
    have p : 3*(81/100)^2*(1-A/34000)-2*(81/100)^3≤x^3 := by
      unfold A
      linarith only [eq,hz,mul_nonneg (sq_nonneg (x-81/100)) (show 0≤x+2*(81/100) by linarith)]
    have m := mul_le_mul r p (by linarith only [a]) t₀
    linarith only [m,e,a,a₀,sq_nonneg (A-6649)]
  unfold A at a
  have v := mul_le_mul_of_nonneg_right su hy
  have w := mul_le_mul_of_nonneg_right su hz
  cases low <;> simp [shift] <;> linarith

def nearBox (s d b u w m : ℝ) (v : R3) : Prop :=
  |px v-(1-s+d)*u|≤d*(1-|u|)+(522/1000*(1+|u|))*m ∧
  |ph v|≤(1-s)*(1-|u|)+d+522/1000*m ∧
  |pd v-(1-(1-s)*|u|)*w|≤b+(2-344/1000*|u|)*m ∧
  |pd v|≤1-(1-s)*|u|+505/1000*m ∧ |px v|≤1-s+d ∧ |pd v|≤1 ∧
  (|u|=1 → 1+d-b-2*m≤u*px v+w*pd v)

theorem coarse {i : Label} {s d b : ℝ} {v : R3} (h : box s d b i v)
    (hu : s≤1) (hd : 0≤d) :
    |px v|≤1-s+d ∧ |ph v|≤1-s+d ∧ |pd v|≤1 := by
  obtain ⟨a,_,x,y,_,z,_⟩ := h
  have l := abs_sub_le (px v) ((1-s+d)*cx i) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (show 0≤1-s+d by linarith)] at l
  have e := mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg (cx i))
  have f := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr a)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem near_point {i j : Label} {s d b : ℝ} {v : R3} (h : box s d b j v)
    (hi : |cx i|≤1) (wi : |cd i|=1)
    (hl : 495/1000≤ s) (hhu : s≤656/1000) (hd : 0≤d) (dh : 478/1000≤ s-d) (hb : d≤b) :
    nearBox s d b (cx i) (cd i) (mismatch i j) v := by
  have hu : s≤1 := by linarith
  obtain ⟨xx,_,zz⟩ := coarse h hu hd
  unfold mismatch nearBox
  split
  · rename_i eq
    simp only [cx,cd,← eq,mul_zero,add_zero]
    refine ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,xx,zz,?_⟩
    change |cx j|=1 → 1+d-b-0≤ cx j*px v+cd j*pd v
    intro p
    have g := h.2.2.1
    have k := h.2.2.2.2.1
    have wi : |cd j|=1 := h.2.1
    rw [p,abs_le] at g
    rw [p,abs_le] at k
    rcases eq_or_eq_neg_of_abs_eq (p.trans abs_one.symm) with e|e <;>
      rcases eq_or_eq_neg_of_abs_eq (wi.trans abs_one.symm) with w|w <;>
        rw [e] at g ⊢ <;> rw [w] at k ⊢ <;> norm_num at g k ⊢ <;> linarith
  obtain ⟨x,y,z⟩ := coarse h hu hd
  have e := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)
  have f := mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg (cx i))
  have l := abs_sub (px v) ((1-s+d)*cx i)
  rw [abs_mul,abs_of_nonneg (show 0≤1-s+d by linarith)] at l
  have k := abs_sub (pd v) ((1-(1-s)*|cx i|)*cd i)
  rw [abs_mul,wi,abs_of_nonneg (show 0≤1-(1-s)*|cx i| by linarith)] at k
  have g := mul_nonneg (show 0≤522/1000-(1-s+d) by linarith) (abs_nonneg (cx i))
  have j := mul_nonneg hd (sub_nonneg.mpr hi)
  have m := mul_le_mul_of_nonneg_right (show s≤656/1000 by exact hhu) (abs_nonneg (cx i))
  refine ⟨by linarith,by linarith,by linarith,by linarith,xx,zz,?_⟩
  intro p
  have q := abs_le.mp h.2.2.2.2.2.2.1
  have r := abs_le.mp h.2.2.2.2.2.2.2
  rcases eq_or_eq_neg_of_abs_eq (p.trans abs_one.symm) with e|e <;>
    rcases eq_or_eq_neg_of_abs_eq (wi.trans abs_one.symm) with w|w <;> rw [e,w,abs_one] <;> linarith

section
open OMA.S_oeis_a383579.PairGrid.Polar.Law

variable {low : Bool} (U : Law low)

theorem proj_avg (F : R3 → ℝ) (p q : R3) (h : ∀ v, F v=detR p q v) (X : Label → R3) :
    U.avg (fun i => F (X i)) = F (U.bary X) := by
  simp only [h,det_avg]

theorem abs_avg {F : Label → ℝ} {a b : ℝ} {G : Label → ℝ}
    (h : ∀ i ∈ labels low, |F i|≤a+b*G i) : |U.avg F|≤a+b*U.avg G := by
  have g := U.mono (G:=F) (F:=fun i => 0-(a+b*G i)) (fun i hi => by
    rw [zero_sub]; exact (abs_le.mp (h i hi)).1)
  have k := U.mono (F:=F) (G:=fun i => a+b*G i) (fun i hi => (abs_le.mp (h i hi)).2)
  simp only [sub,add,left,const] at g k
  rw [zero_sub] at g
  exact abs_le.mpr ⟨g,k⟩

theorem near_avg {X : Label → R3} {s d b u w : ℝ} {i : Label}
    (h : ∀ j ∈ labels low, nearBox s d b u w (mismatch i j) (X j)) :
    nearBox s d b u w (U.missingMass i) (U.bary X) := by
  have ex := proj_avg U px (0,1/12,0) (0,0,1) (by intro v; unfold px detR; ring) X
  have eh := proj_avg U ph (1/12,0,0) (0,1,-1) (by intro v; unfold ph detR; ring) X
  have ed := proj_avg U pd (1/12,0,0) (0,-1,-1) (by intro v; unfold pd detR; ring) X
  have r := abs_avg U (F:=fun j => px (X j)-(1-s+d)*u) (G:=mismatch i)
    (a:=d*(1-|u|)) (b:=522/1000*(1+|u|)) (fun j m => (h j m).1)
  have k := abs_avg U (F:=fun j => ph (X j)) (G:=mismatch i)
    (a:=(1-s)*(1-|u|)+d) (b:=522/1000) (fun j m => (h j m).2.1)
  have l := abs_avg U (F:=fun j => pd (X j)-(1-(1-s)*|u|)*w) (G:=mismatch i)
    (a:=b) (b:=2-344/1000*|u|) (fun j m => (h j m).2.2.1)
  have t := abs_avg U (F:=fun j => pd (X j)) (G:=mismatch i)
    (a:=1-(1-s)*|u|) (b:=505/1000) (fun j m => (h j m).2.2.2.1)
  have ax := abs_avg U (F:=fun j => px (X j)) (G:=mismatch i)
    (a:=1-s+d) (b:=0) (fun j m => by simpa using (h j m).2.2.2.2.1)
  have ad := abs_avg U (F:=fun j => pd (X j)) (G:=mismatch i)
    (a:=1) (b:=0) (fun j m => by simpa using (h j m).2.2.2.2.2.1)
  simp only [ex,ed,zero_mul,add_zero] at ax ad
  simp only [sub,const,ex,eh,ed] at r k l t
  refine ⟨r,k,l,t,ax,ad,?_⟩
  intro hu
  have p := U.mono (G:=fun j => u*px (X j)+w*pd (X j))
    (F:=fun j => 1+d-b-2*mismatch i j) (fun j m => (h j m).2.2.2.2.2.2 hu)
  simp only [add,sub,left,const,ex,ed] at p
  exact p
end

def band (s d b m : ℝ) : Prop :=
  495/1000≤ s ∧ s≤656/1000 ∧ 0≤d ∧ 3*d≤b ∧ 67000*b+67000*m≤11690 ∧ m≤142/1000 ∧
    478/1000≤ s-d ∧ s+1044/1000*m≤74/100 ∧ s+2*(b+m)≤94/100 ∧
    s+522/1000*m≤678/1000 ∧ s-2*(b+m)≥218/1000 ∧ s+b/2+m≤753/1000

theorem band_of_control {low : Bool} {s x y z m : ℝ} {U V W : Law low}
    (h : controlled s x y z U V W) (q : 34000*y+45000*z+67000*m+1/2*tax s≤11690 ∧ m+tax s/92000≤142/1000) (_hm : 0≤ m) :
    band s (shift low s y z) (drift s y z) m := by
  have off := offset h
  obtain ⟨a,c,_,hy,hz,_⟩ := h
  have hs : 0≤ s := by linarith
  have sy := mul_nonneg hs hy
  have sz := mul_nonneg hs hz
  have e := mul_le_mul_of_nonneg_right c hy
  have f := mul_le_mul_of_nonneg_right c hz
  obtain ⟨lim,cap⟩ := q
  have tax₀ : 0≤tax s := by unfold tax;linarith [special_cap hs (show s≤1 by linarith)]
  have cost : 67000*drift s y z+67000*m+1/2*tax s≤11690 := by unfold drift; linarith
  have d : 0≤ shift low s y z := by cases low <;> simp [shift] <;> linarith
  have b : 3*shift low s y z≤drift s y z := by cases low <;> simp [shift,drift] <;> linarith
  have tan (p : ℝ) (hp : 0≤p) :
      384901-1000000*(s-3*p^2*s+2*p^3)≤tax s := by
    unfold tax
    linarith only [mul_nonneg (sq_nonneg (s-p)) (show 0≤ s+2*p by linarith)]
  refine ⟨a,c,d,b,by linarith,by linarith,off,?_,?_,?_,?_,?_⟩
  · linarith only [cap,tan (602/1000) (by norm_num),a,c]
  · linarith only [cost,tan (596/1000) (by norm_num),a,c]
  · linarith only [cap,tan (626/1000) (by norm_num),a,c]
  · linarith only [cost,tan (55767/100000) (by norm_num),a,c]
  · linarith only [cost,cap,tan (608/1000) (by norm_num),a,c]

def closeTo (s d b : ℝ) (i : Label) (v : R3) (m : ℝ) : Prop :=
  0≤ m ∧ |cd i|=1 ∧ nearBox s d b (cx i) (cd i) m v

theorem close_to_tag {low : Bool} {s x y z : ℝ} {U V W : Law low} {m : ℝ}
    (h : controlled s x y z U V W) (_hm : 0≤ m)
    (h' : band s (shift low s y z) (drift s y z) m) (L : Law low)
    {i : Label} (hi : i∈labels low) :
    closeTo s (shift low s y z) (drift s y z) i (L.bary (sample s x y z)) (L.missingMass i) := by
  obtain ⟨a,c,hx,hy,hz,eq,_⟩ := h
  obtain ⟨_,_,d,b,q,_,ds,_⟩ := h'
  have p (j : Label) (hj : j ∈ labels low) :=
    vertex_box (show 0≤ s by linarith) (show s≤1 by linarith) hx hy hz eq hj
  refine ⟨L.mass_nn i,(p i hi).2.1,near_avg L ?_⟩
  intro j hj
  exact near_point (p j hj) (p i hi).1 (p i hi).2.1 a (by linarith) d (by linarith) (by linarith)

def focused (n : ℕ) (a b c : ℤ) : Prop :=
  ∃ (A B C : R3) (s d t i j k w : ℝ),
    frame n a b c A B C ∧ band s d t (i+j+k) ∧
    0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ |w|=1 ∧
    nearBox s d t (-1) w i A ∧ nearBox s d t 0 (-w) j B ∧ nearBox s d t 1 w k C

theorem focus_tags {n : ℕ} {a b c : ℤ} {A B C : R3} {s d t i j k : ℝ}
    {u v w : Label} (h : frame n a b c A B C) (p : band s d t (i+j+k))
    (r : closeTo s d t u A i) (l : closeTo s d t v B j) (m : closeTo s d t w C k)
    (z : tagged (code u) (code v) (code w)=true) : focused n a b c := by
  simp only [tagged,Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨⟨⟨⟨f,g⟩,e⟩,q⟩,o⟩ := z
  have f' : cx u= -1 := by norm_num [cx,f]
  have g' : cx v=0 := by norm_num [cx,g]
  have e' : cx w=1 := by norm_num [cx,e]
  have q' : cd w=cd u := by rw [cd,cd,q]
  have o' : cd v= -cd u := by simp [cd,o]; ring
  refine ⟨A,B,C,s,d,t,i,j,k,cd u,h,p,r.1,l.1,m.1,r.2.1,?_,?_,?_⟩
  · rw [← f']; exact r.2.2
  · rw [← g',← o']; exact l.2.2
  · rw [← e',← q']; exact m.2.2

theorem focus {n : ℕ} {a b c : ℤ} (ht : highAt n a b c 373850) (rem : remaining n a b c) :
    focused n a b c := by
  obtain ⟨low,s,x,y,z,U,V,W,h,p,i,hi,j,hj,k,hk,g,q⟩ := concentrated_pose ht rem
  have hm := add_nonneg (add_nonneg (U.mass_nn i) (V.mass_nn j)) (W.mass_nn k)
  have bnd := band_of_control h q hm
  have r := close_to_tag h hm bnd U hi
  have l := close_to_tag h hm bnd V hj
  have m := close_to_tag h hm bnd W hk
  have f : frame n a b c (U.bary (sample s x y z)) (V.bary (sample s x y z))
      (W.bary (sample s x y z)) := ⟨p.2.2.2.1,p.2.2.2.2.2⟩
  simp only [good,Bool.or_eq_true] at g
  rcases g with (((((g|g)|g)|g)|g)|g)
  · exact focus_tags f bnd r l m g
  · exact focus_tags f.cycle (by convert bnd using 1; ring) l m r g
  · exact focus_tags f.cycle.cycle (by convert bnd using 1; ring) m r l g
  · exact focus_tags f.flip.cycle.cycle (by convert bnd using 1; ring) r m l g
  · exact focus_tags f.flip (by convert bnd using 1; ring) m l r g
  · exact focus_tags f.flip.cycle (by convert bnd using 1; ring) l r m g

def corner (s d b i x h u : ℝ) : Prop :=
  |x-(1-s+d)|≤1044/1000*i ∧ |h|≤d+522/1000*i ∧ |u-s|≤b+1656/1000*i ∧ |u|≤ s+505/1000*i ∧ |x|≤1-s+d ∧ 1+d-b-2*i≤x+u

def center (_s d b j x u : ℝ) : Prop :=
  |x|≤d+522/1000*j ∧ |u+1|≤b+2*j ∧ |u|≤1+505/1000*j ∧ |u|≤1

theorem orient_abs {w : ℝ} (hw : |w|=1) (v r : ℝ) :
    |w*v-r|=|v-r*w| := by
  have f : w*w=1 := by rw [← sq,← sq_abs,hw,one_pow]
  rw [show w*v-r=w*(v-r*w) by linear_combination r*f,abs_mul,hw,one_mul]

theorem orient_boxes {s d b i j k w : ℝ} {A B C : R3} (hw : |w|=1)
    (ha : nearBox s d b (-1) w i A) (hb : nearBox s d b 0 (-w) j B)
    (hc : nearBox s d b 1 w k C) :
    corner s d b i (-px A) (ph A) (w*pd A) ∧ center s d b j (px B) (w*pd B) ∧
    corner s d b k (px C) (ph C) (w*pd C) := by
  norm_num [nearBox] at ha hb hc
  unfold corner center
  rw [orient_abs hw,orient_abs hw (pd C),show w*pd B+1=w*pd B-(-1) by ring,orient_abs hw,
      abs_mul w,abs_mul w,abs_mul w,hw]
  rw [show -px A-(1-s+d)= -(px A+(1-s+d)) by ring,abs_neg]
  norm_num [abs_neg]
  grind

theorem cross_lower {s d b i j k x h u y g v : ℝ}
    (q : band s d b (i+j+k)) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (a : corner s d b i x h u) (c : corner s d b k y g v) :
    272/1000≤x*v+y*u := by
  obtain ⟨sl,su,hd,hb,cost,mass,ds,sm,sm₂,sm₃,mg,extra⟩ := q
  let R := 1-s+d
  have bound {x h u i : ℝ} (p : corner s d b i x h u) (hi : 0 ≤ i) (hp : i≤142/1000) :
      0≤x ∧ x≤R ∧ 0≤ min u s ∧
      (1-s)*s-505/1000*b-1025/1000*i≤ s*x+R*(min u s-s) := by
    obtain ⟨xx,_,uu,_,cap,cp⟩ := p
    rw [abs_le] at xx uu cap
    unfold R
    have mn : s-b-1656/1000*i≤ min u s := le_min (by linarith) (by linarith)
    have m : 1+d-b-2*i≤x+min u s := by
      rw [← min_add_add_left]
      exact le_min cp (by linarith)
    refine ⟨by linarith,by linarith,le_trans (by linarith) mn,?_⟩
    have g := mul_le_mul_of_nonneg_left m (show 0≤1-s by linarith)
    have f := mul_nonneg hd (show 0≤ min u s by linarith)
    have k := mul_nonneg (show 0≤505/1000-(1-s) by linarith) (show 0≤b by linarith)
    rcases le_total s (1/2) with e|e
    · have q := mul_nonneg (show 0≤1-2*s by linarith) (show 0≤1-s+d-x by linarith)
      linarith only [g,f,k,q,mul_le_mul_of_nonneg_right sl hi,hi,hd]
    have q := mul_nonneg (show 0≤2*s-1 by linarith) (show 0≤x-(1-s+d-1044/1000*i) by linarith)
    linarith only [g,f,k,q,mul_le_mul_of_nonneg_right su hi,hi,hd]
  obtain ⟨x₁,x₂,_,p⟩ := bound a hi (by linarith)
  obtain ⟨y₁,y₂,_,r⟩ := bound c hk (by linarith)
  have u₁ := mul_nonneg (sub_nonneg.mpr x₂) (sub_nonneg.mpr (min_le_right v s))
  have u₂ := mul_nonneg (sub_nonneg.mpr y₂) (sub_nonneg.mpr (min_le_right u s))
  linarith only [p,r,u₁,u₂,mul_le_mul_of_nonneg_left (min_le_left u s) y₁,
    mul_le_mul_of_nonneg_left (min_le_left v s) x₁,mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr su),
    cost,su,hj,hd,hb]

theorem cross_upper {s d b i j k x h u z r : ℝ}
    (q : band s d b (i+j+k)) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (a : corner s d b i x h u) (c : center s d b j z r) :
    |x| * |r|+|z| * |u|≤584/1000 := by
  obtain ⟨sl,su,hd,hb,cost,mass,ds,sm,sm₂,sm₃,mg,extra⟩ := q
  obtain ⟨_,_,_,a₂,cap,_⟩ := a
  obtain ⟨c₁,_,_,cr⟩ := c
  have ax : |x|≤522/1000 := by linarith
  have au : |u|≤678/1000 := by linarith
  have cz : |z|≤91/1000 := by linarith
  linarith only [mul_le_mul ax cr (abs_nonneg _) (by norm_num),
    mul_le_mul cz au (abs_nonneg _) (by norm_num)]

theorem mid_height {s d b i j k x h u z H r y g v : ℝ}
    (q : band s d b (i+j+k)) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (a : corner s d b i x h u) (c : center s d b j z r) (f : corner s d b k y g v)
    (flat : (x*v+y*u)*H = h*(r*y-z*v)+g*(z*u+x*r)) :
    |H|≤215/100*(|h|+|g|) := by
  have ax := cross_lower q hi hj hk a f
  have cx := cross_upper q hi hj hk a c
  have cy := cross_upper (i:=k) (k:=i) (by convert q using 1; ring) hk hj hi f c
  have u₁ : |r*y-z*v|≤584/1000 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,mul_comm |r|]; exact cy
  have u₂ : |z*u+x*r|≤584/1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_comm]; exact cx
  have k₁ := abs_add_le (h*(r*y-z*v)) (g*(z*u+x*r))
  rw [← flat,abs_mul,abs_of_nonneg (show 0≤x*v+y*u by linarith),abs_mul,abs_mul] at k₁
  linarith only [k₁,mul_le_mul_of_nonneg_right ax (abs_nonneg H),
    mul_le_mul_of_nonneg_left u₁ (abs_nonneg h),mul_le_mul_of_nonneg_left u₂ (abs_nonneg g),
    abs_nonneg h,abs_nonneg g]

def boundsR (l r e f μ ν : ℝ) : Prop :=
  26/100≤l ∧ 26/100≤ r ∧ l≤613/1000 ∧ r≤613/1000 ∧ |l-r|≤182/1000 ∧
  1218/1000≤μ ∧ 1218/1000≤ν ∧ μ≤16775/10000 ∧ ν≤16775/10000 ∧ |e|≤330/1000 ∧ |f|≤330/1000 ∧
  644/1000≤l+r ∧ l+r≤1044/1000 ∧ |e+f|≤117/1000 ∧ |μ-ν|≤268/1000 ∧
  3*|e+f|≤l+r ∧ 2≤2*l+r+2*μ-ν ∧ 2≤2*r+l+2*ν-μ ∧
  157/100≤l+μ ∧ 157/100≤ r+ν ∧ 49/100+|μ-ν|≤l+r

set_option maxHeartbeats 3000000 in
theorem force_bounds {s d b i j k x h u z H r y g v : ℝ}
    (q : band s d b (i+j+k)) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (a : corner s d b i x h u) (c : center s d b j z r) (f : corner s d b k y g v)
    (flat : (x*v+y*u)*H = h*(r*y-z*v)+g*(z*u+x*r)) :
    boundsR (z+x) (y-z) (H-h) (g-H) (u-r) (v-r) := by
  have hh := mid_height q hi hj hk a c f flat
  obtain ⟨sl,su,hd,hb,cost,mass,ds,sm,sm₂,sm₃,mg,extra⟩ := q
  obtain ⟨a₁,a₂,a₃,a₄,ax,ac⟩ := a
  obtain ⟨c₁,c₂,c₃,cr⟩ := c
  obtain ⟨f₁,f₂,f₃,f₄,fy,fc⟩ := f
  have p := abs_sub H h
  have t := abs_sub g H
  rw [abs_le] at a₁ a₃ a₄ c₁ c₂ c₃ f₁ f₃ f₄ ax cr fy
  have hh₁ := abs_sub g h
  have hh₂ := abs_sub v u
  unfold boundsR
  rw [abs_le (a:=z+x-(y-z))]
  rw [show H-h+(g-H)=g-h by ring,show u-r-(v-r)= -(v-u) by ring,abs_neg,abs_le (a:=v-u)]
  have da := abs_le.mpr (show -(b+1656/1000*(i+k))≤v-u ∧ v-u≤b+1656/1000*(i+k) by constructor <;> linarith)
  have db := abs_le.mpr (show -(x+y-49/100)≤v-u ∧ v-u≤x+y-49/100 by constructor <;> linarith)
  repeat' apply And.intro
  all_goals linarith

set_option maxHeartbeats 5000000 in
theorem quantize {l r e f μ ν t : ℤ} {L R E F M N : ℝ}
    (ht : 60≤t) (q : boundsR L R E F M N)
    (h₁ : (2*(t:ℝ)+1)*L=2*l) (h₂ : (2*(t:ℝ)+1)*R=2*r)
    (h₃ : (2*(t:ℝ)+1)*E= -2*f) (h₄ : (2*(t:ℝ)+1)*F= -2*e)
    (h₅ : (2*(t:ℝ)+1)*M=2*ν) (h₆ : (2*(t:ℝ)+1)*N=2*μ) :
    shape t r l e f μ ν := by
  have tt : (60:ℝ)≤t := by exact_mod_cast ht
  have mul {x y : ℝ} (h : x≤y) := mul_le_mul_of_nonneg_left h (show 0≤2*(t:ℝ)+1 by linarith)
  obtain ⟨a,b,c,d,h,u,v,w,z,p,k,low,high,he,hf,joint,j₃,j₄,j₅,j₆,j₇⟩ := q
  rw [← le_sub_iff_add_le',abs_le] at j₇
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<3),abs_le] at joint
  rw [abs_le] at h p k he hf
  obtain ⟨i₁,i₂⟩ := h
  obtain ⟨j₁,j₂⟩ := p
  obtain ⟨k₁,k₂⟩ := k
  have mu : 20000*μ ≤16775*(2*t+1) := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    linarith only [mul z,h₆]
  have nu : 20000*ν ≤16775*(2*t+1) := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    linarith only [mul w,h₅]
  have diff : -268*(2*t+1)≤2000*(μ-ν) ∧ 2000*(μ-ν)≤268*(2*t+1) := by
    constructor <;> apply (Int.cast_le (R:=ℝ)).mp <;> push_cast <;> linarith only [mul hf.1,mul hf.2,h₅,h₆]
  have small : 100*μ≤169*t ∧ 100*ν≤169*t ∧ 100*(μ-ν)≤27*t ∧ 100*(-(μ-ν))≤27*t := by
    by_cases h₀ : 69≤t
    · omega
    interval_cases t <;> omega
  unfold shape
  simp only [abs_eq_max_neg,mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤3),mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤100),add_max,mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤1000),max_le_iff]
  refine ⟨by omega,?_⟩
  repeat' apply And.intro
  all_goals try omega
  all_goals
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    linarith only [tt,mul a,mul b,mul c,mul d,mul i₁,mul i₂,mul u,mul v,mul w,mul z,
      mul j₁,mul j₂,mul k₁,mul k₂,mul low,mul high,mul he.1,mul he.2,mul hf.1,mul hf.2,mul joint.1,mul joint.2,mul j₃,mul j₄,mul j₅,mul j₆,mul j₇.1,mul j₇.2,h₁,h₂,h₃,h₄,h₅,h₆]
theorem to_raw {n : ℕ} {a b c : ℤ} (ht : 60≤(n:ℤ)+1)
    (h : focused n a b c) : raw (n+1) a b c := by
  obtain ⟨A,B,C,s,d,t,i,j,k,w,⟨flat,E,W,p,r,u⟩,q,hi,hj,hk,hw,ha,hb,hc⟩ := h
  obtain ⟨f,g,l⟩ := orient_boxes hw ha hb hc
  have bounds := force_bounds q hi hj hk f g l (height_eq w flat)
  obtain ⟨x,y,z⟩ := components p
  obtain ⟨x',y',z'⟩ := components r
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℤ, (v=1 ∨ v= -1) ∧ (v:ℝ)=w := by
    rcases eq_or_eq_neg_of_abs_eq (hw.trans abs_one.symm) with h|h
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [h]⟩
  apply raw_of_edges hv u
  apply quantize ht bounds
  all_goals push_cast
  all_goals linarith only [x,y,x',y',congrArg (fun t => (v:ℝ)*t) z,
    congrArg (fun t => (v:ℝ)*t) z']

theorem recover_order {a b c x y z : ℤ} (ha : a<b) (hb : b< c)
    (hy : |x|<y) (hz : |x|<z) (p : List.Perm [|x|,|y|,|z|] [a,b,c]) :
    |x|=a ∧ ((y=b ∧ z=c) ∨ (z=b ∧ y=c)) := by
  have e := abs_nonneg x
  rw [abs_of_pos (show 0<y by omega),abs_of_pos (show 0<z by omega)] at p
  have f : |x|∈[a,b,c] := p.mem_iff.mp (by simp)
  have h : a∈[|x|,y,z] := p.mem_iff.mpr (by simp)
  have i : b∈[|x|,y,z] := p.mem_iff.mpr (by simp)
  have j : c∈[|x|,y,z] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at f h i j
  omega

theorem swap_shape {t r l e f μ ν : ℤ} (q : shape t r l e f μ ν) :
    shape t l r f e ν μ := by
  obtain ⟨ht,hr,hl,hr',hl',d,hu,hv,hu',hv',he,hf,lo,up,et,dt,joint,a₁,a₂,b₁,b₂,k⟩ := q
  exact ⟨ht,hl,hr,hl',hr',by rwa [abs_sub_comm],hv,hu,hv',hu',hf,he,by rwa [add_comm],by rwa [add_comm],by rwa [add_comm],by rwa [abs_sub_comm],by rwa [add_comm f e,add_comm l r],a₂,a₁,b₂,b₁,by rwa [abs_sub_comm,add_comm l r]⟩

def fit (t a b c : ℤ) : Prop :=
  ∃ r l e f μ ν, aligned a b c r l e f μ ν ∧ shape t r l e f μ ν

theorem fit.swap {t a b c : ℤ} (h : fit t a b c) : fit t a c b := by
  obtain ⟨r,l,e,f,μ,ν,⟨v,w,rfl,rfl,rfl,h,k,g,d⟩,q⟩ := h
  refine ⟨l,r,f,e,ν,μ,⟨(w.2,w.1),(v.2,v.1),?_,?_,?_,?_,?_,?_,?_⟩,swap_shape q⟩
  all_goals simp only [area]; first | ring1 | omega

theorem fit.neg {t a b c : ℤ} (h : fit t a b c) : fit t (-a) b c := by
  obtain ⟨r,l,e,f,μ,ν,⟨v,w,rfl,rfl,rfl,h,k,g,d⟩,q⟩ := h
  have p := swap_shape q
  refine ⟨l,r,-f,-e,ν,μ,⟨(-v.2,-v.1),(-w.2,-w.1),?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals first | simpa only [shape,abs_neg,← neg_add] using p | (simp only [area]; first | ring1 | omega)

theorem force_fit {t a b c : ℤ} (ha : a<b) (hb : b< c) (h : raw t a b c) : fit t a b c := by
  obtain ⟨x,y,z,r,l,e,f,μ,ν,w,q,p⟩ := h
  have hh : fit t x y z := ⟨r,l,e,f,μ,ν,w,q⟩
  have aux {x y z : ℤ} (a : fit t x y z) :
      1000*x≤146*t^2 ∧ 1000*(y+z)≥779*t^2 ∧ 100*(z-y)≤37*t^2 := by
    obtain ⟨_,_,_,_,_,_,b,d⟩ := a
    obtain ⟨u,v,_,k⟩ := weight_bounds b d
    exact ⟨u,v,k⟩
  have ht := q.1
  have t₂ := pow_pos (show 0<t by omega) 2
  have u : |x|<y := by rw [abs_lt]; constructor <;> linarith only [aux hh,aux hh.neg,t₂]
  have v : |x|<z := by rw [abs_lt]; constructor <;> linarith only [aux hh,aux hh.neg,aux hh.swap,t₂]
  obtain ⟨rfl,k⟩ := recover_order ha hb u v p
  have g : fit t |x| y z := by
    rcases le_total 0 x with e|e
    · rwa [abs_of_nonneg e]
    · rw [abs_of_nonpos e]; exact hh.neg
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  · exact g.swap

theorem large (n : ℕ) (hn : 59≤n) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) := by
  rw [remaining_iff n (by omega)]
  rintro ⟨a,b,c,h⟩
  have ht : 60≤(n:ℤ)+1 := by omega
  have p := to_raw ht (focus (Dual.restart ht h) h)
  obtain ⟨_,ha,hb,_,_,_,no,_⟩ := h
  obtain ⟨r,l,e,f,μ,ν,k,q⟩ := force_fit ha hb p
  exact no r l e f μ ν k q

end Final
end Polar
namespace Bits

def hit (u : ℕ) (i : ℤ) : Prop := 0≤ i ∧ u.testBit i.toNat = true

theorem hit.orl {u i} (v : ℕ) (h : hit u i) : hit (u ||| v) i :=
  ⟨h.1, by rw [Nat.testBit_or,h.2]; rfl⟩

theorem hit.orr {u i} (v : ℕ) (h : hit u i) : hit (v ||| u) i :=
  ⟨h.1, by rw [Nat.testBit_or,h.2,Bool.or_true]⟩

theorem hit.lift {u i} (k : ℕ) (h : hit u i) : hit (u <<< k) (i+k) := by
  obtain ⟨hi,e⟩ := h
  refine ⟨by omega,?_⟩
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),show (i+k).toNat-k=i.toNat by omega,e]
  rfl

def grow (u b c : ℕ) : ℕ :=
  u ||| (u <<< (c-b)) ||| (u <<< c) ||| (u <<< (c+b)) ||| (u <<< (2*c))

def disk (b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => grow (disk b c n) b c

theorem disk_hit {b c : ℕ} (bc : b≤ c) (n : ℕ) (y z : ℤ) (p : |y|+|z|≤(n:ℤ)) :
    hit (disk b c n) ((n:ℤ)*c+y*b+z*c) := by
  induction n generalizing y z with
  | zero =>
    have e : y=0 ∧ z=0 := by simp only [abs_eq_max_neg] at *; omega
    rw [e.1,e.2]
    norm_num [disk,hit,Nat.testBit_zero]
  | succ n ih =>
    rw [disk,grow]
    push_cast
    rcases lt_trichotomy z 0 with hz|rfl|hz
    · apply hit.orl; apply hit.orl; apply hit.orl; apply hit.orl
      convert ih y (z+1) (by simp only [abs_eq_max_neg] at *; omega) using 1; ring
    · rcases lt_trichotomy y 0 with hy|rfl|hy
      · apply hit.orl; apply hit.orl; apply hit.orl; apply hit.orr
        convert (ih (y+1) 0 (by simp only [abs_eq_max_neg] at *; omega)).lift (c-b) using 1
        rw [Nat.cast_sub bc]; ring
      · apply hit.orl; apply hit.orl; apply hit.orr
        convert (ih 0 0 (by simp only [abs_eq_max_neg] at *; omega)).lift c using 1; ring
      · apply hit.orl; apply hit.orr
        convert (ih (y-1) 0 (by simp only [abs_eq_max_neg] at *; omega)).lift (c+b) using 1; push_cast; ring
    · apply hit.orr
      convert (ih y (z-1) (by simp only [abs_eq_max_neg] at *; omega)).lift (2*c) using 1; push_cast; ring

def spread (d : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | k+1,u => let v := spread d k u; v ||| (v <<< (d <<< k))

theorem spread_hit {u i} (h : hit u i) (d k a : ℕ) (ha : a<2^k) :
    hit (spread d k u) (i+(a:ℤ)*d) := by
  induction k generalizing a with
  | zero =>
    have e : a=0 := by simp at ha; omega
    simpa only [spread,e,Nat.cast_zero,zero_mul,add_zero] using h
  | succ k ih =>
    rw [spread]
    by_cases p : a<2^k
    · exact (ih a p).orl _
    apply hit.orr
    rw [pow_succ] at ha
    convert (ih (a-2^k) (by omega)).lift (d <<< k) using 1
    rw [Nat.shiftLeft_eq,Nat.cast_sub (by omega : 2^k≤a)]
    push_cast
    ring

def layer (b c d k j n : ℕ) : ℕ :=
  let u := disk b c n <<< (j*c)
  spread (d+j) k u ||| spread (d-j) k u

def sweep (b c d k : ℕ) : ℕ → ℕ → ℕ
  | j,0 => layer b c d k j 0
  | j,n+1 => layer b c d k j (n+1) ||| sweep b c d k (j+1) n

theorem sweep_hit {a b c d k : ℕ} (bc : b≤ c) (ha : a<2^k)
    (x y z : ℤ) (j n : ℕ) (hd : j+n≤d) (jl : (j:ℤ)≤|x|)
    (p : |x|+|y|+|z|≤(j:ℤ)+n) :
    hit (sweep b c d k j n) (((j:ℤ)+n)*c+(a:ℤ)*d+x*a+y*b+z*c) := by
  by_cases g : |x|=(j:ℤ)
  · have h := (disk_hit bc n y z (by omega)).lift (j*c)
    have r : hit (layer b c d k j n) (((j:ℤ)+n)*c+(a:ℤ)*d+x*a+y*b+z*c) := by
      unfold layer
      rcases le_total 0 x with f|f
      · rw [abs_of_nonneg f] at g
        apply hit.orl
        convert spread_hit h (d+j) k a ha using 1
        rw [g]; push_cast; ring
      · rw [abs_of_nonpos f] at g
        apply hit.orr
        convert spread_hit h (d-j) k a ha using 1
        rw [Nat.cast_sub (by omega : j≤d),show x= -(j:ℤ) by omega]; push_cast; ring
    cases n with
    | zero => exact r
    | succ n => exact r.orl _
  · cases n with
    | zero => have h := abs_nonneg y; have l := abs_nonneg z; omega
    | succ n =>
      apply hit.orr
      convert sweep_hit (d:=d) bc ha x y z (j+1) n (by omega) (by omega) (by omega) using 1
      push_cast;ring
termination_by n

def blocks : ℕ → ℕ → ℕ
  | 0,u => u
  | k+1,u => let v := blocks k u; v &&& (v >>> (1 <<< k))

theorem block_hit {r u : ℕ} (k : ℕ) (h : ∀ i : ℕ, i<2^k → u.testBit (r+i)=true) :
    (blocks k u).testBit r=true := by
  induction k generalizing r with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    rw [blocks,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
    rw [pow_succ] at h
    refine ⟨ih (fun i p => h i (by omega)),ih ?_⟩
    intro i p
    rw [show 2^k+r+i=r+(2^k+i) by omega]
    exact h _ (by omega)

def reject (n T b c k h d : ℕ) : Bool :=
  let v := blocks h (sweep b c d k 0 n >>> (n*c))
  (v &&& (v >>> (T+1-2^h)) &&& spread d k 1) == 0

theorem reject_sound {n T a b c k h d : ℕ} (bc : b≤ c) (ha : a<2^k) (hd : n≤d)
    (ht : 2^h≤T+1) (r : reject n T b c k h d) (q : covered n T a b c) : False := by
  let u := sweep b c d k 0 n >>> (n*c)
  have e (m : ℕ) (p : m≤T) : u.testBit (a*d+m)=true := by
    obtain ⟨x,y,z,f,g⟩ := q m p
    have l := sweep_hit (d:=d) bc ha x y z 0 n (by omega) (by simp) (by omega)
    unfold u
    rw [Nat.testBit_shiftRight]
    convert l.2 using 1
    have t : (((0:ℕ):ℤ)+(n:ℤ))*c+(a:ℤ)*d+x*a+y*b+z*c=((n*c+(a*d+m):ℕ):ℤ) := by
      push_cast; linarith
    rw [t,Int.toNat_natCast]
  have p := block_hit (r:=a*d) (u:=u) h (fun i w => e i (by omega))
  have s := block_hit (r:=T+1-2^h+a*d) (u:=u) h (by
    intro i w
    rw [show T+1-2^h+a*d+i=a*d+(T+1-2^h+i) by omega]
    exact e _ (by omega))
  have t := (spread_hit (u:=1) (i:=0) (by unfold hit; decide) d k a ha).2
  simp only [zero_add,← Nat.cast_mul,Int.toNat_natCast] at t
  have f : blocks h u &&& (blocks h u >>> (T+1-2^h)) &&& spread d k 1 = 0 := by
    exact beq_iff_eq.mp r
  have g := congrArg (fun v : ℕ => v.testBit (a*d)) f
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,p,s,t] at g
  simp at g

def stage (n T h b c : ℕ) : Bool :=
  let k := Nat.log2 b + 1
  reject n T b c k h (2*n*max c (2^k)+n+1)

def row (n T h b : ℕ) : Bool :=
  let top := 2*n*(n+1)+1-b
  let bot := max (b+1) ((T+n-1)/n)
  (List.range (top+1-bot)).all (fun j => stage n T h b (bot+j))

def scan (n T h lo len : ℕ) : Bool :=
  (List.range len).all (fun j => row n T h (lo+j))

theorem stage_forbid {n T h a b c : ℕ} (ha : a<b) (hb : b< c)
    (ht : 2^h ≤ T+1) (test : stage n T h b c) (cov : covered n T a b c) : False :=
  reject_sound (d:=2*n*max c (2^(b.log2+1))+n+1) hb.le (ha.trans Nat.lt_log2_self)
    (by omega) ht test cov

theorem row_forbid {n T h a b c : ℕ} (hn : 5<n) (ha : a<b) (hb : b< c)
    (ht : 2^h ≤ T+1) (q : T≤n*c) (p : b+c≤2*n*(n+1)+1)
    (test : row n T h b) (cov : covered n T a b c) : False := by
  let bot := max (b+1) ((T+n-1)/n)
  have e : bot≤ c := max_le hb ((Nat.div_le_iff_le_mul_add_pred (by omega : 0<n)).mpr (by omega))
  have g := List.all_eq_true.mp test (c-bot) (List.mem_range.mpr (by dsimp [bot] at *;omega))
  change stage n T h b (bot+(c-bot))=true at g
  rw [Nat.add_sub_of_le e] at g
  exact stage_forbid ha hb ht g cov

theorem of_rows {n T h : ℕ} (hn : 5<n) (ht : 2^h≤T+1) (e : T=target n+1)
    (test : ∀ b : ℕ, 2≤b → b≤n*(n+1) → row n T h b=true) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) := by
  rw [remaining_iff n hn]
  rintro ⟨x,y,z,hx,xy,yz,p,f,_,_,_,_,one,ok⟩
  subst T
  have g := base_target hn
  have big : 2*n*(n+1)+1 ≤ target n+1 := by
    have l : ((2*n*(n+1):ℕ):ℤ) ≤ target n := by push_cast; exact g
    omega
  have cov : covered n (target n+1) x y z := shell_suffices
    (by rw [abs_of_pos hx];omega) (by rw [abs_of_pos (hx.trans xy)];omega)
    (by rw [abs_of_pos (hx.trans (xy.trans yz))];omega) ok one
  lift x to ℕ using hx.le
  lift y to ℕ using (by omega)
  lift z to ℕ using (by omega)
  have p' : y+z≤2*n*(n+1)+1 := by exact_mod_cast p
  have f' : target n+1≤n*z := by exact_mod_cast f
  have h : y≤n*(n+1) := by rw [mul_assoc] at p'; omega
  exact row_forbid hn (by omega) (by omega) ht f' p' (test y (by omega) h) cov

theorem of_scan {n T h : ℕ} (hn : 5<n) (ht : 2^h≤T+1) (e : T=target n+1)
    (test : scan n T h 2 (n*(n+1)-1)=true) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) := by
  apply of_rows hn ht e
  intro b p q
  have t := List.all_eq_true.mp test (b-2) (List.mem_range.mpr (by omega))
  change row n T h (2+(b-2))=true at t
  rwa [Nat.add_sub_of_le p] at t

theorem join_scan {n T h lo len r : ℕ}
    (left : scan n T h lo len=true) (right : scan n T h (lo+len) r=true) :
    scan n T h lo (len+r)=true := by
  unfold scan at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range] at hi
  by_cases p : i<len
  · exact left i (List.mem_range.mpr p)
  have g := right (i-len) (List.mem_range.mpr (by omega))
  rwa [show lo+len+(i-len)=lo+i by omega] at g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_7 : scan 6 130 7 2 5=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_12 : scan 6 130 7 2 10=true := by
  apply join_scan (r:=5) six_7
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_17 : scan 6 130 7 2 15=true := by
  apply join_scan (r:=5) six_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_22 : scan 6 130 7 2 20=true := by
  apply join_scan (r:=5) six_17
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_27 : scan 6 130 7 2 25=true := by
  apply join_scan (r:=5) six_22
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_32 : scan 6 130 7 2 30=true := by
  apply join_scan (r:=5) six_27
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_37 : scan 6 130 7 2 35=true := by
  apply join_scan (r:=5) six_32
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_42 : scan 6 130 7 2 40=true := by
  apply join_scan (r:=5) six_37
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def six_43 : scan 6 130 7 2 41=true := by
  apply join_scan (r:=1) six_42
  decide +kernel

theorem six : a 6 = target 6 :=
  of_scan (n:=6) (T:=130) (h:=7) (by decide) (by decide) (by decide +kernel) six_43

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_7 : scan 7 197 7 2 5=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_12 : scan 7 197 7 2 10=true := by
  apply join_scan (r:=5) seven_7
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_17 : scan 7 197 7 2 15=true := by
  apply join_scan (r:=5) seven_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_22 : scan 7 197 7 2 20=true := by
  apply join_scan (r:=5) seven_17
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_27 : scan 7 197 7 2 25=true := by
  apply join_scan (r:=5) seven_22
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_32 : scan 7 197 7 2 30=true := by
  apply join_scan (r:=5) seven_27
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_37 : scan 7 197 7 2 35=true := by
  apply join_scan (r:=5) seven_32
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_42 : scan 7 197 7 2 40=true := by
  apply join_scan (r:=5) seven_37
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_47 : scan 7 197 7 2 45=true := by
  apply join_scan (r:=5) seven_42
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_52 : scan 7 197 7 2 50=true := by
  apply join_scan (r:=5) seven_47
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def seven_57 : scan 7 197 7 2 55=true := by
  apply join_scan (r:=5) seven_52
  decide +kernel

theorem seven : a 7 = target 7 :=
  of_scan (n:=7) (T:=197) (h:=7) (by decide) (by decide) (by decide +kernel) seven_57

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_7 : scan 8 278 8 2 5=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_12 : scan 8 278 8 2 10=true := by
  apply join_scan (r:=5) eight_7
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_17 : scan 8 278 8 2 15=true := by
  apply join_scan (r:=5) eight_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_22 : scan 8 278 8 2 20=true := by
  apply join_scan (r:=5) eight_17
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_27 : scan 8 278 8 2 25=true := by
  apply join_scan (r:=5) eight_22
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_32 : scan 8 278 8 2 30=true := by
  apply join_scan (r:=5) eight_27
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_37 : scan 8 278 8 2 35=true := by
  apply join_scan (r:=5) eight_32
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_42 : scan 8 278 8 2 40=true := by
  apply join_scan (r:=5) eight_37
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_47 : scan 8 278 8 2 45=true := by
  apply join_scan (r:=5) eight_42
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_52 : scan 8 278 8 2 50=true := by
  apply join_scan (r:=5) eight_47
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_57 : scan 8 278 8 2 55=true := by
  apply join_scan (r:=5) eight_52
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_62 : scan 8 278 8 2 60=true := by
  apply join_scan (r:=5) eight_57
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_67 : scan 8 278 8 2 65=true := by
  apply join_scan (r:=5) eight_62
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_72 : scan 8 278 8 2 70=true := by
  apply join_scan (r:=5) eight_67
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eight_73 : scan 8 278 8 2 71=true := by
  apply join_scan (r:=1) eight_72
  decide +kernel

theorem eight : a 8 = target 8 :=
  of_scan (n:=8) (T:=278) (h:=8) (by decide) (by decide) (by decide +kernel) eight_73

theorem finite_gap :
    (∀ n : ℕ, 5<n → a n = (Finset.range n).sup (fun m => (P n m).toNat)) ↔
      ∀ n : ℕ, 9≤n → n≤58 → ¬∃ x y z, remaining n x y z := by
  constructor
  · intro h n hl _
    exact (remaining_iff n (by omega)).mp (h n (by omega))
  intro h n hn
  by_cases high : 59≤n
  · exact Polar.Final.large n high
  by_cases low : 9≤n
  · exact (remaining_iff n hn).mpr (h n low (by omega))
  rcases show n=6 ∨ n=7 ∨ n=8 by omega with rfl|rfl|rfl
  · exact six
  · exact seven
  · exact eight

end Bits
end PairGrid
end OMA.S_oeis_a383579

namespace OMA.S_oeis_a383579.PairGrid.Bits.Dense
def stage (n T h b c : ℕ) : Bool :=
  let k := Nat.log2 b + 1
  reject n T b c k h (n*c+n+T+1)

def row (n T h b : ℕ) : Bool :=
  let top := 2*n*(n+1)+1-b
  let bot := max (b+1) ((T+n-1)/n)
  (List.range (top+1-bot)).all (fun j => stage n T h b (bot+j))

def scan (n T h lo len : ℕ) : Bool :=
  (List.range len).all (fun j => row n T h (lo+j))

theorem stage_forbid {n T h a b c : ℕ} (ha : a<b) (hb : b< c)
    (ht : 2^h ≤ T+1) (test : stage n T h b c) (cov : covered n T a b c) : False :=
  reject_sound (d:=n*c+n+T+1) hb.le (ha.trans Nat.lt_log2_self)
    (by omega) ht test cov

theorem row_forbid {n T h a b c : ℕ} (hn : 5<n) (ha : a<b) (hb : b< c)
    (ht : 2^h ≤ T+1) (q : T≤n*c) (p : b+c≤2*n*(n+1)+1)
    (test : row n T h b) (cov : covered n T a b c) : False := by
  let bot := max (b+1) ((T+n-1)/n)
  have e : bot≤ c := max_le hb ((Nat.div_le_iff_le_mul_add_pred (by omega : 0<n)).mpr (by omega))
  have g := List.all_eq_true.mp test (c-bot) (List.mem_range.mpr (by dsimp [bot] at *;omega))
  change stage n T h b (bot+(c-bot))=true at g
  rw [Nat.add_sub_of_le e] at g
  exact stage_forbid ha hb ht g cov

theorem of_rows {n T h : ℕ} (hn : 5<n) (ht : 2^h≤T+1) (e : T=target n+1)
    (test : ∀ b : ℕ, 2≤b → b≤n*(n+1) → row n T h b=true) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) := by
  rw [remaining_iff n hn]
  rintro ⟨x,y,z,hx,xy,yz,p,f,_,_,_,_,one,ok⟩
  subst T
  have g := base_target hn
  have big : 2*n*(n+1)+1 ≤ target n+1 := by
    have l : ((2*n*(n+1):ℕ):ℤ) ≤ target n := by push_cast; exact g
    omega
  have cov : covered n (target n+1) x y z := shell_suffices
    (by rw [abs_of_pos hx];omega) (by rw [abs_of_pos (hx.trans xy)];omega)
    (by rw [abs_of_pos (hx.trans (xy.trans yz))];omega) ok one
  lift x to ℕ using hx.le
  lift y to ℕ using (by omega)
  lift z to ℕ using (by omega)
  have p' : y+z≤2*n*(n+1)+1 := by exact_mod_cast p
  have f' : target n+1≤n*z := by exact_mod_cast f
  have h : y≤n*(n+1) := by rw [mul_assoc] at p'; omega
  exact row_forbid hn (by omega) (by omega) ht f' p' (test y (by omega) h) cov

theorem of_scan {n T h : ℕ} (hn : 5<n) (ht : 2^h≤T+1) (e : T=target n+1)
    (test : scan n T h 2 (n*(n+1)-1)=true) :
    a n = (Finset.range n).sup (fun m => (P n m).toNat) := by
  apply of_rows hn ht e
  intro b p q
  have t := List.all_eq_true.mp test (b-2) (List.mem_range.mpr (by omega))
  change row n T h (2+(b-2))=true at t
  rwa [Nat.add_sub_of_le p] at t

theorem join_scan {n T h lo len r : ℕ}
    (left : scan n T h lo len=true) (right : scan n T h (lo+len) r=true) :
    scan n T h lo (len+r)=true := by
  unfold scan at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range] at hi
  by_cases p : i<len
  · exact left i (List.mem_range.mpr p)
  have g := right (i-len) (List.mem_range.mpr (by omega))
  rwa [show lo+len+(i-len)=lo+i by omega] at g

theorem eleven_of_scan (h : scan 11 661 9 2 131=true) : a 11 = target 11 :=
  of_scan (n:=11) (T:=661) (h:=9) (by decide) (by decide) (by decide +kernel) h

end OMA.S_oeis_a383579.PairGrid.Bits.Dense

namespace OMA.S_oeis_a383579.PairGrid.Bits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_3 : scan 9 373 8 2 3=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_6 : scan 9 373 8 2 6=true := by
  apply join_scan (r:=3) nine_3
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_9 : scan 9 373 8 2 9=true := by
  apply join_scan (r:=3) nine_6
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_12 : scan 9 373 8 2 12=true := by
  apply join_scan (r:=3) nine_9
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_15 : scan 9 373 8 2 15=true := by
  apply join_scan (r:=3) nine_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_18 : scan 9 373 8 2 18=true := by
  apply join_scan (r:=3) nine_15
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_21 : scan 9 373 8 2 21=true := by
  apply join_scan (r:=3) nine_18
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_24 : scan 9 373 8 2 24=true := by
  apply join_scan (r:=3) nine_21
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_27 : scan 9 373 8 2 27=true := by
  apply join_scan (r:=3) nine_24
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_30 : scan 9 373 8 2 30=true := by
  apply join_scan (r:=3) nine_27
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_33 : scan 9 373 8 2 33=true := by
  apply join_scan (r:=3) nine_30
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_36 : scan 9 373 8 2 36=true := by
  apply join_scan (r:=3) nine_33
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_39 : scan 9 373 8 2 39=true := by
  apply join_scan (r:=3) nine_36
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_42 : scan 9 373 8 2 42=true := by
  apply join_scan (r:=3) nine_39
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_45 : scan 9 373 8 2 45=true := by
  apply join_scan (r:=3) nine_42
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_48 : scan 9 373 8 2 48=true := by
  apply join_scan (r:=3) nine_45
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_51 : scan 9 373 8 2 51=true := by
  apply join_scan (r:=3) nine_48
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_54 : scan 9 373 8 2 54=true := by
  apply join_scan (r:=3) nine_51
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_57 : scan 9 373 8 2 57=true := by
  apply join_scan (r:=3) nine_54
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_60 : scan 9 373 8 2 60=true := by
  apply join_scan (r:=3) nine_57
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_63 : scan 9 373 8 2 63=true := by
  apply join_scan (r:=3) nine_60
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_66 : scan 9 373 8 2 66=true := by
  apply join_scan (r:=3) nine_63
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_69 : scan 9 373 8 2 69=true := by
  apply join_scan (r:=3) nine_66
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_72 : scan 9 373 8 2 72=true := by
  apply join_scan (r:=3) nine_69
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_75 : scan 9 373 8 2 75=true := by
  apply join_scan (r:=3) nine_72
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_78 : scan 9 373 8 2 78=true := by
  apply join_scan (r:=3) nine_75
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_81 : scan 9 373 8 2 81=true := by
  apply join_scan (r:=3) nine_78
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_84 : scan 9 373 8 2 84=true := by
  apply join_scan (r:=3) nine_81
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_87 : scan 9 373 8 2 87=true := by
  apply join_scan (r:=3) nine_84
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def nine_89 : scan 9 373 8 2 89=true := by
  apply join_scan (r:=2) nine_87
  decide +kernel

theorem nine : a 9 = target 9 :=
  of_scan (n:=9) (T:=373) (h:=8) (by decide) (by decide) (by decide +kernel) nine_89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_3 : scan 10 501 8 2 3=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_6 : scan 10 501 8 2 6=true := by
  apply join_scan (r:=3) ten_3
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_9 : scan 10 501 8 2 9=true := by
  apply join_scan (r:=3) ten_6
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_12 : scan 10 501 8 2 12=true := by
  apply join_scan (r:=3) ten_9
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_15 : scan 10 501 8 2 15=true := by
  apply join_scan (r:=3) ten_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_18 : scan 10 501 8 2 18=true := by
  apply join_scan (r:=3) ten_15
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_21 : scan 10 501 8 2 21=true := by
  apply join_scan (r:=3) ten_18
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_24 : scan 10 501 8 2 24=true := by
  apply join_scan (r:=3) ten_21
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_27 : scan 10 501 8 2 27=true := by
  apply join_scan (r:=3) ten_24
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_30 : scan 10 501 8 2 30=true := by
  apply join_scan (r:=3) ten_27
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_33 : scan 10 501 8 2 33=true := by
  apply join_scan (r:=3) ten_30
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_36 : scan 10 501 8 2 36=true := by
  apply join_scan (r:=3) ten_33
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_39 : scan 10 501 8 2 39=true := by
  apply join_scan (r:=3) ten_36
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_42 : scan 10 501 8 2 42=true := by
  apply join_scan (r:=3) ten_39
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_45 : scan 10 501 8 2 45=true := by
  apply join_scan (r:=3) ten_42
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_48 : scan 10 501 8 2 48=true := by
  apply join_scan (r:=3) ten_45
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_51 : scan 10 501 8 2 51=true := by
  apply join_scan (r:=3) ten_48
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_54 : scan 10 501 8 2 54=true := by
  apply join_scan (r:=3) ten_51
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_57 : scan 10 501 8 2 57=true := by
  apply join_scan (r:=3) ten_54
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_60 : scan 10 501 8 2 60=true := by
  apply join_scan (r:=3) ten_57
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_63 : scan 10 501 8 2 63=true := by
  apply join_scan (r:=3) ten_60
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_66 : scan 10 501 8 2 66=true := by
  apply join_scan (r:=3) ten_63
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_69 : scan 10 501 8 2 69=true := by
  apply join_scan (r:=3) ten_66
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_72 : scan 10 501 8 2 72=true := by
  apply join_scan (r:=3) ten_69
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_75 : scan 10 501 8 2 75=true := by
  apply join_scan (r:=3) ten_72
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_78 : scan 10 501 8 2 78=true := by
  apply join_scan (r:=3) ten_75
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_81 : scan 10 501 8 2 81=true := by
  apply join_scan (r:=3) ten_78
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_84 : scan 10 501 8 2 84=true := by
  apply join_scan (r:=3) ten_81
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_87 : scan 10 501 8 2 87=true := by
  apply join_scan (r:=3) ten_84
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_90 : scan 10 501 8 2 90=true := by
  apply join_scan (r:=3) ten_87
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_93 : scan 10 501 8 2 93=true := by
  apply join_scan (r:=3) ten_90
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_96 : scan 10 501 8 2 96=true := by
  apply join_scan (r:=3) ten_93
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_99 : scan 10 501 8 2 99=true := by
  apply join_scan (r:=3) ten_96
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_102 : scan 10 501 8 2 102=true := by
  apply join_scan (r:=3) ten_99
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_105 : scan 10 501 8 2 105=true := by
  apply join_scan (r:=3) ten_102
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_108 : scan 10 501 8 2 108=true := by
  apply join_scan (r:=3) ten_105
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ten_109 : scan 10 501 8 2 109=true := by
  apply join_scan (r:=1) ten_108
  decide +kernel

theorem ten : a 10 = target 10 :=
  of_scan (n:=10) (T:=501) (h:=8) (by decide) (by decide) (by decide +kernel) ten_109

namespace Dense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_2 : scan 11 661 9 2 2=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_4 : scan 11 661 9 2 4=true := by
  apply join_scan (r:=2) eleven_2
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_6 : scan 11 661 9 2 6=true := by
  apply join_scan (r:=2) eleven_4
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_8 : scan 11 661 9 2 8=true := by
  apply join_scan (r:=2) eleven_6
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_10 : scan 11 661 9 2 10=true := by
  apply join_scan (r:=2) eleven_8
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_12 : scan 11 661 9 2 12=true := by
  apply join_scan (r:=2) eleven_10
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_14 : scan 11 661 9 2 14=true := by
  apply join_scan (r:=2) eleven_12
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_16 : scan 11 661 9 2 16=true := by
  apply join_scan (r:=2) eleven_14
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_18 : scan 11 661 9 2 18=true := by
  apply join_scan (r:=2) eleven_16
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_20 : scan 11 661 9 2 20=true := by
  apply join_scan (r:=2) eleven_18
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_22 : scan 11 661 9 2 22=true := by
  apply join_scan (r:=2) eleven_20
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_24 : scan 11 661 9 2 24=true := by
  apply join_scan (r:=2) eleven_22
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_26 : scan 11 661 9 2 26=true := by
  apply join_scan (r:=2) eleven_24
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_28 : scan 11 661 9 2 28=true := by
  apply join_scan (r:=2) eleven_26
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_30 : scan 11 661 9 2 30=true := by
  apply join_scan (r:=2) eleven_28
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_32 : scan 11 661 9 2 32=true := by
  apply join_scan (r:=2) eleven_30
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_34 : scan 11 661 9 2 34=true := by
  apply join_scan (r:=2) eleven_32
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_36 : scan 11 661 9 2 36=true := by
  apply join_scan (r:=2) eleven_34
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_38 : scan 11 661 9 2 38=true := by
  apply join_scan (r:=2) eleven_36
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_40 : scan 11 661 9 2 40=true := by
  apply join_scan (r:=2) eleven_38
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_42 : scan 11 661 9 2 42=true := by
  apply join_scan (r:=2) eleven_40
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_44 : scan 11 661 9 2 44=true := by
  apply join_scan (r:=2) eleven_42
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_46 : scan 11 661 9 2 46=true := by
  apply join_scan (r:=2) eleven_44
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_48 : scan 11 661 9 2 48=true := by
  apply join_scan (r:=2) eleven_46
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_50 : scan 11 661 9 2 50=true := by
  apply join_scan (r:=2) eleven_48
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_52 : scan 11 661 9 2 52=true := by
  apply join_scan (r:=2) eleven_50
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_54 : scan 11 661 9 2 54=true := by
  apply join_scan (r:=2) eleven_52
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_56 : scan 11 661 9 2 56=true := by
  apply join_scan (r:=2) eleven_54
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_58 : scan 11 661 9 2 58=true := by
  apply join_scan (r:=2) eleven_56
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_60 : scan 11 661 9 2 60=true := by
  apply join_scan (r:=2) eleven_58
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_62 : scan 11 661 9 2 62=true := by
  apply join_scan (r:=2) eleven_60
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_64 : scan 11 661 9 2 64=true := by
  apply join_scan (r:=2) eleven_62
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_66 : scan 11 661 9 2 66=true := by
  apply join_scan (r:=2) eleven_64
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_68 : scan 11 661 9 2 68=true := by
  apply join_scan (r:=2) eleven_66
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_70 : scan 11 661 9 2 70=true := by
  apply join_scan (r:=2) eleven_68
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_72 : scan 11 661 9 2 72=true := by
  apply join_scan (r:=2) eleven_70
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_74 : scan 11 661 9 2 74=true := by
  apply join_scan (r:=2) eleven_72
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_76 : scan 11 661 9 2 76=true := by
  apply join_scan (r:=2) eleven_74
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_78 : scan 11 661 9 2 78=true := by
  apply join_scan (r:=2) eleven_76
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_80 : scan 11 661 9 2 80=true := by
  apply join_scan (r:=2) eleven_78
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_82 : scan 11 661 9 2 82=true := by
  apply join_scan (r:=2) eleven_80
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_84 : scan 11 661 9 2 84=true := by
  apply join_scan (r:=2) eleven_82
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_86 : scan 11 661 9 2 86=true := by
  apply join_scan (r:=2) eleven_84
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_88 : scan 11 661 9 2 88=true := by
  apply join_scan (r:=2) eleven_86
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_90 : scan 11 661 9 2 90=true := by
  apply join_scan (r:=2) eleven_88
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_92 : scan 11 661 9 2 92=true := by
  apply join_scan (r:=2) eleven_90
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_94 : scan 11 661 9 2 94=true := by
  apply join_scan (r:=2) eleven_92
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_96 : scan 11 661 9 2 96=true := by
  apply join_scan (r:=2) eleven_94
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_98 : scan 11 661 9 2 98=true := by
  apply join_scan (r:=2) eleven_96
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_100 : scan 11 661 9 2 100=true := by
  apply join_scan (r:=2) eleven_98
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_102 : scan 11 661 9 2 102=true := by
  apply join_scan (r:=2) eleven_100
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_104 : scan 11 661 9 2 104=true := by
  apply join_scan (r:=2) eleven_102
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_106 : scan 11 661 9 2 106=true := by
  apply join_scan (r:=2) eleven_104
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_108 : scan 11 661 9 2 108=true := by
  apply join_scan (r:=2) eleven_106
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_110 : scan 11 661 9 2 110=true := by
  apply join_scan (r:=2) eleven_108
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_112 : scan 11 661 9 2 112=true := by
  apply join_scan (r:=2) eleven_110
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_114 : scan 11 661 9 2 114=true := by
  apply join_scan (r:=2) eleven_112
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_116 : scan 11 661 9 2 116=true := by
  apply join_scan (r:=2) eleven_114
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_118 : scan 11 661 9 2 118=true := by
  apply join_scan (r:=2) eleven_116
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_120 : scan 11 661 9 2 120=true := by
  apply join_scan (r:=2) eleven_118
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_122 : scan 11 661 9 2 122=true := by
  apply join_scan (r:=2) eleven_120
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_124 : scan 11 661 9 2 124=true := by
  apply join_scan (r:=2) eleven_122
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_126 : scan 11 661 9 2 126=true := by
  apply join_scan (r:=2) eleven_124
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_128 : scan 11 661 9 2 128=true := by
  apply join_scan (r:=2) eleven_126
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_130 : scan 11 661 9 2 130=true := by
  apply join_scan (r:=2) eleven_128
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def eleven_131 : scan 11 661 9 2 131=true := by
  apply join_scan (r:=1) eleven_130
  decide +kernel

theorem eleven : a 11 = target 11 := eleven_of_scan eleven_131
end Dense

theorem gap_after_eleven :
    (∀ n : ℕ, 5<n → a n = (Finset.range n).sup (fun m => (P n m).toNat)) ↔
      ∀ n : ℕ, 12≤n → n≤58 → ¬∃ x y z, remaining n x y z := by
  rw [finite_gap]
  constructor
  · intro h n hl hu
    exact h n (by omega) hu
  intro h n hl hu
  by_cases m : 12≤n
  · exact h n m hu
  apply (remaining_iff n (by omega)).mp
  rcases show n=9 ∨ n=10 ∨ n=11 by omega with rfl|rfl|rfl
  · exact nine
  · exact ten
  · exact Dense.eleven

end OMA.S_oeis_a383579.PairGrid.Bits

namespace OMA.S_oeis_a383579.PairGrid.Interval

theorem cancel_first {r l e f μ ν a b c : ℤ}
    (p : aligned a b c r l e f μ ν) (ha : 0≤a) (hb : 0≤b) (hc : b≤ c) (hh : 0≤ r+l) :
    |2*(r+l)*a-(b+c)*(|e+f|)| ≤ |ν-μ| *(c-b) := by
  obtain ⟨u,v,w,_⟩ := weight_id p
  have g : 2*(r+l)*a-(b+c)*(e+f)=(μ-ν)*(c-b) := by
    rw [v,w]
    linear_combination (r+l)*u
  have d := abs_sub_abs_le_abs_sub (2*(r+l)*a) ((b+c)*(e+f))
  have h := abs_sub_abs_le_abs_sub ((b+c)*(e+f)) (2*(r+l)*a)
  rw [abs_sub_comm] at h
  rw [g,abs_mul (μ-ν),abs_sub_comm μ ν,abs_of_nonneg (sub_nonneg.mpr hc),
    abs_of_nonneg (by positivity : 0≤2*(r+l)*a),abs_mul (b+c),
    abs_of_nonneg (by omega : 0≤b+c)] at d h
  rw [abs_le]
  omega

theorem cancel_slack {r l e f μ ν a b c t : ℤ}
    (p : aligned a b c r l e f μ ν) :
    2*(b+c)=(r+l)*(4*t-(r+l)-sumSlack t r l μ ν)+(r-l)*(ν-μ) := by
  rw [(weight_id p).2.1]
  unfold sumSlack
  ring

theorem joint_difference {r l e f μ ν t : ℤ} :
    |(r-l)+(ν-μ)|+2*|e+f| ≤ sumSlack t r l μ ν+4*penalty t r l e f μ ν+
      2*defect r l e f+2 := by
  unfold sumSlack penalty center defect
  simp only [abs_eq_max_neg]
  omega

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

theorem drop_weight {a B Δ h D E P W M N : ℤ} (p : |2*h*a-B*E|≤D*Δ)
    (hh : 0<h) (bound : N<B*W+2*a*P+M*Δ) :
    h*N<B*(h*W+E*P)+(h*M+D*|P|)*Δ := by
  have v := le_abs_self ((2*h*a-B*E)*P)
  rw [abs_mul] at v
  linarith only [v,mul_le_mul_of_nonneg_right p (abs_nonneg P),mul_lt_mul_of_pos_left bound hh]

theorem drop_gap {u v R P Δ : ℤ} (hu : 0<u) (hv : 0≤v) (hΔ : 0≤Δ)
    (w : u*Δ<R) (q : 0<P+v*Δ) : 0<R ∧ 0<P*u+R*v := by
  constructor
  · exact lt_of_le_of_lt (mul_nonneg hu.le hΔ) w
  · linarith only [mul_le_mul_of_nonneg_right w.le hv,mul_lt_mul_of_pos_left q hu]

theorem upper_product {r l e f μ ν t : ℤ} :
    4*((r-l)*(ν-μ)) ≤
      (sumSlack t r l μ ν+4*penalty t r l e f μ ν+2*defect r l e f+2-2*|e+f|)^2 := by
  have h := joint_difference (r:=r) (l:=l) (e:=e) (f:=f) (μ:=μ) (ν:=ν) (t:=t)
  have k := pow_le_pow_left₀ (abs_nonneg _) (le_sub_iff_add_le.mpr h) 2
  rw [sq_abs] at k
  linarith only [k,sq_nonneg ((r-l)-(ν-μ))]

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval
def shape (t r l e f μ ν : ℤ) : Prop :=
  12≤t ∧ 260*t≤1000*r ∧ 260*t≤1000*l ∧ 100*r≤62*t ∧ 100*l≤62*t ∧
    1000*|r-l|≤184*t ∧ 121*t≤100*μ ∧ 121*t≤100*ν ∧ 100*μ≤169*t ∧ 100*ν≤169*t ∧
    100*|e|≤34*t ∧ 100*|f|≤34*t ∧
    644*t≤1000*(r+l) ∧ 100*(r+l)≤106*t ∧ 1000*|e+f|≤118*t ∧ 100*|μ-ν|≤27*t ∧ 3*|e+f|≤ r+l ∧ 2*t≤2*r+l+2*μ-ν ∧ 2*t≤2*l+r+2*ν-μ ∧
    157*t≤100*(r+μ) ∧ 157*t≤100*(l+ν) ∧ 49*t+100*|μ-ν|≤100*(r+l)

theorem forced_cost {t r l e f μ ν x H D : ℤ} (sh : shape t r l e f μ ν)
    (hx' : t+|x|≤2*(r+l) ∨ t+|x|+2*|e+f|≤H+2*(r+l)) (hd : |x|+|D|≤t)
    (bad : expensive t r l e f μ ν x H D) (i j : ℤ) :
    t ≤ radii (x+i*r+j*l) (H-i*e-j*f) (D+i*μ-j*ν) := by
  by_contra! low
  obtain ⟨ht,hr,hl,_,_,_,hu,hv,pu,pv,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have g := neighbor (by omega) (by omega) (by omega) (by omega) (by omega)
    joint.2.1 joint.2.2.1 (by omega) (by omega) hx' hd low
  obtain ⟨w₀,w₁,w₂,w₃,w₄,w₅,w₆⟩ := bad
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [zero_mul,one_mul,neg_one_mul,add_zero,sub_zero,sub_neg_eq_add,← sub_eq_add_neg] at low <;>
    omega

theorem missing {n T : ℕ} {a b c r l e f μ ν x H D : ℤ} (basis : aligned a b c r l e f μ ν)
    (sh : shape (n+1) r l e f μ ν) (cov : covered n T a b c) (ht : 1≤T)
    (hx' : (n:ℤ)+1+|x|≤2*(r+l) ∨ (n:ℤ)+1+|x|+2*|e+f|≤H+2*(r+l)) (hd : |x|+|D|≤(n:ℤ)+1)
    (par : (H-D)%2=0) (bad : expensive (n+1) r l e f μ ν x H D) :
    2*(T:ℤ) < |2*a*x+(b+c)*H-(c-b)*D| := by
  obtain ⟨v,w,hu,hv,hw,g₁,g₂,g₃,g₄⟩ := basis
  let y := (H+D)/2
  let z := (H-D)/2
  have hy : y+z=H := by unfold y z; omega
  have hz : y-z=D := by unfold y z; omega
  have one : shortened n a b c 1 := by simpa [shortened] using cov 1 ht
  have miss : ¬shortened n a b c (x*a+y*b+z*c) := by
    apply no_short_shift hu hv hw one
    rintro ⟨j,i⟩
    simp only [dot,hy,hz]
    rw [show x+(l*j+r*i) = x+i*r+j*l by ring,
        show H+(v.1*j+v.2*i)+(w.1*j+w.2*i)=H-i*e-j*f by
          linarith only [congrArg (fun t : ℤ => t*i) g₁,congrArg (fun t : ℤ => t*j) g₂],
        show D+(v.1*j+v.2*i)-(w.1*j+w.2*i)=D+i*μ-j*ν by
          linarith only [congrArg (fun t : ℤ => t*i) g₃,congrArg (fun t : ℤ => t*j) g₄]]
    exact forced_cost sh hx' hd bad i j
  rw [← hy,← hz,show 2*a*x+(b+c)*(y+z)-(c-b)*(y-z)=2*(x*a+y*b+z*c) by ring,abs_mul]
  let q := x*a+y*b+z*c
  change ¬shortened n a b c q at miss
  change 2*(T:ℤ) < |(2:ℤ)| * |q|
  rw [abs_of_pos (zero_lt_two : (0:ℤ)<2)]
  by_contra! low
  rw [abs_eq_max_neg] at low
  apply miss
  rcases le_total 0 q with g|g
  · simpa [shortened,Int.toNat_of_nonneg g] using cov q.toNat (by omega)
  obtain ⟨i,j,k,eq,co⟩ := cov (-q).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤ -q)] at eq
  exact ⟨-i,-j,-k,by linarith,by simpa using co⟩

theorem cubic_floor {n : ℕ} (hn : 12≤(n:ℤ)+1) :
    3*((n:ℤ)+1)^3 ≤ 10*(target n:ℤ) := by
  by_cases big : 60≤(n:ℤ)+1
  · exact PairGrid.cubic_floor big
  have a : 11≤n := by omega
  have b : n≤58 := by omega
  interval_cases n <;> decide +kernel

theorem weight_bounds {t a b c r l e f μ ν : ℤ}
    (basis : aligned a b c r l e f μ ν) (sh : shape t r l e f μ ν) :
    1000*a≤146*t^2 ∧ 1000*(b+c)≥779*t^2 ∧ 100*(b+c)≤210*t^2 ∧ 100*(c-b)≤37*t^2 := by
  obtain ⟨p,q,h,_,_⟩ := weight_id basis
  obtain ⟨ht,hr,hl,pr,pl,_,hu,hv,pu,pv,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  simp only [abs_eq_max_neg] at he hf
  refine ⟨?_,?_,?_,?_⟩
  · have v := mul_le_mul pu smallE (by have := abs_nonneg (e+f); omega) (by omega)
    have d := mul_le_mul smallD (show 100*|e|≤34*t by rw [abs_eq_max_neg]; omega)
      (by have := abs_nonneg e; omega) (by omega)
    rw [show 100*|μ-ν| * (100*|e|)=10000*(|μ-ν| * |e|) by ring,← abs_mul] at d
    linarith only [p,v,d,neg_le_abs ((μ-ν)*e),
      mul_le_mul_of_nonneg_left (le_abs_self (e+f)) (show 0≤μ by omega),sq_nonneg t]
  · linarith only [q,mul_le_mul_of_nonneg_right lowH (show 0≤t by omega),
      mul_le_mul_of_nonneg_left hv (show 0≤ r by omega),mul_le_mul_of_nonneg_left hu (show 0≤l by omega),sq_nonneg t]
  · linarith only [sq_nonneg t,q,mul_le_mul pr pv (by omega) (by omega),mul_le_mul pl pu (by omega) (by omega)]
  · linarith only [sq_nonneg t,h,mul_le_mul_of_nonneg_right highH (show 0≤t by omega),mul_le_mul (show 100*f≤34*t by omega) (show r≤ r by omega) (by omega) (by omega),
      mul_le_mul (show 100*(-e)≤34*t by omega) (show l≤l by omega) (by omega) (by omega)]

theorem edge_lengths {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) :
    r+μ≤2*(n:ℤ)+1 ∧ l+ν≤2*(n:ℤ)+1 := by
  let t : ℤ := n+1
  let x := (43*t+100)/200
  obtain ⟨A,_,_,C⟩ := weight_bounds basis sh
  have gap : 100*|μ-ν|≤27*t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
    exact smallD
  have sh₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,hu,hv,pu,pv,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  obtain ⟨_,_,_,jointR,jointL,Dgap⟩ := joint
  have xe : 16*t≤100*x ∧ 1000*x≤260*t ∧ 43*t-100<200*x := by unfold x t; omega
  have mid : 100*|x|≤59*t ∧ t+|x|≤2*(r+l) := by
    simp only [abs_eq_max_neg]
    unfold t at *
    omega
  have short (D : ℤ) (hD : D=t-x ∨ D= -(t-x)) :
      ¬expensive t r l e f μ ν x (D%2) D := by
    intro bad
    have d : |x|+|D|≤t := by
      simp only [abs_eq_max_neg]
      unfold t at *
      omega
    have par : (D%2-D)%2=0 := by omega
    have high := missing basis sh₀ cov (by omega) (Or.inl mid.2) d par bad
    have m := cubic_floor ht
    have L := mul_le_mul_of_nonneg_left xe.2.1 (show 0≤a by omega)
    have U : 0 ≤ 2*a*x := mul_nonneg (by omega) (by unfold t at *; omega)
    have F₀ := mul_le_mul (show 100*D≤84*t by omega) C (by omega) (by omega)
    have G₀ := mul_le_mul (show 100*(-D)≤84*t by omega) C (by omega) (by omega)
    have Y := mul_le_mul (show 12*(D%2)≤t by omega) (weight_bounds basis sh₀).2.2.1 (by omega) (by omega)
    have Z := mul_nonneg (show 0≤b+c by omega) (show 0≤D%2 by omega)
    have B₁ := mul_le_mul_of_nonneg_right A (show 0≤t by unfold t; omega)
    have B₂ := mul_le_mul_of_nonneg_right C (show 0≤t by unfold t; omega)
    unfold t at *
    rw [abs_eq_max_neg] at high
    push_cast at high
    rcases lt_max_iff.mp high with v|v <;>
      linarith only [v,m,L,U,F₀,G₀,Y,Z,B₁,B₂,pow_nonneg (show 0≤(n:ℤ)+1 by omega) 3]
  constructor
  · by_contra! h
    apply short (t-x) (Or.inl rfl)
    simp only [abs_eq_max_neg] at gap Dgap
    unfold t at *
    refine ⟨costPU ?_,costPU ?_,costNV ?_,costPV ?_,costNU ?_,costPU ?_,costNU ?_⟩ <;> omega
  · by_contra! h
    apply short (-(t-x)) (Or.inr rfl)
    simp only [abs_eq_max_neg] at gap Dgap
    unfold t at *
    refine ⟨costPV ?_,costPU ?_,costNV ?_,costPV ?_,costNU ?_,costPV ?_,costNV ?_⟩ <;> omega

theorem qk_range {t r l e f μ ν : ℤ} (sh : shape t r l e f μ ν)
    (a : r+μ≤2*t-1) (b : l+ν≤2*t-1) :
    let Q := center r l e f
    let K := penalty t r l e f μ ν
    260*t≤1000*(Q-K) ∧ 100*Q≤59*t ∧ 0≤K ∧ 1000*K≤151*t ∧
    |e+f|+|r-l|≤2*K+2+(2*t-r-μ)+(2*t-l-ν) := by
  obtain ⟨ht,hr,hl,pr,pl,d,_,_,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  have ep := abs_nonneg (e+f)
  have eb : 1000*|e+f|≤118*t := smallE
  have db : 1000*(r-l)≤184*t ∧ 1000*(l-r)≤184*t := by rw [abs_eq_max_neg] at d; omega
  clear he hf d
  intro Q K
  have eq : 2*Q≤ r+l+|e+f| ∧ r+l+|e+f|≤2*Q+1 := by unfold Q center; omega
  have a₁ : 2*(Q-r-K)≤2*t-r-μ+1 := by unfold K penalty Q; omega
  have a₂ : 2*(Q-l-K)≤2*t-l-ν+1 := by unfold K penalty Q; omega
  have pick : K=0 ∨ 2*K≤2*(Q-r)-(2*t-r-μ) ∨ 2*K≤2*(Q-l)-(2*t-l-ν) := by
    unfold K penalty Q
    omega
  have kp : 0≤K := le_max_left _ _
  have ss : |e+f|+|r-l|≤2*K+2+(2*t-r-μ)+(2*t-l-ν) := by
    rw [show |r-l|=max (r-l) (-(r-l)) from abs_eq_max_neg]
    omega
  have mn : r≤Q ∨ l≤Q := by omega
  exact ⟨by omega,by omega,kp,by omega,ss⟩

theorem center_cost {t r l e f μ ν D : ℤ} (sh : shape t r l e f μ ν)
    (hd : 0≤D ∧ D≤t-center r l e f ∧ D≤(if 0≤e+f then μ-t else ν-t)) :
    let Q := center r l e f
    expensive t r l e f μ ν (if 0≤e+f then Q else -Q) (t-Q) D := by
  obtain ⟨ht,hr,hl,pr,pl,_,u,v,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  intro Q
  have q : 2*Q≤ r+l+|e+f| ∧ 0≤Q ∧ 100*Q≤59*t := by
    have w : 1000*|e+f|≤118*t := smallE
    have p := abs_nonneg (e+f)
    unfold Q center
    omega
  have qlo : 2*Q+1≥ r+l := by unfold Q center; have := abs_nonneg (e+f);omega
  change 0≤D ∧ D≤t-Q ∧ _ at hd
  rw [abs_eq_max_neg] at he hf
  split
  · rename_i h
    rw [abs_of_nonneg h] at q smallE
    rw [if_pos h] at hd
    refine ⟨costPH ?_,costZU ?_,costZV ?_,costPV ?_,costZU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at q smallE
    rw [if_neg h] at hd
    refine ⟨costNH ?_,costZU ?_,costNV ?_,costZV ?_,costZU ?_,costPH ?_,costNH ?_⟩ <;> omega

theorem penalty_cost {t r l e f μ ν Q K : ℤ} (sh : shape t r l e f μ ν)
    (q : Q=center r l e f) (k : K=penalty t r l e f μ ν) (pos : 0<K)
    (lo : 260*t≤1000*(Q-K)) (hi : 100*Q≤59*t) :
    let X := Q-K
    ∃ D : ℤ, |D|=t-X ∧ expensive t r l e f μ ν (if 0≤e+f then X else -X) (t-Q-K) D := by
  intro X
  have pick : 2*X-r+μ≥2*t ∨ 2*X-l+ν≥2*t := by
    unfold penalty at k
    unfold X
    rw [← q] at k
    omega
  obtain ⟨ht,hr,hl,_,_,_,u,v,_,_,he,hf,lowH,highH,smallE,smallD,joint⟩ := sh
  rw [abs_eq_max_neg] at he hf
  have sum : 2*Q≤ r+l+|e+f| := by rw [q]; unfold center; omega
  have eq : X=Q-K := rfl
  rcases pick with p|p <;> split
  · rename_i h
    rw [abs_of_nonneg h] at sum smallE
    refine ⟨t-X,by rw [abs_eq_max_neg]; omega,
      costPU ?_,costPU ?_,costPV ?_,costPV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at sum smallE
    refine ⟨-(t-X),by rw [abs_eq_max_neg]; omega,
      costNV ?_,costNU ?_,costNV ?_,costPV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonneg h] at sum smallE
    refine ⟨-(t-X),by rw [abs_eq_max_neg]; omega,
      costPV ?_,costPU ?_,costNV ?_,costPV ?_,costPU ?_,costPH ?_,costNH ?_⟩ <;> omega
  · rename_i h
    rw [abs_of_nonpos (by omega : e+f≤0)] at sum smallE
    refine ⟨t-X,by rw [abs_eq_max_neg]; omega,
      costNU ?_,costPU ?_,costNV ?_,costNV ?_,costNU ?_,costPH ?_,costNH ?_⟩ <;> omega

theorem height_estimate {t a b c r l e f μ ν K : ℤ} (ha : 0≤a) (_bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape t r l e f μ ν)
    (hk : 0≤K) (km : 1000*K≤151*t) (kx : 260*t≤1000*(center r l e f-K)) :
    let Q := center r l e f
    let δ := defect r l e f
    let x := location (Q-K) e f
    1000*(4*a*x+2*(b+c)*(t-Q-K)) ≤
      1000*((b+c)*(2*t-r-l+δ)+2*a*(|e+f|-δ))+1000*adjust e f μ ν K*(c-b)-2000*(b+c+2*a)*K := by
  intro Q δ x
  obtain ⟨A,B,_,_⟩ := weight_bounds basis sh
  obtain ⟨_,g,h,_,_⟩ := weight_id basis
  have eq : 2*a*(r+l)-(b+c)*(e+f)=(μ-ν)*(c-b) := by
    rw [g,h,(weight_id basis).1]
    ring
  have q : 2*Q=r+l+|e+f|-δ := by unfold Q δ center defect; omega
  have pos : 0≤δ := by unfold δ defect; omega
  have loss := mul_le_mul_of_nonneg_right
    (show 2000*(b+c)≤1000*(2*(b+c)) by linarith) hk
  have extra : 4*a*x-(b+c)*|e+f|-2*a*(|e+f|-δ-2*K) ≤ adjust e f μ ν K*(c-b) := by
    obtain ⟨ht,_,_,_,_,_,_,v,u,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
    unfold x location adjust
    split
    · rename_i pe
      rw [abs_of_nonneg pe] at q ⊢
      linarith only [eq,congrArg (fun z : ℤ => a*z) q,mul_nonneg ha pos,mul_nonneg ha hk]
    · have p : 0≤b+c := by linarith [sq_nonneg t]
      have uQ : 0≤Q-K := by unfold Q; omega
      split
      · rename_i h
        rw [abs_of_nonpos (by omega : e+f≤0)] at q ⊢
        have y : 0≤2*(Q-K)-(e+f)-(r+l)-δ-2*K := by
          unfold δ defect at *
          omega
        linarith only [eq,mul_nonneg ha y]
      · have y : 0≤2*(Q-K)+|e+f|-δ-2*K := by
          have := abs_nonneg (e+f)
          unfold δ defect Q at *
          omega
        linarith only [mul_nonneg ha y,mul_nonneg p (abs_nonneg (e+f))]
  linarith only [extra,loss,congrArg (fun z : ℤ => (b+c)*z) q]

theorem witness_bound {n : ℕ} {a b c r l e f μ ν K D : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c)
    (hk : 0≤K) (_km : 1000*K≤151*((n:ℤ)+1))
    (kx : 260*((n:ℤ)+1)≤1000*(center r l e f-K)) (hi : 100*center r l e f≤59*((n:ℤ)+1))
    (hd : center r l e f-K+|D|≤(n:ℤ)+1) (par : ((n:ℤ)+1-center r l e f-K-D)%2=0)
    (bad : expensive (n+1) r l e f μ ν (location (center r l e f-K) e f)
      ((n:ℤ)+1-center r l e f-K) D) :
    let t := (n:ℤ)+1
    4000*((target n:ℤ)+1) < 1000*centerBound t a b c r l e f +
      1000*adjust e f μ ν K*(c-b) - 2000*(b+c+2*a)*K - 2000*(c-b)*D := by
  intro t
  let Q := center r l e f
  let x := location (Q-K) e f
  let H := t-Q-K
  have x0 : |x|=Q-K := by
    unfold x location
    split <;> simp only [abs_eq_max_neg] <;> unfold Q <;> omega
  have hx : 100*|x|≤59*t := by rw [x0]; unfold Q t; omega
  have hxx : t+|x|+2*|e+f|≤H+2*(r+l) := by
    rw [x0]
    apply long_diagonal
    · unfold Q center; omega
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := sh
      exact z.1
  have m := missing basis sh cov (by omega) (Or.inr hxx) (by rw [x0];exact hd) par bad
  change 2*(((target n+1:ℕ):ℤ)) < |2*a*x+(b+c)*H-(c-b)*D| at m
  have sign : 0 ≤ 2*a*x+(b+c)*H-(c-b)*D := by
    by_contra! neg
    rw [abs_of_neg neg] at m
    push_cast at m
    have floor := cubic_floor sh.1
    obtain ⟨A,B,_,C⟩ := weight_bounds basis sh
    have ht : 0≤t := by unfold t; omega
    have g : 0≤H := by unfold H t Q; omega
    have hA := mul_le_mul (show 100*(-x)≤59*t by rw [abs_eq_max_neg] at hx; omega) A
      (by omega) (by omega)
    have hB := mul_le_mul B g (by omega) (by omega)
    have hC := mul_le_mul (show 100*D≤74*t by rw [abs_eq_max_neg] at hd; unfold t; omega) C
      (by omega) (by omega)
    unfold t at *
    linarith only [hA,hB,hC,m,floor,pow_nonneg (show 0≤(n:ℤ)+1 by omega) 3]
  rw [abs_of_nonneg sign] at m
  push_cast at m
  have bound := height_estimate ha bc basis sh hk _km kx
  change 1000*(4*a*x+2*(b+c)*H) ≤ 1000*centerBound t a b c r l e f +
    1000*adjust e f μ ν K*(c-b)-2000*(b+c+2*a)*K at bound
  linarith only [m,bound]

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

theorem exact_witnesses {n : ℕ} {a b c r l e f μ ν : ℤ}
    (ha : 0≤a) (bc : b≤ c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (n+1) r l e f μ ν)
    (cov : covered n (target n+1) a b c) :
    let t := (n:ℤ)+1
    let K := penalty t r l e f μ ν
    let Q := center r l e f
    let U := min (2*(t-Q)-|μ-ν|) (μ+ν-2*t)-2
    let V := 2*(t-Q+K)+|μ-ν|
    4*((target n:ℤ)+1) < centerBound t a b c r l e f - U*(c-b) ∧
    4*((target n:ℤ)+1) < centerBound t a b c r l e f + V*(c-b) - 2*(b+c+2*a)*K := by
  intro t K Q U V
  have ht : 12≤t := sh.1
  obtain ⟨h₁,h₂⟩ := edge_lengths ha bc basis sh cov
  obtain ⟨lo,hi,kp,km,_⟩ := qk_range sh (by omega) (by omega)
  change 260*t≤1000*(Q-K) at lo
  change 100*Q≤59*t at hi
  change 0≤K at kp
  change 1000*K≤151*t at km
  have nn := sub_nonneg.mpr bc
  have sh₀ := sh
  obtain ⟨_,_,_,_,_,_,hu,hv,_,_,_,_,_,_,_,δ,_⟩ := sh₀
  let cut := min (t-Q) (if 0≤e+f then μ-t else ν-t)
  let D := cut-(cut-(t-Q))%2
  have d : 0≤D ∧ D≤t-Q ∧ D≤(if 0≤e+f then μ-t else ν-t) := by
    unfold D cut t; split <;> omega
  have dp : U+adjust e f μ ν 0≤2*D := by
    unfold D cut adjust U t
    rw [abs_eq_max_neg]
    split_ifs <;> omega
  have up : 0≤U := by unfold U t; omega
  have vp : 0≤V := by unfold V; have := abs_nonneg (μ-ν); omega
  have par₀ : (t-Q-D)%2=0 := by unfold D;omega
  have z : 4*((target n:ℤ)+1) < centerBound t a b c r l e f - U*(c-b) := by
    have z := witness_bound (K:=0) (D:=D) ha bc basis sh cov le_rfl
      (by change 1000*0≤151*t; omega) (by change 260*t≤1000*(Q-0); omega) hi
      (by change Q-0+|D|≤t; rw [abs_eq_max_neg]; omega) (by change (t-Q-0-D)%2=0; omega)
      (by simp only [sub_zero]; exact center_cost sh d)
    have g := mul_le_mul_of_nonneg_left dp nn
    unfold t at *
    linarith only [z,g]
  refine ⟨z,?_⟩
  rcases eq_or_lt_of_le kp with u|u
  · rw [← u]
    linarith only [z,mul_nonneg up nn,mul_nonneg vp nn]
  obtain ⟨d',hd',bad⟩ := penalty_cost sh (Q:=Q) (K:=K) rfl rfl u lo hi
  change |d'|=t-(Q-K) at hd'
  have par : (t-Q-K-d')%2=0 := by rw [abs_eq_max_neg] at hd'; omega
  have w := witness_bound ha bc basis sh cov kp km lo hi
    (show Q-K+|d'|≤t by omega) par bad
  have v : adjust e f μ ν K-2*d'≤V := by
    unfold adjust V
    rw [abs_eq_max_neg] at hd' ⊢
    split_ifs <;> omega
  have adj := mul_le_mul_of_nonneg_right v nn
  unfold t at *
  linarith only [w,adj]

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval
def verdict (t T h E s S k K : ℤ) : Bool :=
  let δ := (h+E)%2
  let Q := (h+E)/2
  let d := min (184*t/1000) (S+2*K-E)
  let D := min (27*t/100) (S+2*K+1-E)
  let B := (h*(4*t-h-s)+d*D)/2
  let m := E-δ
  let U := h*(min (2*(t-Q)-D) (2*t-h-S)-2)-D*|m|
  let V := h*(2*(t-Q+K)+D)+D*(|m|+2*K)
  let R := B*(h*(2*t-h+δ)+E*m)-4*T*h
  let P := B*max 0 (h*(2*t-h+δ-2*k)+E*(m-2*k))-4*T*h
  decide (d<0 ∨ (0<U ∧ (R≤0 ∨ P*U+R*V≤0 ∨
    (s=3 ∧ S=3 ∧ K=0 ∧ h≤t+1 ∧ (2*R≤U*((2-E%2)*h-d*E) ∨ (t=15 ∧ E=1 ∧ (h=12 ∨ h=14)))))))

def prune (t T h E : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, s,S,k,K => verdict t T h E s S k K
  | i+1,s,S,k,K =>
    verdict t T h E s S k K ||
    if S=s ∧ K=k then false
    else if K=k ∨ (s≠S ∧ S-s≥2*(K-k)) then
      prune t T h E i s s k K && prune t T h E i (s+2) S k K
    else prune t T h E i s S k k && prune t T h E i s S (k+1) K

def heights (t T h : ℤ) : Bool :=
  decide (G8 t h ≤ 8*T+13*t) &&
  (List.range (118*t/1000+1).toNat).all fun j =>
    let E : ℤ := j
    let s := 2+(h+E)%2
    let S := 2*t-h-(42*t+99)/100
    prune t T h E (2*t).toNat s (s+2*((S-s)/2)) 0 (151*t/1000)

def verify (t T : ℤ) : Bool :=
  let l := (644*t+999)/1000
  (List.range (106*t/100+1-l).toNat).all fun j => heights t T (l+j)
end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_13 : verify 13 843 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_14 : verify 14 1047 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_15 : verify 15 1273 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_16 : verify 16 1561 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_17 : verify 17 1884 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_18 : verify 18 2237 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_19 : verify 19 2620 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_20 : verify 20 3041 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_21 : verify 21 3545 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_22 : verify 22 4087 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_23 : verify 23 4667 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_24 : verify 24 5285 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_25 : verify 25 5970 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_26 : verify 26 6741 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_27 : verify 27 7558 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_28 : verify 28 8421 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_29 : verify 29 9330 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_30 : verify 30 10343 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_31 : verify 31 11437 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_32 : verify 32 12585 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_33 : verify 33 13787 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_34 : verify 34 15043 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_35 : verify 35 16448 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_36 : verify 36 17921 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_37 : verify 37 19456 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_38 : verify 38 21053 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_39 : verify 39 22735 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_40 : verify 40 24573 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_41 : verify 41 26481 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_42 : verify 42 28459 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_43 : verify 43 30507 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_44 : verify 44 32685 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_45 : verify 45 35006 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_46 : verify 46 37405 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_47 : verify 47 39882 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_48 : verify 48 42437 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_49 : verify 49 45175 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_50 : verify 50 48035 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_51 : verify 51 50981 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_52 : verify 52 54013 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_53 : verify 53 57132 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_54 : verify 54 60493 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_55 : verify 55 63948 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_56 : verify 56 67497 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_57 : verify 57 71140 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_58 : verify 58 74923 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_59 : verify 59 78927 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked {n : ℕ} (lo : 12≤n) (hi : n≤58) :
    verify (n+1) ((target n:ℤ)+1) = true := by
  interval_cases n
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44
  · exact check_45
  · exact check_46
  · exact check_47
  · exact check_48
  · exact check_49
  · exact check_50
  · exact check_51
  · exact check_52
  · exact check_53
  · exact check_54
  · exact check_55
  · exact check_56
  · exact check_57
  · exact check_58
  · exact check_59

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

def contains (t T h E z w : ℤ) : Prop :=
  ∃ s S k K : ℤ, s≤z ∧ z≤S ∧ 0≤k ∧ k≤w ∧ w≤K ∧ verdict t T h E s S k K=true

theorem locate {t T h E z w : ℤ} (i : ℕ) {s S k K : ℤ} (l : s≤z) (u : z≤S) (e : z%2=s%2)
    (kp : 0≤k) (kl : k≤w) (ku : w≤K) (ok : prune t T h E i s S k K=true) :
    contains t T h E z w := by
  induction i generalizing s S k K with
  | zero => exact ⟨s,S,k,K,l,u,kp,kl,ku,ok⟩
  | succ i ih =>
    rw [prune,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · exact ⟨s,S,k,K,l,u,kp,kl,ku,ok⟩
    split at ok
    · contradiction
    split at ok <;> rw [Bool.and_eq_true] at ok
    · by_cases a : z=s
      · exact ih l a.le e kp kl ku ok.1
      · exact ih (by omega) u (by omega) kp kl ku ok.2
    · by_cases a : w=k
      · exact ih l u e kp kl a.le ok.1
      · exact ih l u e (by omega) (by omega) ku ok.2

theorem heights_ok {t T h : ℤ} (check : verify t T=true)
    (hl : 644*t≤1000*h) (hu : 100*h≤106*t) :
    G8 t h≤8*T+13*t ∧ heights t T h=true := by
  let l := (644*t+999)/1000
  have side : l≤h ∧ h≤106*t/100 := by unfold l;constructor <;> omega
  have p := List.all_eq_true.mp check (h-l).toNat
    (List.mem_range.mpr (by dsimp [l]; omega))
  change heights t T (l+↑(h-l).toNat)=true at p
  rw [show l+↑(h-l).toNat=h by dsimp [l];omega] at p
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp p).1,p⟩

theorem extract {t T h E z w : ℤ} (check : heights t T h=true)
    (el : 0≤E) (eu : 1000*E≤118*t) (zl : 2≤z) (zu : 100*z≤158*t-100*h)
    (e : z%2=(h+E)%2) (wl : 0≤w) (wu : 1000*w≤151*t) :
    contains t T h E z w := by
  unfold heights at check
  have p := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 E.toNat
    (List.mem_range.mpr (by omega))
  dsimp only at p
  rw [Int.toNat_of_nonneg el] at p
  exact locate _ (by omega) (by omega) (by omega) le_rfl wl (by omega) p

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

theorem relax {a B Δ h D E P W M N B' P' W' M' C : ℤ}
    (p : |2*h*a-B*E|≤D*Δ) (hh : 0<h) (hb : 0≤B) (hd : 0≤D) (he : 0≤E)
    (hΔ : 0≤Δ) (bound : N<B*W+2*a*P+M*Δ)
    (bb : B≤B') (pp : P≤P') (ww : W≤W') (mm : M≤M') (cc : |P|≤C)
    (pos : 0≤h*W'+E*P') :
    h*N < B'*(h*W'+E*P')+(h*M'+D*C)*Δ := by
  have f := drop_weight p hh bound
  have l := add_le_add (mul_le_mul_of_nonneg_left ww hh.le) (mul_le_mul_of_nonneg_left pp he)
  have k := add_le_add (mul_le_mul_of_nonneg_left mm hh.le) (mul_le_mul_of_nonneg_left cc hd)
  linarith only [f,mul_le_mul_of_nonneg_left l hb,mul_le_mul_of_nonneg_right bb pos,mul_le_mul_of_nonneg_right k hΔ]

theorem second_relax {a B Δ h D E P W M N B' P' W' M' C : ℤ}
    (p : |2*h*a-B*E|≤D*Δ) (hh : 0<h) (hb : 0≤B) (hd : 0≤D) (he : 0≤E)
    (hΔ : 0≤Δ) (bound : N<B*W+2*a*P+M*Δ)
    (bb : B≤B') (pp : P≤P') (ww : W≤W') (mm : M≤M') (cc : |P|≤C) :
    h*N < B'*max 0 (h*W'+E*P')+(h*M'+D*C)*Δ := by
  have f := drop_weight p hh bound
  have l := (add_le_add (mul_le_mul_of_nonneg_left ww hh.le) (mul_le_mul_of_nonneg_left pp he)).trans (le_max_right 0 _)
  have k := add_le_add (mul_le_mul_of_nonneg_left mm hh.le) (mul_le_mul_of_nonneg_left cc hd)
  linarith only [f,mul_le_mul_of_nonneg_left l hb,mul_le_mul_of_nonneg_right bb (le_max_left 0 (h*W'+E*P')),mul_le_mul_of_nonneg_right k hΔ]

def result (t h E z w Δ : ℤ) : Prop :=
  z=3 ∧ w=0 ∧ h≤t+1 ∧
  (2*Δ<(2-E%2)*h-min (184*t/1000) (3-E)*E ∨ (t=15 ∧ E=1 ∧ (h=12 ∨ h=14)))

set_option maxHeartbeats 1200000 in
theorem compare {t T h E z w a B Δ d₀ D₀ : ℤ}
    (hh : 0<h) (hu : h+E≤2*t) (he : 0≤E) (hb : 0≤B) (hΔ : 0≤Δ)
    (h₀ : 0≤d₀) (h₁ : 0≤D₀) (d₁ : 1000*d₀≤184*t) (d₂ : E+d₀≤2*w+z)
    (g₁ : 100*D₀≤27*t) (g₂ : E+D₀≤2*w+1+z)
    (bs : 2*B≤h*(4*t-h-z)+d₀*D₀)
    (ax : |2*h*a-B*E|≤D₀*Δ)
    (wp : 0≤w)
    (q : contains t T h E z w)
    (x : 4*T<B*(2*t-h+(h+E)%2)+2*a*(E-(h+E)%2)-
      (min (2*(t-(h+E)/2)-D₀) (2*t-h-z)-2)*Δ)
    (y : 4*T<B*(2*t-h+(h+E)%2)+2*a*(E-(h+E)%2)+
      (2*(t-(h+E)/2+w)+D₀)*Δ-2*(B+2*a)*w) :
    result t h E z w Δ := by
  obtain ⟨s,S,k,K,ls,us,kp,lk,uk,test⟩ := q
  let δ := (h+E)%2
  let Q := (h+E)/2
  let d := min (184*t/1000) (S+2*K-E)
  let D := min (27*t/100) (S+2*K+1-E)
  let b := (h*(4*t-h-s)+d*D)/2
  let m := E-δ
  let U := h*(min (2*(t-Q)-D) (2*t-h-S)-2)-D*|m|
  let V := h*(2*(t-Q+K)+D)+D*(|m|+2*K)
  let R := b*(h*(2*t-h+δ)+E*m)-4*T*h
  let P := b*max 0 (h*(2*t-h+δ-2*k)+E*(m-2*k))-4*T*h
  have hd : d₀≤d := by unfold d;omega
  have hD : D₀≤D := by unfold D;omega
  have dn := h₁.trans hD
  have ab := ax.trans (mul_le_mul_of_nonneg_right hD hΔ)
  have bb : B≤b := by
    have p := mul_le_mul hd hD h₁ (h₀.trans hd)
    have f := mul_le_mul_of_nonneg_left ls hh.le
    unfold b
    have n : 2*B≤h*(4*t-h-s)+d*D := by linarith only [bs,p,f]
    omega
  have pos : 0≤h*(2*t-h+δ)+E*m := by
    have e : -1≤ m := by unfold m δ; omega
    have j : 0≤δ := by unfold δ;omega
    have a₁ := mul_le_mul (show 1≤h by omega) (show E≤2*t-h+δ by omega) he hh.le
    linarith only [a₁,mul_le_mul_of_nonneg_left e he]
  have vn : 0≤V := by
    have m₀ : 0≤t-Q+K := by unfold Q;omega
    have k₀ : 0≤K := by omega
    unfold V
    positivity
  have l : U*Δ<R := by
    have z₀ : 4*T<B*(2*t-h+δ)+2*a*m+(-(min (2*(t-Q)-D₀) (2*t-h-z)-2))*Δ := by
      unfold m δ Q;linarith only [x]
    have e := relax ab hh hb dn he hΔ z₀ bb le_rfl le_rfl
      (show -(min (2*(t-Q)-D₀) (2*t-h-z)-2)≤ -(min (2*(t-Q)-D) (2*t-h-S)-2) by omega)
      le_rfl pos
    unfold U R
    linarith only [e]
  have r : 0<P+V*Δ := by
    have z₀ : 4*T<B*(2*t-h+δ-2*w)+2*a*(m-2*w)+(2*(t-Q+w)+D₀)*Δ := by
      unfold m δ Q;linarith only [y]
    have e := second_relax ab hh hb dn he hΔ z₀ bb
      (show m-2*w≤ m-2*k by omega) (show 2*t-h+δ-2*w≤2*t-h+δ-2*k by omega)
      (show 2*(t-Q+w)+D₀≤2*(t-Q+K)+D by omega)
      (show |m-2*w|≤|m|+2*K by simp only [abs_eq_max_neg];omega)
    unfold P V
    linarith only [e]
  have choice : d<0 ∨ (0<U ∧ (R≤0 ∨ P*U+R*V≤0 ∨
    (s=3 ∧ S=3 ∧ K=0 ∧ h≤t+1 ∧ (2*R≤U*((2-E%2)*h-d*E) ∨ (t=15 ∧ E=1 ∧ (h=12 ∨ h=14)))))) :=
    of_decide_eq_true test
  rcases choice with no|⟨up,cut⟩
  · exact False.elim ((not_lt.mpr (h₀.trans hd)) no)
  obtain ⟨r₁,r₂⟩ := drop_gap up vn hΔ l r
  rcases cut with no|no|⟨c₀,c₁,c₂,c₃,c₄⟩
  · exact False.elim ((not_le.mpr r₁) no)
  · exact False.elim ((not_le.mpr r₂) no)
  refine ⟨by omega,by omega,c₃,?_⟩
  rcases c₄ with c₄|c₄
  · left
    rw [show min (184*t/1000) (3-E)=d by unfold d; rw [c₁,c₂];ring_nf]
    apply lt_of_mul_lt_mul_left _ up.le
    linarith only [c₄,l]
  · exact Or.inr c₄
end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval
theorem hole14 : ¬shortened 14 12 134 139 1139 := by
  rintro ⟨x,y,z,p,h⟩
  norm_num at p h
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg] at h
  have s : y+z=8 ∨ y+z=9 := by omega
  rcases s with s|s <;> rw [show z=_ by exact (eq_sub_of_add_eq' s)] at p h <;> omega

theorem exclude14 : ¬remaining 14 12 134 139 := by
  rintro ⟨_,_,_,_,_,_,_,_,_,one,ok⟩
  have big : (target 14 : ℤ)+1=1273 := by decide +kernel
  have t : covered 14 (target 14+1) 12 134 139 := shell_suffices
    (by norm_num;omega) (by norm_num;omega) (by norm_num;omega) ok one
  apply hole14
  exact t 1139 (by omega)

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

set_option maxHeartbeats 1000000 in
theorem constraints {n : ℕ} {a b c r l e f μ ν : ℤ} (lo : 12≤n) (hi : n≤58)
    (ha : 0<a) (ab : a<b) (bc : b< c) (basis : aligned a b c r l e f μ ν)
    (sh : shape (n+1) r l e f μ ν) (cov : covered n (target n+1) a b c) :
    let t : ℤ := n+1
    result t (r+l) |e+f| (sumSlack t r l μ ν) (penalty t r l e f μ ν) (c-b) := by
  intro t
  obtain ⟨h₁,h₂⟩ := edge_lengths ha.le bc.le basis sh cov
  have v := exact_witnesses ha.le bc.le basis sh cov
  obtain ⟨_,_,kp,km,_⟩ := qk_range sh (by omega) (by omega)
  obtain ⟨d₁,d₂⟩ := slack_size (e:=e) (f:=f) (t:=t) (r:=r) (l:=l) (μ:=μ) (ν:=ν)
    (by unfold t;omega) (by unfold t;omega)
  obtain ⟨_,_,_,p,q⟩ := weight_id basis
  obtain ⟨_,_,_,_,_,rd,hu,hv,_,_,_,_,hL,hU,sm,dif,_⟩ := sh
  have par : (sumSlack t r l μ ν)%2=(r+l+|e+f|)%2 := by
    unfold sumSlack; rw [abs_eq_max_neg];omega
  have d : |e+f|+|r-l|≤2*penalty t r l e f μ ν+sumSlack t r l μ ν := by
    rw [abs_eq_max_neg (a:=r-l)] at d₁ ⊢
    omega
  have hl : 0< r+l := by omega
  have hb : 0≤b := by omega
  have ep := abs_nonneg (e+f)
  have z := (heights_ok (checked lo hi) hL hU).2
  have g := extract (z:=sumSlack t r l μ ν) z ep sm (by unfold sumSlack t;omega)
    (by unfold sumSlack t;omega) par kp km
  have cap := cancel_first basis ha.le hb bc.le hl.le
  have eq := cancel_slack (t:=t) basis
  have bd := le_abs_self ((r-l)*(ν-μ))
  rw [abs_mul] at bd
  rw [abs_sub_comm] at dif
  refine compare (t:=t) (T:=(target n:ℤ)+1) (a:=a) (B:=b+c) hl (by unfold t;omega) ep (by omega)
    (by omega) (abs_nonneg (r-l)) (abs_nonneg (ν-μ)) rd d dif d₂
    (by linarith only [eq,bd]) cap kp g ?_ ?_
  · have h := v.1
    unfold centerBound defect center at h
    rw [abs_sub_comm μ ν] at h
    rw [show 2*t-(r+l)-sumSlack t r l μ ν=μ+ν-2*t by unfold sumSlack;ring]
    rw [← sub_sub]
    exact h
  · have h := v.2
    unfold centerBound defect center at h
    rw [abs_sub_comm μ ν] at h
    rw [← sub_sub]
    exact h

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval

theorem eq_forced {e f b c r l t : ℤ} (hh : 0≤ r+l) (hc : c-b=r*f-l*e)
    (sm : |r-l|≤ min (184*t/1000) (3-|e+f|))
    (cl : 2*(c-b)<(2-|e+f|%2)*(r+l)-min (184*t/1000) (3-|e+f|)*|e+f|) (bc : b≤ c) :
    e=f := by
  by_contra ne
  have m : 2-|e+f|%2≤|f-e| := by simp only [abs_eq_max_neg];omega
  have n : (r+l)*(f-e)=2*(c-b)-(r-l)*(e+f) := by rw [hc];ring
  have p := abs_sub (2*(c-b)) ((r-l)*(e+f))
  rw [← n,abs_mul,abs_of_nonneg hh,abs_of_nonneg (show 0≤2*(c-b) by omega),abs_mul] at p
  linarith only [p,mul_le_mul_of_nonneg_right sm (abs_nonneg (e+f)),mul_le_mul_of_nonneg_left m hh,cl]

set_option maxHeartbeats 850000 in
theorem one_case {a b c r l e f μ ν : ℤ} (ha : 0<a) (bc : b< c)
    (basis : aligned a b c r l e f μ ν) (sh : shape (14+1) r l e f μ ν)
    (cov : covered 14 (target 14+1) a b c)
    (s : sumSlack 15 r l μ ν=3) (ef : |e+f|=1) (h : r+l=12 ∨ r+l=14) :
    a=12 ∧ b=134 ∧ c=139 := by
  obtain ⟨h₁,h₂⟩ := edge_lengths ha.le bc.le basis sh cov
  have p := (exact_witnesses ha.le bc.le basis sh cov).1
  obtain ⟨eq₁,eq₂,eq₃,pa,pb⟩ := weight_id basis
  obtain ⟨_,_,_,_,_,rd,_,_,_,_,me,mf,_⟩ := sh
  have val : target 14=1272 := by decide +kernel
  unfold centerBound defect center at p
  rw [val,ef] at p
  unfold sumSlack at s
  norm_num at h₁ h₂ p rd me mf
  rw [abs_eq_max_neg] at rd me mf
  rw [abs_eq_max_neg] at ef
  clear me mf basis cov val
  have alt : (μ=29-r ∧ ν=28-l) ∨ (μ=28-r ∧ ν=29-l) := by omega
  clear h₁ h₂ s
  have sep : e=1-f ∨ e= -1-f := by omega
  clear ef
  rcases h with h|h
  · have a₀ : 5≤ r := by omega
    have a₁ : r≤7 := by omega
    have val : l=12-r := by omega
    subst l
    clear h rd
    interval_cases r
    all_goals rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rcases sep with rfl|rfl
    all_goals norm_num at p eq₁ eq₂ eq₃ pa pb; omega
  · have a₀ : 6≤ r := by omega
    have a₁ : r≤8 := by omega
    have val : l=14-r := by omega
    subst l
    clear h rd
    interval_cases r
    all_goals rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rcases sep with rfl|rfl
    all_goals norm_num at p eq₁ eq₂ eq₃ pa pb; omega
end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Interval
theorem odd_last {n : ℕ} (lo : 12≤n) (hi : n≤58) {a b c r l : ℤ}
    (sh : shape (n+1) r l 1 1 (a-1) (a+1)) (bc : c=b+1)
    (basis : aligned a b c r l 1 1 (a-1) (a+1))
    (rl : r=l+1) (ae : a=2*((n:ℤ)+1)-r-1)
    (cov : covered n (target n+1) a b c) : False := by
  let t := (n:ℤ)+1
  let H := t-l
  have shape₀ := sh
  obtain ⟨ht,hr,hl,pr,pl,_,_,_,_,_,_,_,lowH,highH,smallE,smallD,joint⟩ := sh
  have bad : expensive t r l 1 1 (a-1) (a+1) (-l) H (2-H) := by
    unfold H t
    refine ⟨costNH ?_,costPU ?_,costNV ?_,costNV ?_,costNU ?_,costPV ?_,costNH ?_⟩ <;> omega
  have miss := missing (x:=-l) (H:=H) (D:=2-H) basis shape₀ cov (by omega)
    (Or.inr (by unfold H t; rw [abs_eq_max_neg]; omega))
    (by unfold H t; simp only [abs_eq_max_neg]; omega) (by omega) bad
  have pos : 0≤2*a*(-l)+(b+c)*H-(c-b)*(2-H) := by
    rw [(weight_id basis).2.1,show c-b=1 by omega]
    have p : 0≤a := by omega
    have q : 3≤H := by unfold H t; omega
    have v : 0≤l := by omega
    rw [show r*(a+1)+l*(a-1)=(r+l)*a+1 by rw [rl]; ring]
    have g := mul_le_mul_of_nonneg_left q (mul_nonneg (show 0≤ r+l by omega) p)
    nlinarith [mul_nonneg (show 0≤ r by omega) p]
  rw [abs_of_nonneg pos] at miss
  have cmp := (heights_ok (checked lo hi) lowH highH).1
  have eq : 4*(2*a*(-l)+(b+c)*H-(c-b)*(2-H)) =
      G8 t (r+l) - 8*l*a + 8*H-8 := by
    rw [(weight_id basis).2.1,show c-b=1 by omega,ae,rl]
    unfold G8 H t
    ring
  have z := mul_le_mul (show 3≤l by omega) (show t≤a by unfold t; omega)
    (by unfold t; omega) (by omega)
  push_cast at miss
  have ht' : H≤t := by unfold H; omega
  unfold t at *
  linarith only [miss,cmp,eq,z,ht',ht]

theorem exclude_shape {n : ℕ} {a b c r l e f μ ν : ℤ} (lo : 12≤n) (hi : n≤58)
    (rem : remaining n a b c) (basis : aligned a b c r l e f μ ν)
    (sh : shape (n+1) r l e f μ ν) : False := by
  have rem₀ := rem
  obtain ⟨ha,ab,bc,p,_,nf,_,_,_,one,ok⟩ := rem
  have g := base_target (n:=n) (by omega)
  have bound : ((2*n*(n+1):ℕ):ℤ)≤(target n:ℤ) := by push_cast;exact g
  have cov : covered n (target n+1) a b c := shell_suffices
    (by rw [abs_of_pos ha];omega) (by rw [abs_of_pos (ha.trans ab)];omega)
    (by rw [abs_of_pos ((ha.trans ab).trans bc)];omega) ok one
  obtain ⟨s,hk,small,good⟩ := constraints lo hi ha ab bc basis sh cov
  obtain ⟨x,y⟩ := edge_lengths ha.le bc.le basis sh cov
  obtain ⟨A,B,C,hp,hq⟩ := weight_id basis
  have sh₀ := sh
  obtain ⟨ht,hr,hl,_,_,rd,hu,hv,_,_,_,_,lowH,_,_⟩ := sh
  have sm : |r-l|≤ min (184*((n:ℤ)+1)/1000) (3-|e+f|) := by
    have w := (slack_size (t:=(n:ℤ)+1) (r:=r) (l:=l) (e:=e) (f:=f) (μ:=μ) (ν:=ν)
      (by omega) (by omega)).1
    rw [hk,s] at w
    unfold sumSlack at s
    simp only [abs_eq_max_neg] at w rd ⊢
    omega
  rcases good with close|⟨nn,ef,hh⟩
  · have eql := eq_forced (by omega) C sm close bc.le
    subst f
    rw [abs_eq_max_neg,abs_eq_max_neg] at sm
    have e1 : e=1 := by
      have en : e= -1 ∨ e=0 ∨ e=1 := by omega
      rcases en with rfl|rfl|rfl <;> first | rfl | exfalso; linarith
    subst e
    simp only [mul_one] at A C
    unfold sumSlack at s
    have rl : r=l+1 := by omega
    have ae : a=2*((n:ℤ)+1)-r-1 := by omega
    have cb : c=b+1 := by omega
    have cases : (r%2=0 ∧ μ=a ∧ ν=a) ∨ (r%2=1 ∧ μ=a-1 ∧ ν=a+1) := by omega
    rcases cases with ⟨even,hμ,hν⟩|⟨_,hμ,hν⟩ <;> subst μ ν
    · let m := r/2-1
      have eq : r=2*m+2 := by unfold m; omega
      have q : a=2*((n:ℤ)-m)-1 := by omega
      apply nf
      refine ⟨m,r,l,by omega,by omega,by omega,by omega,by omega,q,?_,?_⟩ <;>
        rw [q] at B <;> linarith
    · exact odd_last lo hi sh₀ cb basis rl ae cov
  · obtain rfl : n=14 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := one_case ha bc basis sh₀ cov s ef hh
    exact exclude14 rem₀

end OMA.S_oeis_a383579.PairGrid.Interval

namespace OMA.S_oeis_a383579.PairGrid.Orient

def frame (R L a b c : ℤ) (u v : Z3) : Prop :=
  normal u v = (a,b,c) ∧ ∃ p q : R3,
    level3 a b c p=L ∧ level3 a b c q=L ∧ opposite R u v p q

section
variable {R L a b c : ℤ} {u v : Z3}

theorem cycle (g : frame R L a b c u v) : frame R L a b c (v-u) (-u) := by
  obtain ⟨h,p,q,hp,hq,P,Q⟩ := g
  have lv (p : R3) (w : ℝ) :
      level3 a b c (p+w • doubled u) = level3 a b c p := by
    rw [← show (normal u v).1 = a by rw [h], ← show (normal u v).2.1 = b by rw [h],
        ← show (normal u v).2.2 = c by rw [h]]
    simp only [level3,normal,doubled,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    push_cast
    ring
  have du : doubled (-u) = -doubled u := by ext <;> simp [doubled]
  have dv : doubled (v-u) = doubled v - doubled u := by ext <;> simp [doubled,mul_sub]
  refine ⟨?_,p-doubled u,q+doubled u,?_,?_,?_⟩
  · rw [← h]
    ext <;> simp [normal] <;> ring
  · simpa [sub_eq_add_neg] using (lv p (-1)).trans hp
  · simpa using (lv q 1).trans hq
  unfold opposite
  rw [du,dv,show p-doubled u-(doubled v-doubled u)=p-doubled v by abel,
    show q+doubled u+(doubled v-doubled u)=q+doubled v by abel,
    show p-doubled u- -doubled u=p by abel,show q+doubled u+ -doubled u=q by abel]
  exact ⟨⟨P.2.1,P.2.2,P.1⟩,Q.2.1,Q.2.2,Q.1⟩

theorem flip (g : frame R L a b c u v) : frame R L a b c (-u) (-v) := by
  obtain ⟨h,p,q,hp,hq,P,Q⟩ := g
  refine ⟨?_,q,p,hq,hp,?_⟩
  · rw [← h]
    ext <;> simp [normal]
  have dn (x : Z3) : doubled (-x) = -doubled x := by ext <;> simp [doubled]
  unfold opposite
  rw [dn,dn,sub_neg_eq_add,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg]
  exact ⟨Q,P⟩

theorem order (g : frame R L a b c u v) :
    ∃ x y, frame R L a b c x y ∧ 0≤x.1 ∧ y.1≤0 := by
  have h := cycle g
  have j := cycle h
  rcases show (0≤u.1 ∧ v.1≤0) ∨ (u.1≤0 ∧ 0≤v.1) ∨ (u.1≤v.1 ∧ 0≤u.1) ∨
      (v.1≤u.1 ∧ u.1≤0) ∨ (v.1≤0 ∧ u.1≤v.1) ∨ (0≤v.1 ∧ v.1≤u.1) by omega with k|k|k|k|k|k
  · exact ⟨_,_,g,k⟩
  · exact ⟨_,_,flip g,by simp; omega⟩
  · exact ⟨_,_,h,by simp; omega⟩
  · exact ⟨_,_,flip h,by simp; omega⟩
  · exact ⟨_,_,j,by simp; omega⟩
  · exact ⟨_,_,flip j,by simp; omega⟩

theorem orient {n t : ℕ} (geom : geometric n t a b c) :
    ∃ u v : Z3, frame (2*n+3) (2*t-|a+b-c|) a b c u v ∧ 0≤u.1 ∧ v.1≤0 := by
  obtain ⟨s,E,W,p,q,hs,he,hp,hq,P,Q⟩ := geom
  have r : ((2*(n:ℤ)+3:ℤ):ℝ)=2*(n:ℝ)+3 := by push_cast; rfl
  rcases eq_or_eq_neg_of_abs_eq (hs.trans abs_one.symm) with h|h
  · apply order (u:=E) (v:=W)
    exact ⟨by simpa [h] using he,p,q,hp,hq,by rw [r];exact ⟨P,Q⟩⟩
  apply order (u:=W) (v:=E)
  refine ⟨?_,p,q,hp,hq,?_⟩
  · rw [show normal W E = -normal E W by ext <;> simp [normal] <;> ring, he,h]
    simp
  rw [r]
  exact ⟨⟨P.1,P.2.2,P.2.1⟩,Q.1,Q.2.2,Q.2.1⟩

def rightEdge (u : Z3) := -(u.2.1+u.2.2)
def leftEdge (v : Z3) := v.2.1+v.2.2
def diff (u : Z3) := u.2.1-u.2.2

theorem coords (g : frame R L a b c u v) :
    aligned a b c u.1 (-v.1) (rightEdge u) (leftEdge v) (diff u) (diff v) := by
  obtain ⟨h,_⟩ := g
  simp only [normal,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨(-v.2.1,u.2.1),(-v.2.2,u.2.2),?_⟩
  simp only [area,rightEdge,leftEdge,diff]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  simp; constructor <;> ring

end

def hole (n : ℕ) (a b c : ℤ) (m : ℕ) : Bool :=
  decide (m≤target n+1 ∧ 0< c) &&
  (List.range (2*n+1)).all fun i =>
    let x := (i:ℤ)-n
    (List.range (2*n+1)).all fun j =>
      let y := (j:ℤ)-n
      let w := (m:ℤ)-x*a-y*b
      decide (w%c≠0 ∨ (n:ℤ)*c<(|x|+|y|)*c+|w|)

theorem missed {n : ℕ} {a b c : ℤ} {m : ℕ} (test : hole n a b c m)
    (cov : covered n (target n+1) a b c) : False := by
  simp only [hole,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at test
  obtain ⟨⟨mt,pc⟩,h⟩ := test
  obtain ⟨x,y,z,eq,sz⟩ := cov m mt
  have bound := mul_le_mul_of_nonneg_right sz pc.le
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg] at sz
  specialize h (x+n).toNat (by omega) (y+n).toNat (by omega)
  rw [show ((x+n).toNat:ℤ)-n=x by omega,show ((y+n).toNat:ℤ)-n=y by omega,
    show (m:ℤ)-x*a-y*b=z*c by linarith,Int.mul_emod_left,abs_mul,abs_of_pos pc] at h
  rcases h with h|h
  · exact h rfl
  linarith

abbrev Record := ℕ × ℤ × ℤ × ℤ × ℕ
def holes : List Record := [
  (12, 11, 94, 99, 8),
  (12, 11, 105, 110, 8),
  (12, 27, 99, 100, 13),
  (12, 19, 104, 105, 843),
  (12, 8, 105, 122, 4),
  (12, 10, 110, 127, 2),
  (13, 11, 110, 125, 2),
  (13, 11, 110, 126, 3),
  (13, 30, 110, 111, 15),
  (13, 21, 115, 116, 1047),
  (13, 9, 116, 133, 4),
  (13, 22, 115, 127, 28),
  (13, 11, 121, 138, 2),
  (13, 31, 118, 127, 8),
  (13, 22, 125, 139, 18),
  (13, 29, 124, 129, 976),
  (13, 20, 129, 130, 34),
  (13, 21, 136, 137, 36),
  (13, 20, 127, 130, 22),
  (13, 10, 130, 151, 14),
  (13, 10, 150, 157, 59),
  (13, 10, 150, 173, 2),
  (14, 33, 121, 122, 16),
  (14, 23, 126, 127, 1273),
  (14, 10, 127, 144, 2),
  (14, 12, 132, 149, 1),
  (14, 42, 123, 127, 1197),
  (14, 34, 130, 139, 48),
  (14, 23, 137, 139, 9),
  (14, 24, 137, 151, 12),
  (14, 11, 143, 148, 57),
  (14, 32, 137, 142, 1215),
  (14, 22, 143, 155, 5),
  (14, 33, 136, 157, 1194),
  (14, 22, 142, 143, 60),
  (14, 23, 149, 150, 16),
  (14, 22, 143, 170, 25),
  (14, 24, 149, 163, 12),
  (14, 11, 143, 151, 15),
  (14, 22, 140, 143, 48),
  (14, 11, 143, 164, 7),
  (14, 32, 147, 154, 1187),
  (14, 22, 147, 161, 1205),
  (14, 21, 146, 148, 1192),
  (14, 23, 146, 176, 12),
  (14, 21, 157, 158, 1268),
  (14, 22, 157, 173, 30),
  (14, 11, 176, 184, 15),
  (14, 1, 168, 184, 57),
  (15, 13, 143, 160, 2),
  (15, 37, 142, 151, 11),
  (15, 26, 149, 163, 20),
  (15, 12, 156, 161, 59),
  (15, 24, 155, 156, 41),
  (15, 25, 162, 163, 43),
  (15, 24, 161, 175, 1480),
  (15, 23, 172, 173, 1561),
  (18, 43, 222, 233, 41),
  (19, 14, 233, 256, 2),
  (19, 16, 240, 263, 1),
  (19, 46, 238, 249, 7),
  (19, 44, 247, 254, 2910),
  (20, 17, 255, 278, 3),
  (22, 19, 304, 312, 23),
  (25, 21, 399, 428, 4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem verified : (holes.all fun r => hole r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) = true := by
  decide +kernel

theorem outside {n : ℕ} {a b c : ℤ} (cov : covered n (target n+1) a b c) (m : ℕ) :
    (n,a,b,c,m) ∉ holes := by
  intro h
  exact missed (m:=m) (List.all_eq_true.mp verified _ h) cov

theorem primitive {n : ℕ} {a b c : ℤ} (o : shortened n a b c 1) :
    Int.gcd a (Int.gcd b c:ℤ)=1 := by
  obtain ⟨x,y,z,w,_⟩ := o
  let d : ℤ := Int.gcd a (Int.gcd b c:ℤ)
  have ha : d ∣ a := Int.gcd_dvd_left _ _
  have h : d ∣ (Int.gcd b c:ℤ) := Int.gcd_dvd_right _ _
  have hb := h.trans (Int.gcd_dvd_left b c)
  have hc := h.trans (Int.gcd_dvd_right b c)
  have one : d ∣ (1:ℤ) := w ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right ha x)
    (dvd_mul_of_dvd_right hb y)) (dvd_mul_of_dvd_right hc z)
  unfold d at one
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast one)

theorem cap {R L a b c X H D U V Y Z : ℝ} (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (p : X+H≤R-2*U) (q : H-X≤R-2*V) (u : X≤Y) (z : Z≤D)
    (lev : 2*a*X+(b+c)*H-(c-b)*D=2*L) :
    2*L≤(b+c)*(R-U-V)+2*a*(V-U)-(c-b)*Z-(b+c+2*a)*max 0 (V-U-Y) := by
  have h : X+H+2*max 0 (V-U-Y)≤R-2*U := by
    rcases le_total 0 (V-U-Y) with k|k
    · rw [max_eq_right k]; linarith
    rw [max_eq_left k];linarith
  linarith only [lev,mul_le_mul_of_nonneg_left h (show 0≤b+c+2*a by linarith),
    mul_le_mul_of_nonneg_left q (show 0≤b+c-2*a by linarith),
    mul_le_mul_of_nonneg_left z (sub_nonneg.mpr bc)]

theorem facet {x : R3} {R : ℤ} (p : length3 x ≤ R) :
    x.1+x.2.1+x.2.2≤R ∧ -x.1+x.2.1+x.2.2≤R ∧ x.1+x.2.1-x.2.2≤R ∧
    x.1-x.2.1+x.2.2≤R ∧ -x.1-x.2.1+x.2.2≤R := by
  unfold length3 at p
  have := le_abs_self x.1
  have := neg_le_abs x.1
  have := le_abs_self x.2.1
  have := neg_le_abs x.2.1
  have := le_abs_self x.2.2
  have := neg_le_abs x.2.2
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def penalized (R L a b c r l e f μ ν : ℤ) : Prop :=
  let F := (b+c)*(R-r-l)+2*a*(e+f)
  2*L≤F-(c-b)*(μ+ν-R)-(b+c+2*a)*max 0 (e+f-R+l+μ) ∧
  2*L≤F+(c-b)*(R-r-l)-(b+c+2*a)*max 0 (e+f-R+r+ν)

theorem pair_cap {R L a b c : ℤ} {u v : Z3} (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (g : frame R L a b c u v) :
    penalized R L a b c u.1 (-v.1) (rightEdge u) (leftEdge v) (diff u) (diff v) := by
  have m : 2*a*(u.1+v.1)+(b+c)*(leftEdge v-rightEdge u) = (c-b)*(diff u+diff v) := by
    obtain ⟨e,f,h,_⟩ := weight_id (coords g)
    rw [e,f,h]; ring
  obtain ⟨_,p,q,hp,hq,⟨p₀,p₁,p₂⟩,⟨q₀,q₁,q₂⟩⟩ := g
  obtain ⟨_,_,pa,_,_⟩ := facet p₀
  obtain ⟨_,pb,_,_,pc⟩ := facet p₁
  obtain ⟨pd,_,_,pe,_⟩ := facet p₂
  obtain ⟨_,_,_,qa,qb⟩ := facet q₀
  obtain ⟨qc,_,qd,_,_⟩ := facet q₁
  obtain ⟨_,qe,_,_,_⟩ := facet q₂
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,doubled,level3] at pb pc pd pe qc qd qe hp hq
  have use {X H D U V Y Z : ℝ} := cap (X:=X) (H:=H) (D:=D) (U:=U) (V:=V) (Y:=Y) (Z:=Z) (R:=(R:ℝ)) (a:=(a:ℝ)) (b:=(b:ℝ)) (c:=(c:ℝ)) (L:=(L:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast ab) (by exact_mod_cast bc)
  have h := use (X:=q.1) (H:=q.2.1+q.2.2) (D:=q.2.1-q.2.2)
    (U:=↑(u.1-rightEdge u)) (V:=↑(-v.1+leftEdge v)) (Y:=↑(R-u.1-diff u)) (Z:=↑(-R))
    (by simp [rightEdge];linarith) (by simp [leftEdge];linarith)
    (by simp [diff];linarith) (by push_cast;linarith) (by linarith)
  have k := use (X:=p.1) (H:=p.2.1+p.2.2) (D:=p.2.1-p.2.2)
    (U:=↑(-v.1-leftEdge v)) (V:=↑(u.1+rightEdge u)) (Y:=↑(R+v.1-diff v))
    (Z:=↑(diff u+diff v+u.1-v.1-R))
    (by simp [leftEdge];linarith) (by simp [rightEdge];linarith)
    (by simp [diff];linarith) (by simp [diff];linarith) (by linarith)
  norm_cast at h k
  rw [show -v.1+leftEdge v-(u.1-rightEdge u)-(R-u.1-diff u)=
    rightEdge u+leftEdge v-R+ -v.1+diff u by ring] at h
  rw [show u.1+rightEdge u-(-v.1-leftEdge v)-(R+v.1-diff v)=
    rightEdge u+leftEdge v-R+u.1+diff v by ring] at k
  exact ⟨by linarith only [h,m],by linarith only [k,m]⟩

theorem sides {p q : R3} {u v : Z3} {R L a b c : ℤ}
    (ha : -b≤a) (ab : a≤b) (bc : b≤ c) (hp : level3 a b c p=L) (hq : level3 a b c q=L)
    (fit : opposite R u v p q) :
    2*L ≤ (b+c)*(R-2*u.1+(R+v.1-diff v)) := by
  obtain ⟨⟨p₀,p₁,p₂⟩,⟨q₀,q₁,q₂⟩⟩ := fit
  have e {x : R3} (k : length3 x≤R) : -x.1+x.2.1-x.2.2≤R := by
    unfold length3 at k
    linarith only [k,neg_le_abs x.1,le_abs_self x.2.1,neg_le_abs x.2.2]
  have pD := (facet p₀).2.2.1
  have pH := (facet p₁).2.1
  have pC := (facet p₂).2.2.2.1
  have qD := (facet q₀).2.2.2.2
  have qH := (facet q₁).1
  have qC := e q₂
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,doubled,level3] at pC pH qC qH hp hq
  let z := (R:ℝ)+v.1-(v.2.1-v.2.2:ℝ)
  have pp : p.1≤z := by unfold z;linarith only [pD,pC]
  have qq : -z≤q.1 := by unfold z;linarith only [qD,qC]
  have h : p.2.1+p.2.2+q.2.1+q.2.2≤2*(R-2*u.1:ℝ)+p.1-q.1 := by linarith only [pH,qH]
  have d : p.2.2-p.2.1+q.2.2-q.2.1≤2*z-p.1+q.1 := by unfold z;linarith only [pC,qD]
  have m : (2:ℝ)*L≤(b+c:ℝ)*(R-2*u.1+z) := by
    linarith only [hp,hq,
      mul_le_mul_of_nonneg_left h (show 0≤(b+c:ℝ) by exact_mod_cast (show 0≤b+c by omega)),
      mul_le_mul_of_nonneg_left d (show 0≤(c-b:ℝ) by exact_mod_cast (show 0≤ c-b by omega)),
      mul_le_mul_of_nonneg_left pp (show 0≤(b+a:ℝ) by exact_mod_cast (show 0≤b+a by omega)),
      mul_le_mul_of_nonneg_left qq (show 0≤(b-a:ℝ) by exact_mod_cast (show 0≤b-a by omega))]
  unfold z at m
  unfold diff
  exact_mod_cast m

theorem average {R L a b c : ℤ} {u v : Z3} (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (g : frame R L a b c u v) :
    2*L ≤ (b+c)*(R-(u.1-v.1)+min (R+v.1-diff u) (R-u.1-diff v)) := by
  obtain ⟨_,p,q,hp,hq,fit⟩ := g
  have k := sides (by omega) ab bc hp hq fit
  let U : Z3 := (-v.1,v.2)
  let V : Z3 := (-u.1,u.2)
  let P : R3 := (-p.1,p.2)
  let Q : R3 := (-q.1,q.2)
  have h : opposite R U V P Q := by
    obtain ⟨⟨p₀,p₁,p₂⟩,⟨q₀,q₁,q₂⟩⟩ := fit
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp only [length3,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,doubled,P,Q,U,V,
        Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm,show ∀ x y : ℝ, -x + -y = -(x+y) by intros;ring,abs_neg] at * <;> assumption
  have lp : level3 (-a) b c P=L := by simpa [level3,P] using hp
  have lq : level3 (-a) b c Q=L := by simpa [level3,Q] using hq
  have m := sides (by omega) (by omega) bc lp lq h
  simp only [U,V,diff] at m
  rcases le_total (R+v.1-diff u) (R-u.1-diff v) with e|e
  · rw [min_eq_left e]
    unfold diff
    linarith only [m]
  rw [min_eq_right e]
  linarith only [k]

theorem budget {T R L a b c : ℤ} {u v : Z3} (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (g : frame R L a b c u v) (hL : L=2*T-|a+b-c|) :
    4*T ≤ (b+c)*(R-(u.1-v.1)+min (R+v.1-diff u) (R-u.1-diff v)+2) := by
  have h := average ha ab bc g
  have z : |a+b-c|≤b+c := by rw [abs_le];omega
  linarith only [h,hL,z]

theorem narrow {B R T h d D m V : ℤ} (hh : 0<h) (hd : |d|≤h)
    (hb : 0<B) (ht : 0<T) (hi : (R+1)^3<27*T)
    (vol : 2*B=h*(2*R-h-2*m-V)-d*D) (off : V=|d-D|)
    (height : 4*T≤B*(R-h+m+2)) : V<2*h := by
  let z := R-h+m+2
  have p : 0<z := pos_of_mul_pos_right (lt_of_lt_of_le (by omega) height) hb.le
  by_contra! k
  have l : -d*D ≤ h*(V-h) := by
    have j := mul_le_mul_of_nonneg_left k (show 0≤h-|d| by omega)
    have w : d*(d-D)≤|d| * V := by rw [off,← abs_mul]; exact le_abs_self _
    have e : |d|^2=d^2 := sq_abs d
    nlinarith only [j,w,e,sq_nonneg (h-|d|)]
  have s : B≤h*(2*(R+1-h)-z) := by unfold z;linarith only [l,vol]
  have a : 4*T≤h*(R+1-h)^2 := by
    have b := mul_le_mul_of_nonneg_right s p.le
    change 4*T≤B*z at height
    linarith only [height,b,mul_nonneg hh.le (sq_nonneg (z-(R+1-h)))]
  have q : 0<R+1-h := by
    have := pos_of_mul_pos_right (lt_of_lt_of_le hb s) hh.le
    omega
  linarith only [a,hi,mul_nonneg (sq_nonneg (R+1-3*h)) (show 0≤4*(R+1)-3*h by omega)]

theorem sharp {B R T h d D m V w : ℤ} (hh : 0<h) (hb : 0<B) (ht : 0<T)
    (vol : 2*B=h*(2*R-h-2*m-V)-d*D) (off : V=|d-D|)
    (height : 4*T≤B*(R-h+m+2)) (small : V≤2*h) (low : w≤V) :
    1024*T*h+(4*h*(4*R-3*h+4-w)+w^2-16*h*(R-h+m+2))^2≤(4*h*(4*R-3*h+4-w)+w^2)^2 := by
  let z := R-h+m+2
  let Y := 4*h*(4*R-3*h+4-w)+w^2
  have p : 0<z := pos_of_mul_pos_right (lt_of_lt_of_le (by omega) height) hb.le
  have l : 8*B ≤ Y-8*h*z := by
    have k : V^2=(d-D)^2 := by rw [off,sq_abs]
    unfold Y z
    linarith only [k,vol,sq_nonneg (d+D),mul_nonneg (show 0≤V-w by omega) (show 0≤4*h-w-V by omega)]
  have g := mul_le_mul_of_nonneg_right l p.le
  change 4*T≤B*z at height
  change 1024*T*h+(Y-16*h*z)^2≤Y^2
  linarith only [mul_le_mul_of_nonneg_right g hh.le,mul_le_mul_of_nonneg_right height hh.le]

def square (R T h w : ℤ) := (4*h*(4*R-3*h+4-w)+w^2)^2-1024*T*h

def pass (n : ℕ) : Bool :=
  let R := 2*(n:ℤ)+3
  let T := (target n:ℤ)+1
  decide ((R+1)^3<27*T) &&
  (List.range (2*n+3)).all fun i =>
    let h := (i:ℤ)+1
    decide ((0≤ square R T h 0 → 7≤h ∧ h≤71 ∧ square R T h 0<(4*h*(4*(R/4+6)+4-h))^2) ∧ (7≤h → square R T h 14<0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tests : ((List.range 47).all fun i => pass (i+12)) = true := by decide +kernel

theorem certified {n : ℕ} (lo : 12≤n) (hi : n≤58) :
    let R := 2*(n:ℤ)+3
    let T := (target n:ℤ)+1
    (R+1)^3<27*T ∧ ∀ h : ℤ, 1≤h → h≤R →
      (0≤ square R T h 0 → 7≤h ∧ h≤71 ∧ square R T h 0<(4*h*(4*(R/4+6)+4-h))^2) ∧ (7≤h → square R T h 14<0) := by
  intro R T
  have h := List.all_eq_true.mp tests (n-12) (List.mem_range.mpr (by omega))
  rw [show n-12+12=n by omega] at h
  simp only [pass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro j hj hk
  unfold R at hk
  have k := h.2 (j-1).toNat (by omega)
  rw [show ((j-1).toNat:ℤ)+1=j by omega] at k
  exact k

theorem strip {n : ℕ} {a b c r l e f μ ν : ℤ} (lo : 12≤n) (hi : n≤58)
    (ha : 0<a) (ab : a<b) (bc : b< c)
    (basis : aligned a b c r l e f μ ν) (hr : 0≤ r) (hl : 0≤l) (mx : r+l≤2*(n:ℤ)+3)
    (vol : let R := 2*(n:ℤ)+3
           4*((target n:ℤ)+1) ≤ (b+c)*(R-(r+l)+min (R-l-μ) (R-r-ν)+2)) :
    let V := |(r-l)-(μ-ν)|
    7≤ r+l ∧ r+l≤71 ∧ min (2*n+3-l-μ) (2*n+3-r-ν)≤(2*(n:ℤ)+3)/4+5 ∧
    0≤ square (2*n+3) ((target n:ℤ)+1) (r+l) 0 ∧ V≤13 ∧ 0≤ square (2*n+3) ((target n:ℤ)+1) (r+l) V := by
  intro V
  let R := 2*(n:ℤ)+3
  let T := (target n:ℤ)+1
  let m := min (R-l-μ) (R-r-ν)
  obtain ⟨_,B,_⟩ := weight_id basis
  have hh : 0< r+l := by
    by_contra! k
    rw [show r=0 by omega, show l=0 by omega] at B
    simp at B
    omega
  have eq : 2*(b+c)=(r+l)*(2*R-(r+l)-2*m-V)-(r-l)*(μ-ν) := by
    have x : 2*m+V=2*R-(r+l)-(μ+ν) := by
      unfold m V
      rw [abs_eq_max_neg]
      omega
    rw [show 2*R-(r+l)-2*m-V=μ+ν by omega,B]
    ring
  have ht : 0<T := by unfold T;omega
  have pb : 0<b+c := by omega
  obtain ⟨large,bounds⟩ := certified lo hi
  have vv := narrow hh (show |r-l|≤ r+l by rw [abs_le];omega) pb ht large eq rfl vol
  have z (w : ℤ) (k : w≤V) : 0≤ square R T (r+l) w :=
    sub_nonneg.mpr (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (sharp hh pb ht eq rfl vol vv.le k))
  obtain ⟨s,t⟩ := bounds _ hh mx
  have p := s (z 0 (abs_nonneg _))
  refine ⟨p.1,p.2.1,?_,z 0 (abs_nonneg _),?_,z V le_rfl⟩
  · change m≤R/4+5
    by_contra! wide
    let h := r+l
    have u := sharp hh pb ht eq rfl vol vv.le (abs_nonneg _)
    have v : 0≤4*h*(4*(R/4+6)+4-h) := by
      apply mul_nonneg
      · unfold h;omega
      unfold h R;omega
    have w := mul_le_mul_of_nonneg_left (show 4*(R/4+6)+4-h≤4*m+4-h by omega)
      (show 0≤4*h by unfold h;omega)
    have k := pow_le_pow_left₀ v w 2
    have q := p.2.2
    unfold square at q
    unfold h at k
    linarith only [k,q,u]
  by_contra! j
  exact (not_lt_of_ge (z 14 (by omega))) (t p.1)

def tight (t h A C : ℤ) : Prop :=
  let N := 2*t+1
  let w := max A C
  41≤t ∧ 680*t≤1000*h ∧ 100*h≤104*t ∧ w≤7 ∧ A+C≤9 ∧
    242*t≤100*(2*N-h-(A+C)-w) ∧ 100*(2*N-h-(A+C)+w)≤338*t

def gate (t T h b A C : ℤ) : Bool :=
  let W := 2*t+1-h
  let K := max 0 (A+1)
  let L := max 0 (C+1)
  let G := A+C-W+2
  let R := b*(h*W+K*A)-4*h*T
  let U := -(h*G+K*C)
  let P := b*(h*W+L*C)-4*h*T
  let V := h*(W+2)+L*C
  let i := R-b*(h-K)*max 0 (5-A)
  let j := P-b*(h-L)*max 0 (5-C)
  decide (K<h ∧ L<h ∧ 0≤V ∧
    ((U≤0 ∧ G<K ∧ R*(K-G)<U*(b*(W+K)-4*T)) ∨
     (0<U ∧ (R<U ∨ R*V+P*U<0 ∨
     (R<4*h*U ∧ (i<0 ∨ i*V+j*U<0) ∧ 4*C*h*(t-1)<5*T ∧ 0≤2*h+C ∧
     (b*(h*(W+min A C)+4)+(2*h+C)*4*h<4*T*h ∨
       (41≤t ∧ 680*t≤1000*h ∧ 100*h≤104*t ∧ max A C≤7 ∧ A+C≤9 ∧
        242*t≤100*(2*(2*t+1)-h-(A+C)-max A C) ∧ 100*(2*(2*t+1)-h-(A+C)+max A C)≤338*t)))))))

def row (t T h v m : ℤ) : Bool :=
  let N := 2*t+1
  let b := (4*h*(2*N-h-(2*m+v))+v^2)/8
  decide (b*(N-h+m+2)<4*T) || (gate t T h b m (m+v) && gate t T h b (m+v) m)

def slab (t T h v : ℤ) : Bool :=
  let N := 2*t+1
  decide (square N T h v < 0) ||
    (List.range (N/4+5+v/2+1).toNat).all fun i => row t T h v (i-v/2)

def approved (t T : ℤ) : Bool :=
  (List.range 65).all fun i =>
    let h := (i:ℤ)+7
    decide (square (2*t+1) T h 0 < 0) ||
    (List.range 14).all fun j => slab t T h j
theorem parts {f : ℕ → Bool}
  (p0 : f 0)
  (p1 : f 1)
  (p2 : f 2)
  (p3 : f 3)
  (p4 : f 4)
  (p5 : f 5)
  (p6 : f 6)
  (p7 : f 7)
  (p8 : f 8)
  (p9 : f 9)
  (p10 : f 10)
  (p11 : f 11)
  (p12 : f 12)
  (p13 : f 13)
  (p14 : f 14)
  (p15 : f 15)
  (p16 : f 16)
  (p17 : f 17)
  (p18 : f 18)
  (p19 : f 19)
  (p20 : f 20)
  (p21 : f 21)
  (p22 : f 22)
  (p23 : f 23)
  (p24 : f 24)
  (p25 : f 25)
  (p26 : f 26)
  (p27 : f 27)
  (p28 : f 28)
  (p29 : f 29)
  (p30 : f 30)
  (p31 : f 31)
  (p32 : f 32)
  (p33 : f 33)
  (p34 : f 34)
  (p35 : f 35)
  (p36 : f 36)
  (p37 : f 37)
  (p38 : f 38)
  (p39 : f 39)
  (p40 : f 40)
  (p41 : f 41)
  (p42 : f 42)
  (p43 : f 43)
  (p44 : f 44)
  (p45 : f 45)
  (p46 : f 46)
  (p47 : f 47)
  (p48 : f 48)
  (p49 : f 49)
  (p50 : f 50)
  (p51 : f 51)
  (p52 : f 52)
  (p53 : f 53)
  (p54 : f 54)
  (p55 : f 55)
  (p56 : f 56)
  (p57 : f 57)
  (p58 : f 58)
  (p59 : f 59)
  (p60 : f 60)
  (p61 : f 61)
  (p62 : f 62)
  (p63 : f 63)
  (p64 : f 64)
    : (List.range 65).all f = true := by
  rw [show List.range 65 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] by decide]
  simp only [List.all_cons,List.all_nil,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59,p60,p61,p62,p63,p64,Bool.and_true]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def last : approved 59 ((target 58:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert40 : approved 41 ((target 40:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert41 : approved 42 ((target 41:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert42 : approved 43 ((target 42:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert43 : approved 44 ((target 43:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert44 : approved 45 ((target 44:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert45 : approved 46 ((target 45:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert46 : approved 47 ((target 46:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert47 : approved 48 ((target 47:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert48 : approved 49 ((target 48:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert49 : approved 50 ((target 49:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert50 : approved 51 ((target 50:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert51 : approved 52 ((target 51:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert52 : approved 53 ((target 52:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert53 : approved 54 ((target 53:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert54 : approved 55 ((target 54:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert55 : approved 56 ((target 55:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert56 : approved 57 ((target 56:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def cert57 : approved 58 ((target 57:ℤ)+1) = true := by
  unfold approved
  apply parts <;> decide +kernel
theorem all_pass {n : ℕ} (lo : 40≤n) (hi : n≤58) :
    approved (n+1) ((target n:ℤ)+1) = true := by
  interval_cases n
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact last

theorem line {B b a g E h D A C W G T p : ℤ} (ha : 0≤a) (hg : 0≤g)
    (hb : 0<B) (bb : B≤b) (hd : D≤C) (hh : 0<h)
    (eq : h*a=B*E+D*g)
    (k : max 0 (A+1)<h) (pe : p≤ max 0 (E-A))
    (vol : 4*T≤B*W+a*(E+1)+g*G-(B+a)*max 0 (E-A))
    (nn : 0≤h*W+max 0 (A+1)*A-(h-max 0 (A+1))*p) :
    let K := max 0 (A+1);
    -(h*G+K*C)*g ≤ b*(h*W+K*A)-4*h*T-b*(h-K)*p := by
  intro K
  let y := max 0 (E-A)
  have z : 0≤K := le_max_left _ _
  have q : a*(E+1)≤a*(K+y) := mul_le_mul_of_nonneg_left (by unfold K y;omega) ha
  have w : B*E≤B*(A+y) := mul_le_mul_of_nonneg_left (by unfold y;omega) hb.le
  have l : h*a≤B*(A+y)+C*g := by linarith only [eq,w,mul_le_mul_of_nonneg_right hd hg]
  change 4*T≤B*W+a*(E+1)+g*G-(B+a)*y at vol
  have v : 4*T≤B*W+a*K+g*G-B*y := by linarith only [vol,q]
  have inc := mul_le_mul_of_nonneg_right bb nn
  change 0≤h*W+K*A-(h-K)*p at nn
  change B*(h*W+K*A-(h-K)*p)≤b*(h*W+K*A-(h-K)*p) at inc
  have pos : 0≤B*(h-K) := mul_nonneg hb.le (by omega)
  change p≤y at pe
  linarith only [mul_le_mul_of_nonneg_left v hh.le,inc,mul_le_mul_of_nonneg_left l z,
    mul_le_mul_of_nonneg_left pe pos]

theorem nn_coeff {h W X p : ℤ} (hh : 0<h) (hw : 12≤W)
    (low : -6≤X) (hp : 0≤p) (pl : p≤ max 0 (5-X)) :
    0≤h*W+max 0 (X+1)*X-(h-max 0 (X+1))*p := by
  have l : 0≤ max 0 (X+1)*X := by
    rcases lt_or_ge X 0 with e|e
    · rw [max_eq_left (by omega : X+1≤0),zero_mul]
    exact mul_nonneg (le_max_left _ _) e
  linarith only [l,mul_nonneg (le_max_left 0 (X+1)) hp,mul_le_mul_of_nonneg_left (show p≤W by omega) hh.le]

theorem flat {B b a g E A W G T : ℤ} (ha : 0≤a)
    (hb : 0<B) (bb : B≤b) (hw : 0≤W) (sm : a+g≤B)
    (vol : 4*T≤B*W+a*(E+1)+g*G-(B+a)*max 0 (E-A)) :
    (max 0 (A+1)-G)*g ≤ b*(W+max 0 (A+1))-4*T := by
  let K := max 0 (A+1)
  have z : 0≤K := le_max_left _ _
  have q : a*(E+1)≤a*(K+max 0 (E-A)) := mul_le_mul_of_nonneg_left (by unfold K;omega) ha
  change (K-G)*g ≤ b*(W+K)-4*T
  linarith only [vol,q,mul_le_mul_of_nonneg_right sm z,mul_le_mul_of_nonneg_right bb (add_nonneg hw z),
    mul_nonneg hb.le (le_max_left 0 (E-A))]

theorem pair_drop {R U P V g : ℤ}
    (hR : U*g≤R) (hP : -V*g≤P) (u : 0<U) (v : 0≤V) : 0≤R*V+P*U := by
  linarith only [mul_le_mul_of_nonneg_right hR v,mul_le_mul_of_nonneg_right hP u.le]

theorem gate_result {t T h b A C B a g E D : ℤ} (good : gate t T h b A C)
    (ha : 0≤a) (hg : 1≤g) (sm : a+g≤B) (hb : 0<B) (bb : B≤b) (hd : D≤C)
    (hh : 7≤h) (hw : 12≤2*t+1-h) (low : -6≤A) (low' : -6≤C)
    (eq : h*a=B*E+D*g) (size : T≤(t-1)*B) (ht : 1≤t)
    (q : 4*T≤B*(2*t+1-h)+a*(E+1)+g*(A+C-(2*t+1-h)+2)-(B+a)*max 0 (E-A))
    (p : 4*T≤B*(2*t+1-h)+a*(E+1)+g*(2*t+1-h+2)-(B+a)*max 0 (E-C))
    (avg : 4*T≤B*(2*t+1-h+min A C)+a+2*g) :
    tight t h A C ∧ |E|≤4 ∧ g≤4*h := by
  let W := 2*t+1-h
  let K := max 0 (A+1)
  let L := max 0 (C+1)
  let G := A+C-W+2
  let R := b*(h*W+K*A)-4*h*T
  let U := -(h*G+K*C)
  let P := b*(h*W+L*C)-4*h*T
  let V := h*(W+2)+L*C
  simp only [gate,decide_eq_true_eq] at good
  obtain ⟨k,l,v,f⟩ := good
  have hh' : 0<h := by omega
  have hg' : 0≤g := by omega
  have hr : U*g≤R := by
    have z := line ha hg' hb bb hd hh' eq k (le_max_left _ _) q
      (nn_coeff hh' hw low le_rfl (le_max_left _ _))
    simpa only [mul_zero,sub_zero] using z
  have hp : -V*g≤P := by
    have z := line ha hg' hb bb hd hh' eq l (le_max_left _ _) p
      (nn_coeff hh' hw low' le_rfl (le_max_left _ _))
    simpa only [mul_zero,sub_zero] using z
  change 0≤V at v
  rcases f with ⟨u,m,n⟩|⟨u,j⟩
  · have z : (K-G)*g≤b*(W+K)-4*T := flat ha hb bb (by omega) sm q
    change U≤0 at u
    change G<K at m
    change R*(K-G)<U*(b*(W+K)-4*T) at n
    linarith only [n,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr m.le),mul_le_mul_of_nonpos_left z u]
  change 0<U at u
  have r : U≤R := by linarith only [hr,mul_le_mul_of_nonneg_left hg u.le]
  rcases j with z|z|⟨small,five,neg,nn,last⟩
  · exact False.elim ((not_lt_of_ge r) z)
  · exact False.elim ((not_lt_of_ge (pair_drop hr hp u v)) z)
  change R<4*h*U at small
  have g4 : g≤4*h := by
    by_contra! big
    linarith only [small,hr,mul_le_mul_of_nonneg_right big.le u.le]
  have up : E≤4 := by
    by_contra! z
    have i : U*g≤R-b*(h-K)*max 0 (5-A) :=
      line ha hg' hb bb hd hh' eq k (max_le_max le_rfl (by omega)) q
        (nn_coeff hh' hw low (le_max_left _ _) le_rfl)
    have j : -V*g≤P-b*(h-L)*max 0 (5-C) :=
      line ha hg' hb bb hd hh' eq l (max_le_max le_rfl (by omega)) p
        (nn_coeff hh' hw low' (le_max_left _ _) le_rfl)
    rcases five with bad|bad
    · exact (not_lt_of_ge ((mul_nonneg u.le hg').trans i)) bad
    exact (not_lt_of_ge (pair_drop i j u v)) bad
  have dn : -4≤E := by
    by_contra! z
    have bad : 5*B ≤ C*g := by
      linarith only [eq,mul_nonneg hh'.le ha,mul_le_mul_of_nonneg_right hd hg',
        mul_le_mul_of_nonneg_left (show E≤ -5 by omega) hb.le]
    have c : 0≤C := by nlinarith only [bad,hb,hg']
    have m : 5*B ≤ 4*C*h := by linarith only [bad,mul_le_mul_of_nonneg_left g4 c]
    linarith only [neg,size,mul_le_mul_of_nonneg_right m (show 0≤t-1 by omega)]
  refine ⟨?_,abs_le.mpr ⟨dn,up⟩,g4⟩
  rcases last with bad|s
  · have pos : 0≤h*(2*t+1-h+min A C)+4 := by
      have := mul_nonneg hh'.le (show 0≤2*t+1-h+min A C by omega)
      omega
    linarith only [bad,eq,mul_le_mul_of_nonneg_left avg hh'.le,mul_le_mul_of_nonneg_left up hb.le,
      mul_le_mul_of_nonneg_right hd hg',mul_le_mul_of_nonneg_right bb pos,mul_le_mul_of_nonneg_left g4 nn]
  exact s

theorem to_shape {t a b c r l e f μ ν A C : ℤ} (ht : 41≤t)
    (basis : aligned a b c r l e f μ ν)
    (hr : 0≤ r) (hl : 0≤l) (bc : b< c)
    (u : r+μ≤2*t+1) (v : l+ν≤2*t+1)
    (ea : A=2*t+1-l-μ) (ec : C=2*t+1-r-ν)
    (bounds : tight t (r+l) A C) (he : |e+f|≤4) (hg : c-b≤4*(r+l)) :
    Interval.shape t r l e f μ ν := by
  obtain ⟨_,x,y,z,w,k,m⟩ := bounds
  have hh : 0< r+l := by omega
  have id := (weight_id basis).2.2.1
  have le : |e|≤8 := by
    have p : (r+l)*e=r*(e+f)-(c-b) := by rw [id];ring
    have q := mul_le_mul_of_nonneg_left he hr
    have h := abs_sub (r*(e+f)) (c-b)
    rw [← p,abs_mul,abs_of_pos hh,abs_mul,abs_of_nonneg hr,abs_of_pos (sub_pos.mpr bc)] at h
    exact le_of_mul_le_mul_left (by linarith only [h,q,hg,hl]) hh
  have lf : |f|≤8 := by
    have p : (r+l)*f=l*(e+f)+(c-b) := by rw [id];ring
    have q := mul_le_mul_of_nonneg_left he hl
    have h := abs_add_le (l*(e+f)) (c-b)
    rw [← p,abs_mul,abs_of_pos hh,abs_mul,abs_of_nonneg hl,abs_of_pos (sub_pos.mpr bc)] at h
    exact le_of_mul_le_mul_left (by linarith only [h,q,hg,hr]) hh
  have gap : |μ-ν|≤ max A C := by rw [abs_le];omega
  have d : |r-l|≤ max A C := by rw [abs_le];omega
  have low : 260*t≤1000*r ∧ 260*t≤1000*l := by
    have dd := (abs_le.mp (d.trans z))
    clear * - x dd ht
    by_cases h : t≤43
    · interval_cases t <;> omega
    omega
  have dd : |r-l|≤7 := d.trans z
  have p : |μ-ν|≤7 := gap.trans z
  have p₁ : 121*t≤100*μ ∧ 121*t≤100*ν ∧ 100*μ≤169*t ∧ 100*ν≤169*t := by
    have j := abs_le.mp gap
    clear * - ea ec j k m
    omega
  have j : 157*t≤100*(r+μ) ∧ 157*t≤100*(l+ν) := by
    clear * - ea ec w ht u v
    omega
  clear * - le lf x y p₁ low j p dd he ht
  have dr := abs_le.mp dd
  have dk := abs_le.mp p
  unfold Interval.shape
  omega

theorem extract {T t h v m : ℤ} (ok : approved t T) (h1 : 7≤h) (h2 : h≤71)
    (v1 : 0≤v) (v2 : v≤13) (m1 : 0≤2*m+v) (m2 : m≤(2*t+1)/4+5)
    (z : 0≤ square (2*t+1) T h 0) (k : 0≤ square (2*t+1) T h v) :
    row t T h v m := by
  unfold approved at ok
  have a := List.all_eq_true.mp ok (h-7).toNat (List.mem_range.mpr (by omega))
  rw [show ((h-7).toNat:ℤ)+7=h by omega] at a
  simp only [Bool.or_eq_true, decide_eq_true_eq,not_lt_of_ge z,false_or] at a
  have b := List.all_eq_true.mp a v.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg v1] at b
  simp only [slab,Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge k,false_or] at b
  have c := List.all_eq_true.mp b (m+v/2).toNat (List.mem_range.mpr (by omega))
  rw [show ((m+v/2).toNat:ℤ)-v/2=m by omega] at c
  exact c

theorem get_gate {T t h d D A C B : ℤ} (ok : approved t T) (ht : 41≤t)
    (h1 : 7≤h) (h2 : h≤71)
    (asym : d-D=A-C) (v2 : |A-C|≤13) (S : 0≤A+C) (m2 : min A C≤(2*t+1)/4+5)
    (z : 0≤ square (2*t+1) T h 0) (k : 0≤ square (2*t+1) T h |A-C|)
    (vol : 2*B=h*(2*(2*t+1)-h-(A+C))-d*D)
    (height : 4*T≤B*(2*t+1-h+min A C+2)) :
    ∃ b : ℤ, B≤b ∧ gate t T h b A C := by
  let v := |A-C|
  let m := min A C
  have eq : 2*m+v=A+C := by unfold m v;rw [abs_eq_max_neg];omega
  have r := extract ok h1 h2 (abs_nonneg _) v2 (by omega : 0≤2*m+v) m2 z k
  let b := (4*h*(2*(2*t+1)-h-(2*m+v))+v^2)/8
  have l : B≤b := by
    have q : v^2=(d-D)^2 := by unfold v;rw [sq_abs,asym]
    have w : 8*B≤4*h*(2*(2*t+1)-h-(2*m+v))+v^2 := by
      rw [eq];linarith only [q,vol,sq_nonneg (d+D)]
    unfold b;omega
  have p : 0≤2*t+1-h+m+2 := by omega
  have lb := height.trans (mul_le_mul_of_nonneg_right l p)
  simp only [row,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at r
  rcases r with z|⟨a,c⟩
  · exact False.elim ((not_lt_of_ge lb) z)
  refine ⟨b,l,?_⟩
  change gate t T h b m (m+v) = true at a
  change gate t T h b (m+v) m = true at c
  rcases le_total A C with f|f
  · rwa [show m=A by unfold m;omega,show A+v=C by unfold v;rw [abs_eq_max_neg];omega] at a
  rwa [show m=C by unfold m;omega,show C+v=A by unfold v;rw [abs_eq_max_neg];omega] at c

theorem link {n : ℕ} {a b c r l e f μ ν : ℤ}
    (lo : 40≤n) (hi : n≤58) (ok : approved (n+1) ((target n:ℤ)+1))
    (ha : 0<a) (ab : a<b) (bc : b< c)
    (sz : (target n:ℤ)+1≤n*c) (basis : aligned a b c r l e f μ ν)
    (hr : 0≤ r) (hl : 0≤l) (mx : r+l≤2*(n:ℤ)+3)
    (u : r+μ≤2*(n:ℤ)+3) (v : l+ν≤2*(n:ℤ)+3)
    (av : let R := 2*(n:ℤ)+3
          2*(2*((target n:ℤ)+1)-|a+b-c|)≤(b+c)*(R-(r+l)+min (R-l-μ) (R-r-ν)))
    (pair : penalized (2*n+3) (2*((target n:ℤ)+1)-|a+b-c|) a b c r l e f μ ν) :
    Interval.shape (n+1) r l e f μ ν := by
  let t := (n:ℤ)+1
  let T := (target n:ℤ)+1
  let N := 2*(n:ℤ)+3
  let A := N-l-μ
  let C := N-r-ν
  let h := r+l
  let W := N-h
  have eq : N=2*t+1 := by unfold N t;ring
  have S : 0≤A+C := by unfold A C N;omega
  have asy : (r-l)-(μ-ν)=A-C := by unfold A C;ring
  have H : 4*T≤(b+c)*(W+min A C+2) := by
    change 2*(2*T-|a+b-c|)≤(b+c)*(W+min A C) at av
    have k : |a+b-c|≤b+c := by rw [abs_le];omega
    linarith only [k,av]
  obtain ⟨lb,ub,m2,z,dl,sv⟩ := strip (n:=n) (by omega) hi ha ab bc basis hr hl mx H
  rw [asy] at dl sv
  obtain ⟨ia,ib,ig,_⟩ := weight_id basis
  have vol : 2*(b+c)=h*(2*N-h-(A+C))-(r-l)*(μ-ν) := by unfold h A C; rw [ib];ring
  have choose : ∃ b' : ℤ, b+c≤b' ∧ gate t T h b' A C := by
    apply get_gate ok (by omega) lb ub asy dl S <;> rw [← eq]
    · exact m2
    · exact z
    · exact sv
    · exact vol
    · exact H
  obtain ⟨B,bb,cert⟩ := choose
  have bal : h*(2*a)=(b+c)*(e+f)+(μ-ν)*(c-b) := by unfold h;rw [ia,ib,ig];ring
  have s : T≤(t-1)*(b+c) := by
    rw [show t-1=(n:ℤ) by unfold t;ring]
    exact sz.trans (mul_le_mul_of_nonneg_left (by omega) (by omega))
  have gap : μ-ν≤C := by unfold C N;omega
  have low : -6≤A ∧ -6≤C := by rw [abs_le] at dl;omega
  have w : 12≤2*t+1-h := by unfold t h;omega
  have charge : 2*|a+b-c|≤2*a+2*(c-b) := by rw [abs_eq_max_neg];omega
  obtain ⟨q,p⟩ := pair
  have res := gate_result (B:=b+c) (a:=2*a) (g:=c-b) (E:=e+f) cert
    (by omega) (by omega) (by omega) (by omega) bb gap lb w low.1 low.2 bal s (by omega)
  have cond : tight t h A C ∧ |e+f|≤4 ∧ c-b≤4*h := by
    apply res <;> rw [←eq]
    · rw [show e+f-A=e+f-N+l+μ by unfold A;ring]
      unfold A C h T N
      linarith only [q,charge]
    · rw [show e+f-C=e+f-N+r+ν by unfold C;ring]
      unfold h T N
      linarith only [p,charge]
    · change 2*(2*T-|a+b-c|)≤(b+c)*(N-h+min A C) at av
      linarith only [av,charge]
  exact to_shape (by omega) basis hr hl bc (by omega) (by omega)
    (by unfold A N;ring) (by unfold C N;ring) cond.1 cond.2.1 cond.2.2

theorem upper40 {n : ℕ} (lo : 40≤n) (hi : n≤58)
    (ok : approved (n+1) ((target n:ℤ)+1)) : ¬∃ x y z, remaining n x y z := by
  rintro ⟨a,b,c,rem⟩
  have rem₀ := rem
  obtain ⟨ha,ab,bc,_,sz,_,_,geom,_⟩ := rem
  obtain ⟨u,v,g,hu,hv⟩ := orient geom
  rw [Nat.cast_add,Nat.cast_one] at g sz
  have h := coords g
  have z := average ha.le ab.le bc.le g
  have s := pair_cap ha.le ab.le bc.le g
  obtain ⟨p,q,_,_,fit⟩ := g.2
  have iu := distance_bound fit.1.1 fit.1.2.1 (sub_sub_cancel _ _)
  have iv := distance_bound fit.1.1 fit.1.2.2 (sub_sub_cancel _ _)
  have iw := distance_bound (e:=u-v) fit.1.2.2 fit.1.2.1
    (by ext <;> simp only [Prod.fst_sub,Prod.snd_sub,doubled,Int.cast_sub] <;> ring)
  unfold taxicab at iu iv iw
  simp only [Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at iu iv iw
  apply Interval.exclude_shape (by omega) hi rem₀ h
  apply link lo hi ok ha ab bc sz h hu (by omega) (by omega)
    (by unfold diff;omega) (by unfold diff;omega) _ s
  simpa only [sub_neg_eq_add,←sub_eq_add_neg] using z

theorem gap40 :
    (∀ n : ℕ, 5<n → a n = (Finset.range n).sup (fun m => (P n m).toNat)) ↔
      ∀ n : ℕ, 12≤n → n≤39 → ¬∃ x y z, remaining n x y z := by
  rw [Bits.gap_after_eleven]
  constructor
  · intro h n hl hu
    exact h n hl (by omega)
  intro h n hl hu
  by_cases big : 40≤n
  · exact upper40 big hu (all_pass big hu)
  exact h n hl (by omega)

theorem split_abs {x a b e : ℝ} (l : -b≤x) (r : x≤a) :
    let m := max (-b) (min a e)
    |x-m|+|m-e|=|x-e| := by
  intro m
  rcases le_total x e with k|k
  · have p : x≤ m := le_max_of_le_right (le_min r k)
    have q : m≤e := max_le (l.trans k) (min_le_right _ _)
    rw [abs_of_nonpos (sub_nonpos.mpr p),abs_of_nonpos (sub_nonpos.mpr q),
      abs_of_nonpos (sub_nonpos.mpr k)]
    ring
  have p : m≤x := max_le l ((min_le_right _ _).trans k)
  have q : e≤ m := le_max_of_le_right (le_min (k.trans r) le_rfl)
  rw [abs_of_nonneg (sub_nonneg.mpr p),abs_of_nonneg (sub_nonneg.mpr q),
    abs_of_nonneg (sub_nonneg.mpr k)]
  ring

theorem recover {a B g A C E L W d Z : ℝ} (ha : 0≤a) (hg : 0≤g) (ab : a+g≤B)
    (x : ℝ) (l : -C≤x) (u : x≤A) (lev : L≤B*(W-|x-E|)+a*x+g*(Z-|x-d|)) :
    let m := max (-C) (min A E)
    L≤B*(W-|m-E|)+a*m+g*(Z-|m-d|) := by
  intro m
  have p : |x-m|+|m-E|=|x-E| := split_abs l u
  have h := abs_sub_le m x d
  rw [abs_sub_comm m x] at h
  linarith only [lev,congrArg (fun r : ℝ => B*r) p,mul_le_mul_of_nonneg_left h hg,
    mul_le_mul_of_nonneg_right ab (abs_nonneg (x-m)),mul_le_mul_of_nonneg_left (le_abs_self (x-m)) ha]

def cutE (E A C : ℤ) := max (-C) (min A E)

def angles (N L a b c r l e f μ ν : ℤ) : Prop :=
  let A := N-l-μ
  let C := N-r-ν
  let E := e+f
  let W := N-(r+l)
  let x := cutE E A C
  let y := cutE E C A
  2*L≤(b+c)*(W-|x-E|)+2*a*x+(c-b)*(A+C-W-|x-(r-l)|) ∧
    2*L≤(b+c)*(W-|y-E|)+2*a*y+(c-b)*(W-|y-(μ-ν)|)

theorem projection {N L a b c : ℤ} {u v : Z3} (ha : 0≤a) (ab : a≤b) (bc : b≤ c)
    (g : frame N L a b c u v) :
    angles N L a b c u.1 (-v.1) (rightEdge u) (leftEdge v) (diff u) (diff v) := by
  have m : 2*a*(u.1+v.1)+(b+c)*(leftEdge v-rightEdge u) = (c-b)*(diff u+diff v) := by
    obtain ⟨e,f,h,_⟩ := weight_id (coords g)
    rw [e,f,h];ring
  have mc : 2*(a:ℝ)*(u.1+v.1:ℝ)+(b+c:ℝ)*(leftEdge v-rightEdge u:ℝ) =
      (c-b:ℝ)*(diff u+diff v:ℝ) := by exact_mod_cast m
  obtain ⟨_,p,q,hp,hq,⟨p₀,p₁,p₂⟩,⟨q₀,q₁,q₂⟩⟩ := g
  have sixth {x : R3} (k : length3 x≤N) : -x.1+x.2.1-x.2.2≤N := by
    unfold length3 at k
    linarith only [k,neg_le_abs x.1,le_abs_self x.2.1,neg_le_abs x.2.2]
  have pa' := sixth p₀
  have qz := sixth q₂
  obtain ⟨_,_,pa,_,_⟩ := facet p₀
  obtain ⟨_,pb,_,_,pc⟩ := facet p₁
  obtain ⟨pd,_,_,pe,_⟩ := facet p₂
  obtain ⟨_,_,_,qa,qb⟩ := facet q₀
  obtain ⟨qc,_,qd,_,_⟩ := facet q₁
  obtain ⟨_,qe,_,_,_⟩ := facet q₂
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,doubled,level3] at pb pc pd pe qc qd qe qz hp hq
  let A := (N:ℝ)+v.1-diff u
  let C := (N:ℝ)-u.1-diff v
  let E := (rightEdge u:ℝ)+leftEdge v
  let W := (N:ℝ)-(u.1-v.1:ℝ)
  let d := (u.1:ℝ)+v.1
  let D := (diff u:ℝ)-diff v
  let x := q.1+d
  let y := p.1-d
  have pos : 0≤(b+c:ℝ) := by exact_mod_cast (show 0≤b+c by omega)
  have gg : 0≤(c-b:ℝ) := by exact_mod_cast (show 0≤ c-b by omega)
  have aa : 0≤2*(a:ℝ) := by exact_mod_cast (show 0≤2*a by omega)
  have sm : 2*(a:ℝ)+(c-b:ℝ)≤b+c := by exact_mod_cast (show 2*a+(c-b)≤b+c by omega)
  have qH : q.2.1+q.2.2+|x-E| ≤ W+rightEdge u-leftEdge v := by
    rw [← le_sub_iff_add_le',abs_le]
    simp only [x,E,W,d,rightEdge,leftEdge,Int.cast_neg,Int.cast_add]
    constructor <;> linarith only [qc,qe]
  have pH : p.2.1+p.2.2+|y-E| ≤ W-rightEdge u+leftEdge v := by
    rw [← le_sub_iff_add_le',abs_le]
    simp only [y,E,W,d,rightEdge,leftEdge,Int.cast_neg,Int.cast_add]
    constructor <;> linarith only [pb,pd]
  have qD : q.2.2-q.2.1+|x-d|≤N := by
    rw [← le_sub_iff_add_le',abs_le]
    unfold x;constructor <;> linarith only [qa,qb]
  have pD : p.2.2-p.2.1+|y-D|≤A+C-N := by
    rw [← le_sub_iff_add_le',abs_le]
    simp only [y,D,d,A,C,diff,Int.cast_sub];constructor <;> linarith only [pc,pe]
  have X := recover (W:=W) (A:=A) (C:=C) (E:=E) (d:=d) (Z:=A+C-W) (L:=2*(L:ℝ))
    aa gg sm x (by simp [x,d,C,diff];linarith only [qz,qb])
    (by simp [x,d,A,diff];linarith only [qd,qa])
    (by
      have f := mul_le_mul_of_nonneg_left qH pos
      have k := mul_le_mul_of_nonneg_left qD gg
      unfold x d A C W at *
      linarith only [f,k,hq,mc])
  have Y := recover (W:=W) (A:=C) (C:=A) (E:=E) (d:=D) (Z:=W) (L:=2*(L:ℝ))
    aa gg sm y (by simp [y,d,A,diff];linarith only [pa',pc])
    (by simp [y,d,C,diff];linarith only [pa,pe])
    (by
      have f := mul_le_mul_of_nonneg_left pH pos
      have k := mul_le_mul_of_nonneg_left pD gg
      unfold y d A C W at *
      linarith only [f,k,hp,mc])
  simp only [angles,cutE,sub_neg_eq_add,← sub_eq_add_neg]
  simp only [A,C,E,W,d,D] at X Y
  exact ⟨by exact_mod_cast X,by exact_mod_cast Y⟩

abbrev Window := ℤ × ℤ

def clip (w : Window) (a b : ℤ) : Window :=
  if 0<a then (w.1,min w.2 (b/a))
  else if a<0 then (max w.1 (-(b/(-a))),w.2)
  else if b<0 then (1,0) else w

def each (lo hi : ℤ) (p : ℤ → Bool) : Bool :=
  (List.range (hi-lo+1).toNat).all fun i => p (lo+i)

def leaf (t r l μ ν E B g : ℤ) : Bool :=
  let f := (g+l*E)/(r+l)
  let e := E-f
  let a := (μ*f+ν*e)/2
  let b := (B-g)/2
  let c := (B+g)/2
  decide (a≤0 ∨ b≤a ∨ Int.gcd a (Int.gcd b c:ℤ)≠1) ||
  @decide (Interval.shape t r l e f μ ν) (by unfold Interval.shape;infer_instance) ||
  holes.any fun z => decide (z.1=(t-1).toNat ∧ z.2.1=a ∧ z.2.2.1=b ∧ z.2.2.2.1=c)

def endscan (t T h A C d D r l μ ν B E j : ℤ) : Bool :=
  let W := 2*t+1-h
  let x := cutE E A C
  let R := B*(h*(W-|x-E|)+E*(x+j))-4*h*T
  let U := h*(W-(A+C)+2*j+|x-d|)-D*(x+j)
  decide (0≤U ∧ R<U) ||
  let y := cutE E C A
  let P := B*(h*(W-|y-E|)+E*(y+j))-4*h*T
  let V := h*(W-2*j-|y-D|)+D*(y+j)
  let w := clip (clip (1,B-3) U R) (-V) P
  decide (w.2<w.1) ||
  let z := clip (clip (clip w (-D) (B*E-2*h)) (D+h) (B*(h-E)-2*h)) (-j*(D-2*h)) (j*B*E)
  let a := z.1+(h*ν-l*E-z.1)%(2*h)
  decide (z.2<a) ||
  each 0 ((z.2-a)/(2*h)) fun i => leaf t r l μ ν E B (a+2*h*i)

def slope (w : Window) (big : Bool) (h W B T D X K G : ℤ) : Window :=
  let p := clip w (K-G) (B*(W+K)-4*T)
  let q := if big then p else clip p (-(G+K)) (B*W-4*T)
  if K≤h then clip q (-(h*G+D*K)) (B*(h*W+X*K)-4*h*T) else q

def branch (t T h A C d D r l μ ν B : ℤ) (big : Bool) : Bool :=
  let W := 2*t+1-h
  let K := max 0 (if big then A+1 else d-1)
  let L := max 0 (if big then C+1 else D-1)
  let G := A+C-W+(if big then d-A else 2)
  let F := W+(if big then D-C else 2)
  let u := slope (1,B-3) big h W B T D A K G
  decide (u.2<u.1) ||
  let z := slope u big h W B T D C L F
  decide (z.2<z.1) ||
  let lo := max (-W) (min 0 ((-D*z.2)/B))
  let cap := if big then max h (-D) else max 0 ((h-D)*z.2/B)
  let hi := min (min W cap)
    (min (A+(B*(W+K)-4*T-min ((K-G)*z.1) ((K-G)*z.2))/B)
         (C+(B*(W+L)-4*T-min ((L-F)*z.1) ((L-F)*z.2))/B))
  let e := lo+(lo+h+A+C)%2
  decide (hi<e) ||
  each 0 ((hi-e)/2) fun i =>
    let E := e+2*i
    (!big || endscan t T h A C d D r l μ ν B E 1) &&
    endscan t T h A C d D r l μ ν B E (-1)

def diagonal (t T h A C d : ℤ) : Bool :=
  let N := 2*t+1
  let D := d+C-A
  let r := (h+d)/2
  let l := h-r
  let μ := N-l-A
  let ν := N-r-C
  let B := r*ν+l*μ
  decide (h< |d| ∨ N-h< |D| ∨ B*(N-h+min A C+2)<4*T ∨ (t-1)*B<T) ||
    (branch t T h A C d D r l μ ν B true && branch t T h A C d D r l μ ν B false)

def direction (t T h b A C : ℤ) : Bool :=
  (decide (12≤2*t+1-h) && gate t T h b A C && !@decide (tight t h A C) (by unfold tight;infer_instance)) ||
  let d := -C+(h+C)%2
  each 0 ((A-d)/2) fun i => diagonal t T h A C (d+2*i)

def layer (t T h v m : ℤ) : Bool :=
  let N := 2*t+1
  let b := (4*h*(2*N-h-(2*m+v))+v^2)/8
  decide (b*(N-h+m+2)<4*T) ||
    (direction t T h b m (m+v) && (decide (v=0) || direction t T h b (m+v) m))

def completeAt (t T h : ℤ) : Bool :=
  let N := 2*t+1
  decide (N<h ∨ square N T h 0<0) ||
  each 0 13 fun v => decide (square N T h v<0) ||
    each (-(v/2)) (N/4+5) fun m => layer t T h v m

theorem at_each {lo hi i : ℤ} {p : ℤ → Bool}
    (all : each lo hi p) (l : lo ≤ i) (u : i ≤ hi) : p i := by
  have h := List.all_eq_true.mp all (i-lo).toNat (List.mem_range.mpr (by omega))
  rwa [show lo+((i-lo).toNat:ℤ)=i by omega] at h

def safeAt (n : ℕ) : Prop :=
  ∀ h : ℤ, 7 ≤ h → h ≤ 71 → completeAt (n+1) ((target n:ℤ)+1) h = true

def inside (g : ℤ) (w : Window) : Prop := w.1≤g ∧ g≤w.2

theorem move {g a b : ℤ} {w : Window} (h : inside g w) (k : a*g≤b) :
    inside g (clip w a b) := by
  unfold clip
  split
  · rename_i p
    exact ⟨h.1,le_min h.2 ((Int.le_ediv_iff_mul_le p).mpr (by rw [mul_comm];exact k))⟩
  split
  · rename_i p
    have z : -g≤b/(-a) :=
      (Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith only [k])
    exact ⟨max_le h.1 (by omega),h.2⟩
  rw [show a=0 by omega,zero_mul] at k
  rw [if_neg (by omega)]
  exact h

theorem no_void {g : ℤ} {w : Window} (h : inside g w) {k : Bool}
    (ok : (decide (w.2<w.1) || k) = true) : k = true := by
  simpa only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge (h.1.trans h.2),false_or] using ok

theorem at_step {s t i p : ℤ} (pos : 0<p) (l : s≤ i) (u : i≤t) (cong : (i-s)%p=0)
    {f : ℤ → Bool} (ok : each 0 ((t-s)/p) (fun j => f (s+p*j))) : f i := by
  have m := Int.emod_add_mul_ediv (i-s) p
  rw [cong,zero_add] at m
  have z : 0≤(i-s)/p := Int.ediv_nonneg (by omega) pos.le
  have g : (i-s)/p ≤ (t-s)/p := (Int.le_ediv_iff_mul_le pos).mpr (by rw [mul_comm,m];omega)
  have w := at_each ok z g
  rwa [m,show s+(i-s)=i by omega] at w

theorem exclusion {n : ℕ} {a b c r l e f μ ν : ℤ} (lo : 12≤n) (hi : n≤39)
    (rem : remaining n a b c) (basis : aligned a b c r l e f μ ν)
    (h : 0< r+l) (test : leaf (n+1) r l μ ν (e+f) (b+c) (c-b)) : False := by
  have rem' := rem
  obtain ⟨ha,ab,bc,p,_,_,_,_,_,one,ok⟩ := rem
  obtain ⟨z,_,j,_⟩ := weight_id basis
  have wf : (c-b+l*(e+f))/(r+l) = f := by
    rw [show c-b+l*(e+f)=(r+l)*f by rw [j];ring]
    exact Int.mul_ediv_cancel_left f h.ne'
  simp only [leaf,wf,add_sub_cancel_right,← z,
    show b+c-(c-b)=2*b by ring,show b+c+(c-b)=2*c by ring,
    Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0),Bool.or_eq_true,
    decide_eq_true_eq,List.any_eq_true] at test
  have g := base_target (n:=n) (by omega)
  have bound : ((2*n*(n+1):ℕ):ℤ)≤(target n:ℤ) := by push_cast;exact g
  have cov : covered n (target n+1) a b c := shell_suffices
    (by rw [abs_of_pos ha];omega) (by rw [abs_of_pos (ha.trans ab)];omega)
    (by rw [abs_of_pos ((ha.trans ab).trans bc)];omega) ok one
  rcases test with (s|s)|⟨⟨n',a',b',c',m⟩,mem,eq⟩
  · have := primitive one
    omega
  · exact Interval.exclude_shape lo (by omega) rem' basis s
  simp at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact outside cov m mem

def limitPair (t T h A C d D E B a g : ℤ) : Prop :=
  let W := 2*t+1-h
  let x := cutE E A C
  let y := cutE E C A
  4*T≤B*(W-|x-E|)+a*x+g*(A+C-W-|x-d|)+|a-2*g| ∧
  4*T≤B*(W-|y-E|)+a*y+g*(W-|y-D|)+|a-2*g|

theorem final_step {t T h A C d D E B a g j r l μ ν : ℤ}
    (hh : 0<h) (sm : a+g≤B-2) (ha : 2≤a) (hg : 1≤g)
    (par : (g+l*E-h*ν)%(2*h)=0)
    (bal : h*a=B*E+D*g) (sg : |a-2*g|=j*(a-2*g))
    (p : limitPair t T h A C d D E B a g)
    (test : endscan t T h A C d D r l μ ν B E j) :
    leaf t r l μ ν E B g := by
  let W := 2*t+1-h
  let x := cutE E A C
  let y := cutE E C A
  let R := B*(h*(W-|x-E|)+E*(x+j))-4*h*T
  let U := h*(W-(A+C)+2*j+|x-d|)-D*(x+j)
  let P := B*(h*(W-|y-E|)+E*(y+j))-4*h*T
  let V := h*(W-2*j-|y-D|)+D*(y+j)
  obtain ⟨q,z⟩ := p
  rw [sg] at q z
  have m : U*g≤R := by
    unfold U R x W
    linarith only [mul_le_mul_of_nonneg_left q hh.le,congrArg (fun t => t*(cutE E A C+j)) bal]
  have n : -V*g≤P := by
    unfold P V y W
    linarith only [mul_le_mul_of_nonneg_left z hh.le,congrArg (fun t => t*(cutE E C A+j)) bal]
  have s : inside g (1,B-3) := ⟨hg,by change g≤B-3;omega⟩
  have k := move (move s m) n
  have i := move k (show -D*g≤B*E-2*h by linarith only [bal,mul_le_mul_of_nonneg_left ha hh.le])
  have o := move i (show (D+h)*g≤B*(h-E)-2*h by linarith only [bal,mul_le_mul_of_nonneg_left sm hh.le])
  have c := move o (show (-j*(D-2*h))*g≤j*B*E by
    have pos : 0≤j*(a-2*g) := by rw [← sg];exact abs_nonneg _
    linarith only [mul_nonneg hh.le pos,congrArg (fun t => j*t) bal])
  let w := clip (clip (1,B-3) U R) (-V) P
  let win := clip (clip (clip w (-D) (B*E-2*h)) (D+h) (B*(h-E)-2*h)) (-j*(D-2*h)) (j*B*E)
  let start := win.1+(h*ν-l*E-win.1)%(2*h)
  change inside g win at c
  have eq : (h*ν-l*E-win.1)%(2*h)=(g-win.1)%(2*h) := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [show h*ν-l*E-win.1-(g-win.1)= -(g+l*E-h*ν) by ring]
    exact dvd_neg.mpr (Int.dvd_of_emod_eq_zero par)
  have lo : start≤g := by
    unfold start;rw [eq]
    have hd := Int.emod_add_mul_ediv (g-win.1) (2*h)
    have pos := mul_nonneg (by omega : 0≤2*h) (Int.ediv_nonneg (show 0≤g-win.1 by have := c.1;omega) (by omega : 0≤2*h))
    omega
  have dv : (g-start)%(2*h)=0 := by
    unfold start;rw [eq,show g-(win.1+(g-win.1)%(2*h))=(g-win.1)-(g-win.1)%(2*h) by ring]
    simp [Int.sub_emod]
  have bad : ¬ (0≤U ∧ R<U) := by
    rintro ⟨p,q⟩
    linarith only [q,m,mul_le_mul_of_nonneg_left hg p]
  unfold endscan at test
  change (decide (0≤U ∧ R<U) || (decide (w.2<w.1) ||
    (decide (win.2< start) || each 0 ((win.2-start)/(2*h)) (fun i => leaf t r l μ ν E B (start+2*h*i))))) = true at test
  have ok : ¬ win.2< start := not_lt_of_ge (lo.trans c.2)
  have ok' : ¬ w.2<w.1 := not_lt_of_ge (k.1.trans k.2)
  simp only [Bool.or_eq_true,decide_eq_true_eq,bad,ok,ok',false_or] at test
  exact at_step (by omega : 0<2*h) lo c.2 dv (f:=leaf t r l μ ν E B) test

theorem tilt {a g B E T W J X H : ℤ} {big : Bool}
    (ha : 0≤a) (hg : 0≤g)
    (cond : big=true ↔ g≤a)
    (x : ℤ) (xu : x≤X)
    (i : 4*T≤B*(W-|x-E|)+a*x+g*(J-|x-H|)+|a-2*g|) :
    let K := max 0 (if big then X+1 else H-1)
    let G := J+(if big then H-X else 2)
    4*T+B*|x-E| ≤ B*W+a*K+g*G := by
  intro K G
  have z := le_abs_self (x-H)
  cases big
  · have b : a≤g := by simp at cond;omega
    have l : a*x≤a*H+g*|x-H| := by
      linarith only [mul_le_mul_of_nonneg_left z ha,mul_le_mul_of_nonneg_right b (abs_nonneg (x-H))]
    rw [abs_of_nonpos (show a-2*g≤0 by omega)] at i
    have s : H-1≤K := le_max_right _ _
    simp [G]
    linarith only [i,l,mul_le_mul_of_nonneg_left s ha]
  · have b := cond.mp rfl
    have r : |a-2*g|≤a := abs_le.mpr (by omega)
    have s : X+1≤K := le_max_right _ _
    simp [G]
    linarith only [i,r,mul_le_mul_of_nonneg_left z hg,
      mul_le_mul_of_nonneg_left xu (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left s ha]

theorem slope_sound {w : Window} {h a g B D E T W G X K x : ℤ} {big : Bool}
    (start : inside g w) (hh : 0<h) (hb : 0<B) (sm : a+g≤B) (k : 0≤K)
    (cond : big=true ↔ g≤a) (bal : h*a=B*E+D*g)
    (xu : x≤X) (limit : 4*T+B*|x-E| ≤ B*W+a*K+g*G) :
    inside g (slope w big h W B T D X K G) ∧
    B*(E-X)≤B*(W+K)-4*T-(K-G)*g := by
  have sz := mul_le_mul_of_nonneg_right sm k
  have nn := mul_nonneg hb.le (abs_nonneg (x-E))
  have m : (K-G)*g≤B*(W+K)-4*T := by linarith only [limit,sz,nn]
  have e : E-X≤|x-E| := by linarith only [xu,neg_le_abs (x-E)]
  refine ⟨?_,by linarith only [limit,sz,mul_le_mul_of_nonneg_left e hb.le]⟩
  have y := move start m
  have z : inside g (if big then clip w (K-G) (B*(W+K)-4*T)
      else clip (clip w (K-G) (B*(W+K)-4*T)) (-(G+K)) (B*W-4*T)) := by
    split
    · exact y
    rename_i f
    have t : a≤g := le_of_not_ge (mt cond.mpr f)
    exact move y (by linarith only [limit,nn,mul_le_mul_of_nonneg_right t k])
  unfold slope
  dsimp only
  split
  · rename_i f
    apply move z
    have bd := mul_le_mul_of_nonneg_left e hb.le
    linarith only [mul_le_mul_of_nonneg_left limit hh.le,mul_le_mul_of_nonneg_right bd k,
      congrArg (fun t => t*K) bal,mul_le_mul_of_nonneg_right f nn]
  exact z

theorem cap_from_window {E X B W T K G g : ℤ} {w : Window}
    (ok : inside g w) (hb : 0<B) (z : B*(E-X)≤B*(W+K)-4*T-(K-G)*g) :
    E≤X+(B*(W+K)-4*T-min ((K-G)*w.1) ((K-G)*w.2))/B := by
  have l : min ((K-G)*w.1) ((K-G)*w.2)≤(K-G)*g := by
    rcases le_total 0 (K-G) with e|e
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left ok.1 e)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left ok.2 e)
  rw [← sub_le_iff_le_add',Int.le_ediv_iff_mul_le hb]
  linarith only [z,l]

theorem Eband {E W D g B a h : ℤ} {big : Bool} {w : Window}
    (ok : inside g w) (hb : 0<B) (hg : 0≤g) (ha : 0≤a)
    (sm : a+g≤B) (cond : big=true ↔ g≤a) (hh : 0<h)
    (bal : h*a=B*E+D*g) (width : |E|≤W) :
    max (-W) (min 0 ((-D*w.2)/B)) ≤ E ∧
      E≤ min W (if big then max h (-D) else max 0 ((h-D)*w.2/B)) := by
  obtain ⟨l,u⟩ := abs_le.mp width
  refine ⟨max_le l ?_,le_min u ?_⟩
  · rcases le_total D 0 with k|k
    · apply min_le_of_left_le
      exact le_of_mul_le_mul_left (by linarith only [bal,mul_nonpos_of_nonpos_of_nonneg k hg,mul_nonneg hh.le ha]) hb
    apply min_le_of_right_le
    apply le_of_mul_le_mul_left _ hb
    have p : (-D*w.2/B)*B≤ -D*w.2 := (Int.le_ediv_iff_mul_le hb).mp le_rfl
    linarith only [bal,p,mul_le_mul_of_nonneg_left ok.2 k,mul_nonneg hh.le ha]
  split
  · apply le_of_mul_le_mul_left _ hb
    linarith only [bal,mul_le_mul_of_nonneg_right (le_max_left h (-D)) ha,
      mul_le_mul_of_nonneg_right (le_max_right h (-D)) hg,
      mul_le_mul_of_nonneg_left sm (le_trans hh.le (le_max_left h (-D)))]
  rename_i q
  have t : a≤g := le_of_not_ge (mt cond.mpr q)
  rcases le_total (h-D) 0 with k|k
  · apply le_max_of_le_left
    exact le_of_mul_le_mul_left (by linarith only [bal,mul_le_mul_of_nonneg_left t hh.le,
      mul_nonpos_of_nonpos_of_nonneg k hg]) hb
  apply le_max_of_le_right
  rw [Int.le_ediv_iff_mul_le hb]
  linarith only [bal,mul_le_mul_of_nonneg_left t hh.le,mul_le_mul_of_nonneg_left ok.2 k]

theorem branch_ok {t T h A C d D E B a g r l μ ν : ℤ} {big : Bool}
    (hh : 0<h) (sm : a+g≤B-2) (ha : 2≤a) (hg : 1≤g)
    (par : (g+l*E-h*ν)%(2*h)=0) (pe : (E+h+A+C)%2=0)
    (bal : h*a=B*E+D*g) (cond : big=true ↔ g≤a)
    (sz : 0≤A+C) (width : |E|≤2*t+1-h)
    (p : limitPair t T h A C d D E B a g)
    (test : branch t T h A C d D r l μ ν B big) :
    leaf t r l μ ν E B g := by
  let W := 2*t+1-h
  let K := max 0 (if big then A+1 else d-1)
  let L := max 0 (if big then C+1 else D-1)
  let G := A+C-W+(if big then d-A else 2)
  let F := W+(if big then D-C else 2)
  let u := slope (1,B-3) big h W B T D A K G
  let z := slope u big h W B T D C L F
  let lo := max (-W) (min 0 ((-D*z.2)/B))
  let cap := if big then max h (-D) else max 0 ((h-D)*z.2/B)
  let hi := min (min W cap)
    (min (A+(B*(W+K)-4*T-min ((K-G)*z.1) ((K-G)*z.2))/B)
         (C+(B*(W+L)-4*T-min ((L-F)*z.1) ((L-F)*z.2))/B))
  let e := lo+(lo+h+A+C)%2
  have hb : 0<B := by omega
  have ha' : 0≤a := by omega
  have hg' : 0≤g := by omega
  have m : a+g≤B := by omega
  have xu : cutE E A C≤A := max_le (by omega) (min_le_left _ _)
  have yu : cutE E C A≤C := max_le (by omega) (min_le_left _ _)
  have s : inside g (1,B-3) := ⟨hg,by change g≤B-3;omega⟩
  have a₁ := tilt ha' hg' cond _ xu p.1
  have a₂ := tilt ha' hg' cond _ yu p.2
  obtain ⟨i,f⟩ := slope_sound s hh hb m (le_max_left _ _) cond bal xu a₁
  obtain ⟨j,q⟩ := slope_sound i hh hb m (le_max_left _ _) cond bal yu a₂
  change inside g u at i
  change inside g z at j
  obtain ⟨l₀,h₀⟩ := Eband j hb hg' ha' m cond hh bal width
  change lo≤E at l₀
  have up : E≤hi := le_min h₀ (le_min (cap_from_window j hb f) (cap_from_window j hb q))
  have low : e≤E := by unfold e;omega
  have dv : (E-e)%2=0 := by unfold e;omega
  let use := fun y => (!big || endscan t T h A C d D r l μ ν B y 1) &&
      endscan t T h A C d D r l μ ν B y (-1)
  change (decide (u.2<u.1) || (decide (z.2<z.1) ||
    (decide (hi<e) || each 0 ((hi-e)/2) (fun k => use (e+2*k))))) = true at test
  have g₀ := no_void j (no_void i test)
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge (low.trans up),false_or] at g₀
  have er := at_step (by decide : (0:ℤ)<2) low up dv (f:=use) g₀
  obtain ⟨ok,ok'⟩ := Bool.and_eq_true_iff.mp er
  rcases le_total 0 (a-2*g) with pos|neg
  · have y := cond.mpr (by omega)
    rw [y] at ok
    exact final_step hh sm ha hg par bal (show |a-2*g|=1*(a-2*g) by rw [abs_of_nonneg pos,one_mul]) p ok
  exact final_step hh sm ha hg par bal (show |a-2*g|= -1*(a-2*g) by rw [abs_of_nonpos neg,neg_one_mul]) p ok'

theorem get_direction {T t h d D A C B : ℤ} (ok : completeAt t T h)
    (pb : 0<B) (pt : 0<T) (mx : h≤2*t+1)
    (asy : d-D=A-C) (v2 : |A-C|≤13) (S : 0≤A+C) (m2 : min A C≤(2*t+1)/4+5)
    (z : 0≤ square (2*t+1) T h 0) (k : 0≤ square (2*t+1) T h |A-C|)
    (vol : 2*B=h*(2*(2*t+1)-h-(A+C))-d*D)
    (height : 4*T≤B*(2*t+1-h+min A C+2)) :
    ∃ b : ℤ, B≤b ∧ direction t T h b A C := by
  let v := |A-C|
  let m := min A C
  have eq : 2*m+v=A+C := by unfold m v;rw [abs_eq_max_neg];omega
  have l : -(v/2)≤ m := by omega
  have j : ¬(2*t+1<h ∨ square (2*t+1) T h 0<0) := by omega
  simp only [completeAt,Bool.or_eq_true,decide_eq_true_eq,j,false_or] at ok
  have u := at_each ok (abs_nonneg _) v2
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge k,false_or] at u
  have r := at_each u l m2
  let b := (4*h*(2*(2*t+1)-h-(2*m+v))+v^2)/8
  have lb : B≤b := by
    have q : v^2=(d-D)^2 := by unfold v;rw [sq_abs,asy]
    have w : 8*B≤4*h*(2*(2*t+1)-h-(2*m+v))+v^2 := by
      rw [eq];linarith only [q,vol,sq_nonneg (d+D)]
    unfold b;omega
  have p : 0≤2*t+1-h+m+2 := (pos_of_mul_pos_right (lt_of_lt_of_le (by omega) height) pb.le).le
  have H := height.trans (mul_le_mul_of_nonneg_right lb p)
  simp only [layer,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at r
  rcases r with z|⟨a,c⟩
  · exact False.elim ((not_lt_of_ge H) z)
  refine ⟨b,lb,?_⟩
  change direction t T h b m (m+v) = true at a
  rcases le_or_gt A C with f|f
  · rwa [show m=A by unfold m;omega,show A+v=C by unfold v;rw [abs_eq_max_neg];omega] at a
  rcases c with e|c
  · rw [abs_eq_zero] at e;omega
  change direction t T h b (m+v) m = true at c
  rwa [show m=C by unfold m;omega,show C+v=A by unfold v;rw [abs_eq_max_neg];omega] at c

theorem choose_direction {T t h b A C d : ℤ} (ok : direction t T h b A C)
    (l : -C≤d) (u : d≤A) (par : (h-d)%2=0) :
    (12≤2*t+1-h ∧ gate t T h b A C ∧ ¬tight t h A C) ∨ diagonal t T h A C d := by
  simp only [direction,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not] at ok
  rcases ok with ⟨⟨p,q⟩,z⟩|k
  · exact Or.inl ⟨p,q,z⟩
  let x := -C+(h+C)%2
  exact Or.inr (at_step (s:=x) (by decide : (0:ℤ)<2) (by unfold x;omega) u
    (by unfold x;omega) (f:=diagonal t T h A C) k)

theorem obtain_leaf {t T a b c r l e f μ ν A C : ℤ}
    (test : diagonal t T (r+l) A C (r-l))
    (ha : 0<a) (ab : a<b) (bc : b< c)
    (basis : aligned a b c r l e f μ ν)
    (hr : 0≤ r) (hl : 0≤l) (hh : 0< r+l)
    (ea : A=2*t+1-l-μ) (ec : C=2*t+1-r-ν) (S : 0≤A+C)
    (size : T≤(t-1)*(b+c))
    (width : |e+f|≤2*t+1-(r+l)) (dif : |μ-ν|≤2*t+1-(r+l))
    (height : 4*T≤(b+c)*(2*t+1-(r+l)+min A C+2))
    (ang : angles (2*t+1) (2*T-|a+b-c|) a b c r l e f μ ν) :
    leaf t r l μ ν (e+f) (b+c) (c-b) := by
  obtain ⟨ia,ib,ig,ep,fp⟩ := weight_id basis
  have bal : (r+l)*(2*a)=(b+c)*(e+f)+(μ-ν)*(c-b) := by rw [ia,ib,ig];ring
  have par : (c-b+l*(e+f)-(r+l)*ν)%(2*(r+l))=0 := by
    rw [ig,show r*f-l*e+l*(e+f)-(r+l)*ν=(r+l)*(f-ν) by ring]
    have k := Int.dvd_of_emod_eq_zero (show (f-ν)%2=0 by omega)
    rw [mul_comm 2]
    exact Int.emod_eq_zero_of_dvd (mul_dvd_mul_left _ k)
  have pe : (e+f+(r+l)+A+C)%2=0 := by omega
  have p : limitPair t T (r+l) A C (r-l) (μ-ν) (e+f) (b+c) (2*a) (c-b) := by
    have k : |2*a-2*(c-b)|=2*|a+b-c| := by
      rw [show 2*a-2*(c-b)=2*(a+b-c) by ring,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    dsimp only [limitPair]
    rw [ea,ec,k]
    obtain ⟨q,z⟩ := ang
    constructor
    · linarith only [q]
    linarith only [z]
  dsimp only [diagonal] at test
  rw [show r-l+C-A=μ-ν by omega, show (r+l+(r-l))/2=r by omega, show r+l-r=l by omega,
    show 2*t+1-l-A=μ by omega,show 2*t+1-r-C=ν by omega,← ib] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at test
  rcases test with z|⟨u,v⟩
  · have d : |r-l|≤ r+l := by rw [abs_le];omega
    omega
  rcases le_or_gt (c-b) (2*a) with x|x
  · exact branch_ok hh (by omega) (by omega) (by omega) par pe bal (by simp [x]) S width p u
  exact branch_ok hh (by omega) (by omega) (by omega) par pe bal (by simp [x.not_ge]) S width p v

theorem bridge {n : ℕ} {a b c r l e f μ ν : ℤ}
    (lo : 12≤n) (hi : n≤39) (ok : safeAt n) (rem : remaining n a b c)
    (ha : 0<a) (ab : a<b) (bc : b< c)
    (sz : (target n:ℤ)+1≤n*c) (basis : aligned a b c r l e f μ ν)
    (hr : 0≤ r) (hl : 0≤l) (mx : r+l≤2*(n:ℤ)+3)
    (u : r+μ≤2*(n:ℤ)+3) (v : l+ν≤2*(n:ℤ)+3)
    (eh : |e+f|≤2*(n:ℤ)+3-(r+l)) (dh : |μ-ν|≤2*(n:ℤ)+3-(r+l))
    (ang : angles (2*n+3) (2*((target n:ℤ)+1)-|a+b-c|) a b c r l e f μ ν)
    (av : let R := 2*(n:ℤ)+3
          2*(2*((target n:ℤ)+1)-|a+b-c|)≤(b+c)*(R-(r+l)+min (R-l-μ) (R-r-ν)))
    (pair : penalized (2*n+3) (2*((target n:ℤ)+1)-|a+b-c|) a b c r l e f μ ν) :
    False := by
  let t := (n:ℤ)+1
  let T := (target n:ℤ)+1
  let N := 2*(n:ℤ)+3
  let A := N-l-μ
  let C := N-r-ν
  let h := r+l
  let W := N-h
  have eq : N=2*t+1 := by unfold N t;ring
  have S : 0≤A+C := by unfold A C N;omega
  have asy : (r-l)-(μ-ν)=A-C := by unfold A C;ring
  have H : 4*T≤(b+c)*(W+min A C+2) := by
    change 2*(2*T-|a+b-c|)≤(b+c)*(W+min A C) at av
    have k : |a+b-c|≤b+c := by rw [abs_le];omega
    linarith only [k,av]
  obtain ⟨lb,ub,m2,z,dl,sv⟩ := strip (n:=n) lo (by omega) ha ab bc basis hr hl mx H
  rw [asy] at dl sv
  obtain ⟨ia,ib,ig,_⟩ := weight_id basis
  have vol : 2*(b+c)=h*(2*N-h-(A+C))-(r-l)*(μ-ν) := by unfold h A C; rw [ib];ring
  have choose : ∃ b' : ℤ, b+c≤b' ∧ direction t T h b' A C := by
    apply get_direction (ok h lb ub) (show 0<b+c by omega) (by omega) (by omega) asy dl S <;> rw [←eq]
    · exact m2
    · exact z
    · exact sv
    · exact vol
    · exact H
  obtain ⟨B,bb,cert⟩ := choose
  have bal : h*(2*a)=(b+c)*(e+f)+(μ-ν)*(c-b) := by unfold h;rw [ia,ib,ig];ring
  have s : T≤(t-1)*(b+c) := by
    rw [show t-1=(n:ℤ) by unfold t;ring]
    exact sz.trans (mul_le_mul_of_nonneg_left (by omega) (by omega))
  have gap : μ-ν≤C := by unfold C N;omega
  have low : -6≤A ∧ -6≤C := by rw [abs_le] at dl;omega
  rcases choose_direction (d:=r-l) cert (by unfold C N;omega) (by unfold A N;omega)
      (by unfold h;omega) with ⟨w,cert',bad⟩|diag
  case inr =>
    apply exclusion lo hi rem basis (by omega)
    have z' := obtain_leaf diag ha ab bc basis hr hl (by omega)
      (by unfold A;rw [eq]) (by unfold C;rw [eq]) S s
    apply z' <;> rw [←eq]
    · exact eh
    · exact dh
    · exact H
    · exact ang
  have charge : 2*|a+b-c|≤2*a+2*(c-b) := by rw [abs_eq_max_neg];omega
  obtain ⟨q,p⟩ := pair
  have res := gate_result (B:=b+c) (a:=2*a) (g:=c-b) (E:=e+f) cert'
    (by omega) (by omega) (by omega) (by omega) bb gap lb w low.1 low.2 bal s (by omega)
  have cond : tight t h A C ∧ |e+f|≤4 ∧ c-b≤4*h := by
    apply res <;> rw [←eq]
    · rw [show e+f-A=e+f-N+l+μ by unfold A;ring]
      unfold A C h T N
      linarith only [q,charge]
    · rw [show e+f-C=e+f-N+r+ν by unfold C;ring]
      unfold h T N
      linarith only [p,charge]
    · change 2*(2*T-|a+b-c|)≤(b+c)*(N-h+min A C) at av
      linarith only [av,charge]
  exact bad cond.1

theorem upper12 {n : ℕ} (lo : 12≤n) (hi : n≤39)
    (ok : safeAt n) : ¬∃ x y z, remaining n x y z := by
  rintro ⟨a,b,c,rem⟩
  have rem₀ := rem
  obtain ⟨ha,ab,bc,_,sz,_,_,geom,_⟩ := rem
  obtain ⟨u,v,g,hu,hv⟩ := orient geom
  rw [Nat.cast_add,Nat.cast_one] at g sz
  have h := coords g
  have ang := projection ha.le ab.le bc.le g
  have z := average ha.le ab.le bc.le g
  have s := pair_cap ha.le ab.le bc.le g
  obtain ⟨p,q,_,_,fit⟩ := g.2
  have iu := distance_bound fit.1.1 fit.1.2.1 (sub_sub_cancel _ _)
  have iv := distance_bound fit.1.1 fit.1.2.2 (sub_sub_cancel _ _)
  have iw := distance_bound (e:=u-v) fit.1.2.2 fit.1.2.1
    (by ext <;> simp only [Prod.fst_sub,Prod.snd_sub,doubled,Int.cast_sub] <;> ring)
  unfold taxicab at iu iv iw
  simp only [Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at iu iv iw
  apply bridge lo hi ok rem₀ ha ab bc sz h hu (by omega) (by omega)
    (by unfold diff;omega) (by unfold diff;omega)
    (by unfold rightEdge leftEdge; rw [abs_le];omega)
    (by unfold diff;rw [abs_le];omega) ang _ s
  simpa only [sub_neg_eq_add,←sub_eq_add_neg] using z

theorem byBand {q : Bool} {f : ℤ → Bool}
    (a : (q || each 0 1 f) = true) (b : (q || each 2 3 f) = true)
    (c : (q || each 4 5 f) = true) (d : (q || each 6 7 f) = true)
    (e : (q || each 8 9 f) = true) (g : (q || each 10 11 f) = true)
    (h : (q || each 12 13 f) = true) : (q || each 0 13 f) = true := by
  cases q
  · simp only [Bool.false_or,each,List.all_eq_true,List.mem_range] at *
    intro i hi
    have hi' : i<14 := hi
    interval_cases i
    · exact a 0 (by decide)
    · exact a 1 (by decide)
    · exact b 0 (by decide)
    · exact b 1 (by decide)
    · exact c 0 (by decide)
    · exact c 1 (by decide)
    · exact d 0 (by decide)
    · exact d 1 (by decide)
    · exact e 0 (by decide)
    · exact e 1 (by decide)
    · exact g 0 (by decide)
    · exact g 1 (by decide)
    · exact h 0 (by decide)
    · exact h 1 (by decide)
  · rfl

theorem splitAt {n : ℕ} {T t : ℤ} (p : (n:ℤ)+1=t) (q : (target n:ℤ)+1=T)
    (test : (List.range 65).all fun i => completeAt t T (7+i)) : safeAt n := by
  intro h l u
  rw [p,q]
  have v := List.all_eq_true.mp test (h-7).toNat (List.mem_range.mpr (by omega))
  rwa [show 7+((h-7).toNat:ℤ)=h by omega] at v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe12 : safeAt 12 := by
  apply splitAt (t:=13) (T:=843) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe13 : safeAt 13 := by
  apply splitAt (t:=14) (T:=1047) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe14 : safeAt 14 := by
  apply splitAt (t:=15) (T:=1273) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe15 : safeAt 15 := by
  apply splitAt (t:=16) (T:=1561) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe16 : safeAt 16 := by
  apply splitAt (t:=17) (T:=1884) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe17 : safeAt 17 := by
  apply splitAt (t:=18) (T:=2237) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe18 : safeAt 18 := by
  apply splitAt (t:=19) (T:=2620) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe19 : safeAt 19 := by
  apply splitAt (t:=20) (T:=3041) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe20 : safeAt 20 := by
  apply splitAt (t:=21) (T:=3545) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe21 : safeAt 21 := by
  apply splitAt (t:=22) (T:=4087) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe22 : safeAt 22 := by
  apply splitAt (t:=23) (T:=4667) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe23 : safeAt 23 := by
  apply splitAt (t:=24) (T:=5285) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe24 : safeAt 24 := by
  apply splitAt (t:=25) (T:=5970) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe25 : safeAt 25 := by
  apply splitAt (t:=26) (T:=6741) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe26 : safeAt 26 := by
  apply splitAt (t:=27) (T:=7558) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe27 : safeAt 27 := by
  apply splitAt (t:=28) (T:=8421) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe28 : safeAt 28 := by
  apply splitAt (t:=29) (T:=9330) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe29 : safeAt 29 := by
  apply splitAt (t:=30) (T:=10343) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe30 : safeAt 30 := by
  apply splitAt (t:=31) (T:=11437) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe31 : safeAt 31 := by
  apply splitAt (t:=32) (T:=12585) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe32 : safeAt 32 := by
  apply splitAt (t:=33) (T:=13787) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe33 : safeAt 33 := by
  apply splitAt (t:=34) (T:=15043) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe34 : safeAt 34 := by
  apply splitAt (t:=35) (T:=16448) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe35 : safeAt 35 := by
  apply splitAt (t:=36) (T:=17921) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe36 : safeAt 36 := by
  apply splitAt (t:=37) (T:=19456) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe37 : safeAt 37 := by
  apply splitAt (t:=38) (T:=21053) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe38 : safeAt 38 := by
  apply splitAt (t:=39) (T:=22735) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 99000000 in
def safe39 : safeAt 39 := by
  apply splitAt (t:=40) (T:=24573) (by decide) (by decide +kernel)
  apply parts <;> unfold completeAt <;> apply byBand <;> decide +kernel

theorem all_small {n : ℕ} (lo : 12≤n) (hi : n≤39) : safeAt n := by
  interval_cases n
  · exact safe12
  · exact safe13
  · exact safe14
  · exact safe15
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe22
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe31
  · exact safe32
  · exact safe33
  · exact safe34
  · exact safe35
  · exact safe36
  · exact safe37
  · exact safe38
  · exact safe39

end OMA.S_oeis_a383579.PairGrid.Orient

open OMA.S_oeis_a383579.PairGrid.Orient in
theorem OMA.solution : type_of% @OMA.S_oeis_a383579.main := by
  exact gap40.mpr fun _ l u => upper12 l u (all_small l u)
