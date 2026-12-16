import OMAStatements.S_oeis_a093328

namespace A093328

lemma square_ne_two_mod_three (b : ℤ) : b ^ 2 % 3 ≠ 2 := by
  rw [pow_two, Int.mul_emod b b]
  have h₀ := Int.emod_nonneg b (show (3 : ℤ) ≠ 0 by decide)
  have h₁ := Int.emod_lt_of_pos b (show (0 : ℤ) < 3 by decide)
  interval_cases b % 3 <;> decide

lemma latticeRep (x y : ℤ) (hy : 0 < y) (hmod : y % 3 = 2)
    (hdiv : y ∣ 3 + 2*x^2) : ∃ a b : ℤ, 3*a^2+2*b^2=y ∧ y ∣ b-a*x := by
  classical
  let norm (a b : ℤ) := 3*a^2+2*b^2
  let P (s : ℤ) := ∃ a b c d : ℤ, s = norm a b ∧ y ∣ b-a*x ∧ y ∣ d-c*x ∧ a*d-b*c=y
  have hbound : ∃ low : ℤ, ∀ z : ℤ, P z → low ≤ z := by
    refine ⟨0, ?_⟩
    rintro z ⟨a,b,c,d,rfl,_,_,_⟩
    dsimp [norm]
    positivity
  have hbase : ∃ s : ℤ, P s := by
    refine ⟨norm 1 x, 1,x,0,y,rfl, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨A, ⟨a,b,c,d,hA,h₁,h₂,hdet⟩, hmin⟩ :=
    Int.exists_least_of_bdd (P := P) hbound hbase
  have hApos : 0 < A := by
    rw [hA]; dsimp [norm]
    by_cases ha : a=0
    · subst a
      have hb : b ≠ 0 := by rintro rfl; simp at hdet; omega
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  let B := 3*a*c+2*b*d
  let k := (2*B+A)/(2*A)
  let u := c-k*a
  let v := d-k*b
  let T := 3*a*u+2*b*v
  let C := norm u v
  have hT : T = B-k*A := by dsimp [T,B,u,v]; rw [hA]; dsimp [norm]; ring
  have hrem : (2*B+A) % (2*A) = 2*T+A := by
    have h := Int.emod_add_mul_ediv (2*B+A) (2*A)
    change _ + (2*A)*k = _ at h
    rw [hT]; linarith
  have hnon := Int.emod_nonneg (2*B+A) (show 2*A ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos (2*B+A) (show 0 < 2*A by omega)
  rw [hrem] at hnon hlt
  have huv : y ∣ v-u*x := by
    have h := dvd_sub h₂ (dvd_mul_of_dvd_right h₁ k)
    rw [show v-u*x = (d-c*x)-k*(b-a*x) by dsimp [u,v]; ring]
    exact h
  have hdet' : a*v-b*u=y := by
    dsimp [v,u]; linear_combination hdet
  have hAC : A ≤ C := by
    apply hmin C
    refine ⟨u,v,-a,-b,rfl,huv, ?_, ?_⟩
    · rw [show -b- -a*x = -(b-a*x) by ring]
      exact dvd_neg.mpr h₁
    · linear_combination hdet'
  have hgram : A*C-T^2=6*y^2 := by
    calc
      A*C-T^2 = 6*(a*v-b*u)^2 := by rw [hA]; dsimp [C,T,norm]; ring
      _ = _ := by rw [hdet']
  have hsmall : A < 3*y := by
    by_contra! h
    have hsq := mul_nonneg (show 0 ≤ A + 2*T by omega) (show 0 ≤ A - 2*T by omega)
    have hc := mul_nonneg hApos.le (show 0 ≤ C - A by omega)
    have hf := mul_nonneg (show 0 ≤ A-3*y by omega) (show 0 ≤ A+3*y by omega)
    nlinarith [sq_pos_of_pos hy]
  have hmult : y ∣ A := by
    obtain ⟨w,hw⟩ := hdiv
    obtain ⟨s,hs⟩ := h₁
    have hb : b = a*x+y*s := by omega
    refine ⟨w*a^2 + 4*a*x*s + 2*y*s^2, ?_⟩
    rw [hA,hb]; dsimp [norm]
    linear_combination a^2 * hw
  obtain ⟨m,hm⟩ := hmult
  have hmpos : 0 < m := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy.le h]
  have hmless : m < 3 := by
    by_contra! h
    nlinarith [mul_nonneg hy.le (show 0 ≤ m-3 by omega)]
  have hone : m = 1 ∨ m = 2 := by omega
  rcases hone with rfl | rfl
  · exact ⟨a,b,by simpa [norm] using hA.symm.trans hm,h₁⟩
  · have h2 : 3*a^2+2*b^2 = 2*y := by simpa [norm,mul_comm] using hA.symm.trans hm
    have haeven : Even a := by
      by_contra ha
      obtain ⟨j,hj⟩ := Int.not_even_iff_odd.mp ha
      rw [hj] at h2
      ring_nf at h2
      omega
    obtain ⟨j,hj⟩ := haeven
    rw [hj] at h2
    have heq : y = b^2 + 3*(2*j^2) := by nlinarith
    have hsame : y % 3 = b^2 % 3 := by rw [heq]; omega
    exact False.elim (square_ne_two_mod_three b (hsame.symm.trans hmod))


def powPair (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a,b)
  | j+1 => let (A,B) := powPair a b j
           ((3*a^2-2*b^2)*A-4*a*b*B, 6*a*b*A+(3*a^2-2*b^2)*B)

lemma a_dvd (a b : ℤ) (j : ℕ) : a ∣ (powPair a b j).1 := by
  induction j with
  | zero => exact dvd_refl _
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(3*a^2-2*b^2)*u-4*b*(powPair a b j).2, ?_⟩
    change (3*a^2-2*b^2)*(powPair a b j).1-4*a*b*(powPair a b j).2 = _
    rw [hu]
    ring

lemma pow_norm {a b y : ℤ} (hn : 3*a^2+2*b^2=y) (j : ℕ) :
    3*((powPair a b j).1)^2+2*((powPair a b j).2)^2=y^(2*j+1) := by
  induction j with
  | zero => simpa [powPair] using hn
  | succ j ih =>
    let A := (powPair a b j).1
    let B := (powPair a b j).2
    change 3*((3*a^2-2*b^2)*A-4*a*b*B)^2 + 2*(6*a*b*A+(3*a^2-2*b^2)*B)^2 = _
    calc
      _ = (3*a^2+2*b^2)^2*(3*A^2+2*B^2) := by ring
      _ = y^2*y^(2*j+1) := by rw [hn, show 3*A^2+2*B^2=y^(2*j+1) from ih]
      _ = _ := by rw [← pow_add]; congr 1; omega

lemma pow_cong {a b y : ℤ} (hn : 3*a^2+2*b^2=y) (j : ℕ) :
    (y ∣ (powPair a b j).1-(12*a^2)^j*a) ∧
    (y ∣ (powPair a b j).2-(12*a^2)^j*b) := by
  induction j with
  | zero => simp [powPair]
  | succ j ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    let A := (powPair a b j).1
    let B := (powPair a b j).2
    change A-(12*a^2)^j*a=y*u at hu
    change B-(12*a^2)^j*b=y*v at hv
    constructor
    · refine ⟨(3*a^2-2*b^2)*u-4*a*b*v-3*a*(12*a^2)^j,?_⟩
      change (3*a^2-2*b^2)*A-4*a*b*B-(12*a^2)^(j+1)*a = _
      rw [pow_succ]
      linear_combination (3*a^2-2*b^2)*hu - (4*a*b)*hv - 3*a*(12*a^2)^j*hn
    · refine ⟨6*a*b*u+(3*a^2-2*b^2)*v-b*(12*a^2)^j,?_⟩
      change 6*a*b*A+(3*a^2-2*b^2)*B-(12*a^2)^(j+1)*b = _
      rw [pow_succ]
      linear_combination 6*a*b*hu + (3*a^2-2*b^2)*hv - b*(12*a^2)^j*hn

lemma extract {x y a b : ℤ} {m : ℕ}
    (hy : 1 < y) (hy3 : y % 3 = 2) (hodd : Odd y)
    (he : 3 + 2*x^2 = y^(2*m+1)) (hn : 3*a^2+2*b^2=y) (hd : y ∣ b-a*x) :
    ((powPair a b m).1 = 1 ∨ (powPair a b m).1 = -1) ∧ (a = 1 ∨ a = -1) := by
  let A := (powPair a b m).1
  let B := (powPair a b m).2
  let D := 12*a^2
  let Y := y^(2*m+1)
  have hp : 3*A^2+2*B^2=Y := pow_norm hn m
  have hxY : 3+2*x^2=Y := he
  have hypos : 0 < Y := pow_pos (by omega : 0<y) _
  have he' : 3+2*x^2=y^(2*m)*y := by simpa only [pow_succ] using he
  obtain ⟨c,hc⟩ := hd
  have hb : b=a*x+y*c := by linear_combination hc
  have ha : IsCoprime a y := by
    refine ⟨a*y^(2*m)+4*c*x, 2*c^2, ?_⟩
    apply mul_left_cancel₀ (show y≠0 by omega)
    rw [hb] at hn
    linear_combination hn - a^2*he'
  have h2 : IsCoprime (2:ℤ) y := by
    obtain ⟨t,ht⟩ := hodd
    exact ⟨-t,1,by omega⟩
  have h3 : IsCoprime (3:ℤ) y := ⟨y/3+1,-1,by omega⟩
  have hx : IsCoprime x y := by
    obtain ⟨s,t,hh⟩ := h3
    exact ⟨-2*s*x,t+s*y^(2*m),by linear_combination hh - s*he'⟩
  have h12 : IsCoprime (12:ℤ) y := (h2.mul_left h2).mul_left h3
  have hD : IsCoprime D y := h12.mul_left ha.pow_left
  have hbase : IsCoprime ((D^m)*(2*a*x)) y :=
    hD.pow_left.mul_left ((h2.mul_left ha).mul_left hx)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := pow_cong hn m
  change A-D^m*a=y*u at hu
  change B-D^m*b=y*v at hv
  have hplus : IsCoprime (B+A*x) y := by
    obtain ⟨s,t,hh⟩ := hbase
    refine ⟨s,t-s*(v+u*x+D^m*c),?_⟩
    linear_combination hh + s*hv + s*x*hu + s*D^m*hc
  have hcan : IsCoprime Y (2*(B+A*x)) := (h2.mul_left hplus).symm.pow_left
  have hdif : Y ∣ (B-A*x)*(2*(B+A*x)) :=
    ⟨1-A^2,by linear_combination hp - A^2*hxY⟩
  obtain ⟨t,ht⟩ := hcan.dvd_of_dvd_mul_right hdif
  have hid : (3*A+2*x*B)^2+6*(B-A*x)^2=Y^2 := calc
    _ = (3+2*x^2)*(3*A^2+2*B^2) := by ring
    _ = _ := by rw [hp,hxY];ring
  have ht0 : t=0 := by
    by_contra ht0
    have h1 : 1 ≤ t^2 := by have := sq_pos_of_ne_zero ht0; omega
    have hprod := mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)
    rw [ht] at hid
    nlinarith only [hprod, hid, sq_nonneg (3*A+2*x*B), sq_pos_of_pos hypos]
  have hbax : B=A*x := by rw [ht0,mul_zero] at ht; omega
  rw [hbax] at hp
  have hA : A^2=1 := by
    apply mul_left_cancel₀ (show Y ≠ 0 by omega)
    linear_combination hp - A^2*hxY
  have hor : A=1 ∨ A= -1 := by
    have h : (A-1)*(A+1)=0 := by linear_combination hA
    rcases mul_eq_zero.mp h with h|h <;> omega
  have hunit : IsUnit A := Int.isUnit_iff.mpr hor
  exact ⟨hor, Int.isUnit_iff.mp (isUnit_of_dvd_unit (a_dvd a b m) hunit)⟩


def seq (b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, b)
  | m+1 =>
    let v := seq b m
    ((3 - 2*b^2)*v.1 - 4*b*v.2, 6*b*v.1 + (3 - 2*b^2)*v.2)

abbrev R := Zsqrtd (-6)
def u (b : ℤ) : R := ⟨3-2*b^2, 2*b⟩
def lin (b : ℤ) (v : R) : ℤ := v.re - 2*b*v.im

lemma lin_add (b : ℤ) (v w : R) : lin b (v+w) = lin b v+lin b w := by
  simp [lin]; ring
lemma lin_scale (b c : ℤ) (v : R) : lin b ((c:R)*v) = c * lin b v := by
  simp [lin]; ring
lemma lin_nat (b : ℤ) (c : ℕ) (v : R) : lin b ((c:R)*v) = c * lin b v := by
  simp [lin]; ring
lemma lin_three (b : ℤ) (v : R) : lin b (3*v) = 3 * lin b v := by
  exact lin_scale b 3 v
lemma lin_one (b : ℤ) : lin b 1 = 1 := by simp [lin]

lemma seq_eq (b : ℤ) (m : ℕ) : seq b m =
    (lin b ((u b)^m), 3*((u b)^m).im + b*((u b)^m).re) := by
  induction m with
  | zero => simp [seq, lin]
  | succ m ih =>
    rw [seq, ih, pow_succ (u b) m]; apply Prod.ext <;> simp only [lin, Zsqrtd.re_mul, Zsqrtd.im_mul, u] <;> ring

lemma mod_eight (b : ℤ) (m : ℕ) : ((seq b m).1 : ZMod 8) ≠ -1 := by
  induction m using Nat.twoStepInduction with
  | zero => change (1 : ZMod 8) ≠ -1; decide
  | one =>
    simp only [seq]; push_cast
    exact (by decide : ∀ x : ZMod 8, (3-2*x^2)*1-4*x*x ≠ -1) _
  | more m h h' =>
    have hs : ((seq b (m+2)).1 : ZMod 8) = ((seq b m).1 : ZMod 8) := by
      simp only [seq]; push_cast
      exact (by decide : ∀ x a c : ZMod 8,
        (3-2*x^2)*((3-2*x^2)*a-4*x*c)-4*x*(6*x*a+(3-2*x^2)*c)=a) _ _ _
    rw [hs]; exact h

lemma mod_three (b : ℤ) (hb : (b : ZMod 3) ≠ 0) (m : ℕ) :
    ((seq b m).1 : ZMod 3) = 1 - (m:ZMod 3) ∧ ((seq b m).2 : ZMod 3) = b := by
  induction m with
  | zero => simp [seq]
  | succ m ih =>
    simp only [seq]; push_cast; rw [ih.1, ih.2]
    exact (by decide : ∀ x t : ZMod 3, x≠0 →
       (3-2*x^2)*(1-t)-4*x*x=1-(t+1) ∧ 6*x*(1-t)+(3-2*x^2)*x=x) _ _ hb

lemma coarse (w : R) (k : ℕ) :
    ∃ v:R, (1 + 3*w)^k = 1 + 3*((k:R)*w+3*v) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + ((k:R)*w+3*v)*w, ?_⟩
    rw [pow_succ,hv]; push_cast; ring

lemma lift_nonzero (b : ℤ) (w : R) (hw : (lin b w : ZMod 3) ≠ 0)
    (k : ℕ) (hk : 0 < k) :
    ∃ (c : ℤ) (v : R), c ≠ 0 ∧ 3 ∣ c ∧
      (1+3*w)^k = 1 + (c:R)*v ∧ (lin b v : ZMod 3) ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 3 ∣ k
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨c,v,hc,⟨d,hd⟩,hv,hn⟩ := ih j (by omega) (by omega)
      subst c
      refine ⟨3*(3*d),v+3*((d:R)*v^2+(d:R)^2*v^3),by omega,⟨3*d,rfl⟩,?_,?_⟩
      · rw [Nat.mul_comm 3 j,pow_mul,hv]; push_cast; ring
      · rw [lin_add,lin_three]; push_cast; simpa only [show (3:ZMod 3)=0 by decide,zero_mul,add_zero] using hn
    · obtain ⟨v,hv⟩ := coarse w k
      refine ⟨3,(k:R)*w+3*v,by decide,dvd_rfl,hv,?_⟩
      rw [lin_add,lin_nat,lin_three]; push_cast
      have h' : (k:ZMod 3) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      simpa only [show (3:ZMod 3)=0 by decide,zero_mul,add_zero] using mul_ne_zero h' hw

lemma initial_lift (b : ℤ) (hb : b % 3 ≠ 0) :
    ∃ w:R, (u b)^3 = 1+3*w ∧ (lin b w : ZMod 3) ≠ 0 := by
  let h : ℤ := 3-2*b^2
  let r : ℤ := h^3 - 72*h*b^2
  let s : ℤ := 6*h^2*b-48*b^3
  have hcalc : (u b)^3 = (⟨r,s⟩ : R) := by
    ext <;> simp [pow_succ,u,r,s,h] <;> ring
  have hb3 : (b:ZMod 3) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hd => hb (Int.emod_eq_zero_of_dvd hd)
  have hb9 : 3*(b:ZMod 9) ≠ 0 := by
    have h' : ((3*b:ℤ):ZMod 9) ≠ 0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨j,hj⟩; omega
    push_cast at h'; exact h'
  have hr : (r-1)%3=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (r-1) 3).1
    dsimp [r,h]; push_cast
    exact (by decide : ∀ x:ZMod 3, x≠0 →
      (3-2*x^2)^3-72*(3-2*x^2)*x^2-1=0) _ hb3
  have hs : s%3=0 := by
    apply Int.emod_eq_zero_of_dvd
    exact ⟨2*h^2*b-16*b^3,by dsimp [s];ring⟩
  have hres : (r-1-2*b*s)%9=3 := by
    change (r-1-2*b*s)%9=(3:ℤ)%9
    apply (ZMod.intCast_eq_intCast_iff' _ 3 9).1
    dsimp [r,s,h]; push_cast
    exact (by decide : ∀ x:ZMod 9, 3*x≠0 →
      (3-2*x^2)^3-72*(3-2*x^2)*x^2-1 -
      2*x*(6*(3-2*x^2)^2*x-48*x^3)=3) _ hb9
  refine ⟨⟨(r-1)/3,s/3⟩,?_,?_⟩
  · rw [hcalc]; ext <;> simp <;> omega
  · have h1 : r-1 = 3*((r-1)/3) := by omega
    have h2 : s = 3*(s/3) := by omega
    have h3 : r-1-2*b*s = 3*((r-1)/3 - 2*b*(s/3)) := by
      linear_combination h1 - 2*b*h2
    change (((r-1)/3-2*b*(s/3):ℤ):ZMod 3) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    obtain ⟨d,hd⟩ := hd
    omega

lemma seq_obstruction (b : ℤ) (m : ℕ) (hb : b % 3 ≠ 0) (hm : 0 < m) :
    (seq b m).1 ≠ 1 ∧ (seq b m).1 ≠ -1 := by
  constructor
  · intro h1
    have hb' : (b:ZMod 3)≠0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => hb (Int.emod_eq_zero_of_dvd h)
    have hs := (mod_three b hb' m).1
    rw [h1] at hs
    have hm3 : (m:ZMod 3)=0 := by simpa using (show (1:ZMod 3)-(m:ZMod 3)=1 from hs.symm)
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hm3
    obtain ⟨w,hw,hn⟩ := initial_lift b hb
    obtain ⟨c,v,hc,_,hv,hnv⟩ := lift_nonzero b w hn k (by omega)
    rw [seq_eq,hk,pow_mul,hw,hv] at h1
    simp only [lin_add,lin_one,lin_scale] at h1
    have : lin b v = 0 := by rcases mul_eq_zero.mp (show c * lin b v = 0 by omega) with h|h <;> tauto
    exact hnv (by rw [this]; simp)
  · intro h
    apply mod_eight b m
    rw [h]; norm_num

lemma prep {x y e : ℕ} (he : 1 < e)
    (h : 3+2*x^2 = y^e) : y % 3 = 2 ∧ Odd y ∧ Odd e := by
  have h9 : 3+2*(x : ZMod 9)^2 = (y : ZMod 9)^e := by simpa using congrArg (fun z : ℕ => (z : ZMod 9)) h
  have h3 : 3+2*(x : ZMod 3)^2 = (y : ZMod 3)^e := by simpa using congrArg (fun z : ℕ => (z : ZMod 3)) h
  have nosq : ∀ a b : ZMod 9, 3+2*a^2 ≠ b^2 := by decide
  have hy0 : y % 3 ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ : ∃ t : ℕ, e=2+t := ⟨e-2, by omega⟩
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
    rw [hk, ht, pow_add] at h9
    have hzero : (((3*k : ℕ) : ZMod 9))^2 = 0 := by push_cast; ring_nf; rfl
    rw [hzero,zero_mul] at h9
    exact nosq x 0 (by simpa using h9)
  have hy1 : y % 3 ≠ 1 := by
    intro hz
    have hyZ : (y : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod y 3, hz]; rfl
    rw [hyZ,one_pow] at h3
    exact (show ∀ a : ZMod 3, 3+2*a^2 ≠ 1 by decide) _ h3
  have hy3 : y%3=2 := by omega
  have hyodd : Odd y := by
    by_contra hny
    have hye : Even y := Nat.not_odd_iff_even.mp hny
    obtain ⟨t, ht⟩ : ∃ t : ℕ, e=1+t := ⟨e-1, by omega⟩
    rw [ht, pow_add, pow_one] at h
    have hev := hye.mul_right (y^t)
    rw [← h] at hev
    obtain ⟨v,hv⟩ := hev
    omega
  refine ⟨hy3,hyodd,?_⟩
  by_contra hne
  obtain ⟨v,hv⟩ := Nat.not_odd_iff_even.mp hne
  rw [hv,pow_add,← sq] at h9
  exact nosq _ _ h9

lemma pair_eq_seq (b : ℤ) (m : ℕ) : powPair 1 b m = seq b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [powPair,seq,ih]
    simp

lemma noPowerFromObstruction
    (obs : ∀ (b : ℤ) (m : ℕ), b % 3 ≠ 0 → 0 < m →
      (seq b m).1 ≠ 1 ∧ (seq b m).1 ≠ -1)
    {x y e : ℕ} (hy : 1 < y) (he : 1 < e) (h : 3+2*x^2=y^e) : False := by
  obtain ⟨h3,ho,⟨m,hm⟩⟩ := prep he h
  have hE : e=2*m+1 := by omega
  have hym : (y : ℤ)%3=2 := by exact_mod_cast h3
  have hyi : 1 < (y : ℤ) := by exact_mod_cast hy
  have hxp : 3+2*(x : ℤ)^2=(y : ℤ)^(2*m+1) := by
    rw [← hE]
    exact_mod_cast h
  have hdv : (y : ℤ) ∣ 3+2*(x : ℤ)^2 := by rw [hxp, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨a₀,b₀,hn₀,hd₀⟩ := latticeRep x y (by omega) hym hdv
  have hex : ∃ a b : ℤ, 0 ≤ a ∧ 3*a^2+2*b^2=y ∧ (y : ℤ) ∣ b-a*x := by
    by_cases hA : 0 ≤ a₀
    · exact ⟨a₀,b₀,hA,hn₀,hd₀⟩
    · refine ⟨-a₀,-b₀,by omega,by nlinarith,?_⟩
      rw [show -b₀ - -a₀ * (x : ℤ) = -(b₀-a₀*x) by ring]
      exact dvd_neg.mpr hd₀
  obtain ⟨a,b,ha,hn,hd⟩ := hex
  obtain ⟨sign,unit⟩ := extract hyi hym (by exact_mod_cast ho) hxp hn hd
  have : a=1 := by omega
  subst a
  have hb : b % 3 ≠ 0 := by
    intro hb0
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hb0
    have : (y : ℤ)=3*(1+6*k^2) := by rw [hk] at hn; nlinarith
    omega
  rw [pair_eq_seq] at sign
  have hnonsign := obs b m hb (by omega)
  tauto
end A093328

theorem OMA.solution : type_of% @OMA.S_oeis_a093328.main := by
  intro n hp
  obtain ⟨y, e, hy, he, h⟩ := hp
  apply A093328.noPowerFromObstruction A093328.seq_obstruction hy he (x := n)
  simpa [OMA.S_oeis_a093328.a, Nat.add_comm] using h.symm
