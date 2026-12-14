import OMAStatements.S_arxiv_2511_07557

open Filter Set Polynomial MeasureTheory Metric
open scoped Topology Matrix NNReal ENNReal

namespace SturmianStudy
noncomputable section

def mass (u : ℤ →₀ ℝ) : ℝ := ∑' n : ℤ, (u n)^2
def defect (w : ℤ → ℝ) (e : ℝ) (u : ℤ →₀ ℝ) : ℝ :=
  ∑' n : ℤ, (u (n+1)+u (n-1)+(w n-e)*u n)^2
def approximateSpectrum (w : ℤ → ℝ) : Set ℝ :=
  {e | ∀ ε : ℝ, 0 < ε → ∃ u : ℤ →₀ ℝ, mass u = 1 ∧ defect w e u < ε^2}

def move (s : ℤ) (u : ℤ →₀ ℝ) : ℤ →₀ ℝ := Finsupp.equivMapDomain (Equiv.addRight s) u

theorem move_apply (s k : ℤ) (u : ℤ →₀ ℝ) : move s u (k+s) = u k := by
  change Finsupp.equivMapDomain (Equiv.addRight s) u ((Equiv.addRight s) k) = u k
  simp [Finsupp.equivMapDomain_apply]

theorem mass_move (s : ℤ) (u : ℤ →₀ ℝ) : mass (move s u) = mass u := by
  unfold mass
  rw [← (Equiv.addRight s).tsum_eq (fun n : ℤ => (move s u n)^2)]
  simp [move_apply]

theorem defect_move {w w' : ℤ → ℝ} (s : ℤ) (u : ℤ →₀ ℝ)
    (h : ∀ k ∈ u.support, w' (k+s) = w k) (e : ℝ) :
    defect w' e (move s u) = defect w e u := by
  unfold defect
  rw [← (Equiv.addRight s).tsum_eq (fun n : ℤ =>
    (move s u (n+1)+move s u (n-1)+(w' n-e)*move s u n)^2)]
  apply tsum_congr
  intro k
  change (move s u (k+s+1)+move s u (k+s-1)+(w' (k+s)-e)*move s u (k+s))^2 = _
  rw [show k+s+1 = k+1+s by omega, show k+s-1 = k-1+s by omega,
    move_apply, move_apply, move_apply]
  by_cases ha : k ∈ u.support
  · rw [h k ha]
  · simp [Finsupp.notMem_support_iff.mp ha]

theorem spectrum_mono_patterns {w w' : ℤ → ℝ}
    (h : ∀ F : Finset ℤ, ∃ s : ℤ, ∀ k ∈ F, w' (k+s) = w k) :
    approximateSpectrum w ⊆ approximateSpectrum w' := by
  intro e he ε hε
  obtain ⟨u,hm,hd⟩ := he ε hε
  obtain ⟨s,hs⟩ := h u.support
  exact ⟨move s u, (mass_move s u).trans hm, (defect_move s u hs e).symm ▸ hd⟩


def tent (M n : ℤ) : ℝ := (max 0 (M- |n|) : ℤ)

theorem tent_zero {M n : ℤ} (h : M ≤ |n|) : tent M n = 0 := by
  simp [tent,max_eq_left (sub_nonpos.mpr h)]

theorem tent_step (M n : ℤ) : |tent M (n+1)-tent M n| ≤ 1 := by
  have ha := abs_abs_sub_abs_le_abs_sub (n+1) n
  rw [add_sub_cancel_left, abs_one, abs_le] at ha
  have h : |max (0:ℤ) (M- |n+1|)-max 0 (M- |n|)| ≤ 1 := by
    rw [abs_le]
    simp only [max_def]
    split <;> split <;> omega
  unfold tent
  exact_mod_cast h

def cutMode (M : ℕ) (φ : ℤ → ℝ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc (-(M:ℤ)) M) (fun n => tent M n*φ n) (by
    intro n hn
    apply Finset.mem_Icc.mpr
    by_contra h
    have hz : (M:ℤ) ≤ |n| := by
      have h1 := le_abs_self n
      have h2 := neg_le_abs n
      omega
    exact hn (by rw [tent_zero hz,zero_mul]))

theorem cutMode_apply (M : ℕ) (φ : ℤ → ℝ) (n : ℤ) :
    cutMode M φ n = tent M n*φ n := rfl

def residual (w : ℤ → ℝ) (e : ℝ) (u : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  u (n+1)+u (n-1)+(w n-e)*u n

theorem cut_residual {w φ : ℤ → ℝ} {e : ℝ} {M : ℕ} {n : ℤ}
    (hrec : φ (n+1)+φ (n-1)+(w n-e)*φ n=0) :
    residual w e (cutMode M φ) n = (tent M (n+1)-tent M n)*φ (n+1) +
      (tent M (n-1)-tent M n)*φ (n-1) := by
  dsimp only [residual,cutMode_apply]
  linear_combination tent M n * hrec

theorem cut_off_window (M : ℕ) {n : ℤ} (h : n ∉ Finset.Icc (-(M:ℤ)) M) :
    tent M (n+1)=0 ∧ tent M n=0 ∧ tent M (n-1)=0 := by
  rw [Finset.mem_Icc] at h
  have h0 := le_abs_self n
  have h1 := neg_le_abs n
  have h2 := le_abs_self (n+1)
  have h3 := neg_le_abs (n+1)
  have h4 := le_abs_self (n-1)
  have h5 := neg_le_abs (n-1)
  exact ⟨tent_zero (by omega),tent_zero (by omega),tent_zero (by omega)⟩

theorem cut_point_bound {w φ : ℤ → ℝ} {e : ℝ} {M : ℕ} (hφ : ∀ n, |φ n| ≤ 1)
    (hrec : ∀ n ∈ Finset.Icc (-(M:ℤ)) M, φ (n+1)+φ (n-1)+(w n-e)*φ n=0)
    {n : ℤ} (hn : n ∈ Finset.Icc (-(M:ℤ)) M) :
    (residual w e (cutMode M φ) n)^2 ≤ 4 := by
  rw [cut_residual (hrec n hn)]
  have h1 := tent_step (M:ℤ) n
  have h2 := tent_step (M:ℤ) (n-1)
  rw [sub_add_cancel,abs_sub_comm] at h2
  have hp := mul_le_mul h1 (hφ (n+1)) (abs_nonneg _) zero_le_one
  have hq := mul_le_mul h2 (hφ (n-1)) (abs_nonneg _) zero_le_one
  have hh := abs_add_le ((tent M (n+1)-tent M n)*φ (n+1))
    ((tent M (n-1)-tent M n)*φ (n-1))
  simp only [abs_mul] at hh
  have ha : |(tent M (n+1)-tent M n)*φ (n+1)+(tent M (n-1)-tent M n)*φ (n-1)| ≤ 2 := by linarith
  have hs := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq, sq_abs] at hs
  linarith

theorem cut_mass {φ : ℤ → ℝ} (M : ℕ) (h : φ 0=1) : (M:ℝ)^2 ≤ mass (cutMode M φ) := by
  let u := cutMode M φ
  have hu : u 0 = M := by simp [u,cutMode_apply,tent,h]
  unfold mass
  change _ ≤ ∑' n, (u n)^2
  rw [tsum_eq_sum (s:=insert 0 u.support) (fun n hn => by
    have hnu : n ∉ u.support := fun hnu => hn (Finset.mem_insert_of_mem hnu)
    simp [Finsupp.notMem_support_iff.mp hnu])]
  rw [← hu]
  exact Finset.single_le_sum (f:=fun n => (u n)^2) (fun n hn => sq_nonneg _)
    (Finset.mem_insert_self _ _)

theorem cut_defect {w φ : ℤ → ℝ} {e : ℝ} (M : ℕ) (hφ : ∀ n, |φ n| ≤ 1)
    (hrec : ∀ n ∈ Finset.Icc (-(M:ℤ)) M, φ (n+1)+φ (n-1)+(w n-e)*φ n=0) :
    defect w e (cutMode M φ) ≤ 4*(2*(M:ℝ)+1) := by
  let I := Finset.Icc (-(M:ℤ)) M
  change (∑' n, (residual w e (cutMode M φ) n)^2) ≤ _
  rw [tsum_eq_sum (s:=I) (fun n hn => by
    obtain ⟨hp,h0,hm⟩ := cut_off_window M hn
    simp [residual,cutMode_apply,hp,h0,hm])]
  calc
    ∑ n ∈ I, (residual w e (cutMode M φ) n)^2 ≤ ∑ _n ∈ I, (4:ℝ) :=
      Finset.sum_le_sum (fun n hn => cut_point_bound hφ hrec hn)
    _ = 4*(2*(M:ℝ)+1) := by
      have hc : (I.card:ℤ) = (M:ℤ)+1-(-(M:ℤ)) := Int.card_Icc_of_le (-(M:ℤ)) (M:ℤ) (by omega)
      have hr : (I.card:ℝ) = (M:ℝ)+1-(-(M:ℝ)) := by exact_mod_cast hc
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [hr]
      ring

theorem mass_smul (c : ℝ) (u : ℤ →₀ ℝ) : mass (c • u) = c^2*mass u := by
  simp [mass,Finsupp.smul_apply,smul_eq_mul,mul_pow,tsum_mul_left]

theorem defect_smul (w : ℤ → ℝ) (e c : ℝ) (u : ℤ →₀ ℝ) :
    defect w e (c • u) = c^2*defect w e u := by
  unfold defect
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [Finsupp.smul_apply,smul_eq_mul]
  ring

theorem normalize_weyl {w : ℤ → ℝ} {e ε : ℝ} (u : ℤ →₀ ℝ) (hu : 0 < mass u)
    (hd : defect w e u < ε^2*mass u) :
    ∃ v : ℤ →₀ ℝ, mass v=1 ∧ defect w e v < ε^2 := by
  let c := (Real.sqrt (mass u))⁻¹
  have hm : c^2*mass u=1 := by
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt hu.le,inv_mul_cancel₀ hu.ne']
  have hc : 0 < c^2 := by dsimp [c]; positivity
  refine ⟨c • u,(mass_smul _ _).trans hm,?_⟩
  rw [defect_smul]
  have hlt := mul_lt_mul_of_pos_left hd hc
  calc
    _ < c^2*(ε^2*mass u) := hlt
    _ = ε^2 := by rw [mul_left_comm,hm,mul_one]

theorem bounded_mode_spectrum {w : ℤ → ℝ} {e : ℝ}
    (h : ∀ M : ℕ, ∃ φ : ℤ → ℝ, φ 0=1 ∧ (∀ n, |φ n| ≤ 1) ∧
      ∀ n ∈ Finset.Icc (-(M:ℤ)) M, φ (n+1)+φ (n-1)+(w n-e)*φ n=0) :
    e ∈ approximateSpectrum w := by
  intro ε hε
  have he : 0 < ε^2 := sq_pos_of_pos hε
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (12/ε^2))
  have ha : 1 < (M:ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hb : 12 < (M:ℝ)*ε^2 := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  obtain ⟨φ,h0,hφ,hr⟩ := h M
  have hm := cut_mass M h0
  have hd := cut_defect M hφ hr
  apply normalize_weyl (cutMode M φ) (by nlinarith [sq_nonneg ((M:ℝ)-1)])
  have hmul := mul_lt_mul_of_pos_left hb (show 0 < (M:ℝ) by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hm he.le]

theorem cut_near_defect {w φ : ℤ → ℝ} {e E : ℝ} (M : ℕ) (hφ : ∀ n, |φ n| ≤ 1)
    (hrec : ∀ n ∈ Finset.Icc (-(M:ℤ)) M, φ (n+1)+φ (n-1)+(w n-E)*φ n=0)
    (hE : |E-e| *(M:ℝ) ≤ 1) :
    defect w e (cutMode M φ) ≤ 9*(2*(M:ℝ)+1) := by
  let I := Finset.Icc (-(M:ℤ)) M
  change (∑' n, (residual w e (cutMode M φ) n)^2) ≤ _
  rw [tsum_eq_sum (s:=I) (fun n hn => by
    obtain ⟨hp,h0,hm⟩ := cut_off_window M hn
    simp [residual,cutMode_apply,hp,h0,hm])]
  have hpt (n : ℤ) (hn : n ∈ I) : (residual w e (cutMode M φ) n)^2 ≤ 9 := by
    have h0 := cut_point_bound hφ hrec hn
    have h2 : |residual w E (cutMode M φ) n| ≤ 2 := by
      nlinarith [sq_abs (residual w E (cutMode M φ) n),abs_nonneg (residual w E (cutMode M φ) n)]
    have ht0 : 0 ≤ tent M n := by unfold tent; positivity
    have ht1 : tent M n ≤ (M:ℝ) := by
      unfold tent
      exact_mod_cast max_le (Int.natCast_nonneg M) (show (M:ℤ)- |n| ≤ M by linarith [abs_nonneg n])
    have hu : |cutMode M φ n| ≤ (M:ℝ) := by
      rw [cutMode_apply,abs_mul,abs_of_nonneg ht0]
      simpa using mul_le_mul ht1 (hφ n) (abs_nonneg _) (Nat.cast_nonneg (α:=ℝ) M)
    have hd := mul_le_mul_of_nonneg_left hu (abs_nonneg (E-e))
    have heq : residual w e (cutMode M φ) n=residual w E (cutMode M φ) n+(E-e)*cutMode M φ n := by
      unfold residual; ring
    have ha := abs_add_le (residual w E (cutMode M φ) n) ((E-e)*cutMode M φ n)
    rw [← heq,abs_mul] at ha
    have h3 : |residual w e (cutMode M φ) n| ≤ 3 := by linarith
    have hs := mul_self_le_mul_self (abs_nonneg _) h3
    rw [← sq,sq_abs] at hs
    linarith
  calc
    ∑ n ∈ I, (residual w e (cutMode M φ) n)^2 ≤ ∑ _n ∈ I, (9:ℝ) :=
      Finset.sum_le_sum hpt
    _ = _ := by
      have hc : (I.card:ℤ)=(M:ℤ)+1-(-(M:ℤ)) := Int.card_Icc_of_le (-(M:ℤ)) (M:ℤ) (by omega)
      have hr : (I.card:ℝ)=(M:ℝ)+1-(-(M:ℝ)) := by exact_mod_cast hc
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [hr]; ring

theorem moving_window_spectrum {w : ℤ → ℝ} {e : ℝ}
    (h : ∀ M : ℕ, ∃ (s : ℤ) (E : ℝ) (φ : ℤ → ℝ), |E-e| *(M:ℝ) ≤ 1 ∧
      φ 0=1 ∧ (∀ n, |φ n| ≤ 1) ∧ ∀ n ∈ Finset.Icc (-(M:ℤ)) M,
         φ (n+1)+φ (n-1)+(w (n+s)-E)*φ n=0) : e ∈ approximateSpectrum w := by
  intro ε hε
  have hε' : 0 < ε^2 := sq_pos_of_pos hε
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (27/ε^2))
  have ha : 1<(M:ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hb : 27<(M:ℝ)*ε^2 := (div_lt_iff₀ hε').mp (lt_of_le_of_lt (le_max_right _ _) hM)
  obtain ⟨s,E,φ,hE,h0,hφ,hrec⟩ := h M
  let u := cutMode M φ
  have hm := cut_mass M h0
  have hd := cut_near_defect (w:=fun n => w (n+s)) M hφ hrec hE
  have hx : defect w e (move s u)=defect (fun n => w (n+s)) e u :=
    defect_move s u (fun _ _ => rfl) e
  apply normalize_weyl (move s u)
  · rw [mass_move]; change 0 < mass (cutMode M φ); nlinarith
  · rw [hx,mass_move]
    change defect _ e (cutMode M φ)<ε^2*mass (cutMode M φ)
    have hmul := mul_lt_mul_of_pos_left hb (show 0<(M:ℝ) by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hm hε'.le]


def mechanical (a : ℝ) (n : ℤ) := ⌊((n+1:ℤ):ℝ)*a⌋-⌊(n:ℝ)*a⌋

theorem mechanical_potential {a : ℝ} (ha : 0 < a) (hb : a < 1) (n : ℤ) (V : ℝ) :
    (if Int.fract ((n:ℝ)*a) ∈ Ico (1-a) 1 then V else 0) = (mechanical a n:ℝ)*V := by
  let x := (n:ℝ)*a
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hf := Int.floor_add_fract x
  have ex : ((n+1:ℤ):ℝ)*a=x+a := by push_cast; dsimp [x]; ring
  change (if Int.fract x ∈ Ico (1-a) 1 then V else 0) = _
  by_cases h : 1-a ≤ Int.fract x
  · have hk : ⌊x+a⌋=⌊x⌋+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have hm : mechanical a n=1 := by unfold mechanical; rw [ex,hk]; change ⌊x⌋+1-⌊x⌋=1; omega
    simp [mem_Ico.mpr ⟨h,h1⟩,hm]
  · have hk : ⌊x+a⌋=⌊x⌋ := Int.floor_eq_iff.mpr (by constructor <;> linarith)
    have hm : mechanical a n=0 := by unfold mechanical; rw [ex,hk]; exact sub_self _
    have hn : Int.fract x ∉ Ico (1-a) 1 := fun hh => h hh.1
    simp [hn,hm]

def phaseGroup (a : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ m k : ℤ, (m:ℝ)*a+(k:ℝ)=x}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨m,k,rfl⟩ ⟨s,t,rfl⟩
    exact ⟨m+s,k+t,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨m,k,rfl⟩
    exact ⟨-m,-k,by push_cast; ring⟩

theorem shift_in_interval {a u v : ℝ} (ha : Irrational a) (huv : u < v) :
    ∃ m k : ℤ, (m:ℝ)*a+(k:ℝ) ∈ Ioo u v := by
  have h : Dense (AddSubgroup.closure ({a,1}:Set ℝ):Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using ha)
  have hs : AddSubgroup.closure ({a,1}:Set ℝ) ≤ phaseGroup a := by
    rw [AddSubgroup.closure_le]
    refine pair_subset_iff.mpr ⟨?_,?_⟩
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
  obtain ⟨x,hx,hiv⟩ := (h.mono hs).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr huv)
  obtain ⟨m,k,he⟩ := hx
  exact ⟨m,k,he ▸ hiv⟩

theorem grid_floor {q : ℕ} (hq : 0 < q) (a : ℤ) {d : ℝ} (hd : 0 ≤ d) (hb : d < 1/(q:ℝ)) :
    ⌊(a:ℝ)/q+d⌋=⌊(a:ℝ)/q⌋ := by
  let j := ⌊(a:ℝ)/q⌋
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h0 : (j:ℝ) ≤ a/(q:ℝ) := Int.floor_le _
  have h1 : (a:ℝ)/(q:ℝ) < (j:ℝ)+1 := Int.lt_floor_add_one _
  have h2 := (div_lt_iff₀ hqp).mp h1
  have hi : a < (j+1)*(q:ℤ) := by exact_mod_cast h2
  have hi' : a+1 ≤ (j+1)*(q:ℤ) := by omega
  have hf : (a:ℝ)+1 ≤ ((j:ℝ)+1)*(q:ℝ) := by exact_mod_cast hi'
  apply Int.floor_eq_iff.mpr
  change (j:ℝ) ≤ (a:ℝ)/q+d ∧ (a:ℝ)/q+d < (j:ℝ)+1
  refine ⟨by linarith,?_⟩
  have h3 : (a:ℝ)/q+d < ((a:ℝ)+1)/q := by rw [add_div]; linarith
  exact h3.trans_le ((div_le_iff₀ hqp).mpr hf)

theorem rational_floor_match {a : ℝ} (ha : Irrational a) (p r : ℤ) {q : ℕ}
    (hq : 0 < q) :
    ∃ m k : ℤ, ∀ n : ℤ, |(n:ℝ)*(a-(p:ℝ)/q)| < 1/(4*(q:ℝ)) →
      ⌊((n+m:ℤ):ℝ)*a⌋+k = ⌊((n+r:ℤ):ℝ)*((p:ℝ)/q)⌋ := by
  let b := (p:ℝ)/q
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : 0 < 1/(4*(q:ℝ)) := by positivity
  obtain ⟨m,k,hm⟩ := shift_in_interval ha
    (u:=(r:ℝ)*b+1/(4*(q:ℝ))) (v:=(r:ℝ)*b+3*(1/(4*(q:ℝ)))) (by linarith)
  refine ⟨m,k,?_⟩
  intro n hn
  change |(n:ℝ)*(a-b)| < 1/(4*(q:ℝ)) at hn
  obtain ⟨hnl,hnh⟩ := abs_lt.mp hn
  obtain ⟨hml,hmh⟩ := hm
  let d := (n:ℝ)*(a-b)+((m:ℝ)*a+k-(r:ℝ)*b)
  have hscale : 1/(q:ℝ)=4*(1/(4*(q:ℝ))) := by field_simp <;> ring
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have he : d < 1/(q:ℝ) := by rw [hscale]; dsimp [d]; linarith
  have hn0 := grid_floor hq ((n+r)*p) hd he
  have hid : (((n+r)*p:ℤ):ℝ)/q+d=((n+m:ℤ):ℝ)*a+k := by
    push_cast
    dsimp [d,b]
    ring
  rw [hid,Int.floor_add_intCast] at hn0
  convert hn0 using 2 <;> push_cast <;> ring

theorem local_floor_at {a : ℝ} (ha : Irrational a) (n : ℤ) :
    ∀ᶠ b in 𝓝 a, ⌊(n:ℝ)*b⌋=⌊(n:ℝ)*a⌋ := by
  by_cases hn : n=0
  · subst n; simp
  let j := ⌊(n:ℝ)*a⌋
  have h0 : (j:ℝ) < (n:ℝ)*a := lt_of_le_of_ne (Int.floor_le _) ((ha.intCast_mul hn).ne_int j).symm
  have h1 : (n:ℝ)*a < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hc : ContinuousAt (fun b : ℝ => (n:ℝ)*b) a := by fun_prop
  filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds h0 h1)] with b hb
  exact Int.floor_eq_iff.mpr ⟨hb.1.le,hb.2⟩

theorem local_mechanical_at {a : ℝ} (ha : Irrational a) (F : Finset ℤ) :
    ∀ᶠ b in 𝓝 a, ∀ n ∈ F, mechanical b n=mechanical a n := by
  apply (eventually_all_finset F).mpr
  intro n _
  filter_upwards [local_floor_at ha n,local_floor_at ha (n+1)] with b hn hn1
  simp only [mechanical,hn,hn1]


def sampled (a V : ℝ) (n : ℤ) : ℝ := (mechanical a n:ℝ)*V

theorem rational_floor_period (p n m : ℤ) (q : ℕ) (hq : 0<q) :
    ⌊((n+m*(q:ℤ):ℤ):ℝ)*((p:ℝ)/q)⌋=⌊(n:ℝ)*((p:ℝ)/q)⌋+m*p := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  rw [← Int.floor_add_intCast]
  congr 1
  push_cast
  field_simp <;> ring

theorem rational_mechanical_period (p n m : ℤ) (q : ℕ) (hq : 0<q) :
    mechanical ((p:ℝ)/q) (n+m*(q:ℤ))=mechanical ((p:ℝ)/q) n := by
  unfold mechanical
  rw [show n+m*(q:ℤ)+1=n+1+m*q by ring,rational_floor_period p (n+1) m q hq,
    rational_floor_period p n m q hq]
  abel

def cyclicPotential (p : ℤ) (q : ℕ) [NeZero q] (V : ℝ) (j : ZMod q) : ℝ :=
  sampled ((p:ℝ)/q) V (j.val:ℤ)

theorem cyclic_at_integer (p : ℤ) (q : ℕ) [NeZero q] (V : ℝ) (n : ℤ) :
    cyclicPotential p q V (n:ZMod q)=sampled ((p:ℝ)/q) V n := by
  change (mechanical ((p:ℝ)/q) (((n:ZMod q).val:ℕ):ℤ):ℝ)*V=(mechanical ((p:ℝ)/q) n:ℝ)*V
  rw [ZMod.val_intCast]
  congr 2
  have h := rational_mechanical_period p (n%q) (n/q) q (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [mul_comm (n/(q:ℤ)),Int.emod_add_mul_ediv] at h
  exact h.symm

theorem window_languages {a : ℝ} (ha : Irrational a) (p r : ℤ) (q M : ℕ)
    (hq : 4*(M+1)<q) (he : |a-(p:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ∃ m : ℤ, ∀ n ∈ Finset.Icc (-(M:ℤ)) M,
      mechanical a (n+m)=mechanical ((p:ℝ)/q) (n+r) := by
  have hq0 : 0<q := by omega
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq0
  have hs (n : ℤ) (hn : |n| ≤ M+1) : |(n:ℝ)*(a-(p:ℝ)/q)| < 1/(4*(q:ℝ)) := by
    have hnr : |(n:ℝ)| ≤ (M:ℝ)+1 := by exact_mod_cast hn
    rw [abs_mul]
    have h1 := mul_le_mul hnr he (abs_nonneg _) (show 0 ≤ (M:ℝ)+1 by positivity)
    apply h1.trans_lt
    rw [mul_one_div,div_lt_div_iff₀ (sq_pos_of_pos hqr) (by positivity)]
    have h2 : 4*((M:ℝ)+1)<q := by exact_mod_cast hq
    nlinarith [mul_lt_mul_of_pos_right h2 hqr]
  obtain ⟨m,k,hm⟩ := rational_floor_match ha p r hq0
  refine ⟨m,?_⟩
  intro n hn
  rw [Finset.mem_Icc] at hn
  have h0 := hm n (hs n (abs_le.mpr ⟨by omega,by omega⟩))
  have h1 := hm (n+1) (hs (n+1) (abs_le.mpr ⟨by omega,by omega⟩))
  unfold mechanical
  rw [show n+m+1=n+1+m by omega,show n+r+1=n+1+r by omega]
  omega

theorem cyclic_peak_mode {q : ℕ} [NeZero q] (W : ZMod q → ℝ) (E : ℝ) (f : ZMod q → ℝ)
    (hf : f ≠ 0) (he : ∀ j, f (j+1)+f (j-1)+W j*f j=E*f j) :
    ∃ (r : ℤ) (φ : ℤ → ℝ), φ 0=1 ∧ (∀ n, |φ n| ≤ 1) ∧
      ∀ n, φ (n+1)+φ (n-1)+(W ((n+r:ℤ):ZMod q)-E)*φ n=0 := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
  have h0 : f j ≠ 0 := by
    intro hz
    apply hf
    funext i
    have h := hj i (Finset.mem_univ _)
    rw [hz,abs_zero] at h
    exact abs_nonpos_iff.mp h
  let r : ℤ := j.val
  have hjr : (r:ZMod q)=j := by simp [r]
  let φ (n : ℤ) := f ((n:ZMod q)+j)/f j
  refine ⟨r,φ,by simp [φ,h0],?_,?_⟩
  · intro n
    dsimp [φ]
    rw [abs_div,div_le_one (abs_pos.mpr h0)]
    exact hj _ (Finset.mem_univ _)
  · intro n
    dsimp [φ]
    push_cast
    rw [hjr,show (n:ZMod q)+1+j=n+j+1 by abel,show (n:ZMod q)-1+j=n+j-1 by abel]
    field_simp
    linear_combination he ((n:ZMod q)+j)



theorem val_successor {q : ℕ} [NeZero q] (i : ZMod q) :
    (i+1).val=i.val+1 ∨ ((i+1).val=0 ∧ i.val+1=q) := by
  have hm : (i+1).val=(i.val+1)%q := by
    calc
      (i+1).val = (((i.val+1:ℕ):ZMod q)).val := by simp
      _ = _ := ZMod.val_natCast _ _
  rw [hm]
  have hi := i.val_lt
  by_cases h : i.val+1<q
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have he : i.val+1=q := by omega
    simp [he]

def cell {q : ℕ} [NeZero q] (s : ℤ) (u : ℤ → ℝ) (j : ZMod q) : ℝ := u (s+(j.val:ℤ))

theorem cell_next {q : ℕ} [NeZero q] {s : ℤ} {u : ℤ → ℝ}
    (hu : ∀ n, n ≤ s ∨ s+(q:ℤ)-1 ≤ n → u n=0) (j : ZMod q) :
    cell s u (j+1)=u (s+(j.val:ℤ)+1) := by
  unfold cell
  rcases val_successor j with h|⟨hz,hq⟩
  · rw [h]; push_cast; congr 1; omega
  · rw [hz]
    rw [hu _ (by left; omega),hu _ (by right; omega)]

theorem cell_prev {q : ℕ} [NeZero q] {s : ℤ} {u : ℤ → ℝ}
    (hu : ∀ n, n ≤ s ∨ s+(q:ℤ)-1 ≤ n → u n=0) (j : ZMod q) :
    cell s u (j-1)=u (s+(j.val:ℤ)-1) := by
  unfold cell
  have hh := val_successor (j-1)
  rw [sub_add_cancel] at hh
  rcases hh with h|⟨hz,hq⟩
  · rw [h]; push_cast; congr 1; omega
  · rw [hu _ (by right; omega),hu _ (by left; omega)]

theorem sum_cell {q : ℕ} [NeZero q] (s : ℤ) (f : ℤ → ℝ)
    (hz : ∀ n, n < s ∨ s+(q:ℤ) ≤ n → f n=0) :
    (∑ j : ZMod q, f (s+(j.val:ℤ)))=∑' n : ℤ, f n := by
  classical
  let g (j : ZMod q) := s+(j.val:ℤ)
  let F := Finset.univ.image g
  have hi : Function.Injective g := by
    intro i j he
    apply ZMod.val_injective q
    change s+(i.val:ℤ)=s+(j.val:ℤ) at he
    omega
  have h0 (n : ℤ) (hn : n ∉ F) : f n=0 := by
    apply hz
    by_contra h
    have ha : 0 ≤ n-s := by omega
    have hb : (n-s).toNat<q := by omega
    apply hn
    refine Finset.mem_image.mpr ⟨((n-s).toNat:ZMod q),Finset.mem_univ _,?_⟩
    dsimp [g]
    rw [ZMod.val_cast_of_lt hb,Int.toNat_of_nonneg ha]
    omega
  rw [tsum_eq_sum (s:=F) h0]
  change (∑ j : ZMod q, f (g j))=∑ n ∈ Finset.univ.image g, f n
  rw [Finset.sum_image hi.injOn]

theorem cell_identities {q : ℕ} [NeZero q] (s : ℤ) (u w : ℤ → ℝ) (W : ZMod q → ℝ) (e : ℝ)
    (hu : ∀ n, n ≤ s ∨ s+(q:ℤ)-1 ≤ n → u n=0)
    (hW : ∀ j : ZMod q, u (s+j.val)≠0 → W j=w (s+j.val)) :
    ((∑ j : ZMod q, (cell s u j)^2)=∑' n, (u n)^2) ∧
    ((∑ j : ZMod q, (cell s u (j+1)+cell s u (j-1)+(W j-e)*cell s u j)^2)=
      ∑' n, (u (n+1)+u (n-1)+(w n-e)*u n)^2) := by
  constructor
  · exact sum_cell s (fun n => (u n)^2) (fun n hn => by rw [hu n (by omega)]; norm_num)
  · calc
      _ = ∑ j : ZMod q, (u (s+j.val+1)+u (s+j.val-1)+(w (s+j.val)-e)*u (s+j.val))^2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [cell_next hu,cell_prev hu]
        change (u (s+j.val+1)+u (s+j.val-1)+(W j-e)*u (s+j.val))^2=_
        by_cases h : u (s+j.val)=0
        · simp only [h,mul_zero]
        · rw [hW j h]
      _ = _ := sum_cell s (fun n => (u (n+1)+u (n-1)+(w n-e)*u n)^2) (by
        intro n hn
        rw [hu (n+1) (by omega),hu (n-1) (by omega),hu n (by omega)]
        ring)


theorem finite_eigenvector_close {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (v : E) {e δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖T v-e • v‖^2 < δ^2*‖v‖^2) :
    ∃ μ : ℝ, ∃ u : E, u ≠ 0 ∧ T u=μ • u ∧ |μ-e| < δ := by
  classical
  let N := Module.finrank ℝ E
  let b := hT.eigenvectorBasis (n:=N) rfl
  let l := hT.eigenvalues (n:=N) rfl
  have hParse (x : E) : ‖x‖^2 = ∑ i, (b.repr x i)^2 := by
    rw [← b.repr.norm_map x,EuclideanSpace.real_norm_sq_eq]
  have hc (i : Fin N) : b.repr (T v-e • v) i=(l i-e)*(b.repr v i) := by
    rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply]
    change (hT.eigenvectorBasis rfl).repr (T v) i-e*(b.repr v i)=(l i-e)*b.repr v i
    rw [hT.eigenvectorBasis_apply_self_apply]
    change l i*(b.repr v i)-e*(b.repr v i)=(l i-e)*b.repr v i
    ring
  have hex : ∃ i, |l i-e| < δ := by
    by_contra! hn
    rw [hParse (T v-e • v), hParse v, Finset.mul_sum] at h
    apply (not_le_of_gt h)
    apply Finset.sum_le_sum
    intro i _
    rw [hc,mul_pow]
    have hi := mul_self_le_mul_self hδ (hn i)
    rw [← sq, ← sq, sq_abs] at hi
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  obtain ⟨i,hi⟩ := hex
  have hv := hT.hasEigenvector_eigenvectorBasis (n:=N) rfl i
  exact ⟨l i,b i,hv.2,hT.apply_eigenvectorBasis rfl i,hi⟩

def ringMatrix {q : ℕ} [NeZero q] (w : ZMod q → ℝ) : Matrix (ZMod q) (ZMod q) ℝ :=
  fun i j => (if j=i+1 then 1 else 0)+(if j=i-1 then 1 else 0)+(if i=j then w i else 0)

theorem ring_hermitian {q : ℕ} [NeZero q] (w : ZMod q → ℝ) : (ringMatrix w).IsHermitian := by
  change (ringMatrix w).conjTranspose=ringMatrix w
  ext i j
  have h1 : i=j+1 ↔ j=i-1 := by constructor <;> intro h <;> rw [h] <;> abel
  have h2 : i=j-1 ↔ j=i+1 := by constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i=j
  · subst j; simp [Matrix.conjTranspose_apply]
  · simp only [Matrix.conjTranspose_apply,star_trivial,ringMatrix,h1,h2,h,Ne.symm h,if_false,add_zero]
    ring

theorem ring_apply {q : ℕ} [NeZero q] (w u : ZMod q → ℝ) (i : ZMod q) :
    (ringMatrix w *ᵥ u) i = u (i+1)+u (i-1)+w i*u i := by
  classical
  simp [Matrix.mulVec,dotProduct,ringMatrix,add_mul,Finset.sum_add_distrib,
    ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem ring_eigenfunction_close {q : ℕ} [NeZero q] (w u : ZMod q → ℝ) {e δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : (∑ i, (u (i+1)+u (i-1)+(w i-e)*u i)^2) < δ^2*∑ i, (u i)^2) :
    ∃ μ : ℝ, ∃ f : ZMod q → ℝ, f ≠ 0 ∧
      (∀ i, f (i+1)+f (i-1)+w i*f i=μ*f i) ∧ |μ-e| < δ := by
  let T := (ringMatrix w).toEuclideanLin
  let v : EuclideanSpace ℝ (ZMod q) := WithLp.toLp 2 u
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (ring_hermitian w)
  have hnorm : ‖T v-e • v‖^2 < δ^2*‖v‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    convert h using 2 with i hi
    change ((ringMatrix w *ᵥ u) i-e*u i)^2=_
    rw [ring_apply]
    ring
  obtain ⟨μ,f,hf,he,hμ⟩ := finite_eigenvector_close T hT v hδ hnorm
  refine ⟨μ,fun i => f i,?_,?_,hμ⟩
  · intro hz
    apply hf
    ext i
    exact congrFun hz i
  · intro i
    have hh := congrArg (fun x : EuclideanSpace ℝ (ZMod q) => x i) he
    change (ringMatrix w *ᵥ (fun j => f j)) i=μ*f i at hh
    rwa [ring_apply] at hh


abbrev MatTwo := Matrix (Fin 2) (Fin 2) ℝ
abbrev VecTwo := Fin 2 → ℝ

def siteMatrix (e a : ℝ) : MatTwo := !![e-a,-1;1,0]
def propagation (a : ℕ → ℝ) (e : ℝ) : ℕ → MatTwo
  | 0 => 1
  | n+1 => siteMatrix e (a n) * propagation a e n

theorem site_apply_zero (e a : ℝ) (v : VecTwo) :
    (siteMatrix e a *ᵥ v) 0 = (e-a)*v 0-v 1 := by
  simp [siteMatrix,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  ring

theorem site_apply_one (e a : ℝ) (v : VecTwo) : (siteMatrix e a *ᵥ v) 1 = v 0 := by
  simp [siteMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem propagation_det (a : ℕ → ℝ) (e : ℝ) (n : ℕ) : (propagation a e n).det=1 := by
  induction n with
  | zero => simp [propagation]
  | succ n ih =>
    rw [propagation,Matrix.det_mul,ih]
    simp [siteMatrix,Matrix.det_fin_two]

theorem fixed_iff_trace (T : MatTwo) (hT : T.det=1) :
    (∃ v : VecTwo, v ≠ 0 ∧ T *ᵥ v=v) ↔ T.trace=2 := by
  have hdet : (T-1).det=T.det-T.trace+1 := by
    simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.one_apply]
    ring
  rw [hT] at hdet
  constructor
  · rintro ⟨v,hv,he⟩
    have hz : (T-1).det=0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v,hv,by rw [Matrix.sub_mulVec,Matrix.one_mulVec,he,sub_self]⟩
    linarith
  · intro ht
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show (T-1).det=0 by linarith)
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
    exact ⟨v,hv,he⟩

def around {q : ℕ} [NeZero q] (w : ZMod q → ℝ) (e : ℝ) (n : ℕ) :=
  propagation (fun j : ℕ => w j) e n

theorem state_propagates {q : ℕ} [NeZero q] (w : ZMod q → ℝ) (e : ℝ) (Y : ZMod q → VecTwo)
    (h : ∀ j, Y (j+1)=siteMatrix e (w j) *ᵥ Y j) (n : ℕ) :
    Y n=around w e n *ᵥ Y 0 := by
  induction n with
  | zero => simp [around,propagation]
  | succ n ih =>
    rw [Nat.cast_succ,h,ih]
    exact Matrix.mulVec_mulVec _ _ _

theorem state_from_fixed {q : ℕ} [NeZero q] (w : ZMod q → ℝ) (e : ℝ) (v : VecTwo)
    (he : around w e q *ᵥ v=v) :
    ∃ Y : ZMod q → VecTwo, Y 0=v ∧ ∀ j, Y (j+1)=siteMatrix e (w j) *ᵥ Y j := by
  let B (n : ℕ) := around w e n *ᵥ v
  have hz : B 0=v := Matrix.one_mulVec v
  have H (n : ℕ) : B (n+1)=siteMatrix e (w n) *ᵥ B n :=
    (Matrix.mulVec_mulVec _ _ _).symm
  have hp : Function.Periodic B q := by
    intro n
    induction n with
    | zero => rw [Nat.zero_add,hz]; exact he
    | succ n ih =>
      rw [show n+1+q=n+q+1 by omega,H,H n,ih]
      simp
  have hmod (n : ℕ) : B (n%q)=B n := by
    calc
      B (n%q) = B (n%q+(n/q)*q) := (hp.nat_mul (n/q) (n%q)).symm
      _ = B n := by rw [Nat.mul_comm (n/q),Nat.mod_add_div]
  let Y (j : ZMod q) := B j.val
  have hY (n : ℕ) : Y (n:ZMod q)=B n := by simp [Y,ZMod.val_natCast,hmod]
  refine ⟨Y,by simpa using (hY 0).trans hz,?_⟩
  intro j
  conv => lhs; rw [← ZMod.natCast_zmod_val j, ← Nat.cast_succ, hY,H]
  rw [← hY j.val,ZMod.natCast_zmod_val]

theorem periodic_trace_iff {q : ℕ} [NeZero q] (w : ZMod q → ℝ) (e : ℝ) :
    (around w e q).trace=2 ↔
      ∃ f : ZMod q → ℝ, f ≠ 0 ∧ ∀ j, f (j+1)+f (j-1)+w j*f j=e*f j := by
  rw [← fixed_iff_trace (around w e q) (propagation_det _ _ _)]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨Y,h0,hY⟩ := state_from_fixed w e v he
    have hcoord (j : ZMod q) : Y j 1 = Y (j-1) 0 := by
      calc
        Y j 1 = Y (j-1+1) 1 := by rw [sub_add_cancel]
        _ = Y (j-1) 0 := by rw [hY,site_apply_one]
    refine ⟨fun j => Y j 0,?_,?_⟩
    · intro h
      apply hv
      rw [← h0]
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact (hcoord 0).trans (congrFun h _)
    · intro j
      change Y (j+1) 0+Y (j-1) 0+w j*Y j 0=e*Y j 0
      rw [hY,site_apply_zero,hcoord]
      ring
  · rintro ⟨f,hf,he⟩
    let Y (j : ZMod q) : VecTwo := ![f j,f (j-1)]
    have hY (j : ZMod q) : Y (j+1)=siteMatrix e (w j) *ᵥ Y j := by
      funext i
      fin_cases i
      · change Y (j+1) 0=(siteMatrix e (w j) *ᵥ Y j) 0
        rw [site_apply_zero]
        change f (j+1)=(e-w j)*f j-f (j-1)
        linarith [he j]
      · change Y (j+1) 1=(siteMatrix e (w j) *ᵥ Y j) 1
        rw [site_apply_one]
        simp [Y]
    have hn : Y 0 ≠ 0 := by
      intro hz
      apply hf
      funext j
      have hh := state_propagates w e Y hY j.val
      rw [ZMod.natCast_zmod_val,hz,Matrix.mulVec_zero] at hh
      exact congrFun hh 0
    refine ⟨Y 0,hn,?_⟩
    simpa using (state_propagates w e Y hY q).symm


def periodicEnergies (p : ℤ) (q : ℕ) [NeZero q] (V : ℝ) : Set ℝ :=
  {e | ∃ f : ZMod q → ℝ, f ≠ 0 ∧ ∀ j, f (j+1)+f (j-1)+cyclicPotential p q V j*f j=e*f j}

def spectralLimit (S : ℕ → Set ℝ) : Set ℝ :=
  {e | ∀ ε : ℝ, 0<ε → ∀ N : ℕ, ∃ k, N ≤ k ∧ ∃ E ∈ S k, |E-e| < ε}

theorem translated_period_eigenvalue {q : ℕ} [NeZero q] (W : ZMod q → ℝ) (s : ZMod q)
    {E : ℝ} (f : ZMod q → ℝ) (hf : f ≠ 0)
    (he : ∀ j, f (j+1)+f (j-1)+W (j+s)*f j=E*f j) :
    ∃ v : ZMod q → ℝ, v ≠ 0 ∧ ∀ j, v (j+1)+v (j-1)+W j*v j=E*v j := by
  refine ⟨fun j => f (j-s),?_,?_⟩
  · intro h
    apply hf
    funext i
    have hh := congrFun h (i+s)
    simpa using hh
  · intro j
    change f (j+1-s)+f (j-1-s)+W j*f (j-s)=E*f (j-s)
    simpa only [sub_add_cancel,show j-s+1=j+1-s by abel,show j-s-1=j-1-s by abel]
      using he (j-s)

theorem cell_periodic_near {a V e δ : ℝ} (p : ℤ) (q : ℕ) [NeZero q]
    (u : ℤ →₀ ℝ) (s : ℤ) (hδ : 0 ≤ δ)
    (hu : ∀ n, n ≤ s ∨ s+(q:ℤ)-1 ≤ n → u n=0)
    (hword : ∀ n ∈ u.support, mechanical ((p:ℝ)/q) n=mechanical a n)
    (h : defect (sampled a V) e u < δ^2*mass u) :
    ∃ E ∈ periodicEnergies p q V, |E-e| < δ := by
  let W := cyclicPotential p q V
  let W' (j : ZMod q) := W (j+s)
  have hW (j : ZMod q) (hj : u (s+j.val) ≠ 0) : W' j=sampled a V (s+j.val) := by
    calc
      W' j = W ((s+(j.val:ℤ):ℤ):ZMod q) := by simp [W',add_comm]
      _ = sampled ((p:ℝ)/q) V (s+j.val) := cyclic_at_integer _ _ _ _
      _ = _ := by unfold sampled; rw [hword _ (Finsupp.mem_support_iff.mpr hj)]
  obtain ⟨hm,hd⟩ := cell_identities s u (sampled a V) W' e hu hW
  obtain ⟨E,f,hf,he,hclose⟩ := ring_eigenfunction_close W' (cell s u) hδ
    (by rw [hm,hd]; exact h)
  exact ⟨E,translated_period_eigenvalue W (s:ZMod q) f hf he,hclose⟩

theorem weyl_subset_limit {a V : ℝ} (ha : Irrational a) (p : ℕ → ℤ) (q : ℕ → ℕ)
    [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun k => (p k:ℝ)/q k) atTop (𝓝 a)) :
    approximateSpectrum (sampled a V) ⊆ spectralLimit (fun k => periodicEnergies (p k) (q k) V) := by
  intro e he ε hε N
  obtain ⟨u,hm,hd⟩ := he ε hε
  obtain ⟨l,hl⟩ := u.support.finite_toSet.bddBelow
  obtain ⟨r,hr⟩ := u.support.finite_toSet.bddAbove
  have hm0 : ∀ᶠ k : ℕ in atTop, ∀ n ∈ u.support, mechanical ((p k:ℝ)/q k) n=mechanical a n :=
    hs (local_mechanical_at ha u.support)
  obtain ⟨k,hk,hqk,hmk⟩ := ((eventually_ge_atTop N).and
    ((hq.eventually_ge_atTop (r-l+4).toNat).and hm0)).exists
  have hu (n : ℤ) (hn : n ≤ l-1 ∨ l-1+(q k:ℤ)-1 ≤ n) : u n=0 := by
    by_contra! h
    have hmem := Finsupp.mem_support_iff.mpr h
    have h1 := hl hmem
    have h2 := hr hmem
    omega
  obtain ⟨E,hE,hc⟩ := cell_periodic_near (p k) (q k) u (l-1) hε.le hu hmk (by rw [hm,mul_one]; exact hd)
  exact ⟨k,hk,E,hE,hc⟩

theorem limit_subset_weyl {a V : ℝ} (ha : Irrational a) (p : ℕ → ℤ) (q : ℕ → ℕ)
    [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    (he : ∀ k, |a-(p k:ℝ)/q k| ≤ 1/(q k:ℝ)^2) :
    spectralLimit (fun k => periodicEnergies (p k) (q k) V) ⊆ approximateSpectrum (sampled a V) := by
  intro e hh
  apply moving_window_spectrum
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hq.eventually_ge_atTop (4*(M+1)+1))
  obtain ⟨k,hk,E,hEk,hE⟩ := hh (1/((M:ℝ)+1)) (by positivity) N
  obtain ⟨f,hf,hfe⟩ := hEk
  obtain ⟨r,φ,hz,hφ,hrec⟩ := cyclic_peak_mode (cyclicPotential (p k) (q k) V) E f hf hfe
  obtain ⟨s,hword⟩ := window_languages ha (p k) r (q k) M (by have := hN k hk; omega) (he k)
  refine ⟨s,E,φ,?_,hz,hφ,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hE.le (Nat.cast_nonneg (α:=ℝ) M)
    apply h1.trans
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  · intro n hn
    have h0 := hrec n
    rw [cyclic_at_integer] at h0
    simpa only [sampled,hword n hn] using h0

theorem spectrum_from_periods {a V : ℝ} (ha : Irrational a) (p : ℕ → ℤ) (q : ℕ → ℕ)
    [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun k => (p k:ℝ)/q k) atTop (𝓝 a))
    (he : ∀ k, |a-(p k:ℝ)/q k| ≤ 1/(q k:ℝ)^2) :
    approximateSpectrum (sampled a V)=spectralLimit (fun k => periodicEnergies (p k) (q k) V) :=
  subset_antisymm (weyl_subset_limit ha p q hq hs) (limit_subset_weyl ha p q hq he)

theorem trace_period_energies (p : ℤ) (q : ℕ) [NeZero q] (e V : ℝ) :
    e ∈ periodicEnergies p q V ↔ (around (cyclicPotential p q V) e q).trace=2 :=
  (periodic_trace_iff _ _).symm


theorem chain_abs {a b c h k : ℝ} (hab : |a-b| ≤ h) (hbc : |b-c| ≤ k) :
    |a-c| ≤ h+k := by
  obtain ⟨h1,h2⟩ := abs_le.mp hab
  obtain ⟨h3,h4⟩ := abs_le.mp hbc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem relative_center (u : ℝ) : abs (|u| - 1) ≤ |u^2-1| := by
  have h : |u^2-1| = abs (|u| - 1)*(|u| +1) := by
    rw [← abs_of_nonneg (show 0 ≤ |u| +1 by positivity), ← abs_mul]
    congr 1
    nlinarith [sq_abs u]
  rw [h]
  nlinarith [mul_nonneg (abs_nonneg (|u| -1)) (abs_nonneg u)]

theorem cubic_abs (u : ℝ) : |u^3-2*u| = |u| * |u^2-2| := by
  rw [← abs_mul]
  congr 1
  ring

theorem cubic_small (u : ℝ) (hu : |u| ≤ 1) : u^2 ≤ |u^3-2*u| := by
  have ha : |u|^2 ≤ |u| := by nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hu)]
  have hb : u^2 ≤ 1 := by nlinarith [sq_abs u]
  rw [cubic_abs, abs_of_nonpos (show u^2-2 ≤ 0 by linarith)]
  nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hb), sq_abs u]

theorem cubic_large (u : ℝ) (hu : 1 ≤ |u|) : |u^2-2| ≤ |u^3-2*u| := by
  rw [cubic_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (abs_nonneg (u^2-2))

inductive Branch
  | one | two | three

namespace Branch

def trace : Branch → ℝ → ℝ
  | one, u => u
  | two, u => u^2-1
  | three, u => u^3-2*u

def previous : Branch → ℝ → ℝ
  | one, _ => 1
  | two, u => u
  | three, u => u^2-1

def slope : Branch → ℝ → ℝ
  | one, _ => 1
  | two, u => 2*u
  | three, u => 3*u^2-2

def previousSlope : Branch → ℝ → ℝ
  | one, _ => 0
  | two, _ => 1
  | three, u => 2*u

def multiplier : Branch → ℝ → ℝ
  | one, _ => 1
  | two, _ => 2
  | three, u => if |u| ≤ 1 then 2 else 4

theorem multiplier_bounds (b : Branch) (u : ℝ) :
    0 ≤ b.multiplier u ∧ b.multiplier u ≤ 4 := by
  cases b with
  | one => norm_num [multiplier]
  | two => norm_num [multiplier]
  | three => by_cases h : |u| ≤ 1 <;> norm_num [multiplier,h]

theorem sharp_slope (b : Branch) (u : ℝ) :
    abs (|b.slope u| - b.multiplier u) ≤ 3* |b.trace u| := by
  cases b with
  | one => simp [slope, multiplier, trace]
  | two =>
    change abs (|2*u| - 2) ≤ 3* |u^2-1|
    rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num),
      show 2* |u| -2 = 2*(|u| -1) by ring, abs_mul]
    nlinarith [relative_center u, abs_nonneg (u^2-1), abs_of_pos (show (0:ℝ)<2 by norm_num)]
  | three =>
    by_cases hu : |u| ≤ 1
    · simp only [slope, multiplier, if_pos hu, trace]
      have h := abs_abs_sub_abs_le_abs_sub (3*u^2-2) (-2)
      rw [show |(-2:ℝ)| = 2 by norm_num, sub_neg_eq_add,
        show 3*u^2-2+2=3*u^2 by ring, abs_of_nonneg (by positivity : 0 ≤ 3*u^2)] at h
      linarith [cubic_small u hu]
    · simp only [slope, multiplier, if_neg hu, trace]
      have h := abs_abs_sub_abs_le_abs_sub (3*u^2-2) 4
      rw [show |(4:ℝ)|=4 by norm_num, show 3*u^2-2-4=3*(u^2-2) by ring,
        abs_mul, abs_of_pos (show (0:ℝ)<3 by norm_num)] at h
      linarith [cubic_large u (le_of_not_ge hu)]

theorem polynomial_bounds (b : Branch) {u : ℝ} (hu : |u| ≤ 2) :
    |b.trace u| ≤ 12 ∧ |b.previous u| ≤ 3 ∧ |b.previousSlope u| ≤ 4 := by
  have hu2 : u^2 ≤ 4 := by
    nlinarith [sq_abs u, mul_self_le_mul_self (abs_nonneg u) hu]
  have h2 : |u^2-1| ≤ 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg u],by linarith⟩
  have h3 : |u^3-2*u| ≤ 12 := by
    rw [cubic_abs]
    have hh : |u^2-2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg u],by linarith⟩
    nlinarith [mul_le_mul hu hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have hd : |2*u| ≤ 4 := by rw [abs_mul]; norm_num; linarith
  cases b with
  | one => exact ⟨by change |u| ≤ 12; linarith,by norm_num [previous],by norm_num [previousSlope]⟩
  | two => exact ⟨by change |u^2-1| ≤ 12; linarith,by change |u| ≤ 3; linarith,by norm_num [previousSlope]⟩
  | three => exact ⟨h3,h2,hd⟩

theorem uniform_step (b : Branch) {u v z dv dz V : ℝ}
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hdv : |dv| ≤ 1) (hdz : |dz| ≤ 3)
    (hz : abs (|z| - V) ≤ 3) (hchild : |z*b.trace u - v*b.previous u| ≤ 2) :
    abs (|z*b.slope u + (dz*b.trace u - dv*b.previous u - v*b.previousSlope u)|
       - b.multiplier u*V) ≤ 100 := by
  obtain ⟨hS,hP,hQ⟩ := b.polynomial_bounds hu
  obtain ⟨hm,hm4⟩ := b.multiplier_bounds u
  have hvp : |v*b.previous u| ≤ 6 := by
    rw [abs_mul]
    exact (mul_le_mul hv hP (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hprod : |z| * |b.trace u| ≤ 8 := by
    rw [← abs_mul]
    have ht := abs_add_le (z*b.trace u-v*b.previous u) (v*b.previous u)
    rw [sub_add_cancel] at ht
    linarith
  have hcenter : abs (|z*b.slope u| - b.multiplier u * |z|) ≤ 24 := by
    rw [abs_mul, mul_comm (b.multiplier u), ← mul_sub, abs_mul, abs_abs]
    nlinarith [mul_le_mul_of_nonneg_left (b.sharp_slope u) (abs_nonneg z)]
  let e := dz*b.trace u - dv*b.previous u - v*b.previousSlope u
  have he : |e| ≤ 47 := by
    have h1 := mul_le_mul hdz hS (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hdv hP (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hv hQ (abs_nonneg _) (by norm_num)
    have ha := abs_add_le (dz*b.trace u) (-(dv*b.previous u))
    have hb := abs_add_le (dz*b.trace u + -(dv*b.previous u)) (-(v*b.previousSlope u))
    simp only [abs_neg, abs_mul] at ha hb
    dsimp [e]
    simp only [sub_eq_add_neg]
    linarith
  have hpert : abs (|z*b.slope u+e| - |z*b.slope u|) ≤ 47 := by
    have ht := abs_abs_sub_abs_le_abs_sub (z*b.slope u+e) (z*b.slope u)
    rw [add_sub_cancel_left] at ht
    exact ht.trans he
  have hbase : abs (b.multiplier u * |z| - b.multiplier u*V) ≤ 12 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    exact (mul_le_mul hm4 hz (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (chain_abs (chain_abs hpert hcenter) hbase).trans (by norm_num)

end Branch

inductive RootCell
  | single | twoLeft | twoRight | threeLeft | threeCenter | threeRight
  deriving DecidableEq

namespace RootCell
def family : RootCell → Branch
  | single => .one
  | twoLeft | twoRight => .two
  | threeLeft | threeCenter | threeRight => .three

def low : RootCell → ℝ
  | single | threeCenter => -1/8
  | twoLeft => -9/8
  | twoRight => 7/8
  | threeLeft => -3/2
  | threeRight => 11/8

def high : RootCell → ℝ
  | single | threeCenter => 1/8
  | twoLeft => -7/8
  | twoRight => 9/8
  | threeLeft => -11/8
  | threeRight => 3/2

def sense : RootCell → ℝ
  | twoLeft | threeCenter => -1
  | _ => 1

def prevSense : RootCell → ℝ
  | twoLeft | threeCenter => -1
  | _ => 1

theorem signs (c : RootCell) : (c.sense=1 ∨ c.sense= -1) ∧ (c.prevSense=1 ∨ c.prevSense= -1) := by
  cases c <;> norm_num [sense,prevSense]

theorem endpoints (c : RootCell) :
    -2 ≤ c.low ∧ c.low<c.high ∧ c.high ≤ 2 ∧
    c.sense*c.family.trace c.low ≤ -1/8 ∧ 1/8 ≤ c.sense*c.family.trace c.high := by
  cases c <;> norm_num [family,low,high,sense,Branch.trace]

theorem slope_prev (c : RootCell) {u : ℝ} (hl : c.low ≤ u) (hh : u ≤ c.high) :
    1 ≤ c.sense*c.family.slope u ∧ 1/2 ≤ c.prevSense*c.family.previous u := by
  cases c <;> norm_num [family,low,high,sense,prevSense,Branch.slope,Branch.previous] at * <;>
    constructor <;> nlinarith [sq_nonneg u, mul_self_le_mul_self (show (0:ℝ) ≤ 0 by norm_num) (le_refl (0:ℝ))]

theorem signed_perturb {σ φ v : ℝ} (hσ : σ=1 ∨ σ= -1) (hφ : φ=1 ∨ φ= -1)
    (hv : |v| ≤ 6) : |(σ*φ)*v| ≤ 6 := by
  rcases hσ with h|h <;> rcases hφ with g|g <;> simp [h,g] <;> assumption

theorem child_at_low (c : RootCell) {σ z v V : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hw : V-3 ≤ σ*z) (hV : 512 ≤ V) (hv : |v| ≤ 2) :
    (σ*c.sense)*(z*c.family.trace c.low-v*c.family.previous c.low) < -2 := by
  obtain ⟨hl,hh,hr,ht,_⟩ := c.endpoints
  have hu : |c.low| ≤ 2 := abs_le.mpr ⟨hl,le_trans hh.le hr⟩
  have hp := (c.family.polynomial_bounds hu).2.1
  have hvp : |v*c.family.previous c.low| ≤ 6 := by
    rw [abs_mul]; exact (mul_le_mul hv hp (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hb := abs_le.mp (signed_perturb hσ c.signs.1 hvp)
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ σ*z by linarith)
  nlinarith only [hb.1,h1,hw,hV]

theorem child_at_high (c : RootCell) {σ z v V : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hw : V-3 ≤ σ*z) (hV : 512 ≤ V) (hv : |v| ≤ 2) :
    2 < (σ*c.sense)*(z*c.family.trace c.high-v*c.family.previous c.high) := by
  obtain ⟨hl,hh,hr,_,ht⟩ := c.endpoints
  have hu : |c.high| ≤ 2 := abs_le.mpr ⟨le_trans hl hh.le,hr⟩
  have hp := (c.family.polynomial_bounds hu).2.1
  have hvp : |v*c.family.previous c.high| ≤ 6 := by
    rw [abs_mul]; exact (mul_le_mul hv hp (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hb := abs_le.mp (signed_perturb hσ c.signs.1 hvp)
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ σ*z by linarith)
  nlinarith only [hb.2,h1,hw,hV]

theorem separated {c d : RootCell} (h : c ≠ d) (h0 : ¬(c=single ∧ d=threeCenter))
    (h1 : ¬(c=threeCenter ∧ d=single)) : c.high<d.low ∨ d.high<c.low := by
  cases c <;> cases d <;> norm_num [low,high] at *

end RootCell


theorem coord_square_bound {u : ℝ} (hu : |u| ≤ 2) : u^2 ≤ 4 := by
  have h := mul_self_le_mul_self (abs_nonneg u) hu
  nlinarith [sq_abs u]

theorem invariant_bounds {u v z V : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hV : 32 ≤ V)
    (h : z^2-u*v*z+u^2+v^2-4=V^2) :
    2*V ≤ |2*z-u*v| ∧ abs (|z| - V) ≤ 3 := by
  have hu2 := coord_square_bound hu
  have hv2 := coord_square_bound hv
  have hrad : (2*z-u*v)^2=4*V^2+(4-u^2)*(4-v^2) := by nlinarith only [h]
  have ht0 : 0 ≤ (4-u^2)*(4-v^2) := mul_nonneg (by linarith) (by linarith)
  have ht1 : (4-u^2)*(4-v^2) ≤ 16 := by
    have hl := mul_le_mul (show 4-u^2 ≤ 4 by nlinarith [sq_nonneg u])
      (show 4-v^2 ≤ 4 by nlinarith [sq_nonneg v]) (show 0 ≤ 4-v^2 by linarith) (by norm_num)
    linarith
  have ha : 2*V ≤ |2*z-u*v| := by
    nlinarith [sq_abs (2*z-u*v),abs_nonneg (2*z-u*v)]
  have hb : |2*z-u*v| ≤ 2*V+2 := by
    nlinarith [sq_abs (2*z-u*v),abs_nonneg (2*z-u*v)]
  have hc := abs_abs_sub_abs_le_abs_sub (2*z) (2*z-u*v)
  rw [show 2*z-(2*z-u*v)=u*v by ring, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_mul] at hc
  have hd : |u| * |v| ≤ 4 := by
    exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨hl,hr⟩ := abs_le.mp (hc.trans hd)
  exact ⟨ha, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem invariant_slope {u v z V dv dz : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2)
    (hV : 32 ≤ V) (hdv : |dv| ≤ 1) (h : z^2-u*v*z+u^2+v^2-4=V^2)
    (hd : (2*z-u*v)*dz = (v+u*dv)*z-2*u-2*v*dv) : |dz| ≤ 3 := by
  obtain ⟨hr,hz⟩ := invariant_bounds hu hv hV h
  have hzu := (abs_le.mp hz).2
  have hp := mul_le_mul hu hdv (abs_nonneg _) (by norm_num)
  have hq := mul_le_mul hv hdv (abs_nonneg _) (by norm_num)
  have ha := abs_add_le v (u*dv)
  rw [abs_mul] at ha
  have hab : |v+u*dv| ≤ 4 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hab (abs_nonneg z)
  have h2 := abs_sub_le ((v+u*dv)*z) 0 (2*u)
  have h3 := abs_sub_le ((v+u*dv)*z-2*u) 0 (2*v*dv)
  have he := congrArg abs hd
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)] at h2 h3 he
  have hl := mul_le_mul_of_nonneg_right hr (abs_nonneg dz)
  have hh : 2*V* |dz| ≤ 6*V := by nlinarith
  exact (mul_le_mul_iff_right₀ (show 0 < 2*V by linarith)).mp (by linarith)

theorem differentiate_invariant {v z : ℝ → ℝ} {u V dv dz : ℝ}
    (hv : HasDerivAt v dv u) (hz : HasDerivAt z dz u)
    (h : ∀ x, z x^2-x*v x*z x + x^2+v x^2-4=V^2) :
    (2*z u-u*v u)*dz=(v u+u*dv)*z u-2*u-2*v u*dv := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have hT := (((((hz.pow 2).sub ((hx.mul hv).mul hz)).add (hx.pow 2)).add
    (hv.pow 2)).sub_const 4)
  have hc : (fun x : ℝ => z x^2 - x*v x*z x + x^2 + v x^2-4) =
      (fun _ : ℝ => V^2) := funext h
  change HasDerivAt (fun x : ℝ => z x^2 - x*v x*z x + x^2 + v x^2-4) _ u at hT
  rw [hc] at hT
  have he := hT.unique (hasDerivAt_const u (V^2))
  simp only [Pi.mul_apply] at he
  push_cast at he
  nlinarith only [he]

theorem sign_on_segment {f : ℝ → ℝ} {a b : ℝ} (hc : Continuous f)
    (hne : ∀ x ∈ uIcc a b, f x ≠ 0) :
    (∀ x ∈ uIcc a b, 0 < f x) ∨ (∀ x ∈ uIcc a b, f x < 0) := by
  have ha := hne a left_mem_uIcc
  rcases lt_or_gt_of_ne ha with h|h
  · right
    intro x hx
    by_contra! hn
    obtain ⟨t,ht,hft⟩ := intermediate_value_uIcc (a:=a) (b:=x) hc.continuousOn
      (mem_uIcc_of_le h.le hn)
    exact hne t (uIcc_subset_uIcc left_mem_uIcc hx ht) hft
  · left
    intro x hx
    by_contra! hn
    obtain ⟨t,ht,hft⟩ := intermediate_value_uIcc (a:=a) (b:=x) hc.continuousOn
      (mem_uIcc_of_ge hn h.le)
    exact hne t (uIcc_subset_uIcc left_mem_uIcc hx ht) hft

structure TraceBand (p : ℝ[X]) where
  a : ℝ
  b : ℝ
  left : p.eval a= -2
  right : p.eval b=2
  noncritical : ∀ x ∈ uIcc a b, p.derivative.eval x ≠ 0

def TraceBand.region {p : ℝ[X]} (B : TraceBand p) := uIcc B.a B.b
def TraceBand.width {p : ℝ[X]} (B : TraceBand p) := |B.b-B.a|

theorem TraceBand.ordered {p : ℝ[X]} (B : TraceBand p) :
    StrictMonoOn (fun x => p.eval x) B.region ∨ StrictAntiOn (fun x => p.eval x) B.region := by
  rcases sign_on_segment p.derivative.continuous B.noncritical with h|h
  · left
    apply strictMonoOn_of_deriv_pos (convex_uIcc _ _) p.continuous.continuousOn
    intro x hx
    rw [(p.hasDerivAt x).deriv]
    exact h x (interior_subset hx)
  · right
    apply strictAntiOn_of_deriv_neg (convex_uIcc _ _) p.continuous.continuousOn
    intro x hx
    rw [(p.hasDerivAt x).deriv]
    exact h x (interior_subset hx)

theorem TraceBand.image_between {p : ℝ[X]} (B : TraceBand p) {l r x : ℝ}
    (hl : l ∈ B.region) (hr : r ∈ B.region) (hx : x ∈ uIcc l r) :
    p.eval x ∈ uIcc (p.eval l) (p.eval r) := by
  have hBx : x ∈ B.region := uIcc_subset_uIcc hl hr hx
  rcases le_total l r with h|h
  · rw [uIcc_of_le h] at hx
    rcases B.ordered with hg|hg
    · exact mem_uIcc_of_le (hg.monotoneOn hl hBx hx.1) (hg.monotoneOn hBx hr hx.2)
    · exact mem_uIcc_of_ge (hg.antitoneOn hBx hr hx.2) (hg.antitoneOn hl hBx hx.1)
  · rw [uIcc_of_ge h] at hx
    rcases B.ordered with hg|hg
    · exact mem_uIcc_of_ge (hg.monotoneOn hr hBx hx.1) (hg.monotoneOn hBx hl hx.2)
    · exact mem_uIcc_of_le (hg.antitoneOn hBx hl hx.2) (hg.antitoneOn hr hBx hx.1)

theorem TraceBand.image {p : ℝ[X]} (B : TraceBand p) :
    (fun x => p.eval x) '' B.region=Icc (-2:ℝ) 2 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    have h := B.image_between (l:=B.a) (r:=B.b) left_mem_uIcc right_mem_uIcc hx
    simpa only [B.left,B.right,uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] using h
  · have h := intermediate_value_uIcc (a:=B.a) (b:=B.b) p.continuous.continuousOn
    simpa only [region,B.left,B.right,uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] using h

theorem TraceBand.restrict_to {p : ℝ[X]} (B : TraceBand p) (l r : ℝ)
    (hl : -2 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2) :
    ∃ a b, a ∈ B.region ∧ b ∈ B.region ∧ p.eval a=l ∧ p.eval b=r ∧
      ∀ x ∈ uIcc a b, p.eval x ∈ Icc l r := by
  have h1 : l ∈ (fun x => p.eval x) '' B.region := B.image.symm ▸ ⟨hl,hlr.trans hr⟩
  have h2 : r ∈ (fun x => p.eval x) '' B.region := B.image.symm ▸ ⟨hl.trans hlr,hr⟩
  obtain ⟨a,ha,he⟩ := h1
  obtain ⟨b,hb,hf⟩ := h2
  change p.eval a = l at he
  change p.eval b = r at hf
  refine ⟨a,b,ha,hb,he,hf,?_⟩
  intro x hx
  have h := B.image_between ha hb hx
  rwa [he,hf,uIcc_of_le hlr] at h

theorem make_subband (p : ℝ[X]) (a b : ℝ)
    (hl : (-2:ℝ) ∈ uIcc (p.eval a) (p.eval b)) (hh : (2:ℝ) ∈ uIcc (p.eval a) (p.eval b))
    (hd : ∀ x ∈ uIcc a b, p.derivative.eval x ≠ 0) :
    ∃ B : TraceBand p, B.region ⊆ uIcc a b := by
  have h := intermediate_value_uIcc (a:=a) (b:=b) p.continuous.continuousOn
  obtain ⟨l,hla,hle⟩ := h hl
  obtain ⟨r,hra,hre⟩ := h hh
  have hsub := uIcc_subset_uIcc hla hra
  exact ⟨⟨l,r,hle,hre,fun x hx => hd x (hsub hx)⟩,hsub⟩

theorem poly_mvt_abs (p : ℝ[X]) {a b : ℝ} (hab : a<b) :
    ∃ x ∈ uIcc a b, |p.derivative.eval x| * |b-a|=|p.eval b-p.eval a| := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
    (fun t => p.derivative.eval t) hab p.continuous.continuousOn (fun t _ => p.hasDerivAt t)
  refine ⟨x,mem_uIcc_of_le hx.1.le hx.2.le,?_⟩
  rw [← abs_mul,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he]

theorem TraceBand.width_mvt {p : ℝ[X]} (B : TraceBand p) :
    ∃ x ∈ B.region, |p.derivative.eval x| * B.width=4 := by
  have hne : B.a ≠ B.b := by intro h; have hn := h ▸ B.left; linarith [B.right]
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨x,hx,he⟩ := poly_mvt_abs p h
    refine ⟨x,hx,?_⟩
    norm_num [width,B.left,B.right] at he ⊢
    exact he
  · obtain ⟨x,hx,he⟩ := poly_mvt_abs p h
    rw [uIcc_comm] at hx
    refine ⟨x,hx,?_⟩
    rw [abs_sub_comm B.a B.b] at he
    norm_num [width,B.left,B.right] at he ⊢
    exact he


namespace Branch
def polyTrace (b : Branch) (p : Polynomial ℝ) : Polynomial ℝ :=
  match b with
  | one => p
  | two => p^2-1
  | three => p^3-2*p

def polyPrev (b : Branch) (p : Polynomial ℝ) : Polynomial ℝ :=
  match b with
  | one => 1
  | two => p
  | three => p^2-1

def childPoly (b : Branch) (u v z : Polynomial ℝ) := z*b.polyTrace u-v*b.polyPrev u

theorem eval_child (b : Branch) (u v z : Polynomial ℝ) (x : ℝ) :
    (b.childPoly u v z).eval x=(z.eval x)*b.trace (u.eval x)-(v.eval x)*b.previous (u.eval x) := by
  cases b <;> simp [childPoly,polyTrace,polyPrev,trace,previous]

theorem deriv_child (b : Branch) (u v z : Polynomial ℝ) (x : ℝ) :
    (b.childPoly u v z).derivative.eval x =
      (z.eval x)*b.slope (u.eval x)*(u.derivative.eval x) +
      (z.derivative.eval x)*b.trace (u.eval x) -
      (v.derivative.eval x)*b.previous (u.eval x) -
      (v.eval x)*b.previousSlope (u.eval x)*(u.derivative.eval x) := by
  cases b <;> simp [childPoly,polyTrace,polyPrev,trace,slope,previous,previousSlope,
    Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

theorem normalized_child (b : Branch) (u v z : Polynomial ℝ) (x : ℝ)
    (h : u.derivative.eval x ≠ 0) :
    (b.childPoly u v z).derivative.eval x/u.derivative.eval x =
      (z.eval x)*b.slope (u.eval x) +
      ((z.derivative.eval x/u.derivative.eval x)*b.trace (u.eval x) -
       (v.derivative.eval x/u.derivative.eval x)*b.previous (u.eval x) -
       (v.eval x)*b.previousSlope (u.eval x)) := by
  rw [deriv_child]
  field_simp
  ring

theorem perturb (b : Branch) {u v dv dz : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2)
    (hdv : |dv| ≤ 1) (hdz : |dz| ≤ 3) :
    |dz*b.trace u-dv*b.previous u-v*b.previousSlope u| ≤ 47 := by
  obtain ⟨hS,hP,hQ⟩ := b.polynomial_bounds hu
  have h1 := mul_le_mul hdz hS (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hdv hP (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul hv hQ (abs_nonneg _) (by norm_num)
  have ha := abs_sub_le (dz*b.trace u) 0 (dv*b.previous u)
  have hb := abs_sub_le (dz*b.trace u-dv*b.previous u) 0 (v*b.previousSlope u)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at ha hb
  linarith
end Branch

def invariantExpr (u v z : Polynomial ℝ) := z^2-u*v*z+u^2+v^2-4

theorem normalized_fricke (u v z : Polynomial ℝ) {V x : ℝ}
    (hinv : invariantExpr u v z=Polynomial.C (V^2))
    (h : u.derivative.eval x ≠ 0) :
    (2*z.eval x-u.eval x*v.eval x)*(z.derivative.eval x/u.derivative.eval x) =
      (v.eval x+u.eval x*(v.derivative.eval x/u.derivative.eval x))*z.eval x -
      2*u.eval x-2*v.eval x*(v.derivative.eval x/u.derivative.eval x) := by
  have hd := congrArg (fun p : Polynomial ℝ => p.derivative.eval x) hinv
  simp [invariantExpr,Polynomial.derivative_pow,Polynomial.derivative_mul] at hd
  field_simp
  nlinarith only [hd]

structure Ladder (V : ℝ) (u v z : Polynomial ℝ) where
  band : TraceBand u
  invariant : invariantExpr u v z=Polynomial.C (V^2)
  small : ∀ x ∈ band.region, |v.eval x| ≤ 2
  previous_slope : ∀ x ∈ band.region, |v.derivative.eval x| ≤ |u.derivative.eval x|

theorem Ladder.bounds {V : ℝ} {u v z : Polynomial ℝ} (L : Ladder V u v z)
    (hV : 32 ≤ V) {x : ℝ} (hx : x ∈ L.band.region) :
    |u.eval x| ≤ 2 ∧ |v.eval x| ≤ 2 ∧ abs (|z.eval x| - V) ≤ 3 ∧
      |v.derivative.eval x/u.derivative.eval x| ≤ 1 ∧
      |z.derivative.eval x/u.derivative.eval x| ≤ 3 := by
  have hu : u.eval x ∈ Icc (-2:ℝ) 2 := by rw [← L.band.image]; exact ⟨x,hx,rfl⟩
  have hU := abs_le.mpr hu
  have hW := L.small x hx
  have h0 := L.band.noncritical x hx
  have hP : |v.derivative.eval x/u.derivative.eval x| ≤ 1 := by
    rw [abs_div,div_le_one (abs_pos.mpr h0)]
    exact L.previous_slope x hx
  have hi := congrArg (fun p : Polynomial ℝ => p.eval x) L.invariant
  simp [invariantExpr] at hi
  have hZ := (invariant_bounds hU hW hV hi).2
  exact ⟨hU,hW,hZ,hP,invariant_slope hU hW hV hP hi (normalized_fricke _ _ _ L.invariant h0)⟩

theorem Ladder.cell_expands {V : ℝ} {u v z : Polynomial ℝ} (L : Ladder V u v z) (c : RootCell)
    (hV : 512 ≤ V) {x : ℝ} (hx : x ∈ L.band.region) (hc : u.eval x ∈ Icc c.low c.high) :
    1 ≤ |(c.family.childPoly u v z).derivative.eval x/u.derivative.eval x| := by
  obtain ⟨hu,hv,hz,hdv,hdz⟩ := L.bounds (by linarith) hx
  have hp := c.family.perturb hu hv hdv hdz
  have hs0 := (c.slope_prev hc.1 hc.2).1
  have hs : 1 ≤ |c.family.slope (u.eval x)| := by
    rcases c.signs.1 with h|h <;> rw [h] at hs0
    · linarith [le_abs_self (c.family.slope (u.eval x))]
    · linarith [neg_le_abs (c.family.slope (u.eval x))]
  rw [Branch.normalized_child _ _ _ _ _ (L.band.noncritical x hx)]
  let p := z.derivative.eval x/u.derivative.eval x*c.family.trace (u.eval x) -
    v.derivative.eval x/u.derivative.eval x*c.family.previous (u.eval x) -
    v.eval x*c.family.previousSlope (u.eval x)
  let g := z.eval x*c.family.slope (u.eval x)
  have hh := abs_sub_le (g+p) 0 p
  rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at hh
  change |g| ≤ |g+p| + |p| at hh
  have hg : 509 ≤ |g| := by
    dsimp [g]
    rw [abs_mul]
    have hzl := (abs_le.mp hz).1
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (z.eval x))]
  change |p| ≤ 47 at hp
  change 1 ≤ |g+p|
  linarith



theorem Ladder.large_sign {V : ℝ} {u v z : Polynomial ℝ} (L : Ladder V u v z) (hV : 512 ≤ V) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ x ∈ L.band.region, V-3 ≤ σ*z.eval x := by
  have hbase (x) (hx : x ∈ L.band.region) : V-3 ≤ |z.eval x| := by
    linarith [(abs_le.mp (L.bounds (by linarith) hx).2.2.1).1]
  have hn (x) (hx : x ∈ L.band.region) : z.eval x ≠ 0 := by
    intro h; have hh := hbase x hx; rw [h,abs_zero] at hh; linarith
  rcases sign_on_segment z.continuous hn with hp|hp
  · refine ⟨1,Or.inl rfl,?_⟩
    intro x hx
    simpa only [one_mul,abs_of_pos (hp x hx)] using hbase x hx
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro x hx
    simpa only [neg_one_mul,abs_of_neg (hp x hx)] using hbase x hx

def RootCell.factor : RootCell → ℝ
  | .single => 1
  | .twoLeft | .twoRight | .threeCenter => 2
  | .threeLeft | .threeRight => 4

theorem RootCell.multiplier_eq (c : RootCell) {u : ℝ} (h : u ∈ Icc c.low c.high) :
    c.family.multiplier u=c.factor := by
  obtain ⟨hl,hh⟩ := h
  cases c <;> norm_num [RootCell.family,RootCell.low,RootCell.high,RootCell.factor,
    Branch.multiplier] at *
  all_goals first | exact abs_le.mpr ⟨by linarith,by linarith⟩ | linarith [le_abs_self u,neg_le_abs u]

theorem Ladder.child_band {V : ℝ} {u v z : Polynomial ℝ} (L : Ladder V u v z) (c : RootCell)
    (hV : 512 ≤ V) :
    ∃ B : TraceBand (c.family.childPoly u v z), B.region ⊆ L.band.region ∧
      (∀ x ∈ B.region, u.eval x ∈ Icc c.low c.high) ∧
      ∀ x ∈ B.region, abs (|(c.family.childPoly u v z).derivative.eval x/u.derivative.eval x|
                             -c.factor*V) ≤ 100 := by
  let g := c.family.childPoly u v z
  obtain ⟨σ,hσ,hz⟩ := L.large_sign hV
  obtain ⟨hl,hc,hh,_,_⟩ := c.endpoints
  obtain ⟨a,b,ha,hb,hea,heb,hcell⟩ := L.band.restrict_to c.low c.high hl hc.le hh
  have hsub : uIcc a b ⊆ L.band.region := uIcc_subset_uIcc ha hb
  have hga : (σ*c.sense)*g.eval a < -2 := by
    dsimp [g]
    rw [Branch.eval_child,hea]
    exact c.child_at_low hσ (hz a ha) hV (L.small a ha)
  have hgb : 2 < (σ*c.sense)*g.eval b := by
    dsimp [g]
    rw [Branch.eval_child,heb]
    exact c.child_at_high hσ (hz b hb) hV (L.small b hb)
  have hcover : Icc (-2:ℝ) 2 ⊆ uIcc (g.eval a) (g.eval b) := by
    rintro t ⟨htl,hth⟩
    rcases hσ with e|e <;> rcases c.signs.1 with f|f <;> rw [e,f] at hga hgb <;>
      first | apply mem_uIcc_of_le <;> linarith | apply mem_uIcc_of_ge <;> linarith
  have hn (x) (hx : x ∈ uIcc a b) : g.derivative.eval x ≠ 0 := by
    have h := L.cell_expands c hV (hsub hx) (hcell x hx)
    change 1 ≤ |g.derivative.eval x/u.derivative.eval x| at h
    intro he
    norm_num [he] at h
  obtain ⟨B,hB⟩ := make_subband g a b (hcover ⟨le_rfl,by norm_num⟩)
    (hcover ⟨by norm_num,le_rfl⟩) hn
  refine ⟨B,hB.trans hsub,fun x hx => hcell x (hB hx),?_⟩
  intro x hx
  have hparent := hsub (hB hx)
  obtain ⟨hu,hv,hz0,hdv,hdz⟩ := L.bounds (by linarith) hparent
  have hchild : g.eval x ∈ Icc (-2:ℝ) 2 := by rw [← B.image]; exact ⟨x,hx,rfl⟩
  have hsmall : |z.eval x*c.family.trace (u.eval x)-v.eval x*c.family.previous (u.eval x)| ≤ 2 := by
    rw [← c.family.eval_child]
    exact abs_le.mpr hchild
  rw [c.family.normalized_child _ _ _ _ (L.band.noncritical x hparent),
    ← c.multiplier_eq (hcell x (hB hx))]
  exact c.family.uniform_step hu hv hdv hdz hz0 hsmall

theorem Ladder.child {V : ℝ} {u v z : Polynomial ℝ} (L : Ladder V u v z) (c : RootCell) (hV : 512 ≤ V)
    (Z : Polynomial ℝ) (hinv : invariantExpr (c.family.childPoly u v z) u Z=Polynomial.C (V^2)) :
    ∃ R : Ladder V (c.family.childPoly u v z) u Z, R.band.region ⊆ L.band.region ∧
      (∀ x ∈ R.band.region, u.eval x ∈ Icc c.low c.high) ∧
      ∀ x ∈ R.band.region, abs (|(c.family.childPoly u v z).derivative.eval x/u.derivative.eval x|
                                -c.factor*V) ≤ 100 := by
  obtain ⟨B,hB,hcell,hstep⟩ := L.child_band c hV
  let R : Ladder V (c.family.childPoly u v z) u Z := {
    band := B
    invariant := hinv
    small := fun x hx => (L.bounds (by linarith) (hB hx)).1
    previous_slope := by
      intro x hx
      have h := L.cell_expands c hV (hB hx) (hcell x hx)
      rwa [abs_div,one_le_div (abs_pos.mpr (L.band.noncritical x (hB hx)))] at h
  }
  exact ⟨R,hB,hcell,hstep⟩


inductive Digit
  | one | two
  deriving DecidableEq

def Digit.value : Digit → ℕ
  | .one => 1
  | .two => 2

structure BandCount where
  i : ℕ
  ii : ℕ
  iii : ℕ
  deriving DecidableEq

def BandCount.period (n : BandCount) : ℕ := n.ii+n.iii

def BandCount.step (n : BandCount) : Digit → BandCount
  | .one => ⟨2*n.ii+n.iii,n.i,n.ii⟩
  | .two => ⟨3*n.ii+2*n.iii,n.i,2*n.ii+n.iii⟩

theorem BandCount.next_balance (n : BandCount) (a : Digit) :
    (n.step a).i = (n.step a).iii+n.period := by
  cases a <;> simp [step,period] <;> omega

theorem BandCount.next_period (n : BandCount) (a : Digit) {q : ℕ} (h : n.i=n.iii+q) :
    (n.step a).period = a.value*n.period+q := by
  cases a <;> simp [step,period,Digit.value] <;> omega

theorem cover_by_degree {I : Type*} [Fintype I] (B : I → Set ℝ)
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (p : ℝ[X]) (hnc : ∀ c, p ≠ C c) (hd : p.natDegree ≤ Fintype.card I)
    (K : Set ℝ) (hon : ∀ i t, t ∈ K → ∃ y ∈ B i, p.eval y=t)
    {x : ℝ} (hx : p.eval x ∈ K) : ∃ i, x ∈ B i := by
  classical
  let t := p.eval x
  let Q := p-C t
  have hQ : Q ≠ 0 := sub_ne_zero.mpr (hnc _)
  choose y hy hpy using fun i => hon i t hx
  have hi : Function.Injective y := by
    intro i j he
    by_contra hij
    exact Set.disjoint_left.mp (hdis hij) (hy i) (he ▸ hy j)
  let F := Finset.univ.image y
  have hF : F.card = Fintype.card I := by simp [F,Finset.card_image_of_injective _ hi]
  have hdeg : Q.natDegree ≤ F.card := by
    rw [hF]
    exact (p.natDegree_sub_le (C t)).trans (by simpa using hd)
  have hall : ∀ z ∈ F, Q.eval z=0 := by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := Finset.mem_image.mp hz
    rw [← hiz]
    simp [Q,hpy]
  have hroots := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hall hdeg hQ
  have hxr : x ∈ Q.roots := (Polynomial.mem_roots hQ).mpr (by simp [Polynomial.IsRoot,Q,t])
  rw [hroots] at hxr
  obtain ⟨i,_,hix⟩ := Finset.mem_image.mp (show x ∈ F from hxr)
  exact ⟨i,hix ▸ hy i⟩

structure TraceTriple where
  x : ℝ
  y : ℝ
  z : ℝ

def TraceTriple.invariant (t : TraceTriple) := t.x^2+t.y^2+t.z^2-t.x*t.y*t.z-4

def TraceTriple.step (t : TraceTriple) : Digit → TraceTriple
  | .one => ⟨t.z,t.x,t.x*t.z-t.y⟩
  | .two => ⟨t.x*t.z-t.y,t.x,(t.x^2-1)*t.z-t.x*t.y⟩

theorem TraceTriple.step_invariant (t : TraceTriple) (a : Digit) :
    (t.step a).invariant=t.invariant := by
  cases a <;> simp [step,invariant] <;> ring

def initialTriple (e V : ℝ) : TraceTriple := ⟨e,2,e-V⟩
theorem initial_invariant (e V : ℝ) : (initialTriple e V).invariant=V^2 := by
  simp [initialTriple,TraceTriple.invariant]
  ring

def TraceTriple.other (t : TraceTriple) := t.x*t.y-t.z

theorem typeII_one (t : TraceTriple) :
    (t.step .one).x = t.x*t.y-t.other ∧
    (t.step .one).z = (t.x^2-1)*t.y-t.x*t.other := by
  constructor <;> simp [TraceTriple.step,TraceTriple.other] <;> ring

theorem typeII_two (t : TraceTriple) :
    (t.step .two).x = (t.x^2-1)*t.y-t.x*t.other ∧
    (t.step .two).z = (t.x^3-2*t.x)*t.y-(t.x^2-1)*t.other := by
  constructor <;> simp [TraceTriple.step,TraceTriple.other] <;> ring

theorem typeI_one (t : TraceTriple) : (t.step .one).x = t.z ∧ (t.step .one).other = t.y := by
  simp [TraceTriple.step,TraceTriple.other]
  ring

theorem typeI_two (t : TraceTriple) :
    (t.step .two).x = t.z*t.x-t.y ∧ (t.step .two).other = t.z := by
  constructor <;> simp [TraceTriple.step,TraceTriple.other] <;> ring


inductive Kind | i | ii | iii
  deriving DecidableEq

inductive Arrow | iII | iiI | iiIII | iiiI | iiiIII
  deriving DecidableEq

def Arrow.src : Arrow → Kind
  | .iII => .i
  | .iiI | .iiIII => .ii
  | .iiiI | .iiiIII => .iii

def Arrow.dst : Arrow → Kind
  | .iII => .ii
  | .iiI | .iiiI => .i
  | .iiIII | .iiiIII => .iii

structure PolynomialTriple where
  x : Polynomial ℝ
  y : Polynomial ℝ
  z : Polynomial ℝ

def PolynomialTriple.next (t : PolynomialTriple) : Digit → PolynomialTriple
  | .one => ⟨t.z,t.x,t.x*t.z-t.y⟩
  | .two => ⟨t.x*t.z-t.y,t.x,t.x*(t.x*t.z-t.y)-t.z⟩

def PolynomialTriple.base (V : ℝ) : PolynomialTriple :=
  ⟨Polynomial.X,Polynomial.C 2,Polynomial.X-Polynomial.C V⟩

def Kind.gen (k : Kind) (t : PolynomialTriple) := match k with
  | .i => t.z
  | .ii | .iii => t.x

def Kind.prev (k : Kind) (t : PolynomialTriple) := match k with
  | .i | .iii => t.y
  | .ii => t.x*t.y-t.z

def Kind.large (k : Kind) (t : PolynomialTriple) := match k with
  | .i => t.x
  | .ii => t.y
  | .iii => t.z

def Arrow.options : Arrow → Digit → List (Option RootCell)
  | .iII,.one => [none]
  | .iII,.two | .iiIII,.one | .iiiI,.one | .iiiIII,.two => [some .single]
  | .iiI,.one | .iiIII,.two | .iiiI,.two => [some .twoLeft,some .twoRight]
  | .iiI,.two => [some .threeLeft,some .threeCenter,some .threeRight]
  | .iiiIII,.one => []

theorem PolynomialTriple.invariant_next (t : PolynomialTriple) (d : Digit) :
    invariantExpr (t.next d).x (t.next d).y (t.next d).z=invariantExpr t.x t.y t.z := by
  cases d <;> simp [next,invariantExpr] <;> ring

theorem Kind.invariant_coords (k : Kind) (t : PolynomialTriple) :
    invariantExpr (k.gen t) (k.prev t) (k.large t)=invariantExpr t.x t.y t.z := by
  cases k <;> simp [gen,prev,large,invariantExpr] <;> ring

theorem PolynomialTriple.invariant_base (V : ℝ) :
    invariantExpr (base V).x (base V).y (base V).z=Polynomial.C (V^2) := by
  simp [base,invariantExpr,map_pow,Polynomial.C_ofNat]
  ring

theorem Arrow.coordinates (a : Arrow) (d : Digit) (c : RootCell) (t : PolynomialTriple)
    (h : some c ∈ a.options d) :
    a.dst.gen (t.next d)=c.family.childPoly (a.src.gen t) (a.src.prev t) (a.src.large t) ∧
    a.dst.prev (t.next d)=a.src.gen t := by
  cases a <;> cases d <;> cases c <;>
    simp_all [options,src,dst,Kind.gen,Kind.prev,Kind.large,PolynomialTriple.next,RootCell.family,
      Branch.childPoly,Branch.polyTrace,Branch.polyPrev]
  all_goals first | exact ⟨by ring,by ring⟩ | ring

theorem duplicate_coords (t : PolynomialTriple) :
    Kind.ii.gen (t.next .one)=Kind.i.gen t ∧ Kind.ii.prev (t.next .one)=Kind.i.prev t ∧
      Kind.ii.large (t.next .one)=Kind.i.large t := by
  simp [Kind.gen,Kind.prev,Kind.large,PolynomialTriple.next]
  ring

theorem genuine_child_ladder {t : PolynomialTriple} {V : ℝ} (a : Arrow) (d : Digit) (c : RootCell)
    (h : some c ∈ a.options d) (hV : 512 ≤ V) (L : Ladder V (a.src.gen t) (a.src.prev t) (a.src.large t)) :
    ∃ R : Ladder V (a.dst.gen (t.next d)) (a.dst.prev (t.next d)) (a.dst.large (t.next d)),
      R.band.region ⊆ L.band.region ∧ (∀ x ∈ R.band.region, (a.src.gen t).eval x ∈ Icc c.low c.high) ∧
      ∀ x ∈ R.band.region, abs (|(a.dst.gen (t.next d)).derivative.eval x/(a.src.gen t).derivative.eval x|
                                  -c.factor*V) ≤ 100 := by
  obtain ⟨hg,hp⟩ := a.coordinates d c t h
  have hi := L.invariant
  rw [Kind.invariant_coords] at hi
  have hh : invariantExpr (a.dst.gen (t.next d)) (a.dst.prev (t.next d)) (a.dst.large (t.next d))=
    Polynomial.C (V^2) := by rw [Kind.invariant_coords,PolynomialTriple.invariant_next,hi]
  rw [hg,hp] at hh ⊢
  exact L.child c hV _ hh

structure PolyDegrees (t : PolynomialTriple) (n prev : ℕ) : Prop where
  pos : 0<n
  xmonic : t.x.Monic
  xdeg : t.x.natDegree=n
  zmonic : t.z.Monic
  zdeg : t.z.natDegree=n+prev
  ydeg : t.y.natDegree ≤ prev

theorem monic_product_sub {p q r : Polynomial ℝ} (hp : p.Monic) (hq : q.Monic)
    (hd : r.natDegree < p.natDegree+q.natDegree) :
    (p*q-r).Monic ∧ (p*q-r).natDegree=p.natDegree+q.natDegree := by
  have h := hp.natDegree_mul hq
  have h0 : r.natDegree < (p*q).natDegree := h.symm ▸ hd
  exact ⟨(hp.mul hq).sub_of_left (Polynomial.degree_lt_degree h0),
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt h0).trans h⟩

theorem PolyDegrees.next {t : PolynomialTriple} {n p : ℕ} (h : PolyDegrees t n p) (d : Digit) :
    PolyDegrees (t.next d) (d.value*n+p) n := by
  have hg := monic_product_sub (r:=t.y) h.xmonic h.zmonic (by
    rw [h.xdeg,h.zdeg]; have := h.pos; have := h.ydeg; omega)
  have hdg : (t.x*t.z-t.y).natDegree=n+(n+p) := by rw [hg.2,h.xdeg,h.zdeg]
  cases d with
  | one =>
    simp only [PolynomialTriple.next,Digit.value,one_mul]
    exact ⟨by have := h.pos; omega,h.zmonic,h.zdeg,hg.1,by rw [hdg]; omega,h.xdeg.le⟩
  | two =>
    have hnew := monic_product_sub (r:=t.z) h.xmonic hg.1 (by
      rw [hdg,h.xdeg,h.zdeg]; have := h.pos; omega)
    simp only [PolynomialTriple.next,Digit.value]
    exact ⟨by have := h.pos; omega,hg.1,by rw [hdg]; omega,hnew.1,
      by rw [hnew.2,hdg,h.xdeg]; omega,h.xdeg.le⟩

theorem degrees_base (V : ℝ) : PolyDegrees (PolynomialTriple.base V) 1 0 := by
  refine ⟨by decide,Polynomial.monic_X,Polynomial.natDegree_X,?_,?_,?_⟩
  · exact Polynomial.monic_X_sub_C V
  · simp [PolynomialTriple.base]
  · simp [PolynomialTriple.base]


def childTable : Kind → Digit → List (Arrow × Option RootCell)
  | .i,.one => [(.iII,none)]
  | .i,.two => [(.iII,some .single)]
  | .ii,.one => [(.iiI,some .twoLeft),(.iiI,some .twoRight),(.iiIII,some .single)]
  | .ii,.two => [(.iiI,some .threeLeft),(.iiI,some .threeCenter),(.iiI,some .threeRight),
      (.iiIII,some .twoLeft),(.iiIII,some .twoRight)]
  | .iii,.one => [(.iiiI,some .single)]
  | .iii,.two => [(.iiiI,some .twoLeft),(.iiiI,some .twoRight),(.iiiIII,some .single)]

abbrev Kid (k : Kind) (d : Digit) := Fin (childTable k d).length
def kidCode {k : Kind} {d : Digit} (j : Kid k d) := (childTable k d)[j.val]
def kidTag {k : Kind} {d : Digit} (j : Kid k d) := (kidCode j).1.dst

theorem kid_admissible (k : Kind) (d : Digit) (j : Kid k d) :
    (kidCode j).1.src=k ∧ (kidCode j).2 ∈ (kidCode j).1.options d := by
  cases k <;> cases d <;> fin_cases j <;> decide

theorem kid_duplicate (k : Kind) (d : Digit) (j : Kid k d) (h : (kidCode j).2=none) :
    k=Kind.i ∧ d=Digit.one ∧ (kidCode j).1=Arrow.iII := by
  revert h
  cases k <;> cases d <;> fin_cases j <;> decide

theorem kid_siblings (k : Kind) (d : Digit) (i j : Kid k d) (h : i ≠ j) :
    ∃ c e : RootCell, (kidCode i).2=some c ∧ (kidCode j).2=some e ∧ c ≠ e ∧
      ¬(c=.single ∧ e=.threeCenter) ∧ ¬(e=.single ∧ c=.threeCenter) := by
  cases k <;> cases d <;> fin_cases i <;> fin_cases j <;> first
  | exact (h rfl).elim
  | refine ⟨_,_,rfl,rfl,by decide,by decide,by decide⟩

def childCount (k : Kind) (d : Digit) (t : Kind) : ℕ :=
  ∑ j : Kid k d, if kidTag j=t then 1 else 0

theorem child_count_formula (k : Kind) (d : Digit) :
    ⟨childCount k d .i,childCount k d .ii,childCount k d .iii⟩=
    BandCount.step (match k with
      | .i => ⟨1,0,0⟩ | .ii => ⟨0,1,0⟩ | .iii => ⟨0,0,1⟩) d := by
  cases k <;> cases d <;> decide

def multiplicities : Kind → Digit → BandCount
  | .i,.one | .i,.two => ⟨0,1,0⟩
  | .ii,.one => ⟨2,0,1⟩
  | .ii,.two => ⟨3,0,2⟩
  | .iii,.one => ⟨1,0,0⟩
  | .iii,.two => ⟨2,0,1⟩

theorem childCount_value (k : Kind) (d : Digit) (j : Kind) :
    childCount k d j=(match j with
      | .i => (multiplicities k d).i
      | .ii => (multiplicities k d).ii
      | .iii => (multiplicities k d).iii) := by
  cases k <;> cases d <;> cases j <;> decide

structure LayerShape where
  Index : Type
  finiteIndex : Fintype Index
  tag : Index → Kind

instance layerIndexFintype (S : LayerShape) : Fintype S.Index := S.finiteIndex

def LayerShape.base : LayerShape := ⟨Bool,inferInstance,fun i => if i then .iii else .i⟩

def LayerShape.next (S : LayerShape) (d : Digit) : LayerShape :=
  ⟨Σ i : S.Index, Kid (S.tag i) d,inferInstance,fun j => kidTag j.2⟩

def LayerShape.number (S : LayerShape) (t : Kind) : ℕ := ∑ i : S.Index, if S.tag i=t then 1 else 0

def LayerShape.counts (S : LayerShape) : BandCount := ⟨S.number .i,S.number .ii,S.number .iii⟩

theorem LayerShape.number_next (S : LayerShape) (d : Digit) (t : Kind) :
    (S.next d).number t=S.number .i*childCount .i d t+S.number .ii*childCount .ii d t+
      S.number .iii*childCount .iii d t := by
  classical
  change (∑ j : (Σ i : S.Index,Kid (S.tag i) d), if kidTag j.2=t then 1 else 0)=_
  rw [Fintype.sum_sigma]
  unfold number
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change childCount (S.tag i) d t=_
  cases h : S.tag i <;> simp

theorem LayerShape.counts_next (S : LayerShape) (d : Digit) :
    (S.next d).counts=S.counts.step d := by
  have hi := S.number_next d .i
  have hj := S.number_next d .ii
  have hh := S.number_next d .iii
  cases d <;> unfold counts BandCount.step <;> congr 1 <;>
    simp only [hi,hj,hh] <;>
    simp [childCount_value,multiplicities] <;> ring

theorem LayerShape.counts_base : base.counts=⟨1,0,1⟩ := by decide


def EdgeBounds (V : ℝ) (u g : ℝ[X]) (P Q : Set ℝ) (o : Option RootCell) : Prop :=
  Q ⊆ P ∧ match o with
    | none => Q=P ∧ g=u
    | some c => (∀ x ∈ Q, u.eval x ∈ Icc c.low c.high) ∧
        ∀ x ∈ Q, abs (|g.derivative.eval x/u.derivative.eval x|-c.factor*V) ≤ 100

theorem edge_ladder {V : ℝ} {t : PolynomialTriple} {k l : Kind} (a : Arrow) (d : Digit)
    (o : Option RootCell) (hs : a.src=k) (ht : a.dst=l) (ho : o ∈ a.options d)
    (hV : 512 ≤ V) (L : Ladder V (k.gen t) (k.prev t) (k.large t)) :
    ∃ R : Ladder V (l.gen (t.next d)) (l.prev (t.next d)) (l.large (t.next d)),
      EdgeBounds V (k.gen t) (l.gen (t.next d)) L.band.region R.band.region o := by
  subst k
  subst l
  cases o with
  | some c =>
    obtain ⟨R,hP,hc,hd⟩ := genuine_child_ladder a d c ho hV L
    exact ⟨R,hP,hc,hd⟩
  | none =>
    have he : a=.iII ∧ d=.one := by cases a <;> cases d <;> simp_all [Arrow.options]
    obtain ⟨rfl,rfl⟩ := he
    have hp := (duplicate_coords t).2.1
    let R : Ladder V (Kind.ii.gen (t.next .one)) (Kind.ii.prev (t.next .one)) (Kind.ii.large (t.next .one)) := {
      band := L.band
      invariant := by rw [hp]; exact L.invariant
      small := by rw [hp]; exact L.small
      previous_slope := by rw [hp]; exact L.previous_slope
    }
    exact ⟨R,Subset.rfl,rfl,rfl⟩

structure LayerGeometry (S : LayerShape) (V : ℝ) (t : PolynomialTriple) where
  chart (i : S.Index) : Ladder V ((S.tag i).gen t) ((S.tag i).prev t) ((S.tag i).large t)
  disj : Pairwise fun i j => Disjoint (chart i).band.region (chart j).band.region

namespace LayerGeometry
variable {S : LayerShape} {V : ℝ} {t : PolynomialTriple}

theorem child_exists (G : LayerGeometry S V t) (hV : 512 ≤ V) (d : Digit)
    (i : S.Index) (j : Kid (S.tag i) d) :
    ∃ R : Ladder V ((kidTag j).gen (t.next d)) ((kidTag j).prev (t.next d)) ((kidTag j).large (t.next d)),
      EdgeBounds V ((S.tag i).gen t) ((kidTag j).gen (t.next d))
        (G.chart i).band.region R.band.region (kidCode j).2 :=
  edge_ladder (kidCode j).1 d (kidCode j).2 (kid_admissible _ _ j).1 rfl
    (kid_admissible _ _ j).2 hV (G.chart i)

def kidChart (G : LayerGeometry S V t) (hV : 512 ≤ V) (d : Digit)
    (i : S.Index) (j : Kid (S.tag i) d) := (G.child_exists hV d i j).choose

theorem kid_bounds (G : LayerGeometry S V t) (hV : 512 ≤ V) (d : Digit)
    (i : S.Index) (j : Kid (S.tag i) d) :
    EdgeBounds V ((S.tag i).gen t) ((kidTag j).gen (t.next d)) (G.chart i).band.region
      (G.kidChart hV d i j).band.region (kidCode j).2 :=
  (G.child_exists hV d i j).choose_spec

def next (G : LayerGeometry S V t) (hV : 512 ≤ V) (d : Digit) : LayerGeometry (S.next d) V (t.next d) where
  chart j := G.kidChart hV d j.1 j.2
  disj := by
    intro ⟨i,j⟩ ⟨i',j'⟩ h
    change Disjoint (G.kidChart hV d i j).band.region (G.kidChart hV d i' j').band.region
    by_cases hi : i=i'
    · subst i'
      have hn : j ≠ j' := fun he => h (congrArg (Sigma.mk i) he)
      obtain ⟨c,e,hc,he,hce,h1,h2⟩ := kid_siblings _ d j j' hn
      have hx := (G.kid_bounds hV d i j).2
      have hy := (G.kid_bounds hV d i j').2
      rw [hc] at hx
      rw [he] at hy
      apply Set.disjoint_left.mpr
      intro x hx' hy'
      obtain ⟨hx0,hx1⟩ := hx.1 x hx'
      obtain ⟨hy0,hy1⟩ := hy.1 x hy'
      rcases RootCell.separated hce h1 (fun ⟨h3,h4⟩ => h2 ⟨h4,h3⟩) with hl|hl <;> linarith
    · exact (G.disj hi).mono (G.kid_bounds hV d i j).1 (G.kid_bounds hV d i' j').1

def baseLadder (V : ℝ) (i : Bool) :
    Ladder V ((LayerShape.base.tag i).gen (PolynomialTriple.base V))
      ((LayerShape.base.tag i).prev (PolynomialTriple.base V))
      ((LayerShape.base.tag i).large (PolynomialTriple.base V)) := by
  cases i with
  | false =>
    refine ⟨⟨V-2,V+2,?_,?_,?_⟩,?_,?_,?_⟩
    · simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · intro x _; simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · rw [Kind.invariant_coords,PolynomialTriple.invariant_base]
    · intro x _; change |(C (2:ℝ)).eval x| ≤ 2; norm_num
    · intro x _; simp [LayerShape.base,Kind.prev,Kind.gen,PolynomialTriple.base]
  | true =>
    refine ⟨⟨-2,2,?_,?_,?_⟩,?_,?_,?_⟩
    · simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · intro x _; simp [LayerShape.base,Kind.gen,PolynomialTriple.base]
    · rw [Kind.invariant_coords,PolynomialTriple.invariant_base]
    · intro x _; change |(C (2:ℝ)).eval x| ≤ 2; norm_num
    · intro x _; simp [LayerShape.base,Kind.prev,Kind.gen,PolynomialTriple.base]

def base (V : ℝ) (hV : 512 ≤ V) : LayerGeometry LayerShape.base V (PolynomialTriple.base V) where
  chart := baseLadder V
  disj := by
    have hh : Disjoint (uIcc (V-2) (V+2)) (uIcc (-2:ℝ) 2) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rw [uIcc_of_le (by linarith : V-2 ≤ V+2)] at hx
      rw [uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hy
      linarith [hx.1,hy.2]
    intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | exact hh | exact hh.symm

theorem nonI_card (S : LayerShape) :
    Fintype.card {i : S.Index // S.tag i ≠ Kind.i}=S.counts.period := by
  classical
  rw [Fintype.card_subtype]
  change _=(∑ i : S.Index, if S.tag i=.ii then 1 else 0)+(∑ i : S.Index, if S.tag i=.iii then 1 else 0)
  rw [← Finset.sum_add_distrib,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases h : S.tag i <;> simp

theorem covers (G : LayerGeometry S V t) (q p : ℕ) (deg : PolyDegrees t q p)
    (hcard : S.counts.period=q) {x : ℝ} (hx : t.x.eval x ∈ Icc (-2:ℝ) 2) :
    ∃ i : S.Index, S.tag i ≠ Kind.i ∧ x ∈ (G.chart i).band.region := by
  let I := {i : S.Index // S.tag i ≠ Kind.i}
  have hgen (i : I) : (S.tag i.val).gen t=t.x := by
    have hi := i.property
    cases h : S.tag i.val <;> simp_all [Kind.gen]
  have hi := cover_by_degree (I:=I) (fun i => (G.chart i.val).band.region)
    (fun i j h => G.disj (fun he => h (Subtype.ext he))) t.x
    (fun c he => by have hd := deg.xdeg; rw [he,Polynomial.natDegree_C] at hd; have := deg.pos; omega)
    (by rw [deg.xdeg,nonI_card,hcard]) (Icc (-2:ℝ) 2)
  obtain ⟨i,hx'⟩ := hi (fun i y hy => by
    rw [← (G.chart i.val).band.image] at hy
    obtain ⟨z,hz,he⟩ := hy
    use z,hz
    simpa only [hgen i] using he) hx
  exact ⟨i.val,i.property,hx'⟩
end LayerGeometry


def signedAdjacency : Matrix (Fin 6) (Fin 6) ℕ :=
  !![0,1,0,0,0,0;
     1,0,0,1,0,1;
     1,0,0,0,0,0;
     0,0,0,0,1,0;
     1,0,1,1,0,0;
     0,0,0,1,0,0]

def walkRow (A : Matrix (Fin 6) (Fin 6) ℕ) (v : Fin 6 → ℕ) (j : Fin 6) : ℕ :=
  ∑ i, v i*A i j

def reachable : ℕ → Fin 6 → Fin 6 → Bool
  | 0,i,j => decide (i=j)
  | n+1,i,j => (List.finRange 6).any (fun k => decide (0 < signedAdjacency k j) && reachable n i k)

theorem reachable_iff {n : ℕ} {i j : Fin 6} : reachable n i j=true ↔ 0<(signedAdjacency^n) i j := by
  induction n generalizing i j with
  | zero => simp [reachable,Matrix.one_apply]; split <;> simp_all
  | succ n ih =>
    simp only [reachable,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      decide_eq_true_eq,ih,pow_succ,Matrix.mul_apply]
    simp only [Finset.sum_pos_iff,Finset.mem_univ,true_and,Nat.pos_iff_ne_zero,mul_ne_zero_iff,and_comm]

theorem seven_paths (i j : Fin 6) : 0<(signedAdjacency^7) i j := by
  apply reachable_iff.mp
  have h : ∀ i j : Fin 6, reachable 7 i j=true := by decide
  exact h _ _


def Branch.earlier (b : Branch) (u : ℝ) : ℝ :=
  match b with
  | .one => 0
  | .two => 1
  | .three => u

def Branch.largePrevious (b : Branch) (u v z : ℝ) := z*b.previous u-v*b.earlier u

theorem Branch.earlier_bound (b : Branch) {u : ℝ} (hu : |u| ≤ 2) : |b.earlier u| ≤ 2 := by
  cases b <;> simp_all [earlier] <;> norm_num

theorem RootCell.predecessor_sign (c : RootCell) {u v z σ V : ℝ}
    (hV : 512 ≤ V) (hσ : σ=1 ∨ σ= -1) (hz : V-3 ≤ σ*z) (hv : |v| ≤ 2)
    (hc : u ∈ Icc c.low c.high) :
    200 ≤ (σ*c.prevSense)*c.family.largePrevious u v z := by
  have hsmall : |u| ≤ 2 := abs_le.mpr ⟨c.endpoints.1.trans hc.1,hc.2.trans c.endpoints.2.2.1⟩
  have hp := (c.slope_prev hc.1 hc.2).2
  have hh := mul_le_mul (show (509:ℝ) ≤ σ*z by linarith) hp (by norm_num) (by linarith)
  have hb : |v*c.family.earlier u| ≤ 6 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hv (c.family.earlier_bound hsmall) (abs_nonneg _) (by norm_num)]
  have herr := (abs_le.mp (signed_perturb hσ c.signs.2 hb)).2
  unfold Branch.largePrevious
  nlinarith only [hh,herr]

theorem RootCell.successor_sign (c : RootCell) {u v z σ V g : ℝ}
    (hV : 512 ≤ V) (hσ : σ=1 ∨ σ= -1) (hz : V-3 ≤ σ*z) (hv : |v| ≤ 2)
    (hc : u ∈ Icc c.low c.high) (hg : |g| ≤ 2) :
    0 < -(σ*c.prevSense)*(u*g-c.family.largePrevious u v z) := by
  have hsmall : |u| ≤ 2 := abs_le.mpr ⟨c.endpoints.1.trans hc.1,hc.2.trans c.endpoints.2.2.1⟩
  have hb : |u*g| ≤ 6 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hsmall hg (abs_nonneg _) (by norm_num)]
  have hh := (abs_le.mp (signed_perturb hσ c.signs.2 hb)).2
  nlinarith only [c.predecessor_sign hV hσ hz hv hc,hh]

theorem Branch.prev_lipschitz (b : Branch) {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    |b.previous u-b.previous v| ≤ 4 * |u-v| := by
  cases b with
  | one => simp [previous,abs_nonneg]
  | two => change |u-v| ≤ 4 * |u-v|; linarith [abs_nonneg (u-v)]
  | three =>
    change |u^2-1-(v^2-1)| ≤ 4 * |u-v|
    rw [show u^2-1-(v^2-1)=(u+v)*(u-v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le u v]) (abs_nonneg _)

theorem Branch.trace_hasDeriv (b : Branch) (x : ℝ) : HasDerivAt b.trace (b.slope x) x := by
  cases b with
  | one => exact hasDerivAt_id x
  | two =>
    have h : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    exact h.sub_const 1
  | three =>
    have h : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    exact h.sub (hasDerivAt_const_mul 2)

theorem RootCell.trace_separates (c : RootCell) {u U : ℝ}
    (hu : u ∈ Icc c.low c.high) (hU : U ∈ Icc c.low c.high) :
    |u-U| ≤ |c.family.trace u-c.family.trace U| := by
  wlog hle : u ≤ U generalizing u U
  · rw [abs_sub_comm u U,abs_sub_comm (c.family.trace u) (c.family.trace U)]
    exact this hU hu (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl|hlt
  · simp
  have hc : Continuous c.family.trace := continuous_iff_continuousAt.mpr
    (fun x => (c.family.trace_hasDeriv x).continuousAt)
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope c.family.trace c.family.slope hlt hc.continuousOn
    (fun w _ => c.family.trace_hasDeriv w)
  have h := (c.slope_prev (hu.1.trans hw.1.le) (hw.2.le.trans hU.2)).1
  have h2 : 1 ≤ |c.family.slope w| := by
    rcases c.signs.1 with ha|ha <;> rw [ha] at h
    · linarith [le_abs_self (c.family.slope w)]
    · linarith [neg_le_abs (c.family.slope w)]
  have h3 := congrArg abs ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he)
  rw [abs_mul,abs_sub_comm U u,abs_sub_comm (c.family.trace U)] at h3
  rw [← h3]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (abs_nonneg (u-U))


def boolSign (b : Bool) : ℝ := if b then 1 else -1
def RootCell.prevPositive : RootCell → Bool
  | .twoLeft | .threeCenter => false
  | _ => true

theorem boolSign_pm (b : Bool) : boolSign b=1 ∨ boolSign b= -1 := by cases b <;> simp [boolSign]

theorem RootCell.prevPositive_val (c : RootCell) : boolSign c.prevPositive=c.prevSense := by
  cases c <;> rfl

def signedAfter (s : Bool) (k : Kind) (o : Option RootCell) : Bool :=
  match k,o with
  | .ii,_ | _,none => s
  | .i,some c => s == c.prevPositive
  | .iii,some c => !(s == c.prevPositive)

theorem after_i (s : Bool) (c : RootCell) : boolSign (signedAfter s .i (some c))=boolSign s*c.prevSense := by
  cases s <;> cases c <;> norm_num [signedAfter,boolSign,RootCell.prevPositive,RootCell.prevSense]

theorem after_iii (s : Bool) (c : RootCell) : boolSign (signedAfter s .iii (some c))= -(boolSign s*c.prevSense) := by
  cases s <;> cases c <;> norm_num [signedAfter,boolSign,RootCell.prevPositive,RootCell.prevSense]

theorem Arrow.large_evaluation (a : Arrow) (d : Digit) (c : RootCell) (t : PolynomialTriple) (x : ℝ)
    (ho : some c ∈ a.options d) :
    (a.dst.large (t.next d)).eval x =
    match a.dst with
    | .ii => (a.src.large t).eval x
    | .i => c.family.largePrevious ((a.src.gen t).eval x) ((a.src.prev t).eval x) ((a.src.large t).eval x)
    | .iii => (a.src.gen t).eval x*(a.dst.gen (t.next d)).eval x-
        c.family.largePrevious ((a.src.gen t).eval x) ((a.src.prev t).eval x) ((a.src.large t).eval x) := by
  cases a <;> cases d <;> cases c <;> simp_all [options,src,dst,Kind.large,Kind.gen,Kind.prev,
    PolynomialTriple.next,RootCell.family,Branch.largePrevious,Branch.previous,Branch.earlier] <;> ring

def Carries {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (s : Bool) : Prop :=
  ∀ x ∈ L.band.region, V-3 ≤ boolSign s*z.eval x

theorem Ladder.has_flag {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (hV : 512 ≤ V) :
    ∃ s : Bool, Carries L s := by
  obtain ⟨σ,hσ,H⟩ := L.large_sign hV
  rcases hσ with rfl|rfl
  · exact ⟨true,H⟩
  · exact ⟨false,H⟩

theorem carries_from_sign {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (hV : 512 ≤ V)
    {s : Bool} (h : ∀ x ∈ L.band.region, 0 < boolSign s*z.eval x) : Carries L s := by
  intro x hx
  have hh := (abs_le.mp (L.bounds (by linarith) hx).2.2.1).1
  have hs := h x hx
  cases s <;> simp only [boolSign,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul] at hs ⊢
  · rw [abs_of_neg (by linarith : z.eval x < 0)] at hh
    linarith
  · rw [abs_of_pos hs] at hh
    linarith

theorem genuine_carries {V : ℝ} {t : PolynomialTriple} (a : Arrow) (d : Digit) (c : RootCell)
    (hV : 512 ≤ V) (ho : some c ∈ a.options d) (s : Bool)
    (L : Ladder V (a.src.gen t) (a.src.prev t) (a.src.large t))
    (R : Ladder V (a.dst.gen (t.next d)) (a.dst.prev (t.next d)) (a.dst.large (t.next d)))
    (hLR : EdgeBounds V (a.src.gen t) (a.dst.gen (t.next d)) L.band.region R.band.region (some c))
    (hs : Carries L s) : Carries R (signedAfter s a.dst (some c)) := by
  apply carries_from_sign R hV
  intro x hx
  have hX := hLR.1 hx
  have hsign := hs x hX
  have hprev := L.small x hX
  have hcell := hLR.2.1 x hx
  have hnew := (R.bounds (by linarith) hx).1
  have hh := a.large_evaluation d c t x ho
  cases hk : a.dst with
  | i =>
    rw [hk] at hh
    rw [after_i,hh]
    linarith [c.predecessor_sign hV (boolSign_pm s) hsign hprev hcell]
  | ii =>
    rw [hk] at hh
    rw [hh]
    change 0 < boolSign s*(a.src.large t).eval x
    linarith
  | iii =>
    rw [hk] at hh
    rw [after_iii,hh]
    rw [hk] at hnew
    exact c.successor_sign hV (boolSign_pm s) hsign hprev hcell hnew

theorem edge_carries {V : ℝ} {t : PolynomialTriple} {k l : Kind} (a : Arrow) (d : Digit)
    (o : Option RootCell) (hs : a.src=k) (ht : a.dst=l) (ho : o ∈ a.options d)
    (hV : 512 ≤ V) (s : Bool) (L : Ladder V (k.gen t) (k.prev t) (k.large t))
    (R : Ladder V (l.gen (t.next d)) (l.prev (t.next d)) (l.large (t.next d)))
    (hLR : EdgeBounds V (k.gen t) (l.gen (t.next d)) L.band.region R.band.region o)
    (hflag : Carries L s) : Carries R (signedAfter s l o) := by
  subst k
  subst l
  cases o with
  | some c => exact genuine_carries a d c hV ho s L R hLR hflag
  | none =>
    have he : a=.iII ∧ d=.one := by cases a <;> cases d <;> simp_all [Arrow.options]
    obtain ⟨rfl,rfl⟩ := he
    exact fun x hx => hflag x (hLR.1 hx)

def kindCode : Kind → Fin 3
  | .i => 0 | .ii => 1 | .iii => 2

def stateCode (k : Kind) (s : Bool) : Fin 6 := ⟨(kindCode k).val+(if s then 0 else 3), by
  have h := (kindCode k).isLt
  split <;> omega⟩

theorem common_child (k l : Kind) (s σ : Bool) (d : Digit)
    (h : 0 < signedAdjacency (stateCode k s) (stateCode l σ)) :
    ∃ j : Kid k d, kidTag j=l ∧ signedAfter s (kidTag j) (kidCode j).2=σ := by
  revert h
  cases k <;> cases l <;> cases s <;> cases σ <;> cases d <;> decide


abbrev TracePoint := Fin 4 → ℝ
def pointDistance (x y : TracePoint) : ℝ := ∑ i, |x i-y i|
def regularBox (M : ℝ) (x : TracePoint) := (∀ i, |x i| ≤ M) ∧ 1 ≤ |2*x 2-x 0*x 1|
def Controlled (M : ℝ) (f : TracePoint → ℝ) : Prop :=
  ∃ K ≥ 0, (∀ x, regularBox M x → |f x| ≤ K) ∧
    ∀ x y, regularBox M x → regularBox M y → |f x-f y| ≤ K*pointDistance x y

theorem pointDistance_nonneg (x y : TracePoint) : 0 ≤ pointDistance x y :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

namespace Controlled
theorem const (M c : ℝ) : Controlled M (fun _ => c) := by
  exact ⟨|c|,abs_nonneg _,fun _ _ => le_rfl,fun x y _ _ => by
    simpa using mul_nonneg (abs_nonneg c) (pointDistance_nonneg x y)⟩

theorem coord (M : ℝ) (i : Fin 4) : Controlled M (fun x => x i) := by
  refine ⟨max M 1,le_trans zero_le_one (le_max_right _ _),fun x hx => (hx.1 i).trans (le_max_left _ _),?_⟩
  intro x y _ _
  have hh : |x i-y i| ≤ pointDistance x y :=
    Finset.single_le_sum (f:=fun j => |x j-y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)
  exact hh.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_right M 1) (pointDistance_nonneg x y))

theorem sub {M : ℝ} {f g : TracePoint → ℝ} (hf : Controlled M f) (hg : Controlled M g) :
    Controlled M (fun x => f x-g x) := by
  obtain ⟨K,hK,hb,hf⟩ := hf
  obtain ⟨L,hL,hc,hg⟩ := hg
  refine ⟨K+L,add_nonneg hK hL,?_,?_⟩
  · intro x hx
    have h := abs_sub_le (f x) 0 (g x)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hb x hx,hc x hx]
  · intro x y hx hy
    change |f x-g x-(f y-g y)| ≤ _
    rw [show f x-g x-(f y-g y)=(f x-f y)-(g x-g y) by ring]
    have h := abs_sub_le (f x-f y) 0 (g x-g y)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hf x y hx hy,hg x y hx hy]

theorem add {M : ℝ} {f g : TracePoint → ℝ} (hf : Controlled M f) (hg : Controlled M g) :
    Controlled M (fun x => f x+g x) := by
  have h := hf.sub ((const M 0).sub hg)
  simpa using h

theorem mul {M : ℝ} {f g : TracePoint → ℝ} (hf : Controlled M f) (hg : Controlled M g) :
    Controlled M (fun x => f x*g x) := by
  obtain ⟨K,hK,hb,hf⟩ := hf
  obtain ⟨L,hL,hc,hg⟩ := hg
  refine ⟨2*K*L,by positivity,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    nlinarith [mul_le_mul (hb x hx) (hc x hx) (abs_nonneg _) hK,mul_nonneg hK hL]
  · intro x y hx hy
    change |f x*g x-f y*g y| ≤ _
    rw [show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
    have hh := abs_add_le (f x*(g x-g y)) ((f x-f y)*g y)
    rw [abs_mul,abs_mul] at hh
    have h1 := mul_le_mul (hb x hx) (hg x y hx hy) (abs_nonneg _) hK
    have h2 := mul_le_mul (hf x y hx hy) (hc y hy) (abs_nonneg _)
      (mul_nonneg hK (pointDistance_nonneg x y))
    nlinarith only [hh,h1,h2]

theorem inv {M : ℝ} {f : TracePoint → ℝ} (hf : Controlled M f)
    (hmin : ∀ x, regularBox M x → 1 ≤ |f x|) : Controlled M (fun x => (f x)⁻¹) := by
  obtain ⟨K,hK,hb,hf⟩ := hf
  refine ⟨max K 1,le_trans hK (le_max_left _ _),?_,?_⟩
  · intro x hx
    rw [abs_inv]
    exact (inv_le_one_of_one_le₀ (hmin x hx)).trans (le_max_right _ _)
  · intro x y hx hy
    have hxp : 0< |f x| := lt_of_lt_of_le zero_lt_one (hmin x hx)
    have hyp : 0< |f y| := lt_of_lt_of_le zero_lt_one (hmin y hy)
    have hx0 := abs_pos.mp hxp
    have hy0 := abs_pos.mp hyp
    have he : (f x)⁻¹-(f y)⁻¹=(f y-f x)/(f x*f y) := by field_simp
    rw [he,abs_div,abs_mul,abs_sub_comm]
    have h1 : 1 ≤ |f x| * |f y| := by
      simpa using mul_le_mul (hmin x hx) (hmin y hy) zero_le_one hxp.le
    calc
      _ ≤ |f x-f y| := (div_le_self (abs_nonneg _) h1)
      _ ≤ K*pointDistance x y := hf x y hx hy
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pointDistance_nonneg x y)
end Controlled

def localSlope (p : Fin 3) (x : TracePoint) : ℝ :=
  let u := x 0
  let v := x 1
  let z := x 2
  let t := x 3
  let dz := ((v+u*t)*z-2*u-2*v*t)*(2*z-u*v)⁻¹
  match p with
  | 0 => z+dz*u-t
  | 1 => z*(2*u)+dz*(u*u-1)-t*u-v
  | 2 => z*(3*u*u-2)+dz*(u*u*u-2*u)-t*(u*u-1)-v*(2*u)

theorem localSlope_controlled (M : ℝ) (p : Fin 3) : Controlled M (localSlope p) := by
  have x := Controlled.coord M (0:Fin 4)
  have y := Controlled.coord M (1:Fin 4)
  have z := Controlled.coord M (2:Fin 4)
  have t := Controlled.coord M (3:Fin 4)
  have c1 := Controlled.const M 1
  have c2 := Controlled.const M 2
  have c3 := Controlled.const M 3
  have i := ((c2.mul z).sub (x.mul y)).inv (fun a ha => ha.2)
  have dz := ((((y.add (x.mul t)).mul z).sub (c2.mul x)).sub ((c2.mul y).mul t)).mul i
  fin_cases p
  · exact (z.add (dz.mul x)).sub t
  · exact (((z.mul (c2.mul x)).add (dz.mul ((x.mul x).sub c1))).sub (t.mul x)).sub y
  · exact (((z.mul (((c3.mul x).mul x).sub c2)).add
      (dz.mul (((x.mul x).mul x).sub (c2.mul x)))).sub (t.mul ((x.mul x).sub c1))).sub (y.mul (c2.mul x))

def Branch.index : Branch → Fin 3
  | .one => 0
  | .two => 1
  | .three => 2

def coords (u v z t : ℝ) : TracePoint := ![u,v,z,t]
def dzFormula (u v z t : ℝ) := ((v+u*t)*z-2*u-2*v*t)/(2*z-u*v)
def Branch.slopeAt (b : Branch) (u v z t : ℝ) :=
  z*b.slope u+dzFormula u v z t*b.trace u-t*b.previous u-v*b.previousSlope u

theorem Branch.slopeAt_local (b : Branch) (u v z t : ℝ) :
    b.slopeAt u v z t=localSlope b.index (coords u v z t) := by
  cases b <;> simp [slopeAt,localSlope,coords,index,dzFormula,trace,slope,previous,previousSlope,div_eq_mul_inv] <;> ring <;> simp

theorem coords_distance (u v z t U W Z T : ℝ) :
    pointDistance (coords u v z t) (coords U W Z T)=|u-U| + |v-W| + |z-Z| + |t-T| := by
  simp [pointDistance,coords,Fin.sum_univ_succ]
  ring

theorem dz_coeff {u v z : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hz : 32 ≤ |z|) :
    1 ≤ |2*z-u*v| ∧ |(u*z-2*v)/(2*z-u*v)| ≤ 2 := by
  have huv : |u*v| ≤ 4 := by
    rw [abs_mul]; nlinarith [mul_le_mul hu hv (abs_nonneg _) (by norm_num)]
  have hd0 := abs_add_le (2*z-u*v) (u*v)
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hd0
  have hd : 1 ≤ |2*z-u*v| := by linarith
  refine ⟨hd,?_⟩
  rw [abs_div,div_le_iff₀ (by linarith)]
  have hh := abs_sub_le (u*z) 0 (2*v)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg z)]

theorem Branch.slopeAt_inverse_gap (b : Branch) {u v z t T : ℝ} (hu : |u| ≤ 2)
    (hv : |v| ≤ 2) (hz : 32 ≤ |z|) (hS : |b.trace u| ≤ 1) (hP : |b.previous u| ≤ 3) :
    |b.slopeAt u v z t-b.slopeAt u v z T| ≤ 5* |t-T| := by
  have h := (dz_coeff hu hv hz).2
  let c := (u*z-2*v)/(2*z-u*v)
  have he : b.slopeAt u v z t-b.slopeAt u v z T=(c*b.trace u-b.previous u)*(t-T) := by
    simp only [slopeAt,dzFormula,c,div_eq_mul_inv]
    ring
  have hh := abs_sub_le (c*b.trace u) 0 (b.previous u)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at hh
  have hc : |c*b.trace u-b.previous u| ≤ 5 := by
    change |c| ≤ 2 at h
    nlinarith [mul_le_mul h hS (abs_nonneg _) (by norm_num)]
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem uniform_local_slope (M : ℝ) : ∃ K ≥ 0, ∀ b : Branch, ∀ u v z t U W Z T : ℝ,
    regularBox M (coords u v z t) → regularBox M (coords U W Z t) →
    |U| ≤ 2 → |W| ≤ 2 → 32 ≤ |Z| → |b.trace U| ≤ 1 → |b.previous U| ≤ 3 →
    |b.slopeAt u v z t-b.slopeAt U W Z T| ≤ K*(|u-U|+|v-W|+|z-Z|)+5*|t-T| := by
  choose K hK hb hgap using localSlope_controlled M
  let K0 := ∑ i : Fin 3, K i
  have hk (i : Fin 3) : K i ≤ K0 := Finset.single_le_sum (f:=K) (fun j _ => hK j) (Finset.mem_univ _)
  refine ⟨K0,Finset.sum_nonneg (fun j _ => hK j),?_⟩
  intro b u v z t U W Z T hx hX hU hW hZ hS hP
  have hh := hgap b.index (coords u v z t) (coords U W Z t) hx hX
  rw [coords_distance,sub_self,abs_zero,add_zero,← b.slopeAt_local,← b.slopeAt_local] at hh
  have ht := b.slopeAt_inverse_gap (t:=t) (T:=T) hU hW hZ hS hP
  exact chain_abs (hh.trans (mul_le_mul_of_nonneg_right (hk b.index) (by positivity))) ht

theorem log_gap_on_ray {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.log x),abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  have hyp : 0<y := by linarith
  have hxp : 0<x := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp h)),abs_of_nonneg (sub_nonneg.mpr h)]
  have hh := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
  rw [Real.log_div hxp.ne' hyp.ne'] at hh
  have he : x/y-1=(x-y)/y := by field_simp
  rw [he] at hh
  exact hh.trans (div_le_self (sub_nonneg.mpr h) hy)

theorem inverse_gap_four {x y : ℝ} (hx : 4 ≤ |x|) (hy : 4 ≤ |y|) :
    16* |x⁻¹-y⁻¹| ≤ |x-y| := by
  have hxp : 0 < |x| := by linarith
  have hyp : 0 < |y| := by linarith
  have hx0 := abs_pos.mp hxp
  have hy0 := abs_pos.mp hyp
  rw [show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp,abs_div,abs_mul,abs_sub_comm y x,← mul_div_assoc,div_le_iff₀ (mul_pos hxp hyp)]
  have hprod : 16 ≤ |x| * |y| := by nlinarith [mul_le_mul hx hy (by norm_num) hxp.le]
  nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg (x-y))]

def historyPotential (K p u t : ℝ) := 2*K*(2*p-u)+8*t

theorem local_history_loss {K p u w t T D x y : ℝ} (hK : 0 ≤ K)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hc : 4*u ≤ p+w+D) (hx : 4 ≤ |x|) (hy : 4 ≤ |y|)
    (hHH : |x-y| ≤ K*(p+u+D)+5*t) (hT : T=|x⁻¹-y⁻¹|) :
    abs (Real.log |x|-Real.log |y|) ≤ historyPotential K p u t-historyPotential K u w T+4*K*D := by
  have hi := inverse_gap_four hx hy
  rw [← hT] at hi
  have hl := (log_gap_on_ray (x:=|x|) (y:=|y|) (by linarith) (by linarith)).trans (abs_abs_sub_abs_le_abs_sub x y)
  unfold historyPotential
  nlinarith only [hl,hHH,hi,ht,mul_le_mul_of_nonneg_left hc hK,mul_nonneg hK hp,mul_nonneg hK hu,mul_nonneg hK hD]

theorem potential_gap_bound {K p u t P U T : ℝ} (hK : 0 ≤ K)
    (hp : 0 ≤ p) (hP : p ≤ 4) (hu : 0 ≤ u) (hU : u ≤ 4) (ht : 0 ≤ t) (hT : t ≤ 2)
    (pq : 0 ≤ P) (pQ : P ≤ 4) (uq : 0 ≤ U) (uQ : U ≤ 4) (tq : 0 ≤ T) (tQ : T ≤ 2) :
    historyPotential K p u t-historyPotential K P U T ≤ 24*K+16 := by
  unfold historyPotential
  nlinarith [mul_le_mul_of_nonneg_left hP hK,mul_le_mul_of_nonneg_left uQ hK,
    mul_nonneg hK hu,mul_nonneg hK pq]


theorem abs_triangle_four (a b c d : ℝ) :
    |a+b-c-d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le a b
  have h2 := abs_sub_le (a+b) 0 c
  have h3 := abs_sub_le (a+b-c) 0 d
  simp only [sub_zero,zero_sub,abs_neg] at h2 h3
  linarith

theorem product_variation {x y X Y : ℝ} (hx : |x| ≤ 2) (hY : |Y| ≤ 2) :
    |x*y-X*Y| ≤ 2*(|x-X| + |y-Y|) := by
  rw [show x*y-X*Y=x*(y-Y)+(x-X)*Y by ring]
  have h := abs_add_le (x*(y-Y)) ((x-X)*Y)
  rw [abs_mul,abs_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (y-Y)),
    mul_le_mul_of_nonneg_left hY (abs_nonneg (x-X))]

theorem large_coordinate_variation {u v z V U W Z L σ : ℝ}
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hU : |U| ≤ 2) (hW : |W| ≤ 2)
    (hV : 32 ≤ V) (hL : 32 ≤ L) (hσ : σ=1 ∨ σ= -1)
    (hl : V-3 ≤ σ*z) (hLz : L-3 ≤ σ*Z) (hZ : |Z| ≤ L+3)
    (he : z^2-u*v*z+u^2+v^2-4=V^2) (hE : Z^2-U*W*Z+U^2+W^2-4=L^2) :
    |z-Z| ≤ 4*(|u-U| + |v-W| + |V-L|) := by
  have huv : |u*v| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hden : V+L-10 ≤ |z+Z-u*v| := by
    have hh := abs_le.mp huv
    rcases hσ with h|h <;> rw [h] at hl hLz
    · linarith [le_abs_self (z+Z-u*v)]
    · linarith [neg_le_abs (z+Z-u*v)]
  have hid : (z-Z)*(z+Z-u*v)=(u*v-U*W)*Z+(V-L)*(V+L)-(u-U)*(u+U)-(v-W)*(v+W) := by
    nlinarith only [he,hE]
  have htotal := abs_triangle_four ((u*v-U*W)*Z) ((V-L)*(V+L)) ((u-U)*(u+U)) ((v-W)*(v+W))
  rw [← hid] at htotal
  simp only [abs_mul,abs_of_nonneg (show 0 ≤ V+L by linarith)] at htotal
  have hprod := product_variation (y:=v) (X:=U) hu hW
  have hsumu : |u+U| ≤ 4 := by linarith [abs_add_le u U]
  have hsumv : |v+W| ≤ 4 := by linarith [abs_add_le v W]
  have hP := mul_le_mul hprod hZ (abs_nonneg Z)
    (show 0 ≤ 2*(|u-U| + |v-W|) by positivity)
  have hQ := mul_le_mul_of_nonneg_left hsumu (abs_nonneg (u-U))
  have hR := mul_le_mul_of_nonneg_left hsumv (abs_nonneg (v-W))
  have hleft := mul_le_mul_of_nonneg_left hden (abs_nonneg (z-Z))
  have hdu : 2*(L+3)+4 ≤ 4*(V+L-10) := by linarith
  have hdL : V+L ≤ 4*(V+L-10) := by linarith
  have hpass : (V+L-10)* |z-Z| ≤ (V+L-10)*(4*(|u-U| + |v-W| + |V-L|)) := by
    nlinarith only [htotal,hP,hQ,hR,hleft,
      mul_le_mul_of_nonneg_right hdu (add_nonneg (abs_nonneg (u-U)) (abs_nonneg (v-W))),
      mul_le_mul_of_nonneg_right hdL (abs_nonneg (V-L))]
  exact (mul_le_mul_iff_right₀ (show 0 < V+L-10 by linarith)).mp hpass

theorem trace_shadow_step {u U v W z Z s S p P g G V L : ℝ} (hV : 128 ≤ V)
    (hg : g=z*s-v*p) (hG : G=Z*S-W*P)
    (hd : |u-U| ≤ |s-S|) (hz : V-3 ≤ |z|) (hZ : |z-Z| ≤ 4*(|u-U| + |v-W| + |V-L|))
    (hS : |S| ≤ 1) (hP : |P| ≤ 3) (hv : |v| ≤ 2) (hvar : |p-P| ≤ 4* |u-U|) :
    4* |u-U| ≤ |g-G| + |v-W| + |V-L| := by
  have hid : z*(s-S) = (g-G)+v*(p-P)+(v-W)*P-(z-Z)*S := by rw [hg,hG]; ring
  have ha := abs_add_le (g-G) (v*(p-P))
  have hb := abs_add_le ((g-G)+v*(p-P)) ((v-W)*P)
  have hc := abs_sub_le ((g-G)+v*(p-P)+(v-W)*P) 0 ((z-Z)*S)
  simp only [sub_zero,zero_sub,abs_neg] at hc
  rw [← hid] at hc
  simp only [abs_mul] at ha hb hc
  have hl := mul_le_mul (show (100:ℝ) ≤ |z| by linarith) hd (abs_nonneg _) (by norm_num)
  have hr1 := mul_le_mul hv hvar (abs_nonneg _) (by norm_num)
  have hr2 := mul_le_mul_of_nonneg_left hP (abs_nonneg (v-W))
  have hr3 := mul_le_mul hZ hS (abs_nonneg _) (show 0 ≤ 4*(|u-U| + |v-W| + |V-L|) by positivity)
  nlinarith only [ha,hb,hc,hl,hr1,hr2,hr3,abs_nonneg (g-G),abs_nonneg (v-W),
    abs_nonneg (V-L),abs_nonneg (u-U)]

theorem sum_shadow {d : ℕ → ℝ} {D : ℝ} (n : ℕ)
    (h : ∀ i<n, 4*d (i+1) ≤ d i+d (i+2)+D) (hd : ∀ i, 0 ≤ d i) :
    2*(∑ i ∈ Finset.range n, d (i+1)) ≤ d 0+d (n+1)+n*D := by
  have ht := Finset.sum_le_sum (s:=Finset.range n)
    (f:=fun i => 4*d (i+1)) (g:=fun i => d i+d (i+2)+D)
    (fun i hi => h i (Finset.mem_range.mp hi))
  have hleft : (∑ i ∈ Finset.range n, d i)+d n=(∑ i ∈ Finset.range n, d (i+1))+d 0 := by
    rw [← Finset.sum_range_succ,Finset.sum_range_succ']
  have hright : (∑ i ∈ Finset.range n, d (i+2))+d 1=(∑ i ∈ Finset.range n, d (i+1))+d (n+1) := by
    simpa only [Nat.add_assoc] using
      (Finset.sum_range_succ' (fun i => d (i+1)) n).symm.trans
        (Finset.sum_range_succ (fun i => d (i+1)) n)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  linarith [hd 1,hd n]


structure Sample where
  u : ℝ
  v : ℝ
  z : ℝ
  t : ℝ

structure SampleOK (V : ℝ) (s : Bool) (X : Sample) : Prop where
  small : |X.u| ≤ 2
  previous : |X.v| ≤ 2
  reciprocal : |X.t| ≤ 1
  upper : |X.z| ≤ V+3
  lower : V-3 ≤ boolSign s*X.z
  invariant : X.z^2-X.u*X.v*X.z+X.u^2+X.v^2-4=V^2

def Ladder.sample {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (x : ℝ) : Sample :=
  ⟨u.eval x,v.eval x,z.eval x,v.derivative.eval x/u.derivative.eval x⟩

theorem Ladder.sample_ok {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (hV : 512 ≤ V)
    (s : Bool) (hs : Carries L s) {x : ℝ} (hx : x ∈ L.band.region) : SampleOK V s (L.sample x) := by
  obtain ⟨hu,hv,hz,ht,_⟩ := L.bounds (by linarith) hx
  have hi := congrArg (fun p : ℝ[X] => p.eval x) L.invariant
  simp [invariantExpr] at hi
  exact ⟨hu,hv,ht,by change |z.eval x| ≤ _; linarith [(abs_le.mp hz).2],hs x hx,hi⟩

theorem SampleOK.zmin {V : ℝ} {s : Bool} {X : Sample} (h : SampleOK V s X) : V-3 ≤ |X.z| := by
  have hl := h.lower
  rcases boolSign_pm s with hh|hh <;> rw [hh] at hl
  · linarith [le_abs_self X.z]
  · linarith [neg_le_abs X.z]

theorem SampleOK.box {V M : ℝ} {s : Bool} {X : Sample} (h : SampleOK V s X)
    (hV : 512 ≤ V) (hM : V+3 ≤ M) {t : ℝ} (ht : |t| ≤ 1) : regularBox M (coords X.u X.v X.z t) := by
  constructor
  · intro i
    fin_cases i <;> simp [coords] <;> linarith [h.small,h.previous,h.upper]
  · change 1 ≤ |2*X.z-X.u*X.v|
    exact (dz_coeff h.small h.previous (by linarith [h.zmin])).1

def samplePotential (K : ℝ) (X Y : Sample) :=
  historyPotential K |X.v-Y.v| |X.u-Y.u| |X.t-Y.t|

structure GenuineStep (c : RootCell) (X Y : Sample) (H : ℝ) : Prop where
  cell : X.u ∈ Icc c.low c.high
  trace : Y.u=X.z*c.family.trace X.u-X.v*c.family.previous X.u
  previous : Y.v=X.u
  reciprocal : Y.t=H⁻¹
  slope : H=c.family.slopeAt X.u X.v X.z X.t
  expands : 4 ≤ |H|

theorem GenuineStep.small_trace {c : RootCell} {X Y : Sample} {H V L : ℝ} {s σ : Bool}
    (h : GenuineStep c X Y H) (hX : SampleOK V s X) (hY : SampleOK L σ Y) (hV : 512 ≤ V) :
    |c.family.trace X.u| ≤ 1 := by
  have hP := (c.family.polynomial_bounds hX.small).2.1
  have hp : |X.v*c.family.previous X.u| ≤ 6 := by
    rw [abs_mul]; nlinarith [mul_le_mul hX.previous hP (abs_nonneg _) (by norm_num)]
  have hh := abs_add_le Y.u (X.v*c.family.previous X.u)
  rw [h.trace,sub_add_cancel,abs_mul] at hh
  rw [← h.trace] at hh
  nlinarith [mul_le_mul_of_nonneg_right (show 32 ≤ |X.z| by linarith [hX.zmin]) (abs_nonneg (c.family.trace X.u)),
    hY.small,abs_nonneg (c.family.trace X.u)]

theorem uniform_genuine_loss (M : ℝ) : ∃ K ≥ 0, ∀ (V L : ℝ) (s σ : Bool) (c : RootCell)
    (X Y U W : Sample) (H J : ℝ), 512 ≤ V → 512 ≤ L → V+3 ≤ M → L+3 ≤ M →
    SampleOK V s X → SampleOK V σ Y → SampleOK L s U → SampleOK L σ W →
    GenuineStep c X Y H → GenuineStep c U W J →
    abs (Real.log |H|-Real.log |J|) ≤ samplePotential K X U-samplePotential K Y W+4*K* |V-L| := by
  obtain ⟨K,hK,B⟩ := uniform_local_slope M
  refine ⟨5*K,by positivity,?_⟩
  intro V L s σ c X Y U W H J hV hL hVM hLM hX hY hU hW hc hd
  have hdz := large_coordinate_variation hX.small hX.previous hU.small hU.previous
    (by linarith : 32 ≤ V) (by linarith : 32 ≤ L) (boolSign_pm s) hX.lower hU.lower hU.upper
    hX.invariant hU.invariant
  have hS := hd.small_trace hU hW hL
  have hP := (c.family.polynomial_bounds hU.small).2.1
  have hstep := trace_shadow_step (by linarith : 128 ≤ V) hc.trace hd.trace
    (c.trace_separates hc.cell hd.cell) hX.zmin hdz hS hP hX.previous (c.family.prev_lipschitz hX.small hU.small)
  have hs := B c.family X.u X.v X.z X.t U.u U.v U.z U.t (hX.box hV hVM hX.reciprocal)
    (hU.box hL hLM hX.reciprocal) hU.small hU.previous (by linarith [hU.zmin]) hS hP
  rw [← hc.slope,← hd.slope] at hs
  have hnorm : |H-J| ≤ 5*K*(|X.v-U.v|+|X.u-U.u|+|V-L|)+5*|X.t-U.t| := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left hdz hK,mul_nonneg hK (abs_nonneg (V-L))]
  unfold samplePotential
  rw [hc.previous,hd.previous,hc.reciprocal,hd.reciprocal]
  exact local_history_loss (by positivity) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (by linarith only [hstep]) hc.expands hd.expands hnorm rfl

theorem Ladder.ratio_formula {V : ℝ} {u v z : ℝ[X]} (L : Ladder V u v z) (b : Branch)
    (hV : 512 ≤ V) {x : ℝ} (hx : x ∈ L.band.region) :
    (b.childPoly u v z).derivative.eval x/u.derivative.eval x =
      b.slopeAt (u.eval x) (v.eval x) (z.eval x) (v.derivative.eval x/u.derivative.eval x) := by
  have h0 := L.band.noncritical x hx
  have hi := congrArg (fun p : ℝ[X] => p.eval x) L.invariant
  simp [invariantExpr] at hi
  obtain ⟨hU,hW,_⟩ := L.bounds (by linarith) hx
  have hd := (invariant_bounds hU hW (by linarith : 32 ≤ V) hi).1
  have hn : 2*z.eval x-u.eval x*v.eval x ≠ 0 := abs_pos.mp (by linarith)
  have he : z.derivative.eval x/u.derivative.eval x=dzFormula (u.eval x) (v.eval x)
        (z.eval x) (v.derivative.eval x/u.derivative.eval x) := by
    unfold dzFormula
    apply (eq_div_iff hn).2
    rw [mul_comm]
    exact normalized_fricke _ _ _ L.invariant h0
  rw [b.normalized_child _ _ _ _ h0,he]
  unfold Branch.slopeAt
  ring

theorem genuine_samples {V : ℝ} {t : PolynomialTriple} (a : Arrow) (d : Digit) (c : RootCell)
    (hV : 512 ≤ V) (ho : some c ∈ a.options d)
    (L : Ladder V (a.src.gen t) (a.src.prev t) (a.src.large t))
    (R : Ladder V (a.dst.gen (t.next d)) (a.dst.prev (t.next d)) (a.dst.large (t.next d)))
    (hLR : EdgeBounds V (a.src.gen t) (a.dst.gen (t.next d)) L.band.region R.band.region (some c))
    {x : ℝ} (hx : x ∈ R.band.region) :
    GenuineStep c (L.sample x) (R.sample x)
      ((a.dst.gen (t.next d)).derivative.eval x/(a.src.gen t).derivative.eval x) := by
  obtain ⟨hg,hp⟩ := a.coordinates d c t ho
  have hX := hLR.1 hx
  have hH := (abs_le.mp (hLR.2.2 x hx)).1
  have hfac : 1 ≤ c.factor := by cases c <;> norm_num [RootCell.factor]
  refine ⟨hLR.2.1 x hx,?_,?_,?_,?_,?_⟩
  · change (a.dst.gen (t.next d)).eval x=_
    rw [hg,Branch.eval_child]
    rfl
  · change (a.dst.prev (t.next d)).eval x=(a.src.gen t).eval x
    rw [hp]
  · change (a.dst.prev (t.next d)).derivative.eval x/_=_
    rw [hp,inv_div]
  · rw [hg]; exact L.ratio_formula c.family hV hX
  · linarith [mul_le_mul_of_nonneg_right hfac (show 0 ≤ V by linarith)]

theorem samplePotential_bound {K V L : ℝ} {s σ : Bool} {X Y U W : Sample} (hK : 0 ≤ K)
    (hX : SampleOK V s X) (hY : SampleOK V σ Y) (hU : SampleOK L s U) (hW : SampleOK L σ W) :
    samplePotential K X U-samplePotential K Y W ≤ 24*K+16 := by
  have gap {x y B : ℝ} (h : |x| ≤ B) (j : |y| ≤ B) : |x-y| ≤ B+B := by
    have hh := abs_sub_le x 0 y
    simp only [sub_zero,zero_sub,abs_neg] at hh
    linarith
  exact potential_gap_bound hK (abs_nonneg _) (by linarith [gap hX.previous hU.previous])
    (abs_nonneg _) (by linarith [gap hX.small hU.small]) (abs_nonneg _) (by linarith [gap hX.reciprocal hU.reciprocal])
    (abs_nonneg _) (by linarith [gap hY.previous hW.previous]) (abs_nonneg _) (by linarith [gap hY.small hW.small])
    (abs_nonneg _) (by linarith [gap hY.reciprocal hW.reciprocal])


structure ChartNode (V : ℝ) (k : Kind) where
  t : PolynomialTriple
  L : Ladder V (k.gen t) (k.prev t) (k.large t)

namespace ChartNode
variable {V : ℝ} {k : Kind}
def band (N : ChartNode V k) := N.L.band
def region (N : ChartNode V k) := N.band.region
def width (N : ChartNode V k) := N.band.width
def speed (N : ChartNode V k) (x : ℝ) := ((k.gen N.t).derivative.eval x)
def logSpeed (N : ChartNode V k) (x : ℝ) := Real.log |N.speed x|

def child (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit) (j : Kid k d) : ChartNode V (kidTag j) :=
  ⟨N.t.next d,(edge_ladder (kidCode j).1 d (kidCode j).2 (kid_admissible _ _ j).1
    (show (kidCode j).1.dst=kidTag j from rfl) (kid_admissible _ _ j).2 hV N.L).choose⟩

theorem child_bounds (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit) (j : Kid k d) :
    EdgeBounds V (k.gen N.t) ((kidTag j).gen (N.t.next d)) N.region (N.child hV d j).region (kidCode j).2 :=
  (edge_ladder (kidCode j).1 d (kidCode j).2 (kid_admissible _ _ j).1
    (show (kidCode j).1.dst=kidTag j from rfl) (kid_admissible _ _ j).2 hV N.L).choose_spec

theorem child_carries (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit) (j : Kid k d) (s : Bool)
    (h : Carries N.L s) : Carries (N.child hV d j).L (signedAfter s (kidTag j) (kidCode j).2) :=
  edge_carries (kidCode j).1 d (kidCode j).2 (kid_admissible _ _ j).1 rfl
    (kid_admissible _ _ j).2 hV s N.L (N.child hV d j).L (N.child_bounds hV d j) h

theorem log_multiplier (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit) (j : Kid k d)
    {x : ℝ} (hx : x ∈ (N.child hV d j).region) :
    (N.child hV d j).logSpeed x-N.logSpeed x=Real.log |(N.child hV d j).speed x/N.speed x| := by
  have h1 : (N.child hV d j).speed x ≠ 0 := (N.child hV d j).band.noncritical x hx
  have h2 : N.speed x ≠ 0 := N.band.noncritical x ((N.child_bounds hV d j).1 hx)
  change Real.log |(N.child hV d j).speed x|-Real.log |N.speed x|=_
  rw [abs_div,Real.log_div (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)]

theorem width_pos (N : ChartNode V k) : 0 < N.width := by
  apply abs_pos.mpr
  intro he
  have h := N.band.right
  have h' := sub_eq_zero.mp he
  rw [h'] at h
  linarith [N.band.left]

end ChartNode

def referenceTriple (V : ℝ) (s : Bool) (k : Kind) : PolynomialTriple :=
  let u : ℝ[X] := X
  let z : ℝ[X] := X+C (boolSign s*V)
  match k with
  | .i => ⟨z,C 2,u⟩
  | .ii => ⟨u,z,u*z-C 2⟩
  | .iii => ⟨u,C 2,z⟩

theorem reference_coords (V : ℝ) (s : Bool) (k : Kind) :
    k.gen (referenceTriple V s k)=X ∧ k.prev (referenceTriple V s k)=C 2 ∧
      k.large (referenceTriple V s k)=X+C (boolSign s*V) := by
  cases k <;> simp [referenceTriple,Kind.gen,Kind.prev,Kind.large]

def referenceNode (V : ℝ) (k : Kind) (s : Bool) : ChartNode V k := by
  refine ⟨referenceTriple V s k,?_⟩
  obtain ⟨hu,hv,hz⟩ := reference_coords V s k
  refine ⟨⟨-2,2,by simp [hu],by simp [hu],by simp [hu]⟩,?_,?_,?_⟩
  · rw [hu,hv,hz]
    cases s <;> simp [boolSign,invariantExpr,map_pow,Polynomial.C_ofNat] <;> ring
  · intro x _; norm_num [hv]
  · intro x _; simp [hu,hv]

theorem reference_carries (V : ℝ) (k : Kind) (s : Bool) : Carries (referenceNode V k s).L s := by
  intro x hx
  have hsmall : ((k.gen (referenceTriple V s k)).eval x) ∈ Icc (-2:ℝ) 2 := by
    rw [← (referenceNode V k s).L.band.image]
    exact ⟨x,hx,rfl⟩
  rw [(reference_coords V s k).1,Polynomial.eval_X] at hsmall
  change V-3 ≤ boolSign s*(k.large (referenceTriple V s k)).eval x
  rw [(reference_coords V s k).2.2]
  cases s <;> simp [boolSign] <;> linarith [hsmall.1,hsmall.2]

theorem reference_speed (V : ℝ) (k : Kind) (s : Bool) (x : ℝ) : (referenceNode V k s).speed x=1 := by
  change ((k.gen (referenceTriple V s k)).derivative.eval x)=1
  rw [(reference_coords V s k).1]
  simp

def Address : (k : Kind) → List Digit → Type
  | _, [] => PUnit
  | k, d::w => Σ j : Kid k d, Address (kidTag j) w

instance addressFintype (k : Kind) (w : List Digit) : Fintype (Address k w) := by
  induction w generalizing k with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons d w ih =>
    letI (k' : Kind) : Fintype (Address k' w) := ih k'
    exact inferInstanceAs (Fintype (Σ j : Kid k d, Address (kidTag j) w))

def terminalKind {k : Kind} : (w : List Digit) → Address k w → Kind
  | [],_ => k
  | _::w,a => terminalKind w a.2

def terminalFlag {k : Kind} : (w : List Digit) → Address k w → Bool → Bool
  | [],_,s => s
  | _::w,a,s => terminalFlag w a.2 (signedAfter s (kidTag a.1) (kidCode a.1).2)

def descend {V : ℝ} (hV : 512 ≤ V) {k : Kind} (N : ChartNode V k) :
    (w : List Digit) → (a : Address k w) → ChartNode V (terminalKind w a)
  | [],_ => N
  | d::w,a => descend hV (N.child hV d a.1) w a.2

theorem descendant_subset {V : ℝ} (hV : 512 ≤ V) {k : Kind} (N : ChartNode V k)
    (w : List Digit) (a : Address k w) : (descend hV N w a).region ⊆ N.region := by
  induction w generalizing k with
  | nil => exact Subset.rfl
  | cons d w ih => exact (ih (N.child hV d a.1) a.2).trans (N.child_bounds hV d a.1).1

theorem descendant_carries {V : ℝ} (hV : 512 ≤ V) {k : Kind} (N : ChartNode V k)
    (w : List Digit) (a : Address k w) (s : Bool) (hs : Carries N.L s) :
    Carries (descend hV N w a).L (terminalFlag w a s) := by
  induction w generalizing k s with
  | nil => exact hs
  | cons d w ih => exact ih _ a.2 _ (N.child_carries _ d a.1 _ hs)


def HasStepBound (M K : ℝ) : Prop :=
  ∀ (V L : ℝ) (s σ : Bool) (c : RootCell) (X Y U W : Sample) (H J : ℝ),
    512 ≤ V → 512 ≤ L → V+3 ≤ M → L+3 ≤ M →
    SampleOK V s X → SampleOK V σ Y → SampleOK L s U → SampleOK L σ W →
    GenuineStep c X Y H → GenuineStep c U W J →
    abs (Real.log |H|-Real.log |J|) ≤ samplePotential K X U-samplePotential K Y W+4*K* |V-L|

theorem edge_samples {V : ℝ} {t : PolynomialTriple} {k l : Kind} (a : Arrow) (d : Digit) (c : RootCell)
    (hs : a.src=k) (ht : a.dst=l) (ho : some c ∈ a.options d) (hV : 512 ≤ V)
    (L : Ladder V (k.gen t) (k.prev t) (k.large t))
    (R : Ladder V (l.gen (t.next d)) (l.prev (t.next d)) (l.large (t.next d)))
    (hLR : EdgeBounds V (k.gen t) (l.gen (t.next d)) L.band.region R.band.region (some c))
    {x : ℝ} (hx : x ∈ R.band.region) :
    GenuineStep c (L.sample x) (R.sample x) ((l.gen (t.next d)).derivative.eval x/(k.gen t).derivative.eval x) := by
  subst k
  subst l
  exact genuine_samples a d c hV ho L R hLR hx

theorem ChartNode.duplicate_at {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (d : Digit) (j : Kid k d) (h : (kidCode j).2=none) (x : ℝ) :
    (N.child hV d j).L.sample x=N.L.sample x ∧ (N.child hV d j).logSpeed x=N.logSpeed x := by
  obtain ⟨hk,hd,ha⟩ := kid_duplicate k d j h
  have hh : kidTag j=.ii := by rw [kidTag,ha]; rfl
  obtain ⟨hg,hp,hz⟩ := duplicate_coords N.t
  change (⟨((kidTag j).gen (N.t.next d)).eval x,((kidTag j).prev (N.t.next d)).eval x,
    ((kidTag j).large (N.t.next d)).eval x,((kidTag j).prev (N.t.next d)).derivative.eval x/
    ((kidTag j).gen (N.t.next d)).derivative.eval x⟩ : Sample)=N.L.sample x ∧
    Real.log |((kidTag j).gen (N.t.next d)).derivative.eval x|=Real.log |(k.gen N.t).derivative.eval x|
  simp only [Ladder.sample,hh,hd,hg,hp,hz,hk,and_self]

theorem ChartNode.child_loss {V W K M : ℝ} {k : Kind} (A : ChartNode V k) (B : ChartNode W k)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hW : 512 ≤ W)
    (hVM : V+3 ≤ M) (hWM : W+3 ≤ M) (d : Digit) (j : Kid k d) (s : Bool)
    (ha : Carries A.L s) (hb : Carries B.L s) {x y : ℝ}
    (hx : x ∈ (A.child hV d j).region) (hy : y ∈ (B.child hW d j).region) :
    |((A.child hV d j).logSpeed x-A.logSpeed x)-((B.child hW d j).logSpeed y-B.logSpeed y)| ≤
     samplePotential K (A.L.sample x) (B.L.sample y) -
     samplePotential K ((A.child hV d j).L.sample x) ((B.child hW d j).L.sample y)+4*K* |V-W| := by
  cases ho : (kidCode j).2 with
  | none =>
    obtain ⟨h1,h2⟩ := A.duplicate_at hV d j ho x
    obtain ⟨h3,h4⟩ := B.duplicate_at hW d j ho y
    rw [h1,h2,h3,h4]
    simp
    positivity
  | some c =>
    have hopt := (kid_admissible k d j).2
    rw [ho] at hopt
    have eA := A.child_bounds hV d j
    have eB := B.child_bounds hW d j
    rw [ho] at eA eB
    have gA := edge_samples (kidCode j).1 d c (kid_admissible k d j).1 rfl hopt hV A.L
      (A.child hV d j).L eA hx
    have gB := edge_samples (kidCode j).1 d c (kid_admissible k d j).1 rfl hopt hW B.L
      (B.child hW d j).L eB hy
    rw [A.log_multiplier hV d j hx,B.log_multiplier hW d j hy]
    exact H V W s (signedAfter s (kidTag j) (kidCode j).2) c _ _ _ _ _ _ hV hW hVM hWM
      (A.L.sample_ok hV s ha (eA.1 hx)) ((A.child hV d j).L.sample_ok hV _ (A.child_carries hV d j s ha) hx)
      (B.L.sample_ok hW s hb (eB.1 hy)) ((B.child hW d j).L.sample_ok hW _ (B.child_carries hW d j s hb) hy) gA gB

def pathGain {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w : List Digit) (a : Address k w)
    (x : ℝ) := (descend hV N w a).logSpeed x-N.logSpeed x

theorem pathGain_cons {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit)
    (w : List Digit) (a : Address k (d::w)) (x : ℝ) :
    pathGain N hV (d::w) a x=pathGain (N.child hV d a.1) hV w a.2 x+
      ((N.child hV d a.1).logSpeed x-N.logSpeed x) := by
  let T := N.child hV d a.1
  let U := descend hV T w a.2
  change U.logSpeed x-N.logSpeed x=(U.logSpeed x-T.logSpeed x)+(T.logSpeed x-N.logSpeed x)
  ring

theorem path_loss_telescope {V W M K : ℝ} {k : Kind} (A : ChartNode V k) (B : ChartNode W k)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hW : 512 ≤ W) (hVM : V+3 ≤ M) (hWM : W+3 ≤ M)
    (s : Bool) (ha : Carries A.L s) (hb : Carries B.L s) (w : List Digit) (a : Address k w)
    {x y : ℝ} (hx : x ∈ (descend hV A w a).region) (hy : y ∈ (descend hW B w a).region) :
    |pathGain A hV w a x-pathGain B hW w a y| ≤ samplePotential K (A.L.sample x) (B.L.sample y)-
      samplePotential K ((descend hV A w a).L.sample x) ((descend hW B w a).L.sample y)+
        w.length*(4*K* |V-W|) := by
  induction w generalizing k s with
  | nil =>
    cases a
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    change |(A.logSpeed x-A.logSpeed x)-(B.logSpeed y-B.logSpeed y)| ≤
      samplePotential K (A.L.sample x) (B.L.sample y)-samplePotential K (A.L.sample x) (B.L.sample y)
    simp
  | cons d w ih =>
    let A' := A.child hV d a.1
    let B' := B.child hW d a.1
    have hx' : x ∈ A'.region := descendant_subset hV A' w a.2 hx
    have hy' : y ∈ B'.region := descendant_subset hW B' w a.2 hy
    have he := A.child_loss B H hK hV hW hVM hWM d a.1 s ha hb hx' hy'
    have hf := ih A' B' _ (A.child_carries hV d a.1 s ha) (B.child_carries hW d a.1 s hb) a.2 hx hy
    have ht := abs_add_le (pathGain A' hV w a.2 x-pathGain B' hW w a.2 y)
      ((A'.logSpeed x-A.logSpeed x)-(B'.logSpeed y-B.logSpeed y))
    have hp : pathGain A (hV) (d::w) a x=pathGain A' hV w a.2 x+(A'.logSpeed x-A.logSpeed x) := pathGain_cons A hV d w a x
    have hq : pathGain B (hW) (d::w) a y=pathGain B' hW w a.2 y+(B'.logSpeed y-B.logSpeed y) := pathGain_cons B hW d w a y
    have heq : pathGain A hV (d::w) a x-pathGain B hW (d::w) a y=
      (pathGain A' hV w a.2 x-pathGain B' hW w a.2 y)+
      ((A'.logSpeed x-A.logSpeed x)-(B'.logSpeed y-B.logSpeed y)) := by rw [hp,hq]; ring
    rw [heq]
    apply ht.trans
    change _ ≤ samplePotential K (A.L.sample x) (B.L.sample y)-
      samplePotential K ((descend hV A' w a.2).L.sample x) ((descend hW B' w a.2).L.sample y)+
        ((d::w).length:ℝ)*(4*K* |V-W|)
    change |(A'.logSpeed x-A.logSpeed x)-(B'.logSpeed y-B.logSpeed y)| ≤
      samplePotential K (A.L.sample x) (B.L.sample y)-samplePotential K (A'.L.sample x) (B'.L.sample y)+_ at he
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [hf,he]

theorem covariation {V W M K : ℝ} {k : Kind} (A : ChartNode V k) (B : ChartNode W k)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hW : 512 ≤ W) (hVM : V+3 ≤ M) (hWM : W+3 ≤ M)
    (s : Bool) (ha : Carries A.L s) (hb : Carries B.L s) (w : List Digit) (a : Address k w)
    {x y : ℝ} (hx : x ∈ (descend hV A w a).region) (hy : y ∈ (descend hW B w a).region) :
    |pathGain A hV w a x-pathGain B hW w a y| ≤ 24*K+16+w.length*(4*K* |V-W|) := by
  have h1 := path_loss_telescope A B H hK hV hW hVM hWM s ha hb w a hx hy
  have h2 := samplePotential_bound hK (A.L.sample_ok hV _ ha (descendant_subset hV A w a hx))
    ((descend hV A w a).L.sample_ok hV _ (descendant_carries hV A w a s ha) hx)
    (B.L.sample_ok hW _ hb (descendant_subset hW B w a hy))
    ((descend hW B w a).L.sample_ok hW _ (descendant_carries hW B w a s hb) hy)
  linarith


def appendAddr {k : Kind} : (w : List Digit) → (a : Address k w) → (v : List Digit) →
    Address (terminalKind w a) v → Address k (w++v)
  | [],_,_,b => b
  | d::w,a,v,b => ⟨a.1,appendAddr w a.2 v b⟩

theorem sum_addresses {k : Kind} (w v : List Digit) (F : Address k (w++v) → ℝ) :
    (∑ c, F c)=∑ a : Address k w, ∑ b : Address (terminalKind w a) v, F (appendAddr w a v b) := by
  induction w generalizing k with
  | nil =>
    change (∑ c : Address k v, F c)=∑ _a : PUnit, ∑ b : Address k v, F b
    simp
  | cons d w ih =>
    let G (c : (Σ j : Kid k d, Address (kidTag j) (w++v))) : ℝ := F ⟨c.1,c.2⟩
    let J (c : (Σ j : Kid k d, Address (kidTag j) w)) : ℝ :=
      ∑ b : Address (terminalKind w c.2) v, F ⟨c.1,appendAddr w c.2 v b⟩
    change (∑ c, G c)=(∑ c, J c)
    rw [Fintype.sum_sigma G,Fintype.sum_sigma J]
    apply Finset.sum_congr rfl
    intro j _
    exact ih (fun a => F ⟨j,a⟩)

theorem descend_append_end {V : ℝ} (hV : 512 ≤ V) {k : Kind} (N : ChartNode V k)
    (w : List Digit) (a : Address k w) (v : List Digit) (b : Address (terminalKind w a) v) :
    (descend hV N (w++v) (appendAddr w a v b)).band.b=(descend hV (descend hV N w a) v b).band.b ∧
    ∀ x, (descend hV N (w++v) (appendAddr w a v b)).logSpeed x=(descend hV (descend hV N w a) v b).logSpeed x := by
  induction w generalizing k with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons d w ih => exact ih (N.child hV d a.1) a.2 b

def weight {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (w : List Digit)
    (a : Address k w) := Real.exp (-s*pathGain N hV w a (descend hV N w a).band.b)

def partition {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (w : List Digit) :=
  ∑ a : Address k w, weight N hV s w a

theorem weight_pos {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (w : List Digit)
    (a : Address k w) : 0 < weight N hV s w a := Real.exp_pos _

theorem kid_nonempty (k : Kind) (d : Digit) : Nonempty (Kid k d) := by
  cases k <;> cases d <;> exact ⟨⟨0,by decide⟩⟩

instance addressNonempty (k : Kind) (w : List Digit) : Nonempty (Address k w) := by
  induction w generalizing k with
  | nil => exact ⟨PUnit.unit⟩
  | cons d w ih =>
    obtain ⟨j⟩ := kid_nonempty k d
    obtain ⟨a⟩ := ih (kidTag j)
    exact ⟨⟨j,a⟩⟩

theorem partition_pos {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (w : List Digit) :
    0 < partition N hV s w := by
  exact Finset.sum_pos (fun a _ => weight_pos _ _ _ _ a) Finset.univ_nonempty

theorem exp_compare {u v D : ℝ} (h : |u-v| ≤ D) :
    Real.exp (-D)*Real.exp v ≤ Real.exp u ∧ Real.exp u ≤ Real.exp D*Real.exp v := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

theorem weight_dominated {V W M K : ℝ} {k : Kind} (A : ChartNode V k) (B : ChartNode W k)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hW : 512 ≤ W) (hVM : V+3 ≤ M) (hWM : W+3 ≤ M)
    (σ : Bool) (ha : Carries A.L σ) (hb : Carries B.L σ) {s : ℝ} (hs : 0 ≤ s)
    (w : List Digit) (a : Address k w) :
    Real.exp (-(s*(24*K+16+w.length*(4*K*|V-W|))))*weight B hW s w a ≤ weight A hV s w a ∧
      weight A hV s w a ≤ Real.exp (s*(24*K+16+w.length*(4*K*|V-W|)))*weight B hW s w a := by
  have h := covariation A B H hK hV hW hVM hWM σ ha hb w a
    (x:=(descend hV A w a).band.b) (y:=(descend hW B w a).band.b) right_mem_uIcc right_mem_uIcc
  apply exp_compare
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left h hs

theorem split_weight {V M K : ℝ} {k : Kind} (A : ChartNode V k) (H : HasStepBound M K)
    (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (w : List Digit) (a : Address k w) (v : List Digit) (b : Address (terminalKind w a) v) :
    Real.exp (-(s*(24*K+16)))*(weight A hV s w a*weight (descend hV A w a) hV s v b) ≤
        weight A hV s (w++v) (appendAddr w a v b) ∧
    weight A hV s (w++v) (appendAddr w a v b) ≤
      Real.exp (s*(24*K+16))*(weight A hV s w a*weight (descend hV A w a) hV s v b) := by
  let B := descend hV A w a
  let C := descend hV B v b
  let x := C.band.b
  let y := B.band.b
  have hx : x ∈ C.region := right_mem_uIcc
  have hy : y ∈ B.region := right_mem_uIcc
  obtain ⟨σ,hσ⟩ := A.L.has_flag hV
  have h := covariation A A H hK hV hV hVM hVM σ hσ hσ w a (descendant_subset hV B v b hx) hy
  simp only [sub_self,abs_zero,mul_zero,add_zero] at h
  obtain ⟨he,hder⟩ := descend_append_end hV A w a v b
  unfold weight
  rw [← Real.exp_add,he]
  apply exp_compare
  change |(-s*pathGain A hV (w++v) (appendAddr w a v b) x)-
    (-s*pathGain A hV w a y+-s*pathGain B hV v b x)| ≤ _
  have hsplit : pathGain A hV (w++v) (appendAddr w a v b) x=pathGain A hV w a x+pathGain B hV v b x := by
    simp only [pathGain,hder]
    dsimp only [B]
    ring
  rw [hsplit,show -s*(pathGain A hV w a x+pathGain B hV v b x)-
    (-s*pathGain A hV w a y+-s*pathGain B hV v b x)=(-s)*(pathGain A hV w a x-pathGain A hV w a y) by ring,
    abs_mul,abs_neg,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left h hs

theorem branch_sum_split {V M K : ℝ} {k : Kind} (A : ChartNode V k) (H : HasStepBound M K)
    (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s) (w v : List Digit) :
    let F := ∑ a : Address k w, weight A hV s w a*partition (descend hV A w a) hV s v
    Real.exp (-(s*(24*K+16)))*F ≤ partition A hV s (w++v) ∧
      partition A hV s (w++v) ≤ Real.exp (s*(24*K+16))*F := by
  dsimp only
  unfold partition
  rw [sum_addresses w v]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact (split_weight A H hK hV hVM hs w a v b).1
  · apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact (split_weight A H hK hV hVM hs w a v b).2


def nominalCost (V : ℝ) : Option RootCell → ℝ
  | none => 0
  | some c => Real.log (c.factor*V)

def nominalGain (V : ℝ) {k : Kind} : (w : List Digit) → Address k w → ℝ
  | [],_ => 0
  | _::w,a => nominalCost V (kidCode a.1).2+nominalGain V w a.2

def Kind.delay : Kind → ℝ
  | .ii => 0
  | _ => 1

theorem Kind.delay_bounds (k : Kind) : 0 ≤ k.delay ∧ k.delay ≤ 1 := by cases k <;> norm_num [delay]

theorem log_gap_scaled {x y t : ℝ} (ht : 0<t) (hx : t ≤ x) (hy : t ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y|/t := by
  have h1 : 1 ≤ x/t := (one_le_div ht).mpr hx
  have h2 : 1 ≤ y/t := (one_le_div ht).mpr hy
  have h := log_gap_on_ray h1 h2
  rw [Real.log_div (ht.trans_le hx).ne' ht.ne',Real.log_div (ht.trans_le hy).ne' ht.ne',
    sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos ht] at h
  exact h

theorem ChartNode.step_costs {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (d : Digit) (j : Kid k d) {x : ℝ} (hx : x ∈ (N.child hV d j).region) :
    let G := (N.child hV d j).logSpeed x-N.logSpeed x
    |G-nominalCost V (kidCode j).2| ≤ 200/V ∧ 0 ≤ G ∧ G ≤ Real.log (4*V+100) ∧
      ((1+(kidTag j).delay-k.delay)/2)*Real.log (V-100) ≤ G := by
  dsimp only
  have h0 : 0 < V := by linarith
  have hD : 0 < V-100 := by linarith
  cases ho : (kidCode j).2 with
  | none =>
    have he := N.duplicate_at hV d j ho x
    have hd := kid_duplicate k d j ho
    have ht : kidTag j=.ii := by rw [kidTag,hd.2.2]; rfl
    rw [he.2,sub_self,ht]
    simp only [nominalCost,sub_zero,abs_zero,Kind.delay]
    rw [hd.1]
    norm_num [Kind.delay,Real.log_nonneg (by linarith : 1 ≤ 4*V+100),h0.le] <;> positivity
  | some c =>
    let h := |(N.child hV d j).speed x/N.speed x|
    have hx' := N.child_bounds hV d j
    have he := hx'.2
    rw [ho] at he
    have hcl := he.2 x hx
    change |h-c.factor*V| ≤ 100 at hcl
    obtain ⟨hf,hF⟩ : 1 ≤ c.factor ∧ c.factor ≤ 4 := by cases c <;> norm_num [RootCell.factor]
    have hmin : V ≤ c.factor*V := by simpa using mul_le_mul_of_nonneg_right hf h0.le
    have hmax := mul_le_mul_of_nonneg_right hF h0.le
    have hLo : V-100 ≤ h := by linarith [(abs_le.mp hcl).1]
    have hHi : h ≤ 4*V+100 := by linarith [(abs_le.mp hcl).2]
    have he' := log_gap_scaled hD hLo (show V-100 ≤ c.factor*V by linarith)
    rw [N.log_multiplier hV d j hx]
    change |Real.log h-Real.log (c.factor*V)| ≤ 200/V ∧ _
    refine ⟨he'.trans ?_,Real.log_nonneg (by linarith),Real.log_le_log (by linarith) hHi,?_⟩
    · apply (div_le_div_of_nonneg_right hcl hD.le).trans
      rw [div_le_div_iff₀ hD h0]
      linarith
    · apply le_trans _ (Real.log_le_log hD hLo)
      have hh : (1+(kidTag j).delay-k.delay)/2 ≤ 1 := by
        linarith [(kidTag j).delay_bounds.2,k.delay_bounds.1]
      simpa using mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by linarith : 1 ≤ V-100))

theorem path_costs {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (w : List Digit) (a : Address k w) {x : ℝ} (hx : x ∈ (descend hV N w a).region) :
    let G := pathGain N hV w a x
    |G-nominalGain V w a| ≤ w.length*(200/V) ∧ 0 ≤ G ∧ G ≤ w.length*Real.log (4*V+100) ∧
      (((w.length:ℝ)+(terminalKind w a).delay-k.delay)/2)*Real.log (V-100) ≤ G := by
  dsimp only
  induction w generalizing k with
  | nil => simp [pathGain,descend,nominalGain,terminalKind]
  | cons d w ih =>
    let N' := N.child hV d a.1
    have hx' : x ∈ N'.region := descendant_subset hV N' w a.2 hx
    obtain ⟨h1,h2,h3,h4⟩ := N.step_costs hV d a.1 hx'
    obtain ⟨hh1,hh2,hh3,hh4⟩ := ih N' a.2 hx
    let G := N'.logSpeed x-N.logSpeed x
    let P := pathGain N' hV w a.2 x
    have hG : pathGain N hV (d::w) a x=G+P := (pathGain_cons N hV d w a x).trans (add_comm _ _)
    have ht := abs_add_le (G-nominalCost V (kidCode a.1).2) (P-nominalGain V w a.2)
    change |G-nominalCost V (kidCode a.1).2| ≤ _ at h1
    change |P-nominalGain V w a.2| ≤ _ at hh1
    change 0 ≤ G at h2
    change 0 ≤ P at hh2
    change G ≤ _ at h3
    change P ≤ _ at hh3
    change _ ≤ G at h4
    change _ ≤ P at hh4
    rw [hG]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,nominalGain,terminalKind]
    refine ⟨?_,by linarith,by nlinarith only [h3,hh3],by nlinarith only [h4,hh4]⟩
    rw [show G+P-(nominalCost V (kidCode a.1).2+nominalGain V w a.2)=
      (G-nominalCost V (kidCode a.1).2)+(P-nominalGain V w a.2) by ring]
    nlinarith only [ht,h1,hh1]

theorem weight_length_bounds {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (w : List Digit) (a : Address k w) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 1) :
    Real.exp (-(w.length*Real.log (4*V+100))) ≤ weight N hV s w a ∧ weight N hV s w a ≤ 1 := by
  obtain ⟨_,hp,hq,_⟩ := path_costs N hV w a (x:=(descend hV N w a).band.b) right_mem_uIcc
  unfold weight
  rw [Real.exp_le_exp,Real.exp_le_one_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hS hp]
  · nlinarith [mul_nonneg hs hp]

theorem weight_model_bounds {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (w : List Digit) (a : Address k w) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s*(w.length*(200/V)))*Real.exp (-s*nominalGain V w a) ≤ weight N hV s w a ∧
      weight N hV s w a ≤ Real.exp (s*(w.length*(200/V)))*Real.exp (-s*nominalGain V w a) := by
  have h := (path_costs N hV w a (x:=(descend hV N w a).band.b) right_mem_uIcc).1
  rw [neg_mul]
  apply exp_compare
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left h hs


def allSigned : List (Kind × Bool) := [(.i,true),(.ii,true),(.iii,true),(.i,false),(.ii,false),(.iii,false)]

def frontReach : ℕ → Kind → Bool → Kind → Bool → Bool
  | 0,k,s,l,σ => decide (k=l ∧ s=σ)
  | n+1,k,s,l,σ => allSigned.any (fun j => decide (0<signedAdjacency (stateCode k s) (stateCode j.1 j.2)) &&
        frontReach n j.1 j.2 l σ)

theorem all_seven (k l : Kind) (s σ : Bool) : frontReach 7 k s l σ=true := by
  cases k <;> cases l <;> cases s <;> cases σ <;> decide

theorem front_address (w : List Digit) (k l : Kind) (s σ : Bool) (h : frontReach w.length k s l σ=true) :
    ∃ a : Address k w, terminalKind w a=l ∧ terminalFlag w a s=σ := by
  induction w generalizing k s with
  | nil => exact ⟨PUnit.unit,of_decide_eq_true h⟩
  | cons d w ih =>
    simp only [List.length_cons,frontReach,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨t,τ⟩,_,hc,hr⟩ := h
    obtain ⟨j,hj,hτ⟩ := common_child k t s τ d hc
    subst t
    subst τ
    obtain ⟨a,he,hf⟩ := ih _ _ hr
    exact ⟨⟨j,a⟩,he,hf⟩

theorem seven_address {w : List Digit} (h : w.length=7) (k l : Kind) (s σ : Bool) :
    ∃ a : Address k w, terminalKind w a=l ∧ terminalFlag w a s=σ := by
  apply front_address
  rw [h]
  exact all_seven _ _ _ _

theorem address_card (k : Kind) (w : List Digit) : Fintype.card (Address k w) ≤ 5^w.length := by
  induction w generalizing k with
  | nil => change Fintype.card PUnit ≤ 5^0; simp
  | cons d w ih =>
    change Fintype.card (Σ j : Kid k d, Address (kidTag j) w) ≤ 5^(w.length+1)
    rw [Fintype.card_sigma,pow_succ]
    calc
      _ ≤ ∑ _j : Kid k d, 5^w.length := Finset.sum_le_sum (fun j _ => ih (kidTag j))
      _ = Fintype.card (Kid k d)*5^w.length := by simp
      _ ≤ _ := by
        have h : Fintype.card (Kid k d) ≤ 5 := by cases k <;> cases d <;> decide
        rw [Nat.mul_comm (5^w.length) 5]
        exact Nat.mul_le_mul_right _ h

theorem same_state_partition {V M K : ℝ} {k : Kind} (A B : ChartNode V k) (H : HasStepBound M K)
    (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) (σ : Bool) (ha : Carries A.L σ) (hb : Carries B.L σ)
    {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 1) (w : List Digit) :
    partition A hV s w ≤ Real.exp (24*K+16)*partition B hV s w := by
  unfold partition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := (weight_dominated A B H hK hV hV hVM hVM σ ha hb hs w a).2
  simp only [sub_self,abs_zero,mul_zero,add_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ _ _ _ _).le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hS (show 0 ≤ 24*K+16 by linarith)]

theorem partition_split_relaxed {V M K : ℝ} {k : Kind} (A : ChartNode V k) (H : HasStepBound M K)
    (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 1) (w v : List Digit) :
    let F := ∑ a : Address k w, weight A hV s w a*partition (descend hV A w a) hV s v
    F ≤ Real.exp (24*K+16)*partition A hV s (w++v) ∧ partition A hV s (w++v) ≤ Real.exp (24*K+16)*F := by
  let F := ∑ a : Address k w, weight A hV s w a*partition (descend hV A w a) hV s v
  have hf : 0 ≤ F := Finset.sum_nonneg (fun a _ => mul_nonneg (weight_pos _ _ _ _ _).le (partition_pos _ _ _ _).le)
  have h := branch_sum_split A H hK hV hVM hs w v
  change Real.exp (-(s*(24*K+16)))*F ≤ _ ∧ _ ≤ Real.exp (s*(24*K+16))*F at h
  have h1 : Real.exp (s*(24*K+16)) ≤ Real.exp (24*K+16) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hS (show 0 ≤ 24*K+16 by linarith)])
  refine ⟨?_,h.2.trans (mul_le_mul_of_nonneg_right h1 hf)⟩
  have h2 := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos (s*(24*K+16))).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (partition_pos _ _ _ _).le)

theorem positive_row_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p f : ι → ℝ) (q g : κ → ℝ) {X Y D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hp : ∀ i, p i ≤ 1) (hf : ∀ i, 0 ≤ f i) (hq : ∀ j, 0 ≤ q j) (hg : ∀ j, 0 ≤ g j)
    (hl : ∀ j, 1 ≤ E*q j) (hm : ∀ i, ∃ j, f i ≤ D*g j)
    (hX : X ≤ D*(∑ i, p i*f i)) (hY : (∑ j, q j*g j) ≤ D*Y) :
    X ≤ D^3*E*(Fintype.card ι)*Y := by
  have hterm (i : ι) : p i*f i ≤ D*E*(D*Y) := by
    obtain ⟨j,hj⟩ := hm i
    have he := mul_le_mul_of_nonneg_right (hl j) (hg j)
    have hsingle : q j*g j ≤ ∑ j, q j*g j :=
      Finset.single_le_sum (f:=fun j => q j*g j) (fun j _ => mul_nonneg (hq j) (hg j)) (Finset.mem_univ _)
    calc
      _ ≤ f i := by simpa using mul_le_mul_of_nonneg_right (hp i) (hf i)
      _ ≤ D*g j := hj
      _ ≤ D*(E*(q j*g j)) := mul_le_mul_of_nonneg_left (by nlinarith only [he]) hD
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsingle.trans hY) (mul_nonneg hD hE)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  nlinarith only [hX,mul_le_mul_of_nonneg_left hh hD]

theorem short_weight_lower {V M : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 1) {w : List Digit} (hw : w.length ≤ 7)
    (a : Address k w) : 1 ≤ Real.exp (7*Real.log (4*M+100))*weight A hV s w a := by
  obtain ⟨hl,_⟩ := weight_length_bounds A hV w a hs hS
  have hw' : (w.length:ℝ) ≤ 7 := by exact_mod_cast hw
  have hL := Real.log_le_log (by linarith : 0<4*V+100) (by linarith : 4*V+100 ≤ 4*M+100)
  have hln := Real.log_nonneg (by linarith : 1 ≤ 4*V+100)
  have h1 : (w.length:ℝ)*Real.log (4*V+100) ≤ 7*Real.log (4*M+100) :=
    mul_le_mul hw' hL hln (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos (7*Real.log (4*M+100))).le
  rw [← Real.exp_add] at hh
  exact (Real.one_le_exp_iff.mpr (by linarith)).trans hh


def compareFactor (M K : ℝ) := (Real.exp (24*K+16))^3*Real.exp (7*Real.log (4*M+100))*(5:ℝ)^7

theorem compare_seven {V M K : ℝ} {k l : Kind} (A : ChartNode V k) (B : ChartNode V l)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (hS : s ≤ 1) (u v : List Digit) (hu : u.length=7) :
    partition A hV s (u++v) ≤ compareFactor M K*partition B hV s (u++v) := by
  let D := Real.exp (24*K+16)
  let E := Real.exp (7*Real.log (4*M+100))
  let f (a : Address k u) := partition (descend hV A u a) hV s v
  let g (b : Address l u) := partition (descend hV B u b) hV s v
  obtain ⟨σ,hσ⟩ := A.L.has_flag hV
  obtain ⟨τ,hτ⟩ := B.L.has_flag hV
  have hmatch (a : Address k u) : ∃ b : Address l u, f a ≤ D*g b := by
    obtain ⟨b,hb,ht⟩ := seven_address hu l (terminalKind u a) τ (terminalFlag u a σ)
    have hA := descendant_carries hV A u a σ hσ
    have hB := descendant_carries hV B u b τ hτ
    rw [ht] at hB
    have compare {l' k' : Kind} (hlk : l'=k') (U : ChartNode V k') (W : ChartNode V l') (z : Bool)
        (hU : Carries U.L z) (hW : Carries W.L z) :
        partition U hV s v ≤ D*partition W hV s v := by
      subst l'
      exact same_state_partition _ _ H hK hV hVM z hU hW hs hS v
    exact ⟨b,compare hb _ _ _ hA hB⟩
  have h := positive_row_bound (weight A hV s u) f (weight B hV s u) g
    (hD:=(Real.exp_pos _).le) (hE:=(Real.exp_pos _).le)
    (fun a => (weight_length_bounds _ _ _ a hs hS).2)
    (fun a => (partition_pos _ _ _ _).le) (fun a => (weight_pos _ _ _ _ _).le) (fun a => (partition_pos _ _ _ _).le)
    (fun b => short_weight_lower B hV hVM hs hS hu.le b) hmatch
    (partition_split_relaxed A H hK hV hVM hs hS u v).2 (partition_split_relaxed B H hK hV hVM hs hS u v).1
  have hn := address_card k u
  rw [hu] at hn
  have hn' : (Fintype.card (Address k u):ℝ) ≤ (5:ℝ)^7 := by exact_mod_cast hn
  apply h.trans
  unfold compareFactor
  gcongr
  exact (partition_pos _ _ _ _).le

theorem partition_compare {V M K : ℝ} {k l : Kind} (A : ChartNode V k) (B : ChartNode V l)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (hS : s ≤ 1) (w : List Digit) : partition A hV s w ≤ compareFactor M K*partition B hV s w := by
  by_cases h : 7 ≤ w.length
  · have hh := compare_seven A B H hK hV hVM hs hS (w.take 7) (w.drop 7) (by simp [Nat.min_eq_left h])
    simpa only [List.take_append_drop] using hh
  · have hw : w.length ≤ 7 := by omega
    obtain ⟨b⟩ := addressNonempty l w
    let E := Real.exp (7*Real.log (4*M+100))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hp := short_weight_lower B hV hVM hs hS hw b
    have hb : weight B hV s w b ≤ partition B hV s w :=
      Finset.single_le_sum (f:=weight B hV s w) (fun j _ => (weight_pos _ _ _ _ j).le) (Finset.mem_univ _)
    have h1 : 1 ≤ E*partition B hV s w := hp.trans (mul_le_mul_of_nonneg_left hb hE)
    have h2 : partition A hV s w ≤ (Fintype.card (Address k w):ℝ) := by
      unfold partition
      calc
        _ ≤ ∑ _ : Address k w, (1:ℝ) := Finset.sum_le_sum (fun j _ => (weight_length_bounds A hV w j hs hS).2)
        _ = _ := by simp
    have hc : (Fintype.card (Address k w):ℝ) ≤ (5:ℝ)^7 := by
      exact_mod_cast (address_card k w).trans (Nat.pow_le_pow_right (by decide : 0<5) hw)
    have h3 : 1 ≤ (Real.exp (24*K+16))^3 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith))
    have hg := mul_le_mul_of_nonneg_left h1 (by norm_num : 0 ≤ (5:ℝ)^7)
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (mul_nonneg hE (by norm_num : 0 ≤ (5:ℝ)^7)) (partition_pos B hV s w).le)
    unfold compareFactor
    change _ ≤ (Real.exp (24*K+16))^3*E*(5:ℝ)^7*partition B hV s w
    nlinarith only [h2,hc,hg,h4]

def referenceZ (V : ℝ) (hV : 512 ≤ V) (s : ℝ) (w : List Digit) :=
  partition (referenceNode V .i true) hV s w

def logZ (V : ℝ) (hV : 512 ≤ V) (s : ℝ) (w : List Digit) := Real.log (referenceZ V hV s w)

theorem quasi_logZ {V M K : ℝ} (H : HasStepBound M K) (hK : 0 ≤ K) (hV : 512 ≤ V) (hVM : V+3 ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 1) (u v : List Digit) :
    |logZ V hV s (u++v)-logZ V hV s u-logZ V hV s v| ≤ 24*K+16+Real.log (compareFactor M K) := by
  let A := referenceNode V .i true
  let U := compareFactor M K
  let D := Real.exp (24*K+16)
  let F := ∑ a : Address .i u, weight A hV s u a*partition (descend hV A u a) hV s v
  have hU : 0 < U := by dsimp [U,compareFactor]; positivity
  have hD : 0 < D := Real.exp_pos _
  have hu := partition_pos A hV s u
  have hv := partition_pos A hV s v
  have hw := partition_pos A hV s (u++v)
  have hsp := partition_split_relaxed A H hK hV hVM hs hS u v
  change F ≤ D*partition A hV s (u++v) ∧ partition A hV s (u++v) ≤ D*F at hsp
  have hF : F ≤ U*(partition A hV s u*partition A hV s v) := by
    dsimp only [F]
    conv_rhs => rw [show U*(partition A hV s u*partition A hV s v)=partition A hV s u*(U*partition A hV s v) by ring]
    unfold partition
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (partition_compare _ A H hK hV hVM hs hS v) (weight_pos _ _ _ _ _).le
  have hB : partition A hV s u*partition A hV s v ≤ U*F := by
    dsimp only [F]
    conv_lhs => rw [partition,Finset.sum_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (partition_compare A _ H hK hV hVM hs hS v) (weight_pos _ _ _ _ _).le
  have hhigh := Real.log_le_log hw (hsp.2.trans (mul_le_mul_of_nonneg_left hF hD.le))
  have hlow := Real.log_le_log (mul_pos hu hv) (hB.trans (mul_le_mul_of_nonneg_left hsp.1 hU.le))
  rw [Real.log_mul hD.ne' (mul_pos hU (mul_pos hu hv)).ne',Real.log_mul hU.ne' (mul_pos hu hv).ne',
    Real.log_mul hu.ne' hv.ne'] at hhigh
  rw [Real.log_mul hu.ne' hv.ne',Real.log_mul hU.ne' (mul_pos hD hw).ne',Real.log_mul hD.ne' hw.ne'] at hlow
  have hd : Real.log D=24*K+16 := Real.log_exp _
  change |Real.log (partition A hV s (u++v))-Real.log (partition A hV s u)-Real.log (partition A hV s v)| ≤
    24*K+16+Real.log U
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem repeat_error {A : ℕ → ℝ} {C : ℝ} (h : ∀ m n, |A (m+n)-A m-A n| ≤ C) (m n : ℕ) :
    |A ((n+1)*m)-((n:ℝ)+1)*A m| ≤ (n:ℝ)*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h ((n+1)*m) m
    obtain ⟨h0,h1⟩ := abs_le.mp hh
    obtain ⟨i0,i1⟩ := abs_le.mp ih
    rw [Nat.add_mul (n+1) 1 m,one_mul]
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem common_slope {A : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, |A (m+n)-A m-A n| ≤ C) :
    ∃ P : ℝ, ∀ n, |A n-(n:ℝ)*P| ≤ C := by
  let lo (k : ℕ) := (A (k+1)-C)/((k:ℝ)+1)
  let hi (k : ℕ) := (A (k+1)+C)/((k:ℝ)+1)
  have hs (k l : ℕ) : lo k ≤ hi l := by
    unfold lo hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨h0,h1⟩ := abs_le.mp (repeat_error h (k+1) l)
    have h2 := (abs_le.mp (repeat_error h (l+1) k)).2
    rw [Nat.mul_comm (k+1) (l+1)] at h2
    linarith
  let P := sSup (range lo)
  have hb : BddAbove (range lo) := ⟨hi 0,by rintro _ ⟨k,rfl⟩; exact hs k 0⟩
  refine ⟨P,?_⟩
  intro n
  cases n with
  | zero => simpa [abs_neg] using h 0 0
  | succ k =>
    have hl : lo k ≤ P := le_csSup hb (mem_range_self k)
    have hu : P ≤ hi k := csSup_le (range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact hs j k)
    have hp : 0<(k:ℝ)+1 := by positivity
    have h1 := (div_le_iff₀ hp).mp hl
    have h2 := (le_div_iff₀ hp).mp hu
    push_cast
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def copies {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | n+1 => copies w n ++ w

theorem copies_add {α : Type*} (w : List α) (m n : ℕ) :
    copies w (m+n)=copies w m++copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change copies w (m+n)++w=copies w m++(copies w n++w)
    rw [ih,List.append_assoc]

theorem copies_length {α : Type*} (w : List α) (m : ℕ) :
    (copies w m).length=m*w.length := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp [copies,ih,Nat.succ_mul]

theorem word_pressure {α : Type*} (L : List α → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v, |L (u++v)-L u-L v| ≤ C) (w : List α) :
    ∃ P : ℝ, ∀ n, |L (copies w n)-(n:ℝ)*P| ≤ C := by
  apply common_slope (A:=fun n => L (copies w n)) hC
  intro m n
  simpa only [copies_add] using h (copies w m) (copies w n)

theorem flatten_pressure {α : Type*} (L : List α → ℝ) {C : ℝ}
    (h : ∀ u v, |L (u++v)-L u-L v| ≤ C) (W : List (List α)) :
    |L W.flatten-(W.map L).sum| ≤ ((W.length:ℝ)+1)*C := by
  induction W with
  | nil => simpa [abs_neg] using h [] []
  | cons w W ih =>
    obtain ⟨h0,h1⟩ := abs_le.mp (h w W.flatten)
    obtain ⟨i0,i1⟩ := abs_le.mp ih
    simp only [List.flatten_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩


def gold (x q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 2*q*x, 0, x; x, 0, 0]
def silver (x q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, x, 0; (2*q^2+q)*x, 0, 2*q*x; 2*q*x, 0, x]

theorem gold_det (x q : ℝ) : (1 - gold x q).det = 1 - 2*q*x - x^2 := by
  simp [Matrix.det_fin_three, gold, Matrix.one_apply]
  <;> ring

theorem silver_det (x q : ℝ) : (1 - silver x q).det =
    1 - x - (2*q^2+q)*x^2 + (q-2*q^2)*x^3 := by
  simp [Matrix.det_fin_three, silver, Matrix.one_apply]
  <;> ring

theorem determinant_relation (x q : ℝ) :
    (1-silver x q).det = (1+x)*(1-gold x q).det +
      (q-1)*x*(2-(2*q+1)*x*(1+x)) := by
  rw [gold_det, silver_det]
  ring

def leadingRoot : ℝ := Real.sqrt 2 - 1

theorem common_root : (1-gold leadingRoot 1).det = 0 ∧ (1-silver leadingRoot 1).det = 0 := by
  have h : (1-gold leadingRoot 1).det = 0 := by
    rw [gold_det]
    dsimp [leadingRoot]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨h, by rw [determinant_relation, h]; ring⟩

theorem separation_coefficient : 0 < leadingRoot*(2-3*leadingRoot*(1+leadingRoot)) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hp : 4/3 < Real.sqrt 2 := by nlinarith
  have hm : 2-3*leadingRoot*(1+leadingRoot) = 3*Real.sqrt 2 - 4 := by
    dsimp [leadingRoot]
    nlinarith
  rw [hm]
  exact mul_pos (show 0 < Real.sqrt 2 - 1 by linarith) (by linarith)

theorem model_separation {x q : ℝ} (hq : q < 1) (hx : 0 < x)
    (hc : 0 < 2-(2*q+1)*x*(1+x)) (h : (1-gold x q).det = 0) :
    (1-silver x q).det < 0 := by
  rw [determinant_relation, h, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hq) hx) hc

theorem minimum_not_differentiable {f g : ℝ → ℝ} {p q t : ℝ}
    (hf : HasDerivAt f p t) (hg : HasDerivAt g q t)
    (he : f t = g t) (hp : p ≠ q) :
    ¬ DifferentiableAt ℝ (fun s => min (f s) (g s)) t := by
  intro h
  let m := fun s => min (f s) (g s)
  have hm : HasDerivAt m (deriv m t) t := h.hasDerivAt
  have hfmin : IsLocalMin (fun s => f s - m s) t := by
    filter_upwards [] with y
    change f t - min (f t) (g t) ≤ f y - min (f y) (g y)
    rw [he, min_self, sub_self]
    exact sub_nonneg.mpr (min_le_left _ _)
  have hgmin : IsLocalMin (fun s => g s - m s) t := by
    filter_upwards [] with y
    change g t - min (f t) (g t) ≤ g y - min (f y) (g y)
    rw [he, min_self, sub_self]
    exact sub_nonneg.mpr (min_le_right _ _)
  exact hp ((sub_eq_zero.mp (hfmin.hasDerivAt_eq_zero (hf.sub hm))).trans
    (sub_eq_zero.mp (hgmin.hasDerivAt_eq_zero (hg.sub hm))).symm)

open scoped Matrix

def goldenVector (x : ℝ) : Fin 3 → ℝ := ![1,1,x]
def silverVector (x q : ℝ) : Fin 3 → ℝ := ![1,1/x,2*q*x/(1-x)]
def middle : Fin 3 → ℝ := ![0,1,0]

theorem golden_vector (x q : ℝ) :
    gold x q *ᵥ goldenVector x = goldenVector x - (1-gold x q).det • middle := by
  rw [gold_det]
  funext i
  fin_cases i <;> simp [goldenVector,middle,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    gold_det,gold] <;> ring

theorem silver_vector {x q : ℝ} (hx : x ≠ 0) (hu : 1-x ≠ 0) :
    silver x q *ᵥ silverVector x q =
      silverVector x q - ((1-silver x q).det/(x*(1-x))) • middle := by
  rw [silver_det]
  funext i
  fin_cases i <;> simp [silverVector,middle,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    silver_det,silver] <;> field_simp <;> ring

theorem vector_cube {A : Matrix (Fin 3) (Fin 3) ℝ} {v e : Fin 3 → ℝ} {b : ℝ}
    (h : A *ᵥ v = v-b • e) :
    (A^3) *ᵥ v = v-b • (e+A *ᵥ e+A *ᵥ (A *ᵥ e)) := by
  rw [show A^3=A*(A*A) by noncomm_ring,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]
  simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,h,smul_sub,smul_add]
  abel

theorem golden_spread (x q : ℝ) :
    middle+gold x q *ᵥ middle+gold x q *ᵥ (gold x q *ᵥ middle)=![1,1+2*q*x,x] := by
  funext i
  fin_cases i <;> simp [middle,Matrix.mulVec,dotProduct,Fin.sum_univ_three,gold,Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring

theorem silver_spread (x q : ℝ) :
    middle+silver x q *ᵥ middle+silver x q *ᵥ (silver x q *ᵥ middle)=
      ![x,1+(2*q^2+q)*x^2,2*q*x^2] := by
  funext i
  fin_cases i <;> simp [middle,Matrix.mulVec,dotProduct,Fin.sum_univ_three,silver,Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring

theorem alternating_return (x q : ℝ) : (gold x q*silver x q) 0 0=(2*q^2+q)*x := by
  simp [gold,silver,Matrix.mul_apply,Fin.sum_univ_three]

theorem alternating_positive : 1<(gold leadingRoot 1*silver leadingRoot 1) 0 0 := by
  rw [alternating_return]
  dsimp [leadingRoot]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]

theorem posMatrix_mono {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    {v w : ι → ℝ} (h : v ≤ w) : M *ᵥ v ≤ M *ᵥ w := by
  intro i
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j))

theorem vector_iter_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hlo : l • v ≤ A *ᵥ v) (hhi : A *ᵥ v ≤ h • v) (n : ℕ) :
    l^n • v ≤ A^n *ᵥ v ∧ A^n *ᵥ v ≤ h^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A,← Matrix.mulVec_mulVec,pow_succ' l,pow_succ' h]
    have ha := posMatrix_mono A hA ih.1
    have hb := posMatrix_mono A hA ih.2
    rw [Matrix.mulVec_smul] at ha hb
    refine ⟨?_,?_⟩
    · intro i
      have hv := mul_le_mul_of_nonneg_left (hlo i) (pow_nonneg hl n)
      have hw := ha i
      simp only [Pi.smul_apply,smul_eq_mul] at hv hw ⊢
      nlinarith only [hv,hw]
    · intro i
      have hv := mul_le_mul_of_nonneg_left (hhi i) (pow_nonneg hh n)
      have hw := hb i
      simp only [Pi.smul_apply,smul_eq_mul] at hv hw ⊢
      nlinarith only [hv,hw]


def branchWeight (x q : ℝ) : Option RootCell → ℝ
  | none => 1
  | some .single => x
  | some .twoLeft | some .twoRight | some .threeCenter => q*x
  | some .threeLeft | some .threeRight => q^2*x

def digitModel (x q : ℝ) : Digit → Matrix (Fin 3) (Fin 3) ℝ
  | .one => gold x q
  | .two => silver x q

theorem real_branch_weight (V s : ℝ) (hV : 0 < V) (o : Option RootCell) :
    Real.exp (-s*nominalCost V o)=branchWeight (Real.exp (-s*Real.log V)) (Real.exp (-s*Real.log 2)) o := by
  have h4 : Real.log 4=Real.log 2+Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  cases o with
  | none => simp [nominalCost,branchWeight]
  | some c =>
    cases c <;> simp [nominalCost,RootCell.factor,branchWeight,Real.log_mul,hV.ne',
      h4,mul_add,Real.exp_add,pow_two] <;> ring

theorem step_model_vector (x q : ℝ) (d : Digit) (k : Kind) (v : Fin 3 → ℝ) :
    (∑ j : Kid k d, branchWeight x q (kidCode j).2*v (kindCode (kidTag j)))=
      (digitModel x q d *ᵥ v) (kindCode k) := by
  let f (ac : Arrow × Option RootCell) := branchWeight x q ac.2*v (kindCode ac.1.dst)
  change (∑ j : Fin (childTable k d).length, f ((childTable k d)[j.val]))=_
  rw [Fin.sum_univ_fun_getElem]
  cases k <;> cases d <;> simp [childTable,f,branchWeight,kindCode,Arrow.dst,digitModel,gold,silver,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

def nominalMatrix (V s : ℝ) (w : List Digit) :=
  (w.map (digitModel (Real.exp (-s*Real.log V)) (Real.exp (-s*Real.log 2)))).prod

theorem model_action {V : ℝ} (hV : 0<V) (s : ℝ) (w : List Digit) (k : Kind) (v : Fin 3 → ℝ) :
    (∑ a : Address k w, Real.exp (-s*nominalGain V w a)*v (kindCode (terminalKind w a)))=
      (nominalMatrix V s w *ᵥ v) (kindCode k) := by
  induction w generalizing k with
  | nil =>
    change (∑ _ : PUnit, Real.exp (-s*0)*v (kindCode k))=_
    simp [nominalMatrix]
  | cons d w ih =>
    change (∑ a : (Σ j : Kid k d, Address (kidTag j) w), Real.exp
      (-s*(nominalCost V (kidCode a.1).2+nominalGain V w a.2))*v (kindCode (terminalKind w a.2)))=_
    rw [Fintype.sum_sigma]
    simp only [mul_add,Real.exp_add,mul_assoc,← Finset.mul_sum,ih,real_branch_weight _ _ hV]
    rw [step_model_vector]
    simp [nominalMatrix,Matrix.mulVec_mulVec]

def modelCount (V s : ℝ) (w : List Digit) : ℝ := (nominalMatrix V s w *ᵥ (fun _ => 1)) 0

theorem modelCount_eq {V : ℝ} (hV : 0<V) (s : ℝ) (w : List Digit) :
    modelCount V s w=∑ a : Address .i w, Real.exp (-s*nominalGain V w a) := by
  simpa [modelCount,kindCode] using (model_action hV s w .i (fun _ => 1)).symm

theorem modelCount_pos {V : ℝ} (hV : 0<V) (s : ℝ) (w : List Digit) : 0 < modelCount V s w := by
  rw [modelCount_eq hV]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem logZ_model {V s : ℝ} (hV : 512 ≤ V) (hs : 0 ≤ s) (w : List Digit) :
    |logZ V hV s w-Real.log (modelCount V s w)| ≤ w.length*(200*s/V) := by
  let A := referenceNode V .i true
  have hz := partition_pos A hV s w
  have hm := modelCount_pos (by linarith : 0<V) s w
  have he := modelCount_eq (by linarith : 0<V) s w
  have hb : Real.exp (-s*(w.length*(200/V)))*modelCount V s w ≤ partition A hV s w ∧
      partition A hV s w ≤ Real.exp (s*(w.length*(200/V)))*modelCount V s w := by
    rw [he]
    unfold partition
    simp only [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun a _ => (weight_model_bounds A hV w a hs).1),
      Finset.sum_le_sum (fun a _ => (weight_model_bounds A hV w a hs).2)⟩
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hm) hb.1
  have hh := Real.log_le_log hz hb.2
  rw [Real.log_mul (Real.exp_pos _).ne' hm.ne',Real.log_exp] at hl hh
  change |Real.log (partition A hV s w)-Real.log (modelCount V s w)| ≤ _
  simp only [div_eq_mul_inv] at hl hh ⊢
  exact abs_le.mpr ⟨by nlinarith only [hl],by nlinarith only [hh]⟩

theorem nominalMatrix_append (V s : ℝ) (w v : List Digit) :
    nominalMatrix V s (w++v)=nominalMatrix V s w*nominalMatrix V s v := by
  simp [nominalMatrix]

theorem nominalMatrix_copies (V s : ℝ) (w : List Digit) (n : ℕ) :
    nominalMatrix V s (copies w n)=(nominalMatrix V s w)^n := by
  induction n with
  | zero => simp [copies,nominalMatrix]
  | succ n ih => rw [copies,nominalMatrix_append,ih,pow_succ]


def BoundedRate (A : ℕ → ℝ) (r : ℝ) := ∃ C ≥ 0, ∀ n, |A n-(n:ℝ)*r| ≤ C

theorem slope_of_bound {P Q B : ℝ} (h : ∀ n : ℕ, (n:ℝ)*P ≤ n*Q+B) : P ≤ Q := by
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt (B/(P-Q))
  have hh := (div_lt_iff₀ (sub_pos.mpr hn)).mp hk
  nlinarith only [h k,hh]

theorem BoundedRate.le_of_compare {A B : ℕ → ℝ} {p q h C : ℝ}
    (ha : BoundedRate A p) (hb : BoundedRate B q) (hAB : ∀ n, A n ≤ B n+n*h+C) : p ≤ q+h := by
  obtain ⟨U,_,hU⟩ := ha
  obtain ⟨V,_,hV⟩ := hb
  apply slope_of_bound (B:=C+U+V)
  intro n
  nlinarith only [(abs_le.mp (hU n)).1,(abs_le.mp (hV n)).2,hAB n]

theorem BoundedRate.multiple {A : ℕ → ℝ} {p : ℝ} (h : BoundedRate A p) (k : ℕ) :
    BoundedRate (fun n => A (k*n)) ((k:ℝ)*p) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro n
  simpa only [Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using h (k*n)

theorem BoundedRate.limit {A : ℕ → ℝ} {p : ℝ} (h : BoundedRate A p) :
    Tendsto (fun n : ℕ => A n/n) atTop (𝓝 p) := by
  obtain ⟨C,hC,h⟩ := h
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq,show A n/n-p=(A n-n*p)/n by field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h n) hp.le

theorem growth_test_upper {A B : ℕ → ℝ} {p E D u : ℝ} (h : BoundedRate A p)
    (hD : 0<D) (hu : 0<u) (k : ℕ) (herr : ∀ n, |A n-Real.log (B n)| ≤ n*E)
    (hB : ∀ n, 0 < B n) (htest : ∀ n, B (k*n) ≤ D*u^n) :
    (k:ℝ)*p ≤ Real.log u+k*E := by
  obtain ⟨C,hC,hA⟩ := h
  apply slope_of_bound (B:=C+Real.log D)
  intro n
  have hh := Real.log_le_log (hB _) (htest n)
  rw [Real.log_mul hD.ne' (pow_pos hu _).ne',Real.log_pow] at hh
  have h1 := (abs_le.mp (hA (k*n))).1
  have h2 := (abs_le.mp (herr (k*n))).2
  push_cast at h1 h2
  nlinarith only [hh,h1,h2]

theorem growth_test_lower {A B : ℕ → ℝ} {p E D u : ℝ} (h : BoundedRate A p)
    (hD : 0<D) (hu : 0<u) (k : ℕ) (herr : ∀ n, |A n-Real.log (B n)| ≤ n*E)
    (htest : ∀ n, D*u^n ≤ B (k*n)) :
    Real.log u-k*E ≤ (k:ℝ)*p := by
  obtain ⟨C,hC,hA⟩ := h
  apply slope_of_bound (B:=C-Real.log D)
  intro n
  have hh := Real.log_le_log (mul_pos hD (pow_pos hu _)) (htest n)
  rw [Real.log_mul hD.ne' (pow_pos hu _).ne',Real.log_pow] at hh
  have h1 := (abs_le.mp (hA (k*n))).2
  have h2 := (abs_le.mp (herr (k*n))).1
  push_cast at h1 h2
  nlinarith only [hh,h1,h2]

theorem matrix_pow_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (n : ℕ) : ∀ i j, 0 ≤ (A^n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih _ _) (hn _ _))

theorem matrix_positive_comparison {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) {l h a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (VA : ∀ i, a*v i ≤ 1) (VB : ∀ i, 1 ≤ b*v i) (n : ℕ) (i : ι)
    (lower : l^n • v ≤ A^n *ᵥ v) (upper : A^n *ᵥ v ≤ h^n • v) :
    (a*v i)*l^n ≤ (A^n *ᵥ (fun _ => 1)) i ∧ (A^n *ᵥ (fun _ => 1)) i ≤ (b*v i)*h^n := by
  have h1 : (A^n *ᵥ (a • v)) i ≤ (A^n *ᵥ (fun _ => 1)) i :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (VA j) (matrix_pow_nonnegative A hn n i j))
  have h2 : (A^n *ᵥ (fun _ => 1)) i ≤ (A^n *ᵥ (b • v)) i :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (VB j) (matrix_pow_nonnegative A hn n i j))
  rw [Matrix.mulVec_smul] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (lower i) ha
  have h4 := mul_le_mul_of_nonneg_left (upper i) hb
  simp only [Pi.smul_apply,smul_eq_mul] at h1 h2 h3 h4
  exact ⟨by nlinarith only [h1,h3],by nlinarith only [h2,h4]⟩


def boxProduct {a b l L u U : ℝ} (ha : a ∈ Icc l L) (hb : b ∈ Icc u U)
    (hl : 0 ≤ l) (hu : 0 ≤ u) : a*b ∈ Icc (l*u) (L*U) :=
  ⟨mul_le_mul ha.1 hb.1 hu (hl.trans ha.1),mul_le_mul ha.2 hb.2 (hu.trans hb.1) (hl.trans (ha.1.trans ha.2))⟩

theorem determinant_box {x q : ℝ} (hx : x ∈ Icc (4/10:ℝ) (43/100)) (hq : q ∈ Icc (99/100:ℝ) 1) :
    |(1-gold x q).det| ≤ 1/5 ∧ |(1-silver x q).det| ≤ 1/5 ∧
    1/20 ≤ x*(2-(2*q+1)*x*(1+x)) ∧ x*(2-(2*q+1)*x*(1+x)) ≤ 1 ∧
    23/20 ≤ (2*q^2+q)*x ∧ (x=4/10 → 1/25 ≤ (1-silver x q).det) ∧
    (x=43/100 → (1-silver x q).det ≤ -(1/25)) := by
  have q2 := boxProduct hq hq (by norm_num) (by norm_num)
  have hA : 2*q^2+q ∈ Icc (295/100:ℝ) 3 :=
    ⟨by nlinarith only [q2.1,hq.1],by nlinarith only [q2.2,hq.2]⟩
  have hB : 2*q^2-q ∈ Icc (96/100:ℝ) (101/100) :=
    ⟨by nlinarith only [q2.1,hq.2],by nlinarith only [q2.2,hq.1]⟩
  have x2 := boxProduct hx hx (by norm_num) (by norm_num)
  have x3 := boxProduct x2 hx (by norm_num) (by norm_num)
  have ha := boxProduct hA x2 (by norm_num) (by norm_num)
  have hb := boxProduct hB x3 (by norm_num) (by norm_num)
  have hqx := boxProduct hq hx (by norm_num) (by norm_num)
  have h1 : 2*q+1 ∈ Icc (2:ℝ) 3 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have h2 : 1+x ∈ Icc (14/10:ℝ) (143/100) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hc := boxProduct (boxProduct h1 hx (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)
  have hd : 2-(2*q+1)*x*(1+x) ∈ Icc (3/20:ℝ) 2 := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have he := boxProduct hx hd (by norm_num) (by norm_num)
  have hf := boxProduct hA hx (by norm_num) (by norm_num)
  rw [gold_det,silver_det]
  refine ⟨abs_le.mpr ⟨by nlinarith only [hqx.2,x2.2],by nlinarith only [hqx.1,x2.1]⟩,
    abs_le.mpr ⟨by nlinarith only [ha.2,hb.2,hx.2],by nlinarith only [ha.1,hb.1,hx.1]⟩,
    by linarith [he.1],by linarith [he.2],by linarith [hf.1],?_,?_⟩
  · rintro rfl; nlinarith only [hA.2,hB.2]
  · rintro rfl; nlinarith only [hA.1,hB.1]

def trialVector (x q : ℝ) : Digit → (Fin 3 → ℝ)
  | .one => goldenVector x
  | .two => silverVector x q

def cubeRatio (x q : ℝ) : Digit → (Fin 3 → ℝ)
  | .one => ![1,1+2*q*x,1]
  | .two => ![1/(1-x),(1+(2*q^2+q)*x^2)/(1-x),1]

theorem model_cube_formula {x q : ℝ} (hx : x≠0) (h1 : 1-x≠0) (d : Digit) (i : Fin 3) :
    ((digitModel x q d)^3 *ᵥ trialVector x q d) i=
      (1-(1-digitModel x q d).det*cubeRatio x q d i)*trialVector x q d i := by
  cases d with
  | one =>
    change ((gold x q)^3 *ᵥ goldenVector x) i=_
    rw [vector_cube (golden_vector x q),golden_spread]
    fin_cases i <;> simp [digitModel,cubeRatio,trialVector,goldenVector] <;> ring
  | two =>
    change ((silver x q)^3 *ᵥ silverVector x q) i=_
    rw [vector_cube (silver_vector (q:=q) hx h1),silver_spread]
    fin_cases i <;> simp [digitModel,cubeRatio,trialVector,silverVector] <;> field_simp <;> ring

theorem trial_box {x q : ℝ} (hx : x ∈ Icc (4/10:ℝ) (43/100)) (hq : q ∈ Icc (99/100:ℝ) 1)
    (d : Digit) (i : Fin 3) :
    trialVector x q d i ∈ Icc (1/4:ℝ) 4 ∧ cubeRatio x q d i ∈ Icc (1:ℝ) 4 := by
  have hx0 : 0<x := by linarith [hx.1]
  have hx1 : 0<1-x := by linarith [hx.2]
  have hqx := boxProduct hq hx (by norm_num) (by norm_num)
  have q2 := boxProduct hq hq (by norm_num) (by norm_num)
  have x2 := boxProduct hx hx (by norm_num) (by norm_num)
  have hA : 2*q^2+q ∈ Icc (295/100:ℝ) 3 :=
    ⟨by nlinarith only [q2.1,hq.1],by nlinarith only [q2.2,hq.2]⟩
  have ha := boxProduct hA x2 (by norm_num) (by norm_num)
  cases d <;> fin_cases i <;>
    norm_num [trialVector,cubeRatio,goldenVector,silverVector,Set.mem_Icc,
      le_div_iff₀ hx0,div_le_iff₀ hx0,le_div_iff₀ hx1,div_le_iff₀ hx1]
  all_goals repeat' apply And.intro
  all_goals try simp only [inv_eq_one_div,le_div_iff₀ hx0,div_le_iff₀ hx0,le_div_iff₀ hx1,div_le_iff₀ hx1]
  all_goals nlinarith only [hx.1,hx.2,hqx.1,hqx.2,ha.1,ha.2]

theorem model_nonnegative {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (d : Digit) :
    ∀ i j, 0 ≤ digitModel x q d i j := by
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [digitModel,gold,silver] <;> positivity

def cubeLow (f : ℝ) := min (1-f) (1-4*f)
def cubeHigh (f : ℝ) := max (1-f) (1-4*f)

theorem cube_bound_scalar {f r : ℝ} (hr : r ∈ Icc (1:ℝ) 4) :
    cubeLow f ≤ 1-f*r ∧ 1-f*r ≤ cubeHigh f := by
  by_cases h : 0 ≤ f
  · rw [cubeLow,min_eq_right (by linarith),cubeHigh,max_eq_left (by linarith)]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hr.2 h],by nlinarith only [mul_le_mul_of_nonneg_left hr.1 h]⟩
  · have hf : f ≤ 0 := le_of_not_ge h
    rw [cubeLow,min_eq_left (by linarith),cubeHigh,max_eq_right (by linarith)]
    exact ⟨by nlinarith only [mul_le_mul_of_nonpos_left hr.1 hf],by nlinarith only [mul_le_mul_of_nonpos_left hr.2 hf]⟩

theorem model_cube_growth {x q : ℝ} (hx : x ∈ Icc (4/10:ℝ) (43/100)) (hq : q ∈ Icc (99/100:ℝ) 1)
    (d : Digit) (n : ℕ) :
    let A := digitModel x q d
    let f := (1-A).det
    (1/4:ℝ)*(cubeLow f)^n ≤ (A^(3*n) *ᵥ (fun _ => 1)) 0 ∧
      (A^(3*n) *ᵥ (fun _ => 1)) 0 ≤ 4*(cubeHigh f)^n := by
  let A := digitModel x q d
  let v := trialVector x q d
  let f := (1-A).det
  have hn := model_nonnegative (by linarith [hx.1] : 0 ≤ x) (by linarith [hq.1] : 0 ≤ q) d
  have hn' := matrix_pow_nonnegative A hn 3
  have hf : |f| ≤ 1/5 := by
    dsimp only [f,A]
    cases d
    · exact (determinant_box hx hq).1
    · exact (determinant_box hx hq).2.1
  have hl : 0 < cubeLow f := lt_min (by linarith [(abs_le.mp hf).2]) (by linarith [(abs_le.mp hf).2])
  have hh : 0 < cubeHigh f := hl.trans_le (min_le_max)
  have bound (i : Fin 3) : cubeLow f*v i ≤ ((A^3) *ᵥ v) i ∧ ((A^3) *ᵥ v) i ≤ cubeHigh f*v i := by
    have hvec := (trial_box hx hq d i).1.1
    have hf' := model_cube_formula (q:=q) (by linarith [hx.1] : x≠0) (by linarith [hx.2] : 1-x≠0) d i
    change ((A^3)*ᵥ v) i=(1-f*cubeRatio x q d i)*v i at hf'
    rw [hf']
    have hr := cube_bound_scalar (f:=f) (trial_box hx hq d i).2
    exact ⟨mul_le_mul_of_nonneg_right hr.1 (by linarith),mul_le_mul_of_nonneg_right hr.2 (by linarith)⟩
  have hiter := vector_iter_sandwich (A^3) hn' v hl.le hh.le (fun i => (bound i).1) (fun i => (bound i).2) n
  have hcomp := matrix_positive_comparison (A^3) hn' v (a:=1/4) (b:=4) (by norm_num) (by norm_num)
    (fun i => by have h := (trial_box hx hq d i).1.2; change _*trialVector x q d i ≤ _; linarith)
    (fun i => by have h := (trial_box hx hq d i).1.1; change _ ≤ _*trialVector x q d i; linarith)
    n 0 hiter.1 hiter.2
  have hv : v 0=1 := by cases d <;> simp [v,trialVector,goldenVector,silverVector]
  simpa only [hv,mul_one,← pow_mul] using hcomp


structure WordEstimate (A : List Digit → ℝ) (C g b a : ℝ) : Prop where
  bound : 0 ≤ C
  join : ∀ u v, |A (u++v)-A u-A v| ≤ C
  gold : ∀ k : ℕ, |A (List.replicate k Digit.one)-k*g| ≤ C
  silver : ∀ k : ℕ, |A (List.replicate k Digit.two)-k*b| ≤ C
  alt : ∀ k : ℕ, |A (copies [Digit.one,Digit.two] k)-2*k*a| ≤ C

theorem copies_single {α : Type*} (x : α) (k : ℕ) : copies [x] k=List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,ih,List.replicate_succ']

theorem word_linear {A : List Digit → ℝ} {C g b a : ℝ} (h : WordEstimate A C g b a) :
    ∃ B ≥ 0, ∀ w, |A w| ≤ B*(w.length+1) := by
  let B := |A []|+|A [.one]|+|A [.two]|+C
  have h1 : ∀ k : Digit, |A [k]|+C ≤ B := by
    intro k
    cases k <;> dsimp [B] <;> linarith [abs_nonneg (A []),abs_nonneg (A [.one]),abs_nonneg (A [.two])]
  have H := h.bound
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro w
  induction w with
  | nil => simp [B]; linarith [abs_nonneg (A [.one]),abs_nonneg (A [.two])]
  | cons i w ih =>
    have he := h.join [i] w
    change |A (i::w)-A [i]-A w| ≤ C at he
    have hh := abs_add_le (A (i::w)-A [i]-A w) (A [i]+A w)
    rw [show A (i::w)-A [i]-A w+(A [i]+A w)=A (i::w) by ring] at hh
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [hh,he,abs_add_le (A [i]) (A w),ih,h1 i]

def mixture (θ g a : ℝ) := (1-θ)*g+θ*a
def altCount (θ : ℝ) (m : ℕ) := ⌊θ*(m:ℝ)⌋₊
def mixedRun (θ : ℝ) (m : ℕ) : List Digit :=
  copies [Digit.one,Digit.two] (altCount θ m) ++ List.replicate (2*(m-altCount θ m)) .one

theorem altCount_le {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) : altCount θ m ≤ m := by
  apply Nat.floor_le_of_le
  simpa using mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α:=ℝ) m)

theorem mixed_length {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) : (mixedRun θ m).length=2*m := by
  simp [mixedRun,copies_length]
  have := altCount_le hθ m
  omega

theorem mix_round {θ g a : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    |2*(altCount θ m:ℝ)*a+2*((m:ℝ)-(altCount θ m:ℝ))*g-2*m*mixture θ g a| ≤ 2* |a-g| := by
  let k := altCount θ m
  have hl : (k:ℝ) ≤ θ*m := Nat.floor_le (mul_nonneg hθ (Nat.cast_nonneg _))
  have hu : θ*(m:ℝ)<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have he : |(k:ℝ)-θ*m| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |2*(k:ℝ)*a+2*((m:ℝ)-k)*g-2*m*mixture θ g a| ≤ _
  rw [show 2*(k:ℝ)*a+2*((m:ℝ)-k)*g-2*m*mixture θ g a=2*(((k:ℝ)-θ*m)*(a-g))
    by unfold mixture; ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg (a-g))]

theorem mixed_estimate {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (m : ℕ) :
    |A (mixedRun θ m)-2*m*mixture θ g a| ≤ 3*C+2* |a-g| := by
  let k := altCount θ m
  have hk : k ≤ m := altCount_le hθ.2 m
  have h1 := abs_le.mp (h.join (copies [Digit.one,Digit.two] k) (List.replicate (2*(m-k)) Digit.one))
  have h2 := abs_le.mp (h.alt k)
  have h3 := abs_le.mp (h.gold (2*(m-k)))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hk] at h3
  have h4 := abs_le.mp (mix_round (a:=a) (g:=g) hθ.1 m)
  change _ ≤ 2*(k:ℝ)*a+2*((m:ℝ)-k)*g-2*m*mixture θ g a ∧ _ at h4
  change |A (copies [Digit.one,Digit.two] k++List.replicate (2*(m-k)) Digit.one)-_| ≤ _
  exact abs_le.mpr ⟨by linarith [h1.1,h2.1,h3.1,h4.1],by linarith [h1.2,h2.2,h3.2,h4.2]⟩

theorem alt_prefix {A : List Digit → ℝ} {C g b a : ℝ} (h : WordEstimate A C g b a)
    (ha : 0 ≤ a) {B : ℝ} (hB : 0 ≤ B) (hL : ∀ w, |A w| ≤ B*(w.length+1)) (m r : ℕ) :
    -(3*B+2*C) ≤ A ((copies [Digit.one,Digit.two] m).take r) := by
  induction m generalizing r with
  | zero =>
    simp only [copies,List.take_nil]
    have hh := (abs_le.mp (hL [])).1
    simp only [List.length_nil,Nat.cast_zero,zero_add,mul_one] at hh
    linarith [h.bound]
  | succ m ih =>
    let w : List Digit := copies [Digit.one,Digit.two] m
    change _ ≤ A ((w++[Digit.one,Digit.two]).take r)
    by_cases hr : r ≤ w.length
    · rw [List.take_append_of_le_length hr]
      exact ih r
    · rw [List.take_append,List.take_of_length_le (by omega : w.length ≤ r)]
      let u := ([Digit.one,.two].take (r-w.length))
      have hu : u.length ≤ 2 := by simp [u]
      have hu' : (u.length:ℝ) ≤ 2 := by exact_mod_cast hu
      have hp := (abs_le.mp (h.alt m)).1
      have hq := (abs_le.mp (h.join w u)).1
      have hh := (abs_le.mp (hL u)).1
      change _ ≤ A (w++u)
      change _ ≤ A w-2*m*a at hp
      nlinarith [mul_le_mul_of_nonneg_left hu' hB,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha]

theorem positive_mixed_prefix {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hM : 0 ≤ mixture θ g a)
    {B : ℝ} (hB : 0 ≤ B) (hL : ∀ w, |A w| ≤ B*(w.length+1)) (m r : ℕ) :
    -(3*B+3*C+2* |a-g|) ≤ A ((mixedRun θ m).take r) := by
  let k := altCount θ m
  let w : List Digit := copies [Digit.one,Digit.two] k
  have hk : k ≤ m := altCount_le hθ.2 m
  change _ ≤ A ((w++List.replicate (2*(m-k)) Digit.one).take r)
  by_cases hr : r ≤ w.length
  · rw [List.take_append_of_le_length hr]
    linarith [alt_prefix h ha hB hL k r,h.bound,abs_nonneg (a-g)]
  · rw [List.take_append,List.take_of_length_le (by omega : w.length ≤ r),List.take_replicate]
    let j := min (r-w.length) (2*(m-k))
    have hj : (j:ℝ) ≤ 2*((m:ℝ)-k) := by
      have h' : (j:ℝ) ≤ ((2*(m-k):ℕ):ℝ) := by exact_mod_cast min_le_right (r-w.length) (2*(m-k))
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hk] using h'
    have h1 := (abs_le.mp (h.join w (List.replicate j Digit.one))).1
    have h2 := (abs_le.mp (h.alt k)).1
    change _ ≤ A w-2*(k:ℝ)*a at h2
    have h3 := (abs_le.mp (h.gold j)).1
    change _ ≤ A (w++List.replicate j Digit.one)
    by_cases hg : 0 ≤ g
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hg,
        abs_nonneg (a-g)]
    · have h4 := (abs_le.mp (mix_round (a:=a) (g:=g) hθ.1 m)).1
      change _ ≤ 2*(k:ℝ)*a+2*((m:ℝ)-k)*g-2*m*mixture θ g a at h4
      nlinarith [mul_le_mul_of_nonpos_right hj (le_of_not_ge hg),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hM]


def totalLogZ (V s : ℝ) (w : List Digit) := if h : 512 ≤ V then logZ V h s w else 0

def cycleRate (w : List Digit) (V s : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, BoundedRate (fun n => totalLogZ V s (copies w n)) p then h.choose else 0

def pressure (w : List Digit) (V s : ℝ) := cycleRate w V s / w.length

theorem cycleRate_spec {V s : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1) (w : List Digit) :
    BoundedRate (fun n => logZ V hV s (copies w n)) (cycleRate w V s) := by
  obtain ⟨K,hK,H⟩ := uniform_genuine_loss (V+3)
  have hj := quasi_logZ H hK hV le_rfl hs.1 hs.2
  have hC := (abs_nonneg _).trans (hj [] [])
  obtain ⟨p,hp⟩ := word_pressure _ hC hj w
  have he : ∃ r, BoundedRate (fun n => totalLogZ V s (copies w n)) r := by
    refine ⟨p,_,hC,?_⟩
    simpa only [totalLogZ,dif_pos hV] using hp
  rw [cycleRate,dif_pos he]
  simpa only [totalLogZ,dif_pos hV] using he.choose_spec

theorem rate_exact_bound {A : ℕ → ℝ} {p q C : ℝ} (h : BoundedRate A p) (hC : 0 ≤ C)
    (hq : ∀ n, |A n-(n:ℝ)*q| ≤ C) : p=q := by
  have h' : BoundedRate A q := ⟨C,hC,hq⟩
  have h1 := h.le_of_compare (h:=0) (C:=0) h' (fun _ => by simp)
  have h2 := h'.le_of_compare (h:=0) (C:=0) h (fun _ => by simp)
  linarith

theorem stationary_word_estimate {V s : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ C, WordEstimate (logZ V hV s) C (pressure [.one] V s) (pressure [.two] V s)
      (pressure [.one,.two] V s) := by
  obtain ⟨K,hK,H⟩ := uniform_genuine_loss (V+3)
  have hj := quasi_logZ H hK hV le_rfl hs.1 hs.2
  have hC := (abs_nonneg _).trans (hj [] [])
  have hword (w : List Digit) (n : ℕ) :
      |logZ V hV s (copies w n)-n*cycleRate w V s| ≤ 24*K+16+Real.log (compareFactor (V+3) K) := by
    obtain ⟨p,hp⟩ := word_pressure _ hC hj w
    rw [rate_exact_bound (cycleRate_spec hV hs w) hC hp]
    exact hp n
  refine ⟨_,hC,hj,?_,?_,?_⟩
  · intro n
    simpa [copies_single,pressure] using hword [Digit.one] n
  · intro n
    simpa [copies_single,pressure] using hword [Digit.two] n
  · intro n
    have he : 2*(n:ℝ)*pressure [Digit.one,.two] V s=n*cycleRate [Digit.one,.two] V s := by
      simp [pressure]
      <;> ring
    rw [he]; exact hword _ _

theorem pressure_rate {V s : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1)
    (w : List Digit) (hw : 0 < w.length) :
    BoundedRate (fun n => logZ V hV s (copies w n)) ((w.length:ℝ)*pressure w V s) := by
  have hn : (w.length:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have he : (w.length:ℝ)*pressure w V s=cycleRate w V s := by unfold pressure; field_simp
  rw [he]
  exact cycleRate_spec hV hs w

theorem log_partition_upper {V W : ℝ} {k : Kind} (A : ChartNode V k) (B : ChartNode W k)
    (hV : 512 ≤ V) (hW : 512 ≤ W) (s t D : ℝ) (w : List Digit)
    (h : ∀ a, weight A hV s w a ≤ Real.exp D*weight B hW t w a) :
    Real.log (partition A hV s w) ≤ Real.log (partition B hW t w)+D := by
  have hp : partition A hV s w ≤ Real.exp D*partition B hW t w := by
    unfold partition
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => h a)
  have hh := Real.log_le_log (partition_pos _ _ _ _) hp
  rwa [Real.log_mul (Real.exp_pos _).ne' (partition_pos _ _ _ _).ne',Real.log_exp,add_comm] at hh

theorem logZ_coupling {V W M K s : ℝ} (hV : 512 ≤ V) (hW : 512 ≤ W)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hWM : W+3 ≤ M) (hs : 0 ≤ s) (w : List Digit) :
    logZ V hV s w ≤ logZ W hW s w+s*(24*K+16+w.length*(4*K*|V-W|)) := by
  apply log_partition_upper
  intro a
  exact (weight_dominated _ _ H hK hV hW hVM hWM true (reference_carries _ _ _) (reference_carries _ _ _) hs w a).2

theorem logZ_exponent {V s t : ℝ} (hV : 512 ≤ V) (hst : s ≤ t) (w : List Digit) :
    logZ V hV s w ≤ logZ V hV t w+w.length*((t-s)*Real.log (4*V+100)) ∧
    logZ V hV t w ≤ logZ V hV s w-((w.length:ℝ)-1)*((t-s)*Real.log (V-100)/2) := by
  let N := referenceNode V .i true
  have hg (a : Address .i w) :=
    path_costs N hV w a (x:=(descend hV N w a).band.b) right_mem_uIcc
  constructor
  · apply log_partition_upper
    intro a
    unfold weight
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (hg a).2.2.1 (sub_nonneg.mpr hst)]
  · rw [sub_eq_add_neg]
    apply log_partition_upper
    intro a
    let c := Real.log (V-100)
    have hc : 0 ≤ c := Real.log_nonneg (by linarith)
    have hd : 0 ≤ (terminalKind w a).delay := (terminalKind w a).delay_bounds.1
    have hh : (((w.length:ℝ)-1)/2)*c ≤ pathGain N hV w a (descend hV N w a).band.b := by
      apply le_trans _ (hg a).2.2.2
      apply mul_le_mul_of_nonneg_right _ hc
      change ((w.length:ℝ)-1)/2 ≤ ((w.length:ℝ)+(terminalKind w a).delay-1)/2
      linarith
    unfold weight
    rw [← Real.exp_add,Real.exp_le_exp]
    change -t*pathGain N hV w a (descend hV N w a).band.b ≤
      -(((w.length:ℝ)-1)*((t-s)*c/2))+-s*pathGain N hV w a (descend hV N w a).band.b
    nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hst)]

theorem pressure_coupling {V W M K s : ℝ} (hV : 512 ≤ V) (hW : 512 ≤ W)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hWM : W+3 ≤ M)
    (hs : s ∈ Icc (0:ℝ) 1) (w : List Digit) (hw : 0 < w.length) :
    |pressure w V s-pressure w W s| ≤ 4*K*|V-W| := by
  have bound {X Y : ℝ} (hX : 512 ≤ X) (hY : 512 ≤ Y) (hXM : X+3 ≤ M) (hYM : Y+3 ≤ M) :
      pressure w X s ≤ pressure w Y s+s*(4*K*|X-Y|) := by
    have h := (pressure_rate hX hs w hw).le_of_compare (pressure_rate hY hs w hw)
      (h:=w.length*(s*(4*K*|X-Y|))) (C:=s*(24*K+16)) (by
        intro n
        have hh := logZ_coupling hX hY H hK hXM hYM hs.1 (copies w n)
        rw [copies_length,Nat.cast_mul] at hh
        nlinarith only [hh])
    apply le_of_mul_le_mul_left (a:=(w.length:ℝ)) _ (by exact_mod_cast hw)
    nlinarith only [h]
  have h1 := bound hV hW hVM hWM
  have h2 := bound hW hV hWM hVM
  rw [abs_sub_comm W] at h2
  have hh := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 4*K*|V-W| by positivity)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pressure_exponent {V s t : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) (w : List Digit) (hw : 0 < w.length) :
    pressure w V s ≤ pressure w V t+(t-s)*Real.log (4*V+100) ∧
    pressure w V t ≤ pressure w V s-(t-s)*Real.log (V-100)/2 := by
  let U := (t-s)*Real.log (4*V+100)
  let L := (t-s)*Real.log (V-100)/2
  have hu := (pressure_rate hV hs w hw).le_of_compare (pressure_rate hV ht w hw)
    (h:=w.length*U) (C:=0) (by
      intro n
      have hh := (logZ_exponent hV hst (copies w n)).1
      rw [copies_length,Nat.cast_mul] at hh
      change _ ≤ _+((n:ℝ)*w.length)*U at hh
      nlinarith only [hh])
  have hl := (pressure_rate hV ht w hw).le_of_compare (pressure_rate hV hs w hw)
    (h:= -(w.length*L)) (C:=L) (by
      intro n
      have hh := (logZ_exponent hV hst (copies w n)).2
      rw [copies_length,Nat.cast_mul] at hh
      change _ ≤ _-((n:ℝ)*w.length-1)*L at hh
      nlinarith only [hh])
  constructor
  · change _ ≤ _+U
    apply le_of_mul_le_mul_left (a:=(w.length:ℝ)) _ (by exact_mod_cast hw)
    nlinarith only [hu]
  · change _ ≤ _-L
    apply le_of_mul_le_mul_left (a:=(w.length:ℝ)) _ (by exact_mod_cast hw)
    nlinarith only [hl]


def xOf (V s : ℝ) := Real.exp (-s*Real.log V)
def qOf (s : ℝ) := Real.exp (-s*Real.log 2)
def modelError (V s : ℝ) := 200*s/V

theorem modelRate_error {V s : ℝ} (hV : 512 ≤ V) (hs : 0 ≤ s) (w : List Digit) (n : ℕ) :
    |logZ V hV s (copies w n)-Real.log (((nominalMatrix V s w)^n *ᵥ (fun _ => 1)) 0)| ≤
      n*(w.length*modelError V s) := by
  have h := logZ_model hV hs (copies w n)
  simpa only [modelCount,nominalMatrix_copies,copies_length,Nat.cast_mul,mul_assoc,modelError] using h

theorem cycle_model_cube {V s : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1)
    (hx : xOf V s ∈ Icc (4/10:ℝ) (43/100)) (hq : qOf s ∈ Icc (99/100:ℝ) 1) (d : Digit) :
    let f := (1-digitModel (xOf V s) (qOf s) d).det
    Real.log (cubeLow f)-3*modelError V s ≤ 3*pressure [d] V s ∧
      3*pressure [d] V s ≤ Real.log (cubeHigh f)+3*modelError V s := by
  let x := xOf V s
  let q := qOf s
  let f := (1-digitModel x q d).det
  let B (n : ℕ) := ((digitModel x q d)^n *ᵥ (fun _ => 1)) 0
  have herr (n : ℕ) : |logZ V hV s (copies [d] n)-Real.log (B n)| ≤ n*modelError V s := by
    simpa [B,x,q,xOf,qOf,nominalMatrix] using modelRate_error hV hs.1 [d] n
  have hB (n : ℕ) : 0 < B n := by
    have h := modelCount_pos (by linarith : 0<V) s (copies [d] n)
    rw [modelCount,nominalMatrix_copies] at h
    simpa [B,x,q,xOf,qOf,nominalMatrix] using h
  have hf : |f| ≤ 1/5 := by
    dsimp only [f]
    cases d
    · exact (determinant_box hx hq).1
    · exact (determinant_box hx hq).2.1
  have hlo : 0<cubeLow f := lt_min (by linarith [(abs_le.mp hf).2]) (by linarith [(abs_le.mp hf).2])
  have hhi : 0<cubeHigh f := hlo.trans_le min_le_max
  have hrate : BoundedRate (fun n => logZ V hV s (copies [d] n)) (pressure [d] V s) := by
    simpa using pressure_rate hV hs [d] (by simp)
  have h1 := growth_test_lower hrate (D:=1/4) (by norm_num) hlo 3 herr
    (fun n => (model_cube_growth hx hq d n).1)
  have h2 := growth_test_upper hrate (D:=4) (by norm_num) hhi 3 herr hB
    (fun n => (model_cube_growth hx hq d n).2)
  exact ⟨by simpa only [Nat.cast_ofNat] using h1,by simpa only [Nat.cast_ofNat] using h2⟩

theorem positive_power_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (i : ι) (n : ℕ) : (A i i)^n ≤ (A^n) i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right ih (hA _ _)).trans
      (Finset.single_le_sum (f:=fun j => (A^n) i j*A j i)
        (fun j _ => mul_nonneg (matrix_pow_nonnegative A hA n _ _) (hA _ _)) (Finset.mem_univ _))

theorem alternating_rate {V s : ℝ} (hV : 512 ≤ V) (hs : s ∈ Icc (0:ℝ) 1) :
    Real.log ((2*(qOf s)^2+qOf s)*xOf V s)-2*modelError V s ≤ 2*pressure [.one,.two] V s := by
  let x := xOf V s
  let q := qOf s
  let A := gold x q*silver x q
  let u := (2*q^2+q)*x
  have hq : 0<q := Real.exp_pos _
  have hx : 0<x := Real.exp_pos _
  have hu : 0<u := by dsimp [u]; positivity
  have hn (i j : Fin 3) : 0 ≤ A i j := by
    dsimp only [A]
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (model_nonnegative hx.le hq.le .one i l)
      (model_nonnegative hx.le hq.le .two l j))
  let B (n : ℕ) := (A^n *ᵥ (fun _ => 1)) 0
  have hb (n : ℕ) : 1*u^n ≤ B (1*n) := by
    rw [one_mul,one_mul]
    have h := positive_power_entry A hn 0 n
    have hret : A 0 0=u := alternating_return x q
    rw [hret] at h
    apply h.trans
    simpa [B,Matrix.mulVec,dotProduct] using
      Finset.single_le_sum (f:=fun j => (A^n) 0 j) (fun j _ => matrix_pow_nonnegative A hn n 0 j) (Finset.mem_univ 0)
  have herr (n : ℕ) : |logZ V hV s (copies [Digit.one,Digit.two] n)-Real.log (B n)| ≤ n*(2*modelError V s) := by
    simpa [B,A,x,q,xOf,qOf,nominalMatrix,digitModel] using modelRate_error hV hs.1 [Digit.one,.two] n
  have hrate : BoundedRate (fun n => logZ V hV s (copies [Digit.one,.two] n)) (2*pressure [Digit.one,.two] V s) := by
    simpa using pressure_rate hV hs [Digit.one,.two] (by simp)
  simpa using growth_test_lower hrate (D:=1) (by norm_num) hu 1 herr hb


def LargeCoupling (V : ℝ) := 100000000 ≤ V ∧ 10000 ≤ Real.log V
def testExponent (y V : ℝ) := -Real.log y/Real.log V

theorem exponent_box {V y : ℝ} (hV : LargeCoupling V) (hy : y ∈ Icc (4/10:ℝ) (43/100)) :
    0<testExponent y V ∧ testExponent y V ≤ 1/1000 ∧ xOf V (testExponent y V)=y ∧
      testExponent y V ≤ 2/Real.log V := by
  have h : 0<y := by linarith [hy.1]
  have hy1 : y<1 := by linarith [hy.2]
  have hlog : 0 < Real.log V := by linarith [hV.2]
  have hin : y⁻¹ ≤ 5/2 := by rw [inv_eq_one_div,div_le_iff₀ h]; linarith [hy.1]
  have hylog : -Real.log y ≤ 2 := by linarith [Real.one_sub_inv_le_log_of_pos h]
  unfold testExponent
  refine ⟨div_pos (neg_pos.mpr (Real.log_neg h hy1)) hlog,(div_le_iff₀ hlog).mpr (by linarith [hV.2]),?_,
    div_le_div_of_nonneg_right hylog hlog.le⟩
  unfold xOf
  rw [show -(-Real.log y/Real.log V)*Real.log V=Real.log y by field_simp,Real.exp_log h]

theorem exponent_parameters {V s : ℝ} (hV : LargeCoupling V) (hs : 0 ≤ s) (hsmall : s ≤ 1/1000) :
    qOf s ∈ Icc (99/100:ℝ) 1 ∧ s/4 ≤ 1-qOf s ∧ 1-qOf s ≤ s ∧
      0 ≤ modelError V s ∧ modelError V s ≤ s/100000 := by
  have ht : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hT : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hz : s/2 ≤ s*Real.log 2 := by nlinarith only [mul_le_mul_of_nonneg_left ht hs]
  have hZ : s*Real.log 2 ≤ s := by simpa using mul_le_mul_of_nonneg_left hT hs
  have hqlo : 1-s*Real.log 2 ≤ qOf s := by
    have h := Real.add_one_le_exp (-s*Real.log 2)
    change _ ≤ Real.exp (-s*Real.log 2)
    linarith
  have hq : qOf s ∈ Icc (99/100:ℝ) 1 :=
    ⟨by linarith,Real.exp_le_one_iff.mpr (by nlinarith only [hs,hz])⟩
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*Real.log 2)) (Real.exp_pos (-s*Real.log 2)).le
  rw [← Real.exp_add,show -s*Real.log 2+s*Real.log 2=0 by ring,Real.exp_zero] at hh
  change qOf s*(s*Real.log 2+1) ≤ 1 at hh
  have hl := mul_le_mul (show (1/2:ℝ) ≤ qOf s by linarith [hq.1]) hz (by positivity) (Real.exp_pos _).le
  have hVp : 0<V := by linarith [hV.1]
  exact ⟨hq,by nlinarith only [hh,hl],by linarith,div_nonneg (by positivity) hVp.le,
    (div_le_iff₀ hVp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hV.1 hs,hs])⟩

theorem log_gain_lower {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z/2 ≤ Real.log (1+z) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by linarith : 0<1+z))
  rw [inv_eq_one_div,le_sub_comm,div_le_iff₀ (by linarith : 0<1+z)]
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem log_loss_lower {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/2) : -2*z ≤ Real.log (1-z) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by linarith : 0<1-z))
  rw [inv_eq_one_div,le_sub_comm,div_le_iff₀ (by linarith : 0<1-z)]
  nlinarith only [mul_nonneg h0 (show 0 ≤ 1-2*z by linarith)]

def cubeWindow (p e f : ℝ) := Real.log (cubeLow f)-3*e ≤ 3*p ∧ 3*p ≤ Real.log (cubeHigh f)+3*e

theorem cube_bounds_up {p e f : ℝ} (h : cubeWindow p e f) (hf : 0 ≤ f) (hF : f ≤ 1/5) :
    3*p ≤ -f+3*e := by
  have hh := h.2
  rw [cubeHigh,max_eq_left (by linarith)] at hh
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0<1-f)]

theorem cube_bounds_down {p e f : ℝ} (h : cubeWindow p e f) (hf : f ≤ 0) (hF : -(1/5) ≤ f) :
    -f/2-3*e ≤ 3*p := by
  have hh := h.1
  rw [cubeLow,min_eq_left (by linarith)] at hh
  have hL := log_gain_lower (neg_nonneg.mpr hf) (by linarith : -f ≤ 1)
  rw [← sub_eq_add_neg] at hL
  linarith

theorem cube_residual {e f : ℝ} (h : cubeWindow 0 e f) (hf : |f| ≤ 1/5) : |f| ≤ 6*e := by
  rcases le_total 0 f with h0|h0
  · rw [abs_of_nonneg h0]
    linarith [cube_bounds_up h h0 (abs_le.mp hf).2]
  · rw [abs_of_nonpos h0]
    linarith [cube_bounds_down h h0 (abs_le.mp hf).1]

theorem silver_signs {V : ℝ} (hV : LargeCoupling V) :
    0 < pressure [.two] V (testExponent (43/100) V) ∧ pressure [.two] V (testExponent (4/10) V) < 0 := by
  have hh (y : ℝ) (hy : y ∈ Icc (4/10:ℝ) (43/100)) :
      let s := testExponent y V
      let q := qOf s
      let e := modelError V s
      q ∈ Icc (99/100:ℝ) 1 ∧ e ≤ 1/100000 ∧ cubeWindow (pressure [.two] V s) e (1-silver y q).det := by
    obtain ⟨hs,hsmall,hx,_⟩ := exponent_box hV hy
    obtain ⟨hq,_,_,_,he⟩ := exponent_parameters hV hs.le hsmall
    have hx' : xOf V (testExponent y V) ∈ Icc (4/10:ℝ) (43/100) := hx.symm ▸ hy
    have hb := cycle_model_cube (by linarith [hV.1] : 512 ≤ V) ⟨hs.le,by linarith⟩ hx' hq .two
    rw [hx] at hb
    exact ⟨hq,by linarith,hb⟩
  have hA := hh (43/100) (by constructor <;> norm_num)
  have hB := hh (4/10) (by constructor <;> norm_num)
  have boxA := determinant_box (x:=43/100) (by constructor <;> norm_num) hA.1
  have boxB := determinant_box (x:=4/10) (by constructor <;> norm_num) hB.1
  have hneg := boxA.2.2.2.2.2.2 rfl
  have hpos := boxB.2.2.2.2.2.1 rfl
  have hl := cube_bounds_down hA.2.2 (by linarith) (abs_le.mp boxA.2.1).1
  have hu := cube_bounds_up hB.2.2 (by linarith) (abs_le.mp boxB.2.1).2
  exact ⟨by linarith [hA.2.1],by linarith [hB.2.1]⟩

theorem pressure_separation {V s : ℝ} (hV : LargeCoupling V) (hs : 0<s) (hsmall : s ≤ 1/1000)
    (hx : xOf V s ∈ Icc (4/10:ℝ) (43/100)) (zero : pressure [.two] V s=0) :
    -6*s ≤ pressure [.one] V s ∧ pressure [.one] V s < 0 ∧ 1/40 ≤ pressure [.one,.two] V s := by
  let x := xOf V s
  let q := qOf s
  let e := modelError V s
  let g := (1-gold x q).det
  let f := (1-silver x q).det
  let b := x*(2-(2*q+1)*x*(1+x))
  have hreg : s ∈ Icc (0:ℝ) 1 := ⟨hs.le,by linarith⟩
  obtain ⟨hq,hlq,huq,he0,he⟩ := exponent_parameters hV hs.le hsmall
  have h512 : 512 ≤ V := by linarith [hV.1]
  have hb := cycle_model_cube h512 hreg hx hq .two
  rw [zero] at hb
  have box := determinant_box hx hq
  have hsmallF : |f| ≤ 6*e := cube_residual hb box.2.1
  have h1 : 1/20 ≤ b := box.2.2.1
  have h2 : b ≤ 1 := box.2.2.2.1
  have hd : f=(1+x)*g+(q-1)*b := by dsimp [f,g,b]; rw [determinant_relation]; ring
  have hprod := mul_le_mul hlq h1 (by norm_num : (0:ℝ) ≤ 1/20) (by linarith [hq.2] : 0 ≤ 1-q)
  have hprod' := mul_le_mul huq h2 (by linarith : 0 ≤ b) hs.le
  have hg : s/200 ≤ g := by
    by_contra! hn
    have hi := mul_lt_mul_of_pos_left hn (by linarith [hx.1] : 0<1+x)
    have hm := mul_le_mul_of_nonneg_right (show 1+x ≤ 3/2 by linarith [hx.2]) (show 0 ≤ s/200 by positivity)
    change e ≤ s/100000 at he
    nlinarith only [hi,hm,hd,hprod,(abs_le.mp hsmallF).1,he,hs]
  have hg0 : 0 ≤ g := (by positivity : 0 ≤ s/200).trans hg
  have hG : g ≤ 2*s := by
    change e ≤ s/100000 at he
    nlinarith only [hd,hprod',(abs_le.mp hsmallF).2,he,mul_nonneg (by linarith [hx.1] : 0 ≤ x) hg0,hs]
  have hw : cubeWindow (pressure [.one] V s) e g := cycle_model_cube h512 hreg hx hq .one
  have hU := cube_bounds_up hw hg0 (abs_le.mp box.1).2
  have hL := hw.1
  rw [cubeLow,min_eq_right (by linarith)] at hL
  have hz := log_loss_lower (show 0 ≤ 4*g by positivity) (show 4*g ≤ 1/2 by linarith)
  have halt := alternating_rate h512 hreg
  have hlog := Real.log_le_log (by norm_num : 0<(23/20:ℝ)) box.2.2.2.2.1
  have hconst := log_gain_lower (by norm_num : 0 ≤ (3/20:ℝ)) (by norm_num)
  norm_num at hconst
  change Real.log ((2*q^2+q)*x)-2*e ≤ 2*pressure _ V s at halt
  change e ≤ s/100000 at he
  exact ⟨by linarith,by linarith,by linarith⟩


theorem count_append (k : Kind) (w v : List Digit) :
    (Fintype.card (Address k (w++v)):ℝ)=∑ a : Address k w, (Fintype.card (Address (terminalKind w a) v):ℝ) := by
  simpa using sum_addresses (k:=k) w v (fun _ => (1:ℝ))

theorem count_seven (k : Kind) (w : List Digit) (hw : 7 ≤ w.length) : 2 ≤ Fintype.card (Address k w) := by
  let u := w.take 7
  let v := w.drop 7
  have hu : u.length=7 := by simp [u,Nat.min_eq_left hw]
  obtain ⟨a,ha,_⟩ := seven_address hu k .i true true
  obtain ⟨b,hb,_⟩ := seven_address hu k .ii true true
  have hn : a ≠ b := by
    intro he
    rw [he,hb] at ha
    contradiction
  have h2 : 1 < Fintype.card (Address k u) := Fintype.one_lt_card_iff.mpr ⟨a,b,hn⟩
  have h3 : (Fintype.card (Address k u):ℝ) ≤ (Fintype.card (Address k w):ℝ) := by
    conv_rhs => rw [← List.take_append_drop 7 w,count_append]
    calc
      _ = ∑ _a : Address k u, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        exact_mod_cast (Fintype.card_pos (α:=Address (terminalKind u a) v))
  exact (show 2 ≤ Fintype.card (Address k u) by omega).trans (by exact_mod_cast h3)

theorem count_periods (k : Kind) (w : List Digit) (hw : 0<w.length) (n : ℕ) :
    (2:ℝ)^n ≤ (Fintype.card (Address k (copies w (7*n))):ℝ) := by
  have hlen : 7 ≤ (copies w 7).length := by rw [copies_length]; omega
  induction n with
  | zero => simp [copies]; exact_mod_cast Fintype.card_pos (α:=Address k [])
  | succ n ih =>
    rw [Nat.mul_succ,copies_add,count_append,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by norm_num : 0 ≤ (2:ℝ))).trans
    calc
      _ = ∑ _a : Address k (copies w (7*n)), (2:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => by exact_mod_cast count_seven (terminalKind _ a) _ hlen)

theorem logZ_zero {V : ℝ} (hV : 512 ≤ V) (w : List Digit) :
    logZ V hV 0 w=Real.log (Fintype.card (Address .i w):ℝ) := by
  simp [logZ,referenceZ,partition,weight]

theorem pressure_ends {V : ℝ} (hV : 512 ≤ V) (w : List Digit) (hw : 0<w.length) :
    0 < pressure w V 0 ∧ pressure w V 1 < 0 := by
  let p := pressure w V 0
  have hr := pressure_rate hV (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) w hw
  have hmod (n : ℕ) : |logZ V hV 0 (copies w n)-Real.log (Fintype.card (Address .i (copies w n)):ℝ)| ≤ n*0 := by
    rw [logZ_zero]; simp
  have hlow := growth_test_lower hr (D:=1) (by norm_num) (u:=2) (by norm_num) 7 hmod
    (fun n => by simpa using count_periods .i w hw n)
  have hhigh := growth_test_upper hr (D:=1) (by norm_num) (u:=(5:ℝ)^w.length) (by positivity) 1 hmod
    (fun n => by exact_mod_cast Fintype.card_pos (α:=Address .i (copies w n))) (by
      intro n
      rw [one_mul,one_mul,← pow_mul,Nat.mul_comm]
      have hn := address_card .i (copies w n)
      rw [copies_length] at hn
      exact_mod_cast hn)
  simp only [Nat.cast_one,Nat.cast_ofNat,Real.log_pow,mul_zero,add_zero,sub_zero,one_mul] at hlow hhigh
  have hl := Real.log_pos (by norm_num : 1 < (2:ℝ))
  have hwp : 0 < (w.length:ℝ) := by exact_mod_cast hw
  have hpos : 0 < p := by
    change Real.log 2 ≤ 7*((w.length:ℝ)*p) at hlow
    by_contra! hn
    nlinarith only [hl,hlow,mul_nonpos_of_nonneg_of_nonpos hwp.le hn]
  have hpU : p ≤ Real.log 5 := le_of_mul_le_mul_left hhigh hwp
  have hh := (pressure_exponent hV (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (by norm_num) w hw).2
  have hlog := Real.log_lt_log (by norm_num : 0 < (5:ℝ)^2) (by linarith : (5:ℝ)^2 < V-100)
  rw [Real.log_pow] at hlog
  change pressure w V 1 ≤ p-(1-0)*Real.log (V-100)/2 at hh
  exact ⟨hpos,by norm_num at hlog hh; linarith⟩


def Slopes (F : ℝ → ℝ) (l U : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
    l*(t-s) ≤ F s-F t ∧ F s-F t ≤ U*(t-s)

theorem Slopes.lipschitz {F : ℝ → ℝ} {l U : ℝ} (h : Slopes F l U) (hl : 0 ≤ l) (hU : 0 ≤ U) :
    LipschitzOnWith (⟨U,hU⟩ : ℝ≥0) F (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change |F x-F y| ≤ U*|x-y|
  rcases le_total x y with he|he
  · have hb := h x hx y hy he
    rw [abs_of_nonneg (by nlinarith only [hb.1,mul_nonneg hl (sub_nonneg.mpr he)] : 0 ≤ F x-F y),
      abs_of_nonpos (sub_nonpos.mpr he)]
    nlinarith only [hb.2]
  · have hb := h y hy x hx he
    rw [abs_of_nonpos (by nlinarith only [hb.1,mul_nonneg hl (sub_nonneg.mpr he)] : F x-F y ≤ 0),
      abs_of_nonneg (sub_nonneg.mpr he)]
    nlinarith only [hb.2]

theorem Slopes.mix {F G : ℝ → ℝ} {l U θ : ℝ} (hf : Slopes F l U) (hg : Slopes G l U)
    (hθ : θ ∈ Icc (0:ℝ) 1) : Slopes (fun s => (1-θ)*F s+θ*G s) l U := by
  intro s hs t ht hst
  have h1 := hf s hs t ht hst
  have h2 := hg s hs t ht hst
  dsimp only
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.mpr hθ.2),mul_le_mul_of_nonneg_left h2.1 hθ.1]
  · nlinarith only [mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr hθ.2),mul_le_mul_of_nonneg_left h2.2 hθ.1]

def zeroOf (F : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ r ∈ Ioo (0:ℝ) 1, F r=0 then h.choose else 0

theorem root_exists {F : ℝ → ℝ} {l U : ℝ} (hf : Slopes F l U) (hl : 0 ≤ l) (hU : 0 ≤ U)
    (h0 : 0<F 0) (h1 : F 1<0) : zeroOf F ∈ Ioo (0:ℝ) 1 ∧ F (zeroOf F)=0 := by
  have hc := (hf.lipschitz hl hU).continuousOn
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc (show (0:ℝ) ∈ Icc (F 1) (F 0) from ⟨h1.le,h0.le⟩)
  have hex : ∃ s ∈ Ioo (0:ℝ) 1, F s=0 := by
    refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,he⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  rw [zeroOf,dif_pos hex]
  exact hex.choose_spec

theorem root_gap {F : ℝ → ℝ} {l U r s : ℝ} (hf : Slopes F l U) (hl : 0 ≤ l)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (he : F r=0) :
    l*|r-s| ≤ |F s| := by
  rcases le_total r s with hh|hh
  · have hb := (hf _ hr _ hs hh).1
    rw [he,zero_sub] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    nlinarith only [hb,neg_le_abs (F s)]
  · have hb := (hf _ hs _ hr hh).1
    rw [he,sub_zero] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith [le_abs_self (F s)]

theorem root_lipschitz {P : ℝ → ℝ → ℝ} {D : Set ℝ} {l U K : ℝ} (hl : 0<l) (hK : 0 ≤ K)
    (hp : ∀ V ∈ D, Slopes (P V) l U) (hz : ∀ V ∈ D, zeroOf (P V) ∈ Icc (0:ℝ) 1 ∧ P V (zeroOf (P V))=0)
    (hc : ∀ V ∈ D, ∀ W ∈ D, ∀ s ∈ Icc (0:ℝ) 1, |P V s-P W s| ≤ K*|V-W|) :
    LipschitzOnWith (⟨K/l,div_nonneg hK hl.le⟩ : ℝ≥0) (fun V => zeroOf (P V)) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro V hV W hW
  change |zeroOf (P V)-zeroOf (P W)| ≤ (K/l)*|V-W|
  have h1 := root_gap (hp V hV) hl.le (hz V hV).1 (hz W hW).1 (hz V hV).2
  have h2 := hc V hV W hW _ (hz W hW).1
  rw [(hz W hW).2,sub_zero] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  nlinarith only [h1,h2]

theorem locally_root_sign {F : ℝ → ℝ} {l U r s : ℝ} (hf : Slopes F l U) (hl : 0<l)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (he : F r=0) :
    (0<F s ↔ s<r) ∧ (F s<0 ↔ r<s) := by
  have lower {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (h : a<b) : F b<F a := by
    have hh := (hf a ha b hb h.le).1
    linarith [mul_pos hl (sub_pos.mpr h)]
  rcases lt_trichotomy s r with h|h|h
  · have hh := lower hs hr h
    rw [he] at hh
    simp [h,h.not_gt,hh,hh.not_gt]
  · subst s
    simp [he]
  · have hh := lower hr hs h
    rw [he] at hh
    simp [h,h.not_gt,hh,hh.not_gt]


def silverRoot (V : ℝ) := zeroOf (pressure [.two] V)
def goldAt (V : ℝ) := pressure [.one] V (silverRoot V)
def alternateAt (V : ℝ) := pressure [.one,.two] V (silverRoot V)
def mixingAt (V : ℝ) := -goldAt V/(alternateAt V-goldAt V)
def mixedPressure (θ V s : ℝ) := mixture θ (pressure [.one] V s) (pressure [.one,.two] V s)
def mixedRoot (θ V : ℝ) := zeroOf (mixedPressure θ V)

theorem stationary_slopes {V B : ℝ} (hV : 512 ≤ V) (hB : V ≤ B) (w : List Digit) (hw : 0<w.length) :
    Slopes (pressure w V) 1 (Real.log (4*B+100)) := by
  have hl := Real.log_le_log (by norm_num : 0 < (2:ℝ)^4) (by linarith : (2:ℝ)^4 ≤ V-100)
  rw [Real.log_pow] at hl
  have h1 : 1 ≤ Real.log (V-100)/2 := by norm_num at hl; linarith [Real.log_two_gt_d9]
  have h2 := Real.log_le_log (by linarith : 0<4*V+100) (by linarith : 4*V+100 ≤ 4*B+100)
  intro s hs t ht hst
  have hh := pressure_exponent hV hs ht hst w hw
  exact ⟨by nlinarith only [hh.2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hst)],
    by nlinarith only [hh.1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hst)]⟩

theorem silver_root_spec {V : ℝ} (hV : 512 ≤ V) : silverRoot V ∈ Ioo (0:ℝ) 1 ∧
    pressure [.two] V (silverRoot V)=0 := by
  have hp := pressure_ends hV [Digit.two] (by simp)
  exact root_exists (stationary_slopes hV le_rfl _ (by simp)) (by norm_num)
    (Real.log_nonneg (by linarith)) hp.1 hp.2

theorem mixed_slopes {θ V B : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hV : 512 ≤ V) (hB : V ≤ B) :
    Slopes (mixedPressure θ V) 1 (Real.log (4*B+100)) :=
  (stationary_slopes hV hB [Digit.one] (by simp)).mix (stationary_slopes hV hB [Digit.one,.two] (by simp)) hθ

theorem mixture_pos {θ a b : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : 0<a) (hb : 0<b) : 0 < mixture θ a b := by
  unfold mixture
  rcases hθ.1.eq_or_lt with he|ht
  · rw [← he]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) ha.le) (mul_pos ht hb)

theorem mixed_root_spec {V θ : ℝ} (hV : 512 ≤ V) (hθ : θ ∈ Icc (0:ℝ) 1) :
    mixedRoot θ V ∈ Ioo (0:ℝ) 1 ∧ mixedPressure θ V (mixedRoot θ V)=0 := by
  have h1 := pressure_ends hV [Digit.one] (by simp)
  have h2 := pressure_ends hV [Digit.one,.two] (by simp)
  apply root_exists (mixed_slopes hθ hV le_rfl) (by norm_num) (Real.log_nonneg (by linarith))
    (mixture_pos hθ h1.1 h2.1)
  have hh := mixture_pos hθ (neg_pos.mpr h1.2) (neg_pos.mpr h2.2)
  unfold mixture at hh
  change (1-θ)*pressure [Digit.one] V 1+θ*pressure [Digit.one,.two] V 1<0
  nlinarith only [hh]

theorem silver_bracket {V : ℝ} (hV : LargeCoupling V) :
    silverRoot V ≤ 2/Real.log V ∧ silverRoot V ≤ 1/1000 ∧ xOf V (silverRoot V) ∈ Icc (4/10:ℝ) (43/100) := by
  have h512 : 512 ≤ V := by linarith [hV.1]
  have hz := silver_root_spec h512
  have hA := exponent_box (y:=43/100) hV (by constructor <;> norm_num)
  have hB := exponent_box (y:=4/10) hV (by constructor <;> norm_num)
  have hsl := stationary_slopes h512 le_rfl [Digit.two] (by simp)
  have h1 := (locally_root_sign hsl (by norm_num) (Ioo_subset_Icc_self hz.1)
    (show testExponent (43/100) V ∈ Icc (0:ℝ) 1 from ⟨hA.1.le,by linarith [hA.2.1]⟩) hz.2).1.mp (silver_signs hV).1
  have h2 := (locally_root_sign hsl (by norm_num) (Ioo_subset_Icc_self hz.1)
    (show testExponent (4/10) V ∈ Icc (0:ℝ) 1 from ⟨hB.1.le,by linarith [hB.2.1]⟩) hz.2).2.mp (silver_signs hV).2
  have hlog : 0 ≤ Real.log V := by linarith [hV.2]
  have anti : Antitone (xOf V) := by
    intro s t hst
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) hlog)
  refine ⟨h2.le.trans hB.2.2.2,h2.le.trans hB.2.1,?_,?_⟩
  · rw [← hB.2.2.1]; exact anti h2.le
  · rw [← hA.2.2.1]; exact anti h1.le

theorem strong_pressure {V : ℝ} (hV : LargeCoupling V) :
    -6*silverRoot V ≤ goldAt V ∧ goldAt V<0 ∧ 1/40 ≤ alternateAt V := by
  have h := silver_bracket hV
  have hz := silver_root_spec (by linarith [hV.1] : 512 ≤ V)
  exact pressure_separation hV hz.1.1 h.2.1 h.2.2 hz.2

theorem mixing_range {V : ℝ} (hV : LargeCoupling V) : 0 < mixingAt V ∧ mixingAt V<1 ∧
    mixingAt V ≤ 480/Real.log V := by
  have h := strong_pressure hV
  have hgap : 1/40 ≤ alternateAt V-goldAt V := by linarith [h.2.1,h.2.2]
  have hp : 0<alternateAt V-goldAt V := by linarith
  have hz := (silver_root_spec (by linarith [hV.1] : 512 ≤ V)).1.1
  have ht : mixingAt V ≤ 240*silverRoot V := by
    unfold mixingAt
    apply (div_le_iff₀ hp).mpr
    nlinarith only [h.1,mul_le_mul_of_nonneg_left hgap hz.le]
  refine ⟨div_pos (neg_pos.mpr h.2.1) hp,(div_lt_one hp).mpr (by linarith [h.2.2]),ht.trans ?_⟩
  have hb := (silver_bracket hV).1
  calc
    240*silverRoot V ≤ 240*(2/Real.log V) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem slope_along_root {f : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {D : Set ℝ} {K R U : ℝ≥0}
    (hr : LipschitzOnWith R r D) (hmem : ∀ x ∈ D, r x ∈ Icc (0:ℝ) 1)
    (hv : ∀ V ∈ D, ∀ W ∈ D, ∀ s ∈ Icc (0:ℝ) 1, |f V s-f W s| ≤ K*|V-W|)
    (hs : ∀ V ∈ D, LipschitzOnWith U (f V) (Icc 0 1)) :
    LipschitzOnWith (K+U*R) (fun V => f V (r V)) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro V hV W hW
  have hr' := hr.dist_le_mul V hV W hW
  have hs' := (hs V hV).dist_le_mul _ (hmem V hV) _ (hmem W hW)
  have h := dist_triangle (f V (r V)) (f V (r W)) (f W (r W))
  simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_mul] at hr' hs' h ⊢
  apply h.trans
  calc
    _ ≤ (U:ℝ)*|r V-r W|+(K:ℝ)*|V-W| := add_le_add hs' (hv V hV W hW _ (hmem W hW))
    _ ≤ (U:ℝ)*((R:ℝ)*|V-W|)+(K:ℝ)*|V-W| := add_le_add
      (mul_le_mul_of_nonneg_left hr' (show 0 ≤ (U:ℝ) from U.2)) le_rfl
    _ = ((K:ℝ)+(U:ℝ)*(R:ℝ))*|V-W| := by ring

theorem pressure_curves_lipschitz {a b : ℝ} (ha : 512 ≤ a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K silverRoot (Icc a b) ∧ LipschitzOnWith K goldAt (Icc a b) ∧
      LipschitzOnWith K alternateAt (Icc a b) := by
  obtain ⟨K,hK,H⟩ := uniform_genuine_loss (b+3)
  let L : ℝ≥0 := ⟨4*K,by positivity⟩
  let U : ℝ≥0 := ⟨Real.log (4*b+100),Real.log_nonneg (by linarith)⟩
  have hc (w : List Digit) (hw : 0<w.length) (V : ℝ) (hV : V ∈ Icc a b) (W : ℝ) (hW : W ∈ Icc a b)
      (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |pressure w V s-pressure w W s| ≤ L*|V-W| :=
    pressure_coupling (ha.trans hV.1) (ha.trans hW.1) H hK (by linarith [hV.2]) (by linarith [hW.2]) hs w hw
  have hr : LipschitzOnWith L silverRoot (Icc a b) := by
    have hl := root_lipschitz (P:=pressure [Digit.two]) (D:=Icc a b) (l:=1) (by norm_num) (K:=(L:ℝ)) L.2
      (fun V hV => stationary_slopes (ha.trans hV.1) hV.2 _ (by simp)) (fun V hV => by
        have h := silver_root_spec (ha.trans hV.1); exact ⟨Ioo_subset_Icc_self h.1,h.2⟩) (hc _ (by simp))
    apply hl.weaken
    change ((⟨(L:ℝ)/1,div_nonneg L.2 (by norm_num)⟩ : ℝ≥0):ℝ) ≤ (L:ℝ)
    change (L:ℝ)/1 ≤ (L:ℝ)
    simp
  have along (w : List Digit) (hw : 0<w.length) :
      LipschitzOnWith (L+U*L) (fun V => pressure w V (silverRoot V)) (Icc a b) :=
    slope_along_root hr (fun V hV => Ioo_subset_Icc_self (silver_root_spec (ha.trans hV.1)).1) (hc w hw)
      (fun V hV => (stationary_slopes (ha.trans hV.1) hV.2 w hw).lipschitz (by norm_num) U.2)
  exact ⟨L+U*L,hr.weaken (by simp),along _ (by simp),along _ (by simp)⟩


theorem ChartNode.children_disjoint {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (d : Digit) :
    Pairwise fun i j : Kid k d => Disjoint (N.child hV d i).region (N.child hV d j).region := by
  intro i j hij
  obtain ⟨c,e,hc,he,hce,h1,h2⟩ := kid_siblings k d i j hij
  have hx := (N.child_bounds hV d i).2
  have hy := (N.child_bounds hV d j).2
  rw [hc] at hx
  rw [he] at hy
  apply Set.disjoint_left.mpr
  intro x hX hY
  obtain ⟨hx0,hx1⟩ := hx.1 x hX
  obtain ⟨hy0,hy1⟩ := hy.1 x hY
  rcases RootCell.separated hce h1 (fun ⟨h3,h4⟩ => h2 ⟨h4,h3⟩) with hl|hl <;> linarith

theorem descendants_disjoint {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w : List Digit) :
    Pairwise fun a b : Address k w => Disjoint (descend hV N w a).region (descend hV N w b).region := by
  induction w generalizing k with
  | nil => intro a b h; cases a; cases b; exact (h rfl).elim
  | cons d w ih =>
    rintro ⟨j,a⟩ ⟨l,b⟩ hn
    by_cases he : j=l
    · subst l
      apply ih (N.child hV d j)
      exact fun h => hn (congrArg (Sigma.mk j) h)
    · exact (N.children_disjoint hV d he).mono (descendant_subset hV (N.child hV d j) w a)
        (descendant_subset hV (N.child hV d l) w b)

theorem descend_append_region {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (w : List Digit) (a : Address k w) (v : List Digit) (b : Address (terminalKind w a) v) :
    (descend hV N (w++v) (appendAddr w a v b)).region=(descend hV (descend hV N w a) v b).region := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih => exact ih (N.child hV d a.1) a.2 b

theorem descend_append_width {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V)
    (w : List Digit) (a : Address k w) (v : List Digit) (b : Address (terminalKind w a) v) :
    (descend hV N (w++v) (appendAddr w a v b)).width=(descend hV (descend hV N w a) v b).width := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih => exact ih (N.child hV d a.1) a.2 b

theorem append_covers {k : Kind} (w v : List Digit) (c : Address k (w++v)) :
    ∃ (a : Address k w) (b : Address (terminalKind w a) v), appendAddr w a v b=c := by
  induction w generalizing k with
  | nil => exact ⟨PUnit.unit,c,rfl⟩
  | cons d w ih =>
    obtain ⟨a,b,h⟩ := ih c.2
    exact ⟨⟨c.1,a⟩,b,congrArg (Sigma.mk c.1) h⟩

theorem speed_width {V K M : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (H : HasStepBound M K)
    (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hA : ∀ x, A.speed x=1) (w : List Digit) (a : Address k w) {y : ℝ}
    (hy : y ∈ (descend hV A w a).region) :
    |Real.log (descend hV A w a).width+pathGain A hV w a y-Real.log 4| ≤ 24*K+16 := by
  let B := descend hV A w a
  obtain ⟨x,hx,hm⟩ := B.band.width_mvt
  have hx' : x ∈ B.region := hx
  obtain ⟨σ,hσ⟩ := A.L.has_flag hV
  have h := covariation A A H hK hV hV hVM hVM σ hσ hσ w a hy hx'
  simp only [sub_self,abs_zero,mul_zero,add_zero] at h
  have hn : |B.speed x| ≠ 0 := abs_ne_zero.mpr (B.band.noncritical x hx)
  have he := congrArg Real.log (show |B.speed x| *B.width=4 from hm)
  rw [Real.log_mul hn B.width_pos.ne'] at he
  have hg : pathGain A hV w a x=Real.log |B.speed x| := by
    change Real.log |B.speed x|-Real.log |A.speed x|=_
    simp [hA]
  change |Real.log B.width+pathGain A hV w a y-Real.log 4| ≤ _
  rw [← he,show Real.log B.width+pathGain A hV w a y-(Real.log |B.speed x|+Real.log B.width)=
    pathGain A hV w a y-pathGain A hV w a x by rw [hg]; ring]
  exact h

theorem width_weights {V K M s : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hA : ∀ x, A.speed x=1)
    (hs : 0 ≤ s) (w : List Digit) (a : Address k w) :
    let D := Real.exp (s*(24*K+16+|Real.log 4|))
    (descend hV A w a).width^s ≤ D*weight A hV s w a ∧
      weight A hV s w a ≤ D*(descend hV A w a).width^s := by
  let B := descend hV A w a
  let G := pathGain A hV w a B.band.b
  have h := abs_le.mp (speed_width A hV H hK hVM hA w a (y:=B.band.b) right_mem_uIcc)
  change -(24*K+16) ≤ Real.log B.width+G-Real.log 4 ∧ _ at h
  dsimp only
  change B.width^s ≤ _*Real.exp (-s*G) ∧ Real.exp (-s*G) ≤ _*B.width^s
  rw [Real.rpow_def_of_pos B.width_pos,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  have hh := abs_le.mp (le_refl |Real.log (4:ℝ)|)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.2 hs,mul_le_mul_of_nonneg_left hh.2 hs]
  · nlinarith only [mul_le_mul_of_nonneg_left h.1 hs,mul_le_mul_of_nonneg_left hh.1 hs]

theorem width_child_lower {V K M : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hA : ∀ x, A.speed x=1)
    (w : List Digit) (a : Address k w) (d : Digit) (j : Kid (terminalKind w a) d) :
    Real.exp (-(24*K+16+Real.log (4*V+100)))*(descend hV A w a).width ≤
      ((descend hV A w a).child hV d j).width := by
  let B := descend hV A w a
  let C := B.child hV d j
  obtain ⟨x,hx,hm⟩ := C.band.width_mvt
  have hx' : x ∈ C.region := hx
  have h1 := (abs_le.mp (speed_width A hV H hK hVM hA w a ((B.child_bounds hV d j).1 hx'))).2
  have h2 := (B.step_costs hV d j hx').2.2.1
  have hn : |C.speed x| ≠ 0 := abs_ne_zero.mpr (C.band.noncritical x hx)
  have h3 := congrArg Real.log (show |C.speed x| *C.width=4 from hm)
  rw [Real.log_mul hn C.width_pos.ne'] at h3
  change C.logSpeed x+Real.log C.width=Real.log 4 at h3
  have h4 : A.logSpeed x=0 := by simp [ChartNode.logSpeed,hA]
  change Real.log B.width+(B.logSpeed x-A.logSpeed x)-Real.log 4 ≤ 24*K+16 at h1
  change C.logSpeed x-B.logSpeed x ≤ _ at h2
  rw [h4] at h1
  change _*B.width ≤ C.width
  rw [← Real.exp_log B.width_pos,← Real.exp_add,← Real.exp_log C.width_pos,Real.exp_le_exp]
  linarith

theorem column_weight_bound {V M K s : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hs : 0 ≤ s) (hS : s ≤ 1)
    (u v : List Digit) (a : Address k u) :
    (∑ b : Address (terminalKind u a) v, weight A hV s (u++v) (appendAddr u a v b))/partition A hV s (u++v) ≤
      (Real.exp (s*(24*K+16))*compareFactor M K*Real.exp (24*K+16))*weight A hV s u a/partition A hV s u := by
  let B (i : Address k u) := descend hV A u i
  let T (i : Address k u) := partition (B i) hV s v
  let F := ∑ i, weight A hV s u i*T i
  let Q := compareFactor M K
  let U := Real.exp (s*(24*K+16))
  let D := Real.exp (24*K+16)
  have hQ : 0 ≤ Q := by dsimp [Q,compareFactor]; positivity
  have hn : (∑ b, weight A hV s (u++v) (appendAddr u a v b)) ≤ U*weight A hV s u a*T a := by
    dsimp only [T,partition]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    exact (split_weight A H hK hV hVM hs u a v b).2.trans_eq (by dsimp [U,B]; ring)
  have hspl : F ≤ D*partition A hV s (u++v) := (partition_split_relaxed A H hK hV hVM hs hS u v).1
  have hf : partition A hV s u*T a ≤ Q*F := by
    unfold partition
    dsimp only [F]
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (partition_compare (B a) (B i) H hK hV hVM hs hS v) (weight_pos _ _ _ _ _).le
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hspl hQ)
  rw [div_le_div_iff₀ (partition_pos _ _ _ _) (partition_pos _ _ _ _)]
  have h1 := mul_le_mul_of_nonneg_right hn (partition_pos A hV s u).le
  have h2 := mul_le_mul_of_nonneg_left hf' (mul_nonneg (Real.exp_pos (s*(24*K+16))).le (weight_pos A hV s u a).le)
  change _ ≤ (U*Q*D)*weight A hV s u a*partition A hV s (u++v)
  change U*weight A hV s u a*(partition A hV s u*T a) ≤ _ at h2
  nlinarith only [h1,h2]


def Kind.scale : Kind → ℝ
  | .ii => 1
  | _ => 2

theorem Kind.scale_range (k : Kind) : 1 ≤ k.scale ∧ k.scale ≤ 2 := by cases k <;> norm_num [scale]

theorem kid_of_I (d : Digit) (j : Kid .i d) : kidTag j=.ii := by
  cases d <;> fin_cases j <;> decide

structure BandLayer (V : ℝ) (n : ℕ) where
  t : PolynomialTriple
  S : LayerShape
  G : LayerGeometry S V t
  q : ℕ
  prev : ℕ
  deg : PolyDegrees t q prev
  period : S.counts.period=q
  balance : S.counts.i=S.counts.iii+prev
  growth : ∀ (i : S.Index) (x : ℝ), x ∈ (G.chart i).band.region →
    (2:ℝ)^n*(S.tag i).scale ≤ 2* |((S.tag i).gen t).derivative.eval x|

namespace BandLayer
variable {V : ℝ} {n : ℕ}
def base (V : ℝ) (hV : 512 ≤ V) : BandLayer V 0 where
  t := PolynomialTriple.base V
  S := LayerShape.base
  G := LayerGeometry.base V hV
  q := 1
  prev := 0
  deg := degrees_base V
  period := by rw [LayerShape.counts_base]; decide
  balance := by rw [LayerShape.counts_base]
  growth := by
    intro i x _
    cases i with
    | false =>
      change (2:ℝ)^0*2 ≤ 2* |((X-C V).derivative.eval x)|
      norm_num
    | true =>
      change (2:ℝ)^0*2 ≤ 2* |((X : ℝ[X]).derivative.eval x)|
      norm_num

def next (L : BandLayer V n) (hV : 512 ≤ V) (d : Digit) : BandLayer V (n+1) where
  t := L.t.next d
  S := L.S.next d
  G := L.G.next hV d
  q := d.value*L.q+L.prev
  prev := L.q
  deg := L.deg.next d
  period := by rw [LayerShape.counts_next,BandCount.next_period _ _ L.balance,L.period]
  balance := by rw [LayerShape.counts_next,BandCount.next_balance,L.period]
  growth := by
    intro ⟨i,j⟩ x hx
    change (2:ℝ)^(n+1)*(kidTag j).scale ≤ 2* |((kidTag j).gen (L.t.next d)).derivative.eval x|
    have HB := L.G.kid_bounds hV d i j
    have hpx := HB.1 hx
    have hP := L.growth i x hpx
    have hden := abs_pos.mpr ((L.G.chart i).band.noncritical x hpx)
    have hu := HB.2
    cases hh : (kidCode j).2 with
    | none =>
      rw [hh] at hu
      have hd := kid_duplicate _ _ j hh
      have ht : kidTag j=.ii := by rw [kidTag,hd.2.2]; rfl
      rw [hu.2,ht,pow_succ]
      rw [hd.1] at hP
      change (2:ℝ)^n*2 ≤ _ at hP
      simpa only [hd.1,Kind.scale,mul_one] using hP
    | some c =>
      rw [hh] at hu
      obtain ⟨hb,_⟩ := abs_le.mp (hu.2 x hx)
      have hfac : 1 ≤ c.factor := by cases c <;> norm_num [RootCell.factor]
      have hfour : 4 ≤ |((kidTag j).gen (L.t.next d)).derivative.eval x /
          ((L.S.tag i).gen L.t).derivative.eval x| := by
        linarith [mul_le_mul_of_nonneg_right hfac (show 0 ≤ V by linarith)]
      rw [abs_div,le_div_iff₀ hden] at hfour
      have h1 := mul_le_mul_of_nonneg_left (Kind.scale_range (L.S.tag i)).1 (by positivity : 0 ≤ (2:ℝ)^n)
      have h2 := mul_le_mul_of_nonneg_left (Kind.scale_range (kidTag j)).2 (by positivity : 0 ≤ (2:ℝ)^n)
      rw [pow_succ]
      nlinarith only [hP,h1,h2,hfour]

def region (L : BandLayer V n) := ⋃ i : L.S.Index, (L.G.chart i).band.region

theorem closed_region (L : BandLayer V n) : IsClosed L.region :=
  isClosed_iUnion_of_finite fun _ => isClosed_Icc

theorem next_region (L : BandLayer V n) (hV : 512 ≤ V) (d : Digit) : (L.next hV d).region ⊆ L.region := by
  rintro x hx
  obtain ⟨⟨i,j⟩,hj⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,(L.G.kid_bounds hV d i j).1 hj⟩

theorem trace_cover (L : BandLayer V n) {e : ℝ} (h : L.t.x.eval e=2) : e ∈ L.region := by
  obtain ⟨i,_,hi⟩ := L.G.covers L.q L.prev L.deg L.period (x:=e) (by rw [h]; norm_num)
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

theorem width_small (L : BandLayer V n) (i : L.S.Index) : (L.G.chart i).band.width ≤ 8/(2:ℝ)^n := by
  obtain ⟨x,hx,hm⟩ := (L.G.chart i).band.width_mvt
  have hg := L.growth i x hx
  have h1 := mul_le_mul_of_nonneg_left (Kind.scale_range (L.S.tag i)).1 (by positivity : 0 ≤ (2:ℝ)^n)
  have h2 : (2:ℝ)^n ≤ 2* |((L.S.tag i).gen L.t).derivative.eval x| := by linarith
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  have hw : 0 ≤ (L.G.chart i).band.width := abs_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right h2 hw,hm]

theorem near_level (L : BandLayer V n) (i : L.S.Index) (hi : L.S.tag i ≠ .i) {e : ℝ}
    (he : e ∈ (L.G.chart i).band.region) :
    ∃ E, L.t.x.eval E=2 ∧ |E-e| ≤ 8/(2:ℝ)^n := by
  let B := (L.G.chart i).band
  have hgen : (L.S.tag i).gen L.t=L.t.x := by cases h : L.S.tag i <;> simp_all [Kind.gen]
  refine ⟨B.b,by rw [← hgen]; exact B.right,?_⟩
  apply le_trans _ (L.width_small i)
  change |B.b-e| ≤ |B.b-B.a|
  change e ∈ uIcc B.a B.b at he
  rcases le_total B.a B.b with h|h
  · rw [uIcc_of_le h] at he
    rw [abs_of_nonneg (sub_nonneg.mpr he.2),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [he.1]
  · rw [uIcc_of_ge h] at he
    rw [abs_of_nonpos (sub_nonpos.mpr he.1),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [he.2]

theorem near_pair (L : BandLayer V n) (hV : 512 ≤ V) (d : Digit) {e : ℝ} (he : e ∈ (L.next hV d).region) :
    (∃ E, L.t.x.eval E=2 ∧ |E-e| ≤ 8/(2:ℝ)^n) ∨
    (∃ E, (L.t.next d).x.eval E=2 ∧ |E-e| ≤ 8/(2:ℝ)^(n+1)) := by
  obtain ⟨⟨i,j⟩,hj⟩ := Set.mem_iUnion.mp he
  by_cases hi : L.S.tag i=.i
  · right
    apply (L.next hV d).near_level ⟨i,j⟩ _ hj
    change kidTag j ≠ Kind.i
    have hall (k : Kind) (h : k=.i) (a : Kid k d) : kidTag a ≠ .i := by
      subst k
      rw [kid_of_I]
      decide
    exact hall _ hi j
  · exact Or.inl (L.near_level i hi ((L.G.kid_bounds hV d i j).1 hj))

end BandLayer

def bandLayers (V : ℝ) (hV : 512 ≤ V) (d : ℕ → Digit) : (n : ℕ) → BandLayer V (n+1)
  | 0 => (BandLayer.base V hV).next hV .two
  | n+1 => (bandLayers V hV d n).next hV (d n)

def digitCantor (V : ℝ) (hV : 512 ≤ V) (d : ℕ → Digit) := ⋂ n, (bandLayers V hV d n).region

theorem bands_period_limit (V : ℝ) (hV : 512 ≤ V) (d : ℕ → Digit) :
    spectralLimit (fun n => {e | (bandLayers V hV d n).t.x.eval e=2})=digitCantor V hV d := by
  let L := bandLayers V hV d
  have hmono : Antitone (fun n => (L n).region) := antitone_nat_of_succ_le (fun n => (L n).next_region hV (d n))
  ext e
  constructor
  · intro he
    apply Set.mem_iInter.mpr
    intro n
    rw [← (L n).closed_region.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k,hk,E,hE,hε'⟩ := he ε hε n
    exact ⟨E,hmono hk ((L k).trace_cover hE),by simpa only [Real.dist_eq,abs_sub_comm e E] using hε'⟩
  · intro he ε hε N
    have ht : Tendsto (fun k : ℕ => 8/(2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
    let n := max N M
    have hn : N ≤ n := le_max_left _ _
    have hm : M ≤ n := le_max_right _ _
    have hh := (L n).near_pair hV (d n) (Set.mem_iInter.mp he (n+1))
    rcases hh with ⟨E,hE,hb⟩|⟨E,hE,hb⟩
    · exact ⟨n,hn,E,hE,hb.trans_lt (hM (n+1) (by omega))⟩
    · exact ⟨n+1,by omega,E,hE,hb.trans_lt (hM (n+1+1) (by omega))⟩


def digitWord (d : ℕ → Digit) (n : ℕ) := (List.range n).map d

theorem digitWord_succ (d : ℕ → Digit) (n : ℕ) : digitWord d (n+1)=digitWord d n++[d n] := by
  simp [digitWord,List.range_succ]

theorem digitWord_split (d : ℕ → Digit) {j n : ℕ} (h : j ≤ n) :
    ∃ v, digitWord d n=digitWord d j++v := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm⟩
  | succ n _ ih =>
    obtain ⟨v,he⟩ := ih
    exact ⟨v++[d n],by rw [digitWord_succ,he,List.append_assoc]⟩

def leadingTwo (d : ℕ → Digit) : ℕ → Digit
  | 0 => .two
  | n+1 => d n

theorem leading_prefix (d : ℕ → Digit) (n : ℕ) : digitWord (leadingTwo d) (n+1)=Digit.two::digitWord d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digitWord_succ,ih,digitWord_succ]
    rfl


def spanUnion {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w : List Digit) :=
  ⋃ a : Address k w, (descend hV N w a).region

def rootedCantor {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (d : ℕ → Digit) :=
  ⋂ n, spanUnion N hV (digitWord d n)

theorem span_closed {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w : List Digit) :
    IsClosed (spanUnion N hV w) := isClosed_iUnion_of_finite (fun _ => isClosed_Icc)

theorem span_empty_word {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) :
    spanUnion N hV []=N.region := by
  change (⋃ _a : PUnit, N.region)=N.region
  exact Set.Subset.antisymm (iUnion_subset (fun _ => Subset.rfl)) (subset_iUnion_of_subset PUnit.unit Subset.rfl)

theorem span_subset {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w : List Digit) :
    spanUnion N hV w ⊆ N.region := iUnion_subset (descendant_subset hV N w)

theorem span_append_subset {V : ℝ} {k : Kind} (N : ChartNode V k) (hV : 512 ≤ V) (w v : List Digit) :
    spanUnion N hV (w++v) ⊆ spanUnion N hV w := by
  rintro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨b,c,rfl⟩ := append_covers w v a
  rw [descend_append_region] at ha
  exact mem_iUnion.mpr ⟨b,descendant_subset hV (descend hV N w b) v c ha⟩

def packedNext {V : ℝ} (hV : 512 ≤ V) (L : Σ n, BandLayer V n) (d : Digit) : Σ n, BandLayer V n :=
  ⟨_,L.2.next hV d⟩

def BandLayer.node {V : ℝ} {n : ℕ} (L : BandLayer V n) (i : L.S.Index) : ChartNode V (L.S.tag i) :=
  ⟨L.t,L.G.chart i⟩

theorem forest_fold {V : ℝ} (hV : 512 ≤ V) (L : Σ n, BandLayer V n) (w : List Digit) :
    (w.foldl (packedNext hV) L).2.region=⋃ i : L.2.S.Index, spanUnion (L.2.node i) hV w := by
  induction w generalizing L with
  | nil => simp [span_empty_word,BandLayer.region,BandLayer.node,ChartNode.region,ChartNode.band]
  | cons d w ih =>
    rw [List.foldl_cons,ih]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i,j⟩,hi⟩ := mem_iUnion.mp hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,a⟩,ha⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨⟨j,a⟩,ha⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,j⟩,mem_iUnion.mpr ⟨a,ha⟩⟩

theorem fold_digits {V : ℝ} (hV : 512 ≤ V) (d : ℕ → Digit) (n : ℕ) :
    (digitWord (leadingTwo d) (n+1)).foldl (packedNext hV) ⟨0,BandLayer.base V hV⟩=⟨_,bandLayers V hV d n⟩ := by
  rw [leading_prefix,List.foldl_cons]
  induction n with
  | zero => rfl
  | succ n ih => rw [digitWord_succ,List.foldl_append,ih]; rfl

theorem cantor_forest {V : ℝ} (hV : 512 ≤ V) (d : ℕ → Digit) :
    digitCantor V hV d=⋃ i : Bool, rootedCantor ((BandLayer.base V hV).node i) hV (leadingTwo d) := by
  let L := BandLayer.base V hV
  have hh (n : ℕ) : (bandLayers V hV d n).region=
      ⋃ i : Bool, spanUnion (L.node i) hV (digitWord (leadingTwo d) (n+1)) := by
    have h := forest_fold hV (⟨0,BandLayer.base V hV⟩ : Σ n, BandLayer V n) (digitWord (leadingTwo d) (n+1))
    rw [fold_digits] at h
    exact h
  ext x
  constructor
  · intro hx
    have hlevels (n : ℕ) := Set.mem_iInter.mp hx n
    have hfirst := hlevels 0
    rw [hh] at hfirst
    obtain ⟨i,hi⟩ := mem_iUnion.mp hfirst
    have hseed : x ∈ (L.node i).region := span_subset _ _ _ hi
    apply mem_iUnion.mpr
    refine ⟨i,mem_iInter.mpr ?_⟩
    intro n
    cases n with
    | zero => simpa only [digitWord,List.range_zero,List.map_nil,span_empty_word] using hseed
    | succ n =>
      have hc := hlevels n
      rw [hh] at hc
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      have he : i=j := by
        by_contra hn
        exact Set.disjoint_left.mp (L.G.disj hn) hseed (span_subset _ _ _ hj)
      subst j
      exact hj
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_iInter.mpr
    intro n
    rw [hh]
    exact mem_iUnion.mpr ⟨i,mem_iInter.mp hi (n+1)⟩

theorem base_speed (V : ℝ) (hV : 512 ≤ V) (i : Bool) (x : ℝ) : ((BandLayer.base V hV).node i).speed x=1 := by
  cases i
  · change ((X-C V).derivative.eval x)=1; simp
  · change ((X : ℝ[X]).derivative.eval x)=1; simp


theorem compact_mass_limit {X : Type*} [MetricSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → ProbabilityMeasure X) (C : ℝ≥0) (s : ℝ)
    (h : ∀ (x : X) (r : ℝ), 0<r →
        ∀ᶠ n : ℕ in atTop, (μ n : Measure X) (ball x r) ≤ C*(ENNReal.ofReal r)^s) :
    ∃ ν : ProbabilityMeasure X, ∀ (x : X) (r : ℝ), 0<r →
      (ν:Measure X) (ball x r) ≤ C*(ENNReal.ofReal r)^s := by
  obtain ⟨ν,_,φ,hφ,hν⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (μ n))
  refine ⟨ν,?_⟩
  intro x r hr
  have hc := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (isOpen_ball (x:=x) (ε:=r))
  apply hc.trans
  have hh : ∀ᶠ n : ℕ in atTop, (μ (φ n) : Measure X) (ball x r) ≤ C*(ENNReal.ofReal r)^s :=
    hφ.tendsto_atTop.eventually (h x r hr)
  exact liminf_le_of_frequently_le' hh.frequently

theorem mass_diameter_bound {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (C : ℝ≥0) (s : ℝ)
    (h : ∀ (x : X) (r : ℝ), 0<r → μ (ball x r) ≤ C*(ENNReal.ofReal r)^s)
    (A : Set X) (hA : ediam A ≠ ⊤) : μ A ≤ C*(ediam A)^s := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  let r (n : ℕ) := (ediam A).toReal+1/((n:ℝ)+1)
  have hlim : Tendsto r atTop (𝓝 (ediam A).toReal) := by
    simpa [r] using (tendsto_const_nhds (x:=(ediam A).toReal)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hcont : Continuous (fun t : ℝ => (C:ℝ≥0∞)*(ENNReal.ofReal t)^s) :=
    (ENNReal.continuous_const_mul (by simp)).comp
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
  have hl := hcont.continuousAt.tendsto.comp hlim
  rw [ENNReal.ofReal_toReal hA] at hl
  apply ge_of_tendsto' hl
  intro n
  have hr : (ediam A).toReal<r n := by dsimp [r]; linarith [show 0<1/((n:ℝ)+1) by positivity]
  apply (measure_mono (t:=ball a (r n)) ?_).trans (h a (r n) ((ENNReal.toReal_nonneg).trans_lt hr))
  intro x hx
  exact (dist_le_diam_of_mem' hA hx ha).trans_lt hr

theorem dim_lower_from_measures {X : Type*} [MetricSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → ProbabilityMeasure X) {C : ℝ≥0} (hC : 0<C)
    (s : ℝ≥0) (h : ∀ (x : X) (r : ℝ), 0<r →
        ∀ᶠ n : ℕ in atTop, (μ n : Measure X) (ball x r) ≤ C*(ENNReal.ofReal r)^(s:ℝ)) :
    (s:ℝ≥0∞) ≤ dimH (univ:Set X) := by
  obtain ⟨ν,hν⟩ := compact_mass_limit μ C (s:ℝ) h
  let η : Measure X := (C:ℝ≥0∞)⁻¹ • (ν:Measure X)
  have hC0 : (C:ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C:ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas : η ≤ Measure.hausdorffMeasure (s:ℝ) := by
    apply Measure.le_hausdorffMeasure _ _ 1 (by norm_num)
    intro A hA
    have hb := mass_diameter_bound (ν:Measure X) C (s:ℝ) hν A (ne_top_of_le_ne_top (by norm_num) hA)
    calc
      η A = (C:ℝ≥0∞)⁻¹*(ν:Measure X) A := rfl
      _ ≤ (C:ℝ≥0∞)⁻¹*((C:ℝ≥0∞)*(ediam A)^(s:ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hC0 hCt,one_mul]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  have hh := hmeas (univ:Set X)
  rw [hz] at hh
  have hzero : η univ=0 := le_antisymm hh bot_le
  simpa [η,Measure.smul_apply,ENNReal.inv_eq_zero,hCt] using hzero

theorem dim_upper_from_covers {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (s : ℝ≥0) (I : ℕ → Type*) [∀ k,Fintype (I k)] (B : ∀ k, I k → Set X)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (hsmall : ∀ᶠ k : ℕ in atTop, ∀ j, ediam (B k j) ≤ r k)
    (hcover : ∀ k, K ⊆ ⋃ j, B k j)
    (hz : Tendsto (fun k => ∑ j, ediam (B k j)^(s:ℝ)) atTop (𝓝 0)) :
    dimH K ≤ (s:ℝ≥0∞) := by
  have h := Measure.hausdorffMeasure_le_liminf_sum (s:ℝ) K r hr B hsmall (.of_forall hcover)
  rw [hz.liminf_eq] at h
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top (by simp) h)


def atomTotal {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → ℝ) (S : Set ℝ) :=
  ∑ i, S.indicator (fun _ => w i) (z i)

def atomMeasure {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i/(∑ j, w j)) • Measure.dirac (z i)

theorem atomTotal_nonneg {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Set ℝ) : 0 ≤ atomTotal z w S := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : z i ∈ S <;> simp [h,hw]

theorem atomMeasure_apply {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Set ℝ) : atomMeasure z w S=ENNReal.ofReal (atomTotal z w S/(∑ j,w j)) := by
  classical
  have ht : 0 ≤ ∑ j,w j := Finset.sum_nonneg (fun j _ => hw j)
  rw [atomMeasure,Measure.finsetSum_apply,atomTotal,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : z i ∈ S <;> simp [Measure.smul_apply,Measure.dirac_apply,h]
  · intro i _
    apply div_nonneg _ ht
    by_cases h : z i ∈ S <;> simp [h,hw]

def atomicProbability {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) : ProbabilityMeasure ℝ :=
  ⟨atomMeasure z w,⟨by
    rw [atomMeasure_apply z w (fun i => (hw i).le)]
    have ht : 0 < ∑ j,w j := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
    simp [atomTotal,ht.ne']⟩⟩

theorem atomic_real {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : Set ℝ) : (atomicProbability z w hw : Measure ℝ).real S=atomTotal z w S/(∑ j,w j) := by
  change (atomMeasure z w S).toReal=_
  rw [atomMeasure_apply z w (fun i => (hw i).le),ENNReal.toReal_ofReal]
  exact div_nonneg (atomTotal_nonneg _ _ (fun i => (hw i).le) _) (Finset.sum_nonneg (fun j _ => (hw j).le))

theorem level_mass_limit (μ : ℕ → ProbabilityMeasure ℝ) (F : ℕ → Set ℝ) (hF : ∀ j, IsClosed (F j))
    (hc : IsCompact (F 0)) (h0 : ∀ n, (μ n:Measure ℝ) (F 0)ᶜ=0)
    (hm : ∀ j, ∀ᶠ n : ℕ in atTop, (μ n:Measure ℝ) (F j)ᶜ=0)
    (C : ℝ≥0) (s : ℝ) (hb : ∀ (x r : ℝ), 0<r → ∀ᶠ n : ℕ in atTop,
      (μ n : Measure ℝ) (ball x r) ≤ C*(ENNReal.ofReal r)^s) :
    ∃ ν : ProbabilityMeasure ℝ, (ν:Measure ℝ) (⋂ j,F j)=1 ∧ ∀ (x r : ℝ), 0<r →
      (ν:Measure ℝ) (ball x r) ≤ C*(ENNReal.ofReal r)^s := by
  have compact := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E:=ℝ) (u:=fun _ => (0:ℝ≥0)) (K:=fun _ => F 0) tendsto_const_nhds (fun _ => hc) (Or.inl inferInstance)
  have belongs (n : ℕ) : μ n ∈ {p : ProbabilityMeasure ℝ | ∀ _j : ℕ, p (F 0)ᶜ ≤ 0} := by
    intro j
    simp [ProbabilityMeasure.coeFn_def,h0]
  obtain ⟨ν,_,φ,hφ,hν⟩ := compact.tendsto_subseq belongs
  have hopen (U : Set ℝ) (hU : IsOpen U) (b : ℝ≥0∞) (hu : ∀ᶠ n : ℕ in atTop, (μ n : Measure ℝ) U ≤ b) :
      (ν:Measure ℝ) U ≤ b :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hU).trans
      (liminf_le_of_frequently_le' (hφ.tendsto_atTop.eventually hu).frequently)
  refine ⟨ν,?_,fun x r hr => hopen _ isOpen_ball _ (hb x r hr)⟩
  have hz : (ν:Measure ℝ) (⋂ j,F j)ᶜ=0 := by
    rw [compl_iInter]
    apply measure_iUnion_null
    intro j
    apply le_antisymm _ bot_le
    exact hopen _ (hF j).isOpen_compl 0 ((hm j).mono (fun _ hn => hn.le))
  have hh := measure_add_measure_compl (μ:=(ν:Measure ℝ)) (MeasurableSet.iInter (fun j => (hF j).measurableSet))
  simpa only [hz,add_zero,measure_univ] using hh

theorem levels_dim_lower (μ : ℕ → ProbabilityMeasure ℝ) (F : ℕ → Set ℝ) (hF : ∀ j, IsClosed (F j))
    (hc : IsCompact (F 0)) (h0 : ∀ n, (μ n:Measure ℝ) (F 0)ᶜ=0)
    (hm : ∀ j, ∀ᶠ n : ℕ in atTop, (μ n:Measure ℝ) (F j)ᶜ=0)
    {C : ℝ≥0} (hC : 0<C) (s : ℝ≥0) (hb : ∀ (x r : ℝ), 0<r → ∀ᶠ n : ℕ in atTop,
      (μ n : Measure ℝ) (ball x r) ≤ C*(ENNReal.ofReal r)^(s:ℝ)) :
    (s:ℝ≥0∞) ≤ dimH (⋂ j,F j) := by
  obtain ⟨ν,hν,hb⟩ := level_mass_limit μ F hF hc h0 hm C (s:ℝ) hb
  let η : Measure ℝ := (C:ℝ≥0∞)⁻¹ • (ν:Measure ℝ)
  have hC0 : (C:ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C:ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas : η ≤ Measure.hausdorffMeasure (s:ℝ) := by
    apply Measure.le_hausdorffMeasure _ _ 1 (by norm_num)
    intro A hA
    have hh := mass_diameter_bound (ν:Measure ℝ) C (s:ℝ) hb A (ne_top_of_le_ne_top (by norm_num) hA)
    calc
      η A = (C:ℝ≥0∞)⁻¹*(ν:Measure ℝ) A := rfl
      _ ≤ (C:ℝ≥0∞)⁻¹*((C:ℝ≥0∞)*(ediam A)^(s:ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hC0 hCt,one_mul]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  have hh := hmeas (⋂ j,F j)
  rw [hz] at hh
  have hzero : η (⋂ j,F j)=0 := le_antisymm hh bot_le
  simpa [η,Measure.smul_apply,hν,ENNReal.inv_eq_zero,hCt] using hzero


structure RealSpan where
  a : ℝ
  b : ℝ

def RealSpan.region (B : RealSpan) := uIcc B.a B.b
def RealSpan.width (B : RealSpan) := |B.b-B.a|

theorem RealSpan.abs_gap (B : RealSpan) {x y : ℝ} (hx : x ∈ B.region) (hy : y ∈ B.region) :
    |x-y| ≤ B.width := by
  unfold region at hx hy
  unfold width
  rcases le_total B.a B.b with h|h
  · rw [uIcc_of_le h] at hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  · rw [uIcc_of_ge h] at hx hy
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem RealSpan.volume_real (B : RealSpan) : volume.real B.region=B.width := by
  rcases le_total B.a B.b with h|h
  · simp [MeasureTheory.measureReal_def,region,width,uIcc_of_le h,Real.volume_Icc,abs_of_nonneg (sub_nonneg.mpr h),
      ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  · rw [region,uIcc_of_ge h,MeasureTheory.measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
    unfold width
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]

theorem RealSpan.inside_clip (B : RealSpan) {x r : ℝ} (hw : B.width ≤ r)
    (hn : (B.region ∩ ball x r).Nonempty) : B.region ⊆ Icc (x-2*r) (x+2*r) := by
  obtain ⟨y,hy,hb⟩ := hn
  rw [mem_ball,Real.dist_eq] at hb
  intro z hz
  obtain ⟨h0,h1⟩ := abs_le.mp ((B.abs_gap hz hy).trans hw)
  obtain ⟨h2,h3⟩ := abs_lt.mp hb
  exact ⟨by linarith,by linarith⟩

theorem clip_sum {ι : Type*} (F : Finset ι) (B : ι → RealSpan) (J : Set ℝ) (hJ : MeasurableSet J)
    (hf : volume J ≠ ⊤) (P : Set ℝ) (hdis : (F : Set ι).PairwiseDisjoint (fun i => (B i).region))
    (hin : ∀ i ∈ F,(B i).region ⊆ P) :
    (∑ i ∈ F, volume.real ((B i).region ∩ J)) ≤ volume.real (P ∩ J) := by
  rw [← measureReal_biUnion_finset (f:=fun i => (B i).region ∩ J)
    (fun i hi j hj hj' => (hdis hi hj hj').mono inter_subset_left inter_subset_left)
    (fun _ _ => measurableSet_Icc.inter hJ)
    (fun _ _ => measure_ne_top_of_subset inter_subset_right hf)]
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right hf)
  intro x hx
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
  exact ⟨hin i hi hx.1,hx.2⟩

theorem stopping_mass {I : ℕ → Type*} [∀ n, Fintype (I n)] (B : ∀ n, I n → RealSpan)
    (child : ∀ n, I n → Finset (I (n+1)))
    (inside : ∀ n i j, j ∈ child n i → (B (n+1) j).region ⊆ (B n i).region)
    (apart : ∀ n, Pairwise fun i j => Disjoint (B n i).region (B n j).region)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {N : ℕ} {x r s D c : ℝ}
    (hr : 0<r) (hs : 0 ≤ s) (hD : 0 ≤ D) (hc : 0<c)
    (scale : ∀ n i j, j ∈ child n i → c*(B n i).width ≤ (B (n+1) j).width)
    (first : ∀ i, c*r ≤ (B 0 i).width)
    (mesh : ∀ i, (B N i).width ≤ r)
    (cylinder : ∀ n ≤ N, ∀ i, μ.real (B n i).region ≤ D*(B n i).width^s)
    (split : ∀ n < N, ∀ i, μ.real ((B n i).region ∩ ball x r) ≤
      ∑ j ∈ child n i, μ.real ((B (n+1) j).region ∩ ball x r))
    (total : μ.real (ball x r) ≤ ∑ i, μ.real ((B 0 i).region ∩ ball x r)) :
    μ.real (ball x r) ≤ (4*D/c)*r^s := by
  classical
  let J := Icc (x-2*r) (x+2*r)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hfin : volume J ≠ ⊤ := by dsimp [J]; rw [Real.volume_Icc]; simp
  let K := (D*r^s)/(c*r)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hD (Real.rpow_nonneg hr.le s)) (mul_pos hc hr).le
  have small (n : ℕ) (hn : n ≤ N) (i : I n) (hlo : c*r ≤ (B n i).width) (hi : (B n i).width ≤ r) :
      μ.real ((B n i).region ∩ ball x r) ≤ K*volume.real ((B n i).region ∩ J) := by
    rcases ((B n i).region ∩ ball x r).eq_empty_or_nonempty with h|h
    · rw [h,measureReal_empty]
      exact mul_nonneg hK ENNReal.toReal_nonneg
    · have incl := (B n i).inside_clip hi h
      rw [inter_eq_left.mpr incl,(B n i).volume_real]
      have hl : 1 ≤ (B n i).width/(c*r) := (one_le_div (mul_pos hc hr)).mpr hlo
      calc
        _ ≤ μ.real (B n i).region := measureReal_mono inter_subset_left
        _ ≤ D*(B n i).width^s := cylinder n hn i
        _ ≤ D*r^s := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hi hs) hD
        _ ≤ K*(B n i).width := by
          dsimp [K]
          have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg hD (Real.rpow_nonneg hr.le s))
          rw [mul_one] at hh
          exact hh.trans_eq (by ring)
  have recBound (d : ℕ) : ∀ n, n+d=N → ∀ i : I n, c*r ≤ (B n i).width →
      μ.real ((B n i).region ∩ ball x r) ≤ K*volume.real ((B n i).region ∩ J) := by
    induction d with
    | zero =>
      intro n hn i hi
      have he : n=N := by omega
      subst n; exact small _ le_rfl i hi (mesh i)
    | succ d ih =>
      intro n hn i hcr
      by_cases h : (B n i).width ≤ r
      · exact small n (by omega) i hcr h
      · have hn' : n<N := by omega
        apply (split n hn' i).trans
        calc
          _ ≤ ∑ j ∈ child n i, K*volume.real ((B (n+1) j).region ∩ J) := by
            apply Finset.sum_le_sum
            intro j hj
            exact ih (n+1) (by omega) j ((mul_le_mul_of_nonneg_left (le_of_not_ge h) hc.le).trans (scale n i j hj))
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (clip_sum _ _ J hJ hfin _ (fun _ _ _ _ h => apart _ h) (inside n i)) hK
  have hroot := Finset.sum_le_sum (s:=Finset.univ) (fun (i : I 0) _ => recBound N 0 (by omega) i (first i))
  rw [← Finset.mul_sum] at hroot
  have hs0 := clip_sum (Finset.univ : Finset (I 0)) (B 0) J hJ hfin univ
    (fun _ _ _ _ h => apart 0 h) (fun _ _ => subset_univ _)
  rw [univ_inter] at hs0
  have hvol : volume.real J=4*r := by
    rw [MeasureTheory.measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have hfinal := (total.trans hroot).trans (mul_le_mul_of_nonneg_left hs0 hK)
  rw [hvol] at hfinal
  apply hfinal.trans_eq
  dsimp [K]; field_simp <;> ring


open MeasureTheory Metric
open scoped ENNReal NNReal

def nodeMeasure {V : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (w : List Digit) :=
  atomicProbability (fun a : Address k w => (descend hV A w a).band.b) (weight A hV s w) (weight_pos A hV s w)

theorem endpoint_prefix {V : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (u v : List Digit)
    (a : Address k u) (b : Address (terminalKind u a) v) :
    (descend hV A (u++v) (appendAddr u a v b)).band.b ∈ (descend hV A u a).region := by
  rw [(descend_append_end hV A u a v b).1]
  exact descendant_subset hV (descend hV A u a) v b right_mem_uIcc

theorem nodeMeasure_supported {V : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (s : ℝ) (u v : List Digit) :
    (nodeMeasure A hV s (u++v):Measure ℝ) (spanUnion A hV u)ᶜ=0 := by
  change atomMeasure _ _ _=0
  rw [atomMeasure_apply _ _ (fun i => (weight_pos _ _ _ _ i).le)]
  have h0 : atomTotal (fun a : Address k (u++v) => (descend hV A (u++v) a).band.b)
      (weight A hV s (u++v)) (spanUnion A hV u)ᶜ=0 := by
    apply Finset.sum_eq_zero
    intro a _
    obtain ⟨b,c,rfl⟩ := append_covers u v a
    exact Set.indicator_of_notMem (by
      rw [Set.notMem_compl_iff]
      exact mem_iUnion.mpr ⟨b,endpoint_prefix A hV u v b c⟩) _
  rw [h0,zero_div,ENNReal.ofReal_zero]

theorem nodeMeasure_region {V : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (s : ℝ)
    (u v : List Digit) (a : Address k u) :
    (nodeMeasure A hV s (u++v):Measure ℝ).real (descend hV A u a).region=
      (∑ b : Address (terminalKind u a) v, weight A hV s (u++v) (appendAddr u a v b))/partition A hV s (u++v) := by
  classical
  rw [nodeMeasure,atomic_real,atomTotal,sum_addresses u v]
  apply congrArg (fun x : ℝ => x/partition A hV s (u++v))
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro b _
    exact Set.indicator_of_mem (endpoint_prefix A hV u v a b) _
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro b _
    exact Set.indicator_of_notMem (fun hx => Set.disjoint_left.mp (descendants_disjoint A hV u hj)
      (endpoint_prefix A hV u v j b) hx) _
  · simp

def nodeSpan {V : ℝ} {k : Kind} (A : ChartNode V k) : RealSpan := ⟨A.band.a,A.band.b⟩

theorem RealSpan.ediam_region (B : RealSpan) : ediam B.region=ENNReal.ofReal B.width := by
  rcases le_total B.a B.b with h|h
  · simp [RealSpan.region,RealSpan.width,uIcc_of_le h,Real.ediam_Icc,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [RealSpan.region,uIcc_of_ge h,Real.ediam_Icc,RealSpan.width,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]

def meshWidth (V : ℝ) (n : ℕ) := Real.exp (Real.log 4-(((n:ℝ)-1)/2)*Real.log (V-100))

theorem descendant_width_le_mesh {V : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V) (hA : ∀ x,A.speed x=1)
    (w : List Digit) (a : Address k w) : (descend hV A w a).width ≤ meshWidth V w.length := by
  let B := descend hV A w a
  obtain ⟨x,hx,hm⟩ := B.band.width_mvt
  have hn : |B.speed x| ≠ 0 := abs_ne_zero.mpr (B.band.noncritical x hx)
  have he := congrArg Real.log (show |B.speed x| *B.width=4 from hm)
  rw [Real.log_mul hn B.width_pos.ne'] at he
  have hg := (path_costs A hV w a hx).2.2.2
  have he' : pathGain A hV w a x=Real.log |B.speed x| := by
    change Real.log |B.speed x|-Real.log |A.speed x|=_
    simp [hA]
  rw [he'] at hg
  have hl : 0 ≤ Real.log (V-100) := Real.log_nonneg (by linarith)
  have hd : (((w.length:ℝ)-1)/2)*Real.log (V-100) ≤ Real.log |B.speed x| := by
    apply le_trans _ hg
    apply mul_le_mul_of_nonneg_right _ hl
    linarith [(terminalKind w a).delay_bounds.1,k.delay_bounds.2]
  change B.width ≤ Real.exp _
  rw [← Real.log_le_log_iff B.width_pos (Real.exp_pos _),Real.log_exp]
  linarith

theorem mesh_zero {V : ℝ} (hV : 512 ≤ V) : Tendsto (meshWidth V) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro b
  have hc : 0 < Real.log (V-100) := Real.log_pos (by linarith)
  obtain ⟨T,hT⟩ := exists_nat_gt (1+2*(Real.log 4-b)/Real.log (V-100))
  have hD : 2*(Real.log 4-b)/Real.log (V-100)<(T:ℝ)-1 := by linarith
  have hD' := (div_lt_iff₀ hc).mp hD
  filter_upwards [eventually_ge_atTop T] with n hn
  have h' : (T:ℝ) ≤ n := by exact_mod_cast hn
  change Real.log 4-(((n:ℝ)-1)/2)*Real.log (V-100) ≤ b
  nlinarith only [hD',mul_le_mul_of_nonneg_right h' hc.le]

theorem cylinder_mass {V M K s R : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (H : HasStepBound M K) (hK : 0 ≤ K) (hVM : V+3 ≤ M) (hA : ∀ x,A.speed x=1)
    (hs : 0 ≤ s) (hS : s ≤ 1) (u v : List Digit) (a : Address k u) (hR : R ≤ logZ V hV s u) :
    let Q := compareFactor M K
    let D := (Real.exp (s*(24*K+16))*Q*Real.exp (24*K+16))*
      Real.exp (s*(24*K+16+|Real.log 4|))*Q/Real.exp R
    (nodeMeasure A hV s (u++v):Measure ℝ).real (descend hV A u a).region ≤ D*(descend hV A u a).width^s := by
  let Q := compareFactor M K
  let Y := Real.exp (s*(24*K+16))*Q*Real.exp (24*K+16)
  let E := Real.exp (s*(24*K+16+|Real.log 4|))
  let B := descend hV A u a
  have hQ : 0<Q := by dsimp [Q,compareFactor]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ := partition_pos A hV s u
  have href := Real.exp_le_exp.mpr hR
  unfold logZ referenceZ at href
  rw [Real.exp_log (partition_pos _ _ _ _)] at href
  have hLow : Real.exp R ≤ Q*partition A hV s u :=
    href.trans (partition_compare _ A H hK hV hVM hs hS u)
  rw [nodeMeasure_region]
  apply (column_weight_bound A hV H hK hVM hs hS u v a).trans
  change Y*weight A hV s u a/partition A hV s u ≤ Y*E*Q/Real.exp R*B.width^s
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hZ (Real.exp_pos _)]
  have hW := (width_weights A hV H hK hVM hA hs u a).2
  change weight A hV s u a ≤ E*B.width^s at hW
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hY) (Real.exp_pos R).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left hLow (mul_nonneg (mul_nonneg hY hE)
    (Real.rpow_nonneg B.width_pos.le s))
  change Y*E*B.width^s*Real.exp R ≤ _ at h2
  nlinarith only [h1,h2]


def unionLevel {I : ℕ → Type*} (B : ∀ n, I n → RealSpan) (n : ℕ) := ⋃ i, (B n i).region

theorem measureReal_covered {μ : Measure ℝ} [IsProbabilityMeasure μ] (A S T : Set ℝ) (h : μ Sᶜ=0)
    (hin : A ∩ S ⊆ T) : μ.real A ≤ μ.real T := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [mem_ae_iff.mpr h] with x hx hxA
  exact hin ⟨hxA,hx⟩

theorem interval_tree_lower {I : ℕ → Type*} [∀ n, Fintype (I n)] (B : ∀ n, I n → RealSpan)
    (child : ∀ n, I n → Finset (I (n+1)))
    (inside : ∀ n i j, j ∈ child n i → (B (n+1) j).region ⊆ (B n i).region)
    (parent : ∀ n j, ∃ i, j ∈ child n i)
    (apart : ∀ n, Pairwise fun i j => Disjoint (B n i).region (B n j).region)
    (μ : ℕ → ProbabilityMeasure ℝ) (s : ℝ≥0) {D c r₀ : ℝ}
    (hD : 0 ≤ D) (hc : 0<c) (hr₀ : 0<r₀)
    (scale : ∀ n i j, j ∈ child n i → c*(B n i).width ≤ (B (n+1) j).width)
    (seed : ∀ i, c*r₀ ≤ (B 0 i).width)
    (mesh : ∀ r : ℝ, 0<r → ∀ᶠ n : ℕ in atTop, ∀ i, (B n i).width ≤ r)
    (cyl : ∀ n j, j ≤ n → ∀ i, (μ n : Measure ℝ).real (B j i).region ≤ D*(B j i).width^(s:ℝ))
    (support : ∀ n j, j ≤ n → (μ n : Measure ℝ) (unionLevel B j)ᶜ=0) :
    (s:ℝ≥0∞) ≤ dimH (⋂ j, unionLevel B j) := by
  classical
  let C := max (4*D/c) ((r₀^(s:ℝ))⁻¹)+1
  have hC : 0<C := by dsimp [C]; linarith [le_max_left (4*D/c) ((r₀^(s:ℝ))⁻¹),div_nonneg (by positivity : 0 ≤ 4*D) hc.le]
  let K : ℝ≥0 := ⟨C,hC.le⟩
  apply levels_dim_lower μ (unionLevel B) (fun _ => isClosed_iUnion_of_finite (fun _ => isClosed_Icc))
    (isCompact_iUnion (fun _ => isCompact_Icc)) (fun n => support n 0 (Nat.zero_le n))
    (fun j => (eventually_ge_atTop j).mono (fun n hn => support _ _ hn)) (C:=K) (by exact_mod_cast hC) s
  intro x r hr
  filter_upwards [mesh r hr] with n hn
  let η : Measure ℝ := μ n
  letI : IsProbabilityMeasure η := (μ n).property
  have real_bound : η.real (ball x r) ≤ C*r^(s:ℝ) := by
    by_cases hsmall : r ≤ r₀
    · have splits (j : ℕ) (hj : j<n) (i : I j) : η.real ((B j i).region ∩ ball x r) ≤
          ∑ l ∈ child j i, η.real ((B (j+1) l).region ∩ ball x r) := by
        apply le_trans _ (measureReal_biUnion_finset_le (μ:=η) (child j i) (fun l => (B (j+1) l).region ∩ ball x r))
        apply measureReal_covered _ _ _ (support n (j+1) (by omega))
        rintro z ⟨⟨h1,h2⟩,h3⟩
        obtain ⟨l,hl⟩ := mem_iUnion.mp h3
        obtain ⟨i',hi'⟩ := parent j l
        have he : i=i' := by
          by_contra hh
          exact Set.disjoint_left.mp (apart j hh) h1 (inside _ _ _ hi' hl)
        subst i'
        exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hi',hl,h2⟩⟩
      have total : η.real (ball x r) ≤ ∑ i,η.real ((B 0 i).region ∩ ball x r) := by
        apply le_trans _ (measureReal_iUnion_fintype_le (μ:=η) (fun i => (B 0 i).region ∩ ball x r))
        apply measureReal_covered _ _ _ (support n 0 (Nat.zero_le n))
        rintro z ⟨hz,hz'⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
        exact mem_iUnion.mpr ⟨i,hi,hz⟩
      have hs := stopping_mass B child inside apart (μ:=η) hr s.2 hD hc scale
        (fun i => (mul_le_mul_of_nonneg_left hsmall hc.le).trans (seed i)) hn
        (fun j hj => cyl n j hj) splits total
      apply hs.trans
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
      dsimp [C]
      linarith [le_max_left (4*D/c) ((r₀^(s:ℝ))⁻¹)]
    · have h1 : η.real (ball x r) ≤ 1 := by
        have hh := measureReal_mono (μ:=η) (subset_univ (ball x r))
        simpa [measureReal_def] using hh
      have hpow : 0 < r₀^(s:ℝ) := Real.rpow_pos_of_pos hr₀ _
      have h2 := Real.rpow_le_rpow hr₀.le (le_of_not_ge hsmall) s.2
      have h3 : (r₀^(s:ℝ))⁻¹ ≤ C := by dsimp [C]; linarith [le_max_right (4*D/c) ((r₀^(s:ℝ))⁻¹)]
      have hh := mul_le_mul h3 h2 hpow.le hC.le
      apply h1.trans
      calc
        (1:ℝ) = (r₀^(s:ℝ))⁻¹*r₀^(s:ℝ) := (inv_mul_cancel₀ hpow.ne').symm
        _ ≤ _ := hh
  have hh := ENNReal.ofReal_le_ofReal real_bound
  rw [ofReal_measureReal,ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_rpow_of_pos hr] at hh
  have hCK : ENNReal.ofReal C=(K:ℝ≥0∞) :=
    show ENNReal.ofReal (K:ℝ)=(K:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal
  rw [hCK] at hh
  exact hh


theorem root_dim_lower {V s : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (hA : ∀ x,A.speed x=1) (d : ℕ → Digit) (hs : s ∈ Icc (0:ℝ) 1)
    (lower : ∃ R : ℝ, ∀ n, R ≤ logZ V hV s (digitWord d n)) :
    ENNReal.ofReal s ≤ dimH (rootedCantor A hV d) := by
  classical
  obtain ⟨K,hK,H⟩ := uniform_genuine_loss (V+3)
  obtain ⟨R,hR⟩ := lower
  let w := digitWord d
  let B (n : ℕ) (i : Address k (w n)) := nodeSpan (descend hV A (w n) i)
  let c := Real.exp (-(24*K+16+Real.log (4*V+100)))
  let Q := compareFactor (V+3) K
  let D := (Real.exp (s*(24*K+16))*Q*Real.exp (24*K+16))*Real.exp (s*(24*K+16+|Real.log 4|))*Q/Real.exp R
  let child (n : ℕ) (a : Address k (w n)) := Finset.univ.filter
    (fun b : Address k (w (n+1)) => (B (n+1) b).region ⊆ (B n a).region)
  have hparent (n : ℕ) (b : Address k (w (n+1))) :
      ∃ a : Address k (w n), (B (n+1) b).region ⊆ (B n a).region ∧ c*(B n a).width ≤ (B (n+1) b).width := by
    have step (v : List Digit) (b : Address k (v++[d n])) : ∃ a : Address k v,
        (descend hV A (v++[d n]) b).region ⊆ (descend hV A v a).region ∧
        c*(descend hV A v a).width ≤ (descend hV A (v++[d n]) b).width := by
      obtain ⟨a,⟨j,t⟩,rfl⟩ := append_covers v [d n] b
      refine ⟨a,?_,?_⟩
      · exact (descend_append_region A hV v a [d n] (⟨j,t⟩ : Address (terminalKind v a) [d n])).symm ▸
          ((descend hV A v a).child_bounds hV (d n) j).1
      · exact (descend_append_width A hV v a [d n] (⟨j,t⟩ : Address (terminalKind v a) [d n])).symm ▸
          width_child_lower A hV H hK le_rfl hA v a (d n) j
    let P (t : List Digit) := ∀ b : Address k t, ∃ a : Address k (w n),
      (descend hV A t b).region ⊆ (descend hV A (w n) a).region ∧
      c*(descend hV A (w n) a).width ≤ (descend hV A t b).width
    have hp : P (w n++[d n]) := step (w n)
    have hp' : P (w (n+1)) := Eq.mpr (congrArg P (digitWord_succ d n)) hp
    exact hp' b
  have hsep (n : ℕ) : Pairwise fun i j => Disjoint (B n i).region (B n j).region := descendants_disjoint A hV (w n)
  have hc : 0<c := Real.exp_pos _
  have hD : 0 ≤ D := by dsimp [D,Q,compareFactor]; positivity
  let μ (n : ℕ) := nodeMeasure A hV s (w n)
  let s' : ℝ≥0 := ⟨s,hs.1⟩
  have hdim := interval_tree_lower B child (fun n a b hb => (Finset.mem_filter.mp hb).2)
    (fun n b => by obtain ⟨a,ha,_⟩ := hparent n b; exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩)
    hsep μ s' hD hc (r₀:=A.width/c) (div_pos A.width_pos hc) (by
      intro n a b hb
      obtain ⟨i,hi,hw⟩ := hparent n b
      have he : a=i := by
        by_contra hn
        have hx : (descend hV A (w (n+1)) b).band.b ∈ (B (n+1) b).region := right_mem_uIcc
        exact Set.disjoint_left.mp (hsep _ hn) ((Finset.mem_filter.mp hb).2 hx) (hi hx)
      simpa only [he] using hw) (by
      intro i
      change c*(A.width/c) ≤ A.width
      field_simp <;> rfl) (by
      intro r hr
      filter_upwards [(mesh_zero hV).eventually_lt_const hr] with n hn i
      apply (descendant_width_le_mesh A hV hA (w n) i).trans
      simpa [w,digitWord] using hn.le) (by
      intro n j hj i
      obtain ⟨v,he⟩ := digitWord_split d hj
      change (nodeMeasure A hV s (digitWord d n):Measure ℝ).real (descend hV A (digitWord d j) i).region ≤ _
      rw [he]
      exact cylinder_mass A hV H hK le_rfl hA hs.1 hs.2 _ v i (hR j)) (by
      intro n j hj
      obtain ⟨v,he⟩ := digitWord_split d hj
      change (nodeMeasure A hV s (digitWord d n):Measure ℝ) (spanUnion A hV (digitWord d j))ᶜ=0
      rw [he]
      exact nodeMeasure_supported _ _ _ _ _)
  rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
  exact hdim

theorem root_dim_upper {V s : ℝ} {k : Kind} (A : ChartNode V k) (hV : 512 ≤ V)
    (hA : ∀ x,A.speed x=1) (d : ℕ → Digit) (hs : s ∈ Icc (0:ℝ) 1)
    (negative : ∀ m : ℕ, ∃ n ≥ m, logZ V hV s (digitWord d n) ≤ -(m:ℝ)) :
    dimH (rootedCantor A hV d) ≤ ENNReal.ofReal s := by
  classical
  obtain ⟨K,hK,H⟩ := uniform_genuine_loss (V+3)
  choose φ hφ hlog using negative
  have hlim : Tendsto φ atTop atTop := tendsto_atTop.mpr fun m => (eventually_ge_atTop m).mono
    (fun n hn => hn.trans (hφ n))
  let w (m : ℕ) := digitWord d (φ m)
  let B (m : ℕ) (a : Address k (w m)) := (descend hV A (w m) a).region
  let D := Real.exp (s*(24*K+16+|Real.log 4|))
  let Q := compareFactor (V+3) K
  have hsize (n : ℕ) : ∑ a : Address k (w n), (descend hV A (w n) a).width^s ≤ D*Q*Real.exp (-(n:ℝ)) := by
    have hw := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => (width_weights A hV H hK le_rfl hA hs.1 (w n) a).1)
    rw [← Finset.mul_sum] at hw
    have hp := partition_compare A (referenceNode V .i true) H hK hV le_rfl hs.1 hs.2 (w n)
    have he := Real.exp_le_exp.mpr (hlog n)
    unfold logZ referenceZ at he
    rw [Real.exp_log (partition_pos _ _ _ _)] at he
    change _ ≤ D*partition A hV s (w n) at hw
    apply hw.trans
    calc
      _ ≤ D*(Q*partition (referenceNode V .i true) hV s (w n)) := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left he (by dsimp [D,Q,compareFactor]; positivity)
  let S : ℝ≥0 := ⟨s,hs.1⟩
  have hediam (n : ℕ) (a : Address k (w n)) : ediam (B n a)=ENNReal.ofReal (descend hV A (w n) a).width :=
    (nodeSpan (descend hV A (w n) a)).ediam_region
  have hzero := (mesh_zero hV).comp hlim
  have hl : Tendsto (fun n : ℕ => D*Q*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop (R:=ℝ))))
    simpa using (tendsto_const_nhds (x:=D*Q)).mul he
  rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
  apply dim_upper_from_covers (rootedCantor A hV d) S (fun n => Address k (w n)) B (fun n => ENNReal.ofReal (meshWidth V (φ n)))
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hzero)
  · apply Eventually.of_forall
    intro n a
    rw [hediam]
    apply ENNReal.ofReal_le_ofReal
    simpa only [w,digitWord,List.length_map,List.length_range] using descendant_width_le_mesh A hV hA (w n) a
  · intro n
    exact iInter_subset (fun n => spanUnion A hV (digitWord d n)) (φ n)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ => (0:ℝ≥0∞))
      (h:=fun n : ℕ => ENNReal.ofReal (D*Q*Real.exp (-(n:ℝ)))) tendsto_const_nhds
      (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl) (fun _ => bot_le)
    intro n
    have hsum : (∑ a : Address k (w n), ediam (B n a)^(S:ℝ))=
        ENNReal.ofReal (∑ a : Address k (w n), (descend hV A (w n) a).width^s) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Real.rpow_nonneg (descend hV A (w n) a).width_pos.le s)]
      apply Finset.sum_congr rfl
      intro a _
      change ediam (B n a)^s=_
      rw [hediam,ENNReal.ofReal_rpow_of_pos (descend hV A (w n) a).width_pos]
    exact hsum.le.trans (ENNReal.ofReal_le_ofReal (hsize n))


def phasePiece (θ : ℝ) (n m : ℕ) : List Digit :=
  if n%2=0 then List.replicate (2*m) Digit.two else mixedRun θ m

def phasePrefix (θ : ℝ) : ℕ → List Digit
  | 0 => []
  | n+1 => let w := phasePrefix θ n; w++phasePiece θ n ((n+1)*(w.length+1))

def phaseSize (θ : ℝ) (n : ℕ) := (n+1)*((phasePrefix θ n).length+1)
def mixedDigits (θ : ℝ) (k : ℕ) : Digit := ((phasePrefix θ (k+1))[k]?).getD .one

theorem phase_piece_length {θ : ℝ} (hθ : θ ≤ 1) (n m : ℕ) : (phasePiece θ n m).length=2*m := by
  unfold phasePiece; split
  · simp
  · exact mixed_length hθ m

theorem phase_length {θ : ℝ} (hθ : θ ≤ 1) (n : ℕ) : n ≤ (phasePrefix θ n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [phasePrefix,List.length_append,phase_piece_length hθ]
    have he : 0 < (n+1)*((phasePrefix θ n).length+1) := Nat.mul_pos (by omega) (by omega)
    omega

theorem phase_nested (θ : ℝ) {m n : ℕ} (h : m ≤ n) : (phasePrefix θ m).IsPrefix (phasePrefix θ n) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[],List.append_nil _⟩
  | succ n hn ih => exact ih.trans ⟨_,rfl⟩

theorem phase_entry (θ : ℝ) {m n i : ℕ} (hm : i < (phasePrefix θ m).length)
    (hn : i < (phasePrefix θ n).length) : (phasePrefix θ m)[i]?=(phasePrefix θ n)[i]? := by
  rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hn]
  congr 1
  rcases le_total m n with h|h
  · exact (phase_nested θ h).getElem hm
  · exact ((phase_nested θ h).getElem hn).symm

theorem digitWord_initial {θ : ℝ} (hθ : θ ≤ 1) {n m : ℕ} (h : m ≤ (phasePrefix θ n).length) :
    digitWord (mixedDigits θ) m=(phasePrefix θ n).take m := by
  apply List.ext_getElem
  · simp [digitWord,Nat.min_eq_left h]
  · intro i hi hj
    have him : i < m := by simpa [digitWord] using hi
    have hi' : i < (phasePrefix θ n).length := him.trans_le h
    simp only [digitWord,List.getElem_map,List.getElem_range,List.getElem_take,mixedDigits]
    rw [phase_entry θ (m:=i+1) (n:=n) (lt_of_lt_of_le (Nat.lt_succ_self i) (phase_length hθ _))
      hi',List.getElem?_eq_getElem hi']
    rfl

theorem digitWord_endpoint {θ : ℝ} (hθ : θ ≤ 1) (n : ℕ) :
    digitWord (mixedDigits θ) (phasePrefix θ n).length=phasePrefix θ n := by
  rw [digitWord_initial hθ (n:=n) le_rfl,List.take_length]

theorem digitWord_decompose {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    ∃ n r, digitWord (mixedDigits θ) m=phasePrefix θ n++(phasePiece θ n (phaseSize θ n)).take r := by
  let P (n : ℕ) := m ≤ (phasePrefix θ n).length
  have hex : ∃ n, P n := ⟨m,phase_length hθ m⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  cases he : j with
  | zero =>
    have hm : m=0 := by rw [he] at hj; exact Nat.eq_zero_of_le_zero hj
    exact ⟨0,0,by simp [hm,digitWord,phasePrefix]⟩
  | succ n =>
    have hn : n < Nat.find hex := by change n < j; omega
    have hh : ¬P n := Nat.find_min hex hn
    have hm : (phasePrefix θ n).length ≤ m := by dsimp [P] at hh; omega
    rw [he] at hj
    refine ⟨n,m-(phasePrefix θ n).length,?_⟩
    rw [digitWord_initial hθ (n:=n+1) hj,phasePrefix,List.take_append,List.take_of_length_le hm]
    rfl

theorem phase_endpoint_estimate {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (n m : ℕ) :
    |A (phasePiece θ n m)-2*m*(if n%2=0 then b else mixture θ g a)| ≤ 3*C+2*|a-g| := by
  by_cases hn : n%2=0
  · simp only [phasePiece,if_pos hn]
    have hh := h.silver (2*m)
    push_cast at hh
    linarith [h.bound,abs_nonneg (a-g)]
  · simp only [phasePiece,if_neg hn]
    exact mixed_estimate h hθ m

theorem endpoint_drift {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |A (phasePrefix θ (n+1))-A (phasePrefix θ n)-
        2*(phaseSize θ n:ℝ)*(if n%2=0 then b else mixture θ g a)| ≤ 4*C+2*|a-g| := by
  have h0 := abs_le.mp (h.join (phasePrefix θ n) (phasePiece θ n (phaseSize θ n)))
  have h1 := abs_le.mp (phase_endpoint_estimate h hθ n (phaseSize θ n))
  change |A (phasePrefix θ n++phasePiece θ n (phaseSize θ n))-_ - _| ≤ _
  exact abs_le.mpr ⟨by linarith [h0.1,h1.1],by linarith [h0.2,h1.2]⟩

theorem positive_prefixes {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 < b) (hmix : 0 < mixture θ g a) :
    ∃ D : ℝ, ∀ m, D ≤ A (digitWord (mixedDigits θ) m) := by
  obtain ⟨B,hB,hL⟩ := word_linear h
  let E := 4*C+2*|a-g|
  let δ := min b (mixture θ g a)
  have hδ : 0<δ := lt_min hb hmix
  obtain ⟨T,hT⟩ := exists_nat_gt (E/δ)
  have hT' := (div_lt_iff₀ hδ).mp hT
  have hgrow (n : ℕ) (hn : T ≤ n) : A (phasePrefix θ n) ≤ A (phasePrefix θ (n+1)) := by
    have h1 := (abs_le.mp (endpoint_drift h hθ n)).1
    have hn1 : T ≤ phaseSize θ n := by
      unfold phaseSize
      have := Nat.mul_le_mul_left (n+1) (show 1 ≤ (phasePrefix θ n).length+1 by omega)
      omega
    have hn' : (T:ℝ) ≤ phaseSize θ n := by exact_mod_cast hn1
    have hd : δ ≤ (if n%2=0 then b else mixture θ g a) := by
      split
      · exact min_le_left _ _
      · exact min_le_right _ _
    change -(E) ≤ _ at h1
    nlinarith only [h1,hT',mul_le_mul_of_nonneg_right hn' hδ.le,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (phaseSize θ n)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (phaseSize θ n)) hδ.le]
  let F := ∑ j ∈ Finset.range (T+1), |A (phasePrefix θ j)|
  have hF (n : ℕ) (hn : n ≤ T) : -F ≤ A (phasePrefix θ n) := by
    have hh : |A (phasePrefix θ n)| ≤ F := Finset.single_le_sum (f:=fun j => |A (phasePrefix θ j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    linarith [(abs_le.mp hh).1]
  have hprefix (n : ℕ) : -F ≤ A (phasePrefix θ n) := by
    rcases le_total n T with hn|hn
    · exact hF n hn
    · induction n, hn using Nat.le_induction with
      | base => exact hF T le_rfl
      | succ n hn ih => exact ih.trans (hgrow _ hn)
  refine ⟨-F-(3*B+3*C+2*|a-g|)-C,?_⟩
  intro m
  obtain ⟨n,r,he⟩ := digitWord_decompose hθ.2 m
  rw [he]
  have hjoin := (abs_le.mp (h.join (phasePrefix θ n) ((phasePiece θ n (phaseSize θ n)).take r))).1
  have hpartial : -(3*B+3*C+2*|a-g|) ≤ A ((phasePiece θ n (phaseSize θ n)).take r) := by
    unfold phasePiece
    split
    · rw [List.take_replicate]
      have hh := (abs_le.mp (h.silver (min r (2*phaseSize θ n)))).1
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (min r (2*phaseSize θ n))) hb.le,h.bound,abs_nonneg (a-g)]
    · exact positive_mixed_prefix h hθ ha hmix.le hB hL _ _
  linarith [hprefix n]

theorem negative_prefixes {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hneg : b<0 ∨ mixture θ g a<0) (m : ℕ) :
    ∃ n ≥ m, A (digitWord (mixedDigits θ) n) ≤ -(m:ℝ) := by
  obtain ⟨B,hB,hL⟩ := word_linear h
  let E := 4*C+2*|a-g|
  have find_phase {p : ℝ} (hp : p<0)
      (hf : ∀ T : ℕ, ∃ j ≥ T, (if j%2=0 then b else mixture θ g a)=p) :
      ∃ n ≥ m, A (digitWord (mixedDigits θ) n) ≤ -(m:ℝ) := by
    obtain ⟨T,hT⟩ := exists_nat_gt ((B+E+m+1)/(-2*p))
    obtain ⟨j,hj,hpar⟩ := hf (T+m)
    have hT' := (div_lt_iff₀ (by linarith : 0 < -2*p)).mp hT
    have hj' : (T:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show T ≤ j+1 by omega)
    let u := phasePrefix θ j
    have hfac : B+2*((j:ℝ)+1)*p ≤ -(E+m+1) := by
      nlinarith only [hT',mul_le_mul_of_nonpos_right hj' hp.le]
    have he : 0 ≤ E := by dsimp [E]; linarith [h.bound,abs_nonneg (a-g)]
    have hlen := Nat.cast_nonneg (α:=ℝ) u.length
    have h1 := (abs_le.mp (endpoint_drift h hθ j)).2
    rw [hpar] at h1
    have hm : (phaseSize θ j:ℝ)=((j:ℝ)+1)*((u.length:ℝ)+1) := by simp [phaseSize,u]
    rw [hm] at h1
    have h2 := (abs_le.mp (hL u)).2
    refine ⟨(phasePrefix θ (j+1)).length,le_trans (by omega : m ≤ j+1) (phase_length hθ.2 _),?_⟩
    rw [digitWord_endpoint hθ.2]
    change _-A u-_ ≤ E at h1
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_right hfac (show 0 ≤ (u.length:ℝ)+1 by positivity),
      mul_nonneg (show 0 ≤ E+m+1 by positivity) hlen]
  rcases hneg with hb|hm
  · apply find_phase hb
    intro T
    refine ⟨2*T,by omega,?_⟩
    simp
  · apply find_phase hm
    intro T
    refine ⟨2*T+1,by omega,?_⟩
    simp [show (2*T+1)%2≠0 by omega]


theorem padded_lower {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0<b) (hm : 0 < mixture θ g a) :
    ∃ R : ℝ, ∀ n, R ≤ A (digitWord (leadingTwo (mixedDigits θ)) n) := by
  obtain ⟨D,hD⟩ := positive_prefixes h hθ ha hb hm
  refine ⟨min (A []) (A [.two]+D-C),?_⟩
  intro n
  cases n with
  | zero => exact min_le_left _ _
  | succ n =>
    rw [leading_prefix]
    let w := digitWord (mixedDigits θ) n
    have hh := (abs_le.mp (h.join [Digit.two] w)).1
    change -C ≤ A (Digit.two::w)-A [Digit.two]-A w at hh
    apply (min_le_right _ _).trans
    linarith [show D ≤ A w from hD n]

theorem padded_negative {A : List Digit → ℝ} {C g b a θ : ℝ} (h : WordEstimate A C g b a)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hn : b<0 ∨ mixture θ g a<0) (m : ℕ) :
    ∃ n ≥ m, A (digitWord (leadingTwo (mixedDigits θ)) n) ≤ -(m:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (C+A [Digit.two])
  obtain ⟨n,hn,hz⟩ := negative_prefixes h hθ hn (m+M)
  refine ⟨n+1,by omega,?_⟩
  rw [leading_prefix]
  let w := digitWord (mixedDigits θ) n
  have hh := (abs_le.mp (h.join [Digit.two] w)).2
  change A (Digit.two::w)-A [Digit.two]-A w ≤ C at hh
  change A w ≤ -((m+M:ℕ):ℝ) at hz
  push_cast at hz
  linarith

theorem real_dimension_squeeze (D : ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, t<s → D ≤ ENNReal.ofReal s)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, s<t → ENNReal.ofReal s ≤ D) : D.toReal=t := by
  have hone := hu 1 ⟨by norm_num,le_rfl⟩ ht.2
  have hfin : D≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hone
  have h1 : D.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hone
  apply le_antisymm
  · by_contra! hn
    let s := (D.toReal+t)/2
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨by dsimp [s]; linarith [ENNReal.toReal_nonneg (a:=D),ht.1],
      by dsimp [s]; linarith [ht.2]⟩
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu s hs (by dsimp [s]; linarith))
    rw [ENNReal.toReal_ofReal hs.1] at hh
    dsimp [s] at hh
    linarith
  · by_contra! hn
    let s := (D.toReal+t)/2
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨by dsimp [s]; linarith [ENNReal.toReal_nonneg (a:=D),ht.1],
      by dsimp [s]; linarith [ht.2]⟩
    have hh := ENNReal.toReal_mono hfin (hl s hs (by dsimp [s]; linarith))
    rw [ENNReal.toReal_ofReal hs.1] at hh
    dsimp [s] at hh
    linarith

theorem mixed_cantor_dimension {V θ : ℝ} (hV : LargeCoupling V) (hθ : θ ∈ Icc (0:ℝ) 1)
    (h512 : 512 ≤ V) :
    (dimH (digitCantor V h512 (mixedDigits θ))).toReal=min (silverRoot V) (mixedRoot θ V) := by
  let d := mixedDigits θ
  have hS := silver_root_spec h512
  have hM := mixed_root_spec h512 hθ
  let t := min (silverRoot V) (mixedRoot θ V)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨lt_min hS.1.1 hM.1.1,(min_le_left _ _).trans_lt hS.1.2⟩
  have signs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    locally_root_sign (stationary_slopes h512 le_rfl [Digit.two] (by simp)) (by norm_num)
      (Ioo_subset_Icc_self hS.1) hs hS.2
  have signm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    locally_root_sign (mixed_slopes hθ h512 le_rfl) (by norm_num) (Ioo_subset_Icc_self hM.1) hs hM.2
  rw [cantor_forest]
  apply real_dimension_squeeze _ ht
  · intro s hs h
    have hn : pressure [Digit.two] V s<0 ∨ mixedPressure θ V s<0 := by
      rcases lt_or_ge (silverRoot V) s with h1|h1
      · exact Or.inl ((signs s hs).2.mpr h1)
      · apply Or.inr
        apply (signm s hs).2.mpr
        rcases lt_or_ge (mixedRoot θ V) s with h2|h2
        · exact h2
        · exact (not_lt_of_ge (le_min h1 h2) h).elim
    obtain ⟨C,hC⟩ := stationary_word_estimate h512 hs
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    exact root_dim_upper _ h512 (base_speed V h512 i) (leadingTwo d) hs (padded_negative hC hθ hn)
  · intro s hs h
    have h' := lt_min_iff.mp h
    have hp := (signs s hs).1.mpr h'.1
    have hm := (signm s hs).1.mpr h'.2
    have hx := (stationary_slopes h512 le_rfl [Digit.one,.two] (by simp) s hs (silverRoot V)
      (Ioo_subset_Icc_self hS.1) h'.1.le).1
    have halt : 0 ≤ pressure [Digit.one,.two] V s := by
      have ha := (strong_pressure hV).2.2
      unfold alternateAt at ha
      linarith
    obtain ⟨C,hC⟩ := stationary_word_estimate h512 hs
    apply (root_dim_lower _ h512 (base_speed V h512 true) (leadingTwo d) hs
      (padded_lower hC hθ halt hp hm)).trans
    exact dimH_mono (subset_iUnion (fun i : Bool => rootedCantor ((BandLayer.base V h512).node i) h512 (leadingTwo d)) true)


theorem joint_derivative {f t : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (ht : AbsolutelyContinuousOnInterval t a b)
    (hne : t a ≠ t b) :
    ∃ v ∈ uIcc a b, DifferentiableAt ℝ f v ∧ DifferentiableAt ℝ t v ∧ deriv t v ≠ 0 := by
  by_contra hn
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc a b → HasDerivAt t 0 x := by
    filter_upwards [hf.ae_differentiableAt, ht.ae_differentiableAt] with x hx hy hmem
    have he : deriv t x = 0 := by
      by_contra hd
      exact hn ⟨x,hmem,hx hmem,hy hmem,hd⟩
    simpa only [he] using (hy hmem).hasDerivAt
  obtain ⟨C, hC⟩ := ht.const_of_ae_hasDerivAt_zero hz
  exact hne ((hC a (by simp)).trans (hC b (by simp)).symm)

theorem crossing_minorant {f m t : ℝ → ℝ} {v K d : ℝ}
    (hf : DifferentiableAt ℝ f v) (ht : HasDerivAt t d v) (hd : d ≠ 0)
    (he : m v = f v) (hm : ∀ᶠ y in 𝓝 v, m y ≤ f y)
    (hb : ∀ᶠ y in 𝓝 v, t y-t v ≤ K*(f y-m y)) : ¬DifferentiableAt ℝ m v := by
  intro h
  have hdiff := hf.hasDerivAt.sub h.hasDerivAt
  have h1 : IsLocalMin (fun y => f y-m y) v := by
    filter_upwards [hm] with y hy
    change f v-m v ≤ f y-m y
    rw [he,sub_self]
    exact sub_nonneg.mpr hy
  have hz := h1.hasDerivAt_eq_zero hdiff
  have h2 : IsLocalMin (fun y => K*(f y-m y)-(t y-t v)) v := by
    filter_upwards [hb] with y hy
    change K*(f v-m v)-(t v-t v) ≤ K*(f y-m y)-(t y-t v)
    rw [he,sub_self,sub_self,mul_zero,sub_zero]
    linarith
  have hc := h2.hasDerivAt_eq_zero ((hdiff.const_mul K).sub (ht.sub_const (t v)))
  exact hd (by rw [hz] at hc; linarith)

theorem pressure_minorant {P : ℝ → ℝ} {r s t θ D δ K : ℝ}
    (hr : P r = 0) (hs : P s = (θ-t)*D) (hmono : s ≤ r → P r ≤ P s)
    (hδ : 0 < δ) (hD : δ ≤ D) (hK : 0 ≤ K)
    (hLip : |P s-P r| ≤ K*|s-r|) :
    t-θ ≤ (K/δ)*(s-min s r) := by
  have hDp : 0 < D := lt_of_lt_of_le hδ hD
  by_cases hsr : s ≤ r
  · rw [min_eq_left hsr, sub_self, mul_zero]
    have hh := hmono hsr
    rw [hr,hs] at hh
    nlinarith
  · have hrs : r ≤ s := le_of_not_ge hsr
    rw [min_eq_right hrs]
    by_cases hθ : t ≤ θ
    · exact le_trans (by linarith) (mul_nonneg (div_nonneg hK hδ.le) (sub_nonneg.mpr hrs))
    · rw [hr,sub_zero,hs,abs_mul,abs_of_pos hDp, abs_of_nonpos (by linarith : θ-t ≤ 0),
        abs_of_nonneg (sub_nonneg.mpr hrs)] at hLip
      have ht := mul_le_mul_of_nonneg_left hD (show 0 ≤ t-θ by linarith)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).mpr
      nlinarith


def largeThreshold : ℝ := max 100000000 (Real.exp 10000)

theorem above_large {x : ℝ} (h : largeThreshold ≤ x) : LargeCoupling x := by
  have h1 := (le_max_left (100000000:ℝ) (Real.exp 10000)).trans h
  have h2 := Real.log_le_log (Real.exp_pos 10000) ((le_max_right _ _).trans h)
  rw [Real.log_exp] at h2
  exact ⟨h1,h2⟩

theorem mixing_balance {V : ℝ} (hV : LargeCoupling V) :
    mixingAt V*(alternateAt V-goldAt V)= -goldAt V := by
  have h := strong_pressure hV
  exact div_mul_cancel₀ _ (by linarith [h.2.1,h.2.2] : alternateAt V-goldAt V≠0)

theorem mixed_silver_value {V : ℝ} (hV : LargeCoupling V) (θ : ℝ) :
    mixedPressure θ V (silverRoot V)=(θ-mixingAt V)*(alternateAt V-goldAt V) := by
  change (1-θ)*goldAt V+θ*alternateAt V=_
  nlinarith only [mixing_balance hV]

theorem mixing_lipschitz {a b : ℝ} (ha : largeThreshold ≤ a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K mixingAt (Icc a b) := by
  have h512 : 512 ≤ a := by linarith [(above_large ha).1]
  obtain ⟨K,_,hG,hA⟩ := pressure_curves_lipschitz h512 hab
  refine ⟨120*K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro V hV W hW
  have hv := above_large (ha.trans hV.1)
  have hw := above_large (ha.trans hW.1)
  let u := alternateAt V-goldAt V
  let v := alternateAt W-goldAt W
  have hpos : 1/40 ≤ u := by dsimp [u]; linarith [(strong_pressure hv).2.1,(strong_pressure hv).2.2]
  have hg := hG.dist_le_mul V hV W hW
  have ha' := hA.dist_le_mul V hV W hW
  rw [Real.dist_eq,Real.dist_eq] at hg ha'
  have hD : |v-u| ≤ 2*(K:ℝ)*|V-W| := by
    have hh := abs_sub ((alternateAt W)-(alternateAt V)) ((goldAt W)-(goldAt V))
    change |(alternateAt W-goldAt W)-(alternateAt V-goldAt V)| ≤ _
    rw [show (alternateAt W-goldAt W)-(alternateAt V-goldAt V)=
      (alternateAt W-alternateAt V)-(goldAt W-goldAt V) by ring]
    rw [abs_sub_comm (alternateAt W) (alternateAt V),abs_sub_comm (goldAt W) (goldAt V)] at hh
    nlinarith only [hh,hg,ha']
  have hT : |mixingAt W| ≤ 1 := by rw [abs_of_pos (mixing_range hw).1]; exact (mixing_range hw).2.1.le
  have ident : u*(mixingAt V-mixingAt W)= -(goldAt V-goldAt W)+mixingAt W*(v-u) := by
    have h1 := mixing_balance hv
    have h2 := mixing_balance hw
    change mixingAt V*u= -goldAt V at h1
    change mixingAt W*v= -goldAt W at h2
    nlinarith only [h1,h2]
  have hh := abs_add_le (-(goldAt V-goldAt W)) (mixingAt W*(v-u))
  rw [← ident,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u),abs_neg,abs_mul] at hh
  have h1 := mul_le_mul_of_nonneg_right hpos (abs_nonneg (mixingAt V-mixingAt W))
  have h2 := mul_le_mul_of_nonneg_right hT (abs_nonneg (v-u))
  change |mixingAt V-mixingAt W| ≤ ((120:ℝ)*(K:ℝ))*|V-W|
  nlinarith only [hh,h1,h2,hD,hg]

theorem mixing_interval : ∃ a b : ℝ, largeThreshold<a ∧ a ≤ b ∧ mixingAt a ≠ mixingAt b := by
  let a := largeThreshold+1
  have ha : largeThreshold<a := by dsimp [a]; linarith
  have h0 := (mixing_range (above_large ha.le)).1
  let T := 480/mixingAt a+1
  let b := max (a+1) (Real.exp T)
  have hab : a ≤ b := (show a ≤ a+1 by linarith).trans (le_max_left _ _)
  have hv := above_large (ha.le.trans hab)
  have hlog := Real.log_le_log (Real.exp_pos T) (show Real.exp T ≤ b from le_max_right _ _)
  rw [Real.log_exp] at hlog
  have hT : 480 < mixingAt a*Real.log b := by
    have hh := mul_le_mul_of_nonneg_left hlog h0.le
    have he : mixingAt a*T=480+mixingAt a := by dsimp [T]; field_simp <;> ring
    linarith
  have hh : mixingAt b < mixingAt a := (mixing_range hv).2.2.trans_lt
    ((div_lt_iff₀ (by linarith [hv.2] : 0<Real.log b)).mpr hT)
  exact ⟨a,b,ha,hab,hh.ne'⟩

theorem pressure_corner :
    ∃ (v θ : ℝ), 0<v ∧ θ ∈ Icc (0:ℝ) 1 ∧ (∀ᶠ y in 𝓝 v, LargeCoupling y) ∧
      ¬DifferentiableAt ℝ (fun y => min (silverRoot y) (mixedRoot θ y)) v := by
  obtain ⟨a,b,ha,hab,hθab⟩ := mixing_interval
  have h512a : 512 ≤ a := by linarith [(above_large ha.le).1]
  obtain ⟨C,hC,_,_⟩ := pressure_curves_lipschitz h512a hab
  obtain ⟨D,hD⟩ := mixing_lipschitz ha.le hab
  rw [← uIcc_of_le hab] at hC hD
  obtain ⟨v,hv,hf,ht,hd⟩ := joint_derivative hC.absolutelyContinuousOnInterval hD.absolutelyContinuousOnInterval hθab
  rw [uIcc_of_le hab] at hv
  have hlg := above_large (ha.le.trans hv.1)
  let θ := mixingAt v
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨(mixing_range hlg).1.le,(mixing_range hlg).2.1.le⟩
  have neigh : ∀ᶠ y in 𝓝 v, y ∈ Ioo largeThreshold (b+1) := Ioo_mem_nhds (ha.trans_le hv.1) (by linarith [hv.2])
  let U := Real.log (4*(b+1)+100)
  have hU : 0 ≤ U := Real.log_nonneg (by linarith)
  have he : mixedRoot θ v=silverRoot v := by
    have hz := mixed_root_spec (by linarith [hlg.1] : 512 ≤ v) hθ
    have hS := silver_root_spec (by linarith [hlg.1] : 512 ≤ v)
    have hm : mixedPressure θ v (silverRoot v)=0 := by rw [mixed_silver_value hlg]; dsimp [θ]; ring
    have hh := root_gap (mixed_slopes hθ (by linarith [hlg.1] : 512 ≤ v) le_rfl) (by norm_num)
      (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hS.1) hz.2
    rw [hm,abs_zero,one_mul] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  refine ⟨v,θ,by linarith [hlg.1],hθ,neigh.mono (fun y hy => above_large hy.1.le),?_⟩
  apply crossing_minorant (t:=mixingAt) (K:=U/(1/40)) hf ht.hasDerivAt hd
  · simp [he]
  · exact Eventually.of_forall (fun _ => min_le_left _ _)
  · filter_upwards [neigh] with y hy
    have hL := above_large hy.1.le
    have hV : 512 ≤ y := by linarith [hL.1]
    have hS := silver_root_spec hV
    have hM := mixed_root_spec hV hθ
    have hsl := mixed_slopes hθ hV hy.2.le
    have hgap : 1/40 ≤ alternateAt y-goldAt y := by linarith [(strong_pressure hL).2.1,(strong_pressure hL).2.2]
    have horder (h : silverRoot y ≤ mixedRoot θ y) :
        mixedPressure θ y (mixedRoot θ y) ≤ mixedPressure θ y (silverRoot y) := by
      have h' := (hsl _ (Ioo_subset_Icc_self hS.1) _ (Ioo_subset_Icc_self hM.1) h).1
      linarith
    have hlip := (hsl.lipschitz (by norm_num) hU).dist_le_mul _ (Ioo_subset_Icc_self hS.1) _ (Ioo_subset_Icc_self hM.1)
    change |mixedPressure θ y (silverRoot y)-mixedPressure θ y (mixedRoot θ y)| ≤ U*|silverRoot y-mixedRoot θ y| at hlip
    exact pressure_minorant (P:=mixedPressure θ y) (t:=mixingAt y) (θ:=θ) (D:=alternateAt y-goldAt y)
      hM.2 (mixed_silver_value hL θ) horder (by norm_num) hgap hU hlip


structure Approximants where
  oldP : ℕ
  oldQ : ℕ
  p : ℕ
  q : ℕ

def Approximants.step (f : Approximants) (a : ℕ) : Approximants :=
  ⟨f.p,f.q,a*f.p+f.oldP,a*f.q+f.oldQ⟩

def approximants (a : ℕ → ℕ) : ℕ → Approximants
  | 0 => ⟨0,1,1,2⟩
  | n+1 => (approximants a n).step (a n)

def Approximants.val (f : Approximants) : ℝ := (f.p:ℝ)/f.q
def Approximants.oldVal (f : Approximants) : ℝ := (f.oldP:ℝ)/f.oldQ
def Approximants.det (f : Approximants) : ℤ := (f.p:ℤ)*f.oldQ-(f.q:ℤ)*f.oldP
def Approximants.interval (f : Approximants) : Set ℝ := uIcc f.oldVal f.val

theorem Approximants.step_det (f : Approximants) (a : ℕ) : (f.step a).det= -f.det := by
  simp [step,det]
  ring

theorem approximant_det (a : ℕ → ℕ) (n : ℕ) : |(approximants a n).det|=1 := by
  induction n with
  | zero => norm_num [approximants,Approximants.det]
  | succ n ih => simpa [approximants,Approximants.step_det] using ih

theorem denominator_growth {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k ∧ a k ≤ 2) (n : ℕ) :
    0 < (approximants a n).oldQ ∧ (approximants a n).oldQ ≤ (approximants a n).q ∧
      n+2 ≤ (approximants a n).q := by
  induction n with
  | zero => norm_num [approximants]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ha n
    change 0 < (approximants a n).q ∧ (approximants a n).q ≤ a n*(approximants a n).q+(approximants a n).oldQ ∧
      _ ≤ a n*(approximants a n).q+(approximants a n).oldQ
    have hh := Nat.mul_le_mul_right (approximants a n).q hl
    omega

theorem Approximants.step_between (f : Approximants) {a : ℕ} (ha : 0 < a)
    (hq : 0 < f.q) (hQ : 0 < f.oldQ) : (f.step a).val ∈ f.interval := by
  have hqr : 0 < (f.q:ℝ) := by exact_mod_cast hq
  have hQr : 0 < (f.oldQ:ℝ) := by exact_mod_cast hQ
  have har : 0 < (a:ℝ) := by exact_mod_cast ha
  have hv : f.val*(f.q:ℝ)=f.p := div_mul_cancel₀ _ hqr.ne'
  have hV : f.oldVal*(f.oldQ:ℝ)=f.oldP := div_mul_cancel₀ _ hQr.ne'
  have h1 := mul_le_mul_of_nonneg_right (min_le_left f.oldVal f.val) hQr.le
  have h2 := mul_le_mul_of_nonneg_right (min_le_right f.oldVal f.val) (mul_pos har hqr).le
  have h3 := mul_le_mul_of_nonneg_right (le_max_left f.oldVal f.val) hQr.le
  have h4 := mul_le_mul_of_nonneg_right (le_max_right f.oldVal f.val) (mul_pos har hqr).le
  have hden : 0 < (a:ℝ)*f.q+f.oldQ := by positivity
  change min f.oldVal f.val ≤ ((a*f.p+f.oldP:ℕ):ℝ)/((a*f.q+f.oldQ:ℕ):ℝ) ∧
    ((a*f.p+f.oldP:ℕ):ℝ)/((a*f.q+f.oldQ:ℕ):ℝ) ≤ max f.oldVal f.val
  push_cast
  rw [le_div_iff₀ hden,div_le_iff₀ hden]
  constructor <;> nlinarith only [h1,h2,h3,h4,hV,congrArg (fun x : ℝ => (a:ℝ)*x) hv]

theorem approx_intersection {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k ∧ a k ≤ 2) :
    ∃ α : ℝ, ∀ n, α ∈ (approximants a n).interval := by
  have hstep (n : ℕ) : (approximants a (n+1)).interval ⊆ (approximants a n).interval := by
    obtain ⟨h0,h1,h2⟩ := denominator_growth ha n
    apply Set.uIcc_subset_uIcc
    · exact Set.right_mem_uIcc
    · exact (approximants a n).step_between (ha n).1 (by omega) h0
  obtain ⟨α,hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (approximants a n).interval) hstep
    (fun n => ⟨_,Set.left_mem_uIcc⟩) isCompact_uIcc (fun _ => isClosed_Icc)
  exact ⟨α,Set.mem_iInter.mp hα⟩

theorem Approximants.gap (f : Approximants) (hd : |f.det|=1) (hq : 0 < f.q)
    (hQ : 0 < f.oldQ) : |f.val-f.oldVal|=1/((f.q:ℝ)*f.oldQ) := by
  have hqr : 0 < (f.q:ℝ) := by exact_mod_cast hq
  have hQr : 0 < (f.oldQ:ℝ) := by exact_mod_cast hQ
  have h : |(f.p:ℝ)*f.oldQ-(f.q:ℝ)*f.oldP|=1 := by
    unfold Approximants.det at hd
    exact_mod_cast hd
  unfold val oldVal
  rw [div_sub_div _ _ hqr.ne' hQr.ne',abs_div,abs_of_pos (mul_pos hqr hQr)]
  rw [h]

theorem abs_sub_left_interval {x a b : ℝ} (hx : x ∈ uIcc a b) : |x-a| ≤ |b-a| := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hx.2]
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hx.1]

theorem approx_error {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k ∧ a k ≤ 2) {α : ℝ}
    (hα : ∀ n, α ∈ (approximants a n).interval) (n : ℕ) :
    |α-(approximants a n).val| ≤ 1/(approximants a n).q^2 := by
  let f := approximants a (n+1)
  obtain ⟨h0,h1,_⟩ := denominator_growth ha (n+1)
  have h : |α-f.oldVal| ≤ |f.val-f.oldVal| := abs_sub_left_interval (hα (n+1))
  rw [f.gap (approximant_det a _) (by change 0 < (approximants a (n+1)).q; omega) h0] at h
  change |α-f.oldVal| ≤ 1/(f.oldQ:ℝ)^2
  apply h.trans
  apply one_div_le_one_div_of_le (by positivity)
  have hh : (f.oldQ:ℝ) ≤ f.q := by exact_mod_cast h1
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) f.oldQ)]

theorem comparable_approximant {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k ∧ a k ≤ 2) (m : ℕ) (hm : 0 < m) :
    ∃ n, 2*m ≤ (approximants a n).q ∧ (approximants a n).q ≤ 6*m := by
  let P := fun n => 2*m ≤ (approximants a n).q
  have hex : ∃ n, P n := ⟨2*m,by have h := (denominator_growth ha (2*m)).2.2; dsimp [P]; omega⟩
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  use n,hn
  cases he : n with
  | zero => simp [approximants]; omega
  | succ k =>
    have hkn : k < Nat.find hex := by change k < n; omega
    have hk : ¬P k := Nat.find_min hex hkn
    dsimp [P] at hk
    have hq := (denominator_growth ha k).2.1
    have hstep := Nat.mul_le_mul_right (approximants a k).q (ha k).2
    change a k*(approximants a k).q+(approximants a k).oldQ ≤ _
    omega

theorem distinct_cross {f : Approximants} (hd : |f.det|=1) {m : ℕ} (hm : 0 < m)
    (hQ : m < f.q) (j : ℤ) : (m:ℤ)*f.p-j*f.q ≠ 0 := by
  intro he
  have H : (f.q:ℤ) ∣ (m:ℤ)*f.det := by
    refine ⟨j*f.oldQ-(m:ℤ)*f.oldP,?_⟩
    unfold Approximants.det
    linear_combination (f.oldQ:ℤ)*he
  have hpm : f.det=1 ∨ f.det= -1 := by
    by_cases hv : 0 ≤ f.det
    · exact Or.inl ((abs_of_nonneg hv).symm.trans hd)
    · rw [abs_of_neg (lt_of_not_ge hv)] at hd
      exact Or.inr (by omega)
  have hdiv : (f.q:ℤ) ∣ (m:ℤ) := by rcases hpm with h|h <;> simpa [h] using H
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have := Int.le_of_dvd hm' hdiv
  omega

theorem bad_from_pair {α : ℝ} (f : Approximants) {m : ℕ} (hm : 0 < m)
    (hl : 2*m ≤ f.q) (hh : f.q ≤ 6*m) (hdet : |f.det|=1)
    (he : |α-f.val| ≤ 1/(f.q:ℝ)^2) (p : ℤ) :
    (1/12:ℝ) ≤ (m:ℝ)* |(m:ℝ)*α-(p:ℝ)| := by
  have hQ : 0 < (f.q:ℝ) := by exact_mod_cast (show 0 < f.q by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have h1 := distinct_cross hdet hm (show m < f.q by omega) p
  have hi : 1 ≤ |(m:ℤ)*f.p-p*f.q| := by
    have := abs_pos.mpr h1
    omega
  have hl0 : (1:ℝ) ≤ |(m:ℝ)*f.p-(p:ℝ)*f.q| := by exact_mod_cast hi
  have hval : f.val*(f.q:ℝ)=f.p := div_mul_cancel₀ _ hQ.ne'
  have hqr : 2*(m:ℝ) ≤ f.q := by exact_mod_cast hl
  have hr : (f.q:ℝ) ≤ 6*m := by exact_mod_cast hh
  have hzero : ((1:ℝ)/(f.q:ℝ)^2)*(f.q:ℝ)=1/(f.q:ℝ) := by field_simp
  have hqerr : |(f.q:ℝ)*α-f.p| ≤ 1/(f.q:ℝ) := by
    calc
      |(f.q:ℝ)*α-f.p| = |(α-f.val)*(f.q:ℝ)| := by congr 1; nlinarith only [hval]
      _ = |α-f.val| *(f.q:ℝ) := by rw [abs_mul,abs_of_pos hQ]
      _ ≤ _ := (mul_le_mul_of_nonneg_right he hQ.le).trans_eq hzero
  have hmratio : (m:ℝ)*(1/(f.q:ℝ)) ≤ 1/2 := by
    rw [mul_one_div,div_le_iff₀ hQ]; linarith
  have htri := abs_sub_le ((f.q:ℝ)*((m:ℝ)*α-p)) 0 ((m:ℝ)*((f.q:ℝ)*α-f.p))
  have heq : (f.q:ℝ)*((m:ℝ)*α-p)-(m:ℝ)*((f.q:ℝ)*α-f.p)=(m:ℝ)*f.p-p*f.q := by ring
  rw [heq,sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_pos hQ,abs_of_pos hm0] at htri
  have hlarge := mul_le_mul_of_nonneg_right hr (abs_nonneg ((m:ℝ)*α-(p:ℝ)))
  linarith [mul_le_mul_of_nonneg_left hqerr hm0.le]

theorem irrational_of_bad {α c : ℝ} (hc : 0 < c)
    (h : ∀ (p : ℤ) (q : ℕ), 0 < q → c ≤ (q:ℝ)* |(q:ℝ)*α-(p:ℝ)|) : Irrational α := by
  rintro ⟨r,hr⟩
  have hh := h r.num r.den r.pos
  have ha : (r.den:ℝ)*α=(r.num:ℝ) := by
    rw [← hr,Rat.cast_def]
    field_simp
  rw [ha,sub_self,abs_zero,mul_zero] at hh
  linarith

theorem frequency_from_digits {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k ∧ a k ≤ 2) :
    ∃ α ∈ Ioo (0:ℝ) 1, Irrational α ∧
      (∀ (j : ℤ) (m : ℕ), 0 < m → (1/12:ℝ) ≤ (m:ℝ)* |(m:ℝ)*α-j|) ∧
      ∀ n, |α-(approximants a n).val| ≤ 1/(approximants a n).q^2 := by
  obtain ⟨α,hα⟩ := approx_intersection ha
  have hb (j : ℤ) (m : ℕ) (hm : 0 < m) : (1/12:ℝ) ≤ (m:ℝ)* |(m:ℝ)*α-j| := by
    obtain ⟨n,hl,hu⟩ := comparable_approximant ha m hm
    exact bad_from_pair _ hm hl hu (approximant_det a n) (approx_error ha hα n) j
  have hirr := irrational_of_bad (by norm_num : 0 < (1/12:ℝ)) hb
  have h0 := hα 0
  norm_num [approximants,Approximants.interval,Approximants.val,Approximants.oldVal,uIcc] at h0
  exact ⟨α,⟨lt_of_le_of_ne h0.1 (hirr.ne_zero).symm,by linarith [h0.2]⟩,
    hirr,hb,approx_error ha hα⟩


def floorAt (p : ℤ) (q n : ℕ) : ℤ := ⌊(n:ℝ)*(p:ℝ)/(q:ℝ)⌋
def naturalLetter (p : ℤ) (q n : ℕ) := floorAt p q (n+1)-floorAt p q n
def lowerWord (p : ℤ) (q : ℕ) : List ℤ := (List.range q).map (naturalLetter p q)

theorem farey_left {p r : ℤ} {q s n : ℕ} (hq : 0<q) (hs : 0<s)
    (hdet : (q:ℤ)*r-p*s=1) (hn : n ≤ q) :
    floorAt (p+r) (q+s) n=floorAt p q n := by
  have hQ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hS : 0 < (s:ℝ) := by exact_mod_cast hs
  have hQS : 0 < (q:ℝ)+s := by positivity
  have hd : (q:ℝ)*r-(p:ℝ)*s=1 := by exact_mod_cast hdet
  let d := (n:ℝ)/((q:ℝ)*((q:ℝ)+s))
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdl : d < 1/(q:ℝ) := by
    dsimp [d]
    rw [div_lt_div_iff₀ (mul_pos hQ hQS) hQ]
    have hnr : (n:ℝ) ≤ q := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hnr hQ.le,mul_pos hQ hS]
  have hh := grid_floor hq ((n:ℤ)*p) hd0 hdl
  unfold floorAt
  push_cast at hh ⊢
  rw [← hh]
  congr 1
  dsimp [d]
  field_simp
  linear_combination (n:ℝ)*hd

theorem farey_right {p r : ℤ} {q s n : ℕ} (hq : 0<q) (hs : 0<s)
    (hdet : (q:ℤ)*r-p*s=1) (hn : n ≤ s) :
    floorAt (p+r) (q+s) (q+n)=p+floorAt r s n := by
  have hQ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hS : 0 < (s:ℝ) := by exact_mod_cast hs
  have hQS : 0 < (q:ℝ)+s := by positivity
  have hd : (q:ℝ)*r-(p:ℝ)*s=1 := by exact_mod_cast hdet
  have hnr : (n:ℝ) ≤ s := by exact_mod_cast hn
  let d := ((s:ℝ)-n)/((s:ℝ)*((q:ℝ)+s))
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hnr) (mul_pos hS hQS).le
  have hdl : d < 1/(s:ℝ) := by
    dsimp [d]
    rw [div_lt_div_iff₀ (mul_pos hS hQS) hS]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hS.le,mul_pos hQ hS]
  have hh := grid_floor hs ((n:ℤ)*r) hd0 hdl
  unfold floorAt
  push_cast at hh ⊢
  rw [← hh,add_comm p,← Int.floor_add_intCast]
  congr 1
  dsimp [d]
  field_simp
  linear_combination ((s:ℝ)-n)*hd

theorem farey_word {p r : ℤ} {q s : ℕ} (hq : 0<q) (hs : 0<s)
    (hdet : (q:ℤ)*r-p*s=1) :
    lowerWord (p+r) (q+s) = lowerWord p q ++ lowerWord r s := by
  unfold lowerWord
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro n hn
    have hlt := List.mem_range.mp hn
    exact congrArg₂ (·-·) (farey_left hq hs hdet (by omega)) (farey_left hq hs hdet hlt.le)
  · apply List.map_congr_left
    intro n hn
    have hlt := List.mem_range.mp hn
    change floorAt (p+r) (q+s) (q+n+1)-floorAt (p+r) (q+s) (q+n)=_
    rw [Nat.add_assoc,farey_right hq hs hdet (by omega),farey_right hq hs hdet hlt.le]
    unfold naturalLetter
    abel


def wordMatrix (e V : ℝ) : List ℤ → MatTwo
  | [] => 1
  | a::w => wordMatrix e V w * siteMatrix e (a*V)

theorem wordMatrix_append (e V : ℝ) (u v : List ℤ) :
    wordMatrix e V (u++v)=wordMatrix e V v*wordMatrix e V u := by
  induction u with
  | nil => simp [wordMatrix]
  | cons a u ih => simp only [List.cons_append,wordMatrix,ih,Matrix.mul_assoc]

theorem wordMatrix_det (e V : ℝ) (u : List ℤ) : (wordMatrix e V u).det=1 := by
  induction u with
  | nil => simp [wordMatrix]
  | cons a u ih =>
    rw [wordMatrix,Matrix.det_mul,ih]
    simp [siteMatrix,Matrix.det_fin_two]

theorem wordMatrix_range (e V : ℝ) (c : ℕ → ℤ) (n : ℕ) :
    wordMatrix e V ((List.range n).map c) = propagation (fun k => c k*V) e n := by
  induction n with
  | zero => simp [wordMatrix,propagation]
  | succ n ih =>
    rw [List.range_succ,List.map_append,wordMatrix_append,ih,propagation]
    simp [wordMatrix]

theorem cayley_two (A : MatTwo) : A*A=A.trace • A-A.det • (1:MatTwo) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,
    Matrix.det_fin_two,Matrix.one_apply] <;> ring

theorem cayley_trace_two (A B : MatTwo) (h : A.det=1) :
    (A*(A*B)).trace=A.trace*(A*B).trace-B.trace := by
  rw [← Matrix.mul_assoc,cayley_two,h,one_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_sub,Matrix.trace_smul]
  rfl

theorem cayley_trace_three (A B : MatTwo) (h : A.det=1) :
    (A*(A*(A*B))).trace=(A.trace^2-1)*(A*B).trace-A.trace*B.trace := by
  rw [cayley_trace_two A (A*B) h,cayley_trace_two A B h]
  ring

theorem matrix_trace_digit_one (A B C : MatTwo) (hA : A.det=1)
    (hC : C=A*B ∨ C=B*A) :
    C.trace=(A*B).trace ∧ (A*C).trace=A.trace*(A*B).trace-B.trace := by
  rcases hC with rfl|rfl
  · exact ⟨rfl,cayley_trace_two A B hA⟩
  · refine ⟨Matrix.trace_mul_comm _ _,?_⟩
    calc
      (A*(B*A)).trace = ((A*B)*A).trace := by rw [Matrix.mul_assoc]
      _ = (A*(A*B)).trace := Matrix.trace_mul_comm _ _
      _ = _ := cayley_trace_two A B hA

theorem matrix_trace_digit_two (A B C : MatTwo) (hA : A.det=1)
    (hC : C=A*(A*B) ∨ C=(B*A)*A) :
    C.trace=A.trace*(A*B).trace-B.trace ∧
      (A*C).trace=(A.trace^2-1)*(A*B).trace-A.trace*B.trace := by
  rcases hC with rfl|rfl
  · exact ⟨cayley_trace_two A B hA,cayley_trace_three A B hA⟩
  · have hx : ((B*A)*A).trace=(A*(A*B)).trace := by
      rw [Matrix.mul_assoc B A A,Matrix.trace_mul_comm B,Matrix.mul_assoc]
    have hz : (A*((B*A)*A)).trace=(A*(A*(A*B))).trace := by
      calc
        _ = ((A*(B*A))*A).trace := by simp only [Matrix.mul_assoc]
        _ = (A*(A*(B*A))).trace := Matrix.trace_mul_comm _ _
        _ = (((A*A)*B)*A).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.trace_mul_comm ((A*A)*B) A,Matrix.mul_assoc]
    exact ⟨hx.trans (cayley_trace_two A B hA),hz.trans (cayley_trace_three A B hA)⟩


theorem farey_twice {p r : ℤ} {q s : ℕ} (hq : 0<q) (hs : 0<s)
    (h : (q:ℤ)*r-p*s=1) :
    lowerWord (p+2*r) (q+2*s)=(lowerWord p q++lowerWord r s)++lowerWord r s := by
  have h' : ((q+s:ℕ):ℤ)*r-(p+r)*s=1 := by push_cast; linear_combination h
  have hw := farey_word (Nat.add_pos_left hq s) hs h'
  rw [farey_word hq hs h] at hw
  convert hw using 2 <;> omega

theorem farey_twice_right {p r : ℤ} {q s : ℕ} (hq : 0<q) (hs : 0<s)
    (h : (q:ℤ)*r-p*s=1) :
    lowerWord (2*p+r) (2*q+s)=lowerWord p q++(lowerWord p q++lowerWord r s) := by
  have h' : (q:ℤ)*(p+r)-p*((q+s:ℕ):ℤ)=1 := by push_cast; linear_combination h
  have hw := farey_word hq (Nat.add_pos_left hq s) h'
  rw [farey_word hq hs h] at hw
  convert hw using 2 <;> omega

def currentWord (f : Approximants) := lowerWord f.p f.q
def previousWord (f : Approximants) := lowerWord f.oldP f.oldQ

theorem word_step (f : Approximants) (d : Digit) (hq : 0 < f.q)
    (hQ : 0 < f.oldQ) (hdet : |f.det|=1) :
    match d with
    | .one => currentWord (f.step 1)=previousWord f++currentWord f ∨
        currentWord (f.step 1)=currentWord f++previousWord f
    | .two => currentWord (f.step 2)=(previousWord f++currentWord f)++currentWord f ∨
        currentWord (f.step 2)=currentWord f++(currentWord f++previousWord f) := by
  have hd : f.det=1 ∨ f.det= -1 := by
    rcases le_or_gt 0 f.det with h|h
    · rw [abs_of_nonneg h] at hdet; exact Or.inl hdet
    · rw [abs_of_neg h] at hdet; exact Or.inr (by omega)
  unfold Approximants.det at hd
  have hpos (h : (f.p:ℤ)*f.oldQ-(f.q:ℤ)*f.oldP=1) :
      (f.oldQ:ℤ)*f.p-(f.oldP:ℤ)*f.q=1 := by linear_combination h
  have hneg (h : (f.p:ℤ)*f.oldQ-(f.q:ℤ)*f.oldP= -1) :
      (f.q:ℤ)*f.oldP-(f.p:ℤ)*f.oldQ=1 := by omega
  cases d <;> simp only [currentWord,previousWord,Approximants.step,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,one_mul,Nat.cast_one]
  · rcases hd with h|h
    · left
      simpa only [add_comm] using farey_word hQ hq (hpos h)
    · exact Or.inr (farey_word hq hQ (hneg h))
  · rcases hd with h|h
    · left
      simpa only [add_comm] using farey_twice hQ hq (hpos h)
    · exact Or.inr (farey_twice_right hq hQ (hneg h))

def periodTraces (e V : ℝ) (f : Approximants) : TraceTriple :=
  let A := wordMatrix e V (currentWord f)
  let B := wordMatrix e V (previousWord f)
  ⟨A.trace,B.trace,(A*B).trace⟩

theorem periodTraces_step (e V : ℝ) (f : Approximants) (d : Digit)
    (hq : 0 < f.q) (hQ : 0 < f.oldQ) (hdet : |f.det|=1) :
    periodTraces e V (f.step d.value)=(periodTraces e V f).step d := by
  let A := wordMatrix e V (currentWord f)
  let B := wordMatrix e V (previousWord f)
  let C := wordMatrix e V (currentWord (f.step d.value))
  have hA : A.det=1 := wordMatrix_det _ _ _
  have hcomm : (C*A).trace=(A*C).trace := Matrix.trace_mul_comm _ _
  have hw := word_step f d hq hQ hdet
  cases d with
  | one =>
    have hh : C=A*B ∨ C=B*A := by
      rcases hw with h|h
      · left; exact (congrArg (wordMatrix e V) h).trans (wordMatrix_append _ _ _ _)
      · right; exact (congrArg (wordMatrix e V) h).trans (wordMatrix_append _ _ _ _)
    obtain ⟨hc,ht⟩ := matrix_trace_digit_one A B C hA hh
    change TraceTriple.mk C.trace A.trace (C*A).trace=⟨(A*B).trace,A.trace,A.trace*(A*B).trace-B.trace⟩
    rw [hc,hcomm,ht]
  | two =>
    have hh : C=A*(A*B) ∨ C=(B*A)*A := by
      rcases hw with h|h
      · left
        change wordMatrix e V (currentWord (f.step 2))=_
        simp only [h,wordMatrix_append,A,B]
      · right
        change wordMatrix e V (currentWord (f.step 2))=_
        simp only [h,wordMatrix_append,A,B]
    obtain ⟨hc,ht⟩ := matrix_trace_digit_two A B C hA hh
    change TraceTriple.mk C.trace A.trace (C*A).trace=
      ⟨A.trace*(A*B).trace-B.trace,A.trace,(A.trace^2-1)*(A*B).trace-A.trace*B.trace⟩
    rw [hc,hcomm,ht]

def digitApprox (d : ℕ → Digit) (n : ℕ) := approximants (fun k => (d k).value) n

theorem digitApprox_size (d : ℕ → Digit) (n : ℕ) :
    0 < (digitApprox d n).oldQ ∧ (digitApprox d n).oldQ ≤ (digitApprox d n).q ∧
    n+2 ≤ (digitApprox d n).q := by
  apply denominator_growth
  intro k
  cases d k <;> decide

def digitTraces (d : ℕ → Digit) (e V : ℝ) : ℕ → TraceTriple
  | 0 => (initialTriple e V).step .two
  | n+1 => (digitTraces d e V n).step (d n)

theorem traces_for_digits (d : ℕ → Digit) (e V : ℝ) (n : ℕ) :
    periodTraces e V (digitApprox d n)=digitTraces d e V n := by
  induction n with
  | zero =>
    have h0 : previousWord (digitApprox d 0)=[0] := by
      norm_num [previousWord,digitApprox,approximants,lowerWord,List.range_succ,naturalLetter,floorAt]
    have h1 : currentWord (digitApprox d 0)=[0,1] := by
      norm_num [currentWord,digitApprox,approximants,lowerWord,List.range_succ,naturalLetter,floorAt]
    simp [periodTraces,h0,h1,wordMatrix,siteMatrix,Matrix.trace_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two,initialTriple,TraceTriple.step,digitTraces]
    constructor <;> ring
  | succ n ih =>
    have h := digitApprox_size d n
    exact (periodTraces_step e V (digitApprox d n) (d n) (by omega) h.1 (approximant_det _ _)).trans
      (congrArg (fun a : TraceTriple => a.step (d n)) ih)

end
end SturmianStudy

namespace SturmianStudy

theorem registered_spectrum_periods {a V : ℝ} (hab : a ∈ Set.Ioo (0:ℝ) 1) (ha : Irrational a)
    (p : ℕ → ℤ) (q : ℕ → ℕ) [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun k => (p k:ℝ)/q k) atTop (𝓝 a))
    (he : ∀ k, |a-(p k:ℝ)/q k| ≤ 1/(q k:ℝ)^2) :
    OMA.S_arxiv_2511_07557.sturmianSpectrum a V=spectralLimit (fun k =>
      {e | (around (cyclicPotential (p k) (q k) V) e (q k)).trace=2}) := by
  have hw : OMA.S_arxiv_2511_07557.potential a V=sampled a V :=
    funext (fun n => mechanical_potential hab.1 hab.2 n V)
  change approximateSpectrum (OMA.S_arxiv_2511_07557.potential a V)=_
  rw [hw,spectrum_from_periods ha p q hq hs he]
  congr 1
  funext k
  ext e
  exact trace_period_energies _ _ _ _
end SturmianStudy


namespace SturmianStudy
noncomputable section

def PolynomialTriple.evalTraces (t : PolynomialTriple) (e : ℝ) : TraceTriple :=
  ⟨t.x.eval e,t.y.eval e,t.z.eval e⟩

theorem PolynomialTriple.eval_next (t : PolynomialTriple) (d : Digit) (e : ℝ) :
    (t.next d).evalTraces e=(t.evalTraces e).step d := by
  cases d <;> simp [next,evalTraces,TraceTriple.step] <;> ring

theorem evaluations_layers (V : ℝ) (hV : 512 ≤ V) (d : ℕ → Digit) (n : ℕ) (e : ℝ) :
    (bandLayers V hV d n).t.evalTraces e=digitTraces d e V n := by
  induction n with
  | zero =>
    change ((PolynomialTriple.base V).next .two).evalTraces e=(initialTriple e V).step .two
    rw [PolynomialTriple.eval_next]
    simp [PolynomialTriple.evalTraces,PolynomialTriple.base,initialTriple]
  | succ n ih =>
    change ((bandLayers V hV d n).t.next (d n)).evalTraces e=(digitTraces d e V n).step (d n)
    rw [PolynomialTriple.eval_next,ih]

theorem around_word (p : ℤ) (q : ℕ) [NeZero q] (e V : ℝ) :
    around (cyclicPotential p q V) e q=wordMatrix e V (lowerWord p q) := by
  rw [lowerWord,wordMatrix_range]
  unfold around
  congr 1
  funext k
  rw [show (k : ZMod q)=((k:ℤ):ZMod q) by simp,cyclic_at_integer]
  unfold sampled
  congr 2
  simp [naturalLetter,floorAt,mechanical,mul_div_assoc]

theorem digit_spectrum_cantor (d : ℕ → Digit) :
    ∃ α ∈ Ioo (0:ℝ) 1, OMA.S_arxiv_2511_07557.BoundedType α ∧
      ∀ V (hV : 512 ≤ V), OMA.S_arxiv_2511_07557.sturmianSpectrum α V=digitCantor V hV d := by
  have hd k : 1 ≤ (d k).value ∧ (d k).value ≤ 2 := by cases d k <;> decide
  obtain ⟨α,hα,hir,hb,he⟩ := frequency_from_digits hd
  let q (k : ℕ) := (digitApprox d k).q
  let p (k : ℕ) : ℤ := (digitApprox d k).p
  have hq : Tendsto q atTop atTop := tendsto_atTop.mpr (fun b => eventually_atTop.mpr
    ⟨b,fun k hk => by have := (digitApprox_size d k).2.2; change b ≤ (digitApprox d k).q; omega⟩)
  letI (k : ℕ) : NeZero (q k) := ⟨by have := (digitApprox_size d k).2.2; change (digitApprox d k).q ≠ 0; omega⟩
  have hE (k : ℕ) : |α-(p k:ℝ)/q k| ≤ 1/(q k:ℝ)^2 := by simpa [p,q,Approximants.val,digitApprox] using he k
  have hs : Tendsto (fun k => (p k:ℝ)/q k) atTop (𝓝 α) := by
    have hcast : Tendsto (fun k => (q k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
    have hpow : Tendsto (fun k => (q k:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hcast
    have hlim : Tendsto (fun k => 1/(q k:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpow
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun k => dist_nonneg) _ hlim
    intro k
    simpa only [Real.dist_eq,abs_sub_comm α] using hE k
  refine ⟨α,hα,⟨1/12,by norm_num,hb⟩,?_⟩
  intro V hV
  rw [registered_spectrum_periods hα hir p q hq hs hE,← bands_period_limit]
  apply congrArg spectralLimit
  funext k
  ext e
  have hh := (evaluations_layers V hV d k e).trans (traces_for_digits d e V k).symm
  have h := congrArg TraceTriple.x hh
  change (bandLayers V hV d k).t.x.eval e=(wordMatrix e V (currentWord (digitApprox d k))).trace at h
  change (around (cyclicPotential (p k) (q k) V) e (q k)).trace=2 ↔ (bandLayers V hV d k).t.x.eval e=2
  rw [h,around_word]
  rfl


theorem registered_corner :
    ∃ α ∈ Ioo (0:ℝ) 1, OMA.S_arxiv_2511_07557.BoundedType α ∧
      ∃ V : ℝ, 0<V ∧ ¬DifferentiableAt ℝ (fun y => (dimH (OMA.S_arxiv_2511_07557.sturmianSpectrum α y)).toReal) V := by
  obtain ⟨v,θ,hv,hθ,hlarge,hcorner⟩ := pressure_corner
  obtain ⟨α,hα,hbound,hcode⟩ := digit_spectrum_cantor (mixedDigits θ)
  refine ⟨α,hα,hbound,v,hv,?_⟩
  have he : (fun y : ℝ => (dimH (OMA.S_arxiv_2511_07557.sturmianSpectrum α y)).toReal) =ᶠ[𝓝 v]
      (fun y => min (silverRoot y) (mixedRoot θ y)) := by
    filter_upwards [hlarge] with y hL
    have hy : 512 ≤ y := by linarith [hL.1]
    rw [hcode y hy]
    exact mixed_cantor_dimension hL hθ hy
  exact fun h => hcorner (he.differentiableAt_iff.mp h)

end
end SturmianStudy

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_07557.main := by
  exact SturmianStudy.registered_corner
