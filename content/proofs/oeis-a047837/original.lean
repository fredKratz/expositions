import OMAStatements.S_oeis_a047837

/-!
A047837. The lower bound counts the distinct entries in the longest rows.
An inductive partition of that active pool grows the number of rows by two
and each existing row length by three. The short rows are then completed
using a disjoint block of fillers and the unique complementary last entries.
The 190 initial transitions and the arithmetic on the later residue classes
are checked by the Lean kernel.
-/

section

open scoped BigOperators
open Finset

namespace A047837

open OMA.S_oeis_a047837

theorem t_cast (n : ℕ) : (t n : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  have hn : 2 ∣ n * (n+1) := (Nat.even_mul_succ_self n).two_dvd
  have he : t n * 2 = n * (n+1) := Nat.div_mul_cancel hn
  have hc : (t n : ℚ) * 2 = (n : ℚ) * (n+1) := by exact_mod_cast he
  linarith

theorem t_sum (n : ℕ) : t n = ∑ j ∈ range n, (j+1) := by
  induction n with
  | zero => simp [t]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    apply Nat.cast_injective (R := ℚ)
    push_cast
    simp only [t_cast, Nat.cast_add, Nat.cast_one]
    ring

private theorem orderEmb_succ_le (u : Finset ℕ) (hu : ∀ y ∈ u, 0 < y) :
    ∀ i : Fin u.card, i.val + 1 ≤ u.orderEmbOfFin rfl i := by
  intro i
  have entry (j : ℕ) (hj : j < u.card) :
      j+1 ≤ u.orderEmbOfFin rfl ⟨j,hj⟩ := by
    induction j with
    | zero =>
      exact hu _ (u.orderEmbOfFin_mem rfl ⟨0,hj⟩)
    | succ j ih =>
      have hj' : j < u.card := by omega
      have v := ih hj'
      have hlt : u.orderEmbOfFin rfl ⟨j,hj'⟩ < u.orderEmbOfFin rfl ⟨j+1,hj⟩ :=
        (u.orderEmbOfFin rfl).strictMono (show (⟨j,hj'⟩ : Fin u.card) < ⟨j+1,hj⟩ by simp)
      omega
  exact entry i.val i.isLt

theorem t_card_le_sum (u : Finset ℕ) (hu : ∀ y ∈ u, 0 < y) :
    t u.card ≤ ∑ y ∈ u, y := by
  have h := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin u.card))) (fun i _ => orderEmb_succ_le u hu i)
  rw [Fin.sum_univ_eq_sum_range (fun x => x+1), ← t_sum] at h
  refine h.trans_eq ?_
  conv_rhs => rw [← u.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

def upperRows (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (i : Fin (n-r+1)) : Fin n :=
  ⟨r-1+i.val, by have := i.isLt; omega⟩

theorem row_entry_lower {n s : ℕ} (hs : IsHonakerSum n s) (r : ℕ)
    (hr : 1 ≤ r) (hrn : r ≤ n) :
    t (t n - t (r-1)) ≤ (n-r+1)*s := by
  obtain ⟨e,hp,he,hs⟩ := hs
  let q := n-r+1
  let f : (Σ i : Fin q, Fin ((upperRows n r hr hrn i).val + 1)) → ℕ :=
    fun i => e (upperRows n r hr hrn i.1) i.2
  classical
  have hf : Function.Injective f := by
    intro a b hab
    have eq : (⟨upperRows n r hr hrn a.1, a.2⟩ : Σ i : Fin n, Fin (i.val+1)) =
        ⟨upperRows n r hr hrn b.1, b.2⟩ := he hab
    have hx : upperRows n r hr hrn a.1 = upperRows n r hr hrn b.1 := congrArg Sigma.fst eq
    have hy : a.1 = b.1 := by
      apply Fin.ext
      have h := congrArg Fin.val hx
      dsimp [upperRows] at h
      omega
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    dsimp only at hy
    subst j
    have hxy : x = y := eq_of_heq (Sigma.mk.inj eq).2
    subst y
    rfl
  let u := Finset.univ.image f
  have hpos : ∀ x ∈ u, 0 < x := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp hx
    exact hp _ _
  have hc : u.card = t n - t (r-1) := by
    dsimp only [u]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change (∑ i : Fin q, (r-1+i.val+1)) = t n-t (r-1)
    rw [Fin.sum_univ_eq_sum_range (fun x => r-1+x+1)]
    rw [t_sum n, t_sum (r-1)]
    have h := Finset.sum_range_add (fun x : ℕ => x+1) (r-1) q
    have hq : r-1+q = n := by dsimp [q]; omega
    rw [hq] at h
    rw [h, Nat.add_sub_cancel_left]
  have hsum : ∑ y ∈ u, y = q*s := by
    dsimp only [u]
    rw [Finset.sum_image hf.injOn, Fintype.sum_sigma]
    simp only [f,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have ineq := t_card_le_sum u hpos
  rw [hc, hsum] at ineq
  exact ineq

noncomputable def average (n r : ℕ) : ℚ :=
  (t (t n - t (r-1)) : ℚ) / (n-r+1 : ℕ)

theorem lower_bound_of_sum {n s : ℕ} (hn : 1 ≤ n) (hs : IsHonakerSum n s) :
    A047873 n ≤ s := by
  by_cases h : n = 1
  · subst n
    obtain ⟨e,hp,_,he⟩ := hs
    have hs := he (0 : Fin 1)
    change (∑ j : Fin 1, e (0 : Fin 1) j) = s at hs
    simp only [Fin.sum_univ_one] at hs
    simpa [A047873, ← hs] using Nat.succ_le_of_lt (hp (0 : Fin 1) (0 : Fin 1))
  · rw [A047873, if_neg h]
    refine Finset.sup_le fun r hr => ?_
    obtain ⟨hr₀,hr₁⟩ := Finset.mem_Icc.mp hr
    have hrn : r ≤ n := by omega
    apply Nat.ceil_le.mpr
    have q : (0 : ℚ) < (n-r+1 : ℕ) := by positivity
    exact (div_le_iff₀ q).2 (by
      have h := row_entry_lower hs r hr₀ hrn
      exact_mod_cast (by simpa [Nat.mul_comm] using h :
        t (t n-t (r-1)) ≤ s*(n-r+1)))

theorem t_mono : Monotone t := by
  intro x y h
  apply (Nat.cast_le (α := ℚ)).mp
  rw [t_cast,t_cast]
  have hc : (x : ℚ) ≤ y := by exact_mod_cast h
  have h2 : (x : ℚ)*(x+1) ≤ (y : ℚ)*(y+1) :=
    mul_le_mul hc (by linarith) (by positivity) (by positivity)
  linarith

def averageNumerator (n r : ℚ) : ℚ :=
  (n+r)*((n-r+1)*(n+r)+2)

theorem average_formula (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    average n r = averageNumerator n r / 8 := by
  have hc : (n : ℚ) ≥ r := by exact_mod_cast hrn
  have hs : ((r-1 : ℕ) : ℚ) = (r : ℚ)-1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have hq : ((n-r+1 : ℕ) : ℚ) = (n : ℚ)-r+1 := by
    rw [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]
  have htr : t (r-1) ≤ t n := t_mono (by omega)
  have hm : ((t n-t (r-1) : ℕ) : ℚ) = ((n : ℚ)-r+1)*(n+r)/2 := by
    rw [Nat.cast_sub htr,t_cast,t_cast,hs]
    ring
  have hne : (n : ℚ)-r+1 ≠ 0 := by linarith
  unfold average averageNumerator
  rw [t_cast,hm,hq]
  field_simp
  ring

private theorem numerator_difference (n r : ℚ) :
    averageNumerator n (r+1) - averageNumerator n r =
      (n+r)*(n-3*r)+(n-r)+2 := by
  unfold averageNumerator
  ring

theorem numerator_max (n r : ℕ) (hr : 1 ≤ r) :
    averageNumerator n r ≤ averageNumerator n (n/3+1 : ℕ) := by
  let m := n/3+1
  let F : ℕ → ℚ := fun x => averageNumerator n x
  change F r ≤ F m
  have hinc : ∀ j : ℕ, j < m → F j ≤ F (j+1) := by
    intro j hj
    have h3 : (3 : ℚ)*j ≤ n := by
      have : 3*j ≤ n := by dsimp [m] at hj; omega
      exact_mod_cast this
    have h : (0 : ℚ) ≤ (n+j)*((n : ℚ)-3*j) := by
      exact mul_nonneg (by positivity) (by linarith)
    have hh : (0 : ℚ) ≤ (n : ℚ)-j := by linarith
    have hd := numerator_difference (n : ℚ) (j : ℚ)
    change averageNumerator n j ≤ averageNumerator n ((j+1 : ℕ) : ℚ)
    push_cast
    linarith
  have hdec : ∀ j : ℕ, m ≤ j → F (j+1) ≤ F j := by
    intro j hj
    have h3 : (n : ℚ)+1 ≤ 3*j := by
      have : n+1 ≤ 3*j := by dsimp [m] at hj; omega
      exact_mod_cast this
    have h1 : (1 : ℚ) ≤ j := by exact_mod_cast (show 1 ≤ j by dsimp [m] at hj; omega)
    have he : (n+j)*((n : ℚ)-3*j) ≤ ((n : ℚ)+j)*(-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hd := numerator_difference (n : ℚ) (j : ℚ)
    change averageNumerator n ((j+1 : ℕ) : ℚ) ≤ averageNumerator n j
    push_cast
    linarith
  by_cases hm : r ≤ m
  · have hM : MonotoneOn F (Set.Iic m) := by
      apply monotoneOn_of_le_succ Set.ordConnected_Iic
      intro j _ _ hj
      change j+1 ≤ m at hj
      exact hinc j (by omega)
    exact hM (Set.mem_Iic.mpr hm) (Set.mem_Iic.mpr le_rfl) hm
  · have hM := antitoneOn_nat_Ici_of_succ_le hdec
    have hm' : m ≤ r := by omega
    have hma : m ∈ {x : ℕ | m ≤ x} := by
      change m ≤ m
      exact le_rfl
    have hra : r ∈ {x : ℕ | m ≤ x} := by
      change m ≤ r
      exact hm'
    exact hM hma hra hm'

theorem cutoff_formula (n : ℕ) (hn : 2 ≤ n) :
    A047873 n = ⌈average n (n/3+1)⌉₊ := by
  let m := n/3+1
  have hm₁ : 1 ≤ m := by dsimp [m]; omega
  have hm₂ : m ≤ n-1 := by dsimp [m]; omega
  have hmn : m ≤ n := by omega
  rw [A047873, if_neg (by omega : n ≠ 1)]
  change (Finset.Icc 1 (n-1)).sup (fun r => ⌈average n r⌉₊) = ⌈average n m⌉₊
  apply le_antisymm
  · refine Finset.sup_le fun r hr => Nat.ceil_mono ?_
    obtain ⟨hr₀,hr₁⟩ := Finset.mem_Icc.mp hr
    rw [average_formula n r hr₀ (by omega),average_formula n m hm₁ hmn]
    exact div_le_div_of_nonneg_right (numerator_max n r hr₀) (by norm_num)
  · exact Finset.le_sup (f := fun r => ⌈average n r⌉₊) (Finset.mem_Icc.mpr ⟨hm₁,hm₂⟩)

theorem ceil_eighth (x : ℕ) : ⌈((x : ℚ)/8)⌉₊ = (x+7)/8 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have hq : (0 : ℚ) < 8 := by norm_num
    apply (div_le_iff₀ hq).2
    exact_mod_cast (show x ≤ ((x+7)/8)*8 by omega)
  · by_contra! h
    have he : (x : ℚ) / 8 ≤ (⌈((x : ℚ)/8)⌉₊ : ℚ) := Nat.le_ceil _
    have ht := (div_le_iff₀ (by norm_num : (0 : ℚ) < 8)).mp he
    have ht' : x ≤ ⌈((x : ℚ)/8)⌉₊*8 := by exact_mod_cast ht
    omega

def optimal (n : ℕ) : ℕ :=
  let m := n/3+1
  let x := n+m
  (x*((n-m+1)*x+2)+7)/8

theorem optimal_eq (n : ℕ) (hn : 2 ≤ n) : A047873 n = optimal n := by
  let m := n/3+1
  have hm₁ : 1 ≤ m := by dsimp [m]; omega
  have hm₂ : m ≤ n := by dsimp [m]; omega
  rw [cutoff_formula n hn]
  change ⌈average n m⌉₊ = optimal n
  rw [average_formula n m hm₁ hm₂]
  have he : averageNumerator n m = ((n+m)*((n-m+1)*(n+m)+2) : ℕ) := by
    unfold averageNumerator
    push_cast [Nat.cast_sub hm₂]
    rfl
  rw [he,ceil_eighth]
  rfl

theorem honaker_one : IsHonakerSum 1 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
  · intro i j _
    have h₁ : i.1 = j.1 := Subsingleton.elim _ _
    obtain ⟨u,v⟩ := i
    obtain ⟨w,z⟩ := j
    change u = w at h₁
    subst w
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    have hv : v = z := by
      apply Fin.ext
      have h₁ := v.isLt
      have h₂ := z.isLt
      change v.val < 1 at h₁
      change z.val < 1 at h₂
      omega
    rw [hv]
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (∑ _ : Fin 1, (1 : ℕ)) = 1
    simp

theorem solution_of_optimal
    (h : ∀ n : ℕ, 2 ≤ n → IsHonakerSum n (optimal n)) :
    type_of% @OMA.S_oeis_a047837.main := by
  intro n hn
  have hs : IsHonakerSum n (A047873 n) := by
    rcases Nat.eq_or_lt_of_le hn with he | hlt
    · subst n
      simpa [A047873] using honaker_one
    · rw [optimal_eq n (by omega)]
      exact h n (by omega)
  have hmem : A047873 n ∈ {s | IsHonakerSum n s} := hs
  change sInf {s | IsHonakerSum n s} = A047873 n
  apply le_antisymm (Nat.sInf_le hmem)
  apply lower_bound_of_sum hn
  exact Nat.sInf_mem ⟨_,hmem⟩

end A047837

end

section

open OMA.S_oeis_a047837

namespace A047837

inductive Mode
  | zero | plus | minus
  deriving DecidableEq, Repr

namespace Mode

def base : Mode → ℕ
  | .zero => 0
  | .plus | .minus => 1

def lo : Mode → ℕ → ℕ
  | .zero, m => m+1
  | .plus, m => m+1
  | .minus, m => m

def hi : Mode → ℕ → ℕ
  | .zero, m => 3*m+1
  | .plus, m => 3*m
  | .minus, m => 3*m-1

def count : Mode → ℕ → ℕ
  | .zero, m => 2*m+1
  | .plus, m => 2*m
  | .minus, m => 2*m

def capacity : Mode → ℕ → ℕ
  | .zero, m => (2*m+1)^2
  | .plus, m => 4*m^2+m
  | .minus, m => 4*m^2-m

def goal : Mode → ℕ → ℕ
  | .zero, m => (2*m+1)*((2*m+1)^2+1)/2
  | .plus, m => 4*m^3+2*m^2+(5*m+4)/4
  | .minus, m => 4*m^3-2*m^2+(5*m+2)/4

def slack (mode : Mode) (m : ℕ) : ℕ :=
  mode.count m * mode.goal m - t (mode.capacity m)

def bump (mode : Mode) (m : ℕ) : ℕ :=
  if mode.slack m = 0 then 0 else
    min (mode.slack m) (max 1 (match mode with
      | .zero => 0
      | .plus => (5*m)/4
      | .minus => (13*m)/20))

theorem lo_pos (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) : 1 ≤ mode.lo m := by
  cases mode <;> simp [base,lo] at *
  assumption

theorem lo_le_hi (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) : mode.lo m ≤ mode.hi m := by
  cases mode <;> simp [base,lo,hi] at * <;> omega

theorem hi_pos (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) : 1 ≤ mode.hi m :=
  (mode.lo_pos m hm).trans (mode.lo_le_hi m hm)

theorem count_pos (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) : 0 < mode.count m := by
  cases mode <;> simp [base,count] at * <;> omega

theorem hi_succ (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.hi (m+1) = mode.hi m+3 := by
  cases mode <;> simp [base,hi] at * <;> omega

theorem lo_succ (mode : Mode) (m : ℕ) : mode.lo (m+1) = mode.lo m+1 := by
  cases mode <;> simp [lo]

theorem count_succ (mode : Mode) (m : ℕ) : mode.count (m+1) = mode.count m+2 := by
  cases mode <;> simp [count] <;> omega

theorem count_eq (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.hi m-mode.lo m+1 = mode.count m := by
  cases mode <;> simp [base,lo,hi,count] at * <;> omega

theorem cutoff (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.hi m / 3 + 1 = mode.lo m := by
  cases mode <;> simp [base,lo,hi] at * <;> omega

theorem capacity_twice (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    2*mode.capacity m = mode.count m*(mode.hi m+mode.lo m) := by
  cases mode with
  | zero => simp only [capacity,count,lo,hi]; ring
  | plus => simp only [capacity,count,lo,hi]; ring
  | minus =>
    have h : 1 ≤ m := hm
    obtain ⟨u, rfl⟩ : ∃ u, m=u+1 := ⟨m-1,by omega⟩
    simp only [capacity,count,lo,hi]
    have hK : 4*(u+1)^2-(u+1) = 4*u^2+7*u+3 := by
      exact Nat.sub_eq_of_eq_add (by ring)
    have hn : 3*(u+1)-1 = 3*u+2 := by omega
    rw [hK,hn]
    ring

theorem capacity_eq (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.capacity m = t (mode.hi m)-t (mode.lo m-1) := by
  have hl := mode.lo_pos m hm
  have hh := mode.lo_le_hi m hm
  have hq := mode.count_eq m hm
  have hc := mode.capacity_twice m hm
  have ht : t (mode.lo m-1) ≤ t (mode.hi m) := t_mono (by omega)
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sub ht,t_cast,t_cast,Nat.cast_sub hl,Nat.cast_one]
  have hq' : (mode.count m : ℚ) = (mode.hi m : ℚ)-mode.lo m+1 := by
    rw [← hq,Nat.cast_add,Nat.cast_sub hh,Nat.cast_one]
  have hc' : (2 : ℚ)*mode.capacity m = (mode.count m : ℚ)*((mode.hi m : ℚ)+mode.lo m) := by
    exact_mod_cast hc
  rw [hq'] at hc'
  nlinarith

theorem capacity_succ (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.capacity (m+1) = mode.capacity m + 3*mode.count m + 2*mode.lo m + 3 := by
  cases mode with
  | zero => simp only [capacity,count,lo]; ring
  | plus => simp only [capacity,count,lo]; ring
  | minus =>
    have h : 1 ≤ m := hm
    obtain ⟨u,rfl⟩ : ∃ u, m=u+1 := ⟨m-1,by omega⟩
    simp only [capacity,count,lo]
    have hK : ∀ u : ℕ, 4*(u+1)^2-(u+1) = 4*u^2+7*u+3 :=
      fun u => Nat.sub_eq_of_eq_add (by ring)
    simp only [hK]
    ring

private theorem goal_zero_poly (m : ℕ) :
    Mode.zero.goal m = (2*m+1)*(2*m^2+2*m+1) := by
  simp only [goal]
  rw [show (2*m+1)^2+1 = (2*m^2+2*m+1)*2 by ring, ← mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem minus_capacity_poly (m : ℕ) :
    Mode.minus.capacity (m+1) = 4*m^2+7*m+3 := by
  exact Nat.sub_eq_of_eq_add (by ring)

private theorem minus_goal_part (m : ℕ) :
    4*(m+1)^3-2*(m+1)^2 = 4*m^3+10*m^2+8*m+2 := by
  exact Nat.sub_eq_of_eq_add (by ring)

theorem goal_eq_optimal (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.goal m = optimal (mode.hi m) := by
  unfold optimal
  dsimp only
  rw [mode.cutoff m hm, mode.count_eq m hm]
  cases mode with
  | zero =>
    rw [goal_zero_poly]
    simp only [hi,lo,count]
    have hh : (3*m+1+(m+1))*((2*m+1)*(3*m+1+(m+1))+2)+7 =
        8*((2*m+1)*(2*m^2+2*m+1))+7 := by ring
    rw [hh]
    omega
  | plus =>
    simp only [goal,hi,lo,count]
    have hh : (3*m+(m+1))*(2*m*(3*m+(m+1))+2)+7 =
        8*(4*m^3+2*m^2)+2*(5*m+4)+1 := by ring
    rw [hh]
    omega
  | minus =>
    have h : 1 ≤ m := hm
    obtain ⟨u,rfl⟩ : ∃ u, m=u+1 := ⟨m-1,by omega⟩
    simp only [goal,hi,lo,count,minus_goal_part]
    rw [show 3*(u+1)-1 = 3*u+2 by omega]
    have hh : (3*u+2+(u+1))*(2*(u+1)*(3*u+2+(u+1))+2)+7 =
        8*(4*u^3+10*u^2+8*u+2)+2*(5*(u+1)+2)+1 := by ring
    rw [hh]
    omega

theorem goal_eq_ceil (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.goal m = ⌈(t (mode.capacity m) : ℚ)/(mode.count m : ℚ)⌉₊ := by
  by_cases hh : 2 ≤ mode.hi m
  · rw [mode.goal_eq_optimal m hm, ← optimal_eq _ hh, cutoff_formula _ hh,
      mode.cutoff m hm]
    unfold average
    rw [mode.count_eq m hm, mode.capacity_eq m hm]
  · cases mode with
    | zero =>
      have he : m=0 := by simp only [hi] at hh; omega
      subst m
      norm_num [goal,capacity,count,t]
    | plus => simp [hi,base] at *; omega
    | minus => simp [hi,base] at *; omega

theorem total_le (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    t (mode.capacity m) ≤ mode.count m*mode.goal m := by
  have h := Nat.le_ceil ((t (mode.capacity m) : ℚ)/(mode.count m : ℚ))
  rw [← mode.goal_eq_ceil m hm] at h
  have hp : (0 : ℚ) < (mode.count m : ℚ) := by exact_mod_cast mode.count_pos m hm
  have ht := (div_le_iff₀ hp).mp h
  exact_mod_cast (by simpa [mul_comm] using ht :
    (t (mode.capacity m) : ℚ) ≤ (mode.count m : ℚ)*mode.goal m)

theorem goal_total (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    t (mode.capacity m)+mode.slack m = mode.count m*mode.goal m := by
  have := mode.total_le m hm
  unfold slack
  omega

theorem slack_lt_count (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.slack m < mode.count m := by
  have hp : (0 : ℚ) < (mode.count m : ℚ) := by exact_mod_cast mode.count_pos m hm
  have h := Nat.ceil_lt_add_one
    (show (0 : ℚ) ≤ (t (mode.capacity m) : ℚ)/(mode.count m : ℚ) by positivity)
  rw [← mode.goal_eq_ceil m hm] at h
  have ht0 : (mode.goal m : ℚ)*mode.count m <
      (t (mode.capacity m) : ℚ)+mode.count m := by
    have : (mode.goal m : ℚ)-1 < (t (mode.capacity m) : ℚ)/mode.count m := by linarith
    have := (lt_div_iff₀ hp).mp this
    linarith
  have hn : mode.goal m*mode.count m < t (mode.capacity m)+mode.count m := by exact_mod_cast ht0
  have := mode.goal_total m hm
  rw [Nat.mul_comm] at hn
  omega

theorem bump_le (mode : Mode) (m : ℕ) : mode.bump m ≤ mode.slack m := by
  unfold bump
  split
  · simp
  · exact min_le_left _ _

theorem bump_pos (mode : Mode) (m : ℕ) (h : 0 < mode.slack m) : 0 < mode.bump m := by
  unfold bump
  rw [if_neg h.ne']
  exact lt_min h (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

theorem bump_zero_iff (mode : Mode) (m : ℕ) : mode.bump m = 0 ↔ mode.slack m = 0 := by
  constructor
  · intro he
    by_contra h'
    have := mode.bump_pos m (Nat.pos_of_ne_zero h')
    omega
  · intro h
    simp [bump,h]

theorem count_le_capacity (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.count m ≤ mode.capacity m := by
  have hn := mode.hi_pos m hm
  have ho := mode.lo_pos m hm
  have hce := mode.capacity_twice m hm
  have hp : 2 ≤ mode.hi m+mode.lo m := by omega
  have ht := Nat.mul_le_mul_left (mode.count m) hp
  rw [← hce, Nat.mul_comm (mode.count m)] at ht
  omega

theorem removal_pos (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    1 ≤ mode.capacity m + mode.bump m - mode.slack m := by
  have h₀ := mode.slack_lt_count m hm
  have h₁ := mode.count_le_capacity m hm
  omega

theorem removal_le (mode : Mode) (m : ℕ) :
    mode.capacity m + mode.bump m - mode.slack m ≤ mode.capacity m := by
  have := mode.bump_le m
  omega


theorem zero_slack (m : ℕ) : Mode.zero.slack m = 0 := by
  have h : t (Mode.zero.capacity m) = Mode.zero.count m*Mode.zero.goal m := by
    apply Nat.cast_injective (R := ℚ)
    rw [t_cast,goal_zero_poly]
    simp only [capacity,count]
    push_cast
    ring
  simp [slack,h]

theorem short_capacity (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    (mode.lo m-1)^2 ≤ mode.capacity m := by
  cases mode with
  | zero => simp [lo,capacity]; nlinarith
  | plus => simp [lo,capacity]; nlinarith
  | minus =>
    have h : 1 ≤ m := hm
    obtain ⟨u,rfl⟩ : ∃ u, m=u+1 := ⟨m-1,by omega⟩
    simp only [lo,Nat.add_sub_cancel,minus_capacity_poly]
    nlinarith

theorem short_room (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    (mode.lo m-1)*mode.capacity m+(mode.lo m-1)^2 < mode.goal m := by
  cases mode with
  | zero =>
    rw [goal_zero_poly]
    simp only [lo,capacity,Nat.add_sub_cancel]
    nlinarith
  | plus =>
    have h : 1 ≤ m := hm
    simp only [lo,capacity,goal,Nat.add_sub_cancel]
    have eq : m*(4*m^2+m)+m^2 = 4*m^3+2*m^2 := by ring
    rw [eq]
    omega
  | minus =>
    have h : 1 ≤ m := hm
    obtain ⟨u,rfl⟩ : ∃ u, m=u+1 := ⟨m-1,by omega⟩
    simp only [lo,minus_capacity_poly,goal,minus_goal_part,Nat.add_sub_cancel]
    have he : u*(4*u^2+7*u+3)+u^2+(2*u^2+5*u+2) = 4*u^3+10*u^2+8*u+2 := by ring
    omega

private theorem cap_plus_le (m : ℕ) : max 1 (5*m/4) ≤ t (m-1)+1 := by
  apply max_le (by omega)
  by_cases h : m < 3
  · interval_cases m <;> decide
  · have hm : 1 ≤ m := by omega
    have h2 : (3 : ℚ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    have hd : (5 : ℚ)*m ≤ 4*((t (m-1) : ℚ)+1) := by
      rw [t_cast,Nat.cast_sub hm,Nat.cast_one]
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (m : ℚ)-3 by linarith)
        (show (0 : ℚ) ≤ 2*(m : ℚ)-1 by linarith)]
    have h' : 5*m ≤ 4*(t (m-1)+1) := by exact_mod_cast hd
    omega

private theorem le_t (m : ℕ) : m ≤ t m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [t_sum (m+1),Finset.sum_range_succ]
    omega

private theorem cap_minus_le (m : ℕ) (hm : 1 ≤ m) : max 1 (13*m/20) ≤ t (m-1-1)+1 := by
  apply max_le (by omega)
  have h := le_t (m-1-1)
  omega

theorem short_bump (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    mode.bump m ≤ t (mode.lo m-1-1)+1 := by
  cases mode with
  | zero => simp [bump,zero_slack]
  | plus =>
    by_cases h : Mode.plus.slack m = 0
    · simp [bump,h]
    · simp only [bump,if_neg h,lo,Nat.add_sub_cancel]
      exact (min_le_right _ _).trans (cap_plus_le m)
  | minus =>
    by_cases h : Mode.minus.slack m = 0
    · simp [bump,h]
    · simp only [bump,if_neg h,lo]
      exact (min_le_right _ _).trans (cap_minus_le m hm)

theorem cover (n : ℕ) (hn : 1 ≤ n) : ∃ (mode : Mode) (m : ℕ), mode.base ≤ m ∧ mode.hi m = n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨.plus,n/3,by simp [base]; omega,by simp [hi]; omega⟩
  · exact ⟨.zero,n/3,by simp [base],by simp [hi]; omega⟩
  · exact ⟨.minus,n/3+1,by simp [base],by simp [hi]; omega⟩

end Mode
end A047837

end

section

namespace A047837

def Partition (lo hi : ℕ) (pool : Finset ℕ) (S : ℕ) : Prop :=
  ∃ rows : ℕ → Finset ℕ,
    (∀ k ∈ Finset.Icc lo hi, rows k ⊆ pool ∧ (rows k).card = k ∧ ∑ x ∈ rows k, x = S) ∧
    (↑(Finset.Icc lo hi) : Set ℕ).Pairwise (fun i j => Disjoint (rows i) (rows j))

end A047837

end

section

namespace A047837

open Finset

/-- Length of each column, after omitting the middle entry of the third column when even. -/
def width (odd : Bool) (m : ℕ) : ℕ := 2*m + (if odd then 1 else 0)

def magic (odd : Bool) (m : ℕ) : ℕ := 3*m - (if odd then 0 else 1)

def sigma (odd : Bool) (m i : ℕ) : ℕ :=
  if i%2=0 then m-(if odd then 0 else 1)-i/2 else 2*m-(if odd then 0 else 1)-i/2

def tau (odd : Bool) (m i : ℕ) : ℕ := magic odd m - i - sigma odd m i

theorem indices {odd : Bool} {m i : ℕ} (hi : i < width odd m) :
    sigma odd m i < width odd m ∧
    tau odd m i < width odd m + (if odd then 0 else 1) ∧
    (odd = true ∨ tau odd m i ≠ m) ∧
    i + sigma odd m i + tau odd m i = magic odd m := by
  cases odd <;> by_cases h : i%2=0 <;>
    simp [width, sigma, tau, magic, h] at hi ⊢ <;> omega

theorem sigma_injective {odd : Bool} {m i j : ℕ} (hi : i < width odd m)
    (hj : j < width odd m) (he : sigma odd m i = sigma odd m j) : i=j := by
  cases odd <;> by_cases h : i%2=0 <;> by_cases h' : j%2=0 <;>
    simp [width, sigma, h, h'] at hi hj he <;> omega

theorem tau_injective {odd : Bool} {m i j : ℕ} (hi : i < width odd m)
    (hj : j < width odd m) (he : tau odd m i = tau odd m j) : i=j := by
  cases odd <;> by_cases h : i%2=0 <;> by_cases h' : j%2=0 <;>
    simp [width, sigma, tau, magic, h, h'] at hi hj he <;> omega

/-- Physical width of the marked column, including its deleted centre if present. -/
def markedWidth (odd : Bool) (m : ℕ) : ℕ := width odd m + (if odd then 0 else 1)

/-- The two regular columns are ordered and the marked column may occupy any gap. -/
def columnSeparation (odd : Bool) (m L M N : ℕ) : Prop :=
  L+width odd m ≤ M ∧
    (N+markedWidth odd m ≤ L ∨
      (L+width odd m ≤ N ∧ N+markedWidth odd m ≤ M) ∨
      M+width odd m ≤ N)

instance (odd : Bool) (m L M N : ℕ) : Decidable (columnSeparation odd m L M N) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ (_ ∧ _) ∨ _)))

/-- The first two starts are those of the regular columns, in increasing order. -/
def triples (odd : Bool) (m K L M N i : ℕ) : Finset ℕ :=
  {K+L+i, K+M+sigma odd m i, K+N+tau odd m i}

theorem triple_card_sum {odd : Bool} {m K L M N i : ℕ}
    (hi : i < width odd m) (hSep : columnSeparation odd m L M N) :
    (triples odd m K L M N i).card=3 ∧
    ∑ x ∈ triples odd m K L M N i, x = 3*K+L+M+N+magic odd m := by
  obtain ⟨hσ,hτ,_,hmagic⟩ := indices hi
  change tau odd m i < markedWidth odd m at hτ
  obtain ⟨hL,hM⟩ := hSep
  have h₀ : K+L+i ≠ K+M+sigma odd m i := by omega
  have h₁ : K+L+i ≠ K+N+tau odd m i := by omega
  have h₂ : K+M+sigma odd m i ≠ K+N+tau odd m i := by omega
  simp only [triples,card_insert_of_notMem (by simp [h₀,h₁] :
     K+L+i ∉ ({K+M+sigma odd m i,K+N+tau odd m i} : Finset ℕ)),
    card_insert_of_notMem (by simp [h₂] : K+M+sigma odd m i ∉
      ({K+N+tau odd m i} : Finset ℕ)), card_singleton,
    sum_insert (by simp [h₀,h₁] : K+L+i ∉ ({K+M+sigma odd m i,K+N+tau odd m i} : Finset ℕ)),
    sum_insert (by simp [h₂] : K+M+sigma odd m i ∉
      ({K+N+tau odd m i} : Finset ℕ)), sum_singleton]
  exact ⟨trivial,by omega⟩

theorem disjoint_triples {odd : Bool} {m K L M N i j : ℕ}
    (hi : i < width odd m) (hj : j < width odd m) (hne : i ≠ j)
    (hSep : columnSeparation odd m L M N) :
    Disjoint (triples odd m K L M N i) (triples odd m K L M N j) := by
  obtain ⟨his,hit,_,_⟩ := indices hi
  obtain ⟨hjs,hjt,_,_⟩ := indices hj
  change tau odd m i < markedWidth odd m at hit
  change tau odd m j < markedWidth odd m at hjt
  obtain ⟨hL,hM⟩ := hSep
  have hσ : sigma odd m i ≠ sigma odd m j := fun he => hne (sigma_injective hi hj he)
  have hτ : tau odd m i ≠ tau odd m j := fun he => hne (tau_injective hi hj he)
  refine disjoint_left.mpr fun _ hx hy => ?_
  simp only [triples,mem_insert,mem_singleton] at hx hy
  rcases hx with he|he|he <;> rcases hy with he'|he'|he' <;> omega

end A047837

end

section

namespace A047837

open Finset

def tri (n : ℕ) : ℕ := n*(n+1)/2

/-- The active pool is the initial interval with a single possible replacement at its upper end. -/
def activePool (K h e : ℕ) : Finset ℕ :=
  if h=0 then Icc 1 K else insert (K+e) ((Icc 1 K).erase (K+e-h))

theorem mem_activePool {K h e x : ℕ} :
    x ∈ activePool K h e ↔
      (1 ≤ x ∧ x ≤ K ∧ (h=0 ∨ x ≠ K+e-h)) ∨ (h ≠ 0 ∧ x=K+e) := by
  by_cases he : h=0 <;> simp [activePool,he] <;> omega

theorem pool_positive {K h e x : ℕ} (hx : x ∈ activePool K h e) (hK : 1 ≤ K) :
    0 < x := by
  rcases mem_activePool.mp hx with hl|hr <;> omega

theorem pool_upper {K h e x : ℕ} (hx : x ∈ activePool K h e) : x ≤ K ∨ x=K+e := by
  rcases mem_activePool.mp hx with hl|hr
  · exact Or.inl hl.2.1
  · exact Or.inr hr.2

theorem pool_card {K h e : ℕ} (he : e ≤ h) (hep : h ≠ 0 → 0 < e) (hpos : 1 ≤ K+e-h) :
    (activePool K h e).card=K := by
  unfold activePool
  split_ifs with hh
  · rw [Nat.card_Icc]; omega
  have hold : K+e-h ∈ Icc 1 K := mem_Icc.mpr ⟨hpos,by omega⟩
  have hnew : K+e ∉ (Icc 1 K).erase (K+e-h) := by
    intro h
    have := (mem_Icc.mp (mem_of_mem_erase h)).2
    have := hep hh
    omega
  rw [card_insert_of_notMem hnew,card_erase_of_mem hold,Nat.card_Icc]
  omega

theorem tri_succ (k : ℕ) : tri (k+1) = tri k+k+1 := by
  unfold tri
  have he : (k+1)*(k+2) = k*(k+1)+2*(k+1) := by
    simp only [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [show k+1+1=k+2 by omega,he]
  omega

theorem sum_initial (K : ℕ) : (∑ x ∈ Icc 1 K,x) = tri K := by
  induction K with
  | zero => decide
  | succ k ih =>
      have h : Icc 1 (k+1)=insert (k+1) (Icc 1 k) := by
        ext x
        simp only [mem_Icc,mem_insert]
        omega
      rw [h,sum_insert (by simp : k+1∉Icc 1 k),ih,tri_succ]
      omega

theorem pool_sum {K h e : ℕ} (he : e ≤ h) (hep : h ≠ 0 → 0 < e) (hpos : 1 ≤ K+e-h) :
    (∑ x ∈ activePool K h e,x)=tri K+h := by
  unfold activePool
  split_ifs with hh
  · rw [hh,sum_initial,Nat.add_zero]
  have hold : K+e-h ∈ Icc 1 K := mem_Icc.mpr ⟨hpos,by omega⟩
  have hnew : K+e ∉ (Icc 1 K).erase (K+e-h) := by
    intro h
    have := (mem_Icc.mp (mem_of_mem_erase h)).2
    have := hep hh
    omega
  have hs := sum_erase_add (f := fun x : ℕ => x) (Icc 1 K) hold
  rw [sum_initial] at hs
  rw [sum_insert hnew]
  omega

theorem pool_subset_next {K K' h h' e e' : ℕ}
    (hsep : K+e < K'+e'-h') (he' : e' ≤ h') (hposK : 1 ≤ K) :
    activePool K h e ⊆ activePool K' h' e' := by
  intro x hx
  have hpos : 1 ≤ x := pool_positive hx hposK
  apply mem_activePool.mpr
  rcases pool_upper hx with hl|hr
  · exact Or.inl ⟨hpos,by omega,Or.inr (by omega)⟩
  · have hx' : x ≤ K' := by omega
    exact Or.inl ⟨hpos,hx',Or.inr (by omega)⟩

theorem mem_added_regular {K K' h h' e e' x : ℕ}
    (hx : K < x) (hx' : x ≤ K')
    (he : h=0 ∨ x ≠ K+e) (he' : h'=0 ∨ x ≠ K'+e'-h') :
    x ∈ activePool K' h' e' \ activePool K h e := by
  refine mem_sdiff.mpr ⟨mem_activePool.mpr (Or.inl ⟨by omega,hx',he'⟩),?_⟩
  intro h
  rcases mem_activePool.mp h with hl|hr <;> omega

end A047837

end

section

namespace A047837

open Finset

def clearOf (L w : ℕ) (skip : Option ℕ) (x : ℕ) : Prop :=
  x < L ∨ L+w ≤ x ∨ skip=some x

instance (L w : ℕ) (skip : Option ℕ) (x : ℕ) : Decidable (clearOf L w skip x) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def avoidsColumns (odd : Bool) (m L M N x : ℕ) : Prop :=
  clearOf L (width odd m) none x ∧
  clearOf M (width odd m) none x ∧
  clearOf N (markedWidth odd m) (if odd then none else some (N+m)) x

instance (odd : Bool) (m L M N x : ℕ) : Decidable (avoidsColumns odd m L M N x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def goodColumns (odd : Bool) (m D e v L M N : ℕ) : Prop :=
  1 ≤ L ∧ 1 ≤ M ∧ 1 ≤ N ∧
  L+width odd m ≤ D+1 ∧ M+width odd m ≤ D+1 ∧ N+markedWidth odd m ≤ D+1 ∧
  columnSeparation odd m L M N ∧
  avoidsColumns odd m L M N e ∧ avoidsColumns odd m L M N v

instance (odd : Bool) (m D e v L M N : ℕ) : Decidable (goodColumns odd m D e v L M N) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem in_column {L w x : ℕ} {skip : Option ℕ}
    (hl : L ≤ x) (hu : x < L+w) (hn : skip ≠ some x) : ¬clearOf L w skip x := by
  intro h
  rcases h with h|h|h
  · omega
  · omega
  · exact hn h

theorem triple_not_avoids {odd : Bool} {m K L M N i x : ℕ}
    (hi : i < width odd m) (hx : x∈triples odd m K L M N i) :
    ¬avoidsColumns odd m L M N (x-K) := by
  obtain ⟨hσ,hτ,hskip,_⟩ := indices hi
  change tau odd m i < markedWidth odd m at hτ
  intro ⟨hl,hm,hn⟩
  simp only [triples,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · have he : K+L+i-K=L+i := by omega
    rw [he] at hl
    exact in_column (Nat.le_add_right _ _) (by omega) (by simp) hl
  · have he : K+M+sigma odd m i-K=M+sigma odd m i := by omega
    rw [he] at hm
    exact in_column (Nat.le_add_right _ _) (by omega) (by simp) hm
  · have he : K+N+tau odd m i-K=N+tau odd m i := by omega
    rw [he] at hn
    have hs : (if odd then none else some (N+m)) ≠ some (N+tau odd m i) := by
      cases odd with
      | false =>
        simp only [Bool.false_eq_true,false_or] at hskip
        simpa using Ne.symm hskip
      | true => simp
    exact in_column (Nat.le_add_right _ _) (by omega) hs hn

theorem triple_mem_added {odd : Bool} {m K K' h h' e e' L M N i x : ℕ}
    (hi : i < width odd m)
    (hcols : goodColumns odd m (K'-K) e (if h'=0 then 0 else K'+e'-h'-K) L M N)
    (hx : x∈triples odd m K L M N i) :
    x ∈ activePool K' h' e' \ activePool K h e := by
  obtain ⟨hl,hm,hn,h₀,h₁,h₂,_,he,hv⟩ := hcols
  obtain ⟨hσ,hτ,_,_⟩ := indices hi
  change tau odd m i < markedWidth odd m at hτ
  have ⟨hx₀,hx₁⟩ : K < x ∧ x ≤ K' := by
    simp only [triples,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have ha := triple_not_avoids hi hx
  apply mem_added_regular hx₀ hx₁
  · exact Or.inr (fun eq => ha (by rw [eq]; simpa using he))
  · by_cases hz : h'=0
    · exact Or.inl hz
    · exact Or.inr (fun eq => ha (by rw [eq]; simpa [hz] using hv))

end A047837

end

section

open Finset

namespace A047837.Mode

def odd : Mode → Bool
  | .zero => true
  | .plus | .minus => false

def pool (mode : Mode) (m : ℕ) : Finset ℕ :=
  activePool (mode.capacity m) (mode.slack m) (mode.bump m)

def removedOffset (mode : Mode) (m : ℕ) : ℕ :=
  if mode.slack (m+1) = 0 then 0
  else mode.capacity (m+1) + mode.bump (m+1) - mode.slack (m+1) - mode.capacity m

def ValidStep (mode : Mode) (m L M N : ℕ) (X : Finset ℕ) : Prop :=
  let K := mode.capacity m
  let K' := mode.capacity (m+1)
  let S := mode.goal m
  let S' := mode.goal (m+1)
  K+mode.bump m < K'+mode.bump (m+1)-mode.slack (m+1) ∧
  goodColumns mode.odd m (K'-K) (mode.bump m) (mode.removedOffset m) L M N ∧
  S+3*K+L+M+N+magic mode.odd m = S' ∧
  X.card = mode.lo m+2 ∧
  (∑ x ∈ X, x) = S' ∧
  X ⊆ mode.pool (m+1) \ mode.pool m ∧
  ∀ x ∈ X, avoidsColumns mode.odd m L M N (x-K)

end A047837.Mode

end

section

namespace A047837

open Finset

theorem partition_step {r n S S' delta : ℕ} {old extra : Finset ℕ}
    (hr : r ≤ n) (h : Partition r n old S) (hSum : S + delta = S')
    (holdextra : Disjoint old extra)
    (hextraCard : extra.card = 3*(n-r+1) + 2*r+3)
    (hextraSum : ∑ x ∈ extra, x = (n-r+1)*delta + 2*S')
    (triples : ℕ → Finset ℕ)
    (htriples : ∀ k ∈ Icc r n,
      triples k ⊆ extra ∧ (triples k).card=3 ∧ ∑ x ∈ triples k, x=delta)
    (hdistinct : (↑(Icc r n) : Set ℕ).Pairwise (fun i j => Disjoint (triples i) (triples j)))
    (chosen : Finset ℕ) (hchosen : chosen ⊆ extra)
    (hchosenCard : chosen.card = r+2) (hchosenSum : ∑ x ∈ chosen, x = S')
    (hcdisj : Disjoint ((Icc r n).biUnion triples) chosen) :
    Partition (r+1) (n+3) (old ∪ extra) S' := by
  obtain ⟨rows,hrows,hpair⟩ := h
  let added := (Icc r n).biUnion triples
  let used := added ∪ chosen
  let remaining := extra \ used
  have hadd : added ⊆ extra := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    exact (htriples k hk).1 hx
  have hused : used ⊆ extra := union_subset hadd hchosen
  have haddedCard : added.card=3*(n-r+1) := by
    dsimp [added]
    rw [card_biUnion hdistinct]
    rw [sum_congr rfl (fun k hk => (htriples k hk).2.1), sum_const, nsmul_eq_mul, Nat.card_Icc]
    rw [Nat.mul_comm, show n+1-r=n-r+1 by omega]
    rfl
  have haddedSum : ∑ x ∈ added,x = (n-r+1)*delta := by
    dsimp [added]
    rw [sum_biUnion hdistinct]
    rw [sum_congr rfl (fun k hk => (htriples k hk).2.2), sum_const, nsmul_eq_mul, Nat.card_Icc]
    rw [show n+1-r=n-r+1 by omega]
    rfl
  have hremainingCard : remaining.card=r+1 := by
    dsimp [remaining,used]
    rw [card_sdiff_of_subset hused,card_union_of_disjoint hcdisj,haddedCard,hchosenCard,hextraCard]
    omega
  have hremainingSum : ∑ x ∈ remaining,x = S' := by
    have he : (∑ x ∈ remaining, x) + (∑ x ∈ used, x) = ∑ x ∈ extra,x :=
      sum_sdiff hused
    have hu : (∑ x ∈ used, x) = (n-r+1)*delta+S' := by
      change (∑ x ∈ added ∪ chosen,x) = _
      rw [sum_union hcdisj,haddedSum,hchosenSum]
    rw [hu,hextraSum] at he
    omega
  have hremaining : remaining ⊆ extra := sdiff_subset
  have hremused : Disjoint remaining used := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 hy)
  have hin {k} (hk : k ∈ Icc (r+1) (n+3)) (h₀ : k ≠ r+1) (h₁ : k ≠ r+2) :
      k-3 ∈ Icc r n := by
    rw [mem_Icc] at hk ⊢
    omega
  have htadd {k} (hk : k ∈ Icc r n) : triples k ⊆ added := by
    intro x hx
    exact mem_biUnion.mpr ⟨k,hk,hx⟩
  have hrt {i j} (hi : i ∈ Icc r n) (hj : j ∈ Icc r n) :
      Disjoint (rows i) (triples j) :=
    holdextra.mono (hrows _ hi).1 (htriples _ hj).1
  have hrc {i} (hi : i ∈ Icc r n) : Disjoint (rows i) chosen :=
    holdextra.mono (hrows _ hi).1 hchosen
  have hrr {i} (hi : i ∈ Icc r n) : Disjoint (rows i) remaining :=
    holdextra.mono (hrows _ hi).1 hremaining
  have htc {i} (hi : i ∈ Icc r n) : Disjoint (triples i) chosen :=
    hcdisj.mono_left (htadd hi)
  have htr {i} (hi : i ∈ Icc r n) : Disjoint (triples i) remaining :=
    hremused.symm.mono_left (subset_union_left.trans' (htadd hi))
  have hcr : Disjoint chosen remaining := hremused.symm.mono_left subset_union_right
  let next (k : ℕ) : Finset ℕ :=
    if k=r+1 then remaining else if k=r+2 then chosen else rows (k-3) ∪ triples (k-3)
  refine ⟨next,?_,?_⟩
  · intro k hk
    by_cases h₀ : k=r+1
    · rw [show next k = remaining from if_pos h₀,h₀]
      exact ⟨hremaining.trans subset_union_right,hremainingCard,hremainingSum⟩
    by_cases h₁ : k=r+2
    · rw [show next k = chosen from (if_neg h₀).trans (if_pos h₁),h₁]
      exact ⟨hchosen.trans subset_union_right,hchosenCard,hchosenSum⟩
    have hi := hin hk h₀ h₁
    simp only [next,if_neg h₀,if_neg h₁]
    obtain ⟨hrSub,hrCard,hrSum⟩ := hrows _ hi
    obtain ⟨htSub,htCard,htSum⟩ := htriples _ hi
    refine ⟨union_subset (hrSub.trans subset_union_left) (htSub.trans subset_union_right),?_,?_⟩
    · rw [card_union_of_disjoint (hrt hi hi),hrCard,htCard]
      have := (mem_Icc.mp hi).1
      have := (mem_Icc.mp hk).1
      omega
    · rw [sum_union (hrt hi hi),hrSum,htSum,hSum]
  · intro i hi j hj hNe
    change i ∈ Icc (r+1) (n+3) at hi
    change j ∈ Icc (r+1) (n+3) at hj
    by_cases hi₀ : i=r+1 <;> by_cases hj₀ : j=r+1
    · exact (hNe (hi₀.trans hj₀.symm)).elim
    · by_cases hj₁ : j=r+2
      · simpa [next,hi₀,hj₁] using hcr.symm
      · have hj' := hin hj hj₀ hj₁
        simpa only [next,if_pos hi₀,if_neg hj₀,if_neg hj₁,disjoint_union_right] using
          And.intro (hrr hj').symm (htr hj').symm
    · by_cases hi₁ : i=r+2
      · simpa [next,hi₁,hj₀] using hcr
      · have hi' := hin hi hi₀ hi₁
        simpa only [next,if_pos hj₀,if_neg hi₀,if_neg hi₁,disjoint_union_left] using
          And.intro (hrr hi') (htr hi')
    · by_cases hi₁ : i=r+2 <;> by_cases hj₁ : j=r+2
      · exact (hNe (hi₁.trans hj₁.symm)).elim
      · have hj' := hin hj hj₀ hj₁
        simpa only [next,if_neg hi₀,if_neg hj₀,if_pos hi₁,if_neg hj₁,disjoint_union_right] using
          And.intro (hrc hj').symm (htc hj').symm
      · have hi' := hin hi hi₀ hi₁
        simpa only [next,if_neg hi₀,if_neg hj₀,if_neg hi₁,if_pos hj₁,disjoint_union_left] using
          And.intro (hrc hi') (htc hi')
      · have hi' := hin hi hi₀ hi₁
        have hj' := hin hj hj₀ hj₁
        have h' : i-3 ≠ j-3 := by
          have := (mem_Icc.mp hi).1
          have := (mem_Icc.mp hj).1
          omega
        simpa only [next,if_neg hi₀,if_neg hj₀,if_neg hi₁,if_neg hj₁,
          disjoint_union_left,disjoint_union_right] using
            And.intro (And.intro (hpair hi' hj' h') (hrt hj' hi').symm)
              (And.intro (hrt hi' hj') (hdistinct hi' hj' h'))

end A047837

end

section

open Finset
open OMA.S_oeis_a047837
open scoped BigOperators

namespace A047837

private theorem t_succ (n : ℕ) : t (n+1) = t n+(n+1) := by
  rw [t_sum (n+1), sum_range_succ, ← t_sum n]

private theorem le_t (n : ℕ) : n ≤ t n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [t_succ]
    omega

private def offset (e j : ℕ) : ℕ :=
  j + if 0 < e ∧ e ≤ j then 1 else 0

private theorem offset_ge (e j : ℕ) : j ≤ offset e j := by
  unfold offset
  omega

private theorem offset_le (e j : ℕ) : offset e j ≤ j+1 := by
  unfold offset
  split <;> omega

private theorem offset_strict (e : ℕ) : StrictMono (offset e) := by
  intro i j h
  unfold offset
  split_ifs with hi hj hj
  · omega
  · exact False.elim (hj ⟨hi.1, by omega⟩)
  · omega
  · omega

private theorem offset_ne {e j : ℕ} (hj : 1 ≤ j) : offset e j ≠ e := by
  unfold offset
  split_ifs with h
  · omega
  · by_contra he
    apply h
    omega

private def base (R k : ℕ) : ℕ := t (R-1) - t (k-1)

private def filler (K e R k j : ℕ) : ℕ := K + offset e (base R k+j+1)

private def fillers (K e R k : ℕ) : Finset ℕ :=
  (range (k-1)).image (filler K e R k)

private def fillerSum (K e R k : ℕ) : ℕ :=
  ∑ j ∈ range (k-1), filler K e R k j

private theorem filler_mono (K e R k : ℕ) : StrictMono (filler K e R k) := by
  intro i j hij
  unfold filler
  exact Nat.add_lt_add_left (offset_strict e (by omega)) K

private theorem filler_card (K e R k : ℕ) : (fillers K e R k).card = k-1 := by
  rw [fillers, card_image_of_injective _ (filler_mono K e R k).injective, card_range]

private theorem filler_sum (K e R k : ℕ) : ∑ x ∈ fillers K e R k, x = fillerSum K e R k := by
  unfold fillers fillerSum
  exact sum_image (filler_mono K e R k).injective.injOn

private theorem base_succ {R k : ℕ} (hk : 1 ≤ k) (h : k+1 ≤ R) :
    base R k = base R (k+1) + k := by
  have h1 : t k ≤ t (R-1) := t_mono (by omega)
  have h2 : t k = t (k-1)+k := by
    have h' : k-1+1 = k := by omega
    have he := t_succ (k-1)
    rw [h'] at he
    exact he
  simp only [base,Nat.add_sub_cancel]
  omega

private theorem fillerSum_increasing {K e R k : ℕ}
    (hK : R^2 ≤ K) (hk : 1 ≤ k) (h : k+1 ≤ R) :
    fillerSum K e R k < fillerSum K e R (k+1) := by
  have hb := base_succ hk h
  have hsum : (∑ j ∈ range (k-1), filler K e R k j) ≤
      (∑ j ∈ range (k-1), filler K e R (k+1) j) + (k-1)*(k+1) := by
    have hpoint j : filler K e R k j ≤ filler K e R (k+1) j + (k+1) := by
      have hleft := offset_le e (base R k+j+1)
      have hright := offset_ge e (base R (k+1)+j+1)
      unfold filler
      omega
    calc
      _ ≤ ∑ j ∈ range (k-1), (filler K e R (k+1) j+(k+1)) :=
        sum_le_sum fun j _ => hpoint j
      _ = _ := by simp [sum_add_distrib]
  have hev : fillerSum K e R (k+1) =
      (∑ j ∈ range (k-1), filler K e R (k+1) j) + filler K e R (k+1) (k-1) := by
    unfold fillerSum
    simp only [Nat.add_sub_cancel]
    rw [← sum_range_succ]
    congr 2
    omega
  have hlast : K+1 ≤ filler K e R (k+1) (k-1) := by
    unfold filler
    have he := offset_ge e (base R (k+1)+(k-1)+1)
    omega
  have hsize : (k-1)*(k+1) ≤ K := by
    have hmul : (k-1)*(k+1) ≤ k*k := by
      have hq : k-1+1 = k := by omega
      have hq' := congrArg (fun z : ℕ => z*z) hq
      nlinarith
    exact hmul.trans <| (Nat.mul_le_mul (by omega : k ≤ R) (by omega : k ≤ R)).trans (by simpa [pow_two] using hK)
  unfold fillerSum at hsum ⊢
  change (∑ j ∈ range (k-1), filler K e R k j) < fillerSum K e R (k+1)
  omega

private theorem fillerSum_mono {K e R : ℕ} (hK : R^2 ≤ K) :
    StrictMonoOn (fillerSum K e R) (Set.Icc 1 R) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
  intro k _ hk hk'
  exact fillerSum_increasing hK hk.1 hk'.2

private theorem filler_below {K e R k x : ℕ} (hk : 1 ≤ k) (hR : k ≤ R)
    (hx : x ∈ fillers K e R k) : K < x ∧ x ≤ K+t (R-1)+1 ∧ x ≠ K+e := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp hj
  have h1 : t (k-1) ≤ t (R-1) := t_mono (by omega)
  have h2 := le_t (k-1)
  have h3 : base R k+j+1 ≤ t (R-1) := by unfold base; omega
  have a := offset_ge e (base R k+j+1)
  have b := offset_le e (base R k+j+1)
  have d := offset_ne (e := e) (j := base R k+j+1) (by omega)
  unfold filler
  omega

private theorem disjoint_fillers {K e R i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ R) (hij : i < j) :
    Disjoint (fillers K e R i) (fillers K e R j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  have hu' := mem_range.mp hu
  have hv' := mem_range.mp hv
  have hb : base R j+(j-1) ≤ base R i := by
    have t1 : t (i-1) ≤ t (j-2) := t_mono (by omega)
    have t2 : t (j-1) ≤ t (R-1) := t_mono (by omega)
    have h : j-2+1 = j-1 := by omega
    have te := t_succ (j-2)
    rw [h] at te
    unfold base
    omega
  have hEq : base R j+v+1 = base R i+u+1 := by
    unfold filler at he
    exact (offset_strict e).injective (Nat.add_left_cancel he)
  omega

private theorem max_filler_sum (K e R : ℕ) :
    fillerSum K e R R ≤ (R-1)*K + t (R-1) + (R-1) := by
  have hbase : base R R = 0 := Nat.sub_self _
  unfold fillerSum
  calc
    _ ≤ ∑ j ∈ range (R-1), (K+(j+1)+1) := by
      apply sum_le_sum
      intro j _
      unfold filler
      rw [hbase, zero_add]
      have h := offset_le e (j+1)
      omega
    _ = (∑ j ∈ range (R-1), K) + (∑ j ∈ range (R-1), (j+1)) +
        (∑ j ∈ range (R-1), (1 : ℕ)) := by
      simp only [← sum_add_distrib]
    _ = _ := by rw [← t_sum]; simp

private theorem fillSum_room {K e R S k : ℕ} (hK : R^2 ≤ K) (hS : R*K+R^2 < S)
    (hk : 1 ≤ k) (hkR : k ≤ R) :
    fillerSum K e R k + (K+t (R-1)+1) < S := by
  have hmax : fillerSum K e R k ≤ fillerSum K e R R :=
    (fillerSum_mono hK).monotoneOn ⟨hk,hkR⟩ ⟨by omega, le_rfl⟩ hkR
  have hsum := max_filler_sum K e R
  have t2 : t (R-1)*2 = (R-1)*R := by
    have h := Nat.div_mul_cancel (Nat.even_mul_succ_self (R-1)).two_dvd
    change t (R-1)*2 = (R-1)*(R-1+1) at h
    rwa [show R-1+1=R by omega] at h
  have hsum2 : ((R-1)*K+t (R-1)+(R-1)) + (K+t (R-1)+1) = R*K+R^2 := by
    have hR : R-1+1 = R := by omega
    have hRK : (R-1)*K+K = R*K := by
      nth_rw 2 [← hR]
      rw [Nat.add_mul, Nat.one_mul]
    have hRR : (R-1)*R+R = R^2 := by
      rw [pow_two]
      nth_rw 4 [← hR]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

private def lastEntry (K e R S k : ℕ) : ℕ := S - fillerSum K e R k

private theorem last_above {K e R S k : ℕ} (hK : R^2 ≤ K) (hS : R*K+R^2 < S)
    (hk : 1 ≤ k) (hkR : k ≤ R) :
    K+t (R-1)+1 < lastEntry K e R S k := by
  have := fillSum_room (e := e) hK hS hk hkR
  unfold lastEntry
  omega

private def smallRow (K e R S k : ℕ) : Finset ℕ :=
  insert (lastEntry K e R S k) (fillers K e R k)


private theorem smallRow_card_sum {K e R S k : ℕ} (hK : R^2 ≤ K) (hS : R*K+R^2 < S)
    (hk : 1 ≤ k) (hkR : k ≤ R) :
    (smallRow K e R S k).card = k ∧ ∑ x ∈ smallRow K e R S k, x = S := by
  have hb := last_above (e := e) hK hS hk hkR
  have hnot : lastEntry K e R S k ∉ fillers K e R k :=
    fun hm => (not_le_of_gt hb) (filler_below hk hkR hm).2.1
  unfold smallRow
  constructor
  · rw [card_insert_of_notMem hnot, filler_card]
    omega
  · rw [sum_insert hnot, filler_sum]
    have hh := fillSum_room (e := e) hK hS hk hkR
    unfold lastEntry
    omega

private theorem shortRow_large {K e R S k x : ℕ} (hK : R^2 ≤ K) (hS : R*K+R^2 < S)
    (he : e ≤ t (R-1)+1) (hk : 1 ≤ k) (hkR : k ≤ R) (hx : x ∈ smallRow K e R S k) :
    K < x ∧ x ≠ K+e := by
  have hb := last_above (e := e) hK hS hk hkR
  simp only [smallRow,mem_insert] at hx
  rcases hx with rfl | hx
  · omega
  · have hh := filler_below hk hkR hx
    exact ⟨hh.1,hh.2.2⟩

private theorem disjoint_smallRow {K e R S i j : ℕ} (hK : R^2 ≤ K) (hS : R*K+R^2 < S)
    (hi : 1 ≤ i) (hj : j ≤ R) (hij : i < j) :
    Disjoint (smallRow K e R S i) (smallRow K e R S j) := by
  have hiR : i ≤ R := by omega
  have hj1 : 1 ≤ j := by omega
  have hlarge_i := last_above (e := e) hK hS hi hiR
  have hlarge_j := last_above (e := e) hK hS hj1 hj
  have hlast : lastEntry K e R S j < lastEntry K e R S i := by
    have := (fillerSum_mono (e := e) hK) ⟨hi,hiR⟩ ⟨hj1,hj⟩ hij
    unfold lastEntry at *
    omega
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  simp only [smallRow,mem_insert] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · omega
  · rw [hx] at hy
    exact (not_le_of_gt hlarge_i) (filler_below hj1 hj hy).2.1
  · rw [hy] at hx
    exact (not_le_of_gt hlarge_j) (filler_below hi hiR hx).2.1
  · exact Finset.disjoint_left.mp (disjoint_fillers hi hj hij) hx hy

theorem honaker_of_rows (n S : ℕ) (rows : ℕ → Finset ℕ)
    (h : ∀ k ∈ Icc 1 n, (∀ x ∈ rows k, 0 < x) ∧ (rows k).card = k ∧ ∑ x ∈ rows k, x = S)
    (hd : (↑(Icc 1 n) : Set ℕ).Pairwise (fun i j => Disjoint (rows i) (rows j))) :
    IsHonakerSum n S := by
  classical
  have hk (i : Fin n) : i.val+1 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  let E (i : Fin n) : Fin (i.val+1) ↪o ℕ :=
    (rows (i.val+1)).orderEmbOfFin (h _ (hk i)).2.1
  have hm (i : Fin n) (j : Fin (i.val+1)) : E i j ∈ rows (i.val+1) :=
    Finset.orderEmbOfFin_mem _ _ _
  refine ⟨fun i j => E i j, fun i j => (h _ (hk i)).1 _ (hm i j), ?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    by_cases heq : i = j
    · subst j
      have hu : u = v := (E i).injective he
      subst v
      rfl
    · exfalso
      have hval : (i.val+1) ≠ (j.val+1) :=
        fun e => heq (Fin.ext (by omega))
      have h' := hd (hk i) (hk j) hval
      have he' : E i u = E j v := he
      exact Finset.disjoint_left.mp h' (hm i u) (he' ▸ hm j v)
  · intro i
    have hp := (h _ (hk i)).2
    calc
      (∑ j, E i j) = ∑ x ∈ rows (i.val+1), x := by
        conv_rhs => rw [← (rows (i.val+1)).map_orderEmbOfFin_univ hp.1]
        rw [Finset.sum_map]
        rfl
      _ = S := hp.2

theorem complete_short_rows {lo n K e S : ℕ} {pool : Finset ℕ}
    (hlo : 1 ≤ lo) (hln : lo ≤ n)
    (hp : ∀ x ∈ pool, 0 < x)
    (hpool : pool ⊆ Icc 1 K ∪ {K+e})
    (hK : (lo-1)^2 ≤ K) (hS : (lo-1)*K+(lo-1)^2 < S)
    (he : e ≤ t ((lo-1)-1)+1)
    (h : Partition lo n pool S) : IsHonakerSum n S := by
  obtain ⟨rows,H,Hd⟩ := h
  let R := lo-1
  let out (k : ℕ) := if k ≤ R then smallRow K e R S k else rows k
  have act (k : ℕ) (hR : ¬k ≤ R) (hn : k ≤ n) : k ∈ Icc lo n := by
    apply mem_Icc.mpr
    dsimp [R] at hR
    omega
  have shpos (k : ℕ) (hk : 1 ≤ k) (hR : k ≤ R) (x : ℕ) (hx : x ∈ smallRow K e R S k) :
      0 < x := by
    have hh := shortRow_large hK hS he hk hR hx
    omega
  have cross (i j : ℕ) (hi : 1 ≤ i) (hiR : i ≤ R) (hj : ¬j ≤ R) (hjn : j ≤ n) :
      Disjoint (smallRow K e R S i) (rows j) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hl := shortRow_large hK hS he hi hiR hx
    have hh := hpool ((H j (act j hj hjn)).1 hy)
    simp only [mem_union,mem_Icc,mem_singleton] at hh
    omega
  apply honaker_of_rows n S out
  · intro k hk
    obtain ⟨hk₀,hkn⟩ := mem_Icc.mp hk
    by_cases hb : k ≤ R
    · simp only [out, if_pos hb]
      obtain ⟨hcard,hsum⟩ := smallRow_card_sum (e := e) hK hS hk₀ hb
      exact ⟨shpos k hk₀ hb,hcard,hsum⟩
    · simp only [out,if_neg hb]
      obtain ⟨hs,hcard,hsum⟩ := H k (act k hb hkn)
      exact ⟨fun x hx => hp x (hs hx),hcard,hsum⟩
  · intro i hi j hj hne
    obtain ⟨hi₀,hin⟩ := mem_Icc.mp hi
    obtain ⟨hj₀,hjn⟩ := mem_Icc.mp hj
    by_cases hiR : i ≤ R <;> by_cases hjR : j ≤ R
    · simp only [out,if_pos hiR,if_pos hjR]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact disjoint_smallRow hK hS hi₀ hjR hlt
      · exact (disjoint_smallRow hK hS hj₀ hiR hgt).symm
    · simpa only [out,if_pos hiR,if_neg hjR] using cross i j hi₀ hiR hjR hjn
    · simpa only [out,if_neg hiR,if_pos hjR] using (cross j i hj₀ hjR hiR hin).symm
    · simpa only [out,if_neg hiR,if_neg hjR] using Hd (act i hiR hin) (act j hjR hjn) hne

end A047837

end

section

open Finset
open OMA.S_oeis_a047837

namespace A047837.Mode

private theorem capacity_pos (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    1 ≤ mode.capacity m :=
  (mode.count_pos m hm).trans_le (mode.count_le_capacity m hm)

theorem card_pool (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    (mode.pool m).card = mode.capacity m :=
  pool_card (mode.bump_le m) (fun h => mode.bump_pos m (Nat.pos_of_ne_zero h))
    (mode.removal_pos m hm)

theorem sum_pool (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    (∑ x ∈ mode.pool m, x) = mode.count m*mode.goal m := by
  have h := pool_sum (mode.bump_le m) (fun h => mode.bump_pos m (Nat.pos_of_ne_zero h))
    (mode.removal_pos m hm)
  change (∑ x ∈ mode.pool m, x) = t (mode.capacity m)+mode.slack m at h
  rw [h, mode.goal_total m hm]

theorem width_eq_count (mode : Mode) (m : ℕ) : width mode.odd m = mode.count m := by
  cases mode <;> rfl

theorem advance {mode : Mode} {m L M N : ℕ} {X : Finset ℕ}
    (hm : mode.base ≤ m) (hv : mode.ValidStep m L M N X)
    (h : Partition (mode.lo m) (mode.hi m) (mode.pool m) (mode.goal m)) :
    Partition (mode.lo (m+1)) (mode.hi (m+1)) (mode.pool (m+1)) (mode.goal (m+1)) := by
  dsimp only [ValidStep] at hv
  obtain ⟨hsep,hcols,hsum,hcard,hXsum,hX,havoid⟩ := hv
  have hm' : mode.base ≤ m+1 := by omega
  let extra := mode.pool (m+1) \ mode.pool m
  let delta := 3*mode.capacity m+L+M+N+magic mode.odd m
  have hstepSum : mode.goal m+delta = mode.goal (m+1) := by
    dsimp [delta]
    omega
  have hsub : mode.pool m ⊆ mode.pool (m+1) :=
    pool_subset_next hsep (mode.bump_le (m+1)) (mode.capacity_pos m hm)
  have hdis : Disjoint (mode.pool m) extra := by
    apply Finset.disjoint_left.mpr
    intro x hp hx
    exact (mem_sdiff.mp hx).2 hp
  have htotal : mode.pool m ∪ extra = mode.pool (m+1) := by
    ext x
    simp only [extra, mem_union, mem_sdiff]
    by_cases hx : x ∈ mode.pool m
    · simp [hx,hsub hx]
    · simp [hx]
  have hextraCard : extra.card = 3*(mode.hi m-mode.lo m+1)+2*mode.lo m+3 := by
    dsimp only [extra]
    rw [card_sdiff_of_subset hsub, mode.card_pool _ hm', mode.card_pool _ hm,
      mode.capacity_succ m hm, mode.count_eq m hm]
    omega
  have hextraSum : (∑ x ∈ extra, x) = (mode.hi m-mode.lo m+1)*delta+2*mode.goal (m+1) := by
    have hsum := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
    change (∑ x ∈ extra, x)+(∑ x ∈ mode.pool m, x) = ∑ x ∈ mode.pool (m+1), x at hsum
    rw [mode.sum_pool m hm, mode.sum_pool (m+1) hm', mode.count_succ m, ← hstepSum,
      Nat.add_mul, Nat.mul_add (mode.count m)] at hsum
    rw [← hstepSum, mode.count_eq m hm]
    omega
  let cols (k : ℕ) := triples mode.odd m (mode.capacity m) L M N (k-mode.lo m)
  have index_lt (k : ℕ) (hk : k ∈ Icc (mode.lo m) (mode.hi m)) :
      k-mode.lo m < width mode.odd m := by
    rw [mode.width_eq_count m, ← mode.count_eq m hm]
    have := mem_Icc.mp hk
    omega
  have hColSep : columnSeparation mode.odd m L M N := hcols.2.2.2.2.2.2.1
  have hcolsData : ∀ k ∈ Icc (mode.lo m) (mode.hi m),
      cols k ⊆ extra ∧ (cols k).card = 3 ∧ ∑ x ∈ cols k, x = delta := by
    intro k hk
    have hk' := index_lt k hk
    refine ⟨?_,triple_card_sum hk' hColSep⟩
    intro x hx
    exact triple_mem_added hk' hcols hx
  have hcolsDistinct :
      (↑(Icc (mode.lo m) (mode.hi m)) : Set ℕ).Pairwise (fun i j => Disjoint (cols i) (cols j)) := by
    intro i hi j hj hneq
    have hineq : i-mode.lo m ≠ j-mode.lo m := by
      have h₁ := (mem_Icc.mp hi).1
      have h₂ := (mem_Icc.mp hj).1
      omega
    exact disjoint_triples (index_lt i hi) (index_lt j hj) hineq hColSep
  have hXcols : Disjoint ((Icc (mode.lo m) (mode.hi m)).biUnion cols) X := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    exact triple_not_avoids (index_lt k hk) hx (havoid x hy)
  have step := partition_step (mode.lo_le_hi m hm) h hstepSum hdis hextraCard hextraSum
    cols hcolsData hcolsDistinct X hX hcard hXsum hXcols
  rwa [htotal, ← mode.lo_succ m, ← mode.hi_succ m hm] at step

theorem initial (mode : Mode) :
    Partition (mode.lo mode.base) (mode.hi mode.base) (mode.pool mode.base) (mode.goal mode.base) := by
  cases mode with
  | zero =>
    change Partition 1 1 (activePool 1 0 0) 1
    refine ⟨fun _ => {1}, ?_, ?_⟩
    · intro k hk
      have he : k = 1 := by have := mem_Icc.mp hk; omega
      subst k
      decide
    · intro i hi j hj hn
      have h₁ := mem_Icc.mp hi
      have h₂ := mem_Icc.mp hj
      omega
  | plus =>
    change Partition 2 3 (activePool 5 1 1) 8
    let rows (k : ℕ) : Finset ℕ := if k = 2 then {2,6} else {1,3,4}
    refine ⟨rows, ?_, ?_⟩
    · intro k hk
      obtain ⟨hle,hge⟩ := mem_Icc.mp hk
      interval_cases k <;> decide
    · intro i hi j hj hn
      obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
      obtain ⟨hjl,hju⟩ := mem_Icc.mp hj
      interval_cases i <;> interval_cases j <;> first | contradiction | decide
  | minus =>
    change Partition 1 2 (activePool 3 0 0) 3
    let rows (k : ℕ) : Finset ℕ := if k = 1 then {3} else {1,2}
    refine ⟨rows, ?_, ?_⟩
    · intro k hk
      obtain ⟨hle,hge⟩ := mem_Icc.mp hk
      interval_cases k <;> decide
    · intro i hi j hj hn
      obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
      obtain ⟨hjl,hju⟩ := mem_Icc.mp hj
      interval_cases i <;> interval_cases j <;> first | contradiction | decide

theorem all_partitions
    (step : ∀ (mode : Mode) (m : ℕ), mode.base ≤ m → ∃ L M N X, mode.ValidStep m L M N X)
    (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) :
    Partition (mode.lo m) (mode.hi m) (mode.pool m) (mode.goal m) := by
  induction m, hm using Nat.le_induction with
  | base => exact mode.initial
  | succ m hm ih =>
    obtain ⟨L,M,N,X,h⟩ := step mode m hm
    exact advance hm h ih

theorem solution_of_steps
    (step : ∀ (mode : Mode) (m : ℕ), mode.base ≤ m → ∃ L M N X, mode.ValidStep m L M N X) :
    type_of% @OMA.S_oeis_a047837.main := by
  apply solution_of_optimal
  intro n hn
  obtain ⟨mode,m,hm,rfl⟩ := cover n (by omega)
  rw [← mode.goal_eq_optimal m hm]
  apply complete_short_rows (mode.lo_pos m hm) (mode.lo_le_hi m hm) ?_ ?_
    (mode.short_capacity m hm) (mode.short_room m hm) (mode.short_bump m hm)
    (all_partitions step mode m hm)
  · exact fun x hx => pool_positive hx (mode.capacity_pos m hm)
  · intro x hx
    have ht := pool_upper hx
    have hp := pool_positive hx (mode.capacity_pos m hm)
    simp only [mem_union,mem_Icc,mem_singleton]
    omega

end A047837.Mode

end

section

namespace A047837.Mode

structure SmallLayout where
  L : ℕ
  M : ℕ
  N : ℕ
  entries : List ℕ
  deriving Inhabited

private def zeroRow0 : SmallLayout := ⟨2, 4, 5, [2, 4, 9]⟩
private def zeroRow1 : SmallLayout := ⟨3, 6, 11, [10, 11, 19, 25]⟩
private def zeroRow2 : SmallLayout := ⟨4, 10, 15, [26, 27, 28, 46, 48]⟩
private def zeroRow3 : SmallLayout := ⟨5, 13, 20, [50, 52, 53, 61, 76, 77]⟩
private def zeroRow4 : SmallLayout := ⟨6, 16, 25, [83, 84, 85, 86, 96, 118, 119]⟩
private def zeroRow5 : SmallLayout := ⟨7, 18, 31, [123, 124, 125, 126, 127, 151, 164, 165]⟩
private def zeroRow6 : SmallLayout := ⟨8, 22, 35, [171, 172, 173, 174, 175, 176, 217, 218, 219]⟩
private def zeroRow7 : SmallLayout := ⟨9, 25, 40, [226, 227, 228, 229, 231, 232, 249, 280, 281, 282]⟩
private def zeroRow8 : SmallLayout := ⟨10, 28, 45, [292, 293, 294, 295, 296, 297, 298, 316, 351, 353, 354]⟩
private def zeroRow9 : SmallLayout := ⟨11, 31, 50, [364, 365, 366, 367, 368, 369, 370, 371, 391, 435, 437, 438]⟩
private def zeroRow10 : SmallLayout := ⟨12, 34, 55, [442, 443, 445, 446, 447, 448, 449, 450, 451, 517, 518, 519, 520]⟩
private def zeroRow11 : SmallLayout := ⟨13, 37, 60, [530, 531, 532, 533, 534, 535, 536, 537, 538, 565, 612, 613, 614, 615]⟩
private def zeroRow12 : SmallLayout := ⟨14, 40, 65, [628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 664, 715, 716, 717, 718]⟩
private def zeroRow13 : SmallLayout := ⟨15, 43, 70, [733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 771, 828, 829, 831, 832]⟩
private def zeroRow14 : SmallLayout := ⟨16, 46, 75, [842, 843, 844, 845, 846, 847, 849, 850, 851, 852, 853, 854, 945, 946, 947, 948, 949]⟩
private def zeroRow15 : SmallLayout := ⟨17, 49, 80, [964, 965, 966, 967, 968, 969, 970, 971, 973, 974, 975, 976, 977, 1072, 1073, 1074, 1075, 1076]⟩
private def zeroRow16 : SmallLayout := ⟨18, 52, 85, [1091, 1092, 1093, 1094, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1140, 1207, 1208, 1209, 1210, 1211]⟩
private def zeroRow17 : SmallLayout := ⟨19, 55, 90, [1229, 1230, 1231, 1232, 1233, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1279, 1350, 1351, 1352, 1353, 1354]⟩
private def zeroRow18 : SmallLayout := ⟨20, 58, 95, [1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1383, 1384, 1385, 1501, 1502, 1503, 1504, 1505, 1506]⟩
private def zeroRow19 : SmallLayout := ⟨21, 61, 100, [1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1539, 1540, 1660, 1661, 1662, 1663, 1664, 1665]⟩
private def zeroRow20 : SmallLayout := ⟨22, 64, 105, [1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1827, 1828, 1829, 1830, 1831, 1832]⟩
private def zeroRow21 : SmallLayout := ⟨23, 67, 110, [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1865, 1866, 1867, 1868, 1869, 1870, 1915, 2002, 2003, 2004, 2005, 2006, 2007]⟩
private def zeroRow22 : SmallLayout := ⟨24, 70, 115, [2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2094, 2185, 2187, 2188, 2189, 2190, 2191]⟩
private def zeroRow23 : SmallLayout := ⟨25, 73, 120, [2211, 2212, 2213, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2376, 2377, 2378, 2379, 2380, 2381, 2382]⟩
private def zeroRow24 : SmallLayout := ⟨26, 76, 125, [2405, 2406, 2407, 2408, 2409, 2411, 2412, 2413, 2414, 2415, 2416, 2417, 2418, 2419, 2420, 2421, 2422, 2423, 2424, 2425, 2575, 2576, 2577, 2578, 2579, 2580, 2581]⟩
private def zeroRow25 : SmallLayout := ⟨27, 79, 130, [2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612, 2613, 2614, 2615, 2616, 2617, 2618, 2619, 2620, 2621, 2622, 2623, 2625, 2679, 2782, 2783, 2784, 2785, 2786, 2787, 2788]⟩
private def zeroRow26 : SmallLayout := ⟨28, 82, 135, [2815, 2816, 2817, 2818, 2819, 2820, 2821, 2822, 2823, 2824, 2825, 2826, 2827, 2828, 2829, 2830, 2831, 2832, 2833, 2834, 2835, 2890, 2997, 2998, 2999, 3000, 3001, 3002, 3003]⟩
private def zeroRow27 : SmallLayout := ⟨29, 85, 140, [3027, 3028, 3029, 3030, 3031, 3032, 3033, 3034, 3035, 3036, 3038, 3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047, 3048, 3049, 3220, 3221, 3222, 3223, 3224, 3225, 3226, 3227]⟩
private def zeroRow28 : SmallLayout := ⟨30, 88, 145, [3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260, 3261, 3262, 3263, 3264, 3266, 3267, 3268, 3269, 3270, 3271, 3272, 3273, 3274, 3275, 3276, 3451, 3452, 3453, 3454, 3455, 3456, 3457, 3458]⟩
private def zeroRow29 : SmallLayout := ⟨31, 91, 150, [3487, 3488, 3489, 3490, 3491, 3492, 3493, 3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3690, 3691, 3692, 3693, 3694, 3695, 3696, 3697]⟩
private def zeroRow30 : SmallLayout := ⟨32, 94, 155, [3726, 3727, 3728, 3729, 3730, 3731, 3732, 3734, 3735, 3736, 3737, 3738, 3739, 3740, 3741, 3742, 3743, 3744, 3745, 3746, 3747, 3748, 3749, 3750, 3814, 3937, 3938, 3939, 3940, 3941, 3942, 3943, 3944]⟩
private def zeroRow31 : SmallLayout := ⟨33, 97, 160, [3976, 3977, 3978, 3979, 3980, 3981, 3982, 3983, 3984, 3986, 3987, 3988, 3989, 3990, 3991, 3992, 3993, 3994, 3995, 3996, 3997, 3998, 3999, 4000, 4001, 4065, 4192, 4193, 4194, 4195, 4196, 4197, 4198, 4199]⟩
private def zeroRow32 : SmallLayout := ⟨34, 100, 165, [4229, 4230, 4231, 4232, 4233, 4234, 4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246, 4247, 4248, 4249, 4251, 4252, 4253, 4254, 4255, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4462, 4463]⟩
private def zeroRow33 : SmallLayout := ⟨35, 103, 170, [4495, 4496, 4497, 4498, 4499, 4500, 4501, 4502, 4503, 4504, 4505, 4506, 4507, 4508, 4509, 4510, 4511, 4512, 4513, 4514, 4515, 4516, 4517, 4518, 4520, 4521, 4522, 4726, 4727, 4728, 4729, 4730, 4731, 4732, 4733, 4734]⟩
private def zeroRow34 : SmallLayout := ⟨36, 106, 175, [4769, 4770, 4771, 4772, 4773, 4774, 4775, 4776, 4777, 4778, 4779, 4780, 4781, 4782, 4783, 4784, 4785, 4786, 4787, 4788, 4789, 4790, 4791, 4792, 4793, 4794, 4795, 4796, 5005, 5006, 5007, 5008, 5009, 5010, 5011, 5012, 5013]⟩
private def zeroRow35 : SmallLayout := ⟨37, 109, 180, [5048, 5049, 5050, 5051, 5052, 5053, 5054, 5055, 5056, 5057, 5058, 5059, 5060, 5061, 5062, 5063, 5064, 5065, 5067, 5068, 5069, 5070, 5071, 5072, 5073, 5074, 5075, 5076, 5149, 5292, 5293, 5294, 5295, 5296, 5297, 5298, 5299, 5300]⟩
private def zeroRow36 : SmallLayout := ⟨38, 112, 185, [5338, 5339, 5340, 5341, 5342, 5343, 5344, 5345, 5346, 5347, 5348, 5349, 5350, 5351, 5352, 5353, 5354, 5355, 5356, 5357, 5358, 5359, 5360, 5361, 5362, 5363, 5364, 5365, 5366, 5440, 5587, 5589, 5590, 5591, 5592, 5593, 5594, 5595, 5596]⟩
private def zeroRow37 : SmallLayout := ⟨39, 115, 190, [5630, 5631, 5632, 5633, 5634, 5636, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5656, 5657, 5658, 5659, 5660, 5890, 5891, 5892, 5893, 5894, 5895, 5896, 5897, 5898, 5899]⟩
private def zeroRow38 : SmallLayout := ⟨40, 118, 195, [5936, 5937, 5938, 5939, 5940, 5941, 5942, 5943, 5945, 5946, 5947, 5948, 5949, 5950, 5951, 5952, 5953, 5954, 5955, 5956, 5957, 5958, 5959, 5960, 5961, 5962, 5963, 5964, 5965, 5966, 5967, 6201, 6202, 6203, 6204, 6205, 6206, 6207, 6208, 6209, 6210]⟩
private def zeroRow39 : SmallLayout := ⟨41, 121, 200, [6248, 6249, 6250, 6251, 6252, 6253, 6254, 6255, 6256, 6257, 6258, 6259, 6260, 6261, 6262, 6263, 6264, 6265, 6266, 6267, 6268, 6269, 6270, 6271, 6272, 6273, 6274, 6275, 6276, 6278, 6279, 6361, 6520, 6521, 6522, 6523, 6524, 6525, 6526, 6527, 6528, 6529]⟩
private def zeroRow40 : SmallLayout := ⟨42, 124, 205, [6570, 6571, 6572, 6573, 6574, 6575, 6576, 6577, 6578, 6579, 6580, 6581, 6582, 6583, 6584, 6585, 6586, 6587, 6588, 6589, 6590, 6591, 6592, 6593, 6594, 6595, 6596, 6597, 6598, 6599, 6600, 6601, 6684, 6847, 6848, 6849, 6850, 6851, 6852, 6853, 6854, 6855, 6856]⟩
private def zeroRow41 : SmallLayout := ⟨43, 127, 210, [6894, 6895, 6896, 6897, 6898, 6899, 6900, 6901, 6902, 6903, 6904, 6905, 6906, 6907, 6908, 6910, 6911, 6912, 6913, 6914, 6915, 6916, 6917, 6918, 6919, 6920, 6921, 6922, 6923, 6924, 6925, 6926, 6927, 7182, 7183, 7184, 7185, 7186, 7187, 7188, 7189, 7190, 7191, 7192]⟩
private def zeroRow42 : SmallLayout := ⟨44, 130, 215, [7232, 7233, 7234, 7235, 7236, 7237, 7238, 7239, 7240, 7241, 7242, 7243, 7244, 7245, 7246, 7247, 7248, 7249, 7251, 7252, 7253, 7254, 7255, 7256, 7257, 7258, 7259, 7260, 7261, 7262, 7263, 7264, 7265, 7266, 7525, 7526, 7527, 7528, 7529, 7530, 7531, 7532, 7533, 7534, 7535]⟩
private def zeroRow43 : SmallLayout := ⟨45, 133, 220, [7578, 7579, 7580, 7581, 7582, 7583, 7584, 7585, 7586, 7587, 7588, 7589, 7590, 7591, 7592, 7593, 7594, 7595, 7596, 7597, 7598, 7599, 7601, 7602, 7603, 7604, 7605, 7606, 7607, 7608, 7609, 7610, 7611, 7612, 7613, 7876, 7877, 7878, 7879, 7880, 7881, 7882, 7883, 7884, 7885, 7886]⟩
private def zeroRow44 : SmallLayout := ⟨46, 136, 225, [7929, 7930, 7931, 7932, 7933, 7934, 7935, 7936, 7937, 7938, 7940, 7941, 7942, 7943, 7944, 7945, 7946, 7947, 7948, 7949, 7950, 7951, 7952, 7953, 7954, 7955, 7956, 7957, 7958, 7959, 7960, 7961, 7962, 7963, 7964, 8056, 8235, 8236, 8237, 8238, 8239, 8240, 8241, 8242, 8243, 8244, 8245]⟩
private def zeroRow45 : SmallLayout := ⟨47, 139, 230, [8291, 8292, 8293, 8294, 8295, 8296, 8297, 8298, 8299, 8300, 8301, 8302, 8303, 8305, 8306, 8307, 8308, 8309, 8310, 8311, 8312, 8313, 8314, 8315, 8316, 8317, 8318, 8319, 8320, 8321, 8322, 8323, 8324, 8325, 8326, 8327, 8419, 8602, 8603, 8604, 8605, 8606, 8607, 8608, 8609, 8610, 8611, 8612]⟩
private def zeroRow46 : SmallLayout := ⟨48, 142, 235, [8656, 8657, 8658, 8659, 8660, 8661, 8662, 8663, 8664, 8665, 8666, 8667, 8668, 8669, 8670, 8671, 8672, 8673, 8674, 8675, 8676, 8677, 8678, 8679, 8680, 8681, 8682, 8683, 8684, 8685, 8687, 8688, 8689, 8690, 8691, 8692, 8693, 8977, 8978, 8979, 8980, 8981, 8982, 8983, 8984, 8985, 8986, 8987, 8988]⟩
private def zeroRow47 : SmallLayout := ⟨49, 145, 240, [9034, 9035, 9036, 9037, 9038, 9039, 9040, 9041, 9042, 9043, 9044, 9045, 9046, 9047, 9048, 9049, 9050, 9051, 9052, 9053, 9054, 9055, 9056, 9057, 9058, 9059, 9060, 9061, 9062, 9063, 9064, 9065, 9066, 9067, 9069, 9070, 9071, 9072, 9360, 9361, 9362, 9363, 9364, 9365, 9366, 9367, 9368, 9369, 9370, 9371]⟩
private def zeroRow48 : SmallLayout := ⟨50, 148, 245, [9420, 9421, 9422, 9423, 9424, 9425, 9426, 9427, 9428, 9429, 9430, 9431, 9432, 9433, 9434, 9435, 9436, 9437, 9438, 9439, 9440, 9441, 9442, 9443, 9444, 9445, 9446, 9447, 9448, 9449, 9450, 9451, 9452, 9453, 9454, 9455, 9456, 9457, 9458, 9751, 9752, 9753, 9754, 9755, 9756, 9757, 9758, 9759, 9760, 9761, 9762]⟩
private def zeroRow49 : SmallLayout := ⟨51, 151, 250, [9811, 9812, 9813, 9814, 9815, 9816, 9817, 9818, 9819, 9820, 9821, 9822, 9823, 9824, 9825, 9826, 9827, 9828, 9829, 9830, 9831, 9832, 9833, 9834, 9835, 9837, 9838, 9839, 9840, 9841, 9842, 9843, 9844, 9845, 9846, 9847, 9848, 9849, 9850, 9951, 10150, 10151, 10152, 10153, 10154, 10155, 10156, 10157, 10158, 10159, 10160, 10161]⟩
private def zeroRow50 : SmallLayout := ⟨52, 154, 255, [10213, 10214, 10215, 10216, 10217, 10218, 10219, 10220, 10221, 10222, 10223, 10224, 10225, 10226, 10227, 10228, 10229, 10230, 10231, 10232, 10233, 10234, 10235, 10236, 10237, 10238, 10239, 10240, 10241, 10242, 10243, 10244, 10245, 10246, 10247, 10248, 10249, 10250, 10251, 10252, 10354, 10557, 10559, 10560, 10561, 10562, 10563, 10564, 10565, 10566, 10567, 10568, 10569]⟩
private def zeroRow51 : SmallLayout := ⟨53, 157, 260, [10617, 10618, 10619, 10620, 10621, 10622, 10623, 10625, 10626, 10627, 10628, 10629, 10630, 10631, 10632, 10633, 10634, 10635, 10636, 10637, 10638, 10639, 10640, 10641, 10642, 10643, 10644, 10645, 10646, 10647, 10648, 10649, 10650, 10651, 10652, 10653, 10654, 10655, 10656, 10657, 10658, 10972, 10973, 10974, 10975, 10976, 10977, 10978, 10979, 10980, 10981, 10982, 10983, 10984]⟩
private def zeroRow52 : SmallLayout := ⟨54, 160, 265, [11035, 11036, 11037, 11038, 11039, 11040, 11041, 11042, 11043, 11044, 11045, 11047, 11048, 11049, 11050, 11051, 11052, 11053, 11054, 11055, 11056, 11057, 11058, 11059, 11060, 11061, 11062, 11063, 11064, 11065, 11066, 11067, 11068, 11069, 11070, 11071, 11072, 11073, 11074, 11075, 11076, 11077, 11395, 11396, 11397, 11398, 11399, 11400, 11401, 11402, 11403, 11404, 11405, 11406, 11407]⟩
private def zeroRow53 : SmallLayout := ⟨55, 163, 270, [11459, 11460, 11461, 11462, 11463, 11464, 11465, 11466, 11467, 11468, 11469, 11470, 11471, 11472, 11473, 11474, 11475, 11476, 11477, 11478, 11479, 11480, 11481, 11482, 11483, 11484, 11485, 11486, 11487, 11488, 11489, 11490, 11491, 11492, 11493, 11494, 11495, 11496, 11497, 11499, 11500, 11501, 11611, 11826, 11827, 11828, 11829, 11830, 11831, 11832, 11833, 11834, 11835, 11836, 11837, 11838]⟩
private def zeroRow54 : SmallLayout := ⟨56, 166, 275, [11893, 11894, 11895, 11896, 11897, 11898, 11899, 11900, 11901, 11902, 11903, 11904, 11905, 11906, 11907, 11908, 11909, 11910, 11911, 11912, 11913, 11914, 11915, 11916, 11917, 11918, 11919, 11920, 11921, 11922, 11923, 11924, 11925, 11926, 11927, 11928, 11929, 11930, 11931, 11932, 11933, 11934, 11935, 12046, 12265, 12266, 12267, 12268, 12269, 12270, 12271, 12272, 12273, 12274, 12275, 12276, 12277]⟩
private def zeroRow55 : SmallLayout := ⟨57, 169, 280, [12329, 12330, 12331, 12332, 12333, 12334, 12335, 12336, 12337, 12338, 12339, 12340, 12341, 12342, 12343, 12344, 12345, 12346, 12347, 12348, 12350, 12351, 12352, 12353, 12354, 12355, 12356, 12357, 12358, 12359, 12360, 12361, 12362, 12363, 12364, 12365, 12366, 12367, 12368, 12369, 12370, 12371, 12372, 12373, 12712, 12713, 12714, 12715, 12716, 12717, 12718, 12719, 12720, 12721, 12722, 12723, 12724, 12725]⟩
private def zeroRow56 : SmallLayout := ⟨58, 172, 285, [12779, 12780, 12781, 12782, 12783, 12784, 12785, 12786, 12787, 12788, 12789, 12790, 12791, 12792, 12793, 12794, 12795, 12796, 12797, 12798, 12799, 12800, 12801, 12802, 12804, 12805, 12806, 12807, 12808, 12809, 12810, 12811, 12812, 12813, 12814, 12815, 12816, 12817, 12818, 12819, 12820, 12821, 12822, 12823, 12824, 13167, 13168, 13169, 13170, 13171, 13172, 13173, 13174, 13175, 13176, 13177, 13178, 13179, 13180]⟩
private def zeroRow57 : SmallLayout := ⟨59, 175, 290, [13237, 13238, 13239, 13240, 13241, 13242, 13243, 13244, 13245, 13246, 13247, 13248, 13249, 13250, 13251, 13252, 13253, 13254, 13255, 13256, 13257, 13258, 13259, 13260, 13261, 13262, 13263, 13264, 13265, 13267, 13268, 13269, 13270, 13271, 13272, 13273, 13274, 13275, 13276, 13277, 13278, 13279, 13280, 13281, 13282, 13283, 13630, 13631, 13632, 13633, 13634, 13635, 13636, 13637, 13638, 13639, 13640, 13641, 13642, 13643]⟩
private def zeroRow58 : SmallLayout := ⟨60, 178, 295, [13700, 13701, 13702, 13703, 13704, 13705, 13706, 13707, 13708, 13709, 13710, 13711, 13712, 13714, 13715, 13716, 13717, 13718, 13719, 13720, 13721, 13722, 13723, 13724, 13725, 13726, 13727, 13728, 13729, 13730, 13731, 13732, 13733, 13734, 13735, 13736, 13737, 13738, 13739, 13740, 13741, 13742, 13743, 13744, 13745, 13746, 13866, 14101, 14102, 14103, 14104, 14105, 14106, 14107, 14108, 14109, 14110, 14111, 14112, 14113, 14114]⟩
private def zeroRow59 : SmallLayout := ⟨61, 181, 300, [14174, 14175, 14176, 14177, 14178, 14179, 14180, 14181, 14182, 14183, 14184, 14185, 14186, 14187, 14188, 14189, 14190, 14192, 14193, 14194, 14195, 14196, 14197, 14198, 14199, 14200, 14201, 14202, 14203, 14204, 14205, 14206, 14207, 14208, 14209, 14210, 14211, 14212, 14213, 14214, 14215, 14216, 14217, 14218, 14219, 14220, 14221, 14341, 14580, 14581, 14582, 14583, 14584, 14585, 14586, 14587, 14588, 14589, 14590, 14591, 14592, 14593]⟩
private def zeroRow60 : SmallLayout := ⟨62, 184, 305, [14651, 14652, 14653, 14654, 14655, 14656, 14657, 14658, 14659, 14660, 14661, 14662, 14663, 14664, 14665, 14666, 14667, 14668, 14669, 14670, 14671, 14672, 14673, 14674, 14675, 14676, 14677, 14678, 14679, 14680, 14681, 14682, 14683, 14684, 14685, 14686, 14687, 14688, 14689, 14691, 14692, 14693, 14694, 14695, 14696, 14697, 14698, 14699, 15067, 15068, 15069, 15070, 15071, 15072, 15073, 15074, 15075, 15076, 15077, 15078, 15079, 15080, 15081]⟩
private def zeroRow61 : SmallLayout := ⟨63, 187, 310, [15141, 15142, 15143, 15144, 15145, 15146, 15147, 15148, 15149, 15150, 15151, 15152, 15153, 15154, 15155, 15156, 15157, 15158, 15159, 15160, 15161, 15162, 15163, 15164, 15165, 15166, 15167, 15168, 15169, 15170, 15171, 15172, 15173, 15174, 15175, 15176, 15177, 15178, 15179, 15180, 15181, 15182, 15183, 15184, 15186, 15187, 15188, 15189, 15190, 15562, 15563, 15564, 15565, 15566, 15567, 15568, 15569, 15570, 15571, 15572, 15573, 15574, 15575, 15576]⟩
private def zeroRow62 : SmallLayout := ⟨64, 190, 315, [15639, 15640, 15641, 15642, 15643, 15644, 15645, 15646, 15647, 15648, 15649, 15650, 15651, 15652, 15653, 15654, 15655, 15656, 15657, 15658, 15659, 15660, 15661, 15662, 15663, 15664, 15665, 15666, 15667, 15668, 15669, 15670, 15671, 15672, 15673, 15674, 15675, 15676, 15677, 15678, 15679, 15680, 15681, 15682, 15683, 15684, 15685, 15686, 15687, 15688, 16065, 16066, 16067, 16068, 16069, 16070, 16071, 16072, 16073, 16074, 16075, 16076, 16077, 16078, 16079]⟩
private def zeroRow63 : SmallLayout := ⟨65, 193, 320, [16142, 16143, 16144, 16145, 16146, 16147, 16148, 16149, 16150, 16151, 16152, 16153, 16154, 16155, 16156, 16157, 16158, 16159, 16160, 16161, 16162, 16163, 16164, 16165, 16166, 16167, 16168, 16169, 16170, 16171, 16172, 16173, 16175, 16176, 16177, 16178, 16179, 16180, 16181, 16182, 16183, 16184, 16185, 16186, 16187, 16188, 16189, 16190, 16191, 16192, 16321, 16576, 16577, 16578, 16579, 16580, 16581, 16582, 16583, 16584, 16585, 16586, 16587, 16588, 16589, 16590]⟩

def zeroTable : Array SmallLayout := #[
zeroRow0,
zeroRow1,
zeroRow2,
zeroRow3,
zeroRow4,
zeroRow5,
zeroRow6,
zeroRow7,
zeroRow8,
zeroRow9,
zeroRow10,
zeroRow11,
zeroRow12,
zeroRow13,
zeroRow14,
zeroRow15,
zeroRow16,
zeroRow17,
zeroRow18,
zeroRow19,
zeroRow20,
zeroRow21,
zeroRow22,
zeroRow23,
zeroRow24,
zeroRow25,
zeroRow26,
zeroRow27,
zeroRow28,
zeroRow29,
zeroRow30,
zeroRow31,
zeroRow32,
zeroRow33,
zeroRow34,
zeroRow35,
zeroRow36,
zeroRow37,
zeroRow38,
zeroRow39,
zeroRow40,
zeroRow41,
zeroRow42,
zeroRow43,
zeroRow44,
zeroRow45,
zeroRow46,
zeroRow47,
zeroRow48,
zeroRow49,
zeroRow50,
zeroRow51,
zeroRow52,
zeroRow53,
zeroRow54,
zeroRow55,
zeroRow56,
zeroRow57,
zeroRow58,
zeroRow59,
zeroRow60,
zeroRow61,
zeroRow62,
zeroRow63
]

private def plusRow0 : SmallLayout := ⟨4, 6, 8, [5, 8, 14, 16]⟩
private def plusRow1 : SmallLayout := ⟨5, 9, 14, [18, 20, 21, 34, 37]⟩
private def plusRow2 : SmallLayout := ⟨7, 13, 19, [40, 41, 43, 44, 61, 65]⟩
private def plusRow3 : SmallLayout := ⟨8, 16, 24, [69, 70, 72, 74, 75, 96, 101]⟩
private def plusRow4 : SmallLayout := ⟨9, 19, 30, [106, 107, 109, 111, 112, 113, 140, 146]⟩
private def plusRow5 : SmallLayout := ⟨10, 23, 35, [151, 154, 155, 156, 157, 158, 159, 191, 198]⟩
private def plusRow6 : SmallLayout := ⟨12, 26, 41, [206, 207, 208, 209, 210, 211, 212, 214, 251, 259]⟩
private def plusRow7 : SmallLayout := ⟨13, 29, 46, [266, 267, 268, 269, 270, 271, 273, 275, 276, 327, 328]⟩
private def plusRow8 : SmallLayout := ⟨14, 33, 51, [334, 336, 337, 338, 339, 340, 341, 343, 344, 365, 393, 403]⟩
private def plusRow9 : SmallLayout := ⟨16, 36, 56, [412, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 476, 487]⟩
private def plusRow10 : SmallLayout := ⟨17, 40, 62, [498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 509, 534, 568, 580]⟩
private def plusRow11 : SmallLayout := ⟨18, 43, 67, [591, 592, 593, 594, 595, 597, 598, 599, 600, 601, 602, 604, 630, 667, 680]⟩
private def plusRow12 : SmallLayout := ⟨20, 46, 72, [693, 694, 695, 696, 698, 699, 700, 701, 703, 704, 705, 706, 707, 708, 788, 789]⟩
private def plusRow13 : SmallLayout := ⟨21, 49, 78, [799, 801, 802, 803, 804, 806, 807, 808, 809, 810, 811, 812, 813, 814, 875, 890, 905]⟩
private def plusRow14 : SmallLayout := ⟨23, 53, 83, [921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 936, 937, 1029, 1030]⟩
private def plusRow15 : SmallLayout := ⟨24, 56, 88, [1041, 1042, 1043, 1044, 1045, 1046, 1047, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1144, 1161, 1162]⟩
private def plusRow16 : SmallLayout := ⟨25, 59, 94, [1176, 1177, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1191, 1192, 1193, 1194, 1266, 1284, 1302]⟩
private def plusRow17 : SmallLayout := ⟨26, 63, 99, [1319, 1320, 1321, 1324, 1325, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1376, 1431, 1450]⟩
private def plusRow18 : SmallLayout := ⟨28, 66, 105, [1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1486, 1487, 1567, 1587, 1607]⟩
private def plusRow19 : SmallLayout := ⟨29, 69, 110, [1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1646, 1729, 1750, 1771]⟩
private def plusRow20 : SmallLayout := ⟨30, 73, 115, [1792, 1793, 1794, 1795, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1857, 1921, 1943]⟩
private def plusRow21 : SmallLayout := ⟨32, 76, 120, [1961, 1962, 1964, 1965, 1966, 1967, 1968, 1970, 1971, 1972, 1973, 1974, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 2100, 2123, 2124]⟩
private def plusRow22 : SmallLayout := ⟨33, 80, 126, [2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2168, 2169, 2170, 2171, 2218, 2288, 2312]⟩
private def plusRow23 : SmallLayout := ⟨34, 83, 131, [2336, 2337, 2338, 2339, 2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2349, 2350, 2351, 2352, 2353, 2354, 2355, 2356, 2357, 2359, 2360, 2361, 2410, 2508, 2509]⟩
private def plusRow24 : SmallLayout := ⟨36, 86, 136, [2530, 2531, 2532, 2534, 2535, 2536, 2537, 2538, 2539, 2540, 2541, 2542, 2543, 2544, 2545, 2546, 2547, 2548, 2549, 2551, 2552, 2553, 2554, 2555, 2556, 2686, 2712, 2713]⟩
private def plusRow25 : SmallLayout := ⟨37, 89, 142, [2737, 2738, 2739, 2740, 2742, 2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753, 2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2871, 2898, 2925]⟩
private def plusRow26 : SmallLayout := ⟨39, 93, 147, [2950, 2951, 2952, 2953, 2954, 2955, 2956, 2957, 2958, 2959, 2960, 2961, 2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2975, 2976, 2977, 3117, 3145, 3146]⟩
private def plusRow27 : SmallLayout := ⟨40, 96, 152, [3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3179, 3180, 3181, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3200, 3344, 3373, 3374]⟩
private def plusRow28 : SmallLayout := ⟨41, 99, 158, [3402, 3403, 3404, 3405, 3406, 3408, 3409, 3410, 3411, 3412, 3413, 3414, 3415, 3416, 3417, 3418, 3419, 3420, 3421, 3423, 3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3550, 3580, 3610]⟩
private def plusRow29 : SmallLayout := ⟨42, 103, 163, [3640, 3641, 3642, 3643, 3644, 3646, 3648, 3649, 3650, 3651, 3652, 3653, 3654, 3655, 3656, 3657, 3658, 3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671, 3732, 3854, 3855]⟩
private def plusRow30 : SmallLayout := ⟨44, 106, 169, [3886, 3887, 3888, 3889, 3890, 3891, 3892, 3893, 3894, 3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 3904, 3905, 3906, 3907, 3908, 3909, 3910, 3911, 3913, 3914, 3915, 3916, 3917, 4043, 4075, 4107]⟩
private def plusRow31 : SmallLayout := ⟨45, 109, 174, [4139, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147, 4148, 4149, 4150, 4151, 4152, 4154, 4155, 4156, 4157, 4158, 4159, 4160, 4161, 4162, 4163, 4164, 4165, 4166, 4167, 4169, 4170, 4171, 4172, 4301, 4334, 4367]⟩
private def plusRow32 : SmallLayout := ⟨46, 113, 179, [4398, 4399, 4400, 4401, 4402, 4403, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4601, 4635, 4636]⟩
private def plusRow33 : SmallLayout := ⟨48, 116, 184, [4667, 4668, 4669, 4670, 4671, 4673, 4674, 4676, 4677, 4678, 4679, 4680, 4681, 4682, 4683, 4684, 4685, 4686, 4687, 4688, 4689, 4690, 4691, 4692, 4693, 4694, 4695, 4696, 4697, 4698, 4699, 4700, 4701, 4702, 4876, 4911, 4912]⟩
private def plusRow34 : SmallLayout := ⟨49, 120, 190, [4946, 4947, 4948, 4949, 4950, 4951, 4952, 4953, 4954, 4955, 4956, 4957, 4958, 4959, 4960, 4961, 4962, 4963, 4964, 4965, 4966, 4967, 4968, 4969, 4970, 4971, 4972, 4973, 4974, 4975, 4976, 4978, 4979, 4980, 4981, 5160, 5196, 5197]⟩
private def plusRow35 : SmallLayout := ⟨50, 123, 195, [5231, 5232, 5233, 5234, 5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242, 5243, 5244, 5245, 5246, 5248, 5249, 5250, 5251, 5252, 5253, 5254, 5255, 5256, 5257, 5258, 5259, 5260, 5261, 5262, 5263, 5264, 5266, 5267, 5268, 5451, 5488, 5489]⟩
private def plusRow36 : SmallLayout := ⟨52, 126, 200, [5524, 5525, 5526, 5527, 5528, 5529, 5531, 5532, 5533, 5534, 5535, 5536, 5537, 5538, 5539, 5540, 5541, 5542, 5543, 5544, 5545, 5546, 5547, 5548, 5549, 5551, 5552, 5553, 5554, 5555, 5556, 5557, 5558, 5559, 5560, 5561, 5562, 5750, 5788, 5789]⟩
private def plusRow37 : SmallLayout := ⟨53, 129, 206, [5827, 5828, 5829, 5830, 5831, 5832, 5835, 5836, 5837, 5838, 5839, 5840, 5841, 5842, 5843, 5844, 5845, 5846, 5847, 5848, 5849, 5850, 5851, 5852, 5853, 5854, 5855, 5856, 5857, 5858, 5859, 5860, 5861, 5862, 5863, 5864, 5865, 5866, 6019, 6058, 6097]⟩
private def plusRow38 : SmallLayout := ⟨55, 133, 211, [6136, 6137, 6138, 6139, 6140, 6141, 6142, 6143, 6144, 6145, 6146, 6147, 6148, 6149, 6150, 6151, 6152, 6153, 6154, 6155, 6156, 6157, 6158, 6159, 6160, 6161, 6162, 6163, 6164, 6165, 6166, 6167, 6168, 6170, 6171, 6172, 6173, 6174, 6175, 6373, 6413, 6414]⟩
private def plusRow39 : SmallLayout := ⟨56, 136, 216, [6453, 6454, 6455, 6456, 6457, 6458, 6459, 6460, 6461, 6462, 6463, 6464, 6465, 6466, 6467, 6468, 6469, 6471, 6472, 6473, 6474, 6475, 6476, 6477, 6478, 6479, 6480, 6481, 6482, 6483, 6484, 6485, 6486, 6487, 6488, 6489, 6491, 6492, 6493, 6494, 6696, 6737, 6738]⟩
private def plusRow40 : SmallLayout := ⟨57, 139, 222, [6779, 6780, 6781, 6782, 6783, 6784, 6785, 6786, 6787, 6789, 6790, 6791, 6792, 6793, 6794, 6795, 6796, 6797, 6798, 6799, 6800, 6801, 6802, 6803, 6804, 6805, 6807, 6808, 6809, 6810, 6811, 6812, 6813, 6814, 6815, 6816, 6817, 6818, 6819, 6820, 6821, 6986, 7070, 7071]⟩
private def plusRow41 : SmallLayout := ⟨58, 143, 227, [7110, 7112, 7113, 7114, 7115, 7116, 7117, 7120, 7121, 7122, 7123, 7124, 7125, 7126, 7127, 7128, 7129, 7130, 7131, 7132, 7133, 7134, 7135, 7136, 7137, 7138, 7139, 7140, 7141, 7142, 7143, 7144, 7145, 7146, 7147, 7148, 7149, 7150, 7151, 7152, 7153, 7154, 7367, 7410, 7411]⟩
private def plusRow42 : SmallLayout := ⟨60, 146, 233, [7455, 7456, 7457, 7458, 7459, 7460, 7461, 7462, 7463, 7464, 7465, 7466, 7467, 7468, 7469, 7470, 7471, 7472, 7473, 7474, 7475, 7476, 7477, 7478, 7479, 7480, 7481, 7482, 7483, 7484, 7485, 7486, 7487, 7488, 7489, 7490, 7491, 7493, 7494, 7495, 7496, 7497, 7498, 7671, 7759, 7760]⟩
private def plusRow43 : SmallLayout := ⟨61, 149, 238, [7803, 7804, 7805, 7806, 7807, 7808, 7809, 7810, 7811, 7812, 7813, 7814, 7815, 7816, 7817, 7818, 7819, 7820, 7821, 7822, 7823, 7825, 7826, 7827, 7828, 7829, 7830, 7831, 7832, 7833, 7834, 7835, 7836, 7837, 7838, 7839, 7840, 7841, 7842, 7844, 7845, 7846, 7847, 7848, 8070, 8115, 8116]⟩
private def plusRow44 : SmallLayout := ⟨62, 153, 243, [8160, 8161, 8162, 8163, 8164, 8165, 8166, 8167, 8168, 8170, 8171, 8172, 8173, 8174, 8175, 8176, 8177, 8178, 8179, 8180, 8181, 8182, 8183, 8184, 8185, 8186, 8187, 8188, 8189, 8191, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202, 8203, 8204, 8205, 8206, 8433, 8479, 8480]⟩
private def plusRow45 : SmallLayout := ⟨64, 156, 248, [8524, 8526, 8527, 8528, 8529, 8530, 8531, 8534, 8535, 8536, 8537, 8538, 8539, 8540, 8541, 8542, 8543, 8544, 8545, 8546, 8547, 8548, 8549, 8550, 8551, 8552, 8553, 8554, 8555, 8556, 8557, 8558, 8559, 8560, 8561, 8562, 8563, 8564, 8565, 8566, 8567, 8568, 8569, 8570, 8571, 8572, 8804, 8851, 8852]⟩
private def plusRow46 : SmallLayout := ⟨65, 160, 254, [8900, 8901, 8902, 8903, 8904, 8905, 8906, 8907, 8908, 8909, 8910, 8911, 8912, 8913, 8914, 8915, 8916, 8917, 8918, 8919, 8920, 8921, 8922, 8923, 8924, 8925, 8926, 8927, 8928, 8929, 8930, 8931, 8932, 8933, 8934, 8935, 8936, 8937, 8938, 8939, 8941, 8942, 8943, 8944, 8945, 8946, 8947, 9184, 9232, 9233]⟩
private def plusRow47 : SmallLayout := ⟨66, 163, 259, [9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9288, 9289, 9290, 9291, 9292, 9293, 9294, 9295, 9296, 9297, 9298, 9299, 9300, 9302, 9303, 9304, 9305, 9306, 9307, 9308, 9309, 9310, 9311, 9312, 9313, 9314, 9315, 9316, 9317, 9318, 9319, 9320, 9321, 9322, 9323, 9325, 9326, 9327, 9426, 9571, 9620, 9621]⟩
private def plusRow48 : SmallLayout := ⟨68, 166, 264, [9670, 9671, 9672, 9673, 9674, 9675, 9676, 9677, 9678, 9680, 9681, 9682, 9683, 9684, 9685, 9686, 9687, 9688, 9689, 9690, 9691, 9692, 9693, 9694, 9695, 9696, 9697, 9698, 9699, 9700, 9701, 9703, 9704, 9705, 9706, 9707, 9708, 9709, 9710, 9711, 9712, 9713, 9714, 9715, 9716, 9717, 9718, 9719, 9720, 9966, 10016, 10017]⟩
private def plusRow49 : SmallLayout := ⟨69, 169, 270, [10067, 10068, 10069, 10070, 10071, 10072, 10073, 10074, 10076, 10077, 10079, 10080, 10081, 10082, 10083, 10084, 10085, 10086, 10087, 10088, 10089, 10090, 10091, 10092, 10093, 10094, 10095, 10096, 10097, 10098, 10099, 10100, 10101, 10102, 10103, 10104, 10105, 10106, 10107, 10108, 10109, 10110, 10111, 10112, 10113, 10114, 10115, 10116, 10117, 10118, 10370, 10421, 10422]⟩
private def plusRow50 : SmallLayout := ⟨71, 173, 275, [10474, 10475, 10476, 10477, 10478, 10479, 10480, 10481, 10482, 10483, 10484, 10485, 10486, 10487, 10488, 10489, 10490, 10491, 10492, 10493, 10494, 10495, 10496, 10497, 10498, 10499, 10500, 10501, 10502, 10503, 10504, 10505, 10506, 10507, 10508, 10509, 10510, 10511, 10512, 10513, 10514, 10515, 10517, 10518, 10519, 10520, 10521, 10522, 10523, 10524, 10525, 10781, 10833, 10834]⟩
private def plusRow51 : SmallLayout := ⟨72, 176, 280, [10886, 10887, 10888, 10889, 10890, 10891, 10892, 10893, 10894, 10895, 10896, 10897, 10898, 10899, 10900, 10901, 10902, 10903, 10904, 10905, 10906, 10907, 10908, 10909, 10910, 10912, 10913, 10914, 10915, 10916, 10917, 10918, 10919, 10920, 10921, 10922, 10923, 10924, 10925, 10926, 10927, 10928, 10929, 10930, 10931, 10932, 10934, 10935, 10936, 10937, 10938, 10939, 11253, 11254, 11255]⟩
private def plusRow52 : SmallLayout := ⟨73, 179, 286, [11304, 11305, 11306, 11307, 11308, 11309, 11310, 11311, 11312, 11313, 11314, 11315, 11317, 11318, 11319, 11320, 11321, 11322, 11323, 11324, 11325, 11326, 11327, 11328, 11329, 11330, 11331, 11332, 11333, 11334, 11335, 11336, 11337, 11338, 11339, 11340, 11341, 11343, 11344, 11345, 11346, 11347, 11348, 11349, 11350, 11351, 11352, 11353, 11354, 11355, 11356, 11357, 11574, 11628, 11682, 11683]⟩
private def plusRow53 : SmallLayout := ⟨74, 183, 291, [11735, 11736, 11737, 11738, 11739, 11740, 11741, 11742, 11743, 11744, 11747, 11748, 11749, 11750, 11751, 11752, 11753, 11754, 11755, 11756, 11757, 11758, 11759, 11760, 11761, 11762, 11763, 11764, 11765, 11766, 11767, 11768, 11769, 11770, 11771, 11772, 11773, 11774, 11775, 11776, 11777, 11778, 11779, 11780, 11781, 11782, 11783, 11784, 11785, 11786, 11787, 11788, 11789, 11900, 12063, 12118, 12119]⟩
private def plusRow54 : SmallLayout := ⟨76, 186, 297, [12172, 12173, 12174, 12175, 12176, 12177, 12178, 12179, 12180, 12181, 12182, 12183, 12184, 12185, 12186, 12187, 12188, 12189, 12190, 12191, 12192, 12193, 12194, 12195, 12196, 12197, 12198, 12199, 12200, 12201, 12202, 12203, 12204, 12205, 12206, 12207, 12208, 12209, 12210, 12211, 12212, 12213, 12214, 12215, 12216, 12217, 12218, 12219, 12220, 12221, 12222, 12224, 12225, 12226, 12451, 12507, 12563, 12564]⟩
private def plusRow55 : SmallLayout := ⟨77, 189, 302, [12617, 12618, 12619, 12620, 12621, 12622, 12623, 12624, 12625, 12626, 12627, 12628, 12629, 12630, 12631, 12632, 12633, 12634, 12635, 12636, 12637, 12638, 12639, 12640, 12641, 12642, 12644, 12645, 12646, 12647, 12648, 12649, 12650, 12651, 12652, 12653, 12654, 12655, 12656, 12657, 12658, 12659, 12660, 12661, 12662, 12663, 12664, 12665, 12666, 12667, 12668, 12669, 12671, 12672, 12673, 12901, 12958, 13015, 13016]⟩
private def plusRow56 : SmallLayout := ⟨78, 193, 307, [13072, 13073, 13074, 13075, 13076, 13077, 13078, 13079, 13080, 13081, 13082, 13084, 13085, 13086, 13087, 13088, 13089, 13090, 13091, 13092, 13093, 13094, 13095, 13096, 13097, 13098, 13099, 13100, 13101, 13102, 13103, 13104, 13105, 13106, 13107, 13108, 13109, 13111, 13112, 13113, 13114, 13115, 13116, 13117, 13118, 13119, 13120, 13121, 13122, 13123, 13124, 13125, 13126, 13127, 13128, 13129, 13245, 13417, 13475, 13476]⟩
private def plusRow57 : SmallLayout := ⟨80, 196, 312, [13534, 13535, 13536, 13537, 13538, 13539, 13540, 13541, 13542, 13544, 13545, 13546, 13548, 13549, 13550, 13551, 13552, 13553, 13554, 13555, 13556, 13557, 13558, 13559, 13560, 13561, 13562, 13563, 13564, 13565, 13566, 13567, 13568, 13569, 13570, 13571, 13572, 13573, 13574, 13575, 13576, 13577, 13578, 13579, 13580, 13581, 13582, 13583, 13584, 13585, 13586, 13587, 13588, 13589, 13590, 13591, 13592, 13593, 13943, 13944, 13945]⟩
private def plusRow58 : SmallLayout := ⟨81, 200, 318, [14004, 14005, 14006, 14007, 14008, 14009, 14010, 14011, 14012, 14013, 14014, 14015, 14016, 14017, 14018, 14019, 14020, 14021, 14022, 14023, 14024, 14025, 14026, 14027, 14028, 14029, 14030, 14031, 14032, 14033, 14034, 14035, 14036, 14037, 14038, 14039, 14040, 14041, 14042, 14043, 14044, 14045, 14046, 14047, 14048, 14049, 14050, 14051, 14052, 14053, 14055, 14056, 14057, 14058, 14059, 14060, 14061, 14062, 14182, 14360, 14420, 14421]⟩
private def plusRow59 : SmallLayout := ⟨82, 203, 323, [14481, 14482, 14483, 14484, 14485, 14486, 14487, 14488, 14489, 14490, 14491, 14492, 14493, 14494, 14495, 14496, 14497, 14498, 14499, 14500, 14501, 14502, 14503, 14504, 14505, 14506, 14508, 14509, 14510, 14511, 14512, 14513, 14514, 14515, 14516, 14517, 14518, 14519, 14520, 14521, 14522, 14523, 14524, 14525, 14526, 14527, 14528, 14529, 14530, 14531, 14532, 14533, 14534, 14536, 14537, 14538, 14539, 14540, 14541, 14662, 14843, 14904, 14905]⟩
private def plusRow60 : SmallLayout := ⟨84, 206, 328, [14962, 14963, 14964, 14965, 14966, 14967, 14968, 14969, 14970, 14971, 14972, 14973, 14974, 14975, 14977, 14978, 14979, 14980, 14981, 14982, 14983, 14984, 14985, 14986, 14987, 14988, 14989, 14990, 14991, 14992, 14993, 14994, 14995, 14996, 14997, 14998, 14999, 15000, 15001, 15002, 15003, 15004, 15005, 15007, 15008, 15009, 15010, 15011, 15012, 15013, 15014, 15015, 15016, 15017, 15018, 15019, 15020, 15021, 15022, 15023, 15334, 15396, 15397, 15398]⟩
private def plusRow61 : SmallLayout := ⟨85, 209, 334, [15457, 15458, 15459, 15460, 15461, 15462, 15463, 15464, 15465, 15466, 15467, 15468, 15471, 15472, 15473, 15474, 15475, 15476, 15477, 15478, 15479, 15480, 15481, 15482, 15483, 15484, 15485, 15486, 15487, 15488, 15489, 15490, 15491, 15492, 15493, 15494, 15495, 15496, 15497, 15498, 15499, 15500, 15501, 15502, 15503, 15504, 15505, 15506, 15507, 15508, 15509, 15510, 15511, 15512, 15513, 15514, 15515, 15516, 15517, 15518, 15519, 15771, 15834, 15897, 15898]⟩
private def plusRow62 : SmallLayout := ⟨87, 213, 339, [15958, 15959, 15960, 15961, 15962, 15963, 15964, 15965, 15966, 15967, 15968, 15969, 15970, 15971, 15972, 15973, 15974, 15975, 15976, 15977, 15978, 15979, 15980, 15981, 15982, 15983, 15984, 15985, 15986, 15987, 15988, 15989, 15990, 15991, 15992, 15993, 15994, 15995, 15996, 15997, 15998, 15999, 16000, 16001, 16002, 16003, 16004, 16005, 16006, 16007, 16008, 16009, 16010, 16011, 16012, 16013, 16014, 16015, 16016, 16018, 16019, 16020, 16341, 16405, 16406, 16407]⟩

def plusTable : Array SmallLayout := #[
plusRow0,
plusRow1,
plusRow2,
plusRow3,
plusRow4,
plusRow5,
plusRow6,
plusRow7,
plusRow8,
plusRow9,
plusRow10,
plusRow11,
plusRow12,
plusRow13,
plusRow14,
plusRow15,
plusRow16,
plusRow17,
plusRow18,
plusRow19,
plusRow20,
plusRow21,
plusRow22,
plusRow23,
plusRow24,
plusRow25,
plusRow26,
plusRow27,
plusRow28,
plusRow29,
plusRow30,
plusRow31,
plusRow32,
plusRow33,
plusRow34,
plusRow35,
plusRow36,
plusRow37,
plusRow38,
plusRow39,
plusRow40,
plusRow41,
plusRow42,
plusRow43,
plusRow44,
plusRow45,
plusRow46,
plusRow47,
plusRow48,
plusRow49,
plusRow50,
plusRow51,
plusRow52,
plusRow53,
plusRow54,
plusRow55,
plusRow56,
plusRow57,
plusRow58,
plusRow59,
plusRow60,
plusRow61,
plusRow62
]

private def minusRow0 : SmallLayout := ⟨2, 7, 4, [4, 8, 15]⟩
private def minusRow1 : SmallLayout := ⟨2, 7, 11, [12, 20, 30, 32]⟩
private def minusRow2 : SmallLayout := ⟨3, 9, 16, [31, 35, 48, 57, 58]⟩
private def minusRow3 : SmallLayout := ⟨4, 12, 20, [60, 61, 63, 89, 91, 92]⟩
private def minusRow4 : SmallLayout := ⟨5, 15, 25, [96, 97, 98, 99, 135, 137, 138]⟩
private def minusRow5 : SmallLayout := ⟨5, 17, 30, [132, 139, 140, 142, 181, 182, 183, 184]⟩
private def minusRow6 : SmallLayout := ⟨6, 20, 34, [186, 190, 191, 192, 194, 242, 244, 245, 246]⟩
private def minusRow7 : SmallLayout := ⟨6, 23, 39, [248, 249, 250, 251, 253, 270, 309, 310, 312, 313]⟩
private def minusRow8 : SmallLayout := ⟨7, 26, 44, [316, 317, 318, 319, 320, 321, 378, 379, 380, 382, 383]⟩
private def minusRow9 : SmallLayout := ⟨8, 28, 48, [381, 391, 392, 393, 394, 395, 397, 467, 470, 471, 472, 473]⟩
private def minusRow10 : SmallLayout := ⟨8, 31, 53, [469, 474, 475, 476, 477, 478, 479, 549, 550, 551, 552, 554, 555]⟩
private def minusRow11 : SmallLayout := ⟨9, 33, 58, [564, 565, 566, 567, 568, 569, 571, 572, 651, 652, 653, 655, 656, 657]⟩
private def minusRow12 : SmallLayout := ⟨10, 36, 63, [664, 665, 666, 667, 668, 670, 671, 672, 725, 753, 754, 755, 756, 757, 759]⟩
private def minusRow13 : SmallLayout := ⟨10, 39, 67, [771, 772, 773, 774, 775, 776, 777, 778, 808, 851, 866, 867, 868, 870, 871, 872]⟩
private def minusRow14 : SmallLayout := ⟨11, 41, 72, [879, 886, 887, 888, 889, 890, 892, 893, 895, 956, 988, 989, 990, 991, 992, 993, 994]⟩
private def minusRow15 : SmallLayout := ⟨12, 44, 76, [1008, 1009, 1010, 1011, 1012, 1013, 1014, 1017, 1018, 1019, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124]⟩
private def minusRow16 : SmallLayout := ⟨13, 47, 81, [1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1258, 1259, 1260, 1261, 1263, 1264, 1265, 1267]⟩
private def minusRow17 : SmallLayout := ⟨13, 49, 86, [1262, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1290, 1382, 1402, 1403, 1404, 1405, 1407, 1408, 1409, 1410]⟩
private def minusRow18 : SmallLayout := ⟨14, 52, 90, [1426, 1427, 1428, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1436, 1438, 1556, 1557, 1558, 1560, 1561, 1562, 1563, 1564, 1565]⟩
private def minusRow19 : SmallLayout := ⟨14, 55, 95, [1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1591, 1592, 1593, 1634, 1719, 1720, 1721, 1723, 1724, 1725, 1726, 1727, 1728]⟩
private def minusRow20 : SmallLayout := ⟨15, 58, 100, [1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1864, 1887, 1888, 1889, 1890, 1891, 1893, 1894, 1896, 1897]⟩
private def minusRow21 : SmallLayout := ⟨16, 60, 104, [1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1929, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2078, 2079]⟩
private def minusRow22 : SmallLayout := ⟨16, 63, 109, [2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106, 2108, 2225, 2249, 2250, 2251, 2252, 2254, 2255, 2256, 2257, 2258, 2259]⟩
private def minusRow23 : SmallLayout := ⟨17, 65, 114, [2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2293, 2294, 2295, 2296, 2445, 2446, 2447, 2448, 2450, 2451, 2452, 2453, 2454, 2455, 2456]⟩
private def minusRow24 : SmallLayout := ⟨18, 68, 119, [2478, 2479, 2480, 2481, 2482, 2483, 2484, 2485, 2486, 2487, 2488, 2489, 2490, 2491, 2492, 2593, 2619, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2654, 2656]⟩
private def minusRow25 : SmallLayout := ⟨18, 71, 123, [2655, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688, 2689, 2690, 2691, 2692, 2693, 2695, 2748, 2827, 2854, 2855, 2856, 2857, 2858, 2859, 2860, 2861, 2863, 2864, 2865]⟩
private def minusRow26 : SmallLayout := ⟨19, 73, 128, [2890, 2891, 2892, 2893, 2894, 2895, 2896, 2897, 2898, 2900, 2901, 2902, 2903, 2904, 2905, 2907, 3016, 3044, 3072, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080, 3081, 3082]⟩
private def minusRow27 : SmallLayout := ⟨20, 76, 132, [3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3123, 3124, 3125, 3126, 3127, 3268, 3297, 3298, 3299, 3300, 3301, 3302, 3303, 3304, 3305, 3306, 3307, 3309]⟩
private def minusRow28 : SmallLayout := ⟨21, 79, 137, [3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351, 3352, 3353, 3354, 3355, 3532, 3533, 3534, 3535, 3536, 3537, 3538, 3539, 3541, 3542, 3543, 3545, 3546]⟩
private def minusRow29 : SmallLayout := ⟨21, 81, 142, [3571, 3572, 3573, 3574, 3575, 3576, 3577, 3579, 3580, 3581, 3582, 3583, 3584, 3585, 3586, 3587, 3588, 3590, 3711, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785]⟩
private def minusRow30 : SmallLayout := ⟨22, 84, 146, [3815, 3816, 3817, 3818, 3819, 3820, 3821, 3822, 3823, 3824, 3825, 3826, 3827, 3828, 3829, 3830, 3831, 3832, 3834, 4022, 4023, 4024, 4025, 4026, 4027, 4029, 4030, 4031, 4032, 4033, 4034, 4035, 4036]⟩
private def minusRow31 : SmallLayout := ⟨22, 87, 151, [4066, 4067, 4068, 4069, 4070, 4071, 4072, 4073, 4074, 4075, 4076, 4077, 4078, 4079, 4081, 4082, 4083, 4084, 4085, 4150, 4281, 4282, 4283, 4284, 4285, 4286, 4287, 4288, 4290, 4291, 4292, 4293, 4294, 4295]⟩
private def minusRow32 : SmallLayout := ⟨23, 90, 156, [4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4512, 4546, 4547, 4548, 4549, 4550, 4551, 4552, 4553, 4554, 4555, 4556, 4557, 4558, 4559]⟩
private def minusRow33 : SmallLayout := ⟨24, 92, 160, [4592, 4593, 4594, 4595, 4596, 4597, 4598, 4599, 4600, 4601, 4602, 4603, 4604, 4605, 4606, 4607, 4608, 4609, 4610, 4611, 4613, 4823, 4824, 4825, 4826, 4827, 4828, 4829, 4830, 4831, 4832, 4833, 4834, 4835, 4836, 4838]⟩
private def minusRow34 : SmallLayout := ⟨24, 95, 165, [4852, 4867, 4868, 4869, 4870, 4871, 4872, 4873, 4874, 4875, 4876, 4877, 4879, 4880, 4881, 4882, 4883, 4884, 4885, 4886, 4888, 5065, 5101, 5102, 5103, 5104, 5105, 5106, 5107, 5108, 5109, 5110, 5111, 5112, 5113, 5114, 5115]⟩
private def minusRow35 : SmallLayout := ⟨25, 97, 170, [5150, 5151, 5152, 5153, 5154, 5155, 5156, 5157, 5158, 5159, 5160, 5161, 5162, 5163, 5164, 5165, 5167, 5168, 5169, 5170, 5171, 5172, 5391, 5392, 5393, 5394, 5395, 5396, 5397, 5398, 5399, 5401, 5402, 5403, 5404, 5405, 5406, 5407]⟩
private def minusRow36 : SmallLayout := ⟨26, 100, 175, [5441, 5442, 5443, 5444, 5445, 5446, 5447, 5448, 5449, 5450, 5451, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5613, 5651, 5689, 5690, 5691, 5692, 5693, 5694, 5695, 5696, 5697, 5698, 5699, 5700, 5701, 5702, 5703]⟩
private def minusRow37 : SmallLayout := ⟨26, 103, 179, [5705, 5740, 5741, 5742, 5743, 5744, 5745, 5746, 5747, 5748, 5749, 5750, 5751, 5753, 5754, 5755, 5756, 5757, 5758, 5759, 5760, 5761, 5840, 5955, 5994, 5995, 5996, 5997, 5998, 5999, 6000, 6001, 6002, 6003, 6004, 6005, 6006, 6007, 6008, 6009]⟩
private def minusRow38 : SmallLayout := ⟨27, 105, 184, [6031, 6047, 6048, 6049, 6050, 6051, 6052, 6053, 6054, 6055, 6056, 6057, 6058, 6060, 6061, 6062, 6063, 6064, 6065, 6066, 6067, 6068, 6069, 6228, 6268, 6308, 6309, 6310, 6311, 6312, 6313, 6314, 6315, 6316, 6317, 6318, 6319, 6320, 6321, 6322, 6323]⟩
private def minusRow39 : SmallLayout := ⟨28, 108, 188, [6361, 6362, 6363, 6364, 6365, 6366, 6367, 6368, 6369, 6370, 6371, 6372, 6373, 6374, 6376, 6377, 6378, 6379, 6381, 6382, 6383, 6384, 6385, 6386, 6588, 6629, 6630, 6631, 6632, 6633, 6634, 6635, 6636, 6637, 6638, 6639, 6640, 6641, 6642, 6643, 6644, 6645]⟩
private def minusRow40 : SmallLayout := ⟨29, 111, 193, [6686, 6687, 6688, 6689, 6690, 6691, 6692, 6693, 6694, 6695, 6696, 6697, 6698, 6700, 6701, 6702, 6703, 6704, 6705, 6706, 6707, 6708, 6709, 6710, 6711, 6959, 6960, 6961, 6962, 6963, 6964, 6965, 6966, 6967, 6968, 6969, 6970, 6971, 6972, 6973, 6974, 6975, 6976]⟩
private def minusRow41 : SmallLayout := ⟨29, 113, 198, [7017, 7018, 7019, 7020, 7021, 7022, 7023, 7024, 7025, 7026, 7027, 7028, 7029, 7030, 7031, 7032, 7033, 7034, 7035, 7036, 7037, 7038, 7039, 7040, 7042, 7211, 7254, 7297, 7298, 7299, 7300, 7301, 7302, 7303, 7304, 7305, 7307, 7308, 7309, 7310, 7311, 7312, 7313, 7314]⟩
private def minusRow42 : SmallLayout := ⟨30, 116, 202, [7354, 7355, 7356, 7357, 7358, 7359, 7361, 7362, 7363, 7364, 7365, 7366, 7367, 7368, 7369, 7370, 7371, 7372, 7373, 7374, 7375, 7376, 7377, 7378, 7379, 7381, 7642, 7643, 7644, 7645, 7646, 7647, 7648, 7649, 7650, 7651, 7652, 7653, 7654, 7655, 7656, 7657, 7658, 7659, 7660]⟩
private def minusRow43 : SmallLayout := ⟨30, 119, 207, [7702, 7703, 7704, 7705, 7706, 7707, 7708, 7709, 7710, 7711, 7712, 7713, 7714, 7715, 7716, 7717, 7718, 7720, 7721, 7723, 7724, 7725, 7726, 7727, 7728, 7729, 7818, 7996, 7997, 7998, 7999, 8000, 8001, 8002, 8003, 8004, 8005, 8006, 8007, 8008, 8009, 8010, 8011, 8012, 8013, 8014]⟩
private def minusRow44 : SmallLayout := ⟨31, 122, 212, [8056, 8057, 8058, 8059, 8060, 8062, 8063, 8064, 8065, 8066, 8067, 8068, 8069, 8070, 8071, 8072, 8073, 8074, 8075, 8076, 8077, 8078, 8079, 8080, 8081, 8082, 8083, 8312, 8358, 8359, 8360, 8361, 8362, 8363, 8364, 8365, 8366, 8367, 8368, 8369, 8370, 8371, 8372, 8373, 8374, 8375, 8376]⟩
private def minusRow45 : SmallLayout := ⟨32, 124, 216, [8421, 8422, 8423, 8424, 8425, 8426, 8427, 8428, 8429, 8430, 8431, 8432, 8433, 8434, 8435, 8436, 8437, 8438, 8439, 8440, 8441, 8442, 8443, 8444, 8445, 8446, 8448, 8449, 8728, 8729, 8730, 8731, 8732, 8734, 8735, 8736, 8737, 8738, 8739, 8740, 8741, 8742, 8743, 8744, 8745, 8746, 8747, 8748]⟩
private def minusRow46 : SmallLayout := ⟨32, 127, 221, [8772, 8790, 8791, 8792, 8793, 8794, 8795, 8796, 8798, 8799, 8800, 8801, 8802, 8803, 8804, 8805, 8806, 8807, 8808, 8809, 8810, 8811, 8812, 8813, 8814, 8815, 8816, 8817, 9057, 9105, 9106, 9107, 9108, 9109, 9110, 9111, 9112, 9113, 9114, 9115, 9116, 9117, 9118, 9119, 9120, 9121, 9122, 9123, 9124]⟩
private def minusRow47 : SmallLayout := ⟨33, 129, 226, [9169, 9170, 9171, 9172, 9173, 9174, 9175, 9176, 9177, 9179, 9180, 9181, 9182, 9183, 9184, 9185, 9186, 9187, 9188, 9189, 9190, 9191, 9193, 9194, 9195, 9196, 9197, 9198, 9199, 9491, 9492, 9493, 9494, 9495, 9496, 9497, 9498, 9499, 9500, 9501, 9502, 9503, 9504, 9505, 9506, 9507, 9508, 9509, 9510, 9511]⟩
private def minusRow48 : SmallLayout := ⟨34, 132, 231, [9556, 9557, 9558, 9559, 9560, 9561, 9563, 9564, 9565, 9566, 9567, 9568, 9569, 9570, 9571, 9572, 9573, 9574, 9575, 9576, 9577, 9578, 9579, 9580, 9581, 9582, 9583, 9584, 9585, 9785, 9835, 9885, 9886, 9887, 9888, 9889, 9890, 9891, 9892, 9893, 9894, 9895, 9896, 9897, 9898, 9899, 9900, 9901, 9902, 9903, 9904]⟩
private def minusRow49 : SmallLayout := ⟨34, 135, 235, [9952, 9953, 9954, 9955, 9956, 9957, 9958, 9959, 9960, 9961, 9962, 9964, 9965, 9966, 9967, 9968, 9969, 9970, 9971, 9972, 9973, 9974, 9975, 9976, 9977, 9978, 9979, 9980, 9981, 9983, 10235, 10286, 10287, 10288, 10289, 10290, 10291, 10292, 10293, 10294, 10295, 10296, 10297, 10298, 10299, 10300, 10301, 10302, 10303, 10304, 10305, 10306]⟩
private def minusRow50 : SmallLayout := ⟨35, 137, 240, [10335, 10354, 10355, 10356, 10357, 10358, 10359, 10360, 10361, 10362, 10364, 10365, 10366, 10367, 10368, 10369, 10370, 10371, 10372, 10373, 10374, 10375, 10376, 10377, 10378, 10379, 10380, 10381, 10382, 10383, 10592, 10644, 10696, 10697, 10698, 10699, 10700, 10701, 10702, 10703, 10704, 10705, 10706, 10707, 10708, 10709, 10710, 10711, 10712, 10713, 10714, 10715, 10716]⟩
private def minusRow51 : SmallLayout := ⟨36, 140, 244, [10764, 10765, 10766, 10767, 10768, 10769, 10770, 10772, 10773, 10774, 10775, 10776, 10777, 10778, 10779, 10780, 10781, 10782, 10783, 10784, 10785, 10786, 10787, 10788, 10789, 10791, 10792, 10793, 10794, 10795, 10796, 11060, 11113, 11114, 11115, 11116, 11117, 11118, 11119, 11120, 11121, 11122, 11123, 11124, 11125, 11126, 11127, 11128, 11129, 11130, 11131, 11132, 11133, 11134]⟩
private def minusRow52 : SmallLayout := ⟨37, 143, 249, [11188, 11189, 11190, 11191, 11192, 11193, 11194, 11195, 11196, 11197, 11198, 11199, 11200, 11201, 11202, 11203, 11204, 11205, 11206, 11207, 11208, 11209, 11210, 11211, 11212, 11213, 11214, 11215, 11216, 11217, 11218, 11219, 11485, 11539, 11540, 11541, 11542, 11543, 11544, 11545, 11546, 11547, 11548, 11549, 11550, 11551, 11552, 11553, 11554, 11556, 11557, 11558, 11559, 11560, 11561]⟩
private def minusRow53 : SmallLayout := ⟨37, 145, 254, [11612, 11613, 11614, 11615, 11616, 11617, 11618, 11619, 11620, 11621, 11622, 11624, 11625, 11626, 11627, 11628, 11629, 11630, 11631, 11632, 11633, 11634, 11635, 11636, 11637, 11638, 11639, 11640, 11641, 11642, 11643, 11644, 11863, 11918, 11973, 11974, 11975, 11976, 11977, 11978, 11979, 11980, 11981, 11982, 11983, 11984, 11985, 11986, 11987, 11988, 11989, 11990, 11991, 11992, 11993, 11994]⟩
private def minusRow54 : SmallLayout := ⟨38, 148, 258, [12048, 12049, 12050, 12051, 12052, 12053, 12054, 12055, 12056, 12057, 12058, 12059, 12060, 12061, 12062, 12063, 12064, 12065, 12067, 12068, 12069, 12070, 12071, 12072, 12073, 12074, 12075, 12076, 12077, 12078, 12079, 12081, 12082, 12358, 12414, 12415, 12416, 12417, 12418, 12419, 12420, 12421, 12422, 12423, 12424, 12425, 12426, 12427, 12428, 12429, 12430, 12431, 12432, 12433, 12434, 12435, 12436]⟩
private def minusRow55 : SmallLayout := ⟨38, 151, 263, [12492, 12493, 12494, 12495, 12496, 12497, 12498, 12499, 12500, 12501, 12502, 12503, 12504, 12505, 12506, 12507, 12508, 12509, 12510, 12511, 12512, 12513, 12514, 12515, 12517, 12518, 12519, 12520, 12521, 12522, 12523, 12524, 12525, 12638, 12807, 12864, 12865, 12866, 12867, 12868, 12869, 12870, 12871, 12872, 12873, 12874, 12875, 12876, 12877, 12878, 12879, 12880, 12881, 12882, 12883, 12884, 12886, 12887]⟩
private def minusRow56 : SmallLayout := ⟨39, 154, 268, [12940, 12941, 12942, 12943, 12944, 12945, 12946, 12947, 12948, 12949, 12950, 12951, 12952, 12953, 12954, 12955, 12956, 12957, 12958, 12959, 12960, 12961, 12962, 12963, 12964, 12965, 12966, 12967, 12968, 12969, 12971, 12972, 12973, 12974, 13264, 13322, 13323, 13324, 13325, 13326, 13327, 13328, 13329, 13330, 13331, 13332, 13333, 13334, 13335, 13336, 13337, 13338, 13339, 13340, 13341, 13342, 13343, 13344, 13345]⟩
private def minusRow57 : SmallLayout := ⟨40, 156, 272, [13401, 13402, 13403, 13404, 13405, 13406, 13407, 13408, 13409, 13410, 13411, 13412, 13413, 13414, 13416, 13417, 13418, 13419, 13420, 13421, 13422, 13423, 13424, 13425, 13426, 13427, 13428, 13429, 13430, 13431, 13432, 13433, 13434, 13436, 13437, 13787, 13788, 13789, 13790, 13791, 13792, 13793, 13794, 13795, 13796, 13797, 13798, 13799, 13800, 13801, 13802, 13803, 13804, 13805, 13806, 13807, 13808, 13809, 13810, 13811]⟩
private def minusRow58 : SmallLayout := ⟨40, 159, 277, [13844, 13866, 13867, 13868, 13869, 13870, 13871, 13872, 13873, 13874, 13875, 13876, 13877, 13878, 13879, 13880, 13881, 13882, 13883, 13884, 13885, 13886, 13887, 13888, 13889, 13890, 13891, 13892, 13893, 13894, 13895, 13896, 13897, 13898, 13899, 14201, 14261, 14262, 14263, 14264, 14265, 14266, 14267, 14268, 14269, 14270, 14271, 14272, 14273, 14274, 14275, 14276, 14277, 14278, 14279, 14280, 14281, 14282, 14283, 14284, 14285]⟩
private def minusRow59 : SmallLayout := ⟨41, 161, 282, [14343, 14344, 14345, 14346, 14347, 14348, 14349, 14350, 14351, 14352, 14353, 14354, 14355, 14356, 14357, 14358, 14359, 14360, 14361, 14362, 14363, 14364, 14365, 14367, 14368, 14369, 14371, 14372, 14373, 14374, 14375, 14376, 14377, 14378, 14379, 14380, 14682, 14743, 14744, 14745, 14746, 14747, 14748, 14749, 14750, 14751, 14752, 14753, 14754, 14755, 14756, 14757, 14758, 14759, 14760, 14761, 14762, 14763, 14764, 14765, 14766, 14767]⟩
private def minusRow60 : SmallLayout := ⟨42, 164, 287, [14824, 14825, 14826, 14827, 14828, 14829, 14830, 14831, 14832, 14833, 14834, 14835, 14836, 14837, 14838, 14839, 14840, 14841, 14842, 14843, 14844, 14845, 14846, 14847, 14848, 14849, 14850, 14851, 14852, 14853, 14854, 14855, 14856, 14858, 14859, 14860, 15109, 15171, 15233, 15234, 15235, 15236, 15237, 15238, 15239, 15240, 15241, 15242, 15243, 15244, 15245, 15246, 15247, 15248, 15249, 15250, 15251, 15252, 15253, 15254, 15255, 15256, 15257]⟩
private def minusRow61 : SmallLayout := ⟨42, 167, 291, [15315, 15317, 15318, 15319, 15320, 15321, 15322, 15323, 15324, 15325, 15326, 15327, 15328, 15329, 15330, 15331, 15332, 15333, 15334, 15335, 15336, 15337, 15338, 15339, 15340, 15341, 15342, 15343, 15344, 15345, 15346, 15347, 15348, 15349, 15350, 15351, 15352, 15667, 15730, 15731, 15732, 15733, 15734, 15735, 15736, 15737, 15738, 15739, 15740, 15741, 15742, 15743, 15744, 15745, 15746, 15747, 15748, 15749, 15750, 15751, 15752, 15753, 15754, 15755]⟩
private def minusRow62 : SmallLayout := ⟨43, 169, 296, [15816, 15817, 15818, 15819, 15820, 15821, 15822, 15823, 15824, 15825, 15827, 15828, 15829, 15830, 15831, 15832, 15833, 15834, 15835, 15836, 15837, 15838, 15839, 15840, 15841, 15842, 15843, 15844, 15845, 15846, 15847, 15848, 15849, 15850, 15851, 15852, 15854, 15855, 16236, 16237, 16238, 16239, 16240, 16241, 16242, 16243, 16244, 16245, 16246, 16247, 16248, 16249, 16250, 16251, 16252, 16253, 16254, 16255, 16256, 16257, 16258, 16259, 16260, 16261, 16262]⟩

def minusTable : Array SmallLayout := #[
minusRow0,
minusRow1,
minusRow2,
minusRow3,
minusRow4,
minusRow5,
minusRow6,
minusRow7,
minusRow8,
minusRow9,
minusRow10,
minusRow11,
minusRow12,
minusRow13,
minusRow14,
minusRow15,
minusRow16,
minusRow17,
minusRow18,
minusRow19,
minusRow20,
minusRow21,
minusRow22,
minusRow23,
minusRow24,
minusRow25,
minusRow26,
minusRow27,
minusRow28,
minusRow29,
minusRow30,
minusRow31,
minusRow32,
minusRow33,
minusRow34,
minusRow35,
minusRow36,
minusRow37,
minusRow38,
minusRow39,
minusRow40,
minusRow41,
minusRow42,
minusRow43,
minusRow44,
minusRow45,
minusRow46,
minusRow47,
minusRow48,
minusRow49,
minusRow50,
minusRow51,
minusRow52,
minusRow53,
minusRow54,
minusRow55,
minusRow56,
minusRow57,
minusRow58,
minusRow59,
minusRow60,
minusRow61,
minusRow62
]

def smallLayout (mode : Mode) (m : ℕ) : SmallLayout :=
  match mode with
  | .zero => zeroTable[m]!
  | .plus => plusTable[m-1]!
  | .minus => minusTable[m-1]!

end A047837.Mode

end

section

open Finset

namespace A047837.Mode

private def arithmeticMember (K h e x : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ K ∧ (h=0 ∨ x ≠ K+e-h)) ∨ (h ≠ 0 ∧ x=K+e)

private instance (K h e x : ℕ) : Decidable (arithmeticMember K h e x) := by
  unfold arithmeticMember
  infer_instance

private def arithmeticExtra (mode : Mode) (m x : ℕ) : Prop :=
  arithmeticMember (mode.capacity (m+1)) (mode.slack (m+1)) (mode.bump (m+1)) x ∧
  ¬ arithmeticMember (mode.capacity m) (mode.slack m) (mode.bump m) x

private instance (mode : Mode) (m x : ℕ) : Decidable (arithmeticExtra mode m x) := by
  unfold arithmeticExtra
  infer_instance

private theorem mem_of_extra (mode : Mode) (m x : ℕ) (h : arithmeticExtra mode m x) :
    x ∈ mode.pool (m+1) \ mode.pool m := by
  refine mem_sdiff.mpr ⟨mem_activePool.mpr h.1,fun hx => h.2 (mem_activePool.mp hx)⟩

private def SmallCheck (mode : Mode) (m : ℕ) : Prop :=
  let row := mode.smallLayout m
  let K := mode.capacity m
  let K' := mode.capacity (m+1)
  K+mode.bump m < K'+mode.bump (m+1)-mode.slack (m+1) ∧
  goodColumns mode.odd m (K'-K) (mode.bump m) (mode.removedOffset m) row.L row.M row.N ∧
  mode.goal m+3*K+row.L+row.M+row.N+magic mode.odd m = mode.goal (m+1) ∧
  row.entries.Nodup ∧
  row.entries.length = mode.lo m+2 ∧
  row.entries.sum = mode.goal (m+1) ∧
  row.entries.all (fun x => decide
    (arithmeticExtra mode m x ∧ avoidsColumns mode.odd m row.L row.M row.N (x-K))) = true

private instance (mode : Mode) (m : ℕ) : Decidable (SmallCheck mode m) := by
  unfold SmallCheck
  dsimp only
  infer_instance

private theorem checked_valid (mode : Mode) (m : ℕ) (h : SmallCheck mode m) :
    let row := mode.smallLayout m
    ∃ X, mode.ValidStep m row.L row.M row.N X := by
  dsimp only [SmallCheck] at h
  rcases h with ⟨h0,h1,h2,hNoDup,h3,h4,h5⟩
  let row := mode.smallLayout m
  let X : Finset ℕ := ⟨↑row.entries,hNoDup⟩
  have hall (x : ℕ) (hx : x ∈ X) :
      arithmeticExtra mode m x ∧
      avoidsColumns mode.odd m row.L row.M row.N (x-mode.capacity m) := by
    have hl : x ∈ row.entries := hx
    exact of_decide_eq_true (List.all_eq_true.mp h5 x hl)
  have hsum : ∑ x ∈ X, x = mode.goal (m+1) := by
    change (row.entries.map (fun x => x)).sum = mode.goal (m+1)
    simpa using h4
  exact ⟨X,h0,h1,h2,h3,hsum,fun x hx => mem_of_extra mode m x (hall x hx).1,
    fun x hx => (hall x hx).2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem small_zero : ∀ i : Fin 64, SmallCheck .zero i.val := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem small_plus : ∀ i : Fin 63, SmallCheck .plus (i.val+1) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem small_minus : ∀ i : Fin 63, SmallCheck .minus (i.val+1) := by decide

theorem small_valid (mode : Mode) (m : ℕ) (hm : mode.base ≤ m) (h : m < 64) :
    ∃ L M N X, mode.ValidStep m L M N X := by
  have hc : SmallCheck mode m := by
    cases mode with
    | zero => exact small_zero ⟨m,h⟩
    | plus =>
      have h' := small_plus ⟨m-1,by omega⟩
      rwa [show m-1+1 = m by change 1 ≤ m at hm; omega] at h'
    | minus =>
      have h' := small_minus ⟨m-1,by omega⟩
      rwa [show m-1+1 = m by change 1 ≤ m at hm; omega] at h'
  obtain ⟨X,hX⟩ := checked_valid mode m hc
  exact ⟨_,_,_,X,hX⟩

end A047837.Mode

end

section

namespace A047837.PolyList

/-- Horner evaluation of coefficients in ascending order. -/
def eval (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + x * eval x p

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def neg (p : List ℤ) : List ℤ := p.map (fun a => -a)

private def scale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

theorem eval_add (x : ℤ) (p q : List ℤ) : eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q =>
      simp only [add, eval, ih]
      ring

theorem eval_neg (x : ℤ) (p : List ℤ) : eval x (neg p) = -eval x p := by
  induction p with
  | nil => simp [neg,eval]
  | cons a p ih =>
    have h : eval x (p.map (fun a => -a)) = -eval x p := ih
    simp only [neg, List.map_cons, eval, h]
    ring

private theorem eval_scale (x a : ℤ) (p : List ℤ) :
    eval x (scale a p) = a*eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih =>
    have h : eval x (p.map (a * ·)) = a*eval x p := ih
    simp only [scale, List.map_cons, eval, h]
    ring

theorem eval_mul (x : ℤ) (p q : List ℤ) : eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    simp only [mul,eval_add,eval_scale,eval,ih,zero_add]
    ring

/-- Divide a polynomial by rounding its constant coefficient down. Every other
coefficient must be divisible by the positive divisor. -/
def ediv (p : List ℤ) (d : ℤ) : Option (List ℤ) :=
  if 0 < d then
    match p with
    | [] => some []
    | a :: p =>
      if p.all (fun b => b % d == 0) then some ((a/d) :: p.map (· / d)) else none
  else none

private theorem eval_map_ediv (x d : ℤ) (p : List ℤ)
    (h : ∀ a ∈ p, a % d = 0) :
    eval x (p.map (· / d)) * d = eval x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    have ha := Int.ediv_mul_cancel_of_emod_eq_zero (h a (by simp))
    have hp := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, eval]
    calc
      (a/d + x*eval x (List.map (· / d) p))*d
          = a/d*d + x*(eval x (List.map (· / d) p)*d) := by ring
      _ = a+x*eval x p := by rw [ha,hp]

theorem eval_ediv (x : ℤ) {p q : List ℤ} {d : ℤ} (h : ediv p d = some q) :
    eval x q = eval x p / d := by
  by_cases hd : 0 < d
  · cases p with
    | nil =>
      simp [ediv,hd] at h
      subst q
      simp [eval]
    | cons a p =>
      simp only [ediv, if_pos hd] at h
      split at h
      next hp =>
        injection h with he
        subst q
        have he := eval_map_ediv x d p
          (fun a ha => of_decide_eq_true (by
            simpa using (List.all_eq_true.mp hp a ha)))
        simp only [eval]
        rw [← he, ← mul_assoc, Int.add_mul_ediv_right _ _ hd.ne']
      next => simp at h
  · simp [ediv,hd] at h

def nonneg (p : List ℤ) : Bool := p.all (fun a => decide (0 ≤ a))

theorem eval_nonneg (x : ℤ) (hx : 0 ≤ x) {p : List ℤ} (h : nonneg p = true) :
    0 ≤ eval x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [nonneg,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Int.add_nonneg h.1 (Int.mul_nonneg hx (ih h.2))

end A047837.PolyList

end

section

namespace A047837

namespace CertExpr

inductive Expr where
  | constant (c : ℤ)
  | var
  | plus (a b : Expr)
  | opp (a : Expr)
  | times (a b : Expr)
  | quotient (a : Expr) (d : ℤ)
  | whenLe (a b yes no : Expr)

instance : OfNat Expr n := ⟨.constant n⟩
instance : Add Expr := ⟨.plus⟩
instance : Neg Expr := ⟨.opp⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Mul Expr := ⟨.times⟩
instance : Pow Expr ℕ := ⟨fun a n => Nat.rec 1 (fun _ b => b*a) n⟩

def eval (x : ℤ) : Expr → ℤ
  | .constant c => c
  | .var => x
  | .plus a b => eval x a + eval x b
  | .opp a => -eval x a
  | .times a b => eval x a * eval x b
  | .quotient a d => eval x a / d
  | .whenLe a b yes no => if eval x a ≤ eval x b then eval x yes else eval x no

def normalize (M P : ℤ) : Expr → Option (List ℤ)
  | .constant c => some [c]
  | .var => some [M,P]
  | .plus a b => do
    let A ← normalize M P a
    let B ← normalize M P b
    return PolyList.add A B
  | .opp a => do
    let A ← normalize M P a
    return PolyList.neg A
  | .times a b => do
    let A ← normalize M P a
    let B ← normalize M P b
    return PolyList.mul A B
  | .quotient a d => do
    let A ← normalize M P a
    PolyList.ediv A d
  | .whenLe a b yes no => do
    let A ← normalize M P a
    let B ← normalize M P b
    if PolyList.nonneg (PolyList.add B (PolyList.neg A)) then normalize M P yes
    else if PolyList.nonneg (PolyList.add (PolyList.add A (PolyList.neg B)) [-1])
      then normalize M P no else none

theorem eval_normalize (M P x : ℤ) (hx : 0 ≤ x) (e : Expr)
    {v : List ℤ} (h : normalize M P e=some v) :
    PolyList.eval x v=eval (M+P*x) e := by
  induction e generalizing v with
  | constant c =>
    have he : [c]=v := Option.some.inj h
    subst v
    simp [PolyList.eval,eval]
  | var =>
    have he : [M,P]=v := Option.some.inj h
    subst v
    simp [PolyList.eval,eval,mul_comm]
  | plus a b ia ib =>
    cases ha : normalize M P a <;> simp [normalize,ha] at h
    rename_i A
    cases hb : normalize M P b <;> simp [hb] at h
    rename_i B
    subst v
    rw [PolyList.eval_add,ia ha,ib hb]
    rfl
  | opp a ia =>
    cases ha : normalize M P a <;> simp [normalize,ha] at h
    rename_i A
    subst v
    rw [PolyList.eval_neg,ia ha]
    rfl
  | times a b ia ib =>
    cases ha : normalize M P a <;> simp [normalize,ha] at h
    rename_i A
    cases hb : normalize M P b <;> simp [hb] at h
    rename_i B
    subst v
    rw [PolyList.eval_mul,ia ha,ib hb]
    rfl
  | quotient a d ia =>
    cases ha : normalize M P a <;> simp [normalize,ha] at h
    rename_i A
    rw [PolyList.eval_ediv x h,ia ha]
    rfl
  | whenLe a b yes no ia ib iy ino =>
    cases ha : normalize M P a <;> simp [normalize,ha] at h
    rename_i A
    cases hb : normalize M P b <;> simp [hb] at h
    rename_i B
    split at h
    · rename_i hs
      have h₀ := PolyList.eval_nonneg x hx hs
      rw [PolyList.eval_add,PolyList.eval_neg,ia ha,ib hb] at h₀
      rw [eval,if_pos (by omega)]
      exact iy h
    · split at h
      · rename_i hs
        have h₀ := PolyList.eval_nonneg x hx hs
        rw [PolyList.eval_add,PolyList.eval_add,PolyList.eval_neg,ia ha,ib hb] at h₀
        simp only [PolyList.eval,mul_zero,add_zero] at h₀
        rw [eval,if_neg (by omega)]
        exact ino h
      · contradiction

def verifies (M P : ℤ) (e : Expr) : Bool :=
  match normalize M P e with
  | some q => PolyList.nonneg q
  | none => false

theorem eval_verified {M P x : ℤ} {e : Expr} (hx : 0 ≤ x) (h : verifies M P e=true) :
    0 ≤ eval (M+P*x) e := by
  unfold verifies at h
  split at h
  · rename_i q hq
    rw [← eval_normalize M P x hx e hq]
    exact PolyList.eval_nonneg x hx h
  · contradiction

@[simp] theorem eval_var (x : ℤ) : eval x .var = x := rfl
@[simp] theorem eval_ofNat (x : ℤ) (n : ℕ) : eval x (OfNat.ofNat n : Expr) = n := rfl
@[simp] theorem eval_lit_0 (x : ℤ) : eval x (0:Expr) = 0 := rfl
@[simp] theorem eval_lit_1 (x : ℤ) : eval x (1:Expr) = 1 := rfl
@[simp] theorem eval_lit_2 (x : ℤ) : eval x (2:Expr) = 2 := rfl
@[simp] theorem eval_lit_3 (x : ℤ) : eval x (3:Expr) = 3 := rfl
@[simp] theorem eval_lit_4 (x : ℤ) : eval x (4:Expr) = 4 := rfl
@[simp] theorem eval_lit_5 (x : ℤ) : eval x (5:Expr) = 5 := rfl
@[simp] theorem eval_lit_13 (x : ℤ) : eval x (13:Expr) = 13 := rfl
@[simp] theorem eval_plus (x : ℤ) (a b : Expr) : eval x (a+b) = eval x a + eval x b := rfl
@[simp] theorem eval_opp (x : ℤ) (a : Expr) : eval x (-a) = -eval x a := rfl
@[simp] theorem eval_sub (x : ℤ) (a b : Expr) : eval x (a-b) = eval x a - eval x b := by
  change eval x a + -eval x b = _
  omega
@[simp] theorem eval_times (x : ℤ) (a b : Expr) : eval x (a*b) = eval x a * eval x b := rfl
@[simp] theorem eval_div (x d : ℤ) (a : Expr) : eval x (.quotient a d)=eval x a / d := rfl
@[simp] theorem eval_when (x : ℤ) (a b yes no : Expr) :
    eval x (.whenLe a b yes no) = if eval x a ≤ eval x b then eval x yes else eval x no := rfl

end CertExpr
end A047837

end

section

namespace A047837
namespace CertNum

open CertExpr

def period : ℕ → ℕ
  | 0 => 15
  | 1 => 48
  | _ => 120

def divBy (a : Expr) (d : ℤ) : Expr := .quotient a d
def minE (a b : Expr) : Expr := .whenLe a b a b
def maxE (a b : Expr) : Expr := .whenLe a b b a

def odd (c : ℕ) : Expr := if c=0 then 1 else 0
def extra (c : ℕ) : Expr := 1-odd c
def count (c : ℕ) (m : Expr) : Expr := 2*m+odd c
def lo (c : ℕ) (m : Expr) : Expr := if c=2 then m else m+1
def capacity (c : ℕ) (m : Expr) : Expr :=
  if c=0 then (2*m+1)*(2*m+1)
  else if c=1 then 4*m*m+m else 4*m*m-m

def goal (c : ℕ) (m : Expr) : Expr :=
  if c=0 then divBy ((2*m+1)*(capacity c m+1)) 2 else
  if c=1 then 4*m*m*m+2*m*m+divBy (5*m+4) 4 else
    4*m*m*m-2*m*m+divBy (5*m+2) 4

def slack (c : ℕ) (m : Expr) : Expr :=
  count c m * goal c m - divBy (capacity c m*(capacity c m+1)) 2

def bump (c : ℕ) (m : Expr) : Expr :=
  let h := slack c m
  .whenLe h 0 0 (minE h (maxE 1 (if c=1 then divBy (5*m) 4 else divBy (13*m) 20)))

def D (c : ℕ) (m : Expr) : Expr := capacity c (m+1)-capacity c m
def v (c : ℕ) (m : Expr) : Expr := D c m + bump c (m+1) - slack c (m+1)
def magicC (c : ℕ) (m : Expr) : Expr := 3*m-extra c

def G (c : ℕ) (m : Expr) : Expr :=
  goal c (m+1)-goal c m-3*capacity c m-magicC c m-3*count c m-3

def firstGap (c : ℕ) (m : Expr) : Expr := divBy (G c m) 3
def thirdGap (c : ℕ) (m : Expr) : Expr := G c m - 3*firstGap c m
def lastGap (c : ℕ) (m : Expr) : Expr :=
  D c m-3*count c m-extra c-firstGap c m-thirdGap c m

def special (c : ℕ) (m yes no : Expr) : Expr :=
  if c=2 then
    .whenLe (2*slack c (m+1)) (3*(m+1))
      (.whenLe (3*(m+1)) (2*slack c (m+1)) yes no) no
  else no

def start (c : ℕ) (m : Expr) : Expr :=
  special c m (v c m+1) (D c m-lastGap c m+1)

def finish (c : ℕ) (m : Expr) : Expr :=
  special c m (D c m) (.whenLe (slack c (m+1)) 0 (D c m) (v c m-1))

def bCount (c : ℕ) (m : Expr) : Expr :=
  special c m (divBy (3*m) 8+1)
    (if c=0 then divBy m 5+2 else if c=1 then divBy m 16+2 else divBy (2*m) 5+1)

def aCount (c : ℕ) (m : Expr) : Expr := lo c m+2-bCount c m
def target (c : ℕ) (m : Expr) : Expr := goal c (m+1)-(lo c m+2)*capacity c m

def rightSafe (c : ℕ) (m : Expr) : Expr :=
  .whenLe (slack c (m+1)) 0 0
    (special c m (start c m-v c m-1) (v c m-finish c m-1))

def checks (c : ℕ) : List Expr :=
  let m := Expr.var
  let d := D c m
  let u := v c m
  let e := bump c m
  let g := firstGap c m
  let p := thirdGap c m
  let j := lastGap c m
  let l := start c m
  let r := finish c m
  let a := aCount c m
  let b := bCount c m
  let T := target c m
  [g, p, j, g-e, u-(d-j+1), d-u, l-(d-j+1), d-r, rightSafe c m,
   a, g-(.whenLe e 0 0 1)-a, b-1, r-l-b,
   2*T-(a*(a+3)+b*(2*l+b-1)),
   a*(2*g-a-1)+b*(2*r-b+1)-2*T]

def verify (c j : ℕ) : Bool :=
  (checks c).all (fun e => CertExpr.verifies (64+(j:ℤ)) (period c) e)

theorem verified_at {c m : ℕ} (hm : 64 ≤ m)
    (hverify : ∀ j < period c, verify c j=true) :
    ∀ e ∈ checks c, 0 ≤ eval (m:ℤ) e := by
  intro e he
  let j := (m-64) % period c
  let q := (m-64) / period c
  have hp : 0 < period c := by
    rcases c with _|_|c <;> simp [period]
  have hj : j < period c := Nat.mod_lt _ hp
  have heq : j+period c*q=m-64 := Nat.mod_add_div _ _
  have hz : (m:ℤ)=64+(j:ℤ)+(period c:ℤ)*(q:ℤ) := by
    have hh : 64+j+period c*q=m := by omega
    exact_mod_cast hh.symm
  rw [hz]
  apply eval_verified (x:=(q:ℤ)) (Int.ofNat_nonneg _)
  exact List.all_eq_true.mp (hverify j hj) _ he

end CertNum
end A047837

end

section

namespace A047837
namespace Mode

def code : Mode → ℕ
  | .zero => 0
  | .plus => 1
  | .minus => 2

theorem code_le (mode : Mode) : mode.code ≤ 2 := by
  cases mode <;> decide

theorem eval_code_count (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) :
    CertExpr.eval x (CertNum.count mode.code e) = mode.count m := by
  cases mode <;> simp [CertNum.count,CertNum.odd,code,count,he]

theorem eval_code_lo (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) :
    CertExpr.eval x (CertNum.lo mode.code e) = mode.lo m := by
  cases mode <;> simp [CertNum.lo,code,lo,he]

private theorem modMinus_cap_le (m : ℕ) : m ≤ 4*m^2 := by
  cases m with
  | zero => decide
  | succ m => nlinarith

private theorem modMinus_goal_le (m : ℕ) : 2*m^2 ≤ 4*m^3 := by
  cases m with
  | zero => decide
  | succ m =>
    rw [pow_succ m.succ 2, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem eval_code_capacity (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) :
    CertExpr.eval x (CertNum.capacity mode.code e) = mode.capacity m := by
  have hK := modMinus_cap_le m
  cases mode <;> simp [CertNum.capacity,code,capacity,he,Nat.cast_sub hK] <;> ring

theorem eval_code_goal (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) :
    CertExpr.eval x (CertNum.goal mode.code e) = mode.goal m := by
  have hS := modMinus_goal_le m
  have hK := eval_code_capacity .zero he
  cases mode with
  | zero =>
    change CertExpr.eval x (CertNum.capacity 0 e) = _ at hK
    simp only [CertNum.goal,CertNum.divBy,code,if_true,CertExpr.eval_div,CertExpr.eval_times,
      CertExpr.eval_plus,CertExpr.eval_lit_1,CertExpr.eval_lit_2,he,hK,goal,
      Int.natCast_ediv,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,capacity, Nat.cast_pow]
  | plus =>
    simp only [CertNum.goal,CertNum.divBy,code,show (1:ℕ) ≠ 0 by decide,if_false,if_true,
      CertExpr.eval_div,CertExpr.eval_times,CertExpr.eval_plus,CertExpr.eval_lit_2,
      CertExpr.eval_lit_4,CertExpr.eval_lit_5,he,goal,Int.natCast_ediv,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
    ring
  | minus =>
    simp only [CertNum.goal,CertNum.divBy,code,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,
      if_false,CertExpr.eval_div,CertExpr.eval_times,CertExpr.eval_plus,CertExpr.eval_sub,
      CertExpr.eval_lit_2,CertExpr.eval_lit_4,CertExpr.eval_lit_5,he,goal,Int.natCast_ediv,
      Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub hS]
    ring

theorem eval_code_slack (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) (hm : mode.base ≤ m) :
    CertExpr.eval x (CertNum.slack mode.code e) = mode.slack m := by
  have ht := mode.total_le m hm
  simp only [CertNum.slack,CertExpr.eval_sub,CertExpr.eval_times,CertNum.divBy,
    CertExpr.eval_div,CertExpr.eval_plus,CertExpr.eval_lit_0,CertExpr.eval_lit_1,
    eval_code_capacity mode he,eval_code_count mode he,eval_code_goal mode he]
  rw [slack,Nat.cast_sub ht]
  change _ = _ - ((mode.capacity m*(mode.capacity m+1)/2 : ℕ):ℤ)
  push_cast
  rfl

theorem eval_code_bump (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) (hm : mode.base ≤ m) :
    CertExpr.eval x (CertNum.bump mode.code e) = mode.bump m := by
  have hh := eval_code_slack mode he hm
  have hnon : (0:ℤ) ≤ mode.slack m := Int.natCast_nonneg _
  unfold bump CertNum.bump
  simp only [CertExpr.eval_when,hh,CertExpr.eval_lit_0,CertExpr.eval_lit_1]
  by_cases hz : mode.slack m=0
  · simp [hz]
  · rw [if_neg hz,if_neg (by omega)]
    cases mode with
    | zero => exact False.elim (hz (zero_slack m))
    | plus =>
      change CertExpr.eval x (CertNum.slack 1 e) = ↑(Mode.plus.slack m) at hh
      simp only [code,show (1:ℕ)=1 by rfl,if_true] 
      rw [Nat.cast_min,Nat.cast_max]
      simp [CertNum.minE,CertNum.maxE,CertNum.divBy,he,hh,min_def,max_def]
    | minus =>
      change CertExpr.eval x (CertNum.slack 2 e) = ↑(Mode.minus.slack m) at hh
      simp only [code,show (2:ℕ) ≠ 1 by decide,if_false]
      rw [Nat.cast_min,Nat.cast_max]
      simp [CertNum.minE,CertNum.maxE,CertNum.divBy,he,hh,min_def,max_def]

theorem eval_code_magic (mode : Mode) {x : ℤ} {e : CertExpr.Expr} {m : ℕ}
    (he : CertExpr.eval x e = m) (hm : mode.base ≤ m) :
    CertExpr.eval x (CertNum.magicC mode.code e) = magic mode.odd m := by
  cases mode <;>
    simp [CertNum.magicC,CertNum.extra,CertNum.odd,code,he,magic,odd,base] at hm ⊢ <;> omega

theorem code_count (mode : Mode) (m : ℕ) : mode.count m = width mode.odd m := by
  cases mode <;> rfl

theorem eval_code_extra (mode : Mode) (x : ℤ) :
    CertExpr.eval x (CertNum.extra mode.code) = (if mode.odd then 0 else 1 : ℕ) := by
  cases mode <;> rfl

end Mode
end A047837

end

section

namespace A047837

open Finset

private theorem nonterminal_subset_step {n k : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range n) (hc : S.card=k) (hk : k ≤ n) (hne : S ≠ Ico (n-k) n) :
    ∃ j ∈ S, j+1 < n ∧ j+1∉S := by
  have htop : (Ico (n-k) n).card=k := by rw [Nat.card_Ico]; omega
  have hnot : ¬ Ico (n-k) n ⊆ S := by
    intro h
    exact hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨y, hy, hyS⟩ := not_subset.mp hnot
  have hnot' : ¬ S ⊆ Ico (n-k) n := by
    intro h
    exact hne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨x, hx, hxT⟩ := not_subset.mp hnot'
  have hxn := mem_range.mp (hS hx)
  have hy' := mem_Ico.mp hy
  have hxy : x < y := by
    rw [mem_Ico] at hxT
    omega
  let U := S.filter (· < y)
  have hU : U.Nonempty := ⟨x, mem_filter.mpr ⟨hx,hxy⟩⟩
  let j := U.max' hU
  have hj := mem_filter.mp (max'_mem _ hU)
  refine ⟨j, hj.1, by omega, ?_⟩
  intro hj'
  by_cases he : j+1=y
  · exact hyS (he ▸ hj')
  · have hm : j+1 ≤ j := le_max' U _ (mem_filter.mpr ⟨hj',by omega⟩)
    omega

/-- A subset with fixed size can approximate an intermediate sum within the largest adjacent gap. -/
theorem subset_sum_near {n k : ℕ} (f : ℕ → ℤ) (hk : k ≤ n) {d t : ℤ}
    (hd : 0 < d) (hstep : ∀ i, i+1 < n → 0 < f (i+1)-f i ∧ f (i+1)-f i ≤ d)
    (ht₀ : (∑ i ∈ range k,f i) ≤ t) (ht₁ : t ≤ ∑ i ∈ Ico (n-k) n,f i) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ S.card=k ∧
      t-d+1 ≤ ∑ i ∈ S,f i ∧ (∑ i ∈ S,f i) ≤ t := by
  let candidates := ((range n).powersetCard k).filter (fun S => (∑ i ∈ S,f i) ≤ t)
  have hb : range k ∈ candidates :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨range_mono hk,card_range _⟩, ht₀⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image candidates (fun U => ∑ i ∈ U,f i) ⟨_,hb⟩
  have hs := mem_filter.mp hS
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs.1
  refine ⟨S,hsub,hcard,?_ ,hs.2⟩
  by_contra! hshort
  have hne : S ≠ Ico (n-k) n := by
    intro he
    rw [he] at hshort
    omega
  obtain ⟨j,hj,hjn,hj'⟩ := nonterminal_subset_step hsub hcard hk hne
  obtain ⟨hpos,hle⟩ := hstep j hjn
  let U := insert (j+1) (S.erase j)
  have hu : j+1∉S.erase j := fun h => hj' (mem_of_mem_erase h)
  have hUsub : U⊆range n := by
    intro u hu'
    rcases mem_insert.mp hu' with rfl | hu'
    · exact mem_range.mpr hjn
    · exact hsub (mem_of_mem_erase hu')
  have hUcard : U.card=k := by
    rw [card_insert_of_notMem hu, card_erase_of_mem hj, hcard]
    have := card_pos.mpr (show S.Nonempty from ⟨j,hj⟩)
    omega
  have hUsum : (∑ i ∈ U,f i)=(∑ i ∈ S,f i)+f (j+1)-f j := by
    rw [sum_insert hu, sum_erase_eq_sub (f := f) hj]
    omega
  have hUm : U ∈ candidates := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨hUsub,hUcard⟩,by rw [hUsum]; omega⟩
  have := hmax U hUm
  rw [hUsum] at this
  omega

/-- A short contiguous interval supplies exact correction for a selection with gap at most two. -/
theorem combine_subset_sums {n k N K : ℕ} (f g : ℕ → ℤ) (hk : k ≤ n) (hK : K ≤ N)
    (hf : ∀ i, i+1 < n → 0 < f (i+1)-f i ∧ f (i+1)-f i ≤ 2)
    (hg : ∀ i, i+1 < N → g (i+1)-g i=1)
    {t : ℤ} (ht₀ : (∑ i ∈ range k,f i)+(∑ i ∈ range K,g i) ≤ t)
    (ht₁ : t ≤ (∑ i ∈ Ico (n-k) n,f i)+(∑ i ∈ Ico (N-K) N,g i))
    (hwidth : (∑ i ∈ range K,g i)+1 ≤ ∑ i ∈ Ico (N-K) N,g i) :
    ∃ S T : Finset ℕ, S⊆range n ∧ T⊆range N ∧ S.card=k ∧ T.card=K ∧
      (∑ i ∈ S,f i)+(∑ i ∈ T,g i)=t := by
  let u := t-∑ i ∈ range K,g i
  have hu₀ : (∑ i ∈ range k,f i) ≤ u := by dsimp [u]; omega
  obtain ⟨S,hS,hcard,hlo,hhi⟩ :
      ∃ S : Finset ℕ, S⊆range n ∧ S.card=k ∧
        (∑ i ∈ range K,g i) ≤ t-∑ i ∈ S,f i ∧
        t-∑ i ∈ S,f i ≤ ∑ i ∈ Ico (N-K) N,g i := by
    by_cases hu₁ : u ≤ ∑ i ∈ Ico (n-k) n,f i
    · obtain ⟨S,hs,hc,hlo,hhi⟩ := subset_sum_near f hk (by decide : (0:ℤ) < 2) hf hu₀ hu₁
      dsimp [u] at hlo hhi
      exact ⟨S,hs,hc,by omega,by omega⟩
    · refine ⟨Ico (n-k) n,fun i hi => mem_range.mpr (mem_Ico.mp hi).2, ?_, ?_, ?_⟩
      · rw [Nat.card_Ico]; omega
      · dsimp [u] at hu₁
        omega
      · omega
  obtain ⟨T,hT,hTcard,hlo',hhi'⟩ :=
    subset_sum_near g hK (by decide : (0:ℤ) < 1) (fun i hi => by rw [hg i hi]; decide) hlo hhi
  exact ⟨S,T,hS,hT,hcard,hTcard,by omega⟩

end A047837

end

section

namespace A047837

open Finset

private theorem range_affine (A : ℤ) (b : ℕ) :
    2*(∑ i ∈ range b,(A+(i:ℤ)))=(b:ℤ)*(2*A+b-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

private theorem suffix_affine (A : ℤ) {N b : ℕ} (hb : b ≤ N) :
    2*(∑ i ∈ Ico (N-b) N,(A+(i:ℤ)))=(b:ℤ)*(2*A+2*N-b-1) := by
  let fn : ℕ ↪ ℕ := ⟨fun i => N-b+i,fun i j h => by change N-b+i=N-b+j at h; omega⟩
  have he : (range b).map fn = Ico (N-b) N := by
    ext i
    simp only [mem_map,mem_range,mem_Ico]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change N-b ≤ N-b+j ∧ N-b+j < N
      omega
    · intro hi
      refine ⟨i-(N-b),by omega,?_⟩
      change N-b+(i-(N-b))=i
      omega
  rw [← he,sum_map]
  have h : (∑ i ∈ range b,(A+((fn i : ℕ):ℤ))) =
      ∑ i ∈ range b,((A+((N-b : ℕ):ℤ))+(i:ℤ)) := by
    apply sum_congr rfl
    intro i _
    change A+(((N-b+i : ℕ)):ℤ)=A+((N-b : ℕ):ℤ)+(i:ℤ)
    push_cast
    ring
  rw [h,range_affine,Nat.cast_sub hb]
  ring

def skipOffset (e i : ℕ) : ℕ := i+1+(if e ≠ 0 ∧ e ≤ i+1 then 1 else 0)

private theorem skip_inj (e : ℕ) : Function.Injective (skipOffset e) := by
  intro i j h
  unfold skipOffset at h
  split_ifs at h <;> omega

private theorem skip_le {e g i : ℕ} (hi : i < g-(if e=0 then 0 else 1)) :
    1 ≤ skipOffset e i ∧ skipOffset e i ≤ g ∧ (e=0 ∨ skipOffset e i ≠ e) := by
  unfold skipOffset
  split_ifs <;> by_cases he : e=0 <;> simp [he] at hi ⊢ <;> omega

/-- Choose a row of total T from a first interval missing e and a later contiguous interval. -/
theorem choose_row {e g L U a b : ℕ} {T : ℤ}
    (hsep : g < L) (ha : a ≤ g-(if e=0 then 0 else 1)) (hb₀ : 0 < b)
    (hb : b < U+1-L)
    (hT₀ : (a:ℤ)*(a+3)+(b:ℤ)*(2*L+b-1) ≤ 2*T)
    (hT₁ : 2*T ≤ (a:ℤ)*(2*g-a-1)+(b:ℤ)*(2*U-b+1)) :
    ∃ X : Finset ℕ, X.card=a+b ∧ (∑ x ∈ X,(x:ℤ))=T ∧
      ∀ x ∈ X, (1 ≤ x ∧ x ≤ g ∧ (e=0 ∨ x ≠ e)) ∨ (L ≤ x ∧ x ≤ U) := by
  let n := g-(if e=0 then 0 else 1)
  let N := U+1-L
  have hN : L+N=U+1 := by dsimp [N] at hb ⊢; omega
  have hb' : b ≤ N := Nat.le_of_lt hb
  let f (i : ℕ) : ℤ := (skipOffset e i : ℕ)
  let q (i : ℕ) : ℤ := (L+i : ℕ)
  have hf (i : ℕ) (_ : i+1 < n) : 0 < f (i+1)-f i ∧ f (i+1)-f i ≤ 2 := by
    dsimp [f,skipOffset]
    push_cast
    split_ifs <;> omega
  have hq (i : ℕ) (_ : i+1 < N) : q (i+1)-q i=1 := by
    dsimp [q]
    push_cast
    ring
  have hminf : (∑ i ∈ range a,f i) ≤ ∑ i ∈ range a, ((2:ℤ)+(i:ℤ)) := by
    apply sum_le_sum
    intro i _
    dsimp [f,skipOffset]
    push_cast
    split_ifs <;> omega
  have hmaxf : (∑ i ∈ Ico (n-a) n, ((1:ℤ)+(i:ℤ))) ≤ ∑ i ∈ Ico (n-a) n,f i := by
    apply sum_le_sum
    intro i _
    dsimp [f,skipOffset]
    push_cast
    split_ifs <;> omega
  have hqmin : 2*(∑ i ∈ range b,q i)=(b:ℤ)*(2*L+b-1) := by
    simpa [q,Nat.cast_add] using range_affine (L:ℤ) b
  have hqmax : 2*(∑ i ∈ Ico (N-b) N,q i)=(b:ℤ)*(2*U-b+1) := by
    have h := suffix_affine (L:ℤ) hb'
    simp only [← Nat.cast_add] at h
    rw [show (2*(L:ℤ)+2*N-(b:ℤ)-1) = (2*(U:ℤ)-b+1) by omega] at h
    exact h
  have hfmin := range_affine 2 a
  have hfmax := suffix_affine 1 ha
  have hn : (g:ℤ)-1 ≤ n := by
    dsimp [n]
    split_ifs <;> omega
  have hfmax' : (a:ℤ)*(2*g-a-1) ≤
      2*(∑ i ∈ Ico (n-a) n,((1:ℤ)+(i:ℤ))) := by
    rw [hfmax]
    apply mul_le_mul_of_nonneg_left (by omega)
    omega
  have ht₀ : (∑ i ∈ range a,f i)+(∑ i ∈ range b,q i) ≤ T := by
    rw [show (a:ℤ)*(a+3)=2*(∑ i ∈ range a, ((2:ℤ)+(i:ℤ))) by
      rw [hfmin]; ring, ← hqmin] at hT₀
    omega
  have ht₁ : T ≤ (∑ i ∈ Ico (n-a) n,f i)+(∑ i ∈ Ico (N-b) N,q i) := by
    rw [← hqmax] at hT₁
    omega
  have hw : (∑ i ∈ range b,q i)+1 ≤ ∑ i ∈ Ico (N-b) N,q i := by
    have hpos : (1:ℤ) ≤ (b:ℤ)*((N:ℤ)-b) :=
      one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    have he : (b:ℤ)*(2*U-b+1) - (b:ℤ)*(2*L+b-1)=2*((b:ℤ)*((N:ℤ)-b)) := by
      have hz : (U:ℤ)=(L:ℤ)+(N:ℤ)-1 := by omega
      rw [hz]
      ring
    rw [← hqmax,← hqmin] at he
    omega
  obtain ⟨I,J,hI,hJ,hIcard,hJcard,hSum⟩ := combine_subset_sums f q ha hb' hf hq ht₀ ht₁ hw
  let A := I.image (skipOffset e)
  let B := J.image (L+·)
  have hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ g ∧ (e=0 ∨ x ≠ e) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact skip_le (mem_range.mp (hI hi))
  have hB : ∀ x ∈ B, L ≤ x ∧ x ≤ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hJ hi)
    omega
  have hAB : Disjoint A B := disjoint_left.mpr fun x hx hy => by
    have := (hA x hx).2.1
    have := (hB x hy).1
    omega
  have hLin : Function.Injective (L+·) := fun i j h => by change L+i=L+j at h; omega
  refine ⟨A∪B,?_,?_,?_⟩
  · rw [card_union_of_disjoint hAB]
    dsimp [A,B]
    rw [card_image_of_injective _ (skip_inj e),card_image_of_injective _ hLin,hIcard,hJcard]
  · rw [sum_union hAB]
    dsimp [A,B]
    rw [sum_image (skip_inj e).injOn,sum_image hLin.injOn]
    exact hSum
  · intro x hx
    exact (mem_union.mp hx).imp (hA x) (hB x)

end A047837

end

section

namespace A047837
namespace Mode

open Finset

def addedCount (mode : Mode) (m : ℕ) : ℤ :=
  (mode.capacity (m+1):ℤ)-mode.capacity m

def removedPosition (mode : Mode) (m : ℕ) : ℤ :=
  mode.addedCount m+mode.bump (m+1)-mode.slack (m+1)

def newTarget (mode : Mode) (m : ℕ) : ℤ :=
  (mode.goal (m+1):ℤ)-(mode.lo m+2:ℤ)*mode.capacity m

structure LargeBounds (mode : Mode) (m : ℕ) where
  g : ℤ
  p : ℤ
  j : ℤ
  left : ℤ
  right : ℤ
  a : ℤ
  b : ℤ
  g_nonneg : 0 ≤ g
  p_nonneg : 0 ≤ p
  j_nonneg : 0 ≤ j
  old_hole : mode.bump m ≤ g
  new_hole : mode.addedCount m-j+1 ≤ mode.removedPosition m
  budget : 3*(mode.count m:ℤ)+(if mode.odd then 0 else 1)+g+p+j=mode.addedCount m
  offset_sum :
    (mode.goal m:ℤ)+3*mode.capacity m+magic mode.odd m+3*mode.count m+3+3*g+p=
      mode.goal (m+1)
  left_bound : mode.addedCount m-j+1 ≤ left
  right_bound : right ≤ mode.addedCount m
  right_safe : mode.slack (m+1)=0 ∨ right < mode.removedPosition m ∨ mode.removedPosition m < left
  a_nonneg : 0 ≤ a
  a_card : a ≤ g-(if mode.bump m=0 then 0 else 1)
  b_pos : 1 ≤ b
  b_card : left+b ≤ right
  total_card : a+b=mode.lo m+2
  min_sum : a*(a+3)+b*(2*left+b-1) ≤ 2*mode.newTarget m
  max_sum : 2*mode.newTarget m ≤ a*(2*g-a-1)+b*(2*right-b+1)

theorem valid_step_from_bounds {mode : Mode} {m : ℕ} (hm : mode.base ≤ m)
    (d : mode.LargeBounds m) : ∃ L M N X, mode.ValidStep m L M N X := by
  obtain ⟨g,p,j,l,u,a,b,hg,hp,hj,he,hv,hbudget,hoffset,hl,hu,hsafe,ha,hac,hb,hbc,hcard,hmin,hmax⟩ := d
  let K := mode.capacity m
  let K' := mode.capacity (m+1)
  let e := mode.bump m
  let e' := mode.bump (m+1)
  let h := mode.slack m
  let h' := mode.slack (m+1)
  let s := width mode.odd m
  let s' := markedWidth mode.odd m
  let v := mode.removedPosition m
  let D := mode.addedCount m
  have hDdef : D=(K':ℤ)-K := rfl
  have hvdef : v=D+e'-h' := rfl
  have hw : mode.count m=s := by cases mode <;> rfl
  have hw' : (s':ℤ)=(s:ℤ)+(if mode.odd then 0 else 1) := by
    cases mode <;> simp [s',s,markedWidth,odd]
  change (e:ℤ) ≤ g at he
  change D-j+1 ≤ v at hv
  rw [hw,← show (s':ℤ)-(s:ℤ)=(if mode.odd then 0 else 1) by omega] at hbudget
  have hbudget' : 2*(s:ℤ)+s'+g+p+j=D := by omega
  have hsep : (K:ℤ)+e < (K':ℤ)+e'-h' := by
    omega
  have hΔ : K ≤ K' := by
    omega
  have hΔcast : ((K'-K : ℕ):ℤ)=D := Nat.cast_sub hΔ
  have hpos : K'+e'-h' ≥ K := by omega
  have hraw : ((K'+e'-h'-K : ℕ):ℤ)=v := by
    have hsub : h' ≤ K'+e' := by omega
    rw [Nat.cast_sub hpos,Nat.cast_sub hsub,Nat.cast_add]
    unfold v removedPosition addedCount K K' e' h'
    omega
  have hrem : ((mode.removedOffset m : ℕ):ℤ) = if h'=0 then 0 else v := by
    unfold removedOffset
    change (((if h'=0 then 0 else K'+e'-h'-K):ℕ):ℤ) = _
    split_ifs <;> simp [hraw]
  let gN := g.toNat
  let lN := l.toNat
  let uN := u.toNat
  let aN := a.toNat
  let bN := b.toNat
  have hgN : (gN:ℤ)=g := Int.toNat_of_nonneg hg
  have hlN : (lN:ℤ)=l := Int.toNat_of_nonneg (by change D-j+1 ≤ l at hl; omega)
  have huN : (uN:ℤ)=u := Int.toNat_of_nonneg (by change D-j+1 ≤ l at hl; omega)
  have haN : (aN:ℤ)=a := Int.toNat_of_nonneg ha
  have hbN : (bN:ℤ)=b := Int.toNat_of_nonneg (by omega)
  have hlg : gN < lN := by change D-j+1 ≤ l at hl; omega
  have hacN : aN ≤ gN-(if e=0 then 0 else 1) := by
    change a ≤ g-(if e=0 then 0 else 1) at hac
    by_cases he0 : e=0
    · simp only [if_pos he0] at hac ⊢
      omega
    · simp only [if_neg he0] at hac ⊢
      omega
  have hbNpos : 0 < bN := by omega
  have hbcN : bN < uN+1-lN := by omega
  obtain ⟨Y,hYcard,hYsum,hYmem⟩ :=
    choose_row hlg hacN hbNpos hbcN (by simpa only [hgN,hlN,huN,haN,hbN] using hmin)
      (by simpa only [hgN,hlN,huN,haN,hbN] using hmax)
  let L := gN+1
  let M := L+s
  let N := M+s+p.toNat
  have hpN : (p.toNat:ℤ)=p := Int.toNat_of_nonneg hp
  have hL : (L:ℤ)=g+1 := by dsimp [L]; push_cast; omega
  have hM : (M:ℤ)=g+1+s := by dsimp only [M]; push_cast; omega
  have hN : (N:ℤ)=g+1+2*(s:ℤ)+p := by dsimp only [N]; push_cast; omega
  have hL₀ : 1 ≤ L := by dsimp [L]; omega
  have hM₀ : 1 ≤ M := by dsimp [M]; omega
  have hN₀ : 1 ≤ N := by dsimp [N,M]; omega
  have hw₀ : L+s=M := rfl
  have hw₁ : M+s ≤ N := by dsimp [N]; omega
  have hEnd : (N:ℤ)+s'=D-j+1 := by omega
  have hW : s ≤ s' := by omega
  have hU₀ : L+s ≤ K'-K+1 := by omega
  have hU₁ : M+s ≤ K'-K+1 := by omega
  have hU₂ : N+s' ≤ K'-K+1 := by omega
  have clearBefore {x : ℕ} (hx : x < L) : avoidsColumns mode.odd m L M N x :=
    ⟨Or.inl hx,Or.inl (by omega),Or.inl (by omega)⟩
  have clearAfter {x : ℕ} (hx : N+s' ≤ x) : avoidsColumns mode.odd m L M N x :=
    ⟨Or.inr (Or.inl (by omega)),Or.inr (Or.inl (by omega)),Or.inr (Or.inl hx)⟩
  have hOldHole : avoidsColumns mode.odd m L M N e := clearBefore (by omega)
  have hNewHole : avoidsColumns mode.odd m L M N (mode.removedOffset m) := by
    by_cases hh : h'=0
    · apply clearBefore
      rw [if_pos hh] at hrem
      omega
    · apply clearAfter
      rw [if_neg hh] at hrem
      omega
  have hCols : goodColumns mode.odd m (K'-K) e (mode.removedOffset m) L M N :=
    ⟨hL₀,hM₀,hN₀,hU₀,hU₁,hU₂,⟨hw₀.le,Or.inr (Or.inr hw₁)⟩,hOldHole,hNewHole⟩
  have hSelected {x : ℕ} (hx : x∈Y) :
      1 ≤ x ∧ x ≤ K'-K ∧ x ≠ e ∧ (h'=0 ∨ (x:ℤ) ≠ v) ∧ avoidsColumns mode.odd m L M N x := by
    change D-j+1 ≤ l at hl
    change u ≤ D at hu
    change h'=0 ∨ u < v ∨ v < l at hsafe
    rcases hYmem x hx with ⟨hx₀,hx₁,hx₂⟩|⟨hx₀,hx₁⟩
    · exact ⟨hx₀,by omega,by omega,Or.inr (by omega),clearBefore (by omega)⟩
    · refine ⟨by omega,by omega,by omega,?_,clearAfter (by omega)⟩
      rcases hsafe with hh|hh|hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  let addK : ℕ ↪ ℕ := ⟨(K+·),fun i k hk => by change K+i=K+k at hk; omega⟩
  let X := Y.map addK
  refine ⟨L,M,N,X,?_,hCols,?_,?_,?_,?_,?_⟩
  · omega
  · rw [hw] at hoffset
    exact_mod_cast (show (mode.goal m:ℤ)+3*K+L+M+N+magic mode.odd m=mode.goal (m+1) by omega)
  · dsimp only [X]
    rw [card_map,hYcard]
    omega
  · have hcardY : (Y.card:ℤ)=(mode.lo m:ℤ)+2 := by omega
    apply Int.ofNat.inj
    change ((∑ x ∈ X, x : ℕ):ℤ)=(mode.goal (m+1):ℤ)
    rw [Nat.cast_sum]
    change (∑ x ∈ Y.map addK,(x:ℤ))=_
    rw [sum_map]
    change (∑ x ∈ Y,((K+x:ℕ):ℤ))=_
    push_cast
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hYsum,hcardY]
    change (mode.lo m+2:ℤ)*K+((mode.goal (m+1):ℤ)-(mode.lo m+2:ℤ)*K)=_
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    change K+i ∈ activePool K' h' e' \ activePool K h e
    obtain ⟨hi₀,hi₁,hi₂,hi₃,_⟩ := hSelected hi
    refine mem_added_regular (by omega) (by omega) (Or.inr (by omega)) ?_
    refine hi₃.elim Or.inl (fun hn => Or.inr ?_)
    intro eq
    apply hn
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    change avoidsColumns mode.odd m L M N (K+i-K)
    rw [show K+i-K=i by omega]
    exact (hSelected hi).2.2.2.2

end Mode
end A047837

end

section

namespace A047837
namespace CertNum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem tableZero : (List.range 15).all (verify 0) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem tablePlus : (List.range 48).all (verify 1) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem tableMinus : (List.range 120).all (verify 2) = true := by decide

theorem verified {c m : ℕ} (hc : c ≤ 2) (hm : 64 ≤ m) :
    ∀ e ∈ checks c, 0 ≤ CertExpr.eval (m:ℤ) e := by
  apply verified_at hm
  intro j hj
  have he : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases he with rfl|rfl|rfl
  · exact List.all_eq_true.mp tableZero _ (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp tablePlus _ (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp tableMinus _ (List.mem_range.mpr hj)

end CertNum
end A047837

end

section

namespace A047837
namespace Mode

open CertExpr

private theorem eval_special (c : ℕ) (x : ℤ) (e yes no : Expr) :
    eval x (CertNum.special c e yes no) =
      if c=2 ∧ eval x (2*CertNum.slack c (e+1)) = eval x (3*(e+1))
      then eval x yes else eval x no := by
  unfold CertNum.special
  by_cases h : c=2
  · simp only [h,if_true,true_and,eval_when]
    split_ifs <;> omega
  · simp [h]

set_option maxHeartbeats 1500000 in
private def bounds_large (mode : Mode) (m : ℕ) (hm : 64 ≤ m) :
    mode.LargeBounds m := by
  let x : ℤ := m
  let g := eval x (CertNum.firstGap mode.code Expr.var)
  let p := eval x (CertNum.thirdGap mode.code Expr.var)
  let j := eval x (CertNum.lastGap mode.code Expr.var)
  let l := eval x (CertNum.start mode.code Expr.var)
  let u := eval x (CertNum.finish mode.code Expr.var)
  let a := eval x (CertNum.aCount mode.code Expr.var)
  let b := eval x (CertNum.bCount mode.code Expr.var)
  have hm₀ : mode.base ≤ m := by cases mode <;> simp [base] <;> omega
  have hm₁ : mode.base ≤ m+1 := by omega
  have h₀ : eval x Expr.var = (m:ℤ) := rfl
  have h₁ : eval x (Expr.var+1) = ((m+1:ℕ):ℤ) := by simp [h₀]
  have hC := eval_code_count mode h₀
  have hK := eval_code_capacity mode h₀
  have hK' := eval_code_capacity mode h₁
  have hS := eval_code_goal mode h₀
  have hS' := eval_code_goal mode h₁
  have hslack := eval_code_slack mode h₁ hm₁
  have hB := eval_code_bump mode h₀ hm₀
  have hB' := eval_code_bump mode h₁ hm₁
  have hM := eval_code_magic mode h₀ hm₀
  have hextra := eval_code_extra mode x
  have hr := eval_code_lo mode h₀
  have hD : eval x (CertNum.D mode.code Expr.var) = mode.addedCount m := by
    simp only [CertNum.D,eval_sub,hK,hK',addedCount]
  have hV : eval x (CertNum.v mode.code Expr.var) = mode.removedPosition m := by
    simp only [CertNum.v,eval_sub,eval_plus,hD,hB',hslack,removedPosition]
  have hT : eval x (CertNum.target mode.code Expr.var) = mode.newTarget m := by
    simp only [CertNum.target,eval_sub,eval_times,eval_plus,hS',hr,hK,eval_lit_2,newTarget]
  have collected := CertNum.verified mode.code_le hm
  change ∀ q∈CertNum.checks mode.code, 0 ≤ eval x q at collected
  simp only [CertNum.checks,List.forall_mem_cons] at collected
  obtain ⟨hg,hp,hj,hOld,hNew,_,hLeft,hRight,hSafe,ha,hSize,hb,hfit,hmin,hmax,_⟩ := collected
  have hpdef : p = eval x (CertNum.G mode.code Expr.var)-3*g := by
    simp only [p,CertNum.thirdGap,eval_sub,eval_times,eval_lit_3,g]
  have hG : eval x (CertNum.G mode.code Expr.var) =
      (mode.goal (m+1):ℤ)-mode.goal m-3*mode.capacity m-
        magic mode.odd m-3*mode.count m-3 := by
    simp only [CertNum.G,eval_sub,eval_times,eval_lit_3,hS,hS',hK,hM,hC]
  have hjdef : j = mode.addedCount m-3*mode.count m-(if mode.odd then 0 else 1 : ℕ)-g-p := by
    simp only [j,CertNum.lastGap,eval_sub,eval_times,eval_lit_3,hD,hC,hextra,g,p]
  have hExtra : ((if mode.odd then 0 else 1 : ℕ):ℤ) = (if mode.odd then 0 else 1 : ℤ) := by
    split_ifs <;> rfl
  have hIf : eval x (.whenLe (CertNum.bump mode.code Expr.var) 0 0 1) =
      (if mode.bump m=0 then 0 else 1 : ℤ) := by
    rw [eval_when,eval_lit_0,eval_lit_1,hB]
    have hb₀ : ((mode.bump m:ℤ) ≤ 0) ↔ mode.bump m=0 := by omega
    simp only [hb₀]
  have hSum : a+b=mode.lo m+2 := by
    simp only [a,CertNum.aCount,eval_sub,eval_plus,eval_lit_2,hr,b]
    omega
  have hRightSafe : mode.slack (m+1)=0 ∨ u < mode.removedPosition m ∨ mode.removedPosition m < l := by
    by_cases hz : mode.slack (m+1)=0
    · exact Or.inl hz
    · have hn : ¬ ((mode.slack (m+1):ℤ) ≤ 0) := by omega
      simp only [CertNum.rightSafe,eval_when,eval_lit_0,hslack,if_neg hn,
        eval_special,eval_sub,eval_lit_1,hV] at hSafe
      change 0 ≤ (if mode.code=2 ∧ eval x (2*CertNum.slack mode.code (Expr.var+1)) =
          eval x (3*(Expr.var+1)) then l - mode.removedPosition m - 1 else
          mode.removedPosition m - u - 1) at hSafe
      right
      split at hSafe
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  rw [hG] at hpdef
  rw [hExtra] at hjdef
  simp only [eval_sub,eval_plus,eval_times,eval_lit_1,eval_lit_2,eval_lit_3,hD,hV,hIf,hT,
    hB] at hOld hNew hLeft hRight hSize hb hfit hmin hmax
  change 0 ≤ g-(mode.bump m:ℤ) at hOld
  change 0 ≤ mode.removedPosition m-(mode.addedCount m-j+1) at hNew
  change 0 ≤ l-(mode.addedCount m-j+1) at hLeft
  change 0 ≤ mode.addedCount m-u at hRight
  change 0 ≤ g-(if mode.bump m=0 then 0 else 1)-a at hSize
  change 0 ≤ b-1 at hb
  change 0 ≤ u-l-b at hfit
  change 0 ≤ 2*mode.newTarget m-(a*(a+3)+b*(2*l+b-1)) at hmin
  change 0 ≤ a*(2*g-a-1)+b*(2*u-b+1)-2*mode.newTarget m at hmax
  exact ⟨g,p,j,l,u,a,b,hg,hp,hj,by omega,by omega,by omega,by omega,by omega,by omega,
    hRightSafe,ha,by omega,by omega,by omega,hSum,by omega,by omega⟩

theorem large_valid (mode : Mode) (m : ℕ) (hm : 64 ≤ m) :
    ∃ L M N X, mode.ValidStep m L M N X :=
  valid_step_from_bounds (by cases mode <;> simp [base] <;> omega) (bounds_large mode m hm)

end Mode
end A047837

end

section

theorem OMA.solution : type_of% @OMA.S_oeis_a047837.main := by
  apply A047837.Mode.solution_of_steps
  intro mode m hm
  by_cases h : m < 64
  · exact mode.small_valid m hm h
  · exact mode.large_valid m (by omega)

end
