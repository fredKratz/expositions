import OMAStatements.S_arxiv_2307_06517

open scoped BigOperators
namespace MacdonaldFlow

abbrev State := Fin 7 → ℤ

def dot (l s : State) : ℤ := ∑ c, l c * s c

@[simp] theorem dot_zero (l : State) : dot l 0 = 0 := by simp [dot]
@[simp] theorem dot_sub (l s t : State) : dot l (s-t) = dot l s - dot l t := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem dot_smul (l s : State) (k : ℤ) : dot l (k • s) = k * dot l s := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

def eval (v : ℕ → State) : ℕ → State → ℤ
  | 0, s => if s = 0 then 1 else 0
  | n+1, s => ∑ k : Fin 7, eval v n (s - (k : ℤ) • v n)

theorem eval_zero_of_dot_neg (v : ℕ → State) (l : State) (n : ℕ) (s : State)
    (hv : ∀ j   <   n, 0 ≤ dot l (v j)) (hs : dot l s   <   0) : eval v n s = 0 := by
  induction n generalizing s with
  | zero =>
    have hne : s ≠ 0 := by intro h; simpa [h] using hs
    simp [eval, hne]
  | succ n ih =>
    rw [eval]
    apply Finset.sum_eq_zero
    intro k hk
    apply ih (s - (k : ℤ) • v n) (fun j hj => hv j (by omega))
    rw [dot_sub, dot_smul]
    have hn := hv n (by omega)
    have hk0 : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
    nlinarith

def quick (guards : ℕ → List State) (n : ℕ) (s : State) : Option ℤ :=
  if n = 0 then some (if s = 0 then 1 else 0)
  else if ∃ l ∈ guards n, dot l s   <   0 then some 0 else none

theorem quick_sound (v : ℕ → State) (guards : ℕ → List State)
    (hv : ∀ n l, l ∈ guards n → ∀ j   <   n, 0 ≤ dot l (v j))
    {n : ℕ} {s : State} {z : ℤ} (h : quick guards n s = some z) :
    eval v n s = z := by
  by_cases hn : n = 0
  · subst n
    have hz : (if s = 0 then (1 : ℤ) else 0) = z := by
      simpa [quick] using h
    simpa [eval] using hz
  · by_cases hg : ∃ l ∈ guards n, dot l s   <   0
    · have hz : (0 : ℤ) = z := by simpa [quick, hn, hg] using h
      obtain ⟨l, hl, hneg⟩ := hg
      rw [← hz]
      exact eval_zero_of_dot_neg v l n s (hv n l hl) hneg
    · simp [quick, hn, hg] at h

structure Row where
  depth : ℕ
  state : State
  value : ℤ
  deps : Fin 7 → ℕ
  deriving Inhabited

def fetched {N : ℕ} (T : Fin N → Row) (j : ℕ) : Row :=
  if h : j   <   N then T ⟨j,h⟩ else default

def child (v : ℕ → State) (r : Row) (k : Fin 7) : State :=
  r.state - (k : ℤ) • v (r.depth - 1)

def childValue (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) : ℤ :=
  match quick guards (r.depth - 1) (child v r k) with
  | some z => z
  | none => (fetched T (r.deps k - 1)).value

def childOK (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) : Prop :=
  match quick guards (r.depth - 1) (child v r k) with
  | some _ => True
  | none =>
    let j := r.deps k - 1
    if h : j   <   N then
      0   <   r.deps k ∧ j   <   i ∧ (T ⟨j,h⟩).depth = r.depth - 1 ∧
        (T ⟨j,h⟩).state = child v r k
    else False

instance (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) :
    Decidable (childOK v guards T i r k) := by
  unfold childOK
  split <;> infer_instance

def rowOK (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) : Prop :=
  let r := (T i)
  match quick guards r.depth r.state with
  | some z => r.value = z
  | none => 0   <   r.depth ∧ (∀ k, childOK v guards T i.val r k) ∧
      r.value = ∑ k, childValue v guards T r k

instance (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) : Decidable (rowOK v guards T i) := by
  dsimp only [rowOK]
  split <;> infer_instance

theorem certificate_sound (v : ℕ → State) (guards : ℕ → List State)
    (hv : ∀ n l, l ∈ guards n → ∀ j   <   n, 0 ≤ dot l (v j))
    {N : ℕ} (T : Fin N → Row) (hall : ∀ i : Fin N, rowOK v guards T i)
    (i : Fin N) : eval v ((T i).depth) ((T i).state) = (T i).value := by
  suffices ∀ j : ℕ, ∀ hj : j   <   N,
      eval v (((T ⟨j,hj⟩)).depth) (((T ⟨j,hj⟩)).state) = ((T ⟨j,hj⟩)).value from
    this i.val i.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let r := (T ⟨j,hj⟩)
    change eval v r.depth r.state = r.value
    have hr := hall ⟨j,hj⟩
    change (match quick guards r.depth r.state with
      | some z => r.value = z
      | none => 0   <   r.depth ∧ (∀ k, childOK v guards T j r k) ∧
          r.value = ∑ k, childValue v guards T r k) at hr
    cases hq : quick guards r.depth r.state with
    | some z =>
      simp only [hq] at hr
      exact (quick_sound v guards hv hq).trans hr.symm
    | none =>
      simp only [hq] at hr
      obtain ⟨hpos,hchildren,hvalue⟩ := hr
      calc
        eval v r.depth r.state =
            ∑ k : Fin 7, eval v (r.depth-1) (child v r k) := by
          cases hd : r.depth with
          | zero => omega
          | succ d => simp [hd, eval, child]
        _ = ∑ k : Fin 7, childValue v guards T r k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hc := hchildren k
          cases hqc : quick guards (r.depth-1) (child v r k) with
          | some z =>
            simpa [childValue, hqc] using quick_sound v guards hv hqc
          | none =>
            simp only [childOK, hqc] at hc
            split_ifs at hc with hd
            · obtain ⟨_,hlt,hdepth,hstate⟩ := hc
              have hi := ih (r.deps k - 1) hlt hd
              rw [hdepth,hstate] at hi
              simpa [childValue, hqc, fetched, hd] using hi
        _ = r.value := hvalue.symm


def snocEquiv (n : ℕ) : ((Fin n → Fin 7) × Fin 7) ≃ (Fin (n+1) → Fin 7) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv := by rintro ⟨f,k⟩; simp
  right_inv := by intro f; exact Fin.snoc_init_self f

def meaning (v : ℕ → State) (n : ℕ) (s : State) : ℤ :=
  ∑ f : Fin n → Fin 7,
    if (∑ i : Fin n, (f i : ℤ) • v i.val) = s then 1 else 0

theorem meaning_succ (v : ℕ → State) (n : ℕ) (s : State) :
    meaning v (n+1) s = ∑ k : Fin 7, meaning v n (s - (k : ℤ) • v n) := by
  classical
  unfold meaning
  calc
    (∑ f : Fin (n+1) → Fin 7,
      if (∑ i, (f i : ℤ) • v i.val) = s then (1 : ℤ) else 0) =
      ∑ p : (Fin n → Fin 7) × Fin 7,
        if (∑ i : Fin (n+1), ((Fin.snoc p.1 p.2 : Fin (n+1) → Fin 7) i : ℤ) • v i.val) = s
          then 1 else 0 := by
      symm
      apply Fintype.sum_equiv (snocEquiv n)
      intro p
      rfl
    _ = ∑ p : (Fin n → Fin 7) × Fin 7,
        if (∑ i : Fin n, (p.1 i : ℤ) • v i.val) + (p.2 : ℤ) • v n = s
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Fin.sum_univ_castSucc]
      simp
    _ = ∑ k : Fin 7, ∑ f : Fin n → Fin 7,
        if (∑ i : Fin n, (f i : ℤ) • v i.val) = s - (k : ℤ) • v n
          then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro f hf
      simp only [eq_sub_iff_add_eq]

theorem eval_eq_meaning (v : ℕ → State) (n : ℕ) (s : State) :
    eval v n s = meaning v n s := by
  induction n generalizing s with
  | zero => simp [eval, meaning, eq_comm]
  | succ n ih =>
    rw [eval, meaning_succ]
    apply Finset.sum_congr rfl
    intro k hk
    exact ih _


end MacdonaldFlow

open scoped BigOperators

namespace MacdonaldFiniteSums

theorem sum_fin_to_antidiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B k : ℕ) (hk : k ≤ B) (f : (ι → ℕ) → ℤ) :
    (∑ q : ι → Fin (B + 1),
      if (∑ i, (q i : ℕ)) = k then f (fun i => (q i : ℕ)) else 0) =
      ∑ q ∈ Finset.piAntidiag (Finset.univ : Finset ι) k, f q := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun q _ => fun i => (q i : ℕ))
  · intro q hq
    apply Finset.mem_piAntidiag.mpr
    exact ⟨(Finset.mem_filter.mp hq).2, fun i _ => Finset.mem_univ i⟩
  · intro q hq r hr he
    funext i
    exact Fin.ext (congrFun he i)
  · intro q hq
    have heq := (Finset.mem_piAntidiag.mp hq).1
    have hbound (i : ι) : q i   <   B + 1 := by
      have hi : q i ≤ ∑ j : ι, q j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [heq] at hi
      omega
    refine ⟨fun i => ⟨q i, hbound i⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq
  · intro q hq
    rfl

theorem sum_fin_to_tuple (d B k : ℕ) (hk : k ≤ B)
    (f : (Fin d → ℕ) → ℤ) :
    (∑ q : Fin d → Fin (B + 1),
      if (∑ i, (q i : ℕ)) = k then f (fun i => (q i : ℕ)) else 0) =
      ∑ q ∈ Finset.Nat.antidiagonalTuple d k, f q := by
  simpa only [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple] using
    sum_fin_to_antidiagonal B k hk f


end MacdonaldFiniteSums

namespace MacdonaldFlow
open scoped BigOperators

def finiteMeaning {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → State) (s : State) : ℤ :=
  ∑ f : I → Fin 7, if (∑ i, (f i : ℤ) • w i) = s then 1 else 0

theorem eval_eq_finiteMeaning {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (e : Fin n ≃ I) (v : ℕ → State) (w : I → State)
    (he : ∀ i : Fin n, v i.val = w (e i)) (s : State) :
    eval v n s = finiteMeaning w s := by
  rw [eval_eq_meaning]
  unfold meaning finiteMeaning
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 7)))
  intro f
  have hs : (∑ i : Fin n, (f (e i) : ℤ) • v i.val) =
      ∑ i : I, (f i : ℤ) • w i := by
    apply Fintype.sum_equiv e
    intro i
    rw [he i]
  change (if (∑ i : I, (f i : ℤ) • w i) = s then (1 : ℤ) else 0) =
    if (∑ i : Fin n, (f (e i) : ℤ) • v i.val) = s then 1 else 0
  rw [hs]

def splitFunctionEquiv (I J A : Type*) : ((I → A) × (J → A)) ≃ ((I ⊕ J) → A) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
  left_inv := by intro p; rfl
  right_inv := by intro f; funext x; cases x <;> rfl

theorem finiteMeaning_sum {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : I → State) (b : J → State) (s : State) :
    finiteMeaning (Sum.elim a b) s =
      ∑ q : I → Fin 7, ∑ t : J → Fin 7,
        if (∑ i, (q i : ℤ) • a i) + (∑ j, (t j : ℤ) • b j) = s then 1 else 0 := by
  unfold finiteMeaning
  calc
    (∑ f : I ⊕ J → Fin 7,
        if (∑ i, (f i : ℤ) • Sum.elim a b i) = s then (1 : ℤ) else 0) =
      ∑ p : (I → Fin 7) × (J → Fin 7),
        if (∑ i, ((Sum.elim p.1 p.2 : I ⊕ J → Fin 7) i : ℤ) • Sum.elim a b i) = s then 1 else 0 := by
      symm
      apply Fintype.sum_equiv (splitFunctionEquiv I J (Fin 7))
      intro p
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro t ht
      rw [Fintype.sum_sum_type]
      rfl

end MacdonaldFlow

namespace MacdonaldFiniteSums
open scoped BigOperators

theorem sum_bound_int {I : Type*} [Fintype I] [DecidableEq I]
    (B C : ℕ) (z : ℤ) (hzB : z ≤ B) (hzC : z ≤ C) (f : (I → ℕ) → ℤ) :
    (∑ q : I → Fin (B+1),
      if (∑ i, (q i : ℤ)) = z then f (fun i => (q i : ℕ)) else 0) =
    (∑ q : I → Fin (C+1),
      if (∑ i, (q i : ℤ)) = z then f (fun i => (q i : ℕ)) else 0) := by
  classical
  by_cases hz0 : 0 ≤ z
  · let k := z.toNat
    have hk : (k : ℤ) = z := Int.toNat_of_nonneg hz0
    have hkB : k ≤ B := by omega
    have hkC : k ≤ C := by omega
    have hcond (q : I → ℕ) : (∑ i, (q i : ℤ)) = z ↔ (∑ i, q i) = k := by
      rw [← hk, ← Nat.cast_sum]
      norm_cast
    simp_rw [hcond]
    exact (sum_fin_to_antidiagonal B k hkB f).trans
      (sum_fin_to_antidiagonal C k hkC f).symm
  · have hne (q : I → ℕ) : (∑ i, (q i : ℤ)) ≠ z := by
      have hn : 0 ≤ ∑ i, (q i : ℤ) :=
        Finset.sum_nonneg (fun i hi => Int.natCast_nonneg _)
      omega
    simp_rw [if_neg (hne _)]
    simp

end MacdonaldFiniteSums

namespace MacdonaldFlow
open scoped BigOperators

def pack (a b : ℤ) (w : Fin 6 → ℤ) : State :=
  ![a,b,w 0,w 0+w 1,w 0+w 1+w 2,w 0+w 1+w 2+w 3,w 0+w 1+w 2+w 3+w 4]

@[simp] theorem pack_zero : pack 0 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [pack]

theorem pack_add (a b c d : ℤ) (w z : Fin 6 → ℤ) :
    pack (a+c) (b+d) (w+z) = pack a b w + pack c d z := by
  funext i
  fin_cases i <;> simp [pack] <;> ring

theorem pack_smul (k a b : ℤ) (w : Fin 6 → ℤ) :
    pack (k*a) (k*b) (k • w) = k • pack a b w := by
  funext i
  fin_cases i <;> simp [pack] <;> ring

theorem pack_sum {I : Type*} (s : Finset I) (a b : I → ℤ) (w : I → Fin 6 → ℤ) :
    pack (∑ i ∈ s, a i) (∑ i ∈ s,b i) (∑ i ∈ s,w i) =
      ∑ i ∈ s,pack (a i) (b i) (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, pack_add, ih]

theorem pack_eq_iff (a b c d : ℤ) (w z : Fin 6 → ℤ)
    (hwz : (∑ i,w i) = ∑ i,z i) :
    pack a b w = pack c d z ↔ a=c ∧ b=d ∧ w=z := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    have h6 := congrFun h 6
    change a=c at h0
    change b=d at h1
    change w 0=z 0 at h2
    change w 0+w 1=z 0+z 1 at h3
    change w 0+w 1+w 2=z 0+z 1+z 2 at h4
    change w 0+w 1+w 2+w 3=z 0+z 1+z 2+z 3 at h5
    change w 0+w 1+w 2+w 3+w 4=z 0+z 1+z 2+z 3+z 4 at h6
    simp [Fin.sum_univ_succ] at hwz
    refine ⟨h0,h1,?_⟩
    funext i
    fin_cases i <;> dsimp <;> omega
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end MacdonaldFlow

namespace MacdonaldBridge
open scoped BigOperators
open MacdonaldFlow MacdonaldFiniteSums

-- A generic coefficient identity, independent of the numerical certificate.
-- All weights here have zero coordinate sum.
def denWeight {I J : Type*} [Fintype I] [Fintype J]
    (w : I → Fin 6 → ℤ) (z : J → Fin 6 → ℤ)
    (q : I → ℕ) (t : J → ℕ) : Fin 6 → ℤ :=
  (∑ i, (q i : ℤ) • w i) + ∑ j, (t j : ℤ) • z j

theorem sum_denWeight {I J : Type*} [Fintype I] [Fintype J]
    (w : I → Fin 6 → ℤ) (z : J → Fin 6 → ℤ)
    (hw : ∀ i, ∑ c,w i c = 0) (hz : ∀ j, ∑ c,z j c = 0)
    (q : I → ℕ) (t : J → ℕ) : ∑ c, denWeight w z q t c = 0 := by
  simp only [denWeight, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  have hq : (∑ c,∑ i,(q i : ℤ)*w i c)=0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hw]
  have ht : (∑ c,∑ j,(t j : ℤ)*z j c)=0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hz]
  rw [hq,ht,add_zero]

-- A single positive denominator coefficient is the certified flow count.
theorem bounded_den_eq {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (w : I → Fin 6 → ℤ) (z : J → Fin 6 → ℤ)
    (hw : ∀ i, ∑ c,w i c=0) (hz : ∀ j, ∑ c,z j c=0)
    (Q T : ℤ) (W : Fin 6 → ℤ) (hW : ∑ c,W c=0)
    (B C : ℕ) (hQB : Q ≤ B) (hQ6 : Q ≤ 6) (hTC : T ≤ C) (hT6 : T ≤ 6) :
    (∑ q : I → Fin (B+1), ∑ t : J → Fin (C+1),
      if (∑ i,(q i : ℤ))=Q ∧ (∑ j,(t j : ℤ))=T ∧
        denWeight w z (fun i => (q i : ℕ)) (fun j => (t j : ℕ)) = W
      then (1 : ℤ) else 0) =
    finiteMeaning (Sum.elim (fun i => pack 1 0 (w i)) (fun j => pack 0 1 (z j)))
      (pack Q T W) := by
  classical
  rw [finiteMeaning_sum]
  have hstate (q : I → ℕ) (t : J → ℕ) :
      (∑ i, (q i : ℤ) • pack 1 0 (w i)) +
        (∑ j, (t j : ℤ) • pack 0 1 (z j)) = pack Q T W ↔
      (∑ i,(q i : ℤ))=Q ∧ (∑ j,(t j : ℤ))=T ∧ denWeight w z q t=W := by
    simp_rw [← pack_smul]
    simp only [mul_one,mul_zero, ← pack_sum, Finset.sum_const_zero, ← pack_add,
      add_zero, zero_add]
    exact pack_eq_iff _ _ _ _ _ _ ((sum_denWeight w z hw hz q t).trans hW.symm)
  simp_rw [hstate]
  have hsplit (q : I → ℕ) (t : J → ℕ) :
      (if (∑ i,(q i : ℤ))=Q ∧ (∑ j,(t j : ℤ))=T ∧ denWeight w z q t=W then (1 : ℤ) else 0) =
      (if (∑ i,(q i : ℤ))=Q then
        if (∑ j,(t j : ℤ))=T then if denWeight w z q t=W then 1 else 0 else 0 else 0) := by
    split_ifs <;> simp_all
  simp_rw [hsplit]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_bound_int B 6 Q hQB hQ6 (fun q =>
    ∑ t : J → Fin (C+1), if (∑ j,(t j : ℤ))=T then
      if denWeight w z q (fun j => (t j : ℕ))=W then 1 else 0 else 0)]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hqtotal : (∑ i,(q i : ℤ))=Q
  · simp only [if_pos hqtotal]
    exact sum_bound_int C 6 T hTC hT6 (fun t =>
      if denWeight w z (fun i => (q i : ℕ)) t=W then 1 else 0)
  · simp only [if_neg hqtotal]

end MacdonaldBridge

-- Exact certificate data generated by our own denominator recurrence.
-- Every guard and recurrence row must be checked by the Lean kernel.

namespace MacdonaldFlow
open scoped BigOperators

def dot7 (l s : State) : ℤ :=
  l 0*s 0+l 1*s 1+l 2*s 2+l 3*s 3+l 4*s 4+l 5*s 5+l 6*s 6

theorem dot7_eq (l s : State) : dot7 l s=dot l s := by
  simp [dot7,dot,Fin.sum_univ_succ]
  ring

def eq7 (s t : State) : Bool := decide (s 0=t 0) && decide (s 1=t 1) &&
  decide (s 2=t 2) && decide (s 3=t 3) && decide (s 4=t 4) &&
  decide (s 5=t 5) && decide (s 6=t 6)

theorem eq7_iff (s t : State) : eq7 s t=true ↔ s=t := by
  simp only [eq7,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext c
    fin_cases c <;> tauto
  · intro h
    subst t
    tauto

def forceNat {A : Sort*} (n : ℕ) (f : ℕ → A) : A :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

@[simp] theorem forceNat_eq {A : Sort*} (n : ℕ) (f : ℕ → A) : forceNat n f=f n := by
  cases n <;> rfl

def forceInt {A : Sort*} (x : ℤ) (f : ℤ → A) : A :=
  match x with
  | .ofNat n => forceNat n (fun k => f (.ofNat k))
  | .negSucc n => forceNat n (fun k => f (.negSucc k))

@[simp] theorem forceInt_eq {A : Sort*} (x : ℤ) (f : ℤ → A) : forceInt x f=f x := by
  cases x <;> simp only [forceInt,forceNat_eq]

def forceState {A : Sort*} (s : State) (f : State → A) : A :=
  forceInt (s 0) fun a => forceInt (s 1) fun b => forceInt (s 2) fun c =>
  forceInt (s 3) fun d => forceInt (s 4) fun e => forceInt (s 5) fun g =>
  forceInt (s 6) fun h => f ![a,b,c,d,e,g,h]

@[simp] theorem forceState_eq {A : Sort*} (s : State) (f : State → A) :
    forceState s f=f s := by
  unfold forceState
  simp only [forceInt_eq]
  apply congrArg f
  funext i
  fin_cases i <;> rfl

def quickRaw (guards : ℕ → List State) (n : ℕ) (s : State) : Option ℤ :=
  if n=0 then some (if eq7 s 0 then 1 else 0)
  else if (guards n).any (fun l => decide (dot7 l s  <  0)) then some 0 else none

def quickFast (guards : ℕ → List State) (n : ℕ) (s : State) : Option ℤ :=
  forceState s (fun t => quickRaw guards n t)

theorem quickFast_eq (guards : ℕ → List State) (n : ℕ) (s : State) :
    quickFast guards n s=quick guards n s := by
  simp [quickFast,forceState_eq,quickRaw,quick,eq7_iff,List.any_eq_true,dot7_eq]

def childCheck (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) : Bool :=
  match quickFast guards (r.depth-1) (child v r k) with
  | some _ => true
  | none =>
    let j := r.deps k-1
    if h : j  <  N then
      decide (0  <  r.deps k) && decide (j  <  i) &&
        decide ((T ⟨j,h⟩).depth=r.depth-1) && eq7 (T ⟨j,h⟩).state (child v r k)
    else false

theorem childCheck_iff (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) :
    childCheck v guards T i r k=true ↔ childOK v guards T i r k := by
  unfold childCheck childOK
  rw [quickFast_eq]
  cases hq : quick guards (r.depth-1) (child v r k) with
  | some z => simp
  | none =>
    simp only
    split_ifs <;> simp [eq7_iff,Bool.and_eq_true,and_assoc]

def childValueFast (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) : ℤ :=
  match quickFast guards (r.depth-1) (child v r k) with
  | some z => z
  | none => (fetched T (r.deps k-1)).value

theorem childValueFast_eq (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) :
    childValueFast v guards T r k=childValue v guards T r k := by
  simp only [childValueFast,childValue,quickFast_eq]

def rowCheck (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) : Bool :=
  let r := T i
  match quickFast guards r.depth r.state with
  | some z => decide (r.value=z)
  | none =>
    let c := childCheck v guards T i.val r
    let val := childValueFast v guards T r
    decide (0  <  r.depth) && c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6 &&
      decide (r.value=val 0+val 1+val 2+val 3+val 4+val 5+val 6)

theorem rowCheck_sound (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) (h : rowCheck v guards T i=true) :
    rowOK v guards T i := by
  unfold rowCheck at h
  unfold rowOK
  dsimp only at h ⊢
  rw [quickFast_eq] at h
  cases hq : quick guards (T i).depth (T i).state with
  | some z => simpa only [hq,decide_eq_true_eq] using h
  | none =>
    simp only [hq,Bool.and_eq_true,decide_eq_true_eq,childCheck_iff,
      childValueFast_eq] at h
    simp only
    refine ⟨?_,?_,?_⟩
    · tauto
    · intro k
      fin_cases k <;> tauto
    · have hs : (∑ k : Fin 7,childValue v guards T (T i) k)=
          childValue v guards T (T i) 0+childValue v guards T (T i) 1+
          childValue v guards T (T i) 2+childValue v guards T (T i) 3+
          childValue v guards T (T i) 4+childValue v guards T (T i) 5+
          childValue v guards T (T i) 6 := by
        simp [Fin.sum_univ_succ]
        ring
      rw [hs]
      tauto

def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | a,n+1 => f a && allFrom f (a+1) n

theorem allFrom_sound (f : ℕ → Bool) (a n : ℕ) (h : allFrom f a n=true)
    (j : ℕ) (hlo : a ≤ j) (hhi : j  <  a+n) : f j=true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [allFrom,Bool.and_eq_true] at h
    by_cases hj : j=a
    · simpa [hj] using h.1
    · exact ih (a+1) h.2 (by omega) (by omega)

theorem allFrom_add (f : ℕ → Bool) (a m n : ℕ) :
    allFrom f a (m+n)=(allFrom f a m && allFrom f (a+m) n) := by
  induction m generalizing a with
  | zero => simp [allFrom]
  | succ m ih =>
    simp only [Nat.succ_add,allFrom,ih]
    simp only [Bool.and_assoc,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end MacdonaldFlow

namespace MacdonaldFlow
open scoped BigOperators

-- A positive pointer is checked directly. A missing pointer needs a zero guard.
def refOK (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) : Prop :=
  let j := r.deps k-1
  if 0  <  r.deps k then
    if h : j  <  N then j  <  i ∧ (T ⟨j,h⟩).depth=r.depth-1 ∧
      (T ⟨j,h⟩).state=child v r k else False
  else (quick guards (r.depth-1) (child v r k)).isSome=true

def refValue (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) : ℤ :=
  if 0  <  r.deps k then (fetched T (r.deps k-1)).value
  else (quick guards (r.depth-1) (child v r k)).getD 0

def refCheck (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) : Bool :=
  forceNat (r.deps k) fun dep =>
  let j := dep-1
  if 0  <  dep then
    if h : j  <  N then decide (j  <  i) && decide ((T ⟨j,h⟩).depth=r.depth-1) &&
      eq7 (T ⟨j,h⟩).state (child v r k) else false
  else (quickFast guards (r.depth-1) (child v r k)).isSome

theorem refCheck_iff (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (k : Fin 7) :
    refCheck v guards T i r k=true ↔ refOK v guards T i r k := by
  unfold refCheck refOK
  simp only [forceNat_eq,quickFast_eq]
  split_ifs <;> simp [Bool.and_eq_true,eq7_iff,and_assoc]

def refValueFast (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) : ℤ :=
  forceNat (r.deps k) fun dep =>
  if 0  <  dep then (fetched T (dep-1)).value
  else (quickFast guards (r.depth-1) (child v r k)).getD 0

theorem refValueFast_eq (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (r : Row) (k : Fin 7) :
    refValueFast v guards T r k=refValue v guards T r k := by
  simp only [refValueFast,forceNat_eq,refValue,quickFast_eq]

def strictRowOK (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) : Prop :=
  let r := T i
  0  <  r.depth ∧ (∀ k : Fin 7,refOK v guards T i.val r k) ∧
    r.value=∑ k : Fin 7,refValue v guards T r k

def strictRowCheck (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) : Bool :=
  let r := T i
  let c := refCheck v guards T i.val r
  let val := refValueFast v guards T r
  decide (0  <  r.depth) && c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6 &&
    decide (r.value=val 0+val 1+val 2+val 3+val 4+val 5+val 6)

theorem strictRowCheck_sound (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : Fin N) (h : strictRowCheck v guards T i=true) :
    strictRowOK v guards T i := by
  unfold strictRowCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,refCheck_iff,refValueFast_eq] at h
  unfold strictRowOK
  refine ⟨?_,?_,?_⟩
  · tauto
  · intro k
    fin_cases k <;> tauto
  · have hs : (∑ k : Fin 7,refValue v guards T (T i) k)=
        refValue v guards T (T i) 0+refValue v guards T (T i) 1+
        refValue v guards T (T i) 2+refValue v guards T (T i) 3+
        refValue v guards T (T i) 4+refValue v guards T (T i) 5+
        refValue v guards T (T i) 6 := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hs]
    tauto

theorem strict_certificate_sound (v : ℕ → State) (guards : ℕ → List State)
    (hv : ∀ n l,l ∈ guards n → ∀ j  <  n,0 ≤ dot l (v j))
    {N : ℕ} (T : Fin N → Row) (hall : ∀ i : Fin N,strictRowOK v guards T i)
    (i : Fin N) : eval v (T i).depth (T i).state=(T i).value := by
  suffices ∀ j : ℕ,∀ hj : j  <  N,
      eval v (T ⟨j,hj⟩).depth (T ⟨j,hj⟩).state=(T ⟨j,hj⟩).value from
    this i.val i.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let r := T ⟨j,hj⟩
    change eval v r.depth r.state=r.value
    have hr := hall ⟨j,hj⟩
    change 0  <  r.depth ∧ (∀ k,refOK v guards T j r k) ∧
      r.value=∑ k : Fin 7,refValue v guards T r k at hr
    obtain ⟨hpos,hchildren,hvalue⟩ := hr
    calc
      eval v r.depth r.state=∑ k : Fin 7,eval v (r.depth-1) (child v r k) := by
        cases hd : r.depth with
        | zero => omega
        | succ d => simp [hd,eval,child]
      _ = ∑ k : Fin 7,refValue v guards T r k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hc := hchildren k
        unfold refOK at hc
        dsimp only at hc
        by_cases hd : 0  <  r.deps k
        · simp only [if_pos hd] at hc
          split_ifs at hc with hn
          · obtain ⟨hlt,hdepth,hstate⟩ := hc
            have he := ih (r.deps k-1) hlt hn
            rw [hdepth,hstate] at he
            simpa only [refValue,if_pos hd,fetched,dif_pos hn] using he
        · simp only [if_neg hd] at hc
          cases hq : quick guards (r.depth-1) (child v r k) with
          | none => simp [hq] at hc
          | some z =>
            simpa only [refValue,if_neg hd,hq,Option.getD_some] using
              quick_sound v guards hv hq
      _ = r.value := hvalue.symm

end MacdonaldFlow

-- Exact certificate data generated by our own denominator recurrence.
-- Every guard and recurrence row must be checked by the Lean kernel.
-- Exact certificate data generated by our own denominator recurrence.
-- Every guard and recurrence row must be checked by the Lean kernel.
namespace MacdonaldPackedData
open MacdonaldFlow
noncomputable def variableArray : Array State := #[
![1,0,0,0,0,0,1],
![1,0,0,0,0,1,0],
![1,0,0,0,0,1,1],
![1,0,0,0,1,0,0],
![0,1,0,0,1,1,0],
![1,0,0,0,1,1,0],
![0,1,0,0,1,1,1],
![1,0,0,0,1,1,1],
![1,0,0,1,0,0,0],
![0,1,0,1,1,0,0],
![1,0,0,1,1,0,0],
![0,1,0,1,1,1,0],
![1,0,0,1,1,1,0],
![0,1,0,1,1,1,1],
![1,0,0,1,1,1,1],
![0,1,1,0,0,0,0],
![1,0,1,0,0,0,0],
![0,1,1,1,0,0,0],
![1,0,1,1,0,0,0],
![0,1,1,1,1,0,0],
![1,0,1,1,1,0,0],
![0,1,1,1,1,1,0],
![1,0,1,1,1,1,0],
![0,1,1,1,1,1,1],
![1,0,1,1,1,1,1]
]
end MacdonaldPackedData


namespace MacdonaldPacked
open MacdonaldFlow MacdonaldPackedData
noncomputable def stepVec (n : ℕ) : State := variableArray[n]?.getD 0
end MacdonaldPacked

/- Definitions copied from the canonical target (not a proof).
Uses: statement formalization @romechenko, PR #96938.
Source: Blasiak, Haiman, Morse, Pun, Seelinger, A raising operator formula
for Macdonald polynomials, Forum Math.Sigma13(2025)e47,
DOI10.1017/fms.2025.8, REFEREED. All proof/certificate code is new here.
-/

namespace MacdonaldModel

open scoped BigOperators

/-- Box coordinates are zero-based, in French orientation. -/
def readingBefore (a b : ℕ × ℕ) : Prop :=
  b.2   <   a.2 ∨ (a.2 = b.2 ∧ a.1   <   b.1)

def south (a : ℕ × ℕ) : ℕ × ℕ := (a.1, a.2 - 1)

abbrev Root (l : ℕ) := {ij : Fin l × Fin l // ij.1   <   ij.2}

def rootEntry {l : ℕ} (ij : Root l) (i : Fin l) : ℤ :=
  (if i = ij.val.1 then 1 else 0) - (if i = ij.val.2 then 1 else 0)

def leg (l : ℕ) (rows : ℕ → ℕ) (a : ℕ × ℕ) : ℕ :=
  ((Finset.range l).filter (fun j => a.2   <   j ∧ a.1   <   rows j)).card

def numeratorQ {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ij : Root l) : ℕ :=
  let a := box ij.val.1
  if south a = box ij.val.2 then rows a.2 - a.1 else 1

def numeratorT {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ij : Root l) : ℤ :=
  let a := box ij.val.1
  if south a = box ij.val.2 then -(leg l rows a : ℤ) else 1

/-- Extract the coefficient at `q^a t^b` and at dominant weight `ν` in
(13). A chosen subset of the numerator factors records their nonconstant
terms. The two root multiplicities expand the denominator factors.
After the numerator degree is subtracted, no positive denominator
multiplicity can exceed the remaining degree. The Weyl sign comes from
permuting `ν + ρ`, where `ρ` is the decreasing staircase. -/
noncomputable def coefficient {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ν : Fin l → ℤ) (a : ℕ) (b : ℤ) : ℤ := by
  classical
  let roots := (Finset.univ : Finset (Root l)).filter fun ij =>
    let x := box ij.val.1
    let y := box ij.val.2
    0   <   x.2 ∧ (south x = y ∨ readingBefore (south x) y)
  let ρ (i : Fin l) : ℤ := (l : ℤ) - 1 - (i.val : ℤ)
  exact ∑ chosen ∈ roots.powerset,
    let qNumerator := ∑ ij ∈ chosen, numeratorQ rows box ij
    let tNumerator := ∑ ij ∈ chosen, numeratorT rows box ij
    ∑ q : Root l → Fin (a + 1),
      ∑ t : ↥roots → Fin ((b - tNumerator).toNat + 1),
        if qNumerator + (∑ ij, (q ij).val) = a ∧
            tNumerator + (∑ ij, ((t ij).val : ℤ)) = b then
          let weight (i : Fin l) :=
            (∑ ij ∈ chosen, rootEntry ij i) +
              (∑ ij, ((q ij).val : ℤ) * rootEntry ij i) +
              (∑ ij : ↥roots, ((t ij).val : ℤ) * rootEntry ij.val i)
          (-1 : ℤ) ^ chosen.card *
            ∑ σ : Equiv.Perm (Fin l),
              if ∀ i, weight i + ρ i = ν (σ i) + ρ (σ i) then
                ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
              else 0
        else 0


end MacdonaldModel

namespace MacdonaldModel
instance (a b : ℕ × ℕ) : Decidable (readingBefore a b) :=
  inferInstanceAs (Decidable (b.2  <  a.2 ∨ (a.2=b.2 ∧ a.1  <  b.1)))
end MacdonaldModel
namespace MacdonaldWitness
open MacdonaldModel MacdonaldFlow
open scoped BigOperators

noncomputable def rows (j : ℕ) : ℕ := if j=0 then 3 else if j=1 then 2 else if j=2 then 1 else 0

noncomputable def box : Fin 6 → ℕ × ℕ := ![(0,2),(0,1),(1,1),(0,0),(1,0),(2,0)]
noncomputable def nu : Fin 6 → ℤ := ![3,1,1,1,-3,-3]

noncomputable def active : Finset (Root 6) := Finset.univ.filter fun ij =>
  let x := box ij.val.1
  let y := box ij.val.2
  0   <   x.2 ∧ (south x=y ∨ readingBefore (south x) y)

noncomputable def qr : Fin 15 → Root 6 :=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,⟨(0,4),by decide⟩,⟨(0,5),by decide⟩,⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(1,4),by decide⟩,⟨(1,5),by decide⟩,⟨(2,3),by decide⟩,⟨(2,4),by decide⟩,⟨(2,5),by decide⟩,⟨(3,4),by decide⟩,⟨(3,5),by decide⟩,⟨(4,5),by decide⟩]
noncomputable def tr (k : Fin 10) : Root 6 := qr (![0,1,2,3,4,6,7,8,10,11] k)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tr_mem : ∀ k : Fin 10, tr k ∈ active := by decide +kernel

noncomputable def tri (k : Fin 10) : ↥active := ⟨tr k,tr_mem k⟩

abbrev RootSum := Root 6 ⊕ ↥active

noncomputable def enum : Fin 25 → RootSum :=
  ![Sum.inl (qr 14),Sum.inl (qr 12),Sum.inl (qr 13),Sum.inl (qr 9),Sum.inr (tri 8),Sum.inl (qr 10),Sum.inr (tri 9),Sum.inl (qr 11),Sum.inl (qr 5),Sum.inr (tri 5),Sum.inl (qr 6),Sum.inr (tri 6),Sum.inl (qr 7),Sum.inr (tri 7),Sum.inl (qr 8),Sum.inr (tri 0),Sum.inl (qr 0),Sum.inr (tri 1),Sum.inl (qr 1),Sum.inr (tri 2),Sum.inl (qr 2),Sum.inr (tri 3),Sum.inl (qr 3),Sum.inr (tri 4),Sum.inl (qr 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enum_bijective : Function.Bijective enum := by decide +kernel

noncomputable def enumEquiv : Fin 25 ≃ RootSum := Equiv.ofBijective enum enum_bijective

noncomputable def qVec (r : Root 6) : State := pack 1 0 (rootEntry r)
noncomputable def tVec (r : ↥active) : State := pack 0 1 (rootEntry r.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step_eq : ∀ i : Fin 25,
    MacdonaldPacked.stepVec i.val = Sum.elim qVec tVec (enum i) := by decide +kernel

theorem root_sum_zero (r : Root 6) : ∑ i,rootEntry r i = 0 := by
  simp [rootEntry,Finset.sum_sub_distrib]

noncomputable def rho (i : Fin 6) : ℤ := 5-(i.val : ℤ)
noncomputable def targetWeight (s : Equiv.Perm (Fin 6)) (i : Fin 6) : ℤ :=
  nu (s i)+rho (s i)-rho i

theorem target_sum_zero (s : Equiv.Perm (Fin 6)) : ∑ i,targetWeight s i=0 := by
  have hn : (∑ i,nu i)=0 := by decide +kernel
  simp only [targetWeight,Finset.sum_sub_distrib]
  have hperm := Equiv.sum_comp s (fun i : Fin 6 => nu i+rho i)
  rw [hperm]
  rw [Finset.sum_add_distrib,hn,zero_add,sub_self]

noncomputable def numQ (s : Finset (Root 6)) : ℕ := ∑ r ∈ s,numeratorQ rows box r
noncomputable def numT (s : Finset (Root 6)) : ℤ := ∑ r ∈ s,numeratorT rows box r
noncomputable def numW (s : Finset (Root 6)) (i : Fin 6) : ℤ := ∑ r ∈ s,rootEntry r i

theorem numW_eq_sum (s : Finset (Root 6)) : numW s=∑ r ∈ s,rootEntry r := by
  funext i
  simp only [numW,Finset.sum_apply]

theorem numW_sum_zero (s : Finset (Root 6)) : ∑ i,numW s i=0 := by
  simp only [numW,Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [root_sum_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numT_lower : ∀ s : ↥active.powerset, -1 ≤ numT s.val := by decide +kernel

noncomputable def queryState (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6)) : State :=
  pack (5-(numQ s : ℤ)) (5-numT s) (targetWeight p-numW s)

end MacdonaldWitness

namespace MacdonaldWitness
open MacdonaldModel MacdonaldFlow MacdonaldBridge
open scoped BigOperators

abbrev TBound (s : Finset (Root 6)) := Fin ((5-numT s).toNat+1)

noncomputable def oldTerm (s : Finset (Root 6)) (q : Root 6 → Fin 6) (t : ↥active → TBound s) : ℤ :=
  if numQ s + (∑ r,(q r).val)=5 ∧ numT s+(∑ r,((t r).val : ℤ))=5 then
    (-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
      if ∀ i,(numW s i + (∑ r,((q r).val : ℤ)*rootEntry r i)) +
          (∑ r : ↥active,((t r).val : ℤ)*rootEntry r.val i) + rho i =
            nu (p i)+rho (p i) then ((Equiv.Perm.sign p : ℤˣ) : ℤ) else 0
  else 0

noncomputable def termCount (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6))
    (q : Root 6 → ℕ) (t : ↥active → ℕ) : ℤ :=
  if (∑ r,(q r : ℤ))=5-(numQ s : ℤ) ∧ (∑ r,(t r : ℤ))=5-numT s ∧
    denWeight rootEntry (fun r : ↥active => rootEntry r.val) q t =
      targetWeight p-numW s then 1 else 0

noncomputable def rawCount (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6)) : ℤ :=
  ∑ q : Root 6 → Fin 6, ∑ t : ↥active → TBound s,
    termCount s p (fun r => (q r : ℕ)) (fun r => (t r : ℕ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem term_eq (s : Finset (Root 6)) (q : Root 6 → Fin 6) (t : ↥active → TBound s) :
    oldTerm s q t = (-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
      ((Equiv.Perm.sign p : ℤˣ) : ℤ) *
        termCount s p (fun r => (q r : ℕ)) (fun r => (t r : ℕ)) := by
  classical
  have hq : (numQ s + (∑ r,(q r).val)=5) ↔
      (∑ r,((q r).val : ℤ))=5-(numQ s : ℤ) := by
    rw [← Nat.cast_sum]
    omega
  have ht : numT s+(∑ r,((t r).val : ℤ))=5 ↔
      (∑ r,((t r).val : ℤ))=5-numT s := by omega
  have hw (p : Equiv.Perm (Fin 6)) :
      (∀ i,(numW s i+(∑ r,((q r).val : ℤ)*rootEntry r i))+
        (∑ r : ↥active,((t r).val : ℤ)*rootEntry r.val i)+rho i=nu (p i)+rho (p i)) ↔
      denWeight rootEntry (fun r : ↥active => rootEntry r.val)
        (fun r => (q r : ℕ)) (fun r => (t r : ℕ))=targetWeight p-numW s := by
    simp only [denWeight, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, funext_iff, targetWeight]
    constructor <;> intro h i <;> have hi := h i <;> omega
  unfold oldTerm termCount
  simp only [hq,ht,hw]
  by_cases hQ : (∑ r,((q r).val : ℤ))=5-(numQ s : ℤ)
  · by_cases hT : (∑ r,((t r).val : ℤ))=5-numT s
    · simp only [hQ,hT,and_self,ite_true,true_and]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp
    · simp only [hQ,hT,true_and,false_and,ite_false,mul_zero,Finset.sum_const_zero]
  · simp only [hQ,false_and,ite_false,mul_zero,Finset.sum_const_zero]

theorem fubini_three {Q T P : Type*} [Fintype Q] [Fintype T] [Fintype P]
    (c : ℤ) (sg : P → ℤ) (f : Q → T → P → ℤ) :
    (∑ q,∑ t,c*∑ p,sg p*f q t p) = c*∑ p,sg p*∑ q,∑ t,f q t p := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ q,∑ p,∑ t,c*(sg p*f q t p) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem active_filter_eq (d : DecidablePred (fun ij : Root 6 =>
    let x := box ij.val.1
    let y := box ij.val.2
    0  <  x.2 ∧ (south x=y ∨ readingBefore (south x) y))) :
    @Finset.filter (Root 6) (fun ij =>
      let x := box ij.val.1
      let y := box ij.val.2
      0  <  x.2 ∧ (south x=y ∨ readingBefore (south x) y)) d Finset.univ=active := by
  ext r
  simp [active]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_eq_raw : coefficient rows box nu 5 5 =
    ∑ s ∈ active.powerset,(-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*rawCount s p := by
  classical
  unfold coefficient
  rw [active_filter_eq]
  change (∑ s ∈ active.powerset,∑ q : Root 6 → Fin 6,∑ t : ↥active → TBound s,
    oldTerm s q t) = _
  apply Finset.sum_congr rfl
  intro s hs
  simp_rw [term_eq]
  exact fubini_three _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_eq_eval (s : Finset (Root 6)) (hs : s ∈ active.powerset)
    (p : Equiv.Perm (Fin 6)) : rawCount s p = MacdonaldFlow.eval MacdonaldPacked.stepVec 25 (queryState s p) := by
  have hW : ∑ i,(targetWeight p-numW s) i=0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,target_sum_zero,numW_sum_zero,sub_self]
  have hQ5 : 5-(numQ s : ℤ) ≤ (5 : ℕ) := by omega
  have hQ6 : 5-(numQ s : ℤ) ≤ 6 := by omega
  have hT : 5-numT s ≤ 6 := by
    have hlow : -1 ≤ numT s := numT_lower ⟨s,hs⟩
    omega
  have hTC : 5-numT s ≤ ((5-numT s).toNat : ℤ) := by omega
  have h := bounded_den_eq rootEntry (fun r : ↥active => rootEntry r.val)
    root_sum_zero (fun r => root_sum_zero r.val)
    (5-(numQ s : ℤ)) (5-numT s) (targetWeight p-numW s) hW
    5 (5-numT s).toNat hQ5 hQ6 hTC hT
  have he := eval_eq_finiteMeaning 25 enumEquiv MacdonaldPacked.stepVec
    (Sum.elim qVec tVec) step_eq (queryState s p)
  exact h.trans he.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_eq_eval : coefficient rows box nu 5 5 =
    ∑ s ∈ active.powerset,(-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval MacdonaldPacked.stepVec 25 (queryState s p) := by
  rw [coefficient_eq_raw]
  apply Finset.sum_congr rfl
  intro s hs
  apply congrArg (fun z : ℤ => (-1 : ℤ)^s.card*z)
  apply Finset.sum_congr rfl
  intro p hp
  rw [raw_eq_eval s hs p]

end MacdonaldWitness

namespace MacdonaldWitness
open MacdonaldModel MacdonaldFlow
open scoped BigOperators

def axis (c : Fin 7) : State := fun j => if j=c then 1 else 0
@[simp] theorem dot_axis (c : Fin 7) (s : State) : dot (axis c) s = s c := by
  simp [dot,axis]

theorem vars_nonneg : ∀ j : Fin 25,∀ c : Fin 7,0 ≤ MacdonaldPacked.stepVec j.val c := by
  decide +kernel

theorem eval_zero_of_coord_neg (s : State) (c : Fin 7) (hs : s c  <  0) :
    eval MacdonaldPacked.stepVec 25 s=0 := by
  apply eval_zero_of_dot_neg MacdonaldPacked.stepVec (axis c) 25 s
  · intro j hj
    simpa using vars_nonneg ⟨j,hj⟩ c
  · simpa using hs

theorem root_pack_nonneg : ∀ r : Root 6,∀ c : Fin 7,0 ≤ pack 0 0 (rootEntry r) c := by
  decide +kernel

theorem num_pack_nonneg (s : Finset (Root 6)) (c : Fin 7) : 0 ≤ pack 0 0 (numW s) c := by
  have h : pack 0 0 (numW s)=∑ r ∈ s,pack 0 0 (rootEntry r) := by
    rw [numW_eq_sum]
    simpa only [Finset.sum_const_zero] using
      pack_sum s (fun _ => 0) (fun _ => 0) rootEntry
  rw [h,Finset.sum_apply]
  exact Finset.sum_nonneg (fun r hr => root_pack_nonneg r c)

noncomputable def goodPerms : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter fun p =>
  ∀ c : Fin 7,0 ≤ pack 0 0 (targetWeight p) c

noncomputable def goodSets : Finset (Finset (Root 6)) := active.powerset.filter fun s => numQ s ≤ 5

theorem bad_perm_zero (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6))
    (hp : p ∉ goodPerms) : eval MacdonaldPacked.stepVec 25 (queryState s p)=0 := by
  have hn : ¬ ∀ c : Fin 7,0 ≤ pack 0 0 (targetWeight p) c := by
    simpa [goodPerms] using hp
  obtain ⟨c,hc⟩ := not_forall.mp hn
  have hneg : pack 0 0 (targetWeight p) c  <  0 := lt_of_not_ge hc
  apply eval_zero_of_coord_neg _ c
  have hnum := num_pack_nonneg s c
  fin_cases c <;> simp [queryState,pack] at hneg hnum ⊢ <;> omega

theorem bad_set_zero (s : Finset (Root 6)) (hs : s ∈ active.powerset)
    (hsg : s ∉ goodSets) (p : Equiv.Perm (Fin 6)) :
    eval MacdonaldPacked.stepVec 25 (queryState s p)=0 := by
  have hn : 5  <  numQ s := by
    have h : ¬ numQ s ≤ 5 := by simpa [goodSets,hs] using hsg
    omega
  apply eval_zero_of_coord_neg _ 0
  simp only [queryState,pack,Matrix.cons_val_zero]
  omega

theorem coefficient_eq_good : coefficient rows box nu 5 5 =
    ∑ s ∈ goodSets,(-1 : ℤ)^s.card * ∑ p ∈ goodPerms,
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval MacdonaldPacked.stepVec 25 (queryState s p) := by
  classical
  rw [coefficient_eq_eval]
  calc
    _ = ∑ s ∈ goodSets,(-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
        ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval MacdonaldPacked.stepVec 25 (queryState s p) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hn
      simp only [bad_set_zero s hs hn,mul_zero,Finset.sum_const_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      apply congrArg (fun z : ℤ => (-1 : ℤ)^s.card*z)
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hn
      rw [bad_perm_zero s p hn,mul_zero]

end MacdonaldWitness

namespace MacdonaldWitness
open MacdonaldModel
theorem rows_antitone : Antitone rows := by
  intro i j hij
  simp only [rows]
  split_ifs <;> omega

theorem rows_vanish : ∀ j, 6 ≤ j → rows j = 0 := by
  intro j hj
  simp only [rows]
  split_ifs <;> omega

theorem box_injective : Function.Injective box := by decide +kernel

theorem box_range : Set.range box = {x | x.1   <   rows x.2} := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide
  · rcases p with ⟨x,y⟩
    intro h
    have hy : y ≤ 2 := by
      simp only [Set.mem_setOf_eq, rows] at h
      split_ifs at h <;> omega
    interval_cases y
    · have hx : x ≤ 2 := by simpa [rows] using Nat.le_pred_of_lt h
      interval_cases x <;> decide
    · have hx : x ≤ 1 := by simpa [rows] using Nat.le_pred_of_lt h
      interval_cases x <;> decide
    · have hx : x=0 := by simpa [rows] using h
      subst x
      decide

theorem box_reading : ∀ i j : Fin 6, i  <  j → readingBefore (box i) (box j) := by
  decide +kernel

theorem nu_antitone : Antitone nu := by decide +kernel

end MacdonaldWitness

namespace MacdonaldModel
noncomputable def Target : Prop :=
  ∀ (l : ℕ) (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ),
    Antitone rows → (∀ j,l ≤ j → rows j=0) →
    Function.Injective box → Set.range box={x | x.1  <  rows x.2} →
    (∀ i j,i  <  j → readingBefore (box i) (box j)) →
    ∀ nu : Fin l → ℤ,Antitone nu → ∀ (a : ℕ) (b : ℤ),
      0 ≤ coefficient rows box nu a b ∧ (b  <  0 → coefficient rows box nu a b=0)
end MacdonaldModel

namespace MacdonaldWitness
open MacdonaldModel

theorem disproof_of_value (hv : coefficient rows box nu 5 5= -1) : ¬Target := by
  intro h
  have hp : 0 ≤ coefficient rows box nu 5 5 :=
    (h 6 rows box rows_antitone rows_vanish box_injective box_range
      box_reading nu nu_antitone 5 5).1
  rw [hv] at hp
  omega

end MacdonaldWitness


namespace MacdonaldFlow
open scoped BigOperators

theorem eval_reindex {n : ℕ} (e : Fin n ≃ Fin n) (v w : ℕ → State)
    (he : ∀ i : Fin n,w i.val=v (e i).val) (s : State) :
    eval w n s=eval v n s := by
  have h1 := eval_eq_finiteMeaning n e w (fun i : Fin n => v i.val) he s
  have h2 := eval_eq_finiteMeaning n (Equiv.refl (Fin n)) v
    (fun i : Fin n => v i.val) (fun _ => rfl) s
  exact h1.trans h2.symm

theorem eval_congr_prefix (v w : ℕ → State) (n : ℕ)
    (h : ∀ j   <   n,v j=w j) (s : State) : eval v n s=eval w n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [eval,eval]
    apply Finset.sum_congr rfl
    intro k hk
    rw [h n (by omega)]
    exact ih (fun j hj => h j (by omega)) _

theorem eval_difference (v : ℕ → State) (n : ℕ) (s : State) :
    eval v (n+1) s-eval v (n+1) (s-v n)=
      eval v n s-eval v n (s-(7 : ℤ) • v n) := by
  let f : ℕ → ℤ := fun k => eval v n (s-(k : ℤ) • v n)
  have hc (k : Fin 7) : (s-v n)-(k.val : ℤ) • v n=
      s-((k.val+1 : ℕ) : ℤ) • v n := by
    funext c
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  calc
    _ = ∑ k : Fin 7,(f k.val-f (k.val+1)) := by
      rw [eval,eval,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [f]
      rw [hc k]
    _ = f 0-f 7 := by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
      ring
    _ = _ := by simp [f]

theorem cancel_last (v : ℕ → State) (n : ℕ) (s : State)
    (hv : ∀ j   <   n,0 ≤ v j 0) (hq : v n 0=1) (hs : s 0 ≤ 5) :
    eval v (n+1) s-eval v (n+1) (s-v n)=eval v n s := by
  rw [eval_difference]
  have hz : eval v n (s-(7 : ℤ) • v n)=0 := by
    apply eval_zero_of_dot_neg v (MacdonaldWitness.axis 0) n
    · intro j hj
      simpa only [MacdonaldWitness.dot_axis] using hv j hj
    · simp only [MacdonaldWitness.dot_axis,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,hq,mul_one]
      omega
  rw [hz,sub_zero]

end MacdonaldFlow

namespace MacdonaldWitness
open MacdonaldModel MacdonaldFlow
open scoped BigOperators

theorem queryState_insert (x : Root 6) (s : Finset (Root 6)) (hx : x ∉ s)
    (p : Equiv.Perm (Fin 6)) :
    queryState (insert x s) p=queryState s p-
      pack (numeratorQ rows box x) (numeratorT rows box x) (rootEntry x) := by
  funext c
  fin_cases c <;>
    simp [queryState,numQ,numT,numW,Finset.sum_insert hx,pack] <;> ring

theorem signed_powerset_insert {A : Type*} [DecidableEq A] (s : Finset A)
    (x : A) (hx : x ∉ s) (f : Finset A → ℤ) :
    (∑ t ∈ (insert x s).powerset,(-1 : ℤ)^t.card*f t)=
      ∑ t ∈ s.powerset,(-1 : ℤ)^t.card*(f t-f (insert x t)) := by
  rw [Finset.sum_powerset_insert hx]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hxt,pow_succ]
  ring

end MacdonaldWitness

namespace MacdonaldWitness
open MacdonaldModel MacdonaldFlow
open scoped BigOperators

theorem query_q_le (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6)) :
    queryState s p 0 ≤ 5 := by
  change 5-(numQ s : ℤ) ≤ 5
  omega

theorem cancel_factor_sum (v : ℕ → State) (n : ℕ) (s : Finset (Root 6))
    (x : Root 6) (hx : x ∉ s)
    (hv : ∀ j   <   n,0 ≤ v j 0)
    (hQ : numeratorQ rows box x=1) (hT : numeratorT rows box x=0)
    (hvec : v n=pack 1 0 (rootEntry x)) (p : Equiv.Perm (Fin 6)) :
    (∑ t ∈ (insert x s).powerset,(-1 : ℤ)^t.card*eval v (n+1) (queryState t p))=
      ∑ t ∈ s.powerset,(-1 : ℤ)^t.card*eval v n (queryState t p) := by
  rw [signed_powerset_insert s x hx]
  apply Finset.sum_congr rfl
  intro t ht
  have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
  rw [queryState_insert x t hxt p,hQ,hT]
  simp only [Nat.cast_one]
  rw [← hvec]
  apply congrArg (fun z : ℤ => (-1 : ℤ)^t.card*z)
  apply cancel_last v n _ hv
  · rw [hvec]
    rfl
  · exact query_q_le t p

noncomputable def cancelOrder : Fin 25 → Fin 25 :=
  ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,5,16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cancelOrder_bijective : Function.Bijective cancelOrder := by decide +kernel
noncomputable def cancelEquiv : Fin 25 ≃ Fin 25 :=
  Equiv.ofBijective cancelOrder cancelOrder_bijective
noncomputable def cancelledVec (n : ℕ) : State :=
  if h : n   <   25 then MacdonaldPacked.stepVec (cancelOrder ⟨n,h⟩).val else 0

theorem eval_cancelOrder (s : State) :
    eval cancelledVec 25 s=eval MacdonaldPacked.stepVec 25 s := by
  apply eval_reindex cancelEquiv
  intro i
  simp only [cancelledVec,dif_pos i.isLt,cancelEquiv,Equiv.ofBijective_apply]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cancelled_nonneg : ∀ j : Fin 25,∀ c : Fin 7,0 ≤ cancelledVec j.val c := by
  decide +kernel

theorem cancelled_last : cancelledVec 24=pack 1 0 (rootEntry (qr 0)) := by decide +kernel
theorem cancelled_next : cancelledVec 23=pack 1 0 (rootEntry (qr 10)) := by decide +kernel
noncomputable def reducedActive : Finset (Root 6) := (active.erase (qr 0)).erase (qr 10)

theorem active_split : active=insert (qr 0) (insert (qr 10) reducedActive) := by decide +kernel
theorem cancel0_notmem : qr 0 ∉ insert (qr 10) reducedActive := by decide +kernel
theorem cancel10_notmem : qr 10 ∉ reducedActive := by decide +kernel
theorem cancel0Q : numeratorQ rows box (qr 0)=1 := by decide +kernel
theorem cancel0T : numeratorT rows box (qr 0)=0 := by decide +kernel
theorem cancel10Q : numeratorQ rows box (qr 10)=1 := by decide +kernel
theorem cancel10T : numeratorT rows box (qr 10)=0 := by decide +kernel

theorem cancel_power_sum (p : Equiv.Perm (Fin 6)) :
    (∑ t ∈ active.powerset,(-1 : ℤ)^t.card*
      eval MacdonaldPacked.stepVec 25 (queryState t p))=
    ∑ t ∈ reducedActive.powerset,(-1 : ℤ)^t.card*
      eval cancelledVec 23 (queryState t p) := by
  calc
    _ = ∑ t ∈ active.powerset,(-1 : ℤ)^t.card*
        eval cancelledVec 25 (queryState t p) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [eval_cancelOrder]
    _ = ∑ t ∈ (insert (qr 10) reducedActive).powerset,(-1 : ℤ)^t.card*
        eval cancelledVec 24 (queryState t p) := by
      rw [active_split]
      exact cancel_factor_sum cancelledVec 24 (insert (qr 10) reducedActive) (qr 0)
        cancel0_notmem (fun j hj => cancelled_nonneg ⟨j,by omega⟩ 0)
        cancel0Q cancel0T cancelled_last p
    _ = _ := cancel_factor_sum cancelledVec 23 reducedActive (qr 10)
      cancel10_notmem (fun j hj => cancelled_nonneg ⟨j,by omega⟩ 0)
      cancel10Q cancel10T cancelled_next p

theorem coefficient_eq_cancelled : coefficient rows box nu 5 5=
    ∑ s ∈ reducedActive.powerset,(-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval cancelledVec 23 (queryState s p) := by
  rw [coefficient_eq_eval]
  calc
    _ = ∑ p : Equiv.Perm (Fin 6),((Equiv.Perm.sign p : ℤˣ) : ℤ)*
        ∑ s ∈ active.powerset,(-1 : ℤ)^s.card*
          eval MacdonaldPacked.stepVec 25 (queryState s p) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = ∑ p : Equiv.Perm (Fin 6),((Equiv.Perm.sign p : ℤˣ) : ℤ)*
        ∑ s ∈ reducedActive.powerset,(-1 : ℤ)^s.card*
          eval cancelledVec 23 (queryState s p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [cancel_power_sum]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro p hp
      ring

end MacdonaldWitness

namespace MacdonaldReduced
open MacdonaldFlow MacdonaldModel MacdonaldWitness
open scoped BigOperators

noncomputable def goodSets : Finset (Finset (Root 6)) := reducedActive.powerset.filter fun s => numQ s ≤ 5

theorem eval_zero_coord (s : State) (c : Fin 7) (hs : s c   <   0) :
    eval cancelledVec 23 s=0 := by
  apply eval_zero_of_dot_neg cancelledVec (axis c) 23 s
  · intro j hj
    simpa only [dot_axis] using cancelled_nonneg ⟨j,by omega⟩ c
  · simpa only [dot_axis] using hs

theorem bad_perm_zero (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6))
    (hp : p ∉ goodPerms) : eval cancelledVec 23 (queryState s p)=0 := by
  have hn : ¬ ∀ c : Fin 7,0 ≤ pack 0 0 (targetWeight p) c := by
    simpa [goodPerms] using hp
  obtain ⟨c,hc⟩ := not_forall.mp hn
  have hneg : pack 0 0 (targetWeight p) c   <   0 := lt_of_not_ge hc
  apply eval_zero_coord _ c
  have hnum := num_pack_nonneg s c
  fin_cases c <;> simp [queryState,pack] at hneg hnum ⊢ <;> omega

theorem bad_set_zero (s : Finset (Root 6)) (hs : s ∈ reducedActive.powerset)
    (hsg : s ∉ goodSets) (p : Equiv.Perm (Fin 6)) :
    eval cancelledVec 23 (queryState s p)=0 := by
  have hn : 5   <   numQ s := by
    have h : ¬ numQ s ≤ 5 := by simpa [goodSets,hs] using hsg
    omega
  apply eval_zero_coord _ 0
  simp only [queryState,pack,Matrix.cons_val_zero]
  omega

theorem coefficient_eq_good : coefficient rows box nu 5 5=
    ∑ s ∈ goodSets,(-1 : ℤ)^s.card * ∑ p ∈ goodPerms,
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval cancelledVec 23 (queryState s p) := by
  classical
  rw [coefficient_eq_cancelled]
  calc
    _ = ∑ s ∈ goodSets,(-1 : ℤ)^s.card * ∑ p : Equiv.Perm (Fin 6),
        ((Equiv.Perm.sign p : ℤˣ) : ℤ)*eval cancelledVec 23 (queryState s p) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hn
      simp only [bad_set_zero s hs hn,mul_zero,Finset.sum_const_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      apply congrArg (fun z : ℤ => (-1 : ℤ)^s.card*z)
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hn
      rw [bad_perm_zero s p hn,mul_zero]

end MacdonaldReduced

namespace MacdonaldFlow
open scoped BigOperators

def guardHint (guards : ℕ → List State) (n : ℕ) (s : State) (g : ℕ) : Bool :=
  match (guards n)[g]? with
  | none => false
  | some l => decide (dot7 l s   <   0)

theorem guardHint_negative (guards : ℕ → List State) (n : ℕ) (s : State)
    (g : ℕ) (h : guardHint guards n s g=true) :
    ∃ l ∈ guards n,dot l s   <   0 := by
  cases hg : (guards n)[g]? with
  | none => simp [guardHint,hg] at h
  | some l =>
    refine ⟨l,List.mem_of_getElem? hg,?_⟩
    simpa only [guardHint,hg,decide_eq_true_eq,dot7_eq] using h

def refCheckHints (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (g0 g1 : ℕ) (k : Fin 7) : Bool :=
  if 0   <   r.deps k then refCheck v guards T i r k
  else if r.depth=1 then true
  else forceState (child v r k) fun s =>
    guardHint guards (r.depth-1) s g0 || guardHint guards (r.depth-1) s g1

theorem hints_quick_zero (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (g0 g1 : ℕ) (k : Fin 7)
    (hd : 0   <   r.depth) (hp : ¬0   <   r.deps k) (hb : r.depth ≠ 1)
    (h : refCheckHints v guards T i r g0 g1 k=true) :
    quick guards (r.depth-1) (child v r k)=some 0 := by
  have hn : r.depth-1 ≠ 0 := by omega
  have hh : guardHint guards (r.depth-1) (child v r k) g0=true ∨
      guardHint guards (r.depth-1) (child v r k) g1=true := by
    simpa only [refCheckHints,if_neg hp,if_neg hb,forceState_eq,Bool.or_eq_true] using h
  have hg : ∃ l ∈ guards (r.depth-1),dot l (child v r k)   <   0 := by
    rcases hh with h0 | h1
    · exact guardHint_negative guards _ _ g0 h0
    · exact guardHint_negative guards _ _ g1 h1
  simp only [quick,if_neg hn,if_pos hg]

theorem refCheckHints_implies (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (g0 g1 : ℕ) (k : Fin 7)
    (hd : 0   <   r.depth) (h : refCheckHints v guards T i r g0 g1 k=true) :
    refCheck v guards T i r k=true := by
  by_cases hp : 0   <   r.deps k
  · simpa only [refCheckHints,if_pos hp] using h
  · simp only [refCheck,forceNat_eq,if_neg hp,quickFast_eq]
    by_cases hb : r.depth=1
    · simp [hb,quick]
    · rw [hints_quick_zero v guards T i r g0 g1 k hd hp hb h]
      rfl

def refValueHints (v : ℕ → State) {N : ℕ} (T : Fin N → Row)
    (r : Row) (k : Fin 7) : ℤ := forceNat (r.deps k) fun dep =>
  if 0   <   dep then (fetched T (dep-1)).value
  else if r.depth=1 then if eq7 (child v r k) 0 then 1 else 0 else 0

theorem refValueHints_eq (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (g0 g1 : ℕ) (k : Fin 7)
    (hd : 0   <   r.depth) (h : refCheckHints v guards T i r g0 g1 k=true) :
    refValueHints v T r k=refValue v guards T r k := by
  by_cases hp : 0   <   r.deps k
  · simp only [refValueHints,forceNat_eq,refValue,if_pos hp]
  · by_cases hb : r.depth=1
    · simp only [refValueHints,forceNat_eq,refValue,if_neg hp,hb,
        Nat.reduceSub,if_pos,quick,if_pos rfl,Option.getD_some,eq7_iff]
    · have hz := hints_quick_zero v guards T i r g0 g1 k hd hp hb h
      simp only [refValueHints,forceNat_eq,refValue,if_neg hp,if_neg hb,hz,Option.getD_some]

def rowCheckHints (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (hints : Fin N → ℕ × ℕ) (i : Fin N) : Bool :=
  forceNat (hints i).1 fun g0 => forceNat (hints i).2 fun g1 =>
  let r := T i
  let c := refCheckHints v guards T i.val r g0 g1
  let val := refValueHints v T r
  decide (0   <   r.depth) && c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6 &&
    decide (r.value=val 0+val 1+val 2+val 3+val 4+val 5+val 6)

theorem rowCheckHints_sound (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (hints : Fin N → ℕ × ℕ) (i : Fin N)
    (h : rowCheckHints v guards T hints i=true) : strictRowOK v guards T i := by
  apply strictRowCheck_sound v guards T i
  unfold rowCheckHints at h
  simp only [forceNat_eq] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : 0   <   (T i).depth := by tauto
  have hc : ∀ k : Fin 7,refCheckHints v guards T i.val (T i)
      (hints i).1 (hints i).2 k=true := by
    intro k
    fin_cases k <;> tauto
  have hold (k : Fin 7) : refCheck v guards T i.val (T i) k=true :=
    refCheckHints_implies v guards T i.val (T i) _ _ k hd (hc k)
  have hval (k : Fin 7) : refValueHints v T (T i) k=refValueFast v guards T (T i) k := by
    rw [refValueFast_eq]
    exact refValueHints_eq v guards T i.val (T i) _ _ k hd (hc k)
  unfold strictRowCheck
  dsimp only
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  simp_rw [hval] at h
  have h0 := hold 0
  have h1 := hold 1
  have h2 := hold 2
  have h3 := hold 3
  have h4 := hold 4
  have h5 := hold 5
  have h6 := hold 6
  tauto

end MacdonaldFlow

namespace MacdonaldFlow

def guardVector (guards : ℕ → List State) (n g : ℕ) : State :=
  ((guards n)[g]?).getD 0

theorem guardHint_eq_dot (guards : ℕ → List State) (n : ℕ) (s : State) (g : ℕ) :
    guardHint guards n s g=decide (dot7 (guardVector guards n g) s   <   0) := by
  cases hg : (guards n)[g]? with
  | none => simp [guardHint,guardVector,hg,dot7]
  | some l => simp [guardHint,guardVector,hg]

theorem dot7_child (l : State) (v : ℕ → State) (r : Row) (k : Fin 7) :
    dot7 l (child v r k)=dot7 l r.state-(k : ℤ)*dot7 l (v (r.depth-1)) := by
  simp only [dot7_eq,child,dot_sub,dot_smul]

def refCheckDots (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row)
    (a0 b0 a1 b1 : ℤ) (k : Fin 7) : Bool :=
  if 0   <   r.deps k then refCheck v guards T i r k
  else if r.depth=1 then true
  else decide (a0-(k : ℤ)*b0   <   0) || decide (a1-(k : ℤ)*b1   <   0)

theorem refCheckDots_eq (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (i : ℕ) (r : Row) (g0 g1 : ℕ) (k : Fin 7) :
    refCheckDots v guards T i r
      (dot7 (guardVector guards (r.depth-1) g0) r.state)
      (dot7 (guardVector guards (r.depth-1) g0) (v (r.depth-1)))
      (dot7 (guardVector guards (r.depth-1) g1) r.state)
      (dot7 (guardVector guards (r.depth-1) g1) (v (r.depth-1))) k=
      refCheckHints v guards T i r g0 g1 k := by
  simp only [refCheckDots,refCheckHints,forceState_eq,guardHint_eq_dot,dot7_child]

def rowCheckAffine (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (hints : Fin N → ℕ × ℕ) (i : Fin N) : Bool :=
  forceNat (hints i).1 fun g0 => forceNat (hints i).2 fun g1 =>
  let r := T i
  forceInt (dot7 (guardVector guards (r.depth-1) g0) r.state) fun a0 =>
  forceInt (dot7 (guardVector guards (r.depth-1) g0) (v (r.depth-1))) fun b0 =>
  forceInt (dot7 (guardVector guards (r.depth-1) g1) r.state) fun a1 =>
  forceInt (dot7 (guardVector guards (r.depth-1) g1) (v (r.depth-1))) fun b1 =>
  let c := refCheckDots v guards T i.val r a0 b0 a1 b1
  let val := refValueHints v T r
  decide (0   <   r.depth) && c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6 &&
    decide (r.value=val 0+val 1+val 2+val 3+val 4+val 5+val 6)

theorem rowCheckAffine_eq (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (hints : Fin N → ℕ × ℕ) (i : Fin N) :
    rowCheckAffine v guards T hints i=rowCheckHints v guards T hints i := by
  unfold rowCheckAffine rowCheckHints
  simp only [forceNat_eq,forceInt_eq,refCheckDots_eq]

theorem rowCheckAffine_sound (v : ℕ → State) (guards : ℕ → List State)
    {N : ℕ} (T : Fin N → Row) (hints : Fin N → ℕ × ℕ) (i : Fin N)
    (h : rowCheckAffine v guards T hints i=true) : strictRowOK v guards T i := by
  apply rowCheckHints_sound v guards T hints i
  simpa only [rowCheckAffine_eq] using h

end MacdonaldFlow


namespace MacdonaldReducedPacked
open MacdonaldFlow
noncomputable def stepVec : ℕ → State
  | 0 => ![1,0,1,1,1,0,0]
  | 1 => ![1,0,1,1,1,1,0]
  | 2 => ![1,0,1,1,1,1,1]
  | 3 => ![0,1,1,1,1,1,1]
  | 4 => ![0,1,1,1,1,1,0]
  | 5 => ![0,1,1,1,1,0,0]
  | 6 => ![0,1,0,1,1,1,1]
  | 7 => ![0,1,0,1,1,1,0]
  | 8 => ![0,1,0,1,1,0,0]
  | 9 => ![1,0,0,0,0,0,1]
  | 10 => ![1,0,0,0,0,1,1]
  | 11 => ![1,0,0,0,0,1,0]
  | 12 => ![0,1,0,0,1,1,1]
  | 13 => ![0,1,0,0,1,1,0]
  | 14 => ![1,0,1,1,0,0,0]
  | 15 => ![1,0,0,1,0,0,0]
  | 16 => ![1,0,0,0,1,1,1]
  | 17 => ![1,0,0,1,1,1,1]
  | 18 => ![1,0,0,1,1,1,0]
  | 19 => ![0,1,1,0,0,0,0]
  | 20 => ![0,1,1,1,0,0,0]
  | 21 => ![1,0,0,0,1,0,0]
  | 22 => ![1,0,0,1,1,0,0]
  | _ => 0
noncomputable def guards : ℕ → List State
  | 0 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,-1,-1,-1,-1,-1],![0,-1,0,0,0,0,0],![-1,0,0,0,0,0,0]]
  | 1 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,-1,-1],![0,-1,0,0,0,0,0],![-1,0,1,1,-1,-1,-1],![1,0,-1,-1,1,-1,-1],![0,0,1,-1,0,-1,-1],![0,0,-1,1,0,-1,-1],![3,0,-1,-1,-1,-1,-1],![0,0,-1,0,1,-1,-1]]
  | 2 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,0,0,0],![0,0,1,0,0,-1,-1],![-1,0,1,1,-1,0,-1],![1,0,-1,-1,1,0,-1],![2,0,-1,0,-1,0,-1],![-2,0,1,0,1,0,-1],![1,0,-1,0,0,0,-1],![3,0,-1,-1,-1,0,-1]]
  | 3 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,0,0,0],![0,0,1,1,-1,-1,0],![-1,0,1,-1,1,0,0],![2,0,-1,0,-1,0,0],![-2,0,0,1,1,1,-1],![-2,0,0,1,1,0,0],![1,0,0,0,-1,0,0]]
  | 4 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,1,1,0,0,0],![4,4,-1,-1,-1,-1,0],![0,0,0,-1,1,0,0],![2,2,-1,0,-1,1,-1],![1,0,-1,1,-1,0,1],![3,3,-1,-1,-1,0,0],![1,1,-1,-1,1,0,0]]
  | 5 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,1,1,0,0,0],![4,4,-1,-1,-1,-1,0],![0,0,0,-1,1,0,0],![2,2,-1,0,-1,1,-1],![1,1,-1,1,-1,0,0],![1,0,1,-1,-1,1,0]]
  | 6 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,1,1,0,0,0],![4,4,-1,-1,-1,-1,0],![0,0,0,-1,1,0,0],![2,2,-1,0,-1,1,-1],![1,1,-1,1,-1,0,0],![3,3,-1,-1,-1,0,0]]
  | 7 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,0,1,1,0,0],![3,3,0,-1,-1,-1,0],![1,1,0,0,-1,1,-1],![0,0,1,-1,0,0,1],![1,1,0,0,-1,0,0],![1,1,-1,-1,1,0,0],![-1,0,1,-1,1,0,0],![2,2,0,-1,-1,0,0]]
  | 8 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,0,1,1,0,0],![3,3,0,-1,-1,-1,0],![1,1,0,0,-1,1,-1],![-1,0,1,-1,1,0,0],![1,1,0,0,-1,0,0],![1,1,-1,-1,1,0,0],![1,1,1,-1,-1,1,0],![2,2,0,-1,-1,0,0]]
  | 9 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-2,-2,0,1,1,0,0],![3,3,0,-1,-1,-1,0],![1,1,0,0,-1,1,-1],![-1,0,1,-1,1,0,0],![1,1,0,0,-1,0,0],![1,1,-1,-1,1,0,0],![2,2,0,-1,-1,0,0]]
  | 10 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-1,-1,0,1,1,-1,1],![0,0,0,1,-1,0,0],![0,0,0,-1,1,0,0],![1,2,1,-1,-1,0,0],![-1,-2,0,1,1,0,1],![1,1,0,-1,0,1,-1],![0,0,0,0,1,-1,0],![-1,0,1,-1,1,0,1],![0,0,-1,0,1,0,0],![0,-1,0,0,1,0,0],![-1,-1,0,0,1,0,1],![0,1,1,-1,0,0,0],![3,3,-1,-1,-1,0,0]]
  | 11 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![-1,-1,0,1,0,0,1],![1,1,0,-1,1,-1,0],![0,0,0,1,-1,0,0],![0,0,0,-1,1,0,0],![0,1,1,-1,0,0,0],![1,-2,0,1,1,1,-1],![1,1,0,-1,0,1,-1],![0,0,-1,0,1,0,0],![0,-1,0,0,1,0,0],![2,2,0,-1,-1,0,0],![1,1,0,-1,1,0,-1]]
  | 12 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,1,0,0,0],![0,0,0,-1,1,0,0],![0,0,0,1,-1,0,0],![1,2,1,-1,0,-1,0],![0,0,-1,0,1,0,0],![0,1,1,-1,0,0,0],![-1,-1,0,0,1,1,1],![1,1,0,-1,0,1,-1],![1,1,0,-1,1,-1,0],![2,2,0,-1,-1,0,0],![1,1,0,-1,1,0,-1]]
  | 13 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![0,1,1,0,-1,0,0],![0,0,-1,1,0,0,0],![0,0,0,-1,1,0,0],![0,0,0,1,-1,0,1],![1,1,0,0,0,-1,0],![-1,-1,0,1,0,1,1],![1,1,0,0,-1,1,-1],![1,1,0,0,-1,0,0],![0,0,0,1,-1,1,0],![1,1,0,0,0,0,-1]]
  | 14 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![0,1,1,0,-1,0,0],![0,0,-1,1,0,0,0],![0,0,0,-1,1,0,0],![-1,-1,0,1,0,1,1],![1,1,0,0,0,-1,0],![1,1,0,0,-1,1,-1],![1,1,0,0,-1,0,0],![0,0,0,1,-1,1,0],![1,1,0,0,0,0,-1]]
  | 15 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![0,1,1,0,-1,0,0],![0,0,-1,1,0,0,0],![1,1,0,-1,1,-1,0],![-1,-1,0,1,0,1,1],![1,1,0,0,-1,1,-1],![0,1,1,-1,0,0,0],![1,1,0,0,0,-1,0],![1,1,0,0,-1,0,0],![1,1,0,-1,0,1,-1],![0,0,0,1,-1,1,0],![1,1,0,-1,0,0,0],![1,1,0,-1,1,0,-1],![2,2,-1,1,0,-1,-1]]
  | 16 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![0,1,1,0,-1,0,0],![0,0,-1,1,0,0,0],![1,1,0,-1,1,-1,0],![-1,-1,0,1,0,1,1],![1,1,0,0,-1,1,-1],![1,1,0,0,0,-1,0],![1,1,0,-1,0,1,-1],![1,1,0,0,-1,0,0],![0,0,0,1,-1,1,0],![1,1,0,-1,1,0,-1],![1,1,0,-1,0,0,0],![2,2,-1,1,0,-1,-1]]
  | 17 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![2,2,0,0,-1,-1,0],![-1,0,1,1,-1,1,1],![0,0,-1,1,0,0,0],![1,2,1,-1,0,-1,0],![1,1,0,0,-1,1,-1],![1,1,0,-1,1,-1,0],![-1,-1,0,1,0,1,1],![0,1,1,0,-1,0,1],![1,1,0,-1,0,1,-1],![1,1,0,0,0,-1,0],![0,0,0,1,-1,1,0],![1,2,1,-1,-1,0,0],![1,1,0,0,-1,0,0],![1,2,1,-1,-1,1,-1],![1,1,0,-1,1,0,-1],![1,1,0,-1,0,0,0],![1,2,1,-1,0,0,-1],![2,2,-1,1,0,-1,-1]]
  | 18 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![2,2,0,0,-1,-1,0],![-1,0,1,1,-1,1,1],![0,0,-1,1,0,0,0],![1,1,0,-1,1,-1,0],![1,1,0,0,-1,1,-1],![0,1,1,0,-1,0,1],![-1,-1,0,1,0,1,1],![1,1,0,-1,0,1,-1],![1,1,0,0,0,-1,0],![0,0,0,1,-1,1,0],![1,1,0,0,-1,0,0],![1,1,0,-1,1,0,-1],![1,1,0,-1,0,0,0],![0,1,1,0,-1,1,0],![2,2,-1,1,0,-1,-1]]
  | 19 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,0,0,1,0,0],![2,2,0,0,-1,-1,0],![-1,0,1,1,-1,1,1],![0,0,-1,1,0,0,0],![1,1,0,-1,1,-1,0],![1,1,0,0,-1,1,-1],![-1,-1,0,1,0,1,1],![1,1,0,-1,0,1,-1],![1,1,0,0,0,-1,0],![1,1,0,0,-1,0,0],![0,0,0,1,-1,1,0],![0,1,0,1,-1,0,1],![0,1,1,0,-1,1,0],![1,1,0,-1,0,0,0],![1,1,0,-1,1,0,-1],![2,2,-1,1,0,-1,-1]]
  | 20 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,1,0,1,0,0],![1,1,0,0,0,-1,0],![0,0,0,1,-1,1,0],![-1,0,1,1,-1,1,1],![1,1,0,-1,1,-1,0],![1,1,-1,1,0,-1,0],![1,1,0,-1,0,1,-1],![-1,-1,1,1,0,1,1],![1,1,0,0,-1,0,0],![1,0,0,-1,1,1,-1],![0,1,-1,1,0,0,0],![1,0,0,0,1,-1,0],![1,1,0,0,-1,1,-1],![-1,0,0,1,0,1,1],![1,1,-1,1,-1,0,0],![1,0,0,-1,1,0,0],![0,1,0,1,-1,0,1],![1,1,-1,0,1,-1,0],![1,1,-1,1,-1,1,-1],![0,1,1,0,-1,1,0],![1,1,0,-1,1,0,-1],![1,0,0,0,0,1,-1],![1,1,0,-1,0,0,0],![1,1,-1,0,1,0,-1],![1,1,-1,1,0,0,-1],![1,1,-1,0,0,1,-1],![1,0,0,0,1,0,-1]]
  | 21 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,1,0,1,0,0],![1,1,0,0,0,-1,0],![0,0,0,1,-1,1,0],![-1,0,1,1,-1,1,1],![1,1,0,-1,1,-1,0],![1,1,-1,1,0,-1,0],![1,1,0,-1,0,1,-1],![-1,-1,1,1,0,1,1],![1,1,0,0,-1,0,0],![0,1,-1,1,0,0,0],![1,0,0,0,1,-1,0],![1,0,0,0,0,1,-1],![1,1,-1,1,-1,0,0],![-1,0,0,1,0,1,1],![1,1,0,0,-1,1,-1],![0,1,0,1,-1,0,1],![1,1,-1,0,1,0,-1],![1,1,-1,0,1,-1,0],![0,1,1,0,-1,1,0],![1,1,0,-1,1,0,-1],![1,1,0,-1,0,0,0],![1,1,-1,1,-1,1,-1],![1,0,0,0,1,0,-1],![1,1,-1,0,0,1,-1],![1,1,-1,1,0,0,-1]]
  | 22 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,1,0,1,0,0],![1,1,0,0,0,-1,0],![1,1,-1,1,-1,1,-1],![1,1,0,-1,1,-1,0],![0,-1,1,1,0,1,0],![1,1,-1,1,0,-1,0],![1,1,0,0,-1,0,0],![1,1,0,-1,0,1,-1],![0,1,-1,1,0,0,0],![-1,-1,1,1,1,1,1],![1,0,0,0,1,-1,0],![1,1,0,0,-1,1,-1],![1,1,-1,1,-1,0,0],![1,2,0,1,-1,-1,1],![1,0,0,0,0,1,-1],![1,2,1,-1,-1,1,0],![-1,0,0,1,1,1,1],![1,0,0,1,-1,1,0],![1,1,0,-1,1,0,-1],![1,1,-1,0,1,-1,0],![1,1,0,-1,0,0,0],![1,1,-1,0,1,0,-1],![1,0,0,0,1,0,-1],![1,1,-1,0,0,1,-1],![1,1,-1,1,0,0,-1]]
  | 23 => [![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,-1,1,0,1,0,0],![1,1,0,0,0,-1,0],![1,1,-1,1,-1,1,-1],![1,1,0,-1,1,-1,0],![0,-1,1,1,0,1,0],![1,1,-1,1,0,-1,0],![1,1,0,0,-1,0,0],![1,1,0,-1,0,1,-1],![0,1,-1,1,0,0,0],![-1,-1,1,1,1,1,1],![1,0,0,0,1,-1,0],![1,1,0,0,-1,1,-1],![1,1,-1,1,-1,0,0],![1,2,0,1,-1,-1,1],![1,0,0,0,0,1,-1],![-1,0,0,1,1,1,1],![1,0,0,1,-1,1,0],![1,1,0,-1,1,0,-1],![1,1,-1,0,1,-1,0],![1,1,0,-1,0,0,0],![1,1,-1,0,1,0,-1],![1,0,0,0,1,0,-1],![1,1,-1,0,0,1,-1],![1,1,-1,1,0,0,-1]]
  | _ => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece0 : ∀ l ∈ guards 0,∀ j : Fin 0,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece1 : ∀ l ∈ guards 1,∀ j : Fin 1,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece2 : ∀ l ∈ guards 2,∀ j : Fin 2,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece3 : ∀ l ∈ guards 3,∀ j : Fin 3,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece4 : ∀ l ∈ guards 4,∀ j : Fin 4,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece5 : ∀ l ∈ guards 5,∀ j : Fin 5,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece6 : ∀ l ∈ guards 6,∀ j : Fin 6,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece7 : ∀ l ∈ guards 7,∀ j : Fin 7,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece8 : ∀ l ∈ guards 8,∀ j : Fin 8,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece9 : ∀ l ∈ guards 9,∀ j : Fin 9,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece10 : ∀ l ∈ guards 10,∀ j : Fin 10,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece11 : ∀ l ∈ guards 11,∀ j : Fin 11,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece12 : ∀ l ∈ guards 12,∀ j : Fin 12,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece13 : ∀ l ∈ guards 13,∀ j : Fin 13,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece14 : ∀ l ∈ guards 14,∀ j : Fin 14,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece15 : ∀ l ∈ guards 15,∀ j : Fin 15,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece16 : ∀ l ∈ guards 16,∀ j : Fin 16,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece17 : ∀ l ∈ guards 17,∀ j : Fin 17,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece18 : ∀ l ∈ guards 18,∀ j : Fin 18,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece19 : ∀ l ∈ guards 19,∀ j : Fin 19,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece20 : ∀ l ∈ guards 20,∀ j : Fin 20,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece21 : ∀ l ∈ guards 21,∀ j : Fin 21,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece22 : ∀ l ∈ guards 22,∀ j : Fin 22,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def guardPiece23 : ∀ l ∈ guards 23,∀ j : Fin 23,
    0 ≤ dot l (stepVec j.val) := by decide +kernel

theorem guard_small : ∀ n : Fin 24,∀ l ∈ guards n.val,∀ j : Fin n.val,
    0 ≤ dot l (stepVec j.val) := by
  intro n
  fin_cases n
  · exact guardPiece0
  · exact guardPiece1
  · exact guardPiece2
  · exact guardPiece3
  · exact guardPiece4
  · exact guardPiece5
  · exact guardPiece6
  · exact guardPiece7
  · exact guardPiece8
  · exact guardPiece9
  · exact guardPiece10
  · exact guardPiece11
  · exact guardPiece12
  · exact guardPiece13
  · exact guardPiece14
  · exact guardPiece15
  · exact guardPiece16
  · exact guardPiece17
  · exact guardPiece18
  · exact guardPiece19
  · exact guardPiece20
  · exact guardPiece21
  · exact guardPiece22
  · exact guardPiece23

theorem guard_valid : ∀ n l,l ∈ guards n → ∀ j  <  n,0 ≤ dot l (stepVec j) := by
  intro n l hl j hj
  by_cases hn : n  <  24
  · exact guard_small ⟨n,hn⟩ l hl ⟨j,hj⟩
  · obtain ⟨k,hk⟩ : ∃ k,n=k+24 := ⟨n-24,by omega⟩
    subst n
    change l ∈ ([] : List State) at hl
    cases hl


end MacdonaldReducedPacked

namespace MacdonaldReducedData
open MacdonaldFlow
structure CodeChunk where
  start : ℕ
  count : ℕ
  word : ℕ
inductive CodeTree where
  | leaf : CodeChunk → CodeTree
  | node : ℕ → CodeTree → CodeTree → CodeTree
noncomputable def lookupCode : CodeTree → ℕ → CodeChunk
  | .leaf c,_ => c
  | .node m l r,i => if i  <  m then lookupCode l i else lookupCode r i
noncomputable def codeBlock0 : CodeTree :=
(.node 33 (.node 17 (.node 5 (.node 2 (.leaf ⟨0,0,0x2872c0020000089d000080⟩) (.leaf ⟨2,1,0xe012b9c00082004a012b9b0008100000113a000081⟩)) (.node 9 (.leaf ⟨5,1,0x1001b56c40082008c01b56c00081004a01b56b000810000019d7000081⟩) (.leaf ⟨9,1,0x8e12438840082004e1243874008200c2123f3c400810082123f3c000810042123f3b00081000e122fd880084000e122b8c40082000212274000081⟩))) (.node 26 (.node 18 (.leaf ⟨17,1,0xce12438880082⟩) (.leaf ⟨18,1,0xc212c90b00081001612bdf400088009412b9a8800810054b2b9a840082001612b9a800084005412b55c40081001612b55c00082000212b11000081⟩)) (.node 32 (.leaf ⟨26,1,0x21412cd5880081011612cd5800082019412cd574008100d612cd5700082014212c90c40081010212c90c00081⟩) (.leaf ⟨32,2,0x501c212cd5840103⟩)))) (.node 58 (.node 49 (.node 41 (.leaf ⟨33,1,0xd0134378000810090c34377400820050c34377000820018134376000840090133f2c400810050133f2c000810018133f2b000820002133ae000081⟩) (.leaf ⟨41,1,0x1901347c4000810110c347c34008200d0c347c3000820090c347c2400840050c347c20008400181347c100088015013437880081011013437840081⟩)) (.node 56 (.leaf ⟨49,1,0x3501357288008103901357284010103101357280008101d81357260008202421352dc4008102021352dc0008101c21352db00081⟩) (.leaf ⟨56,2,0x240b084d5c9d0040c08028213572700103⟩))) (.node 74 (.node 66 (.leaf ⟨58,1,0x8e63cc7640082004e53cc7540082000e13cba48008400d613c8fc40081008c13c8fc00081004a13c8fb00081000e13c82a40082000213c4b000081⟩) (.leaf ⟨66,1,0xe13cf1ec0088025613cd4880081021613cd484008101cc13cd4800081019613cd4740081014c13cd4700081010a13cd460008100d673cc7680082⟩)) (.node 82 (.leaf ⟨74,1,0x21673d0c28008201ce63d0c240082019673d0c180082014e63d0c140082010e53d0c04008200d673cff0c0084008e63cff080084004e53cfef80084⟩) (.leaf ⟨82,1,0x14e63d43b80084010e53d43a8008403cc13d19400081039613d19340081034c13d19300081031613d1924008102cc13d19200081028a13d19100081⟩)))))
noncomputable def codeBlock1 : CodeTree :=
(.node 153 (.node 121 (.node 106 (.node 98 (.leaf ⟨90,1,0x48e13e02680082044e13e02640082040e13e02540082048213dcac40081044213dcac00081040213dcab0008102ce63d50c40082028e53d50b40082⟩) (.leaf ⟨98,1,0x44e13e3a080084040e13e39f80084059613e0f880081055613e0f840101050c13e0f800081061613e0f74010105cc13e0f70010104ca13e0f600081⟩)) (.node 113 (.leaf ⟨106,1,0x4ce53e7ea80084040e13e719c0088050e63e47240082061673e4718010205ce63e4714010204ce53e47040082048e13e3a0c0084⟩) (.leaf ⟨113,1,0x52a455744008200141455740008401121452cc4008100d81452cc00081008a1452cb0008100521451fa4008100141451fa000820002144e8000081⟩))) (.node 137 (.node 129 (.leaf ⟨121,1,0x2d214571740081029814571700081024a1457160008102121456468008100d8a4564600082019214564540081009454564500082015214557480081⟩) (.leaf ⟨129,1,0x945459bf0008403d21458eec00810152a458ee800820052a458ee4008400141458ee00088039214571880081035814571840081031814571800081⟩)) (.node 145 (.leaf ⟨137,1,0x552145a91800810298a45a910008204d2145a90400810254545a900008204921459c0c008100d8a459c00008404121459bf800810192a459bf40082⟩) (.leaf ⟨145,1,0x254545e0a000840758145b64000810718145b634008106d8145b63000810692145b62400810658145b6200081060a145b61000810318a45a9200082⟩)))) (.node 185 (.node 169 (.node 161 (.leaf ⟨153,1,0x6d8a45edd000820658a45edc000820812145edb400810614545edb000820318a45e0c000840298a45e0b000840792145e0a8008104d2a45e0a40082⟩) (.leaf ⟨161,1,0xa0a146ac60008109d21469f68008108d41469f60008209521469f54008108941469f500082090214667c4008108c214667c00081088214667b00081⟩)) (.node 177 (.leaf ⟨169,1,0xb92146d6f800810952a46d6f400820894146d6f000840b52146ac8800810b18146ac8401010ad8146ac8000810a92146ac7401010a58146ac700101⟩) (.leaf ⟨177,1,0x8941470e9000880ad8a46e42000820cd2146e41801010a58a46e41001020c52146e40400810a14546e40000820c12146d70c008108d4146d7000084⟩))) (.node 194 (.node 193 (.leaf ⟨185,1,0xa58a471bb001040d921471ba800810c52a471ba400820a145471ba0008408d41470ea000880d521470e9c00810b92a470e9800820952a470e940084⟩) (.leaf ⟨193,1,0xad8a471bc00084⟩)) (.node 202 (.leaf ⟨194,2,0x541f4851782e0040c0b0512a45e0b401060381748516a4a0040c0d0598145a924010302c1448516a450040c0804521459c080103010074a916701004180401d214564640103⟩) (.leaf ⟨202,2,0x90265051c3a9004302c0d18146e42401830a8324851b9050080c270bd2146d7080103090265051b5c1004182409821469f6401030682148517b710040c0d0598a45e0c40106⟩)))))
noncomputable def codeBlock2 : CodeTree :=
(.node 268 (.node 236 (.node 220 (.node 212 (.leaf ⟨210,2,0xa8324a91c6ed00818270bd2a470ea80106⟩) (.leaf ⟨212,1,0x1a14df4200084015014dc9c40081011014dc9c0008100d814dc9b00081009014dbca40081005014dbca00081001a14dbc900082000214d85000081⟩)) (.node 228 (.leaf ⟨220,1,0x145014e0164010102d014e0160008100dac4e01400082021014df448008101d014df4440081019014df4400081009a84df4340082005a84df4300082⟩) (.leaf ⟨228,1,0x1a14e2bb00088049014e0e880081045014e0e840081041014e0e80008103d814e0e740081039814e0e700081035814e0e600081031014e01680081⟩))) (.node 252 (.node 244 (.leaf ⟨236,1,0x55014e2be80081051014e2be4008104d014e2be00081021a84e2bd8008201da84e2bd40082019a84e2bd00082009a84e2bc40084005a84e2bc00084⟩) (.leaf ⟨244,1,0x81014e46200081035ac4e45f0008206d014e390c008114d014e39080101149014e39040101069014e3900008100dac4e38d00084059014e2bec0081⟩)) (.node 260 (.leaf ⟨252,1,0x99014e53400081095814e53340081091814e5330008108d814e53240081089814e53200081085814e53100081159014e46280101155014e46240101⟩) (.leaf ⟨260,1,0xad014e7dc00081035ac4e7d80008404da84e6370008201da84e63640084019a84e63600084009a84e63540088005a84e63500088001a14e63400090⟩)))) (.node 296 (.node 284 (.node 276 (.leaf ⟨268,1,0x16d014f3c6401010d5014f3c6000810c1a14f3c4000820c8214f04c400810c4214f04c000810c0214f04b00081085ac4e8aa00082165014e7dc40101⟩) (.leaf ⟨276,1,0xc1a14f73d000840f1014f498800810ed014f498401010e9014f498000810e5814f497401010e1814f497001010dd814f496000810d9014f3c680081⟩)) (.node 292 (.leaf ⟨284,1,0xc1a14fab60008817d014f81240181119014f812000810ddac4f80f00082105014f740c0081175014f74080101171014f74040101101014f74000081⟩) (.leaf ⟨292,1,0x141014fb8c00081185014faba80101181014faba4010112d014faba00081⟩))) (.node 312 (.node 304 (.leaf ⟨296,2,0x381c605391800040c0c065014e38f801031441840538e3d0060c0b05d014e38f001030140a6a138e390041804025a84e38e001060140a405380550040c04025014e01500103⟩) (.leaf ⟨304,2,0x1545740539f6d0080c200a9014e7db0010303c1d6b139f65004180e071ac4e7d9001060481f405391860040c11151014e461401830401e405391840040c0f075814e46040103⟩)) (.node 320 (.leaf ⟨312,2,0xc8340853cf150040c310cc214f3c5001030982f4053a2b40040c25169814e8ac401830902e6053a2b00040c230b5814e8ab401030882c6053a2ac0040c56161014e7db80203⟩) (.leaf ⟨320,2,0xe8444053e0440060c3910d814f810401830e0426053e0400060c360fd014f73f8010316c3e4053dcfd0060c350f5014f73f001030c8346853dcf900418310cda14f73e00106⟩)))))
noncomputable def codeBlock3 : CodeTree :=
(.node 388 (.node 356 (.node 342 (.node 336 (.leaf ⟨328,2,0x170484053eae50060c4011d014fab9001030d83f6a13eae2004185b0f9a84fab8401860d43d6a13eae000418310cda14fab70010c0f0454053e0460060c3b179014f81140303⟩) (.leaf ⟨336,2,0x17c624053ee2d00e0c4613d014fb8b001830e4436b13ee250061838109ac4fb89001861044a4053eae70040c5d125014fab980183⟩)) (.node 348 (.leaf ⟨342,3,0xf045139014fb8a802070ec5e135014fb8a403870e844131014fb8a002070481f0a5014e7da80187044540a1014e7da402070401e09d014e7da00187⟩) (.leaf ⟨348,1,0x1c005691200081018005666c40081014005666c00081010005666b0008100c005659a40081008005659a00081004005659900081000005622000081⟩))) (.node 372 (.node 364 (.leaf ⟨356,1,0x15400569e54010115000569e50010103400569e40008103000569148008102c005691440081028005691400081024005691340081020005691300081⟩) (.leaf ⟨364,1,0x540056ab8400810500056ab80008104c0056ab7400810480056ab7000810440056ab60008104000569e68008103c00569e64010103800569e600081⟩)) (.node 380 (.leaf ⟨372,1,0x740056c8e000810700056c8d8008106c0056c8d400810680056c8d000810640056c8c400810600056c8c0008105c0056c8b000810580056ab880081⟩) (.leaf ⟨380,1,0x1680056d5f801011640056d5f401811600056d5f0010115c0056d5e401011580056d5e001010800056c8ec008107c0056c8e800810780056c8e40081⟩)))) (.node 420 (.node 404 (.node 396 (.leaf ⟨388,1,0x1740056e31001011700056e304010116c0056e30001010980056e2f000810940056d60c00810900056d608010108c0056d60401010880056d6000081⟩) (.leaf ⟨396,1,0xb00056f02400810ac0056f02000810a80056f01000810a40056e32801010a00056e324010109c0056e320008117c0056e31801011780056e3140181⟩)) (.node 412 (.leaf ⟨404,1,0x21000571aa8018120c00571aa4020120800571aa0018118400571a94010118000571a9001010c80057005400810c40057005000810c0005700400081⟩) (.leaf ⟨412,1,0x8e057c92400820f16057a1c400810ecc057a1c000810e8c057a1b00081000e05791840082198005727b40101194005727b001010e4005727a00081⟩))) (.node 436 (.node 428 (.leaf ⟨420,1,0xf8c057d96000811ad6057d95401011a8c057d95001010f4c057d9400081018e057d6480082014e057d6440082010e057d634008200ce057c9280082⟩) (.leaf ⟨428,1,0x1196057e68800811156057e6840101110c057e680008110d6057e6740101108c057e6700101104c057e66000811016057d96800810fd6057d9640101⟩)) (.node 444 (.leaf ⟨436,1,0x38e0580de40082154e0580dd80102150e0580dd40102030e05800cc008202ce05800c80082028e05800c40082024e05800b80082020e05800b40082⟩) (.leaf ⟨444,1,0x120c058110000811c1605810f801011bd605810f401811b8c05810f001011b5605810e401011b0c05810e00101040e0580dec008203ce0580de80102⟩)))))
noncomputable def codeBlock4 : CodeTree :=
(.node 516 (.node 484 (.node 468 (.node 460 (.leaf ⟨452,1,0x54e0581b080082050e0581b04008204ce0581af80082048e0581af40082044e0581ae4008212d6058110c0081129605811080101125605811040101⟩) (.leaf ⟨460,1,0x60e058384400821d560581e1801811d160581e1403011ccc0581e1001811c960581e0401811c4c0581e000181130c0581df00081058e0581b0c0082⟩)) (.node 476 (.leaf ⟨468,1,0x168e058457c0102164e05845780182160e05845740102078e05838680082074e0583864008206ce05838580082068e05838540082064e05838480082⟩) (.leaf ⟨476,1,0x1ed6058489401811e8c058489001011e56058488801011e16058488401811dcc05848800101090e058458c010208ce05845880102088e05845840082⟩))) (.node 500 (.node 492 (.leaf ⟨484,1,0x9ce05852a4008217ce058529c0102178e05852980182174e05852940102170e0585288010216ce058528401021f56058489c01011f1605848980181⟩) (.leaf ⟨492,1,0xa8e0585f94008221d605855a80201219605855a40381214c05855a002011fd6058559401811f8c058559001810a4e05852ac01020a0e05852a80102⟩)) (.node 508 (.leaf ⟨500,1,0xd0e0586fe800820cce0586fe400820c8e0586fd800820c4e0586fd400820b8e0585fb800820b4e0585fb400820b0e0585fa800820ace0585fa40082⟩) (.leaf ⟨508,1,0x198e05897380102194e05897340102190e0588a3c020218ce0588a380202188e0588a340102210e0588a2c018220ce0588a280202208e0588a240182⟩)))) (.node 548 (.node 532 (.node 524 (.leaf ⟨516,1,0x18e05945cc0084014e05945c80084004e059389800840f0eb59114800820ece659114400820e8e659113400821a0e0589748018219ce05897440102⟩) (.leaf ⟨524,1,0x10ceb5955f80102108e65955f40102104e65955e40082100eb5948ec00820fceb5948e801020f8e65948e400821aceb5948d801021a8e65948d40102⟩)) (.node 540 (.leaf ⟨532,1,0x34e0597d48008402ce059704c0084028e05970480084024e059703c008401ce05970280084118eb59560c0082114eb5956080102110e65956040082⟩) (.leaf ⟨540,1,0x128eb59808c0102124eb5980880102120e659808400821c0eb59807c01021bceb59807801821b8e6598074010203ce0597d6c0104038e0597d680084⟩))) (.node 564 (.node 556 (.leaf ⟨548,1,0x1d0eb598d9803021cce6598d9401821c8eb598d8801821c4e6598d840182054e0598a8c0084050e0598a88008404ce0598a7c0084048e0598a780084⟩) (.leaf ⟨556,1,0x74e059a7e8008406ce059a7dc0084068e059a7d80084064e059a7cc008405ce059a7b80084138eb598da80182134e6598da400821d4eb598d9c0182⟩)) (.node 572 (.leaf ⟨564,1,0x140e659b82400821f0eb59b81c01821eceb59b81801821e8e659b814010208ce059b50c0104088e059b508008415ce059b4ec0104084e059b4d80084⟩) (.leaf ⟨572,1,0x214e659c52402020a0e059c22c010409ce059c2280084178e059c21c0184174e059c2180104098e059c1f80084148eb59b82c0102144eb59b8280102⟩)))))
noncomputable def codeBlock5 : CodeTree :=
(.node 640 (.node 612 (.node 596 (.node 588 (.leaf ⟨580,1,0xb8e059cf3c00840b4e059cf3800840b0e059cf2c00840ace059cf280084204eb59c5380382200e659c534018221ceb59c52c0202218eb59c5280382⟩) (.leaf ⟨588,1,0xe0e059f9cc01040dce059f9c8008418ce059f9bc0204188e059f9b801040d4e059df7800840d0e059df6c00840cce059df6800840bce059cf480084⟩)) (.node 604 (.leaf ⟨596,1,0x108e65ac57801040fceb5ab86c01040f8e65ab86800840f0eb5a80cc00840ece65a80c800841a4e05a06d801041a0e05a06cc018419ce05a06c80104⟩) (.leaf ⟨604,1,0x124eb5af00c0104120e65af008008411ce65aefd80084034e05aeccc008801ce05adfac0088114eb5ac58c0104110e65ac588008410ceb5ac57c0104⟩))) (.node 628 (.node 620 (.leaf ⟨612,1,0x84e05b245c0088074e05b176c008805ce05b173c0088138eb5afd2c0184134e65afd2800841d0eb5afd1c03041cce65afd180184050e05afa0c0088⟩) (.leaf ⟨620,1,0x204eb5b34bc0384200e65b34b8018409ce05b31ac0088098e05b317c0088144eb5b27ac0104140e65b27a8008413ce65b27680084158e05b246c0108⟩)) (.node 636 (.leaf ⟨628,1,0x110e65c350c00881a4e05b765c01080dce05b694c00880d8e05b690c00880d4e05b4efc00880bce05b3ecc00880b4e05b3ebc008814ce65b34c80084⟩) (.leaf ⟨636,1,0x14ce65ca44c00881d8e65c96fc0108134e65c6cac008811ce65c5f5c0088⟩)))) (.node 672 (.node 656 (.node 648 (.leaf ⟨640,1,0x1c005f2e200081018005f03c40081014005f03c00081010005f03b0008100c005ef6a40081008005ef6a00081004005ef6900081000005ebf000081⟩) (.leaf ⟨648,1,0x3c005f3b540101038005f3b500101034005f3b400081030005f2e48008102c005f2e440081028005f2e400081024005f2e340081020005f2e300081⟩)) (.node 664 (.leaf ⟨656,1,0x5c005f48840081058005f48800081054005f48740081050005f4870008104c005f48600081048005f3b680081044005f3b640101040005f3b600081⟩) (.leaf ⟨664,1,0x80005f65e40081078005f65d80081074005f65d40081070005f65d0008106c005f65c40081068005f65c00081064005f65b00081060005f48880081⟩))) (.node 688 (.node 680 (.leaf ⟨672,1,0xa4005f7304010109c005f72f80101098005f72f40181094005f72f00101090005f72e4010108c005f72e00101088005f65ec0081084005f65e80081⟩) (.leaf ⟨680,1,0xc4005f801801010c0005f801401810bc005f801001010b8005f800401010b4005f800001010b0005f7ff000810ac005f730c00810a8005f73080101⟩)) (.node 696 (.leaf ⟨688,1,0xfc005fb7a801810f0005fb79401010e8005f9d5400810dc005f8d2400810d8005f8d2000810d4005f8d1000810d0005f802801010cc005f80240101⟩) (.leaf ⟨696,1,0x9a0606634008212180606628008111940603ec40081114c0603ec00081110a0603eb00081001a0602e94008210ca0602e840081108005fc4b40101⟩)))))
noncomputable def codeBlock6 : CodeTree :=
(.node 768 (.node 736 (.node 720 (.node 712 (.leaf ⟨704,1,0x139406076540101134c06076500101130a06076400081019a06073580082015a0607354008212d806073480081124a0607334008100da06066380082⟩) (.leaf ⟨712,1,0x15a606083840101154c0608380008115180608374010114cc06083700101148a0608360008114540607668008114140607664010113cc06076600081⟩)) (.node 728 (.leaf ⟨720,1,0x1858060aaec00811798060aad80101031a0609ddc008202da0609dd80082029a0609dd4008217180609dcc008116580609db8008115d806083880081⟩) (.leaf ⟨728,1,0x1994060adf801011954060adf40181190c060adf0010118d4060ade40101188c060ade00101049a060aafc0082045a060aaf80102041a060aaf40082⟩))) (.node 752 (.node 744 (.leaf ⟨736,1,0x59a060b81400821c18060b80c00811b58060b7f800811aca060b7e400811a94060ae0c00811a54060ae0801011a14060ae04010119cc060ae000081⟩) (.leaf ⟨744,1,0x1d98060bb1801811d66060bb1403011d0c060bb1001811cd8060bb0401811c8c060bb0001811c4a060baf00081061a060b81c008205da060b8180082⟩)) (.node 760 (.leaf ⟨752,1,0xa9a060e29c01020a5a060e29801020a1a060e29400821fd8060e27c0101085a060d57c0082081a060d578008207da060d57400821e18060d5480081⟩) (.leaf ⟨760,1,0xcda060efb801020c9a060efb400822398060ef9c010122d8060ef8801012254060e59c01012214060e59801812154060e58801012114060e5840181⟩)))) (.node 800 (.node 784 (.node 776 (.leaf ⟨768,1,0x29d8061343801012898061272c018127580610cd800812658060fca8008125ca060fc9400812598060f2a802012566060f2a4038124d8060f2940181⟩) (.leaf ⟨776,1,0x1218d61d5bc00822b4a061d59800811194d61ae580082115a661ae5400822b18061ae4800812a8a061ae340081001a0619e28008410da5619e180082⟩)) (.node 792 (.leaf ⟨784,1,0x2d18061e5ec00812c58061e5d80101019a061e2ec0084015a061e2e8008412d8d61e2dc00822bd8061e2cc008100da061d5cc0084009a061d5c80084⟩) (.leaf ⟨792,1,0x15a6d61f3180102155a661f31400822e98061f30c00812dd8061f2f801012d4a061f2e400811454d61e5fc00821414d61e5f8010213da661e5f40082⟩))) (.node 816 (.node 808 (.leaf ⟨800,1,0x31180621d7c0101045a0621a8c0104041a0621a8800842fca0621a48008102da0620d6c0084029a0620d6800842f180620d3c00812eca0620d280081⟩) (.leaf ⟨808,1,0x34180622a9c018133580622a88018105da06227ac0084059a06227a800843258062277c00811a54d621d9c01021a14d621d98010219da6621d940082⟩)) (.node 824 (.leaf ⟨816,1,0xa5a062522c01040a1a06252280084365806251ec0101360a06251d80081081a062450c008407da06245080084351806244cc008134ca06244b80081⟩) (.leaf ⟨824,1,0x2b18d631ddc00823f180631dcc0081001a0630dbc008810da5630dac00843b580626c2c00813a58062622c02010c9a0625f480084388a0625ef80081⟩)))))
noncomputable def codeBlock7 : CodeTree :=
(.node 893 (.node 861 (.node 848 (.node 840 (.leaf ⟨832,1,0x40ca0637cac00814018063627c01011414d63558c010413da66355880084015a063527c0088009a063455c00881194d631dec0084115a6631de80084⟩) (.leaf ⟨840,1,0x7da063b49c0088434a063b43c00811a14d638d2c010419da6638d280084414a0638cd80081041a0638a1c0088410a06389cc0081029a0637cfc0088⟩)) (.node 853 (.leaf ⟨848,1,0x480a064fc5c0081470a064060c0081450a063ce7c00810a1a063c1bc008843ca063c15c0081⟩) (.leaf ⟨853,2,0x3c6000182aba0080c0e17c0060aae401830345d00182ab50060c0916c00609dc801030205a001827710040c0716000609db401030104a00181cd10040c0111c006066240103⟩))) (.node 877 (.node 869 (.leaf ⟨861,2,0x747c0018355a0040c1c1ec0060d564010306c7a001835560040c1a1e40060d554010306477001835510040c151bc0060b80801030506e00182e010040c131b00060b7f40103⟩) (.leaf ⟨869,2,0xb88d00183be600a0c2d2300060ef9402030b08a00183be10060c272080060e28c020309881001838a200a0c252000060e28401830907e0018389e00a0c231f40060e2740203⟩)) (.node 885 (.leaf ⟨877,2,0xe49e001843390040c3827000610cd401030dc9b00183f2e0040c362680060fcb401030d49800183f290040c312440060efac02030c09000183bea00a0c2f23c0060efa40183⟩) (.leaf ⟨885,2,0x108a900184d1200a0c412a0006134440203100a600184d0d0060c3f2940061273c03830f8a4001849ce0100c3c2840061272803030eca0001849c900a0c3a27c00610ce80103⟩)))) (.node 925 (.node 909 (.node 901 (.leaf ⟨893,2,0x148b628187cbd0060c4e2cd4061e5e80203134b2301879790060c4c2c0a061e5d401830104a681878b600418492b8a061e2c80103004476818756e00418442aca061ae440103⟩) (.leaf ⟨901,2,0x3c606818869f008180e17da0621a780186178c16018869b0080c0916da0620d5c01060205a6818835600418592f980620d4c0103150b960187cc20080c532e0c061f3040183⟩)) (.node 917 (.leaf ⟨909,2,0x506e681889e6004186d32d8062278c01031acc8281889de0040c6631d40621d8c0203194c65018876200a0c64314c0621d84018318cc35018875e00a0c62308c0621d740203⟩) (.leaf ⟨917,2,0x707b6818913e0041878359806244dc01031d4d298188aaa0120c74344c0622aa402031cccf60188aa60120c72338c0622a9403031c4cc28188aa10080c151bda062279c0106⟩))) (.node 941 (.node 933 (.leaf ⟨925,2,0x22ce4601897c700a0c883854062552c028321ce05018954a00a0c853794062551c0283210dd5018954600c0c83370c06255140203098816818948700a1825201a06252180186⟩) (.leaf ⟨933,2,0x264ef60189b0f0040c973b0a0626c280103254eb9818988e01c0c943a8c0626234038324ce86018988a0140c9239cc062622403830c090681897cf00a182f23da0625f380186⟩)) (.node 949 (.leaf ⟨941,2,0x2c4fe6018d55b0080c04129a063526c010c124ae6958d497004180111da063454c010c110ab6958c77600418aa3eca0631dc8010329cf96018a8f300a0c9d3c980627c6c0103⟩) (.leaf ⟨949,2,0x385f6818e2830063008169a0637cec010c150b96358d8a700818532e1a663629801862dd026018d8a30080cb53fca06362780183138b35358d55f008184d2c9a66355780186⟩)))))
noncomputable def codeBlock8 : CodeTree :=
(.node 1019 (.node 989 (.node 973 (.node 965 (.leaf ⟨957,2,0x218df6998f12e0061825201a063c1ac018c361102818f05b0060c74345a6639a3802063350a6018e6870120c141b9a063972c010c194c65358e34700a1864315a6638d180186⟩) (.leaf ⟨965,2,0x218df69994d130063111488a06533fc0183190c569993f2b006304d2c9a664c50c018c110ab6959235b00430aa3eda5648d5c01060bc8f6818f3b300630873814d63c4bc0286⟩)) (.node 981 (.leaf ⟨973,3,0xb08a38c00625f1802870907e36c0062520c038708c7d3680062520802870687935c006244e8018706477354006244d8018704c6c3280062278801870345d30000621a68020701c582f400620d480187⟩) (.leaf ⟨981,3,0xf0a13d4006296bc05070eca03d0006296b803870e49e3cc00627c7801870e09c3c400627c6801870d89a3c000626c4801870d4983b800626c3801870b88d39800625f2c03870b48c39400625f280287⟩))) (.node 1005 (.node 997 (.leaf ⟨989,3,0x345d301a06389fc020e01c582f5a0637cdc018e148b6404a06362880207130b03f4a06355680207104a83e80062a3d80307100a63e00062a3c802870f8a43dc006296cc05070f4a33d8006296c80307⟩) (.leaf ⟨997,3,0x8c7d369a063c19c028e1cccf43180639a2c06071c8ce42cc0639a2803871c4cc424a0639a18038704c6c329a063971c018e1acc8420a063970c018718cc341d40638d0c0387188c2418c0638d080287⟩)) (.node 1013 (.leaf ⟨1005,3,0xf4a33d9a064065c030e25cec464a063dbbc0187250ea460c063d1c8040724ce845d8063d1bc0887248e7458c063d1b805070b48c395a063cebc028e210dd44d4063c4ac040720cdc448c063c4a80287⟩) (.leaf ⟨1013,3,0x20cdc449a665343c028e1c8ce42da66509bc038e188c2419a664fc9c028e148b6405a564d21c020e2d4ff47ca064d20c0207130b03f5a564c4fc020e⟩)))) (.node 1051 (.node 1035 (.node 1027 (.leaf ⟨1019,4,0x248e745923301950530163c7133109484a06509ac040f100a63e11e001904d700e3c3b280f44740064064c040f0e09c3c51b0018faff0083c35260ee4680063dbcc020f0b08a38d150018f3ab00c3c191dcd54380063b46c020f⟩) (.leaf ⟨1027,1,0x40e06947f00082028e0693ad00082111a06910580081014e06910500082101a06903380081008e069033000820e9a068cb940081000e068cb900082⟩)) (.node 1043 (.leaf ⟨1035,1,0x235a06a4b5800810f2076a4b500082226206a3b2800810e9a76a3b240082000e06a3b200084221a06a3b1800810e4e56a3b140082058e06955100082⟩) (.leaf ⟨1043,1,0x359a76a7fd40102010e06a7fd00084246206a72cc0081008e06a72c0008423da06a72bc0081355a76a72b40102004e06a72b00084238a06a72980081⟩))) (.node 1067 (.node 1059 (.leaf ⟨1051,1,0x20e06aaa500084285a06aaa3c0081280a06aaa28008113a076a90100082122076a82f00082256206a7fec0081014e06a7fe0008424da06a7fdc0081⟩) (.leaf ⟨1059,1,0x2c0a06ae1b80081058e06ac4a00084050e06ac4900084182076aba900082040e06ab7800084038e06ab7700104290a06ab7480081028e06aaa600084⟩)) (.node 1075 (.leaf ⟨1067,1,0xe4e56baaa400840b4e06afc3001042e0a06afbf80081090e06aef1001042d5a06aeeec01012d0a06aeed80081070e06ae1f000842c5a06ae1cc0081⟩) (.leaf ⟨1075,1,0x3f5a76bbad401020ece56bbad000842f6206baabc0081226276baab800820e9a76baab40084000e06baab000882f2206baaac0081221a76baaa80082⟩)))))
noncomputable def codeBlock9 : CodeTree :=
(.node 1147 (.node 1115 (.node 1099 (.node 1091 (.leaf ⟨1083,1,0x3fda76bef580102104e56bef540084008e06be2500088355a76be2440104004e06be2400088306206bbaec00810f2076bbae000842fda06bbadc0081⟩) (.leaf ⟨1091,1,0x1ce06c19d0008831ca06c19ac0081132076bff900104122076bf280008411a076bf2700104014e06bef700088359a76bef640104010e06bef600088⟩)) (.node 1107 (.leaf ⟨1099,1,0x176076c2a10010432ca06c29d80081038e06c27000108369a76c26f40184034e06c26f00088324a06c26cc0081020e06c19e0008835da76c19d40104⟩) (.leaf ⟨1107,1,0x509a06c5e6c0181340a06c5e5c0081068e06c51700088338a06c513c00811b6076c37300184050e06c34200088375a76c3414010404ce06c34100088⟩))) (.node 1131 (.node 1123 (.leaf ⟨1115,1,0xe06d1a4000902f2276d1a3c0082221a76d1a3800840e4e56d1a3400880cce06c78d000880ace06c6bb00108348a06c6b7c0081088e06c5e900108⟩) (.leaf ⟨1123,1,0x4e06d51d000903f5a76d2a6401040ece56d2a6000884bda76d2a580102228e56d2a5400842f6276d1a4c0082226276d1a4800840e9a76d1a440088⟩)) (.node 1139 (.leaf ⟨1131,1,0x11a076d62000108405a76d61f40184114e56d61f00088359a76d5ef40108010e06d5ef000903fda76d5ee80104104e56d5ee40088355a76d51d40108⟩) (.leaf ⟨1139,1,0x449a76da3980104190e56da394008816e076d99900108350a06d995c0081369a76d96840188034e06d96800090411a76d6f14018412ce56d6f100088⟩)))) (.node 1176 (.node 1163 (.node 1155 (.leaf ⟨1147,1,0x3a9a76ddb3401880a8e06ddb30009052da06dd0fc0181381a76dc0f40108064e06dc0f000901ae076da6b00188375a76da3a4010804ce06da3a00090⟩) (.leaf ⟨1155,1,0x114e56ed18000903fda76ece780108104e56ece7400904bda76e99e80104228e56e99e4008834ce56e129c00823c1a76de85401080c8e06de8500090⟩)) (.node 1171 (.leaf ⟨1163,1,0x459a76f163402081a8e56f16300090449a76f13280108190e56f13240090369a76f061401904dda76ede98018426ce56ede940088405a76ed1840188⟩) (.leaf ⟨1171,1,0x3e9a76f8f7401903cda76f681401104ada76f57d8010820ce56f57d400903a9a76f4ac40190⟩))) (.node 1192 (.node 1184 (.leaf ⟨1176,2,0xc3f381a9cb1004183e3f9a06a72b801830f48c801a92d50040c1719c00695514010304458001a51fd0060c0b14c00693ad4010301843001a44150040c030fc006903340103⟩) (.leaf ⟨1184,2,0x1409f801aa4060060c4f27a006a9014018312899801aa0be0060c49262006a82f4018311094681a9ffa0040c0610ce06a7fe4010610900681a9ff60060c40241a06a72c80103⟩)) (.node 1200 (.leaf ⟨1192,2,0x168a6681aade30060c11160e06ab78401863710b681aadde00e0c0f36ce06ab7740286154a3681aaa9b0040c0b14ce06aaa64010636508681aaa960080c09360e06aaa540186⟩) (.leaf ⟨1200,2,0x94e7381abbc500c181f1c4e06ae2040106074e3381ab87d00618692b5a06ac4ac010305c67381ab12900418df451a06ac4980203054de381ab12500618612a2006aba940183⟩)))))
noncomputable def codeBlock10 : CodeTree :=
(.node 1272 (.node 1240 (.node 1224 (.node 1216 (.leaf ⟨1208,2,0x23d31681af8930060c3e3f9a76be2480186234c0681aeeba0040c3d232076bbae4010622d30681aeeb60060c301f8e06afc4401860b8ed381abf0d00c18271d4e06aef240186⟩) (.leaf ⟨1216,2,0x1109469dafbde004180610ce06bef74010c24d33681afbdb0060c42401a76bef68018624932681afbd70060c9130a206be25c01031009069daf89600418030fce06be254010c⟩)) (.node 1232 (.leaf ⟨1224,2,0x41939681affe600e0c4d416076bff940286268c5681afca30060c49262076bf284018625d36681afc9f00a0d034d5a06bf278038311d0281dafc9d00a189530e206bef7c0103⟩) (.leaf ⟨1232,2,0x42964681b09bf0100c56539a76c26f8030602c53381b067d00430d9421a76c19e80206024d8381b0679006310758da06c19dc02831454d69db0676008189d4e9a06bff9c0283⟩))) (.node 1256 (.node 1248 (.leaf ⟨1240,2,0x54de381b0d0900631135a1a06c341c02831954f69db0d0600818612a2076c2a2401861790f81db0a8500c1811160e06c2714018c3710b69db09c200e180f36ce06c2704028c⟩) (.leaf ⟨1248,2,0x94e7381b17a900c30e6549a76c5e98050608ce5381b17a500c301d38ce06c5184018c3895169db145e00a181b384e06c5174018c1b91981db0dcd01418df451a76c34280206⟩)) (.node 1264 (.leaf ⟨1256,2,0x2fd48681b4a9b0060c8b4c1a76d2a6801862f947681b4a970060cf2561a76c78d802860d0f1381b1e35006302e3b4e06c6bc4030c3b15569db1aee014182c3ace06c6bb4030c⟩) (.leaf ⟨1264,2,0x24d3369db57bf0061842401a76d5ef8018c2493269db57bb006189130a276d51ec01061009069db547a00430030fce06d51e4011823d3169db5477006183e3f9a76d51d8018c⟩)))) (.node 1304 (.node 1288 (.node 1280 (.leaf ⟨1272,2,0x3650869db625e0083009360e06d897401984e177681b5bc70100c9c589a76d6f18030640d3569db588200e184740a076d6204028c4d175681b587f0100c96585a76d61f80306⟩) (.leaf ⟨1280,2,0x2ad6769db68e7008185e43e076d99a4030c4396569db6666014185c436076d9994030c3710b69db65a600e300f36ce06d969402984296469db65a30101856539a76d9688030c⟩)) (.node 1296 (.leaf ⟨1288,2,0x3995269db738a0143023394e06dce24031846d7b69db703f00c1870541a76dc0f8020c4616a69db69ae020186c45e076da6b4048c44d6869db68eb00a186553da76da3a8020c⟩) (.leaf ⟨1296,2,0x4b17d69db7a1700c188455da76de858020c2052981db779501c30ec555a76ddb48050c0b0eb381b76d100c61245f1a76ddb3c05861f15469db76ce00e307847e076dd134038c⟩))) (.node 1320 (.node 1312 (.leaf ⟨1304,2,0x2493269dbb39f00630be51da76e99ec01863f16069db87fe01630383ece06e1ff403183dd5b69db84b601a30363d8e06e12d403983d55a69db7e2600a30353d0e06df8940198⟩) (.leaf ⟨1312,2,0x2ad6769dbc4cb008310e595a76f0928050c1710d81dbc24900c610a591a76f061c040c1594e69dbc18600c60c65d9a76ede9c03064d17569dbb4630101896585a76ed188030c⟩)) (.node 1328 (.leaf ⟨1320,2,0x2ed7369dbd5f700831285c1a76f4dd80a0c2012781dbd37501461245f1a76f4acc058c1f15469dbd2b200e60e6549a76f3db805185018169dbc58f02218ae5a5a76f1638050c⟩) (.leaf ⟨1328,2,0x12e601a76f8f7c060c21d5f69dbe3de00e60f756da76f826806984b57e69dbda0700c3085565a76f68180218⟩)))))
noncomputable def codeBlock11 : CodeTree :=
(.node 1385 (.node 1365 (.node 1349 (.node 1341 (.leaf ⟨1333,3,0x149094eda06c19ec028712899312006bf28802070c47f2e4006afc4802870a0762d8006aef280287080722c8006ae2080187060682b0006ac4a8018704859294006ab788020703054288006aaa680187⟩) (.leaf ⟨1341,3,0x18caa336006c2a2c0287188a9332006c2a28028717d104f6006c2a180507168a6329a06c271c020704859294e06c2718020e15d0c4f1a06c270c0407154a3321a06c19fc018703054288e06c19f8018e⟩)) (.node 1357 (.leaf ⟨1349,3,0xbcee494e06c6bc8050e0a0762d8e06c5eb8028e3a51e50da06c5eac0607098e8474e06c5ea8050e080722c8e06c5198018e078e4470e06c5188028e1bd1a506006c37380807199154fda06c342c0287⟩) (.leaf ⟨1357,3,0x17d104f6076d99a8050e29d665e1a06d999c070715d0c4f1a76d969c040e154a3321a76d898c018e03054288e06d8988019c149094eda76d897c028e25d36525a06d620c04073bd26519a06c6bcc0607⟩))) (.node 1381 (.node 1373 (.leaf ⟨1365,3,0x1f5565bda76ddb4c070e1e922512076dd148058e1e5205b6076dd138068e3a51e50da76dce3c060e098e8474e06dce38051c1d1535b1a76dce2c070e2bd6b5e5a06da6bc0b074453e529a06d99ac0607⟩) (.leaf ⟨1373,3,0x2e971609a76f4ddc100e4856e5e9a76f40cc090e1e5205b6076f40c8069c1d1535b1a76f3dbc071c29d665e1a76f092c070e3e55e5d1a76e12ec0b8e0dcf8574e06e12e8089c2092a5ca076dde580d0e⟩)) (.node 1382 (.leaf ⟨1381,3,0x2195c5fda76f826c0a9c⟩) (.leaf ⟨1382,4,0x7b48d45532006dd14c078f0a4772dcd1001b17af00c3c211ccb333c006c519c020f⟩)))) (.node 1417 (.node 1401 (.node 1393 (.leaf ⟨1385,0,0x69dd3d9600001a774e6ac000069dd305500001a774b1a8000069dd1f2900001a773771c000069dcd08600001a7730d140000⟩) (.leaf ⟨1393,0,0x69dd8c3900001a776213800006a5d7f1500001a775ec34000069dd4f5f00001a775305c000069dd4ad700001a774f8cc0000⟩)) (.node 1409 (.leaf ⟨1401,0,0x69ddaaa600001a7769aec000069dd9d6500001a9766b5c00006a5d999700001a77665e8000069dd958f00001a97631580000⟩) (.leaf ⟨1409,0,0x69de17b600001a9781a9c000069de068a00001a977e59800006a5df57b00001a777d57800006a5de83a00001a776df9c0000⟩))) (.node 1433 (.node 1425 (.leaf ⟨1417,1,0x10c171ad50008100d0171a03800812550171a0340101008c171a0300081004e1719d980082000e1719d940082004217168940081000217168900081⟩) (.leaf ⟨1425,1,0x25d0171d7d40101018c171d7d000812550771d5380102008e671d5340082004e171d29c0084000e171d29800840150171ad5800812590171ad540101⟩)) (.node 1441 (.leaf ⟨1433,1,0x8e6720a380084000e172079c00882650171f2140101020c171f21000812610171e4f4018101cc171e4f000812590771e2580102010e671e2540082⟩) (.leaf ⟨1441,1,0x302172d824008102c2172d82000810282172d81800810242172d8140081020e6722714008201ce67219f40082010e67217580084018e6720cd40082⟩)))))
noncomputable def codeBlock12 : CodeTree :=
(.node 1513 (.node 1481 (.node 1465 (.node 1457 (.leaf ⟨1449,1,0x30e1730d28008202ce1730d240082028e1730d1c0082024e1730d18008203c2172e85800812682172e85401010382172e85000810342172d8280081⟩) (.leaf ⟨1457,1,0x27501730fc8010127101730fc40101050c1730fc0008104d01730fbc008126d01730fb8018104901730fb40101044c1730fb00081034e1730d2c0082⟩)) (.node 1473 (.leaf ⟨1465,1,0x28101731ce8010127d01731ce40101064c1731ce0008106101731cdc008127901731cd8018105d01731cd40101058c1731cd0008105501730fcc0081⟩) (.leaf ⟨1473,1,0x70c1732d10008128901731ff8018128501731ff4018106cc1731ff0008103d21731d5c008226921731d58010203921731d54008206901731cec0081⟩))) (.node 1497 (.node 1489 (.leaf ⟨1481,1,0x49077344b80102044e67344b40082040e573449c0082030e173422c008402ce17342280084024e173421c008429101732d18018128d01732d140181⟩) (.leaf ⟨1489,1,0x29501734754018107cc173475000810790173473c0081074a17347280081275077344cc0102271077344c80102050e67344c4008226d077344bc0182⟩)) (.node 1505 (.leaf ⟨1497,1,0x279077351dc018205d077351d80102058e67351d400822a10173476c01014c901734768018129d017347640101080c17347600081299017347580201⟩) (.leaf ⟨1505,1,0x2a5017354740281088c17354700101084a173544800812692173525c0104039217352580084281077351ec010227d077351e80102064e67351e40082⟩)))) (.node 1545 (.node 1529 (.node 1521 (.leaf ⟨1513,1,0x90c17357900081285287354f8018206d267354f400822b10173548c01814cd0173548802012ad01735484018108cc173548000812a9017354780381⟩) (.leaf ⟨1521,1,0x2c5017361ac01014d1017361a801812c1017361a40101098c17361a000812bd0173619802012b9017361940181094c173619000812b5017357940181⟩)) (.node 1537 (.leaf ⟨1529,1,0x74e5737c2c0082271077379cc0104050e67379c80084049077379bc0104044e67379b8008402ce173772c008828d287362180182071267362140082⟩) (.leaf ⟨1537,1,0xa4c1737ef000810a101737ecc008109ca1737eb800814c907737c6c018229d07737c680102080e6737c64008229507737c58018207ce6737c540082⟩))) (.node 1561 (.node 1553 (.leaf ⟨1545,1,0x392173875c008827d077386ec0104064e67386e8008405d077386dc0104058e67386d800844d501737f0801812cd01737f0401012c901737ef40181⟩) (.leaf ⟨1553,1,0xa8a1738bd8008106d267389f800844cd0773898c02022ad07738988018208ce673898400822a5077389780282088e67389740102084e573894c0082⟩)) (.node 1569 (.leaf ⟨1561,1,0x98e67396a400822b9077396980182094e673969400824d901738c2802812d501738c2401812d101738c1403010b0c1738c1001010ad01738bec0101⟩) (.leaf ⟨1569,1,0x4dd0173994802812dd0173994401812d90173993403010b8c173993001010b4a17398f800810712673971800844d1077396ac01822c1077396a80102⟩)))))
noncomputable def codeBlock13 : CodeTree :=
(.node 1641 (.node 1609 (.node 1593 (.node 1585 (.leaf ⟨1577,1,0x88e673be780104064e673bbec0088058e673bbdc008829d0773b16c0104080e673b168008407ce673b1580084050e673aecc0088044e673aebc0088⟩) (.leaf ⟨1585,1,0xc4217447ac00810c0217447a800810bc217447a400812c10773cbac0104098e673cba80084094e673cb9800842ad0773be8c018408ce673be880084⟩)) (.node 1601 (.leaf ⟨1593,1,0xe0217457dc00812e0217457d801810dc217457d401010d8217457d000810d4217447bc00810d0217447b800810cc217447b400810c8217447b00081⟩) (.leaf ⟨1601,1,0xcce1747cb800820c8e1747cb400820c0e1747cac00820bce1747ca800820e8217457ec00812e8217457e801012e4217457e401010e4217457e00081⟩))) (.node 1625 (.node 1617 (.leaf ⟨1609,1,0x2f901747f5801012f501747f5401010f4c1747f5000812f101747f4c01812ed01747f4801810f101747f4401010ecc1747f4000810d0e1747cbc0082⟩) (.leaf ⟨1617,1,0x30901748c6c018130501748c68018110501748c640101100c1748c60008130101748c5c01810fd01748c5801010f901748c5400812fd01747f5c0101⟩)) (.node 1633 (.leaf ⟨1625,1,0xe521748ce400822e121748cdc01820dd21748cd801020d921748cd4008231501748c7c010131101748c78010130d01748c740101108c1748c700081⟩) (.leaf ⟨1633,1,0x32501748f840181110c1748f80008132101748f7c028131d01748f78038131901748f74028110cc1748f7001012e921748cec01022e521748ce80102⟩)))) (.node 1673 (.node 1657 (.node 1649 (.leaf ⟨1641,1,0xc8e174b1b800840bce174b1ac008433501749c9c028133101749c98038132d01749c940281114c1749c90010132901748f8c01814e101748f880201⟩) (.leaf ⟨1649,1,0x118a174b6ac00812f90774b45c01022f50774b45801020f4e674b45400822ed0774b44c01820f10774b44801020ece674b44400820cce174b1bc0084⟩)) (.node 1665 (.leaf ⟨1657,1,0x3490174b6f401014e50174b6ec02813450174b6e802013410174b6e40181124c174b6e0008133d0174b6dc02813390174b6d802011210174b6d40101⟩) (.leaf ⟨1665,1,0x108e674c17400823050774c16c01821050774c1680102100e674c16400820fd0774c15c01020f90774c15800824ed0174b6fc01814e90174b6f80181⟩))) (.node 1689 (.node 1681 (.leaf ⟨1673,1,0x12cc174c3f00081128a174c3cc00812e52174c1ec01040e52174c1e800840dd2174c1dc01040d92174c1d800843110774c17c010230d0774c1780102⟩) (.leaf ⟨1681,1,0x35d0174c41401814f10174c40c04013590174c40803813550174c4040281134c174c40001013510174c3fc040134d0174c3f803011310174c3f40181⟩)) (.node 1697 (.leaf ⟨1689,1,0x4e12874c48c02023252874c48801821112674c484008231d2874c47c03823192874c478028210d2674c47401024f90174c41c02014f50174c4180201⟩) (.leaf ⟨1697,1,0x140c174d11000815050174c72c02815010174c72802813650174c72401814fd0174c71805013610174c714030113cc174c7100101138a174c6d80081⟩)))))
noncomputable def codeBlock14 : CodeTree :=
(.node 1769 (.node 1737 (.node 1721 (.node 1713 (.leaf ⟨1705,1,0x1152674d19401025090174d12c02813750174d12802013710174d1240181148c174d120008136d0174d11c02813690174d11802011450174d1140101⟩) (.leaf ⟨1713,1,0xf10774e94c01040ece674e94800840c8e174e6bc008850d0174d43808013790174d434050114cc174d43001813312874d19c038232d2874d1980282⟩)) (.node 1729 (.leaf ⟨1721,1,0x3450774ebec02023410774ebe80182124e674ebe400823390774ebdc02021210774ebd8010211ce674ebd400822f50774e95c01040f4e674e9580084⟩) (.leaf ⟨1729,1,0x5110174ee8802813850174ee8401813810174ee78028137d0174ee740181154c174ee700081150a174ee3c00814e90774ebfc01823490774ebf80102⟩))) (.node 1753 (.node 1745 (.leaf ⟨1737,1,0xd92174f6dc008830d0774f67c0104108e674f67800841050774f66c0104100e674f66800840f90774f65c008458d0174ee9c02015150174ee980181⟩) (.leaf ⟨1745,1,0x35d0774f91801823590774f90c03823550774f9080282134e674f904010234d0774f8fc03021310774f8f8018212ce674f8f400820e52174f6ec0088⟩)) (.node 1761 (.leaf ⟨1753,1,0x160c174fb90010115d0174fb6c0181158a174fb5c00813252874f98c01841112674f98800843192874f97c028410d2674f97801044f50774f91c0202⟩) (.leaf ⟨1761,1,0x1392574fbdc00825910174fbbc03015210174fbb8028151d0174fbac06015190174fba805013910174fba4030138d0174fb9805013890174fb940301⟩)))) (.node 1801 (.node 1785 (.node 1777 (.leaf ⟨1769,1,0x148e675062400823690775061c0202145077506180102140e675061400825012874fc2c02823652874fc2801823612874fc18030213d2674fc140102⟩) (.leaf ⟨1777,1,0x399017508b80501395017508b40301168c17508b00101164a175087c008132d2875069c02841152675069801043750775062c0202371077506280182⟩)) (.node 1793 (.leaf ⟨1785,1,0x3a5017515d802813a1017515d4018116cc17515d0008137928750938050214d267509340182529017508cc0601525017508c8050139d017508c40301⟩) (.leaf ⟨1793,1,0x100e6752b6c008837d077523780182154e67523740082341077520ec0184124e67520e80084121077520dc010411ce67520d800840ece6751e4c0088⟩))) (.node 1817 (.node 1809 (.leaf ⟨1801,1,0x391077530a80302389077530980302160e6753094010210d26752e7c010835507752e0c0284134e6752e08010413107752dfc018412ce6752df80084⟩) (.leaf ⟨1809,1,0x39507753db80302168e6753db4010211526753b9c010837107753b2c0184148e6753b28008414507753b1c0104140e6753b180084519077530ac0502⟩)) (.node 1825 (.leaf ⟨1817,1,0x1702175b7340081140e675701c008812ce67562fc008811ce67555dc00883a107754ad8018216ce6754ad4008252507753dcc050239d07753dc80302⟩) (.leaf ⟨1825,1,0x1982175c76401013a82175c75c01811902175c758010118c2175c75400811882175b74c00811842175b74800811782175b73c00811742175b7380081⟩)))))
noncomputable def codeBlock15 : CodeTree :=
(.node 1897 (.node 1865 (.node 1849 (.node 1841 (.leaf ⟨1833,1,0x3b50175eed801811a10175eed40101184e175ec4c0082180e175ec480082174e175ec3c0082170e175ec3800823b02175c76c01813ac2175c7680181⟩) (.leaf ⟨1841,1,0x3cd0175fbf801811b10175fbf401013c90175fbec01811a90175fbe801011a50175fbe400813c50175eeec01013c10175eee801013b90175eedc0181⟩)) (.node 1857 (.leaf ⟨1849,1,0x3d50175fef803011b90175fef401813ad2175fc6c01821992175fc6801021952175fc6400821912175fc5c010218d2175fc5800823d10175fbfc0181⟩) (.leaf ⟨1857,1,0x170e176213c00843e901760c1c04013e501760c1803011c501760c14018152d0175ff0c04013e10175ff0803813dd0175ff0402813d90175fefc0401⟩))) (.node 1881 (.node 1873 (.leaf ⟨1865,1,0x3ed0176267401813c1077623ec01023bd077623e801023b5077623dc01821a1077623d8010219ce67623d40082180e176214c008417ce17621480084⟩) (.leaf ⟨1873,1,0x1b1077630f801021ace67630f400821a9077630ec01021a5077630e800825390176268c01815350176268801815310176267c02813f1017626780201⟩)) (.node 1889 (.leaf ⟨1881,1,0x3fd0176339402813f90176338c04013f50176338803011cd0176338401811992176316c010419521763168008418d2176315c00843cd077630fc0182⟩) (.leaf ⟨1889,1,0x3e12876340c03823dd2876340802821bd2676340401023d5287633fc03021b9287633f801821b5267633f4008253d0176339c0401401017633980381⟩)))) (.node 1929 (.node 1913 (.node 1905 (.leaf ⟨1897,1,0x1d9017640940081549017636ac0601545017636a8050140d017636a403015410176369c07014090176369805014050176369403011d0a176365c0081⟩) (.leaf ⟨1905,1,0x3e52876411c03021c52876411801821c1267641140082419017640ac0281415017640a802011e5017640a401014110176409c02011dd017640980101⟩)) (.node 1921 (.leaf ⟨1913,1,0x1f101765df401013f107765b7c02023ed07765b7801821a1077658dc010419ce67658d8008454d017643bc0b01421017643b8080141d017643b40481⟩) (.leaf ⟨1921,1,0x1cd0776688801821c8e676688400821952176666c00881b1077665fc01041ace67665f800841a5077665ec008442901765dfc030142501765df80201⟩))) (.node 1945 (.node 1937 (.leaf ⟨1929,1,0x42d01766b2403013dd2876690c02841bd2676690801041b9287668fc01841b5267668f800844010776689c03823fd0776689802823f50776688c0302⟩) (.leaf ⟨1937,1,0x40d28766ba8030240928766b9c050240528766b9803021d526766b94010255901766b3c060155501766b38050155101766b2c070143101766b280501⟩)) (.node 1953 (.leaf ⟨1945,1,0x1dd0776759c01021d907767598008259501766e4c078156101766e48058155d01766e38068143501766e3403811f501766dfc018154528766bac0502⟩) (.leaf ⟨1953,1,0x43d0176783c05814390176783803811fd0176783401811c52876761c01841c1267676180084415077675ac02021e5077675a801021e0e67675a40082⟩)))))
noncomputable def codeBlock16 : CodeTree :=
(.node 2025 (.node 1993 (.node 1977 (.node 1969 (.leaf ⟨1961,1,0x56901767b580d0144901767b540701421287678bc080241d287678b804821e9267678b401825650176784c0701445017678480501441017678440301⟩) (.leaf ⟨1969,1,0x459017695980281455017695940181425077692fc02021f1077692f801021ece67692f400824510176855c030144d017685580201205017685540101⟩)) (.node 1985 (.leaf ⟨1977,1,0x1d90776aa9c00844052876a09c03041d52676a09801044310776a02c050242d0776a02803021b526769dfc00881cd07769d8c01841c8e6769d880084⟩) (.leaf ⟨1985,1,0x4450776ad4c05024410776ad4803024390776ad3c03821fd0776ad3801821f8e676ad3400821c12676ab1c00881e50776aaac01041e0e676aaa80084⟩))) (.node 2009 (.node 2001 (.leaf ⟨1993,1,0x200e676ba5400825710176afec0b8156d0176afe808814610176afd8068145d0176afd403812090176af9c008141d2876adbc04841e92676adb80184⟩) (.leaf ⟨2001,1,0x1fd0776e23c01841f8e676e23800841f10776c7fc01041ece676c7f800844690176bcf805814650176bcf4030144d0776ba5c02022050776ba580102⟩)) (.node 2017 (.leaf ⟨2009,1,0x21121776bec010220d21776be8008247101776b7c018121901776b78010146c217736ec0181210217736e801012050776ef5c0104200e676ef580084⟩) (.leaf ⟨2017,1,0x4810177a318030120d2177a0ec00842190777a07c01022150777a078008247d01777b9c030122901777b98018147901776e8c040147501776e880301⟩)))) (.node 2057 (.node 2041 (.node 2033 (.leaf ⟨2025,1,0x2252877b09800824910177b02c02012350177b02801015750177a62c070148d0177a62805014752877a38c03022212877a38801824850177a31c0401⟩) (.leaf ⟨2033,1,0x2212877d88c018421d2677d88800844810777d81c030222d0777d81801822150777d57c00844990177b33c08814950177b33805012292877b09c0182⟩)) (.node 2049 (.leaf ⟨2041,1,0x2350777e52c01022310777e52800825810177ddcc090157d0177ddc8068148d2877db2c05024892877db2803025790177dabc070149d0177dab80501⟩) (.leaf ⟨2049,1,0x2490177f4d801015850177eadc10014ad0177ead80a014952877e83c050223d2877e83802024a50177e7cc05814a10177e7c803812252877e59c0084⟩))) (.node 2073 (.node 2065 (.leaf ⟨2057,1,0x23d28781d3c020423926781d3800844a107781ccc038224107781cc8018223107781a2c00844b90178051c03014b50178051802014b10177f4dc0201⟩) (.leaf ⟨2065,1,0x4c501782c7c06014c101782c780381249077829dc0102245077829d800824ad28781fdc0a024a928781fd8050258901781f6c0a814bd01781f680681⟩)) (.node 2078 (.leaf ⟨2073,1,0x4c10778617c038225107786178018224507785edc00844b507783a1c020224d07783a180102⟩) (.leaf ⟨2078,1,0xa5417a4a5800810a1417a4a54010109d417a4a500081099417a3d380081095417a3d340101091417a3d30008108e217a3a980081081617a3a900082⟩)))))
noncomputable def codeBlock17 : CodeTree :=
(.node 2150 (.node 2118 (.node 2102 (.node 2094 (.leaf ⟨2086,1,0xcd417a81f401810c9417a81f0008109d6a7a7f5000820bd417a74d401010b9417a74d000810916a7a723000820ae217a6f9c0081081617a6f900084⟩) (.leaf ⟨2094,1,0xd16a7ac41000820c96a7ab6f0008209d6a7ab45000840b96a7aa9d000820916a7aa7300084081617aa49000880d5417a8f1401010d1417a8f100081⟩)) (.node 2110 (.leaf ⟨2102,1,0x159417bb9e40101155417bb9e00081141417baccc008113d417bacc80101139417bacc40101135417bacc00081122217baa2c00810f9617baa200082⟩) (.leaf ⟨2110,1,0xf9617bdf200084181417bca14018117d417bca100081179417bbcf80181175417bbcf40181171417bbcf00081105617bba50008215d417bb9e80101⟩))) (.node 2134 (.node 2126 (.leaf ⟨2118,1,0x1c1417be45802011bd417be45401811b9417be45000811b5417be43c00811b0a17be42800811356a7be1c000821256a7be1b00082195c17be19c0081⟩) (.leaf ⟨2126,1,0x1f4a17bf1480081105617bef5000841556a7beee000821456a7beed000821d1417be46c01011cd417be46801811c9417be46401011c5417be4600081⟩)) (.node 2142 (.leaf ⟨2134,1,0x1716a7bf1f00082211417bf18c018120d417bf1880201209417bf1840181205417bf1800081201417bf17803811fd417bf17402811f9417bf1700101⟩) (.leaf ⟨2142,1,0x239417bfea80181235417bfea40101231417bfea0008122d417bfe980201229417bfe940181225417bfe900081221417bf494018121d417bf4900081⟩)))) (.node 2182 (.node 2166 (.node 2158 (.leaf ⟨2150,1,0x281417c1bf4018127d417c1bf00081279417c1bcc0081274a17c1bb800811b96a7c1950008225dc17c192c00811256a7c16b0008417d6a7bff100082⟩) (.leaf ⟨2158,1,0x2c5417c291001012c1417c28ec01012bca17c28d800811f96a7c267001022a1c17c264c00811456a7c23d00084289417c1c080181285417c1c040101⟩)) (.node 2174 (.leaf ⟨2166,1,0x2f9417c364401812f5417c363403012f1417c363001012eca17c35f800812256a7c339000822d1417c292802812cd417c292401812c9417c29140301⟩) (.leaf ⟨2174,1,0x3c5417d297401013c1417d297000813a1417d1c5c010139d417d1c580101399417d1c540101395417d1c500081341617d19b000822fd417c36480281⟩))) (.node 2198 (.node 2190 (.leaf ⟨2182,1,0x44d417d53e0008143ca17d53ac00813856a7d51400082401417d2c8802013fd417d2c8401813f9417d2c800081361617d29e000823c9417d29780101⟩) (.leaf ⟨2190,1,0x351617d5ed000843b16a7d5e600082465417d53fc0181461417d53f8018145d417d53f40101459417d53ec0281455417d53e80201451417d53e40181⟩)) (.node 2206 (.leaf ⟨2198,1,0x3e96a7d617001024c5417d611c02014c1417d611802014bd417d611401814b9417d610c04014b5417d610803814b1417d610402814ad417d61000101⟩) (.leaf ⟨2206,1,0x50d417d6e2000814f9417d642c02814f5417d642802814f1417d642401814ed417d641805014e9417d641403014e5417d641001014e0a17d63d80081⟩)))))
noncomputable def codeBlock18 : CodeTree :=
(.node 2278 (.node 2246 (.node 2230 (.node 2222 (.leaf ⟨2214,1,0x56d417d8b700081568a17d8b3c0081531417d7138080152d417d71340501529417d713001814096a7d6e900102515417d6e280201511417d6e240181⟩) (.leaf ⟨2222,1,0x5d4a17d985c008149d6a7d95f00082585417d8b9c0201581417d8b98018157d417d8b880281579417d8b840181575417d8b780281571417d8b740181⟩)) (.node 2238 (.leaf ⟨2230,1,0x5f5417d98b802815f1417d98ac06015ed417d98a805015e9417d98a403015e5417d989805015e1417d989403015dd417d989001015d9417d986c0181⟩) (.leaf ⟨2238,1,0x641417da5c4030163d417da5b80501639417da5b40301635417da5b00101630a17da57c00814fd6a7da31000825fdc17d98dc00815f9417d98bc0301⟩))) (.node 2262 (.node 2254 (.leaf ⟨2246,1,0x7a5417ec37c02817a1417ec378020179d417ec374018165d417db2d80281659417db2d40181655417db2d00081649417da5cc0601645417da5c80501⟩) (.leaf ⟨2254,1,0x819417ed3ac0601815417ed3a80501811417ed3a403017e5417ed09c04017e1417ed09803817dd417ed09402817ad417ec38c01817a9417ec3880181⟩)) (.node 2270 (.leaf ⟨2262,1,0x8cd417f0b3806818c9417f0b3403818c5417f0afc01818ad417f083c06018a9417f083805018a5417f082c07018a1417f0828050189d417f08240301⟩) (.leaf ⟨2270,1,0x939417f3294018191d417f18580d01919417f18540701909417f154c0701905417f15480501901417f154403018d5417f0b4c07818d1417f0b480581⟩)))) (.node 2308 (.node 2292 (.node 2286 (.leaf ⟨2278,1,0x9ad417f59f805819a9417f59f40301999417f4cec0b81995417f4ce80881991417f4cd8068198d417f4cd40381989417f4c9c008193d417f32980281⟩) (.leaf ⟨2286,1,0xaa54180bc6c0a81aa14180bc680681a5541807acc0901a5141807ac80681a45418077bc0701a41418077b80501⟩)) (.node 2300 (.leaf ⟨2292,2,0x8422585ea92500430290c5417a7f5801830a030505e9fd50060c260b5417a723801830942c505e9c8d0060c230aa217a6f98010308422585e9be50041821088217a3a940103⟩) (.leaf ⟨2300,2,0x8422585eb66500460350ed417ac41401830cc3a505eadbd0080c280c16a7ab45401860bc38505eaa750060c250b16a7aa73401860ac36885ea9270040c230aa2b7aa4980106⟩))) (.node 2324 (.node 2316 (.leaf ⟨2308,2,0x10047085eea8a0040c3f118217baa2401030ac368adec3a700430230aa2b7b0e9801180a0305a9eba5500630250b16a7adc34018c0ac368adeb66700418230aa2b7ad998010c⟩) (.leaf ⟨2316,2,0x12c67505ef86e00a0c4a199417be1b4018312064885ef7cb0040c3f119617bdf24010611462885ef7c70040c3c001617bdf14008610c5a085eee960060c42164217bba540183⟩)) (.node 2332 (.leaf ⟨2324,2,0x15878505efbb90060c541dd417beedc020314c76505efbb600a0c521d5417beed401831406b505ef8730060c4f1a9417be1c8020313869505ef8710060c4c1a1417be1bc0203⟩) (.leaf ⟨2332,2,0x18491505effc600c0c60241417bff14020317886505efc7e00c0c5d215417bf1f4020316c7c885efbd70060c42165617bef5401861607a505efbbb0060c571e5417beee80203⟩)))))
noncomputable def codeBlock19 : CodeTree :=
(.node 2404 (.node 2372 (.node 2356 (.node 2348 (.leaf ⟨2340,2,0x1cc9b505f065a00a0c72269417c196401831c099505f065600e0c6f261417c19540203138695a9f05b1006184a1996a7c16b401860fc46585f0509004303c001617c1414008c⟩) (.leaf ⟨2348,2,0x20cac505f09a200e0c822ad417c26840203200aa505f099e0180c7f2a5417c2674038310859585f091500630561e16a7c23e40186148755a9f08f50061874271417c196c0283⟩)) (.node 2364 (.leaf ⟨2356,2,0x180905a9f0d05008188f2e5417c33ac0283238b8505f0cea00a0c8d2dd417c33a4018322cb6505f0ce600e0c8a2d5417c33940203174855a9f09bd00818842b5417c268c0383⟩) (.leaf ⟨2364,2,0x348df085f466e0040cd1378217d19b40103228b55a9f1a25008187f2a56a7c5b740386148755a9f1635006306f2616a7c4e540206128665a9f12ed006303c001617c49140098⟩))) (.node 2388 (.node 2380 (.leaf ⟨2372,2,0x3910b505f545300c0ce3429417d5148028338909505f54510060cd1379617d4eb4010633403585f53a900218da3e0217d29e80203364f7085f4a790060cd3380217d19bc0103⟩) (.leaf ⟨2380,2,0x3c920505f579e0080cf147d417d5e7401833bd1e505f579b00c0cee475417d5e6802833b51c505f57990060ce8439417d515c020339d0d505f54560080ce6431417d51540183⟩)) (.node 2396 (.leaf ⟨2388,2,0x40136505f586200e0cff4d5417d618402033f534505f585f0180cfc4cd417d617806033ed32505f585d00e0cd93dd617d5ee40186354f4585f57b500618f3485417d5e7c0203⟩) (.leaf ⟨2396,2,0x45155505f62390080d1154d417d88d8030344152505f62350060ce24256a7d8644018633403585f60e90023104521417d6e98060340d47505f5ba500e0d014dd417d618c0383⟩)))) (.node 2436 (.node 2420 (.node 2412 (.leaf ⟨2404,2,0x49808285f65730020cd53d1617d93d4018c3b51c5a9f64d900618e90156a7d9354008646559505f623f00c0d18561417d88f8028345957505f623b0120d15559417d88e80383⟩) (.leaf ⟨2412,2,0x4c570505f65870100d305bd417d961803834b96e505f658301e0d2d5b5417d960806034b16c505f658100e0d2a5ad417d95fc07034a56a505f657e0120d285a5417d95f40203⟩)) (.node 2428 (.leaf ⟨2420,2,0x50986505f68c70120d41615417da318030350184505f68c50060d3e60d417d992c05034f582505f664a0100d3b605417d991808034e980505f66450100cfb4c96a7d96740386⟩) (.leaf ⟨2428,2,0x5719d505f701d0080d105496a7dbdd4018653194505f698e0340d4b64d417da634068340d475a9f68e500e1946625417da32c048351588505f68ca00e0d4461d417da3240203⟩))) (.node 2452 (.node 2444 (.leaf ⟨2436,2,0x5f1a8505f736b02c0d7b69d417dcda808035e5a6505f73660200d78695417dcd9404035d40a285f73570020d285a56a7dcaf402063a4055a9f7215002315d679417dc0780403⟩) (.leaf ⟨2444,2,0x65db3505f79f60100d966c9417de7d40203649b1505f76b302c0d916c1417ddac8080363daf505f76ae0200d8e6b9417ddab404036300b285f769f0020d406116a7dd8140186⟩)) (.node 2460 (.leaf ⟨2452,2,0x73def505fb37e00a0dce7b9417ecdf40183729e6505fb03b0080dc9795417ec0e80203721e4505fb03700c0dc778d417ec0d80283719e2505fb0350060db7031617ebe340086⟩) (.leaf ⟨2460,2,0x72c0f5a9fc0b900219e9859417ef87c04837a215505fbe1e00e0ddb7fd417ed10c0783769fe505fb4420180dd97f5417ed10403836fdd3585fb39900619d07c1417ecdfc0303⟩)))))
noncomputable def codeBlock20 : CodeTree :=
(.node 2530 (.node 2500 (.node 2484 (.node 2476 (.leaf ⟨2468,2,0x80014285fc2170020dd67e96a7f05f402067e622505fc16701e0df8885417f059806037da20505fc16301c0df587d417f058804837d21e505fc1610080dbc035617f0354008c⟩) (.leaf ⟨2476,2,0x8323a505fc4ab0120e0b8e5417f12a8030382a38505fc4a90060e068c1417f08ac0b038162f505fc22a0200e038b9417f089c0c0380a2d505fc2260200e018b1417f08940403⟩)) (.node 2492 (.leaf ⟨2484,2,0x8a253505fcf4a0200e19935417f2ffc05038624c505fcbfe00c0e1792d417f2ff4018384a45505fc56f04c0e11911417f15b80c8384243505fc56d0180ddc8356a7f13140206⟩) (.leaf ⟨2492,2,0x92267505fd5d50060e4297d417f4a4c0c039065e505fd2920200e3f975417f4a3c09038fa5c505fd28e0140e3d96d417f4a34020381c155a9fd1e50021a29951417f3d2c0c03⟩))) (.node 2514 (.node 2508 (.leaf ⟨2500,2,0xa6aa550602e730240e99a914180b9c80503a129350601e0b0300e83a49418078280803a028d50601d4701c0e7fa3141807518048392a69505fd5d70140e499a1417f57580303⟩) (.leaf ⟨2508,2,0xabeb450603f9f0260eaeacd4180fe780503a8ab1506035c70140ea1ac14180d7180303a7aab50602f370680e9daa94180bcd80f03⟩)) (.node 2522 (.leaf ⟨2514,3,0xf444005617c1418010e10c5a1ec217bef5802071004718c217bdf2801870f444004217bdf1801070a4310e56a7ae958020e0982d0dd6a7adc38020e0a4310e5417ab45802070982d0dd417aa7380207⟩) (.leaf ⟨2522,3,0x14c7628d417c23d803071406b259417c16cc028713c6a255417c16c8028713068251417c16bc030712c6724d417c16b803071206424a217c142c01871004718d617c1428018e1146200a217c141c0107⟩)))) (.node 2562 (.node 2546 (.node 2538 (.leaf ⟨2530,3,0xf444005617c4918011c184912e9417c34180387178862b9417c26f8038716c7c29e217c245c020710c5a1ed617c2458020e1607a299417c23ec028715c79295417c23e8028715077291417c23dc0307⟩) (.leaf ⟨2538,3,0x1d09c311417c4e6c03871cc9b30d417c4e6803071c099309417c4e58040713c6a2556a7c4bc8028e12c6724d6a7c4bb8030e1206424a2b7c492c018e1004718d617c4928019c1146200a2b7c491c010e⟩)) (.node 2554 (.leaf ⟨2546,3,0x22cb6329417c68980407210ad325417c5b8c050720cac321417c5b880407200aa31d417c5b78070716c7c29e2b7c595c020e10c5a1ed617c5958021c15c792956a7c58e8028e14c7628d6a7c58d8030e⟩) (.leaf ⟨2554,3,0x33cdd418217d4eac0187338dc010217d4ea8010714c7628d6a7c8dd8031c12c6724d6a7c80b8031c1146200a2b7c7e1c011c0f444005617c7e18013823cb9331417c68ac0387238b832d417c68a80307⟩))) (.node 2578 (.node 2570 (.leaf ⟨2562,3,0x348df41d617d83b8018e338dc011617d83a8010e36cf9494217d5eec0287368f8490217d5ee8028735cf648c217d5edc0307358f5488217d5ed8030734ce0420217d4ebc0187348df41c217d4eb80187⟩) (.leaf ⟨2570,3,0x3bd1e591417d936c04073b91d58d417d936803073ad1b589417d935c03073a91a01d417d935801873a10e545417d865c030739d0d541417d865802873910b53d417d864c040738d0a539417d86480307⟩)) (.node 2586 (.leaf ⟨2578,3,0x405375d1417d968c0507401365cd417d968804073f5345c9417d967c08873f1335c5417d96780707368f8491617d93e8028e358f5489617d93d8030e3cd21599417d937c03073c920595417d93780287⟩) (.leaf ⟨2586,3,0x45957671417dbdec06074555666d417dbde8040744954669417dbddc058744553665417dbdd8038738d0a5396a7dbb48030e338dc011617db8a8011c4154962d417da39c088741148629417da3980707⟩)))))
noncomputable def codeBlock21 : CodeTree :=
(.node 2658 (.node 2626 (.node 2610 (.node 2602 (.leaf ⟨2594,3,0x3f1335c56a7dcb78070e4b96e68d417dcb0c0a074b56d689417dcb0807074a96b685417dcafc08874a56a681417dcaf80507358f5489617dc8d8031c3b91d58d6a7dc868030e3a91a01d6a7dc858018e⟩) (.leaf ⟨2602,3,0x4a56a6816a7dfff8050e3a91a01d6a7dfd58019c445536656a7df2d8038e411486296a7dd898070e519896b1417dd82c0607515886ad417dd8280407509866a9417dd81c0587505856a5417dd8180387⟩)) (.node 2618 (.leaf ⟨2610,3,0x6e1c2039617ef338010e705d57cc217ece6c0407701d47c8217ece6803076edc5784217ebe4c01876e9c4780217ebe4801876e5c377c217ebe3c01876e1c2038217ebe380107505856a56a7e0d18038e⟩) (.leaf ⟨2618,3,0x701d47c9617f0368030e6f5d1041617f0358018e741f0871417f02fc040773def86d417f02f80307735ed869417f02ec0307731ec049417f02e80187721e4851417ef5dc040771de384d417ef5d80307⟩))) (.node 2642 (.node 2634 (.leaf ⟨2626,3,0x6f5d1041617f3858019c731ec0496a7f37e8018e77a0f8f1417f131c08877760e8ed417f1318050776dff899417f060c0a07769fe895417f06080707761fc891417f05fc088775dfb88d417f05f80507⟩) (.leaf ⟨2634,3,0x82e39961417f47a803878263795d417f479c03878223605d417f4798018780e2e959417f3d9c0f0780a2d955417f3d98090775dfb88d6a7f3af8050e7da20945417f3a8c08877d61f941417f3a880507⟩)) (.node 2650 (.leaf ⟨2642,3,0x8fa5c9b9417f7f3805878223605d6a7f7c98018e8664d9b5417f64fc06078624c9b1417f64f8038784a45985417f4abc178784644981417f4ab80e077760e8ed6a7f4818050e8323a965417f47ac0587⟩) (.leaf ⟨2650,3,0x9e682a3d4180758c08879e281a394180758805079ca76065618072e8018e9d67da2d4180727c03079d27c06941807278018792a699c5417f8c5c0607926689c1417f8c5803878fe5d9bd417f7f3c0a87⟩)))) (.node 2689 (.node 2673 (.node 2665 (.leaf ⟨2658,3,0xa82adac94180fbdc0387a7eac07d4180fbd80187a2a9ca9d4180ba3c0f87a269ba994180ba3807879ea870716a80b798020ea1a97a8d4180b72c0387a16960754180b7280187⟩) (.leaf ⟨2665,4,0x34ce04214d085f60ef0083ccf37506018217d83ac018f15077290c55a9f237700e784c1a0943016a7c80bc039e1607a298c6505f163b00c3c541dca4315417c58dc038f1406b258c1505f12f300c3c4c1a094301417c4bbc038f⟩)) (.node 2681 (.leaf ⟨2673,4,0x3f5345c9a4505f72df0263cd73d92359d617dc8dc039e3bd1e5919f505f721b0123ceb46d62025417dc85c030f3910b53d98505f6ed30123ccf37506019617db8ac019e36cf949568085f64fb00c3cd73d92359c217d93dc038f⟩) (.leaf ⟨2681,4,0x705d57ce1d085fc0db0123dbe749f104c217f035c030f6e5c377c11085fbccf0063d42619aa6d9417e0d1c060f4a96b685b5505f7fff0243ceb46d620256a7dfd5c031e44954669b4505f7cb70183d055258b6b5417dd89c098f⟩))) (.node 2704 (.node 2696 (.leaf ⟨2689,4,0x27ba22980794180b79c050f9ce779f81b08601cbb00c3e098de57061417f7c9c038f77a0f8f25a505fd2070243dd87f224949417f3afc090f6f9d27c413585fce1700c79cd7b61a059417f37ec030f⟩) (.leaf ⟨2696,1,0x198082e75401010158082e75000810104082da38008100c4082da3401010084082da3000810044082d79800813584082d79401010004082d7900081⟩)) (.node 2712 (.leaf ⟨2704,1,0x36840830f38018136440830f34018102840830f30008102440830c9c008136040830c98010135c40830c94010102040830c90008101d8082e7580081⟩) (.leaf ⟨2712,1,0x4180832c10008103d80831ef4018103980831ef0008137180831c58018136d80831c54018103580831c500081030408311d4010102c408311d00081⟩)))))
noncomputable def codeBlock22 : CodeTree :=
(.node 2784 (.node 2752 (.node 2736 (.node 2728 (.leaf ⟨2720,1,0x3898083515401810558083515000816d040834438020138040834434018104c40834430008137840834198010137440834194010104580832c140101⟩) (.leaf ⟨2728,1,0x39c4083769c010139840837698010139440837694010139180836114018105d80836110008138d808353f40201059808353f000816d5808351580201⟩)) (.node 2744 (.leaf ⟨2736,1,0x644084472c00813b44084472801013b04084472401010604084472000813ac4083ab9c01013a84083ab9801016d84083793802013a0408379340181⟩) (.leaf ⟨2744,1,0x85008457500081081808456e8010107d808456e40101079808456e00081074408449cc0081070408449c8010106c408449c40101068408449c00081⟩))) (.node 2768 (.node 2760 (.leaf ⟨2752,1,0x3c040847c140081099808467140181095808467100081091008459f8018108d008459f40181089008459f000813bd0084575801813b9008457540181⟩) (.leaf ⟨2760,1,0xa440847eb000810a040847e9c00813cc40847c2c01016e440847c2801813c840847c24010109c40847c2000813c440847c1c01016e040847c180101⟩)) (.node 2776 (.leaf ⟨2768,1,0xac4084812800813e440847ecc01813e040847ec802013dc40847ec401810a840847ec000813d840847ebc02013d440847eb802813d040847eb40181⟩) (.leaf ⟨2776,1,0xcc4084816c01010c84084816801810c44084816401010c04084816000810bc4084815802010b84084815401810b44084815000810b04084813c0081⟩)))) (.node 2816 (.node 2800 (.node 2792 (.leaf ⟨2784,1,0x40500848c5c01816e900848c58020140100848c5401810d900848c5000813fd80848bec01813f980848be802013f580848be401810d580848be00081⟩) (.leaf ⟨2792,1,0x40d00848ef8030140900848ef402010fd00848ef000810f980848e8c01810f580848e8802010f180848e8401810ed80848e8000810dde0848e480081⟩)) (.node 2808 (.leaf ⟨2800,1,0x12180849c10008111d80849ba8018111980849ba4010111580849ba0008110500849194018110100849190008103142849114010202d428491100082⟩) (.leaf ⟨2808,1,0x4204084b3b401816f84084b12c01816f44084b128018141c4084b124010103d8a849e3401820398a849e30008241580849c18030141180849c140201⟩))) (.node 2832 (.node 2824 (.leaf ⟨2816,1,0x42c4084b65803814284084b654020112c4084b65000811284084b62c00817084084b3cc02817044084b3c802814244084b3c401816fc4084b3b80301⟩) (.leaf ⟨2824,1,0x4418084c0e401811444084b90801811404084b90401011344084b8cc00811304084b8b800814384084b66c02814344084b66802814304084b6640181⟩)) (.node 2840 (.leaf ⟨2832,1,0x4558084c38803814518084c384020114de084c34c00817210084c15c020171d0084c15802014450084c15401817198084c0ec02817158084c0e80281⟩) (.leaf ⟨2840,1,0x4698084d0a401811698084c62802811658084c6240181159a084c5ec0101155e084c5d800817250084c3f8038145d0084c3f402014598084c38c0381⟩)))))
noncomputable def codeBlock23 : CodeTree :=
(.node 2912 (.node 2880 (.node 2864 (.node 2856 (.leaf ⟨2848,1,0x47c4084e8b401811818084d348028117d8084d3440181171e084d2f800817298084d11803814758084d11402014718084d0ac028146d8084d0a80281⟩) (.leaf ⟨2856,1,0x7698084f88c05017658084f88804019398084f5ec03017558084f5e802817444084eb5804014804084eb54020192c4084e8bc038173c4084e8b80301⟩)) (.node 2872 (.leaf ⟨2864,1,0x4984085b6bc01014944085b6b801014904085b6b401011844085b6b0008193c40851dbc038178040851db80301775808505ac0381771808505a80301⟩) (.leaf ⟨2872,1,0x1a50085c6e000811a18085c678010119d8085c67401011998085c67000811944085b95c01011904085b958010118c4085b95401011884085b9500081⟩))) (.node 2896 (.node 2888 (.leaf ⟨2880,1,0x78c4085ebac01817884085eba801014a44085eba400811b10085c98802011ad0085c98401811a90085c98000814a10085c6e8020149d0085c6e40181⟩) (.leaf ⟨2888,1,0x4b84085ee5401814b44085ee4c03014b04085ee4802814ac4085ee4401811b44085ee4000817944085ebbc01817904085ebb801814a84085ebb40101⟩)) (.node 2904 (.leaf ⟨2896,1,0x1cc4085f0f401011c84085f0ec02811c44085f0e802011c04085f0e401811bc4085f0e000811b84085f0ac00814c04085ee5c02014bc4085ee580201⟩) (.leaf ⟨2904,1,0x7990085fbd803014dd0085fbd401811dd0085fbd000814d98085fb7c02014d58085fb7802014d18085fb7401811d44085f0fc01811d04085f0f80181⟩)))) (.node 2944 (.node 2928 (.node 2920 (.leaf ⟨2912,1,0x1fd0085fe7001011f98085fe1c02011f58085fe1802011f18085fe1401817a50085fbec02817a10085fbe802814e10085fbe4018179d0085fbdc0301⟩) (.leaf ⟨2920,1,0xc5428600a401020c1428600a000824f90085fe8c03814f50085fe8803814f10085fe8402014ed0085fe7c06014e90085fe7806014e50085fe740381⟩)) (.node 2936 (.leaf ⟨2928,1,0x2190086012c028121500860128028121100860124018120d008601180501209008601140301205008601100101201008600d800810c9428600a80182⟩) (.leaf ⟨2936,1,0x50c408625d401817bc4086235c03017b8408623580281948408620bc02017ac408620b801810f58a860dc802020f18a860dc401820ed8a860dc00082⟩))) (.node 2960 (.node 2952 (.leaf ⟨2944,1,0x25040862898018124440862878028124040862874018123c4086287000812384086283c0081524408625fc0301520408625f80281510408625d80301⟩) (.leaf ⟨2952,1,0x951008630ec03017dd008630e8028194d008630dc03817d9008630d80301531008630d401817d58086307c03017d18086307802812544086289c0201⟩)) (.node 2968 (.leaf ⟨2960,1,0x7ed0086338c05017e90086338804017e50086337c08817e10086337807015590086337403815558086331c0401551808633180381535e08632cc0081⟩) (.leaf ⟨2968,1,0x5690086362c050156500863628040156100863618080155d008636140401285008635dc0081281808635bc030127d808635b8028125de086355c0081⟩)))))
noncomputable def codeBlock24 : CodeTree :=
(.node 3040 (.node 3008 (.node 2992 (.node 2984 (.leaf ⟨2976,1,0x155ea864518008228de086427c008114542863848018214142863844010213d4286383401821394286383000821354286380c0082131428637f80082⟩) (.leaf ⟨2984,1,0x5a5e0866a5c008159840865d78040159440865d74020180440865adc058180040865ad8038159040865ad401811698a86456802821658a8645640182⟩)) (.node 3000 (.leaf ⟨2992,1,0x86040875b4c018185c40875b48018185840875b3c018185440875b3801015d840875b34008197040868fdc060184440868fd803815bde086777c0081⟩) (.leaf ⟨3000,1,0x2bc4087607c02812b84087607802012b44087607401815ec40875dec02015e840875de802015e440875ddc03015e040875dd802815dc40875dd40181⟩))) (.node 3024 (.node 3016 (.leaf ⟨3008,1,0x60900876e0c078160500876e08060160100876e04038186900876b6c040186500876b6803015fd00876b6401812c44087608c01812c0408760880181⟩) (.leaf ⟨3016,1,0x9850087a05c03018890087a05801816190087a05400812dd008770ac06012d9008770a805012d5008770a403011d14287703801821cd428770340102⟩)) (.node 3032 (.leaf ⟨3024,1,0x6350087a55c008189d0087a30c0a018990087a30807018950087a2fc08818910087a2f805016310087a2f402019890087a06c048188d0087a0680301⟩) (.leaf ⟨3032,1,0x24d4287a7c802822494287a7c401822394287a77c00826490087a5ac0b016450087a5a808016410087a59c0c0163d0087a59808016390087a5940401⟩)))) (.node 3072 (.node 3056 (.node 3048 (.leaf ⟨3040,1,0x6684087ccf401813050087a84c07813010087a84805812fd0087a83806812f90087a83403812f50087a7fc01812554287a7dc02022514287a7d80182⟩) (.leaf ⟨3048,1,0x9a100890fec030190500890fe801818e4408801fc06018e0408801f803813204087cf98028131c4087cf9401816704087ccfc050166c4087ccf80301⟩)) (.node 3064 (.leaf ⟨3056,1,0x6c44089741c05016c040897418030134d008917cc0901349008917c806816ad0089152c0c016a900891528080190d0089128c0881909008912880501⟩) (.leaf ⟨3064,2,0x3442602126e40040cda0e840848e780503364391021239d0100c0a0e040848e700183024fc102122f700a0cd83ec40848bd8038335cfa102122f500a0c080d040848bd00103⟩))) (.node 3088 (.node 3080 (.leaf ⟨3072,2,0x38112102130dd0140c131504084c370018337dc4102130370100cde70c4084c0d804033750f1021303500a0c121484084c0d0010337044602126e600e0cdb10d80849b940303⟩) (.leaf ⟨3080,2,0x38c5e602134cd0140c161758084d33001836d519602134260160ce24618084d09403830545b602134240040ce11604084c614048305057102131840060db444c4084c3780803⟩)) (.node 3096 (.leaf ⟨3088,2,0x3dc7910217f810100c2a1e04085fe0001833cd3310217edb0100db94c84085fb6804033c93110217ed900a0c271d84085fb6001036dddb602141660180ce948d808505940383⟩) (.leaf ⟨3096,2,0x6e940402182e60200d004fd00860b9405030d88a402182e40060cfe22580860b2804033f488602182c900c0c3521d80860b2001033e47b10217f830160cf81e84085fe080583⟩)))))
noncomputable def codeBlock25 : CodeTree :=
(.node 3168 (.node 3136 (.node 3120 (.node 3112 (.leaf ⟨3104,2,0x6f5f210218c1a0120d0752c4086306402836f1f110218c170100dbb7c04086305802834194a10218c150040d0323500860e380b034088c4021838d01c0c3f22d00860e300203⟩) (.leaf ⟨3112,2,0x7095310218cc30280dc15484086330808834255110218cc10140dc0540408632fc0a036fd4f10218cbe01e0d08538408632f403831249610218cbc0040dbe7cc4086306c0583⟩)) (.node 3128 (.leaf ⟨3120,2,0x4415e6021900900e0d0e278408635ac08834349d10218d6a01e0d0c270408635a4048342c9b10218d660220d0a26840863594050312c9910218d640060c4a2604086356c0203⟩) (.leaf ⟨3128,2,0x458a9602190b30260d152a1808642c80883450a7602190b10140dc87f50086409c0a8371dfc402190260240d11585008640940503719606021900b01c0dc557d808640280603⟩))) (.node 3152 (.node 3144 (.leaf ⟨3136,2,0x9320a10219a030340dd082440866808098373a581021995b0180dcd8144086656804833845850a19155012181415d42864550018672563402190ce0420d17589008643340883⟩) (.leaf ⟨3144,2,0x7697360219df30400dd95c9808677c80c0375e5b40219d6702e0dd684100867598090393a0f60219d4b0240dd583980867528068374d6d10219aab03a0dd25b040866aa80b03⟩)) (.node 3160 (.leaf ⟨3152,2,0x7aa1e1021e7fa00a0d4161440879fe401034c0b41021db670180d2f2cc40876d9805834b8b21021db650100de55f840876afc04837917d1021dabe0100d2a5f040876af40283⟩) (.leaf ⟨3160,2,0x7bd8b1021e8a702a0dee6284087a29808837b5891021e8a302c0dec6204087a2880783509871021e8a100e0e5288440879ffc06037ae201021e7fe0120e5187c40879fec0483⟩)))) (.node 3200 (.node 3184 (.node 3176 (.leaf ⟨3168,2,0x94e294021ec070300df68a10087b0180803531964021ec0500e0d492f04087a53c0903520bb1021e94e01e0d472e84087a52c0b83518b91021e94a0220d452e04087a5240503⟩) (.leaf ⟨3176,2,0x81a354021f9460200d583190087b558150355cc54021ed5502c0d0d2754287b4e807864309c50a1ed3901219f96650087b2bc1b837e1984021ecae04e0d5665d0087b2b40983⟩)) (.node 3192 (.leaf ⟨3184,2,0x875a91022448702c0e1c6a040891218078398240102243df0120e1b8fc40890f7802835a4c97821fa670040e5a8dd0087e7bc210382e364021f9ee0540e599990087e51c0c83⟩) (.leaf ⟨3192,2,0x8c1af402256770a40e2f6b9008959d8180399648402255cf0620e2e91d008957380c8399269402255270200e2b919008954980383610d11022452f02e0d83340408914b80883⟩))) (.node 3216 (.node 3208 (.leaf ⟨3200,3,0x545b2a980864fd001876d113298408642b80d0738112294408642b4080704c54290408642b0028737dc45744086401c0887379c35704086401807073750f56c40864014040704852288408640100187⟩) (.leaf ⟨3208,3,0x3a5235d1808684d405876d9d85c4408677b811073a1225c0408677b4090739e4d8344086751c0a07399d4830408675180787395215b84086751404076d5192b180864fd80807389182ad80864fd40507⟩)) (.node 3224 (.leaf ⟨3216,3,0x4796767c4087e4940187709533104087b24c11077055230c4087b2480d87425513084087b24408076f9f36544087afac0a076f5f26504087afa8078741d4b64c4087afa404076dddb5d5808684d80a07⟩) (.leaf ⟨3224,3,0x7420968c4087e748118792e086884087e73c150773e076844087e7380d0747d686804087e734058773a588d04087e4ac0b87736058cc4087e4a80807732578c84087e49c078772e048c44087e4980407⟩)))))
noncomputable def codeBlock26 : CodeTree :=
(.node 3286 (.node 3254 (.node 3243 (.node 3240 (.leaf ⟨3232,3,0x7fe2c6b0408956c80d07956639144089542c08077fa2a91040895428040774d6d3344087e9ec1a077496c3304087e9e813877456b32c4087e9d812874816a3284087e9d409879320a6904087e74c1907⟩) (.leaf ⟨3240,3,0x80d9e3544089596c1c878099d35040895968128795a2d6b4408956cc1607⟩)) (.node 3251 (.leaf ⟨3243,4,0x77a128ea49102266360163ceb9425f8f84088295c108f3a9e18523d10220a5602c3db67617133c4087f6f8168f3a1225c0ce1021fdbd0303ce79360d69c4087f45c0f0f399d4831a61021fd1602a3ce54856e6944087f454058f⟩) (.leaf ⟨3251,4,0x24f97a3c6cc40899b7c208f782138edb2102266de04a3ddf97667928408998dc0b0f⟩))) (.node 3270 (.node 3262 (.leaf ⟨3254,1,0x1d208b84540101019208b84500081015c08b77380081011c08b7734010100dc08b77300081008608b74980081004608b74940101000608b74900081⟩) (.leaf ⟨3262,1,0x3dc08bac380181039c08bac340181035c08bac300081030608ba99c008102c608ba9980101028608ba9940101024608ba9900081021208b84580081⟩)) (.node 3278 (.leaf ⟨3270,1,0x5d208bc9100081059c08bbbf40181055c08bbbf00081051208bb958018104d208bb9540181049208bb9500081045c08baed40101041c08baed00081⟩) (.leaf ⟨3278,1,0xc9c08ce6c801010c5c08ce6c401010c1c08ce6c000810bc608ce42c00810b8608ce42801010b4608ce42401010b0608ce4200081061208bc9140101⟩)))) (.node 3318 (.node 3302 (.node 3294 (.leaf ⟨3286,1,0xe9c08cf6f000810e5208cf45801810e1208cf45401810dd208cf45000810d9208cf3e801010d5208cf3e401010d1208cf3e000810cdc08ce6cc0081⟩) (.leaf ⟨3294,1,0x108608d19200081104608d191c0101100608d191801010fc608d191400810f9208d041401810f5208d041000810f1c08cf6f801810edc08cf6f40181⟩)) (.node 3310 (.leaf ⟨3302,1,0x139c08d1bcc0181135c08d1bc80201131c08d1bc4018112dc08d1bc0008111a208d1b9c0081114608d192c0101110608d1928018110c608d19240101⟩) (.leaf ⟨3310,1,0x45cd8d20f40102041cd8d20f0008215dc08d1e6c0101159c08d1e680181155c08d1e640101151c08d1e600081141808d1e3c008113e208d1e280081⟩))) (.node 3334 (.node 3326 (.leaf ⟨3318,1,0x16d208d28ec0181169208d28e80201165208d28e40181161208d28e000815cd208d28dc02815c9208d28d803815c5208d28d402815c1208d28d00101⟩) (.leaf ⟨3326,1,0x18dc08d2b880201189c08d2b840181185c08d2b800081182208d2b48008117d208d295c0181179208d29580201175208d29540181171208d29500081⟩)) (.node 3342 (.leaf ⟨3334,1,0x5e1208d389403015dd208d389001011adc08d2e9401811a9c08d2e90008119dc08d2bf80301199c08d2bf40201195c08d2bf00081191c08d2b8c0181⟩) (.leaf ⟨3342,1,0x1d0608d4e2401011c5208d391803011c1208d391402011bd208d391000811b9208d38a801811b5208d38a401011b1208d38a000815e5208d38980381⟩)))))
noncomputable def codeBlock27 : CodeTree :=
(.node 3414 (.node 3382 (.node 3366 (.node 3358 (.leaf ⟨3350,1,0x205c08d53680281201c08d536401811f2208d532c00811edc08d50cc02811e9c08d50c802811e5c08d50c401811d8608d4e2c01811d4608d4e280181⟩) (.leaf ⟨3358,1,0x5f1208d5dd804015ed208d5dd402815e9208d5dd00101219c08d56080181215c08d56040101211808d55cc008120e208d55b80081209c08d536c0281⟩)) (.node 3374 (.leaf ⟨3366,1,0x241c08d608c038123dc08d60880381239c08d60840201236208d604c0081225208d5dec0281221208d5de8028121d208d5de401815f5208d5ddc0401⟩) (.leaf ⟨3374,1,0x25d208d6da40181615208d6d980581611208d6d94038160d208d6d900101259c08d63280281255c08d63240181251808d62ec010124e208d62d80081⟩))) (.node 3398 (.node 3390 (.leaf ⟨3382,1,0x299c08d95880401295208d92ec0301291208d92e80281279c08d70480281275c08d70440181272208d6ff80081265208d6dac0281261208d6da80281⟩) (.leaf ⟨3390,1,0x2c9c08e565801012c5c08e565401012c1c08e565000812bc608e53bc01012b8608e53b801012b4608e53b401012b0608e53b0008129dc08d958c0501⟩)) (.node 3406 (.leaf ⟨3398,1,0x2e9c08e668000812e5208e63e802012e1208e63e401812dd208e63e000812d9208e637801012d5208e637401012d1208e637000812cdc08e565c0101⟩) (.leaf ⟨3406,1,0x308608e88bc0181304608e88b80181300608e88b401012fc608e88ac01812f8608e88a801012f4608e88a400812f1c08e668802012edc08e66840181⟩)))) (.node 3446 (.node 3430 (.node 3422 (.leaf ⟨3414,1,0x151cd8e90800082345c08e8dfc0181341c08e8df8018133dc08e8df4010132a208e8dac0081325c08e8b5c0201321c08e8b58020131dc08e8b540181⟩) (.leaf ⟨3422,1,0x34d208e98780201349208e98740181635208e986c0401631208e9868040162d208e98640281629208e98600101159cd8e90880182155cd8e90840102⟩)) (.node 3438 (.leaf ⟨3430,1,0x36d208e98ec0281369208e98e80281365208e98e40181361208e98dc030135d208e98d80301359208e98d40181355208e98d00081351208e987c0201⟩) (.leaf ⟨3438,1,0x3b5c08e9e2401813a6208e9dd80081395c08e9b8c0381391c08e9b88038138dc08e9b840201379c08e9b1c0201375c08e9b180201371c08e9b140181⟩))) (.node 3462 (.node 3454 (.leaf ⟨3446,1,0x655208ea8900181651208ea828040164d208ea8240301649208ea82001011adcd8ea0b401821a9cd8ea0b000823bdc08e9e2c02813b9c08e9e280281⟩) (.leaf ⟨3454,1,0x3e9c08ec2fc03013e5c08ec2f802813d9c08ec05c03013d5c08ec05802813d0608ebdbc02013cc608ebdb8018165d208ea8980801659208ea8940501⟩)) (.node 3470 (.leaf ⟨3462,1,0x67d208ecd680481679208ecd640281675208ecd5c0401671208ecd58028166d208ecd540101401c08ec59c02013fdc08ec59801813ee208ec53c0081⟩) (.leaf ⟨3470,1,0x41d208ecdec0301419208ecde80281415208ecddc0381411208ecdd8030140d208ecdd40181409208ecd7c0301405208ecd780281681208ecd6c0581⟩)))))
noncomputable def codeBlock28 : CodeTree :=
(.node 3542 (.node 3510 (.node 3494 (.node 3486 (.leaf ⟨3478,1,0x449c08ed2bc0301445c08ed2b80281442208ed25c008143dc08ed08c0501439c08ed0880401429c08ed01c0401425c08ed0180381422208ecfcc0081⟩) (.leaf ⟨3486,1,0x6bd208edd2403817ed208edd1c08817e9208edd1807017e5208edd1404017e1208edd10018145dc08ed32c0501459c08ed328040144e208ed2dc0081⟩)) (.node 3502 (.leaf ⟨3494,1,0x801208eecd405017fd208eecd0018147a208edf7c00816d1208edd9c0a816cd208edd9809016c9208edd9405016c5208edd2c07016c1208edd280601⟩) (.leaf ⟨3502,1,0x709208f12280681811208f121c0a0180d208f12180781809208f1214040149e208f075c00816f5208f026c06016f1208f02680481805208eecd80801⟩))) (.node 3526 (.node 3518 (.leaf ⟨3510,1,0x4cdc08ffae802014bc608ff84c01814b8608ff84801814b4608ff83c01814b0608ff83801014ac608ff83400814a2208f147c008170d208f122c0901⟩) (.leaf ⟨3518,1,0x729209007fc0481725209007f80401721209007f40281341cd900018018233dcd90001401024e5c08ffd8c01814e1c08ffd8801814d1c08ffaec0201⟩)) (.node 3534 (.leaf ⟨3526,1,0x74120903cec048173d20903ce8028173920903ce401013b9cd90104802823b5cd90104401824f12090086c04014ed2090086803014e9209008640181⟩) (.leaf ⟨3534,1,0x53e2090425c008152520903d6c048152120903d68030151d20903d5c030151920903d58018151520903d54008174920903cfc060174520903cf80481⟩)))) (.node 3568 (.node 3558 (.node 3550 (.leaf ⟨3542,1,0x84120908198040183d20908194018177d20904d1c0c0177920904d18080177520904d14038182d20904cac0a0182920904ca8078182520904ca40401⟩) (.leaf ⟨3550,1,0x8952090915c0f01891209091580a8188d2090915405817a12090821c0c8179d20908218080184d209081ac0b81849209081a808018452090819c0781⟩)) (.node 3566 (.leaf ⟨3558,1,0x7cd2091f19c08017c92091f19803818792091f12c08018752091f128040159d2091acec03015992091ace801817b52091ac7c04817b12091ac780281⟩) (.leaf ⟨3566,1,0x8ad209235dc0b018a9209235d80581⟩))) (.node 3584 (.node 3576 (.leaf ⟨3568,2,0x497448234adc0080c0f14dc08d1e580383038527023479500c0c0d145c08d1e5001030304a182346ef00a0c0b124608d1bb8038302848182346ed00a0c0911c608d1bb00103⟩) (.leaf ⟨3576,2,0x7d7f4823581d01a0c1e5f9208d607002030607348234ecd00a0c171c9208d3b3001030586970234b8500a0c151a1c08d2e1001030517648234ade01a0c135d5208d2b740583⟩)) (.node 3592 (.leaf ⟨3584,2,0x110c51823a2d20100c43310608e8b440283108c31823a2d00040c2461d208d7034068308d8648235c0c0080c22609c08d6314068308581702358c40080c20601208d60780a03⟩) (.leaf ⟨3592,2,0x169904823a6c201e0c5963d208e9b0405831618e4823a6c00080c4e339c08e8dec0403134cd7023a37a0100c4c331c08e8de4030312ccb7023a3780040c45318608e8b4c0403⟩)))))
noncomputable def codeBlock29 : CodeTree :=
(.node 3664 (.node 3632 (.node 3616 (.node 3608 (.leaf ⟨3600,2,0x18ce87023a76a00e0c6239dc08e9da40283184e67023a7680040c5f389208e9b7c0783178e14823a6de0200c5d381208e9b740503170df4823a6dc0060c5b645208e9b0c0703⟩) (.leaf ⟨3608,2,0x1c1994823aacd0240c6f661208eab3002831b8f24823aab200e0c6d3c5208eaac402831b0f04823aab00040c673b1c08e9e180803198eb7023a7850140c653a9c08e9e100183⟩)) (.node 3624 (.leaf ⟨3616,2,0x225a74823b4030320c88699208ed0080b0321da54823b40101a0d7d691208ecffc0e035f1a34823b3fe02e0d7b689208ecff406035e9a14823b3fc0080c71669208eab380e03⟩) (.leaf ⟨3624,2,0x245147023b4c50180c906b9c08ed2ac0c0323dad7023b4aa02c0c8e6b1c08ed2a40683235a88823b49b00a0c8c435208ed07c0a8322d0c4823b41e0240c8a42d208ed0740503⟩))) (.node 3648 (.node 3640 (.leaf ⟨3632,2,0x615fe4823b7ee04a0d847f5208edfb40b8360dfc4823b7ec00e0c96475c08ed54804032551c7023b55100a0c94465808ed50c018324d188823b53e0040c92455c08ed3180b83⟩) (.leaf ⟨3640,2,0x279217023b89a0140c9d481c08ee26403032711f8823b8860040c9b6e5208ee0381403269b84823b80d02a0c996dd208edfcc0c03261b64823b7f202c0c976d5208edfc40683⟩)) (.node 3656 (.leaf ⟨3648,2,0x2a5c74823c53304e0ca8719208f14c80f03626064823c52e05c0d88815208f14b40c8329dc17023c1eb04e0ca6701c08f07a80f03295bf4823c1430400ca46f9208f05080c03⟩) (.leaf ⟨3656,2,0x34dcc482402a601e0cd272d20900a940583325377023ff5f0120cc84d9c08ffd78040331d357023ff5d00c0cc24c8608ffadc0483305311823feb60100cc04c0608ffad40283⟩)))) (.node 3696 (.node 3680 (.node 3672 (.leaf ⟨3664,2,0x391437024036a0220ce3509c0900da40503375417024034e00e0cdc501c0900d34028336d3f482402c30280cda4f920900b0808833653d482402c10140cd473520900a9c0803⟩) (.leaf ⟨3672,2,0x4114b48240ffe0200d0352920903ff40383409d748240fe70360d0175920903f980b03681d548240fe30420d9f75120903f880c03679d348240fe10180ce5511c0900dac0983⟩)) (.node 3688 (.leaf ⟨3680,2,0x441558824111f0040d0f551c09042ac100343953702410aa0300d0a771c090423c0d03425db7024108e02c0d075392090400c0d034194d482410020260d0553120903ffc0c03⟩) (.leaf ⟨3688,2,0x6c60e482413d30600db083520904f4813836be0c482413d102e0d17579c090454c0c834595d702411520260d1356a209044fc020344959702411370140d11561c09044d80403⟩))) (.node 3712 (.node 3704 (.leaf ⟨3696,2,0x70e18482421130880dc285d209084481803812164824210f07c0e0385520908438148380a144824210d0260db478920904fbc26036cde1482413ee0720db278120904fb40e83⟩) (.leaf ⟨3704,2,0x5216848246be20200dd27bd2091af1c1103745ee48246bc60300e0889d209093f8208381e26482424fd0460d287ae2090869c0183715ea4824212f0b20dc47a5209084b81e03⟩)) (.node 3719 (.leaf ⟨3712,2,0x2298b52092387c31038a22c48248e1e0760de87d52091f43c250379df448247d0e0520e138812091f3cc218384a1f48247cf20540d495a52091af8c0d03⟩) (.leaf ⟨3719,3,0x81806ad208ed298128707d7f6a9208ed2940b870797e6a5208ed29003870747f3f9c08ec57808070707e3f5c08ec574050706c7d3f1c08ec5700187068783e0608ec2d80707064773dc608ec2d40407⟩)))))
noncomputable def codeBlock30 : CodeTree :=
(.node 3782 (.node 3759 (.node 3743 (.node 3735 (.leaf ⟨3727,3,0x2290b541209042940907225a77692090422c1807221a676520904228138721da5761209042240b87091876ed208ee2540b0708d866e9208ee25003870898246dc08ed534080708581469c08ed5300287⟩) (.leaf ⟨3735,3,0x261b6791209051e8128725db578d209051e40b0724915571c090453812072451456dc0904534098723dad55dc09044c80d87239ac559c09044c408072310d5492090429c168722d0c545209042981107⟩)) (.node 3751 (.leaf ⟨3743,3,0x409d77c52091b1bc1907405d67c12091b1b813872a5c7871209086ec2d872a1c686d209086e8228762606869209086d8298762205865209086d4160726db9799209052582907269b8795209052541587⟩) (.leaf ⟨3751,3,0x715ea7dd2091f6dc5587711e97d92091f6d8360770e188892091f66c3e8770a178852091f6682a8743d545b5c091b4cc1907439535b1c091b4c8128741d4e5ad2091b22c19074194d5a92091b2281187⟩))) (.node 3766 (.node 3764 (.leaf ⟨3759,4,0x2928d2658dc0906c980c8f0a0a24956270241b2501c3c2728524584609069fc0f0f098a048d6018241a7e02a3c2527d2257c609069f4058f⟩) (.leaf ⟨3764,5,0xacab4a9655bc6092111c159f0a8aa4a5645b8609211180e1f⟩)) (.node 3774 (.leaf ⟨3766,1,0x1ce09421540101018c09421500081014e09414380081010e0941434010100cc09414300081008e09411980081004e09411940101000c09411900081⟩) (.leaf ⟨3774,1,0x50e0945658018104ce09456540181048c09456500081030e094469c008102ce09446980101028e09446940101024c09446900081020e09421580081⟩)))) (.node 3814 (.node 3798 (.node 3790 (.leaf ⟨3782,1,0x74c09583c000810090795819c0082005079581980102001069581940082070e095812c008106ce09581280101068e09581240101064c09581200081⟩) (.leaf ⟨3790,1,0x88e09590e40101084c09590e000810150795843c008201107958438010200d069584340082080e09583cc008107ce09583c80101078e09583c40101⟩)) (.node 3806 (.leaf ⟨3798,1,0xb0e095b61400810ad4095a11401810a8c095a11000810a5409593f801810a1409593f4018109cc09593f00081090c0959150008108ce09590e80101⟩) (.leaf ⟨3806,1,0x290795b69801020250695b69400820c8e095b62c01010c4e095b62801810c0e095b62401010bcc095b62000810b8e095b61c01010b4e095b6180101⟩))) (.node 3830 (.node 3822 (.leaf ⟨3814,1,0xd4e095b8c401810d0c095b8c000814f4e095b8bc02814f0e095b8b803814ece095b8b402814e8c095b8b001010cce095b89c008102d0795b69c0102⟩) (.leaf ⟨3822,1,0x4f8c095bb5001010e4e095bb3c00810e0a095bb28008103d0795b93c01820390795b93801820350695b93400820dce095b8cc01810d8e095b8c80201⟩)) (.node 3838 (.leaf ⟨3830,1,0x108e095c5d80381104e095c5d40281100c095c5d001010f4e095bb6c01010f0e095bb6801810ece095bb6401010e8c095bb6000814fce095bb540301⟩) (.leaf ⟨3838,1,0x504c095c8700201130a095c8480081120c095c650008111ce095c5ec0181118e095c5e80201114e095c5e40181110c095c5e0008110ce095c5dc0281⟩)))))
noncomputable def codeBlock31 : CodeTree :=
(.node 3910 (.node 3878 (.node 3862 (.node 3854 (.leaf ⟨3846,1,0x158c095d5900101144c095c8f00081140e095c88c018113ce095c8880201138e095c8840181134c095c880008150ce095c8780681508e095c8740581⟩) (.leaf ⟨3854,1,0x180e095eb28018117ce095eb240101170c095d610008116ce095d5a80181168e095d5a40101164c095d5a00081160e095d598038115ce095d5940301⟩)) (.node 3870 (.leaf ⟨3862,1,0x1a0e095f06c028119ce095f0680281198e095f0640181194e095f02c0081190e095edcc028118ce095edc80281188e095edc40181184e095eb2c0181⟩) (.leaf ⟨3870,1,0x1c8e095fae802811c4e095fae401811c0e095fadc04011bce095fad804011b8e095fad402811b4c095fad001011a8e095f2cc00811a4a095f2b80081⟩))) (.node 3894 (.node 3886 (.leaf ⟨3878,1,0x1e8e096002401811e4e095ffec01011e0a095ffd800811dce095fd8c03811d8e095fd8803811d4e095fd8402011d0e095fd4c00811cce095faec0281⟩) (.leaf ⟨3886,1,0x208a0960cf80081204e0960aac0281200e0960aa802811fce0960aa401811f8e0960a9805811f4e0960a9403811f0c0960a9001011ece09600280281⟩)) (.node 3902 (.leaf ⟨3894,1,0x228e096f0b40101224c096f0b00081220e096328c050121ce09632880401218e0962fec0301214e0962fe80281210e0960d48028120ce0960d440181⟩) (.leaf ⟨3902,1,0x234c096f35000810050796f19c01040010696f198008406d0796f12c01020690796f12801020650696f1240082230e096f0bc010122ce096f0b80101⟩)))) (.node 3942 (.node 3926 (.node 3918 (.leaf ⟨3910,1,0x110796f43c010400d0696f438008407d0796f3cc01020790796f3c801020750696f3c40082240e096f35c010123ce096f3580101238e096f3540101⟩) (.leaf ⟨3918,1,0x26540970388020126140970384018125cc09703800081091069701540082250c09700e0008124ce09700780101248e09700740101244c09700700081⟩)) (.node 3934 (.leaf ⟨3926,1,0x27ce09725bc0181278e09725b80181274e09725b40101270e09725ac018126ce09725a80101268e09725a400810a1489703f8018209d069703f40082⟩) (.leaf ⟨3934,1,0x53cc097284001010290797269c01040250697269800840c50797262c01820c10797262801020bd0697262400820b50797261c01020b1079726180082⟩))) (.node 3958 (.node 3950 (.leaf ⟨3942,1,0x4ed079728b802824e9069728b40102288e097285c0201284e09728580201280e09728540181548e097284c0401544e09728480401540e09728440281⟩) (.leaf ⟨3950,1,0x54cc0972ae0010128ca0972aac00810390797293c01840350697293800840d9079728cc02020d5079728c801820d1069728c400824f1079728bc0382⟩)) (.node 3966 (.leaf ⟨3958,1,0x4f906972b5401020e105972b2c0082298e0972afc0181294e0972af80181290e0972af40101558e0972aec0401554e0972ae80401550e0972ae40301⟩) (.leaf ⟨3966,1,0x2a8c0973560010104507972bdc010404106972bd800840f107972b6c01820ed07972b6801020e906972b64008250107972b5c03824fd07972b580302⟩)))))
noncomputable def codeBlock32 : CodeTree :=
(.node 4038 (.node 4006 (.node 3990 (.node 3982 (.leaf ⟨3974,1,0x1210697365400822c4c09735d000812c0e097357c02012bce097357802012b8e097357401812b4e097356c04012b0e097356804012ace09735640281⟩) (.leaf ⟨3982,1,0x56cc097387001812e8e097381c02012e4e097381802012e0e09738140181568e097380c0701564e09738080781560e0973804058155cc09738000201⟩)) (.node 3998 (.leaf ⟨3990,1,0x30140973b2802812fd40973b240181588c0973b1001812f8a0973ad80081584e0973aa80381580e0973aa4028157cc0973aa00101145069738f40082⟩) (.leaf ⟨3998,1,0x594c09747c0010131cc09745900181318e09745280401314e09745240301310c0974520010115548973b98018215106973b94008230540973b2c0281⟩))) (.node 4022 (.node 4014 (.leaf ⟨4006,1,0x330e0975d58028118107975b2c018217d07975b28010232ce0975abc0201328e0975ab801815a0c0974830028159ce09747c80381598e09747c40281⟩) (.leaf ⟨4014,1,0x19907976068018233ce0975ffc0301338e0975ff80281748e0975fd80701744e0975fd4040118d07975dcc028218907975dc80182334e0975d5c0301⟩)) (.node 4030 (.leaf ⟨4022,1,0x1a5059762bc0082348e097629c0201344e09762980181754e09762780801750e0976274050174cc09762700181340a097623c008119d0797606c0282⟩) (.leaf ⟨4030,1,0x360e0976a6c058135ce0976a680481358e0976a640281354e0976a5c0401350e0976a58028134ce0976a5401011b10797630c01821ad079763080102⟩)))) (.node 4070 (.node 4054 (.node 4046 (.leaf ⟨4038,1,0x5bce0976d0406815b8e0976cfc0e015b4e0976cf80b815b0e0976cf406015acc0976cf00201380e0976ccc0081368e0976a7c0301364e0976a780281⟩) (.leaf ⟨4046,1,0x5dce0976fa80b015d8e0976fa406815d4e0976f6c0281394a0976f5c0081388e0976d1c0401384e0976d1803815c4e0976d0c0c815c0e0976d080b01⟩)) (.node 4062 (.leaf ⟨4054,1,0x3b4e0977a1807013b0e0977a1404013acc0977a1001815f0e097720c01815eca09771f8010139ce0976fbc0301398e0976fb802815e0e0976fac0c01⟩) (.leaf ⟨4062,1,0x604e0977cb81281600e0977cb40b815fcc0977cb003813d4a0977c7c00813c4e0977a2c07013c0e0977a2806013bce0977a2403813b8e0977a1c0881⟩))) (.node 4086 (.node 4078 (.leaf ⟨4070,1,0x3dce09789d405013d8c09789d00181624e0977f680501620e0977f64030161ca0977f180101610e0977ccc0c0160ce0977cc80b01608e0977cc40681⟩) (.leaf ⟨4078,1,0x634e097a4ac1381630e097a4a80f013ece097a45c008162ce097a20c1001628e097a2080c013e8e0979f6c06013e4e0979f6804813e0e09789d80801⟩)) (.node 4094 (.leaf ⟨4086,1,0x644e097b1cc1381640e097b1c80f01404e097b17c0081400e097af2c09013fce097af2806813f8e097af1c0a013f4e097af1807813f0e097af140401⟩) (.leaf ⟨4094,1,0x2390798635801022350698635400820010698619c00880690798612c010406506986128008422d079860bc0102229079860b80102225069860b40082⟩)))))
noncomputable def codeBlock33 : CodeTree :=
(.node 4166 (.node 4134 (.node 4118 (.node 4110 (.leaf ⟨4102,1,0x414e09895480181410e098953c018140ce09895380101408e0989534008100d0698643c0088079079863cc0104075069863c8008423d0798635c0102⟩) (.leaf ⟨4110,1,0xc10798962c01040bd0698962800840b10798961c0084279079895bc0182275079895b8010226d079895ac0102269079895a80082418e098954c0181⟩)) (.node 4126 (.leaf ⟨4118,1,0x54107989848028253d069898440102420e09897ec020141ce09897e80201650e09897dc048164ce09897d80401648e09897d402810250698969c0088⟩) (.leaf ⟨4126,1,0x350698993c00880d5079898cc01840d1069898c800844ed079898bc02844e9069898b801042850798985c02022810798985801825450798984c0402⟩))) (.node 4150 (.node 4142 (.leaf ⟨4134,1,0x55507989aec040255107989ae8030254d06989ae40102428e0989a8c0181424e0989a88018165ce0989a7c0481658e0989a780401654e0989a740301⟩) (.leaf ⟨4142,1,0x29d06989d84008204106989bdc00880ed07989b6c01040e906989b6800844fd07989b5c03044f906989b58010429507989afc018229107989af80102⟩)) (.node 4158 (.leaf ⟨4150,1,0x2c50698a5d4008243ce098a4fc0481438e098a4f80401434e098a4f402810fd07989dfc01040f906989df800842a507989d8c01822a107989d880102⟩) (.leaf ⟨4158,1,0x44d4098ad4401815890698ab14018267ce098aa380381678e098aa34028156d0698a8740182668e098a79c0801664e098a7980781660e098a7940581⟩)))) (.node 4198 (.node 4182 (.node 4174 (.leaf ⟨4166,1,0x464e098d9fc0601460e098d9f8048145ce098d9ec0481458e098d9e80281454e098d9e4010130d4898adb801823090698adb400824514098ad480281⟩) (.leaf ⟨4174,1,0x778e098df281381774e098df240b8169ce098dc9c0d81698e098dc980b01694e098dc8c1081690e098dc880c0168ce098dc8406014696098da540081⟩)) (.node 4190 (.leaf ⟨4182,1,0x480e098e9a404016cce098e1dc05016c8e098e1d804016c4a098e17c010147d6098df5c00816b8e098df3c0d016b4e098df380b0177ce098df2c1801⟩) (.leaf ⟨4190,1,0x7e4e09906f405817a0e098eee8128179ce098eee40b016e4e098ec4c18016e0e098ec4813816dce098ec440b81488e098e9ac0a01484e098e9a80781⟩))) (.node 4214 (.node 4206 (.leaf ⟨4198,1,0x4a4e0991ea808014a0e0991e9c078149ce0991e980401498e0991e9401817f4e09909980c817f0e099099407017ece09906fc0f017e8e09906f80a81⟩) (.leaf ⟨4206,1,0x7b4e09923e82281710e099239c0181704e099214c2201700e099214818016fce099213c1f016f8e099213814816f4e099213409814a8e0991eac0b81⟩)) (.node 4222 (.leaf ⟨4214,1,0x40d079a053c0102409079a05380082718e09930f82081714e09930f411814bce0992e5c0f014b8e0992e580a814b4e0992e5405817b8e09923ec2d81⟩) (.leaf ⟨4222,1,0x659079a0a7c0402655079a0a7803024e9069a08bc0108541079a084c028453d069a0848010464d079a07dc0402649079a07d80282269079a05ac0084⟩)))))
noncomputable def codeBlock34 : CodeTree :=
(.node 4289 (.node 4257 (.node 4246 (.node 4238 (.leaf ⟨4230,1,0xf9069a0dfc00882a1079a0d8c010429d069a0d880084431079a0d1c018242d079a0d1801024f9069a0b5c0108551079a0aec030454d069a0ae80104⟩) (.leaf ⟨4238,1,0x4d0e09a8e2804017c0e09a4ebc19017bce09a4eb81381720e09a4c1c110171ce09a4c180c01469689a4a5800824c4e09a497c04814c0e09a49780281⟩)) (.node 4254 (.leaf ⟨4246,1,0x4e0e09ad2d805817fce09aae1c15817f8e09aae180e017d8e09a936c3e817d4e09a93682a81730e09a90cc218172ce09a90c815014d4e09a8e2c0801⟩) (.leaf ⟨4254,1,0x740e09ad57c310173ce09ad5781d814e4e09ad2dc0b01⟩))) (.node 4273 (.node 4265 (.leaf ⟨4257,2,0x5c5d3025758500a0c1614ce095c8f80483054523025723d00a0c1412ce095c65c030304c4a3825719600e0c12124c095c654020301c263825645600a0c06094c09591540203⟩) (.leaf ⟨4265,2,0x110b53025cd790080c422d0e09735dc0683104b33825cd760160c402c8c09735d402830182541a5c0560081822258e09700e80303084953025c0390080c18178e095d6180403⟩)) (.node 4281 (.leaf ⟨4273,2,0x134bb3025ce2100a0d43578e097387c0e035095d3825ce1e0360d41570c0973874070304c4a41e5cd9700e1812125069736580206118b73825cd7b0120c452d8e09735e80403⟩) (.leaf ⟨4281,2,0x15cc93825d16602c0c56320c09745940603515643825cec602a0d4458cc0973b1406030585341e5ce3f0121815149069738f8028613cbd3825ce230160c4e2f0e09738880503⟩)))) (.node 4321 (.node 4305 (.node 4297 (.leaf ⟨4289,2,0x521723025db5d01c0c7237ce0976aec05831c4de3825daba0100c6f374e0976adc07831b8dc3825dab60160c6d36cc0976ad4028351d6a3825d20e0420d465a4c09748340a03⟩) (.leaf ⟨4297,2,0x1f0f23025dea50180c7b3a8e097702c07831e8e93825dc0a0160c783a0a0976fdc01031d8e43825db630220c7538ce0976d880603529743825db5f0520d495cce0976d780f83⟩)) (.node 4313 (.leaf ⟨4305,2,0x100b241a6297600a18ac448e098a56c08032ad113826295a0160caa440c098a5640283539863825df4e06a0d4d614c0977d340c831f8f43825dea70400c7d3cce0977a980c83⟩) (.leaf ⟨4313,2,0x581a138262aaa02c0d5f680c098aaa406035095d41e62a1f03619415710698a87807065659d38262a030460d58670e098a8080e0355d9b30262a0101c0c412cd0798a5dc0586⟩))) (.node 4337 (.node 4329 (.leaf ⟨4321,2,0x1b4db41a636b600a18d7478e098da6c09033591d3826369a0160cd4470e098da5c058334d1b3826369600a0d455910798ab1c0a865116341a62ac60181961688e098aaac0d03⟩) (.leaf ⟨4329,2,0x5257341e6375f03e19485c90698dd7807065c1ac382637430600d6f6ace098dd0810035b5aa3826373f05e0d6c6a4e098dcf80e035ada83026373d0160c6e3710798dadc0586⟩)) (.node 4345 (.leaf ⟨4337,2,0x5edb42826387f00c0d4c5e90798e01c120652d7941a6380602019776c0e098dfac1b035d9af382637ea04a0dd8788e098df9c290375de1382637e60720dd6780c098df940c83⟩) (.leaf ⟨4345,2,0x605bc38263b2f0e20d806ece098ecb828035fdba30263b2d0480ced494e098ea1c13033b12438263a860300ceb48cc098ea1405035f9b6382638930420d7d6d4e098e2480c03⟩)))))
noncomputable def codeBlock35 : CodeTree :=
(.node 4412 (.node 4380 (.node 4369 (.node 4361 (.leaf ⟨4353,2,0x459333826927b0160d154c8e09a49e8028363dc33826486f10e0d8e708e09921b82a833f52c382647c70500cfc4ace0991f180c03771ea38263bd60d00ddb7a4c098ef541903⟩) (.leaf ⟨4361,2,0x759e041a693e603219de7c8e09a4f2c2c83775f1382693ca0740d6c6a5079a4cfc0e065ada841a6933e01619a4728e09a4c8c190368dc9382693220380cd346d079a4a5c0286⟩)) (.node 4377 (.leaf ⟨4369,2,0x6f5cd3826a44e0780d274dce09a8e9c0c03499363826a3a60140dda799079a523c1a06765e541a6948e03019e47d0e09a51cc268378df33826947206a0dd7785079a4f9c1c86⟩) (.leaf ⟨4377,2,0x1ec7e0e09a93dc7f037adf73826a4f61300dbe738e09a913c3983⟩))) (.node 4396 (.node 4388 (.leaf ⟨4380,1,0x1ce09cbe540101018c09cbe500081014e09cb1380081010e09cb134010100cc09cb1300081008609cae980081004609cae940101000609cae900081⟩) (.leaf ⟨4388,1,0x40609e1e20008103ce09cf3580181038e09cf3540181034c09cf3500081030609ce39c008102c609ce3980101028609ce3940101020e09cbe580081⟩)) (.node 4404 (.leaf ⟨4396,1,0x60e09e20c4010105cc09e20c00081058609e1e9c0081054609e1e980101050609e1e94008104c609e1e2c0081048609e1e280101044609e1e240101⟩) (.leaf ⟨4404,1,0x84c09e2e500081080e09e2de8010107ce09e2de40101078c09e2de00081011679e23d8010200d669e23d40082068e09e20cc0081064e09e20c80101⟩)))) (.node 4444 (.node 4428 (.node 4420 (.leaf ⟨4412,1,0xa4609e531c01010a0609e5318010109c609e53140081099409e3e140181094c09e3e100081088c09e30f000817b1409e2e5802817ad409e2e540201⟩) (.leaf ⟨4420,1,0xcce09e55b402810c4e09e559c00810c0609e539c01010bc609e539801010b8609e539400810b4609e532c01010b0609e532801810ac609e53240101⟩)) (.node 4436 (.leaf ⟨4428,1,0xfcc09e585001010f8e09e583c00810f4a09e582800810e4e09e55cc01810e0e09e55c802010dce09e55c401810d4e09e55bc02810d0e09e55b80381⟩) (.leaf ⟨4436,1,0x120e09e62dc028111ce09e62d80381118e09e62d40281114c09e62d00101110e09e586c010110ce09e58680181108e09e58640101100e09e58540301⟩))) (.node 4460 (.node 4452 (.leaf ⟨4444,1,0x7bd409e635c03017b9409e635803817b5409e63540201134c09e63500081130e09e62ec018112ce09e62e80201128e09e62e40181124c09e62e00081⟩) (.leaf ⟨4452,1,0x154e09e658c0181150e09e6588020114ce09e65840181148c09e65800081144e09e65780681140e09e6574058113cc09e65700201138a09e65480081⟩)) (.node 4468 (.leaf ⟨4460,1,0x174c09e73100081170e09e72a8018116ce09e72a40101168c09e72a00081164e09e72980381160e09e7294030115cc09e72900101158c09e65f00081⟩) (.leaf ⟨4468,1,0x18ce09e8acc0281188e09e8ac80281184e09e8ac40181180609e882c018117c609e88280181178609e882401017cd409e731804017c9409e73140281⟩)))))
noncomputable def codeBlock36 : CodeTree :=
(.node 4540 (.node 4508 (.node 4492 (.node 4484 (.leaf ⟨4476,1,0x1b0e09e97d804011ace09e97d402811a4e09e8fcc00811a0a09e8fb8008119ce09e8d6c0281198e09e8d680281194e09e8d640181190e09e8d2c0081⟩) (.leaf ⟨4484,1,0x1d0e09e9a8c03811cce09e9a8803811c8e09e9a8402011c4e09e9a4c00811c0e09e97ec02811bce09e97e802811b8e09e97e401811b4e09e97dc0401⟩)) (.node 4500 (.leaf ⟨4492,1,0x1f4e09ea7a802811f0e09ea7a401811ece09ea79805811e8e09ea79403811e0e09e9d2802811dce09e9d2401811d8e09e9cec01011d4a09e9cd80081⟩) (.leaf ⟨4500,1,0x214e09ecf8c0501210e09ecf88040120ce09eccec0301208e09ecce80281204e09eaa480281200e09eaa4401811fca09ea9f800811f8e09ea7ac0281⟩))) (.node 4524 (.node 4516 (.leaf ⟨4508,1,0x234609f8e980081230609f8e2c010122c609f8e280101228609f8e240081224609f8dbc0101220609f8db8010121c609f8db40101218609f8db00081⟩) (.leaf ⟨4516,1,0x65679f936c0102061679f9368010205d669f93640082248e09f905c0101244e09f90580101240e09f9054010123cc09f90500081238609f8e9c0101⟩)) (.node 4532 (.leaf ⟨4524,1,0x271409f9e5400817d5409f9de803017d1409f9de4020126cc09f9de00081268e09f9d780101264e09f9d740101260c09f9d70008100d669f96780084⟩) (.leaf ⟨4532,1,0x298609fc2b80181294609fc2b40101290609fc2ac018128c609fc2a80101288609fc2a40081089669fa3940082274c09fa08000817d9409f9e580201⟩)))) (.node 4572 (.node 4556 (.node 4548 (.leaf ⟨4540,1,0x2b8609fc39c01012b4609fc39800812b0609fc32c01812ac609fc32801012a8609fc32400812a4609fc31c01012a0609fc318008129c609fc2bc0181⟩) (.leaf ⟨4548,1,0x2f8a09fc7ac00812d9c09fc5b401012d4e09fc55c02012d0e09fc55802012cce09fc55401812c8e09fc54c04012c4e09fc54804012c0e09fc5440281⟩)) (.node 4564 (.leaf ⟨4556,1,0xf6a59fcacc008231a409fc82c0081314e09fc7fc0181310e09fc7f8018130ce09fc7f40101308e09fc7ec0401304e09fc7e80401300e09fc7e40301⟩) (.leaf ⟨4564,1,0x34ce09fd2740181348e09fd26c0401344e09fd2680401340e09fd264028133cc09fd260010110d679fcb0c0182109679fcb080102105669fcb040082⟩))) (.node 4588 (.node 4580 (.leaf ⟨4572,1,0x7ed409fd2e804017e9409fd2e402017e5409fd2dc06817e1409fd2d805817dd409fd2d40281358c09fd2d00081354e09fd27c0201350e09fd2780201⟩) (.leaf ⟨4580,1,0x36ce09fd50c0701368e09fd5080781364e09fd5040581360c09fd50002017f9409fd35c03817f5409fd358020135d409fd35400817f1409fd2ec0481⟩)) (.node 4596 (.leaf ⟨4588,1,0x390a09fd7d8008138ce09fd7a80381388e09fd7a40281384c09fd7a0010137cc09fd5700181378e09fd51c0201374e09fd5180201370e09fd5140181⟩) (.leaf ⟨4596,1,0x3bcc09fe4c00101829409fe2980b01825409fe29406013b8c09fe29001813b4e09fe22804013b0e09fe22403013acc09fe2200101394c09fd8100181⟩)))))
noncomputable def codeBlock37 : CodeTree :=
(.node 4668 (.node 4636 (.node 4620 (.node 4612 (.leaf ⟨4604,1,0x3dce09ffa5802813d8609ff82c01813d4609ff82801013d0609ff7bc02013cc609ff7b801813c8c09fe53002813c4e09fe4c803813c0e09fe4c40281⟩) (.leaf ⟨4612,1,0x40ce09fff740501408c09fff700181404a09fff3c00813f8e09ffcfc03013f4e09ffcf802813f0e09ffcd807013ece09ffcd404013e0e09ffa5c0301⟩)) (.node 4628 (.leaf ⟨4620,1,0x434e0a007640281430e0a0075c040142ce0a007580281428e0a00754010141e409fffbc0081418e09fff9c0201414e09fff980181410e09fff780801⟩) (.leaf ⟨4628,1,0x84140a007e8040183d40a007dc078183940a007d8058183540a007d40281444e0a0077c0301440e0a00778028143ce0a0076c0581438e0a007680481⟩))) (.node 4652 (.node 4644 (.leaf ⟨4636,1,0x464e0a00a0c0c81460e0a00a080b0145ce0a00a040681458e0a009fc0e01454e0a009f80b81450e0a009f40601448e0a009cc008184540a007ec0581⟩) (.leaf ⟨4644,1,0x484e0a00cb80281480e0a00cac0c0147ce0a00ca80b01478e0a00ca40681474e0a00c6c0281470a0a00c5c008146ce0a00a1c0401468e0a00a180381⟩)) (.node 4660 (.leaf ⟨4652,1,0x4a0e0a0171c088149ce0a017180701498e0a017140401494c0a017100181490e0a00f0c018148ca0a00ef8010185e40a00cdc0101488e0a00cbc0301⟩) (.leaf ⟨4660,1,0x4b4c0a019b003814b0a0a0197c008187140a0179c100186d40a017980c8186940a0179406014ace0a0172c07014a8e0a0172806014a4e0a017240381⟩)))) (.node 4700 (.node 4684 (.node 4676 (.leaf ⟨4668,1,0x4d4e0a01c6805014d0e0a01c6403014cca0a01c1801014c8e0a019cc0c014c4e0a019c80b014c0e0a019c406814bce0a019b812814b8e0a019b40b81⟩) (.leaf ⟨4676,1,0x4f4e0a0415c00814f0e0a03f0c10014ece0a03f080c014e8e0a03c6c06014e4e0a03c6804814e0e0a026d808014dce0a026d405014d8c0a026d00181⟩)) (.node 4692 (.leaf ⟨4684,1,0x518e0a04ec80f01514e0a04e7c0081510e0a04c2c090150ce0a04c280681508e0a04c1c0a01504e0a04c1807814fce0a041ac13814f8e0a041a80f01⟩) (.leaf ⟨4692,1,0x23d66a102f4008253460a0fe9c008153060a0fe2c010152c60a0fe28008152860a0fdbc010152460a0fdb8010152060a0fdb4008151ce0a04ecc1381⟩))) (.node 4716 (.node 4708 (.leaf ⟨4700,1,0x55c60a13248018155860a1323c018155460a13238010155060a13234008106167a1060c010405d66a10608008424567a102fc010224167a102f80102⟩) (.leaf ⟨4708,1,0x57c60a1332c010157860a13328008157460a1331c008157060a132bc018156c60a132b8010156860a132ac010156460a132a8008156060a1324c0181⟩)) (.node 4724 (.leaf ⟨4716,1,0x5ad20a135b80101599c0a135440101594e0a134ec0201590e0a134e8020158ce0a134dc0481588e0a134d80401584e0a134d4028158060a1339c0081⟩) (.leaf ⟨4724,1,0x10566a13da8008431167a13a9c018230d67a13a9801025d0e0a1378c01815cce0a1378801815c8e0a1377c04815c4e0a1377804015c0e0a137740301⟩)))))
noncomputable def codeBlock38 : CodeTree :=
(.node 4796 (.node 4764 (.node 4748 (.node 4740 (.leaf ⟨4732,1,0x61d40a142d4008188540a1426c080188140a14268058187d40a142640281618e0a141fc0481614e0a141f80401610e0a141f4028110967a13dac0104⟩) (.leaf ⟨4740,1,0x64ce0a176e40101634e0a147380381630e0a147340281628e0a1449c0801624e0a144980781620e0a14494058188d40a142dc058188940a142d80281⟩)) (.node 4756 (.leaf ⟨4748,1,0x8c140a1776805818bd40a1775c05818b940a17758028166140a17754008165ce0a176fc0601658e0a176f80481654e0a176ec0481650e0a176e80281⟩) (.leaf ⟨4756,1,0x674e0a1799c0d81670e0a179980b0166ce0a1798c1081668e0a179880c01664e0a1798406018cd40a177dc05818c940a177d802818c540a1776c0901⟩))) (.node 4780 (.node 4772 (.leaf ⟨4764,1,0x690a0a17e7c010168e40a17c5c0081688e0a17c3c0d01684e0a17c380b01680e0a17c2c180167ce0a17c281381678e0a17c240b818d1c0a179f40581⟩) (.leaf ⟨4772,1,0x91940a187180c0191540a1871405016a4e0a186ac0a016a0e0a186a8078169ce0a186a40401909c0a17efc0301698e0a17edc0501694e0a17ed80401⟩)) (.node 4788 (.leaf ⟨4780,1,0x6c0e0a1a3f80a816bce0a1a3f405816b8e0a18be812816b4e0a18be40b016b0e0a1894c18016ace0a1894813816a8e0a189440b8191d40a1871c1301⟩) (.leaf ⟨4788,1,0x6e0e0a1bbac0b816dce0a1bba808016d8e0a1bb9c07816d4e0a1bb9804016d0e0a1bb9401816cce0a1a6980c816c8e0a1a69407016c4e0a1a3fc0f01⟩)))) (.node 4828 (.node 4812 (.node 4804 (.leaf ⟨4796,1,0x6f8e0a1c09c01816f4e0a1be4c22016f0e0a1be4818016ece0a1be3c1f016e8e0a1be3814816e4e0a1be34098193940a1bc1c140193540a1bc180c01⟩) (.leaf ⟨4804,1,0x71860a2a2380081714e0a1cdf82081710e0a1cdf4118170ce0a1cb5c0f01708e0a1cb580a81704e0a1cb540581700e0a1c0ec2d816fce0a1c0e82281⟩)) (.node 4820 (.leaf ⟨4812,1,0x94940a2e6ec058194540a2e6e80281764e0a2e67c0481760e0a2e678028173520a2a5bc010172d20a2a548010172060a2a2ac008171c60a2a23c0101⟩) (.leaf ⟨4820,1,0x780e0a32b2c080177ce0a32b280401778e0a2ebbc1901774e0a2ebb81381770e0a2e91c110176ce0a2e9180c0194d40a2e75c028176940a2e7580081⟩))) (.node 4840 (.node 4836 (.leaf ⟨4828,1,0x798e0a34b1c1581794e0a34b180e01790e0a3306c3e8178ce0a330682a81788e0a32dcc2181784e0a32dc8150198540a32b9c0c0198140a32b980501⟩) (.leaf ⟨4836,1,0x7a8e0a3727c31017a4e0a372781d817a0e0a36fdc0b0179ce0a36fd80581⟩)) (.node 4848 (.leaf ⟨4840,2,0x2c3c1827958f00a0c0a0ec609e563802830243a1827958d0040c07090e09e30f802830182330278c3d0080c02074609e213c01030041c1827884e0080c0006c609e21340103⟩) (.leaf ⟨4848,2,0x1b58e7e4f6004181525c609f913c0203050961827e44e0040c12254609f90cc0203044941827e4320080c1024c609f90c40103039f13827997e0180c0d7c0c09e65f40303⟩)))))
noncomputable def codeBlock39 : CodeTree :=
(.node 4920 (.node 4888 (.node 4872 (.node 4864 (.leaf ⟨4856,2,0xa0b81827f16f0120c272dc609fc5b803030182359a7e8e600819eb285409fa0f80383084a03027e83d0040c1f27ce09fa08803030789e3027e8210080c01071639f93dc0206⟩) (.leaf ⟨4864,2,0xd0c93827f21701c0c33320e09fc85805830c8c73027f2150080c2f2f4609fc63c02830b8bc1827f18e0040c2c2ec609fc5cc03830acba1827f17200a0c2a2e4609fc5c40103⟩)) (.node 4880 (.leaf ⟨4872,2,0x12a033827f56201a0c49808c09fd584030311e013827f55f0460c46800e09fd5781003115ff3027f55d0200c38330e09fc86c03830dccb3827f21a00a0c36328c09fc8640103⟩) (.leaf ⟨4880,2,0x14ce73827f60a0100c52398c09fd8240203142083827f6060400c4f81cc09fd81408037ba065027f57f0200ded815409fd5f80483134e03027f57d0040c4b810e09fd58c0783⟩))) (.node 4904 (.node 4896 (.leaf ⟨4888,2,0x189003827ff5b0140c613fce09ffd68030317cfa1827feb30100c5e3e4609ffac802831620c3827f94e04e0c5782cc09fe5340b03158e93027f6250040c543a0e09fd82c0483⟩) (.leaf ⟨4896,2,0x1ca183828034a01e0c6f858e0a00a8c0b031ba15382802a201e0c6c850e0a00a7c18831ae133828029e0480c6a848c0a00a74080319909382800030100c65420e0a000080283⟩)) (.node 4912 (.leaf ⟨4904,2,0x22d52182840330080c8a54460a100c8010322150182840170080c8753c60a1005802032194e182840150040c7a878e0a01a381e031e61d3028068d0360c73864e0a00d2c0b03⟩) (.leaf ⟨4912,2,0x2956918284d5600a0ca35a060a1354c05032896718284d5200c0c0006d63a1067c010c0509658e840f7004181125163a1036c02060409358e840da004188d54c60a1013c0103⟩)))) (.node 4952 (.node 4936 (.node 4928 (.leaf ⟨4920,2,0x2c57738284dfb0200cb05d8e0a137e805832bd7530284df90080cad5bc60a1363c01032ad6e18284d7300a0caa5b460a135c801032a16c18284d6f00c0ca65a860a1355c0383⟩) (.leaf ⟨4928,2,0xdccb59e84ec300a183632966a13b0801063058138284ea30160cc0600e0a13a8804032fd7f30284ea10060cb65e9c0a1385802032d17938284dff00e0cb35e0e0a137f80283⟩)) (.node 4944 (.leaf ⟨4936,2,0x3662a382851ea0420cd88a4c0a147a408037e2285028515f04c0df789d40a1457809833598b3028515d0080cd1898e0a1450c158334225382851420420ccf890c0a145040803⟩) (.leaf ⟨4944,2,0x4363738285e8204a0d0b8d8e0a179fc1a0342a3538285e7e03c0ce5644c0a14ab4020338990382852920140ce163cc0a14a44028337d8e3028520500c0cda8ace0a147ac1483⟩))) (.node 4968 (.node 4960 (.leaf ⟨4952,2,0x4623f38285f2b0980d178f8e0a17ca819034563d38285f270d20d148f0e0a17c98228344e3b30285f2503a0e0e8e940a17a7c15038363950285e9e0260d0e8e0e0a17a0c1c83⟩) (.leaf ⟨4960,2,0x5024f38286fae0ba0d2e930e0a18c583f834b64b302863150720d27928e0a189bc3f8349a493828626e0b00d25920c0a189b4138347e4438285fd306e0d1e90ce0a17f481283⟩)) (.node 4976 (.leaf ⟨4968,2,0x5add24828aa170080d66741c0a2a7e80203589cf3828a9df0200d61738e0a2a7780583565cc1828a95300c0d5572860a2a4dc0503551c91828a93600c0d41940e0a1bebc4b03⟩) (.leaf ⟨4976,2,0x8ba575028ba7f0420d9895940a2e9f80603652553828ba6306e0d93950e0a2e9880f033018059e8ab4b01018bf5fd66a2ad2801865c5d43828aa870160d7074ce0a2aa180403⟩)))))
noncomputable def codeBlock40 : CodeTree :=
(.node 5040 (.node 5009 (.node 4993 (.node 4992 (.leaf ⟨4984,2,0x6e6643828cc361560db598ce0a32e3c3d836d2623828cb8e07e0d9f974e0a2eecc3a0367a5c3828bbb20980e34969c0a2ec98120366a593828bb0b0e20d99960e0a2ec282303⟩) (.leaf ⟨4992,2,0x1ba994e0a330dc9383⟩)) (.node 5001 (.leaf ⟨4993,3,0xc8c7608c0a13af802870b8bc5f860a138dc01870acba5f460a1386c03870a8b95f060a13868018709cb75ec60a1385c0607035f03a8c09fd89804870283b338609fc8dc03870243a334609fc8d80187⟩) (.leaf ⟨5001,3,0x2896774460a2a7ec06071ae13904e0a17d1c24071aa12900c0a17d18100713e07648c0a14ab8098711a008b4e0a1481c1a87115ff8b0c0a148180e070243a33563a13b7c018e0ccc860ce0a13afc0687⟩))) (.node 5024 (.node 5016 (.leaf ⟨5009,3,0x4523c97ce0a2ef3c3c8744e3b978c0a2ef381a8742a3596ce0a2ec9c2b870c8c760966a2ad9c028e2d97a75dc0a2aafc02872c176758e0a2aa8c06872bd75754c0a2aa880287⟩) (.leaf ⟨5016,1,0x58e0a6bdc0008105060a6bb98010104c60a6bb94008104460a6bb28010104060a6bb24010103c60a6bb20008101ce0a55b540101018e0a55b500081⟩)) (.node 5032 (.leaf ⟨5024,1,0x7d40a6cb500081078e0a6cae80101074e0a6cae40101070e0a6cae0008100da7a6c0d00082001a3a6be300082060e0a6bdc8010105ce0a6bdc40101⟩) (.leaf ⟨5032,1,0xb060a6f09801010ac60a6f09400810a460a6f02801810a060a6f024010109140a6db14018108d40a6db10008108540a6cb58028108140a6cb540201⟩)))) (.node 5072 (.node 5056 (.node 5048 (.leaf ⟨5040,1,0xe4e0a6f56401010e0e0a6f55403010dce0a6f55001010d8e0a6f53c00810d4a0a6f52800810cce0a6f2c802010c8e0a6f2c401810b8e0a6f29c0081⟩) (.leaf ⟨5048,1,0x10ce0a6ffec0181108e0a6ffe80201104e0a6ffe40181100e0a6ffe000810f8e0a6ffd803810f4e0a6ffd402810f0e0a6ffd001010e8e0a6f5680181⟩)) (.node 5064 (.leaf ⟨5056,1,0x130e0a702800081128e0a702740581124e0a702700201120a0a70248008111d40a7005c030111940a70058038111540a70054020111140a700500081⟩) (.leaf ⟨5064,1,0x154e0a70fa40101150e0a70fa0008114ce0a70f980381148e0a70f940301144e0a70f90010113ce0a7028c0181138e0a702880201134e0a702840181⟩))) (.node 5088 (.node 5080 (.leaf ⟨5072,1,0x174e0a727c4018117060a7252c018116c60a72528018116860a72524010116540a71018040116140a71014028115d40a710100081158e0a70fa80181⟩) (.leaf ⟨5080,1,0x194e0a72ccc0081190a0a72cb8008118ce0a72a6c0281188e0a72a680281184e0a72a640181180e0a72a2c008117ce0a727cc0281178e0a727c80281⟩)) (.node 5096 (.leaf ⟨5088,1,0x1c0a0a739d800811bce0a7378c03811b8e0a7378803811b4e0a7378402011b0e0a7374c00811ace0a734ec02811a8e0a734e802811a4e0a734e40181⟩) (.leaf ⟨5096,1,0x1e8e0a7474401811e4a0a746f800811e0e0a744ac02811dce0a744a802811d8e0a744a401811cce0a73a2802811c8e0a73a2401811c4e0a739ec0101⟩)))))
noncomputable def codeBlock41 : CodeTree :=
(.node 5168 (.node 5136 (.node 5120 (.node 5112 (.leaf ⟨5104,1,0x20860a82ab8010120460a82ab4010120060a82ab000811fce0a76c8c05011f8e0a76c8804011f4e0a769ec03011f0e0a769e802811ece0a747480281⟩) (.leaf ⟨5112,1,0x228e0a82d540101224e0a82d50008122060a82b9c010121c60a82b98008121860a82b2c010121460a82b28010121060a82b24008120c60a82abc0101⟩)) (.node 5128 (.leaf ⟨5120,1,0x244e0a83a70008100da7a833700084001a3a830d00084059a7a83060008204da3a82e34008203da3a82dc00082230e0a82d5c010122ce0a82d580101⟩) (.leaf ⟨5128,1,0x7daaa83df0008226140a83b58020125d40a83b54008125940a83ae8030125540a83ae4020125140a83ae0008124ce0a83a780101248e0a83a740101⟩))) (.node 5152 (.node 5144 (.leaf ⟨5136,1,0x29060a86028010128c60a86024008128460a86018008128060a85fbc018127c60a85fb8018127860a85fb4010127060a85fa8010126c60a85fa40081⟩) (.leaf ⟨5144,1,0x2b4e0a8625c02012b0e0a8625802012ace0a8625401812a4e0a8624804012a0e0a86244028129c60a8609c010129860a86098008129460a8602c0181⟩)) (.node 5160 (.leaf ⟨5152,1,0x2da20a8652c00812d4e0a864fc01812d0e0a864f801812cce0a864f401012c4e0a864e804012c0e0a864e403012bca0a864ac00810ada3a863340082⟩) (.leaf ⟨5160,1,0x304e0a86f7c0201300e0a86f7802012fce0a86f7401812f8e0a86f6c04012f4e0a86f6804012f0e0a86f6402812ece0a86f6001012dd80a867cc0081⟩)))) (.node 5200 (.node 5184 (.node 5176 (.leaf ⟨5168,1,0x32540a87054008132140a86fec048131d40a86fe8040131940a86fe4020131540a86fdc068131140a86fd8058130d40a86fd4028130940a86fd00081⟩) (.leaf ⟨5176,1,0x344e0a872180201340e0a87214018133ce0a8720c0701338e0a872080781334e0a872040581330e0a87200020132d40a8705c038132940a870580201⟩)) (.node 5192 (.leaf ⟨5184,1,0x36ce0a87f280401368e0a87f240301364e0a87f20010135ca0a874d80081358e0a874a80381354e0a874a40281350e0a874a00101348e0a8721c0201⟩) (.leaf ⟨5192,1,0x39060a894bc020138c60a894b80181384e0a881c80381380e0a881c4028137ce0a881c0010137940a87f980b0137540a87f94060137140a87f900181⟩))) (.node 5216 (.node 5208 (.leaf ⟨5200,1,0x3b0e0a899fc03013ace0a899f802813a8e0a899d807013a4e0a899d404013a0e0a8975c030139ce0a89758028139860a8952c018139460a895280101⟩) (.leaf ⟨5208,1,0x3d0e0a8a45401013ce20a89cbc00813c8e0a89c9c02013c4e0a89c9801813c0e0a89c7808013bce0a89c7405013b8e0a89c7001813b4a0a89c3c0081⟩)) (.node 5224 (.leaf ⟨5216,1,0x3f540a8a4d805813f140a8a4d402813ece0a8a47c03013e8e0a8a47802813e4e0a8a46c05813e0e0a8a46804813dce0a8a46402813d4e0a8a4580281⟩) (.leaf ⟨5224,1,0x418e0a8a7080b01414e0a8a704068140ce0a8a6f80b81408e0a8a6f40601404e0a8a6cc008140140a8a4ec05813fd40a8a4e804013f940a8a4dc0781⟩)))))
noncomputable def codeBlock42 : CodeTree :=
(.node 5296 (.node 5264 (.node 5248 (.node 5240 (.leaf ⟨5232,1,0x438e0a8a9ac0c01434e0a8a9a80b01430e0a8a9a4068142ce0a8a96c0281428a0a8a95c0081424e0a8a71c0401420e0a8a718038141ce0a8a70c0c81⟩) (.leaf ⟨5240,1,0x458e0a8b4180701454e0a8b4140401450e0a8b410018144ce0a8ac0c0181448a0a8abf8010144620a8a9dc0101440e0a8a9bc030143ce0a8a9b80281⟩)) (.node 5256 (.leaf ⟨5248,1,0x478a0a8b67c008147540a8b49c100147140a8b4980c8146d40a8b4940601468e0a8b42c0701464e0a8b4280601460e0a8b424038145ce0a8b41c0881⟩) (.leaf ⟨5256,1,0x498e0a8b9640301494a0a8b9180101490e0a8b6cc0c0148ce0a8b6c80b01488e0a8b6c40681484e0a8b6b81281480e0a8b6b40b8147ce0a8b6b00381⟩))) (.node 5280 (.node 5272 (.leaf ⟨5264,1,0x4b8e0a8dc0c10014b4e0a8dc080c014b0e0a8d96c06014ace0a8d96804814a8e0a8c3d808014a4e0a8c3d405014a0e0a8c3d0018149ce0a8b9680501⟩) (.leaf ⟨5272,1,0x4e0e0a8ebcc13814dce0a8ebc80f014d8e0a8eb7c00814d4e0a8e92c09014d0e0a8e92806814c4e0a8deac13814c0e0a8dea80f014bce0a8de5c0081⟩)) (.node 5288 (.leaf ⟨5280,1,0x21da3a99e380082211a3a99dc400824f860a99b9c00814f460a99b2c01014f060a99b2800814ec60a99abc01014e860a99ab801014e460a99ab40081⟩) (.leaf ⟨5288,1,0x52860a9cfac010152460a9cfa8008152060a9cf4c018151c60a9cf48018151860a9cf3c018151460a9cf38010151060a9cf34008104da3a9a0d40084⟩)))) (.node 5328 (.node 5312 (.node 5304 (.leaf ⟨5296,1,0x548e0a9d1d80401544e0a9d1d4028154060a9d09c008153c60a9d02c010153860a9d028008153460a9d01c008153060a9cfbc018152c60a9cfb80101⟩) (.leaf ⟨5304,1,0x56ce0a9d4880181568e0a9d47c0481564e0a9d4780401560e0a9d4740301299a3a9d3380082554e0a9d1ec0201550e0a9d1e8020154ce0a9d1dc0481⟩)) (.node 5320 (.leaf ⟨5312,1,0x59d40a9dfd4008159940a9df6c080159540a9df68058159140a9df64028158ce0a9defc0481588e0a9def80401584e0a9def40281570e0a9d48c0181⟩) (.leaf ⟨5320,1,0x5bce0aa13e401015b8e0a9e43803815b4e0a9e43402815b0e0a9e19c08015ace0a9e19807815a8e0a9e19405815a540a9dfdc05815a140a9dfd80281⟩))) (.node 5344 (.node 5336 (.leaf ⟨5328,1,0x5dd40aa146805815d940aa145c05815d540aa145802815d140aa145400815cce0aa13fc06015c8e0aa13f804815c4e0aa13ec04815c0e0aa13e80281⟩) (.leaf ⟨5336,1,0x5fce0aa169c0d815f8e0aa16980b015f4e0aa168c10815f0e0aa16880c015ece0aa168406015e940aa14dc05815e540aa14d802815e140aa146c0901⟩)) (.node 5352 (.leaf ⟨5344,1,0x620e0aa1bd8040161ca0aa1b7c010161a20aa195c0081614e0aa193c0d01610e0aa19380b0160ce0aa192c1801608e0aa19281381604e0aa19240b81⟩) (.leaf ⟨5352,1,0x644e0aa26440b8164140aa241c130163d40aa24180c0163940aa24140501634e0aa23ac0a01630e0aa23a8078162ce0aa23a40401624e0aa1bdc0501⟩)))))
noncomputable def codeBlock43 : CodeTree :=
(.node 5424 (.node 5392 (.node 5376 (.node 5368 (.leaf ⟨5360,1,0x664e0aa43940701660e0aa40fc0f0165ce0aa40f80a81658e0aa40f40581654e0aa28e81281650e0aa28e40b0164ce0aa264c1801648e0aa26481381⟩) (.leaf ⟨5368,1,0x68540aa591c140168140aa59180c0167ce0aa58ac0b81678e0aa58a80801674e0aa589c0781670e0aa5898040166ce0aa58940181668e0aa43980c81⟩)) (.node 5384 (.leaf ⟨5376,1,0x6a4e0aa5dec2d816a0e0aa5de8228169ce0aa5d9c0181698e0aa5b4c2201694e0aa5b481801690e0aa5b3c1f0168ce0aa5b381481688e0aa5b340981⟩) (.leaf ⟨5384,1,0x6c460ab3fac00816c060ab3f3c01016bc60ab3f3800816b8e0aa6af820816b4e0aa6af411816b0e0aa685c0f016ace0aa68580a816a8e0aa68540581⟩))) (.node 5408 (.node 5400 (.leaf ⟨5392,1,0x6ece0ab861c11016e8e0ab86180c016e540ab845c02816e140ab845800816dd40ab83ec05816d940ab83e802816d4e0ab837c04816d0e0ab83780281⟩) (.leaf ⟨5400,1,0x70ce0abcacc2181708e0abcac8150170540abc89c0c0170140abc89805016fce0abc82c08016f8e0abc82804016f4e0ab88bc19016f0e0ab88b81381⟩)) (.node 5416 (.leaf ⟨5408,1,0x72ce0ac0f7c3101728e0ac0f781d81724e0ac0cdc0b01720e0ac0cd8058171ce0abe81c1581718e0abe8180e01714e0abcd6c3e81710e0abcd682a81⟩) (.leaf ⟨5416,2,0x29d21829bcce00e0c0974460a6f3340203021d03829b37e00c0c0773ce0a6cdf40303018223829b37c0040c04068e0a6c0d40183009cd1829af8e00a0c0173060a6be340203⟩)))) (.node 5456 (.node 5440 (.node 5432 (.leaf ⟨5424,2,0x55da182a0b8f00a0c1476460a82e380203049d8182a0b7300a0c1175c60a82dc80303041d6182a0b710080c0e754e0a702f80783035d43829c0bd0120c0c140e0a702f00103⟩) (.leaf ⟨5432,2,0x75dd382a0f6100c0c1c264e0a83d8001030101a69ea0cdd00619ce772c0a830dc0303005cc68ea0c35008181923ce0a8306c01830608e382a0c1a0080c17234e0a830640183⟩)) (.node 5448 (.leaf ⟨5440,2,0xa5e5182a18b20100c2879060a862c40203099e2182a18ae0100c252b860a862b401830182269ea1024004182178140a83df80603081df502a0f7d00c0c1e778e0a83d880403⟩) (.leaf ⟨5448,2,0xd1ee382a195b0140c337b4e0a8656804830c9ec382a195900a0c307a8e0a8655809030bde9382a19550120c2d7a060a8633c03830b1e7182a18ce0080c2a79860a862cc0483⟩))) (.node 5472 (.node 5464 (.leaf ⟨5456,2,0xfdf1382a1c9f0500c3e7c0e0a8727813830f5ef382a1c9d02a0c3c34ce0a8727002830ecba382a1a0300a0c3a2e4e0a8680802830e4b8382a1a010060c09745a3a865d40206⟩) (.leaf ⟨5464,2,0x129f8382a1d450360c49360e0a87510038311df7502a1cbf02c0c467d940a872f80803115f5502a1cbd00c0c437d0e0a8728c0903109f3382a1ca20220c417c8e0a872840483⟩)) (.node 5480 (.leaf ⟨5472,2,0x16e00182a25f20100c537fce0a882381703149fe382a208d0380c51388e0a88230038313dfc382a1d4b0180c4e7ece0a875280603135fa382a1d4900e0c4b7e4e0a875181683⟩) (.leaf ⟨5480,2,0x1a208382a29df0720c6781ce0a8a778160319a06382a29dd02a0c63814e0a89d0c068318a04382a27420140c5f80ce0a89a6c078317a02382a269a0160c5c80460a897cc0583⟩)))))
noncomputable def codeBlock44 : CodeTree :=
(.node 5552 (.node 5520 (.node 5504 (.node 5496 (.leaf ⟨5488,2,0x20a10182a675600c0c8183c60a99d5402031d60e382a2dce08e0c74834e0a8b73411031be0c382a2a8b03a0c6e82ce0a8aa280b031ae0a382a29e30360c6a824e0a8a7880a03⟩) (.leaf ⟨5496,2,0x41d668ea6819008188c504e0a99ffc020322d40382a67fe0080c8a4fce0a99ff4018322214182a678f0080c8684c60a99dcc030321612182a67720080c8384460a99d5c0303⟩)) (.node 5512 (.leaf ⟨5504,2,0x27e1b182a74960100c9d86860a9d24c068327219182a74920100c9b55860a9d24401830101a69ea69850063001731a3a9a374020c05c8d69ea68c10061814765a3a9a0d80206⟩) (.leaf ⟨5512,2,0x2a622382a753a0260ca8884e0a9d4e4048329e20182a74cf0080ca587c60a9d2cc04032921e182a74b20080ca287460a9d2bc040328557182a74ae0060ca087060a9d25c0503⟩))) (.node 5536 (.node 5528 (.leaf ⟨5520,2,0x2ca29382a75e30260cb18a0e0a9d78808032c227382a75e10120c2c79da3a9d5d80206094ae68ea755500618ad894e0a9d4fc05832b224382a753e0120caa88ce0a9d4ec0c03⟩) (.leaf ⟨5528,2,0x31230502a789e03c0cc38bd40a9e27404832fa2e382a78830660cbd8b4e0a9e20814832f22c382a788102a0c2f7a5a7a9d7f404862d55e382a75e700c0cb4574e0a9d7980283⟩)) (.node 5544 (.leaf ⟨5536,2,0x3d639382a85be0460cf4600e0aa16f4068335a37382a79d20220cd58d8e0a9e744050333e34382a792b06e0cce8cce0a9e4a8180333632382a79290360cc58c540a9e27c1983⟩) (.leaf ⟨5544,2,0x41241382a866710a0d03900e0aa19982e0340a3f382a86650520cfe8f940aa177c1c833f63d502a85de03c0cf98f0e0aa170c22033e23b382a85c205c0cf68e8e0aa16fc1e03⟩)))) (.node 5584 (.node 5568 (.node 5560 (.leaf ⟨5552,2,0x45e48382a89af1200d1691ce0aa26b8330345646382a89ad05e0d0e914e0aa1c4c278343644382a87120760d0a628a0aa1bfc038341e43382a866b0ca0d06908e0aa19a82403⟩) (.leaf ⟨5560,2,0x52a4f182ad0930100d496c860ab4248018351a4e182ad07701a0d4593460ab41d804034ce4c382a96ef1540d3292ce0aa5bb836034864a382a8a561480d20924e0aa29542803⟩)) (.node 5576 (.leaf ⟨5568,2,0x5c659382ae1a30800d70960e0ab8688118356a55382ad1c70280d59950e0ab471808032855768ead1560061953944e0ab447c0c8354a50382ad11e0260d4d6cc60ab42bc0183⟩) (.leaf ⟨5576,2,0x67662382af2cf1140d9c984e0abcb38238360e60382ae2f31480d8297ce0ab8bc839835f65d382ae24b1240d7c970e0ab89282f035da5b502ae1bf0580d7596940ab86f80883⟩))) (.node 5594 (.node 5586 (.leaf ⟨5584,2,0x69264382af3772ca0da398ce0abcdd86a03⟩) (.leaf ⟨5586,3,0x39d599ce0a875980c07035d47f4e0a87594058702dd399860a865dc0687029d299460a865d80507021d0784e0a84098050701dcf268e0a8409403870141b240e0a833780207009cd76c60a830d80387⟩)) (.node 5602 (.leaf ⟨5594,3,0x141b241a7a9a618020e739dc862c0a9a37c0407009cd76da3a9a378038e0648f50ce0a9a30c02870608e508e0a9a3080287055da85c60a9a0dc0387049d885860a9a06c0487045d785460a9a0680407⟩) (.leaf ⟨5602,3,0xcded8a8e0a9d80805870c5eb9b4e0a9d7fc10070c1ea9b0e0a9d7f80b870b5e89ac60a9d5dc05070a9e69a860a9d56c08070a5e59a460a9d568058709de39a060a9d55c0b87099e289860a9d5580607⟩)))))
noncomputable def codeBlock45 : CodeTree :=
(.node 5669 (.node 5637 (.node 5626 (.node 5618 (.leaf ⟨5610,3,0x129f88e0e0a9e7b40f870fdf19c0e0a9e51c2e870f9f09bce0a9e51821870f5ef8d4e0a9e5140d870ecba580e0a9daac03870e8b957ce0a9daa80307029d2995a3a9d878050e0d1ee8ace0a9d80c0787⟩) (.leaf ⟨5618,3,0x2aa239d8e0ab478c12872a6229d4e0ab47880c0728a1d94c60ab455c06072761a9d060ab44ec0c872721994860ab44e806071a2089cce0aa1a1c408719e079c8e0aa1a18260712df99c4e0a9e7b82007⟩)) (.node 5634 (.leaf ⟨5626,3,0x412419ece0ab8c3c7f0740e409e8e0ab8c3848873da3a9e4e0ab899c49873d639978e0ab899823870c1ea9b1a7ab4a980b8e2ca2995ce0ab4a2c0d872c628958e0ab4a280987099e2899a3ab47f8060e⟩) (.leaf ⟨5634,4,0x317ae6d9e0e0ab4a9c128f09de39a277182ad1ff0383c0b74e669b860a9d87c080f⟩))) (.node 5653 (.node 5645 (.leaf ⟨5637,0,0x59ebf8f10000167afe3c0000059ebeb0a0000167afac24000059ebeb080000167af9f04000059ebe7c0000024aaf9a300000⟩) (.leaf ⟨5645,0,0x92ac52d8000024ab119f0000092ac428d000024ab109c0000059ebfc3a0000167aff0e4000059ebfc380000167afe3c80000⟩)) (.node 5661 (.leaf ⟨5653,0,0x59ec57560000167b15d54000059ec57540000167b15358000059ec54d50000167b15038000059ec540d0000167b150300000⟩) (.leaf ⟨5661,0,0x59ec65e50000167b194fc000059ec653e0000167b194f400006cec61fe0000167b187dc000059ec61f60000167b187d40000⟩)))) (.node 5694 (.node 5685 (.node 5677 (.leaf ⟨5669,0,0x92acaed9000012ab2ae44000092ac9e8e000024ab279c4000059ec73270000167b1cc9800006cec72660000167b197980000⟩) (.leaf ⟨5677,0,0x6ced2aeb000012ab41e4800006ceccf0a00001b3b3391c000059ecce430000167b3390800006cecc1ea00001b3b2f77c0000⟩)) (.node 5686 (.leaf ⟨5685,0,0x12db4ac2c0000⟩) (.leaf ⟨5686,1,0x1c41af5ac0008101841af5898010101441af5894008101041af5828010100c41af5824010100841af58200081005e1adf8540101001e1adf8500081⟩))) (.node 5710 (.node 5702 (.leaf ⟨5694,1,0x41e1af6854020103de1af68500081039e1af67e80101035e1af67e40101031e1af67e0008164041af5b34020102841af5b30008102041af5ac40101⟩) (.leaf ⟨5702,1,0x6841af8fc8020106441af8fc4018106041af8f9c008105c41af8d98010105841af8d94008105441af8d28018105041af8d240101045e1af68580281⟩)) (.node 5718 (.leaf ⟨5710,1,0x1942af9a38010201542af9a34008200ce2af99c40102008e2af99c0008207841af9254030107441af9250010165c41af9038038165841af90340201⟩) (.leaf ⟨5718,1,0xa1e1af9d50008109de1af9cec0181099e1af9ce80201095e1af9ce40181091e1af9ce00081024e2af9c680102020e2af9c64010201ce2af9c600082⟩)))))
noncomputable def codeBlock46 : CodeTree :=
(.node 5790 (.node 5758 (.node 5742 (.node 5734 (.leaf ⟨5726,1,0x661e1af9ff001010c5e1af9f8802010c1e1af9f8401810bde1af9f8000810b261af9f4800810ade1af9d5c03010a9e1af9d5803810a5e1af9d540201⟩) (.leaf ⟨5734,1,0x45eaafa9f80282041eaafa9f4020203deaafa9f00082039e7afa9880102035e7afa9840102031e7afa9800082669e1af9ff80781665e1af9ff40481⟩)) (.node 5750 (.leaf ⟨5742,1,0x4deaafb9b40182049eaafb9b000820ede1afad1804010e9e1afad1402810e5e1afad1000810e1e1afaca801810dde1afaca401010d9e1afaca00081⟩) (.leaf ⟨5750,1,0x68e2afd1680202064e2afd1640182060e2afd13c0082054e2afcec80182050e2afcec401020f841afc22c01810f441afc22801810f041afc2240101⟩))) (.node 5774 (.node 5766 (.leaf ⟨5758,1,0x12d81afd44c0081080e2afd408018207ce2afd4040102070e2afd3dc008206ce2afd3c80082129e1afd1ec0281125e1afd1e80281121e1afd1e40181⟩) (.leaf ⟨5766,1,0xb267afe0e8008209de7afde8c0182099e7afde880202095e7afde840182091e7afde800082139e1afd48c0381135e1afd4880381131e1afd4840201⟩)) (.node 5782 (.leaf ⟨5774,1,0x15981afe3f80081155e1afe1ac0281151e1afe1a8028114de1afe1a401810c9e7afe12c01820c5e7afe12802020c1e7afe12401820bde7afe1200082⟩) (.leaf ⟨5782,1,0xf8e2b003cc01820f4e2b003c801820f0e2b003c401020e1e7afee4801820dde7afee4401020d9e7afee400082161e1afe448028115de1afe4440181⟩)))) (.node 5822 (.node 5806 (.node 5798 (.leaf ⟨5790,1,0x125e7b013880282121e7b013840182060e2b012dc0084169e1b006ec0301165e1b006e80281104e2b0066c0282100e2b0066802820fce2b006640182⟩) (.leaf ⟨5798,1,0x14187b0188c010213e67b018780082135e7b016280382131e7b01624020212d87b015ec0082070e2b0157c008406ce2b015680084129e7b0138c0282⟩)) (.node 5814 (.leaf ⟨5806,1,0x10ce2b04aa40184108e2b04a6c0084169e7b0488c0302165e7b048880282104e2b0480c0284100e2b0480802840fce2b0480401840b267b022880084⟩) (.leaf ⟨5814,1,0x129e7b0552c0284125e7b055280284121e7b055240184060e2b0547c0088171e7b04b2c050216de7b04b280402114e2b04aac0284110e2b04aa80284⟩))) (.node 5838 (.node 5830 (.leaf ⟨5822,1,0x149e7b05a680284145e7b05a64018413e67b05a180084139e7b057cc0384135e7b057c80384131e7b057c40204070e2b0571c008806ce2b057080088⟩) (.leaf ⟨5830,1,0x18841b0c828010118441b0c824008117c41b0c7b8010117841b0c7b4010117441b0c7b0008111ce2b08eac0088118e2b08e980088108e2b08c0c0088⟩)) (.node 5846 (.leaf ⟨5838,1,0x67841b0cb3802011ac41b0cb34008167041b0cac8030166c41b0cac402011a841b0cac0008119441b0c89c010119041b0c898008118c41b0c82c0101⟩) (.leaf ⟨5846,1,0x1f041b0fcbc01811ec41b0fcb801811e841b0fcb401011d9e1b0d85802011d5e1b0d85400811d1e1b0d7e803011cde1b0d7e402011c9e1b0d7e00081⟩)))))
noncomputable def codeBlock47 : CodeTree :=
(.node 5918 (.node 5886 (.node 5870 (.node 5862 (.leaf ⟨5854,1,0x21041b0ff48040120c41b0ff44028120841b0fd9c010120441b0fd98008120041b0fd2c01811fc41b0fd2801011f841b0fd2400811f441b0fd180081⟩) (.leaf ⟨5862,1,0x6c041b0ffcc04816bc41b0ffc804016b841b0ffc402016b441b0ffb804016b041b0ffb4018121c41b0ff5c020121841b0ff58020121441b0ff540181⟩)) (.node 5878 (.leaf ⟨5870,1,0x18542b109c40082180e2b1095c010217ce2b109580102178e2b109540102174e2b1095000826c841b1003c03816c441b10038020122041b100340081⟩) (.leaf ⟨5878,1,0x259e1b10c780201255e1b10c7401811a0e2b10bf8010219ce2b10bf40102198e2b10bf0008219542b10a3c010219142b10a38008218942b109c80102⟩))) (.node 5902 (.node 5894 (.leaf ⟨5886,1,0x285e1b10d5c0381281e1b10d58020127de1b10d540081279e1b10cec0481275e1b10ce80401271e1b10ce4020126241b10cd0008125de1b10c7c0201⟩) (.leaf ⟨5894,1,0x1c1e7b1191401021bde7b119100082711e1b10ff8080170de1b10ff40301705e1b10f880881701e1b10f84048129de1b10f180201299e1b10f140181⟩)) (.node 5910 (.leaf ⟨5902,1,0x2e041b1322801012dc41b131bc02012d841b131b801811d9eab119f802021d5eab119f400821d1eab1198803021cdeab1198402021c5e7b119180102⟩) (.leaf ⟨5910,1,0x1e4e2b13e4801021e0e2b13e44008230c41b13978080130841b13974050130441b1397001812f441b136d807012f041b136d404012e441b1322c0181⟩)))) (.node 5950 (.node 5934 (.node 5926 (.leaf ⟨5918,1,0x218e2b140f80202214e2b140f4018220142b13ecc01821fd42b13ec801021f942b13ec400821f0e2b13e5c01821ece2b13e5801821e8e2b13e540102⟩) (.leaf ⟨5926,1,0x22ce2b143880402228e2b143840302224e2b1434c0082349e1b141ec0581345e1b141e80401335e1b1417c0301331e1b14178028121ce2b140fc0202⟩)) (.node 5942 (.leaf ⟨5934,1,0x174e2b14af00084765e1b1448c0d81761e1b144880a01369e1b1441c0401365e1b144180381238e2b1439c0182234e2b143980182230e2b143940102⟩) (.leaf ⟨5942,1,0x19ce2b14d940104198e2b14d90008418d42b14b6c010418942b14b68010418542b14b640084180e2b14afc010417ce2b14af80104178e2b14af40104⟩))) (.node 5966 (.node 5958 (.leaf ⟨5950,1,0x275eab14e880402271eab14e8402022624ab14e70008225de7b14e1c0202259e7b14e180202255e7b14e1401821a4e2b14d9c01041a0e2b14d980104⟩) (.leaf ⟨5958,1,0x2a567b1534001022a1e7b150bc020229de7b150b80202299e7b150b40182285eab14efc0382281eab14ef8020227deab14ef40082279eab14e8c0482⟩)) (.node 5974 (.leaf ⟨5966,1,0x1cdeab15b2402041c9eab15b2000841c5e7b15ab801041c1e7b15ab401041bde7b15ab000842b1b3b1537800822ad67b1534803822a967b153440282⟩) (.leaf ⟨5974,1,0x2e542b173cc01822e142b173c801022d567b1606803822d167b1606402822cd67b1606001021d9eab15b9802041d5eab15b9400841d1eab15b280304⟩)))))
noncomputable def codeBlock48 : CodeTree :=
(.node 6046 (.node 6014 (.node 5998 (.node 5990 (.leaf ⟨5982,1,0x21ce2b1829c0204218e2b182980204214e2b1829401841f0e2b17ffc01841ece2b17ff801841e8e2b17ff401042ece2b175fc03022e8e2b175f80282⟩) (.leaf ⟨5990,1,0x238e2b1853c0184234e2b185380184230e2b185340104224e2b184ec0084349eab1838c0582345eab183880402335e7b1831c0302331e7b183180282⟩)) (.node 6006 (.leaf ⟨5998,1,0x25de7b18fbc0204259e7b18fb80204255e7b18fb40184385e7b1885c0302381e7b18858028236e67b187fc0082369e7b185bc0402365e7b185b80382⟩) (.leaf ⟨6006,1,0x3bd87b1951c00822b1b3b1951800842a1e7b1925c020429de7b192580204299e7b192540184279eab1902c0484275eab190280404271eab190240204⟩))) (.node 6030 (.node 6022 (.leaf ⟨6014,1,0x331e7b1c4b802842fce2b1ba3c03042f8e2b1ba3802842dce2b1b4fc02042d8e2b1b4f801843e167b1980805023dd67b1980403023d9c7b197b80102⟩) (.leaf ⟨6022,1,0x391c7b1cc4c018438e67b1cc380104385e7b1c9fc0304381e7b1c9f80284369e7b1c75c0404365e7b1c7580384224e2b1c68c0088335e7b1c4bc0304⟩)) (.node 6038 (.leaf ⟨6030,1,0x42c41b23828008142441b237b8010142041b237b40081314e2b1fe7c0208310e2b1fe780188300e2b1fe1c00882ece2b1f93c03082e8e2b1f9380288⟩) (.leaf ⟨6038,1,0x44c41b26c3c018144841b26c38010144441b26c34008143c41b23b38008178441b23ac8020143841b23ac4008143441b2389c008143041b2382c0101⟩)))) (.node 6078 (.node 6062 (.node 6054 (.leaf ⟨6046,1,0x47441b26d9c008147041b26d2c010146c41b26d28008146841b26d1c008146441b26cbc018146041b26cb8010145441b26c4c018145041b26c480181⟩) (.leaf ⟨6054,1,0x7cc41b26fc802017c841b26fbc04017c441b26fb801817c041b26f5c05017bc41b26f5804017b841b26f4c06817b441b26f4804017b041b26f440181⟩)) (.node 6070 (.leaf ⟨6062,1,0x43542b27a3c008242d42b279c8008242942b2795c010242542b27958010242142b2795400827d441b2703c020148c41b2703800817d041b26fcc0401⟩) (.leaf ⟨6070,1,0x45d42b2ae4c010245942b2ae480082454e2b2adec0182450e2b2ade8018244ce2b2addc0182448e2b2add80102444e2b2add400824be41b27cd40081⟩))) (.node 6094 (.node 6086 (.leaf ⟨6078,1,0x484e2b2b0880202480e2b2b07c048247ce2b2b0780402478e2b2b074028247142b2aecc010246d42b2aec8008246542b2ae5c018246142b2ae580102⟩) (.leaf ⟨6086,1,0x4be4ab2be74008243142b2bb6c010442d42b2bb68008442942b2bafc010442542b2baf8010442142b2baf400844f121b2b1540081488e2b2b08c0202⟩)) (.node 6102 (.leaf ⟨6094,1,0x46142b2eff80104454e2b2ef8c0184450e2b2ef88018458041b2e0980c8157c41b2e094070157841b2ddfc0f0157441b2ddf80a8157041b2ddf40581⟩) (.leaf ⟨6102,1,0x494e2b2f4b80404490e2b2f4b40304488e2b2f22c0204484e2b2f2280204480e2b2f21c048447ce2b2f2180404478e2b2f214028446542b2effc0184⟩)))))
noncomputable def codeBlock49 : CodeTree :=
(.node 6167 (.node 6135 (.node 6126 (.node 6118 (.leaf ⟨6110,1,0x488e2b333cc0208484e2b333c802084d967b3047803844d567b304740284535b3b2f7fc00824a0e2b2f4cc018449ce2b2f4c80184498e2b2f4bc0484⟩) (.leaf ⟨6118,1,0x5d841b3dc3c01015d441b3dc38008154167b33c1c050453d67b33c18040453a67b33bbc0104535b3b3399c00844a0e2b3366c018849ce2b336680188⟩)) (.node 6134 (.leaf ⟨6126,1,0x62841b485180e015f121b4215800815dd42b41e4c00825d942b41ddc01025d542b41dd800828a041b3dfbc018189c41b3df4c040189841b3df480181⟩) (.leaf ⟨6134,1,0x62c41b4851c1581⟩))) (.node 6151 (.node 6143 (.leaf ⟨6135,2,0x65435786beb2601a0d940d1e1afac94060364c33786beb240080d920b841af9f74070302c2d106be7dc00a0d9108c41af9cd8060364022106be7350120c0a08441af9cd00183⟩) (.leaf ⟨6143,2,0x1b0a2106c43c000a0d9f26c41b10cdc09036789a106c433601e0c6b26441b10cd4030367494106c431b01a0d9c24c41b10c68070366c92106c43190120c6a24441b10c600183⟩)) (.node 6159 (.leaf ⟨6151,2,0x6a0af786c470a0200da72b9e1b11c240603698ad786c47080080e3a6f841b10f78170368dbd106c43dd0320c6d6f041b10f700303684a4106c43c20260da028c41b10f040703⟩) (.leaf ⟨6159,2,0x6c0cb106c505b0280daf32841b1416808836b8c9106c50590120dad32041b1415806836b0c7106c505500a0daa2c9e1b11c9811036a4b1786c47250240c772c1e1b11c900203⟩)))) (.node 6199 (.node 6183 (.node 6175 (.leaf ⟨6167,2,0x6d8d7106c510203e0db535841b1440409036d0d5106c50fe0520db335041b143f40a8323cd3106c50f30040db234041b141dc0b036c4cf106c507601e0c8833841b141d40303⟩) (.leaf ⟨6175,2,0x1ac9950ac539d00c199c24ce2b14e08070666c9238ac5381012186a244e2b14e0001868fdd7106c511f08c0e3e75841b144781b036e1d5106c511d0320db736041b1440c1183⟩)) (.node 6191 (.leaf ⟨6183,2,0x704ea786c544a03a0dc03a5e1b151240803688a538ac542b02219a1290e2b150a80986680a338ac542901c186c288e2b150a0028667c9b50ac539f024199e26942b14e780786⟩) (.leaf ⟨6191,2,0x905dd786c550e0be0e40771e1b154341683728f4786c54f20440dc93cde1b153c40a03714ee786c546706c0dc43b5e1b15198148370cec786c54650240dc23ade1b1512c1003⟩))) (.node 6215 (.node 6207 (.leaf ⟨6199,2,0x6b8c938ac60c101219d03f441b1766c0b8373cfc106c5d9a0220daa2c9eab15e3811066a4b17aac578d02418772c1eab15e3002066a0af79ec577202019a72b9e7b15dc40606⟩) (.leaf ⟨6207,2,0x76504786c618b05a0dd840de1b1862810836dcd838ac616b04619b635ce2b185a80f866d4d638ac6169024188f34ce2b1856c01066c0cb38ac60c302819af328e2b183080886⟩)) (.node 6223 (.leaf ⟨6215,2,0x700e979ec64b102019db41de1b188cc220376906786c62320680ce241661b1887c01836ecdf38ac621303a19ba378e2b188480d866e4dd38ac62110201890370e2b1880c0306⟩) (.leaf ⟨6223,2,0x744fe38ac6eaa04619d03f4e2b1b80c0b8673cfc38ac6e0202219cb3d5e7b1956c1206728f479ec655a04419c93cde7b195640a06708eb79ec64b304019c13a9e7b192c80e86⟩)))))
noncomputable def codeBlock50 : CodeTree :=
(.node 6295 (.node 6263 (.node 6247 (.node 6239 (.leaf ⟨6231,2,0x7510238ac7fbb06831d3404e2b1fee8140c3190038ac7fa700431d23fce2b1fc4c178c744fe38ac7f120463090370e2b1c9ac030c23cd338ac71c300431d23fce2b1baac1786⟩) (.leaf ⟨6239,2,0x79e03106c9fc10320de34c441b27cdc078343d30106c9f3600c0de24b841b27c6c0b037852d106c9f1a01e0d0e4b041b27c64030377d2a106c9efe01c0dde4a441b27bf40483⟩)) (.node 6255 (.leaf ⟨6247,2,0x7cd3f106cac5a01e0df24f841b2b15c09837c53d106cac560100df04ec41b2b0fc0b037bd3a106cac3e0220de881c41b27f78110344206106c9fdd0140e4281041b27f081883⟩) (.leaf ⟨6255,2,0x7e947106cace704c0df951841b2b3980f837e145106cace30720df751041b2b38815837d943106cace102a0df550841b2b1dc078348d41106cac7600c0df450041b2b16c0d03⟩))) (.node 6279 (.node 6271 (.leaf ⟨6263,2,0x7792938acaf650121a4e85041b2b47c21837f213106cad1e0440e4d84841b2b40c2a0393211106cad020720e4b84041b2b3fc298392a0f106cacfe05e0dfb83841b2b3f40803⟩) (.leaf ⟨6271,2,0x7953338acb00e02619e44c8e2b2c034070678d3150acaf9f01e190f4c142b2be7803067852d50acaf8201e190e4b142b2be0403067812b38acaf6701e19df4a8e2b2bd980706⟩)) (.node 6287 (.leaf ⟨6279,2,0x7e54638acbd4e03e19f450142b2f30c0d067cd3f50acbcc201e19f04ece2b2f29c0b067bd3a38acbca602219ee4e4e2b2f28c0b067b53838acbca201a19ec4dce2b2f2840286⟩) (.leaf ⟨6287,2,0x77d2a38acbfce01c31de4a4e2b2ff34048c8054c38acbdf70401a0052ce2b2f7d80d867fd4a38acbdf308619fe524e2b2f7c81b867f54838acbdf104019fa51ce2b2f53c1306⟩)))) (.node 6327 (.node 6311 (.node 6303 (.leaf ⟨6295,2,0x8315a59ecc1e104019e64d0e2b301dc0a0c7953338acc07602631e44c8e2b301d4070c7892e50acbfeb02c31e14b542b2ffa8078c4392c50acbfe900c31e04ace2b2ff3c078c⟩) (.leaf ⟨6303,2,0x8696d99eccf0f0141a01530e2b3397c100c8014b38acce5e03631fa51ce2b336dc130c7e54638accdb603e31f04ece2b3343c0b0c7bd3a38accd0e022320d56d67b307881b06⟩)) (.node 6319 (.leaf ⟨6311,2,0x8917838ad188601a1a5f8c441b423fc1c038ae30106d08fe0280e5e8bc41b4238c2c839762e106d08e205e0e285f441b4215c040389579106d081f02c0e245e041b420780683⟩) (.leaf ⟨6319,2,0x8b18038ad2a3e06e322a5fce2b4a65c1d8c8a57e38ad2996056322a5fce2b464bc1d868a57e38ad192e0561a275ed42b4628c09868997a50ad18a20101a255e4e2b4621c0b06⟩))) (.node 6336 (.node 6328 (.leaf ⟨6327,2,0x22d604e2b4a8fc230c⟩) (.leaf ⟨6328,3,0x6adcc3e5e1b160d006078edc83c841b153b82b07695c73c441b153b41a871b9c63c041b153b00787691bf3a041b1511c1f878e9be39c41b151181e0768dbd39841b1511410871b5bc39441b151100487⟩)) (.node 6344 (.leaf ⟨6336,3,0x9120855841b2c11c30077a20755441b2c1181d074420655041b2c1140a0790e0554c41b2c0ac280790a0454841b2c0a8200779e0354441b2c0a410878f5ce3ede1b160d824078f1cd3e9e1b160d41687⟩) (.leaf ⟨6344,3,0x9321159041b2f5a8248792e1058c41b2f59c310792a0f58841b2f5981b877ee0e58441b2f594098791e5787841b2c3b858077aa5687441b2c3b427079160a56041b2c3482e077a60955c41b2c3441a87⟩)))))
noncomputable def codeBlock51 : CodeTree :=
(.node 6403 (.node 6384 (.node 6368 (.node 6360 (.leaf ⟨6352,3,0x94a195b041b2f84c5c07946185ac41b2f8484187942175a841b2f83c718793e165a441b2f8384e0780a155a041b2f834228793a1459c41b2f61c35877f21359841b2f6181d079361259441b2f5ac3587⟩) (.leaf ⟨6360,3,0x7a60955ce2b304e41a8e9120855942b302bc300e7a20755542b302b81d0e4420655142b302b40a0e90a04548e2b30248200e79e03544e2b30244108e9aa5c88c41b2f8bc9d8794e5b88841b2f8b86107⟩)) (.node 6376 (.leaf ⟨6368,3,0x9561c5bce2b33c8c588e9521b5b8e2b33c88430e94a195b0e2b339ec5c0e946185ace2b339e8418e93612594e2b3374c358e93211590e2b33748248e91a0b564e2b304ec360e9160a560e2b304e82e0e⟩) (.leaf ⟨6376,3,0x97a2f60ce2b4a6cc348e9762e608e2b4a6c81b8e9ae678dc41b4683c9c8798a668d841b468384d079863361c41b467cc7d079823261841b467c8500797e3161441b4659c28078ae3061041b465980f07⟩))) (.node 6394 (.node 6386 (.leaf ⟨6384,3,0x99235624e2b4ac0c9e0e98e34620e2b4ac086d8e⟩) (.leaf ⟨6386,4,0x996688e18e106d2b1e36e3e6b99e3763441b4a9dca78f98a668d98c106d2a7614a3e4996a215d041b307f8948f7ae5988173106cc1fd12a3e489621f5c841b3055c898f91e5787971106cc15618a3dea95a1d5c041b305542c8f⟩)) (.node 6395 (.leaf ⟨6394,4,0x26c9a63963c41b4ac7d750f⟩) (.leaf ⟨6395,1,0x12041b82cc8020111c41b82cc4018111441b82a98010111041b82a94008110c41b82a28018110841b82a2401010c901b6955401010c501b695500081⟩)))) (.node 6435 (.node 6419 (.node 6411 (.leaf ⟨6403,1,0x13c61b83734008100061b83730000113861b836c4010113461b836c0008113041b82f54030112c41b82f50010112841b82d38038112441b82d340201⟩) (.leaf ⟨6411,1,0x16501b83a54020116101b83a50008115d01b839ec018115901b839e8020115501b839e4018115101b839e000817cae1b839d0018114061b837380101⟩)) (.node 6427 (.leaf ⟨6419,1,0x18901b83cf8078118501b83cf4048118101b83cf0010117d01b83c88020117901b83c84018117501b83c80008116d01b83a5c030116901b83a580381⟩) (.leaf ⟨6427,1,0x1a901b849a401011a501b849a000811a181b846f8028119d81b846f4020119ae1b846f0008119581b84688010119181b84684010118d81b846800081⟩))) (.node 6451 (.node 6443 (.leaf ⟨6435,1,0x1d461b86bc801811d061b86bc401011c181b856b401811bd81b856b000811b901b84a1804011b501b84a1402811b101b84a1000811ad01b849a80181⟩) (.leaf ⟨6443,1,0x20d01b8718c038120901b87188038120501b87184020120121b8714c00811f121b870c800811ed01b86eec02811e901b86ee802811e501b86ee40181⟩)) (.node 6459 (.leaf ⟨6451,1,0x23d01b87eac028123901b87ea8028123501b87ea4018122121b87de8008121d81b87b8c018121981b87b88020121581b87b84018121181b87b800081⟩) (.leaf ⟨6459,1,0x27921b8afdc008125581b88b48018125181b88b44010124d81b88b40008124901b88148028124501b88144018124121b880f8008117209b880880082⟩)))))
noncomputable def codeBlock52 : CodeTree :=
(.node 6531 (.node 6499 (.node 6483 (.node 6475 (.leaf ⟨6467,1,0x2b581b8e588028117209b8c4c8008422209b8c22800822a521b8bf88008129d21b8b57800811f209b8b508008229121b8b2ec008128921b8b2680081⟩) (.leaf ⟨6475,1,0x28a09b8f6a800822e521b8f40800812e181b8f22c02812dd81b8f22802812d981b8f22401812d521b8f17c00812bd21b8e76c00812b981b8e58c0301⟩)) (.node 6491 (.leaf ⟨6483,1,0x45441b9d674050145041b9d670018144c41b9d3d8070144841b9d3d4040130922b92b98008130522b9290c00811f209b8f94800842f921b8f7180081⟩) (.leaf ⟨6491,1,0x47461b9dbc8010147061b9dbc4008146c61b9db5c018146861b9db58018146461b9db54010146061b9db48010145c61b9db44008145841b9d6780801⟩))) (.node 6515 (.node 6507 (.leaf ⟨6499,1,0x4b901b9e1880a014b501b9e11c04014b101b9e118038149501b9deec058149101b9dee8040184ae1b9ded4030183541b9de54028147861b9dbcc0181⟩) (.leaf ⟨6507,1,0x4d461b9e86801014d061b9e864008103c61b9e86000014cc61b9e7fc01014c861b9e7f801014c461b9e7f401014c061b9e7f000814bd01b9e18c0d81⟩)) (.node 6523 (.leaf ⟨6515,1,0x50581b9eb8c048150181b9eb8804014fd81b9eb8402014fae1b9eb7000814f581b9eb1c02014f181b9eb1802014ed81b9eb1401814d861b9e86c0101⟩) (.leaf ⟨6523,1,0x53d81b9f820008153981b9f7b8010153581b9f7b4010153181b9f7b0008152d21b9f078008151181b9ebfc038150d81b9ebf8020150ae1b9ebf40081⟩)))) (.node 6563 (.node 6547 (.node 6539 (.leaf ⟨6531,1,0x58581ba2018028157461ba1cfc018157061ba1cf8018156c61ba1cf4010154d81b9f898020154981b9f894008154581b9f828030154181b9f8240201⟩) (.leaf ⟨6539,1,0x5ad21ba24fc008106d21ba24f8000149a09ba248c00828f121ba226c010159521ba21ec008159181ba208c058158d81ba2088040158981ba201c0301⟩)) (.node 6555 (.leaf ⟨6547,1,0x5dd21ba321800815cd81ba2d2c04815c981ba2d2804015c581ba2d2402015c181ba2cbc02015bd81ba2cb802015b981ba2cb4018191921ba257c0181⟩) (.leaf ⟨6555,1,0x49a09ba68cc008408521ba6698000159609ba662c008294d21ba640c010160921ba638c008160581ba61bc030160181ba61b802815e121ba321c0081⟩))) (.node 6579 (.node 6571 (.leaf ⟨6563,1,0xa121bb947c000173441bb7d980c8173041bb7d94070172c41bb7afc0f0172841bb7af80a8172441bb7af4058195d22ba9b9c010162d22ba9b1c0081⟩) (.leaf ⟨6571,1,0xbd21bd48ac00017c441bd221c15817c041bd22180e010b521bbd928000178d21bbd69c00810b121bbd61c00010a521bba4a8000177121bb94fc0081⟩)) (.node 6580 (.leaf ⟨6579,1,0xc121bd492c0001⟩) (.leaf ⟨6580,2,0xe9f5106e0f1c00c0c3900841b83c0401030e001106e0f000020c377d041b839d807030d9f3106e0e750140c3514c41b8396802030d052106e0e590080c3314441b839600103⟩)))))
noncomputable def codeBlock53 : CodeTree :=
(.node 6652 (.node 6620 (.node 6604 (.node 6596 (.leaf ⟨6588,2,0x10877106e1b9900a0c417e501b849980903101f8406e12650200c3f7dd01b8499002830f805406e124a0040c3d01101b8492401030f003406e12480020c3b7d841b83c740903⟩) (.leaf ⟨6596,2,0x17406406e20300020c5723101b87e2c03031588b406e1f8a0100c5522901b87e24030315089406e1f880040c481fc41b87108038311c7e106e1c4100a0c431e041b86e680383⟩)) (.node 6612 (.leaf ⟨6604,2,0x200a8486e2d630060c461f602b8b51c01061d8a3486e2c9f0040c6b02d01b88de801831a80a406e23790040c6902501b88de0008317c08406e20320080c5e01d01b880c40183⟩) (.leaf ⟨6612,2,0x280bc606e3d320180c9f2ed81b8f4c40383278ba486e3d070040c9d2d101b8e82c0803270b3406e3a0a01a0c982b061b8e50c040325cab186e39420100c962a861b8e5040283⟩))) (.node 6636 (.node 6628 (.leaf ⟨6620,2,0x3660e106e779601c0cd848441b9ddfc038335d20106e777e00e0cd647c41b9ddf402832bcc348ae4aeb0040c461f602b8f95c010c1d8a3826e3daf00418a12f581b8f4cc0603⟩) (.leaf ⟨6628,2,0x38529106e782500a0ce04a041b9e088080337d27106e78210160cde85041b9dedc0c0337613106e77b60200cdc84441b9de6c0b8336e10106e779a0260cda83c41b9de640503⟩)) (.node 6644 (.leaf ⟨6636,2,0x3a61b106e785d0340ce886841b9e10c160339e19106e784204e0ce686041b9e1040b0339617106e783e0620ce485841b9e0f40c0338d2b106e782700e0ce24a841b9e0980383⟩) (.leaf ⟨6644,2,0x3c21f186e7ac10140c0c87861b9eb0001833bd3a186e7aa70080cee4e461b9ea9802033b538186e7aa50080cec4dc61b9ea9001033ae1d106e785f09a0cea87041b9e1781d03⟩)))) (.node 6684 (.node 6668 (.node 6660 (.leaf ⟨6652,2,0x3e547406e7b6f0100cf851901b9edb804033dd45406e7b6d00c0dfa892e1b9eda004033ce23186e7adf0280cf288861b9eb78080303621186e7add00c0cf188061b9eb080803⟩) (.leaf ⟨6660,2,0x4022d406e7ba707a0cff8b101b9ee9816833fa2b406e7ba50260cfd8a901b9ee2c14833f229406e7b8a04a0cfb8a101b9ee240a037fab4b86e7b8504e0cfaacee1b9ee100503⟩)) (.node 6676 (.leaf ⟨6668,2,0x41c15606e7e940020d068c501b9f138378341630406e7c4d0660d048bd01b9f0c8198340e2e406e7c3103a0e04adee1b9f0b00a8340814406e7c160080d0104d01b9f0540183⟩) (.leaf ⟨6676,2,0x82abab86e7f740200d0d8d981b9fb38130343235b86e7ecd0260c0e8d2e1b9fb30020342e33606e7eb202c0d0a8c981b9fac4080342417606e7e960040d0805981b9fa540103⟩))) (.node 6700 (.node 6692 (.leaf ⟨6684,2,0x48d6a406e88af01c0d225a501ba22b8060347a3b186e880302e0d1d8e861ba2008098347239186e88010140d1b58061ba1f9c03834695f186e87e600e0d1957861ba1f940283⟩) (.leaf ⟨6692,2,0x4ed74606e8bd500c0d2f92101ba25cc2f834ba47406e89720900d2d5b501ba255c07034b16c406e89560180e1590921ba250c040349641406e88cb0700d2490101ba23281483⟩)) (.node 6708 (.leaf ⟨6700,2,0x58984606e991701c0d6160d81ba6458060352d79486e8d2e0060d4192d81ba2fcc14835024a606e8bf204a0d3f92581ba2fc40a034f576606e8bd70100d3c5d581ba2f580403⟩) (.leaf ⟨6708,2,0x6d5d5186ee3ca00e0db475061bb8f1c06036cdd3186ee3c60140db274861bb8f1403035f58a18aea58f0140d7c62462ba9638040306d87486e9a4e0040e3c95121ba66ac0403⟩)))))
noncomputable def codeBlock54 : CodeTree :=
(.node 6773 (.node 6741 (.node 6732 (.node 6724 (.leaf ⟨6716,2,0x6f288186ee4030380dbba1c61bb900808036ea86186ee3e70320db9a1461bb8f9809836e284186ee3e30300db7a0c61bb8f88070309a82186ee3e100a0db675861bb8f2c0383⟩) (.leaf ⟨6724,2,0x9e93186ee72900c0dc5a4861bb9c3c088371291186ee70e0200dc3a4061bb9c3405039cace506ee54d0aa0e6bb32e1bb9318200399ec8506ee4a607e0dc2b1ee1bb92940a03⟩)) (.node 6740 (.leaf ⟨6732,2,0xa1e4486ef62f0040dd1a7061bbd13c0c837429b186ef44e0260dcf78061bbd0cc0383739df186ef43200e0dc8b5ee1bb9fb40a8371e95186ee72b0300dc6a5061bb9ca80803⟩) (.leaf ⟨6740,2,0x1dca8521bbd93c0583⟩))) (.node 6757 (.node 6749 (.leaf ⟨6741,3,0x318f604841b9ed380207314f504441b9ed340207310f404041b9ed3001071e8a630101b8f76808871e4a52fd01b8f76405071cc9b2c841b8e7ac06871c89a2c441b8e7a806871c4992c041b8e7a40407⟩) (.leaf ⟨6749,3,0x33a0352841b9f04810073360252441b9f0440b873320152041b9f040040732e00ad841b9ee1c2987329ffad441b9ee182607325fd89c41b9edac1007321fc89841b9eda8118731dfb89441b9eda40c07⟩)) (.node 6765 (.leaf ⟨6757,3,0x3591f59841ba223403873560caf101b9fdd837073520baed01b9fdd4200734e0955901b9fd680e8734a0855501b9fd640a873460755101b9fd60038734206ae441b9f0b8440733e05ae041b9f0b42787⟩) (.leaf ⟨6765,3,0x38d2b06841ba24dc03873892a06441ba24d803873852906041ba24d40287372118fc41ba22ac1d0736e108f841ba22a8190736a0f8f441ba22a40e07361215a041ba223c050735d2059c41ba22380507⟩)))) (.node 6805 (.node 6789 (.node 6781 (.leaf ⟨6773,3,0x3f22993501ba326823873ee2893101ba326414073e54707901ba31fc04073e14607501ba31f804073dd4507101ba31f403073a21a91441ba254c248739e1991041ba2548210739a1890c41ba25441307⟩) (.leaf ⟨6781,3,0x8564262121ba694c058748d6a61901ba66fc0a074896961501ba66f808874122f5ed01ba35081e8740e2e5e901ba350411874081408101ba349802074041307d01ba349401873f62a93901ba326c2687⟩)) (.node 6797 (.leaf ⟨6789,3,0x665c076841bb91c80507661bf76441bb91bc0a8765dbe76041bb91b80907659bd75c41bb91b406075625095862ba994c248755e4f95462ba99481b074b56d08d01ba699c07074b16c08901ba69980607⟩) (.leaf ⟨6797,3,0x6866da2c41bb94c41c076826cb3441bb931c3d8767e6ab2c41bb92ac438767a69b2841bb92a82c8767668b2441bb929c3b0767266a2841bb923c1f8766e65a2441bb92381907669c176c41bb91cc0507⟩))) (.node 6821 (.node 6813 (.leaf ⟨6805,3,0x6a676b4841bb954c8a076a275b4441bb9548600769e74b4041bb953c9f0769a73b3c41bb9538670769671a3c41bb94dc280769270a3841bb94d8210768e6fa3441bb94cc448768a6ea3041bb94c83507⟩) (.leaf ⟨6813,3,0x967eb6061bb9fb820076be7db5861bb9f4828070927cb5461bb9f4413876ba7ba6061bb9edc12876b67aa5c61bb9ed811876b279a5861bb9ed40c076ae78b5041bb95bcc1076aa77b4c41bb95b87287⟩)) (.node 6829 (.leaf ⟨6821,3,0x6e685a7461bbd3d819076d9d678861bbd36c05076d5d578461bbd368050798ec5bc2e1bba4f4768797ec1bbae1bba25882876c6c0bb6e1bba2543707972bdb6ae1bba1e42e076c27fb6461bb9fbc3807⟩) (.leaf ⟨6829,3,0x7bee3bcae1bd46d862077baacba861bd43cc3e870baabba461bd43c81f877b6aaac061bd435c29877b2a9abc61bd43581c876f288b7861bbd44c43876ee87b7461bbd4482c876ea86a7861bbd3dc1f87⟩)))))
noncomputable def codeBlock55 : CodeTree :=
(.node 6890 (.node 6863 (.node 6847 (.node 6839 (.leaf ⟨6837,3,0xa9ee7bd141bd49793287a92e4bcd41bd46dcd387⟩) (.leaf ⟨6839,4,0x6465eafedc106ee87b1a83d90976beb6c41bba1e8560f63e5ba05de106ee85e0543d8e96a8077441bba1740e8f4463894a5910aea6fb0fa3d108de5196042ba9be82f0f43d5a5fd8d10aea6df0283d0e5657e63042ba9b78080f⟩)) (.node 6855 (.leaf ⟨6847,4,0x67266a2aa0106ef59f0be3d9b99689a7c41bbd678268f669c176c2b106ef5830143d99701da0a841bbd608050f65664b1af1106ee93e3f83d9498ac4a6841bba488638f64e61b0e99106ee9210de3d92982c2bbc41bba25cc18f⟩) (.leaf ⟨6855,4,0x7a2a3abab2106f517f1323de7a8aadac441bd45f8380f6a676b4ae2106ef66338a3da89d6d1b8441bbd988a30f69671a3de6106ef6470b43da49c28e79441bbd918250f67e6ab2ee0106ef5bb27e3d9e9a6cab7c41bbd6e86e0f⟩))) (.node 6874 (.node 6866 (.leaf ⟨6863,4,0x1ebaa2e8bd441bd497e2f0f7aaa6b9aec106f524352e3de9a96e5bac41bd4908d68f⟩) (.leaf ⟨6866,0,0x92709ee70000249c191780000927061370000249c159e80000927053530000249c11b580000927046120000249c10bac0000⟩)) (.node 6882 (.leaf ⟨6874,0,0x9270aff20000249c2bf5c00009270af4f0000249c28b4800009270a2b70000249c28838000092709f8a0000249c27dbc0000⟩) (.leaf ⟨6882,0,0x92710f1b0000249c42fb8000092710bd30000147c41a48000051f104060000147c4101400009270b31f0000249c2c9d80000⟩)))) (.node 6917 (.node 6901 (.node 6893 (.leaf ⟨6890,0,0x147c5becc000051f16d270000147c5b4980000⟩) (.leaf ⟨6893,1,0x1ce0c0c9c80201018e0c0c9c4018101500c0c798010101100c0c794008100ce0c0c7280181008e0c0c724010100500bf3254010100100bf32500081⟩)) (.node 6909 (.leaf ⟨6901,1,0x3e20c0d434008103a20c0d4300001034e0c0d3c40101030e0c0d3c0008102ce0c0cc540301028e0c0cc50010102500c0ca38038102100c0ca340201⟩) (.leaf ⟨6909,1,0x4900c0d6e000812f620c0d6d807012f220c0d6d4050104620c0d6d001812ece0c0d66802012e8e0c0d66402012e4e0c0d660010104220c0d4380101⟩))) (.node 6933 (.node 6925 (.leaf ⟨6917,1,0x2f8e0c0d900008106500c0d75c030106100c0d758038105d00c0d754020105900c0d750008105500c0d6ec018105100c0d6e8020104d00c0d6e40181⟩) (.leaf ⟨6925,1,0x7900c0d9f4048107500c0d9f0010107100c0d988020106d00c0d984018106900c0d980008130620c0d974090130220c0d97003012fce0c0d9040101⟩)) (.node 6941 (.leaf ⟨6933,1,0x30a20c0e620008109620c0e3f8028109220c0e3f4020108e20c0e3f0008108a20c0e388010108620c0e384010108220c0e380008107d00c0d9f80781⟩) (.leaf ⟨6941,1,0xa100c0e6a8018109d00c0e6a4010109900c0e6a0008131e20c0e698090131a20c0e694080131620c0e690028131220c0e628010130e20c0e6240101⟩)))))
noncomputable def codeBlock56 : CodeTree :=
(.node 7013 (.node 6981 (.node 6965 (.node 6957 (.leaf ⟨6949,1,0x320e0c10b6402810bce0c108c801810b8e0c108c401010b620c0f3b401810b220c0f3b000810ad00c0e71804010a900c0e71402810a500c0e7100081⟩) (.leaf ⟨6957,1,0xee20c1188c01810ea20c1188802010e620c1188401810e220c1188000810c900c10bec02810c500c10be802810c100c10be40181324e0c10b680381⟩)) (.node 6973 (.leaf ⟨6965,1,0x11620c12844010111220c1284000810f900c11ba802810f500c11ba4018133a20c11b28040133620c11b24030133220c11b2001010f240c11ae80081⟩) (.leaf ⟨6973,1,0x14220c1828c030113e20c18288028136ce0c1820c0401368e0c182080401364e0c18204028113240c15c88008111ce0c14cdc008111a20c128480181⟩))) (.node 6997 (.node 6989 (.leaf ⟨6981,1,0x14e20c18f240181148e0c18e7c008137620c1852c080137220c185280681570e0c184ac068156ce0c184a80681568e0c184a40401144e0c1846c0081⟩) (.leaf ⟨6989,1,0x57a20c19468088157620c19464050116240c19418008138620c191cc060138220c191c8060137e20c191c4038115620c18f2c028115220c18f280281⟩)) (.node 7005 (.leaf ⟨6997,1,0x188e0c278480101184e0c278440081180e0c27378080117ce0c273740501178e0c273700181174e0c270d80701170e0c270d40401168e0c1c60c0081⟩) (.leaf ⟨7005,1,0x398e0c27af80381394e0c27af402811a220c278cc018119e20c278c8010119a20c278c40081194e0c2785c0181190e0c27858018118ce0c278540101⟩)))) (.node 7045 (.node 7029 (.node 7021 (.leaf ⟨7013,1,0x3bce0c27d8808013b8e0c27d8405811b100c27bec05811ad00c27be804013ae20c27b6c0b813aa20c27b6809813a620c27b64050139ce0c27afc0381⟩) (.leaf ⟨7021,1,0x1b500c27e1803813de20c27e0c16013da20c27e0813813d620c27e040b010cd27c27db800823c8e0c27d9c03813c4e0c27d9803813c0e0c27d940281⟩)) (.node 7037 (.leaf ⟨7029,1,0x1d0e0c284fc01011cce0c284f801011c8e0c284f401011c4e0c284f000811c100c27e8c0d811bd00c27e880a010d249c27e3c00821b900c27e1c0401⟩) (.leaf ⟨7037,1,0x3f8e0c2879c02013f4e0c2879802013f0e0c2879402013ece0c2879001011e220c2856c01011de20c2856801011da20c2856400811d620c285600001⟩))) (.node 7061 (.node 7053 (.leaf ⟨7045,1,0x1fa20c2888804011f620c2888402011ee20c2881c02011ea20c2881802011e620c28814018140620c28808080140220c2880405013fe20c288000181⟩) (.leaf ⟨7053,1,0x41620c28aa00401584e0c28a380201580e0c28a34020157ce0c28a30010120980c288fc038120580c288f8020120180c288f400811fe20c2888c0481⟩)) (.node 7069 (.leaf ⟨7061,1,0x42e20c28b240a010f249c28ad8008242220c28abc040141e20c28ab8040141a20c28ab4030159220c28aac100158e20c28aa8118158a20c28aa40c01⟩) (.leaf ⟨7069,1,0x45220c28dc40e8144a20c28d58020144620c28d5401815a620c28d4810015a220c28d440b8159e20c28d40040143620c28b2c148143220c28b281281⟩)))))
noncomputable def codeBlock57 : CodeTree :=
(.node 7141 (.node 7109 (.node 7093 (.node 7085 (.leaf ⟨7077,1,0x22620c29528030122220c29524020121e20c29520008121a20c294b8010121620c294b4010121220c294b0008110649c28de8008245620c28dc81981⟩) (.leaf ⟨7085,1,0x5b220c29a60038147220c297c80b0146e20c297c4080146a20c29758010146620c29754010146220c29750008122d80c29598020122980c295940081⟩)) (.node 7101 (.leaf ⟨7093,1,0x49620c2bd08098149220c2bd04050111d27c2bccc0082238e0c2b9fc0181234e0c2b9f80181230e0c2b9f401015ba20c29a680e815b620c29a640a81⟩) (.leaf ⟨7101,1,0x5c8e0c2bf3805015c4e0c2bf34038124ce0c2beec008124a20c2bd8c058124620c2bd88040124220c2bd1c030123e20c2bd18028149a20c2bd0c0b81⟩))) (.node 7125 (.node 7117 (.leaf ⟨7109,1,0x12649c2bfdc00824a220c2bfbc070149e20c2bfb806015da20c2bfac1d015d620c2bfa819015d220c2bfa40e0112127c2bf5800825cce0c2bf3c0501⟩) (.leaf ⟨7117,1,0x4c220c2cc54030127a20c2ca2c048127620c2ca28040127220c2ca24020126a20c2c9b8020126620c2c9b401814aa20c2c02c1c014a620c2c0281481⟩)) (.node 7133 (.leaf ⟨7125,1,0x5fa20c2cef804015f620c2cef403014d620c2cccc14814d220c2ccc812814ce20c2ccc40a0113249c2cc7800824ca20c2cc5c04014c620c2cc580401⟩) (.leaf ⟨7133,1,0x4de20c30158060115927c300f8008228ce0c3008c008128a20c2febc030128620c2feb8028114927c2fe6c008260620c2cf68238160220c2cf641401⟩)))) (.node 7173 (.node 7157 (.node 7149 (.leaf ⟨7141,1,0x6f0e0c3387808012a0e0c3381c008163620c3364c248163220c336481b0116927c335fc00824f0e0c3333c05014ece0c3333804014e220c3015c0701⟩) (.leaf ⟨7149,1,0x2b4e0c41a9407012b0e0c417fc0f012ace0c417f80a812a8e0c417f405816fe20c338ec3e816fa20c338e82f0116d27c3388800826f4e0c3387c0a01⟩)) (.node 7165 (.leaf ⟨7157,1,0x51a20c42c9c0c8151620c42c980981504e0c42c2c0381500e0c42c2803814fce0c42c1c06014f8e0c42c1805014f4e0c42c1403012b8e0c41a980c81⟩) (.leaf ⟨7165,1,0x12127c42f48008465220c42f3c1f8164e20c42f381901648e0c42ecc0501644e0c42ec80501640e0c42ebc0a8163ce0c42eb80901638e0c42eb40601⟩))) (.node 7189 (.node 7181 (.leaf ⟨7173,1,0x53e20c4393c088153a20c43938080153620c43934050112e49c43258008425e49c431ec008267620c431dc280167220c431d8210112649c42fcc0084⟩) (.leaf ⟨7181,1,0x550e0c46dc8038128249c43f0c008270620c43e78150170220c43e740e8113249c43c68008469a20c43bdc128169620c43bd8118169220c43bd40c01⟩)) (.node 7197 (.leaf ⟨7189,1,0x72e20c4737c2f8172a20c47378268115927c470e800846c0e0c4706c05016bce0c47068050155e20c46e3c0c8155a20c46e380981554e0c46dcc0381⟩) (.leaf ⟨7197,1,0x28d27c5e06c00842d8e0c5bf1c15812d4e0c5bf180e01⟩)))))
noncomputable def codeBlock58 : CodeTree :=
(.node 7264 (.node 7232 (.node 7216 (.node 7208 (.leaf ⟨7200,2,0xd4f840309f9d03c0ccb3d0e0c27df81c03328f338309f7d03a0c323b500c27bdc0e830c4ec40309ef602a0c301a900c27bd40483324e838309ed602a0cc81a4e0c27b540503⟩) (.leaf ⟨7208,2,0x3350a8830a2c505a0ccc42620c28b1006030ed048830a21f02e0c3a40e20c288780a030e5028830a21d0120c381f220c2887001030dcfa40309f9f0a80c363e500c27e782083⟩)) (.node 7224 (.leaf ⟨7216,2,0x3456a8830a36d0a40cd044e20c28db00b03100839030a35e0040c3f44100c28b9c21030f90f4030a2e60640c3d43900c28b940b0333d668830a2c70b20cce59620c28b182a03⟩) (.leaf ⟨7224,2,0x3516f8830a6b50840cd348220c29ad008831191f8830a60e0520c4547a20c298340a831111d8830a60c00a0c4345d00c28e383a03109164030a38d06c0cd25ae20c28db84603⟩))) (.node 7248 (.node 7240 (.leaf ⟨7232,2,0x48d4438310b2303e0d2250ce0c42c880a834854238310b210140ce42a4e0c3389c0203378a43830c0430080c4d27e40c2cf180103358943830afdb0080cd55c220c29ad83883⟩) (.leaf ⟨7240,2,0x4a19788310beb12a0d2765a20c42fa832835d99588310be71600d7552a20c42f9838835d14988310be50600cd625127c42f5c02062414888310b430440c8f51e20c42d080a83⟩)) (.node 7256 (.leaf ⟨7248,2,0x5e94c88310c8d0f60c4a25927c431e800865e59b38310c731200d78668e0c431c838835dd9938310c7107a0c952bce0c4317c00834a99888310c071660d2952e20c430183483⟩) (.leaf ⟨7256,2,0x2655088310e690120d2f68e20c432bcf0834b9a288310cae25a0cd826249c4326c03064b5a188310c932440d2c68220c4324866035f19f88310c8f30e0d7b67a20c432388803⟩)))) (.node 7296 (.node 7280 (.node 7272 (.leaf ⟨7264,2,0x5f5ab88310fb90c40d356aa20c43cbc4c834d1a988310f2e0ca0d3354e20c43cb414834c5a888310f120b00d3069e20c43c44168326d5288310e6b0380c9a54620c439a80a03⟩) (.leaf ⟨7272,2,0x611c6883110621960d8371620c441843903609c488310fd73a00d816b620c43f58a603601ac88310fd512c0c4d27e49c43f0801065fdc388310fbb1b80d7e70a20c43ee85a03⟩)) (.node 7288 (.leaf ⟨7280,2,0x61dcc88311cfa1da0c5729927c473880086294b238311cc70020d386d220c4714c4a834ddb388311c520ca0cde29127c470fc0206619c78831107e4720d856ba20c441f48803⟩) (.leaf ⟨7288,2,0x15ca649f178de00231c974ce0c5e2fc5183721d2383178be0f40db26e220c5e0cc5e036c5b7883178320e20db06d8e0c5e05c2e836bdb5383178160860d8873620c473eca983⟩))) (.node 7306 (.node 7298 (.leaf ⟨7296,2,0x73dd5883179835e20dce75220c5e608fb83⟩) (.leaf ⟨7298,3,0x1653a2d127c5e618018e29d582dce0c5e5ac0187621cd6ea20c5e3dd7d0761dcc6e620c5e3d8d887389392cd27c5e38c058e389392cce0c4739c0587139362c640c441a8020735d2b2c0e0c431fc0587⟩)) (.node 7308 (.leaf ⟨7306,3,0x62dd175a20c5e67f1887629d06ee20c5e679db87⟩) (.leaf ⟨7308,4,0xe3625592e0e0c5e62c0c0f⟩)))))
noncomputable def codeBlock59 : CodeTree :=
(.node 7373 (.node 7341 (.node 7325 (.node 7317 (.leaf ⟨7309,1,0x88e0c966c80201084e0c966c4018108060c96498010107c60c96494008107860c96428018107460c96424010107100c7cf54010106d00c7cf500081⟩) (.leaf ⟨7317,1,0xa860c9713400810a460c9713000010a060c970c4010109c60c970c00081098e0c969540301094e0c96950010109100c96738038108d00c967340201⟩)) (.node 7333 (.leaf ⟨7325,1,0xc900c973e000810c620c973d807010c220c973d405010be20c973d001810b8e0c9736802010b4e0c9736402010b0e0c9736001010ac60c971380101⟩) (.leaf ⟨7333,1,0xe8e0c9760000810e500c9745c03010e100c9745803810dd00c9745402010d900c9745000810d500c973ec01810d100c973e802010cd00c973e40181⟩))) (.node 7357 (.node 7349 (.leaf ⟨7341,1,0x10900c976f4048110500c976f0010110100c9768802010fd00c9768401810f900c9768000810f620c9767409010f220c9767003010ece0c976040101⟩) (.leaf ⟨7349,1,0x12a20c98320008112620c980f8028112220c980f4020111e20c980f0008111a20c98088010111620c98084010111220c98080008110d00c976f80781⟩)) (.node 7365 (.leaf ⟨7357,1,0x14900c983a8018114500c983a4010114100c983a0008113e20c98398090113a20c98394080113620c98390028113220c98328010112e20c983240101⟩) (.leaf ⟨7365,1,0x1c0e0ca1f0c04011bce0ca1f0804011b8e0ca1f04028115e20c990b4018115a20c990b0008115500c98418040115100c98414028114d00c984100081⟩)))) (.node 7405 (.node 7389 (.node 7381 (.leaf ⟨7373,1,0x1de20ca22280681016a0ca21dc00011d8e0ca21ac06811d4e0ca21a806811d0e0ca21a404011cce0ca216c00811ca20ca1f8c03011c620ca1f880281⟩) (.leaf ⟨7381,1,0x1fe20ca2ecc06011fa20ca2ec806011f620ca2ec4038101aa0ca2e7800011f220ca2c2c02811ee20ca2c2802811ea20ca2c2401811e220ca222c0801⟩)) (.node 7397 (.leaf ⟨7389,1,0x220e0cb1078080121ce0cb10740501218e0cb10700181214e0cb0dd80701210e0cb0dd4040120a20ca3168088120620ca31640501202a0ca31180081⟩) (.leaf ⟨7397,1,0x24060cb15cc018123c60cb15c8010123860cb15c4008123460cb155c018123060cb1558018122c60cb1554010122860cb1548010122460cb15440081⟩))) (.node 7421 (.node 7413 (.leaf ⟨7405,1,0x54180cb18d4048101d60cb189c000125a20cb186c0b8125620cb1868098125220cb1864050124ce0cb17fc0381248e0cb17f80381244e0cb17f40281⟩) (.leaf ⟨7413,1,0x270e0cb1a98038126ce0cb1a940281268e0cb1a880801264e0cb1a84058126100cb18ec058125d00cb18e8040154980cb18dc0e8154580cb18d80a81⟩)) (.node 7429 (.leaf ⟨7421,1,0x28d00cb1b1c040128900cb1b18038128620cb1b0c160128220cb1b08138127e20cb1b040b01022a0cb1abc000127960cb1ab80081274e0cb1a9c0381⟩) (.leaf ⟨7429,1,0x2ac60cb226000012a860cb21fc01012a460cb21f801012a060cb21f4010129c60cb21f0008129900cb1b8c0d8129500cb1b880a0102560cb1b280001⟩)))))
noncomputable def codeBlock60 : CodeTree :=
(.node 7501 (.node 7469 (.node 7453 (.node 7445 (.leaf ⟨7437,1,0x2ce20cb250001812c8e0cb249c02012c4e0cb249802012c0e0cb249402012bce0cb249001012b860cb226c01012b460cb226801012b060cb22640081⟩) (.leaf ⟨7445,1,0x56580cb2574048156180cb2570010102960cb253800012e220cb251c02012de20cb251802012da20cb251401812d620cb250808012d220cb25040501⟩)) (.node 7461 (.leaf ⟨7453,1,0x2f980cb25fc03812f580cb25f802012f180cb25f400812ee20cb258c04812ea20cb258804012e620cb2584020156d80cb257c0b8156980cb25780a01⟩) (.leaf ⟨7461,1,0x31a20cb27b4030131620cb27ac100131220cb27a8118130e20cb27a40c0130a20cb27a00401304e0cb27380201300e0cb273402012fce0cb27300101⟩))) (.node 7485 (.node 7477 (.leaf ⟨7469,1,0x58180cb28940b0103120cb2848000133220cb282c148132e20cb2828128132a20cb28240a0102ea0cb27dc000132220cb27bc040131e20cb27b80401⟩) (.leaf ⟨7477,1,0x34a20cb2ac40e8134620cb2a58020134220cb2a54018133e20cb2a48100133a20cb2a440b8133620cb2a40040158980cb289c210158580cb28981901⟩)) (.node 7493 (.leaf ⟨7485,1,0x36d80cb3294008136a20cb3228030136620cb3224020136220cb3220008135e20cb31b8010135a20cb31b4010135620cb31b0008134e20cb2ac81981⟩) (.leaf ⟨7493,1,0x5a980cb35340a815a580cb3530028138620cb34c80b0138220cb34c4080137e20cb3458010137a20cb3454010137620cb3450008137180cb32980201⟩)))) (.node 7533 (.node 7517 (.node 7509 (.leaf ⟨7501,1,0x45e20cbd3481b0145960cbd2fc0081454e0cbd03c0501450e0cbd038040139220cb37680e8138e20cb37640a8138a20cb376003815ad80cb35381481⟩) (.leaf ⟨7509,1,0x4860ccad14000147a20cbd5ec3e8147620cbd5e82f0147160cbd588008146ce0cbd57c0a01468e0cbd5780801464e0cbd51c008146220cbd34c2481⟩)) (.node 7525 (.leaf ⟨7517,1,0x490e0ccc914030148ce0ccb7980c81488e0ccb7940701050e0ccb7480001484e0ccb4fc0f01480e0ccb4f80a8147ce0ccb4f4058104c60ccad180001⟩) (.leaf ⟨7525,1,0x5dd80ccca0c11015d980ccca080a814aa20ccc99c0c814a620ccc99809814a0e0ccc92c038149ce0ccc9280381498e0ccc91c0601494e0ccc9180501⟩))) (.node 7549 (.node 7541 (.leaf ⟨7533,1,0x4c960cccc4800814c620cccc3c1f814c220cccc3819014bce0cccbcc05014b8e0cccbc805014b4e0cccbbc0a814b0e0cccbb809014ace0cccbb40601⟩) (.leaf ⟨7541,1,0x63580ccd6a404814ea20ccd63c08814e620ccd63808014e220ccd63405014d620cccedc28014d220ccced8210105960ccccb8000105560cccc4c0001⟩)) (.node 7557 (.leaf ⟨7549,1,0x50220ccdb7815014fe20ccdb740e8105d20ccd96c00014f620ccd8dc12814f220ccd8d811814ee20ccd8d40c0163d80ccd6ac0e0163980ccd6a80a01⟩) (.leaf ⟨7557,1,0x53560ce7d6c0081530e0ce5c1c158152ce0ce5c180e01068e0ce5bcc000106460ce519c000106060ce51980001⟩)))))
noncomputable def codeBlock61 : CodeTree :=
(.node 7611 (.node 7587 (.node 7571 (.leaf ⟨7563,2,0x179574032c6df0b20c5d55900cb1b782303171554032c6dd0420c00292a0cb1b3c008316d543832c6be07e0c5a54ce0cb1af411031654f1832c6160300c5853860cb18540603⟩) (.node 7579 (.leaf ⟨7571,2,0x195658832caad0b00c6459220cb2ab00c0318d63a832ca9e0060c6257e20cb281c2e031855e8832ca060b00c6057620cb2814180317d5c8832ca0401a0c01326a0cb27d80083⟩) (.leaf ⟨7579,2,0x20d723832f56700a0c6b5ba20cb37d83a031a96d8832cdf50880c695b220cb37d009031a1684032cace0f20c6759d00cb2b341c83008d4a832caba0020c6659a20cb2ab84a03⟩))) (.node 7595 (.leaf ⟨7587,2,0x3b17c8833332a0d40ceb5ee20cccc9c63833a97a883333261080ce95e620cccc941d033a1785833331700a0ce75d460ccc98c110339974183332620300ce55cc60ccc9840603⟩) (.node 7603 (.leaf ⟨7595,2,0x3cd83383333b31340cf2608e0cccec83d833c581383333b10880cf0600e0ccce7c01033bd7f8833334717c0cee5fa20cccd18388303533583333330020ced5f620ccccac4d83⟩) (.leaf ⟨7603,2,0x3d37583333d60020cf962620cccf4c98033e188883333d21b00cf761e20cccf3ce0833d986883333ce2840cf561620cccf344b8303936a83333bb0020cf461160cccee80103⟩)))) (.node 7635 (.node 7619 (.leaf ⟨7611,2,0x405948833366f1440d0064e20ccd9b836833fd928833366d05a0c104f960ccd96800833f991883336520b80cfd64220ccd94418033f18c883333ef4320cfb62e20cccfb8ab03⟩) (.node 7627 (.leaf ⟨7619,2,0x4259c883337a10f00d0866e20ccdc5cfc8341d9a883337162e20d0666620ccdc54550304541a83337030020d0465e20ccdbec720340d96883336fa1780d0265620ccdbe43403⟩) (.leaf ⟨7627,2,0x519ab38339ffe1080d456aa20ce7dcc6a83511a988339f721080d436a0e0ce7d5c3203509a738339f560940d0c67e20ccdef9400342d9e883337bd2700d0a67620ccde886983⟩))) (.node 7647 (.node 7639 (.leaf ⟨7635,2,0x529af8833a0c36a00d496ba20ce83092203521ad5833a01e0040d476b0e0ce7ffc5683⟩) (.leaf ⟨7639,3,0x441a36d8e0ce82ac028743da26d620ce80ddca87439a16d220ce80d90d87435a06cd60ce808c08071b5706c6a0ccdea8038701105662a0ccdc08018700cfa62aa0cccf6c03871b16f6c0e0cccefc0807⟩)) (.node 7650 (.leaf ⟨7647,3,0x44da66e620ce837fc907449a56e220ce837a5807445a46dd60ce83180287⟩) (.leaf ⟨7650,4,0x795c5b26e8e0ce832c140f⟩)))))
noncomputable def codeData : CodeTree :=
(.node 3846 (.node 1833 (.node 832 (.node 328 (.node 90 codeBlock0 (.node 210 codeBlock1 codeBlock2)) (.node 580 (.node 452 codeBlock3 codeBlock4) (.node 704 codeBlock5 codeBlock6))) (.node 1333 (.node 1083 (.node 957 codeBlock7 codeBlock8) (.node 1208 codeBlock9 codeBlock10)) (.node 1577 (.node 1449 codeBlock11 codeBlock12) (.node 1705 codeBlock13 codeBlock14)))) (.node 2848 (.node 2340 (.node 2086 (.node 1961 codeBlock15 codeBlock16) (.node 2214 codeBlock17 codeBlock18)) (.node 2594 (.node 2468 codeBlock19 codeBlock20) (.node 2720 codeBlock21 codeBlock22))) (.node 3350 (.node 3104 (.node 2976 codeBlock23 codeBlock24) (.node 3232 codeBlock25 codeBlock26)) (.node 3600 (.node 3478 codeBlock27 codeBlock28) (.node 3727 codeBlock29 codeBlock30))))) (.node 5726 (.node 4732 (.node 4230 (.node 3974 codeBlock31 (.node 4102 codeBlock32 codeBlock33)) (.node 4476 (.node 4353 codeBlock34 codeBlock35) (.node 4604 codeBlock36 codeBlock37))) (.node 5232 (.node 4984 (.node 4856 codeBlock38 codeBlock39) (.node 5104 codeBlock40 codeBlock41)) (.node 5488 (.node 5360 codeBlock42 codeBlock43) (.node 5610 codeBlock44 codeBlock45)))) (.node 6716 (.node 6231 (.node 5982 (.node 5854 codeBlock46 codeBlock47) (.node 6110 codeBlock48 codeBlock49)) (.node 6467 (.node 6352 codeBlock50 codeBlock51) (.node 6588 codeBlock52 codeBlock53))) (.node 7200 (.node 6949 (.node 6837 codeBlock54 codeBlock55) (.node 7077 codeBlock56 codeBlock57)) (.node 7437 (.node 7309 codeBlock58 codeBlock59) (.node 7563 codeBlock60 codeBlock61))))))
inductive KeyTree where
  | empty : KeyTree
  | node : ℕ → ℕ → KeyTree → KeyTree → KeyTree
noncomputable def lookupKey : KeyTree → ℕ → ℕ
  | .empty,_ => 0
  | .node k i l r,key => if key  <  k then lookupKey l key else
      if k  <  key then lookupKey r key else i
noncomputable def keyTree : KeyTree :=
(.node 3328503 7471 (.node 3327004 7394 (.node 3301409 7351 (.node 3300597 7330 (.node 3299924 7319 (.node 3299622 7314 (.node 3299593 7311 (.node 3273685 7310 (.node 3273684 7309 .empty .empty) .empty) (.node 3299621 7313 (.node 3299594 7312 .empty .empty) .empty)) (.node 3299789 7317 (.node 3299762 7316 (.node 3299761 7315 .empty .empty) .empty) (.node 3299790 7318 .empty .empty))) (.node 3300430 7325 (.node 3300401 7322 (.node 3300400 7321 (.node 3299925 7320 .empty .empty) .empty) (.node 3300429 7324 (.node 3300428 7323 .empty .empty) .empty)) (.node 3300570 7328 (.node 3300569 7327 (.node 3300568 7326 .empty .empty) .empty) (.node 3300596 7329 .empty .empty)))) (.node 3300737 7341 (.node 3300628 7336 (.node 3300601 7333 (.node 3300600 7332 (.node 3300598 7331 .empty .empty) .empty) (.node 3300603 7335 (.node 3300602 7334 .empty .empty) .empty)) (.node 3300631 7339 (.node 3300630 7338 (.node 3300629 7337 .empty .empty) .empty) (.node 3300736 7340 .empty .empty))) (.node 3300770 7346 (.node 3300768 7344 (.node 3300765 7343 (.node 3300764 7342 .empty .empty) .empty) (.node 3300769 7345 .empty .empty)) (.node 3300798 7349 (.node 3300797 7348 (.node 3300796 7347 .empty .empty) .empty) (.node 3301408 7350 .empty .empty))))) (.node 3311586 7373 (.node 3301608 7362 (.node 3301577 7357 (.node 3301437 7354 (.node 3301436 7353 (.node 3301410 7352 .empty .empty) .empty) (.node 3301576 7356 (.node 3301438 7355 .empty .empty) .empty)) (.node 3301605 7360 (.node 3301604 7359 (.node 3301578 7358 .empty .empty) .empty) (.node 3301606 7361 .empty .empty))) (.node 3302444 7368 (.node 3301636 7365 (.node 3301610 7364 (.node 3301609 7363 .empty .empty) .empty) (.node 3301638 7367 (.node 3301637 7366 .empty .empty) .empty)) (.node 3311554 7371 (.node 3311553 7370 (.node 3302445 7369 .empty .empty) .empty) (.node 3311555 7372 .empty .empty)))) (.node 3312395 7384 (.node 3311735 7379 (.node 3311721 7376 (.node 3311707 7375 (.node 3311587 7374 .empty .empty) .empty) (.node 3311723 7378 (.node 3311722 7377 .empty .empty) .empty)) (.node 3312393 7382 (.node 3311755 7381 (.node 3311754 7380 .empty .empty) .empty) (.node 3312394 7383 .empty .empty))) (.node 3312710 7389 (.node 3312562 7387 (.node 3312561 7386 (.node 3312542 7385 .empty .empty) .empty) (.node 3312563 7388 .empty .empty)) (.node 3326837 7392 (.node 3312730 7391 (.node 3312729 7390 .empty .empty) .empty) (.node 3326838 7393 .empty .empty)))))) (.node 3327711 7570 (.node 3327543 7414 (.node 3327485 7405 (.node 3327318 7400 (.node 3327313 7397 (.node 3327006 7396 (.node 3327005 7395 .empty .empty) .empty) (.node 3327317 7399 (.node 3327314 7398 .empty .empty) .empty)) (.node 3327346 7403 (.node 3327345 7402 (.node 3327319 7401 .empty .empty) .empty) (.node 3327347 7404 .empty .empty))) (.node 3327514 7409 (.node 3327509 7563 (.node 3327487 7407 (.node 3327486 7406 .empty .empty) .empty) (.node 3327513 7408 (.node 3327510 7564 .empty .empty) .empty)) (.node 3327541 7412 (.node 3327527 7411 (.node 3327515 7410 .empty .empty) .empty) (.node 3327542 7413 .empty .empty)))) (.node 3327678 7566 (.node 3327654 7420 (.node 3327649 7417 (.node 3327547 7416 (.node 3327546 7415 .empty .empty) .empty) (.node 3327653 7419 (.node 3327650 7418 .empty .empty) .empty)) (.node 3327663 7423 (.node 3327662 7422 (.node 3327655 7421 .empty .empty) .empty) (.node 3327677 7565 .empty .empty))) (.node 3327687 7428 (.node 3327683 7426 (.node 3327682 7425 (.node 3327681 7424 .empty .empty) .empty) (.node 3327686 7427 .empty .empty)) (.node 3327709 7568 (.node 3327695 7567 (.node 3327690 7429 .empty .empty) .empty) (.node 3327710 7569 .empty .empty))))) (.node 3328348 7451 (.node 3328292 7440 (.node 3328127 7435 (.node 3328124 7432 (.node 3327715 7431 (.node 3327714 7430 .empty .empty) .empty) (.node 3328126 7434 (.node 3328125 7433 .empty .empty) .empty)) (.node 3328154 7438 (.node 3328153 7437 (.node 3328152 7436 .empty .empty) .empty) (.node 3328155 7439 .empty .empty))) (.node 3328322 7446 (.node 3328295 7443 (.node 3328294 7442 (.node 3328293 7441 .empty .empty) .empty) (.node 3328321 7445 (.node 3328320 7444 .empty .empty) .empty)) (.node 3328327 7449 (.node 3328326 7448 (.node 3328325 7447 .empty .empty) .empty) (.node 3328334 7450 .empty .empty)))) (.node 3328461 7462 (.node 3328355 7457 (.node 3328351 7454 (.node 3328350 7453 (.node 3328349 7452 .empty .empty) .empty) (.node 3328354 7456 (.node 3328353 7455 .empty .empty) .empty)) (.node 3328383 7460 (.node 3328382 7459 (.node 3328381 7458 .empty .empty) .empty) (.node 3328460 7461 .empty .empty))) (.node 3328491 7467 (.node 3328489 7465 (.node 3328488 7464 (.node 3328462 7463 .empty .empty) .empty) (.node 3328490 7466 .empty .empty)) (.node 3328495 7470 (.node 3328494 7469 (.node 3328493 7468 .empty .empty) .empty) (.node 3328502 7571 .empty .empty))))))) (.node 3355407 7539 (.node 3329497 7503 (.node 3328690 7485 (.node 3328551 7478 (.node 3328522 7473 (.node 3328518 7574 (.node 3328517 7573 (.node 3328516 7572 .empty .empty) .empty) (.node 3328521 7472 (.node 3328519 7575 .empty .empty) .empty)) (.node 3328549 7476 (.node 3328530 7475 (.node 3328523 7474 .empty .empty) .empty) (.node 3328550 7477 .empty .empty))) (.node 3328670 7576 (.node 3328658 7481 (.node 3328657 7480 (.node 3328656 7479 .empty .empty) .empty) (.node 3328662 7483 (.node 3328661 7482 .empty .empty) .empty)) (.node 3328686 7579 (.node 3328685 7578 (.node 3328684 7577 .empty .empty) .empty) (.node 3328689 7484 .empty .empty)))) (.node 3329190 7493 (.node 3329134 7488 (.node 3328718 7582 (.node 3328717 7581 (.node 3328698 7580 .empty .empty) .empty) (.node 3329133 7487 (.node 3329132 7486 .empty .empty) .empty)) (.node 3329162 7491 (.node 3329161 7490 (.node 3329160 7489 .empty .empty) .empty) (.node 3329189 7492 .empty .empty))) (.node 3329330 7498 (.node 3329302 7496 (.node 3329301 7495 (.node 3329300 7494 .empty .empty) .empty) (.node 3329329 7497 .empty .empty)) (.node 3329358 7501 (.node 3329357 7500 (.node 3329356 7499 .empty .empty) .empty) (.node 3329496 7502 .empty .empty))))) (.node 3354066 7521 (.node 3339614 7511 (.node 3339279 7506 (.node 3329525 7584 (.node 3329524 7583 (.node 3329498 7504 .empty .empty) .empty) (.node 3339278 7505 (.node 3329526 7585 .empty .empty) .empty)) (.node 3339475 7509 (.node 3339474 7508 (.node 3339455 7507 .empty .empty) .empty) (.node 3339591 7510 .empty .empty))) (.node 3353413 7516 (.node 3339623 7586 (.node 3339618 7513 (.node 3339615 7512 .empty .empty) .empty) (.node 3339643 7515 (.node 3339642 7514 .empty .empty) .empty)) (.node 3353918 7519 (.node 3353917 7518 (.node 3353414 7517 .empty .empty) .empty) (.node 3353919 7520 .empty .empty)))) (.node 3355238 7529 (.node 3355210 7527 (.node 3355205 7524 (.node 3354086 7523 (.node 3354085 7522 .empty .empty) .empty) (.node 3355207 7526 (.node 3355206 7525 .empty .empty) .empty)) (.node 3355234 7588 (.node 3355233 7587 (.node 3355211 7528 .empty .empty) .empty) (.node 3355235 7589 .empty .empty))) (.node 3355374 7534 (.node 3355267 7532 (.node 3355266 7531 (.node 3355239 7530 .empty .empty) .empty) (.node 3355373 7533 .empty .empty)) (.node 3355379 7537 (.node 3355378 7536 (.node 3355375 7535 .empty .empty) .empty) (.node 3355406 7538 .empty .empty)))))) (.node 3356251 7554 (.node 3355597 7605 (.node 3355462 7597 (.node 3355431 7593 (.node 3355415 7590 (.node 3355411 7541 (.node 3355410 7540 .empty .empty) .empty) (.node 3355430 7592 (.node 3355429 7591 .empty .empty) .empty)) (.node 3355438 7542 (.node 3355435 7595 (.node 3355434 7594 .empty .empty) .empty) (.node 3355443 7596 .empty .empty))) (.node 3355574 7543 (.node 3355569 7600 (.node 3355551 7599 (.node 3355463 7598 .empty .empty) .empty) (.node 3355571 7602 (.node 3355570 7601 .empty .empty) .empty)) (.node 3355579 7604 (.node 3355578 7603 (.node 3355575 7544 .empty .empty) .empty) (.node 3355583 7639 .empty .empty)))) (.node 3356047 7547 (.node 3355611 7640 (.node 3355602 7608 (.node 3355599 7607 (.node 3355598 7606 .empty .empty) .empty) (.node 3355606 7610 (.node 3355603 7609 .empty .empty) .empty)) (.node 3356045 7545 (.node 3355631 7612 (.node 3355630 7611 .empty .empty) .empty) (.node 3356046 7546 .empty .empty))) (.node 3356214 7552 (.node 3356075 7550 (.node 3356074 7549 (.node 3356073 7548 .empty .empty) .empty) (.node 3356213 7551 .empty .empty)) (.node 3356242 7614 (.node 3356241 7613 (.node 3356215 7553 .empty .empty) .empty) (.node 3356250 7615 .empty .empty))))) (.node 3380979 7559 (.node 3356437 7623 (.node 3356409 7619 (.node 3356271 7618 (.node 3356270 7617 (.node 3356269 7616 .empty .empty) .empty) (.node 3356382 7556 (.node 3356381 7555 .empty .empty) .empty)) (.node 3356418 7641 (.node 3356411 7621 (.node 3356410 7620 .empty .empty) .empty) (.node 3356419 7622 .empty .empty))) (.node 3356586 7642 (.node 3356577 7626 (.node 3356439 7625 (.node 3356438 7624 .empty .empty) .empty) (.node 3356578 7627 .empty .empty)) (.node 3380326 7557 (.node 3356606 7629 (.node 3356605 7628 .empty .empty) .empty) (.node 3380327 7558 .empty .empty)))) (.node 3383331 7643 (.node 3383154 7632 (.node 3383126 7630 (.node 3380999 7561 (.node 3380998 7560 .empty .empty) .empty) (.node 3383131 7562 (.node 3383127 7631 .empty .empty) .empty)) (.node 3383295 7635 (.node 3383294 7634 (.node 3383155 7633 .empty .empty) .empty) (.node 3383326 7636 .empty .empty))) (.node 3383491 7638 (.node 3383467 7646 (.node 3383351 7645 (.node 3383350 7644 .empty .empty) .empty) (.node 3383490 7637 .empty .empty)) (.node 3383518 7648 (.node 3383499 7650 (.node 3383494 7647 .empty .empty) .empty) (.node 3383519 7649 .empty .empty))))))))
noncomputable def queryHintTree : KeyTree :=
(.node 39020 7 (.node 27738 8 (.node 11161 8 (.node 10934 7 (.node 10097 7 (.node 42 8 (.node 14 8 (.node 12 8 (.node 9 8 (.node 8 8 .empty .empty) .empty) (.node 13 8 .empty .empty)) (.node 40 8 (.node 37 8 (.node 36 8 .empty .empty) .empty) (.node 41 8 .empty .empty))) (.node 853 8 (.node 849 8 (.node 848 8 (.node 844 8 .empty .empty) .empty) (.node 852 8 .empty .empty)) (.node 880 8 (.node 877 8 (.node 876 8 .empty .empty) .empty) (.node 881 8 .empty .empty)))) (.node 10154 7 (.node 10130 7 (.node 10126 7 (.node 10125 7 (.node 10098 7 .empty .empty) .empty) (.node 10129 7 .empty .empty)) (.node 10139 7 (.node 10138 7 (.node 10131 7 .empty .empty) .empty) (.node 10153 7 .empty .empty))) (.node 10261 7 (.node 10159 7 (.node 10158 7 (.node 10157 7 .empty .empty) .empty) (.node 10260 7 .empty .empty)) (.node 10932 7 (.node 10289 7 (.node 10288 7 .empty .empty) .empty) (.node 10933 7 .empty .empty))))) (.node 10993 8 (.node 10964 7 (.node 10941 7 (.node 10938 7 (.node 10937 7 (.node 10936 7 .empty .empty) .empty) (.node 10939 7 .empty .empty)) (.node 10961 7 (.node 10960 7 (.node 10942 7 .empty .empty) .empty) (.node 10962 7 .empty .empty))) (.node 10970 7 (.node 10967 7 (.node 10966 7 (.node 10965 7 .empty .empty) .empty) (.node 10969 7 .empty .empty)) (.node 10979 21 (.node 10978 21 (.node 10971 7 .empty .empty) .empty) (.node 10992 8 .empty .empty)))) (.node 11106 7 (.node 10999 8 (.node 10997 8 (.node 10995 8 (.node 10994 8 .empty .empty) .empty) (.node 10998 8 .empty .empty)) (.node 11104 7 (.node 11101 7 (.node 11100 7 .empty .empty) .empty) (.node 11105 7 .empty .empty))) (.node 11134 7 (.node 11132 7 (.node 11129 7 (.node 11128 7 .empty .empty) .empty) (.node 11133 7 .empty .empty)) (.node 11146 21 (.node 11138 7 (.node 11137 7 .empty .empty) .empty) (.node 11160 8 .empty .empty)))))) (.node 26892 7 (.node 11941 7 (.node 11800 17 (.node 11773 7 (.node 11166 8 (.node 11165 8 (.node 11162 8 .empty .empty) .empty) (.node 11772 7 .empty .empty)) (.node 11777 7 (.node 11776 7 (.node 11774 7 .empty .empty) .empty) (.node 11778 7 .empty .empty))) (.node 11806 8 (.node 11804 8 (.node 11802 17 (.node 11801 17 .empty .empty) .empty) (.node 11805 8 .empty .empty)) (.node 11834 8 (.node 11833 8 (.node 11832 8 .empty .empty) .empty) (.node 11940 7 .empty .empty)))) (.node 11974 8 (.node 11968 17 (.node 11945 7 (.node 11944 7 (.node 11942 7 .empty .empty) .empty) (.node 11946 7 .empty .empty)) (.node 11972 8 (.node 11970 17 (.node 11969 17 .empty .empty) .empty) (.node 11973 8 .empty .empty))) (.node 12641 17 (.node 12002 8 (.node 12001 8 (.node 12000 8 .empty .empty) .empty) (.node 12640 17 .empty .empty)) (.node 12808 17 (.node 12781 17 (.node 12780 17 .empty .empty) .empty) (.node 12809 17 .empty .empty))))) (.node 27060 7 (.node 26925 8 (.node 26898 7 (.node 26896 7 (.node 26894 7 (.node 26893 7 .empty .empty) .empty) (.node 26897 7 .empty .empty)) (.node 26922 8 (.node 26921 8 (.node 26920 8 .empty .empty) .empty) (.node 26924 8 .empty .empty))) (.node 26950 8 (.node 26948 8 (.node 26927 8 (.node 26926 8 .empty .empty) .empty) (.node 26949 8 .empty .empty)) (.node 26954 8 (.node 26953 8 (.node 26952 8 .empty .empty) .empty) (.node 26955 8 .empty .empty)))) (.node 27121 8 (.node 27093 8 (.node 27089 8 (.node 27088 8 (.node 27061 7 .empty .empty) .empty) (.node 27092 8 .empty .empty)) (.node 27117 8 (.node 27116 8 (.node 27094 8 .empty .empty) .empty) (.node 27120 8 .empty .empty))) (.node 27733 8 (.node 27729 17 (.node 27728 17 (.node 27122 8 .empty .empty) .empty) (.node 27732 8 .empty .empty)) (.node 27736 8 (.node 27734 8 .empty .empty) (.node 27737 8 .empty .empty))))))) (.node 37906 17 (.node 28737 17 (.node 27929 8 (.node 27790 8 (.node 27762 8 (.node 27760 8 (.node 27757 12 (.node 27756 12 .empty .empty) .empty) (.node 27761 8 .empty .empty)) (.node 27788 8 (.node 27766 8 (.node 27765 8 .empty .empty) .empty) (.node 27789 8 .empty .empty))) (.node 27897 17 (.node 27794 8 (.node 27793 8 (.node 27792 8 .empty .empty) .empty) (.node 27896 17 .empty .empty)) (.node 27902 8 (.node 27901 8 (.node 27900 8 .empty .empty) .empty) (.node 27928 8 .empty .empty)))) (.node 27962 8 (.node 27956 8 (.node 27933 8 (.node 27932 8 (.node 27930 8 .empty .empty) .empty) (.node 27934 8 .empty .empty)) (.node 27960 8 (.node 27958 8 (.node 27957 8 .empty .empty) .empty) (.node 27961 8 .empty .empty))) (.node 28600 8 (.node 28596 15 (.node 28573 8 (.node 28572 8 .empty .empty) .empty) (.node 28597 15 .empty .empty)) (.node 28629 8 (.node 28628 8 (.node 28601 8 .empty .empty) .empty) (.node 28736 17 .empty .empty))))) (.node 37818 7 (.node 37174 7 (.node 28768 8 (.node 28764 12 (.node 28741 8 (.node 28740 8 .empty .empty) .empty) (.node 28765 12 .empty .empty)) (.node 28797 8 (.node 28796 8 (.node 28769 8 .empty .empty) .empty) (.node 37173 7 .empty .empty))) (.node 37342 7 (.node 37340 7 (.node 37202 7 (.node 37201 7 .empty .empty) .empty) (.node 37341 7 .empty .empty)) (.node 37370 7 (.node 37369 7 (.node 37368 7 .empty .empty) .empty) (.node 37817 7 .empty .empty)))) (.node 37859 7 (.node 37850 7 (.node 37823 7 (.node 37822 7 (.node 37821 7 .empty .empty) .empty) (.node 37849 7 .empty .empty)) (.node 37855 7 (.node 37854 7 (.node 37851 7 .empty .empty) .empty) (.node 37858 7 .empty .empty))) (.node 37879 7 (.node 37877 7 (.node 37874 7 (.node 37873 7 .empty .empty) .empty) (.node 37878 7 .empty .empty)) (.node 37891 21 (.node 37887 21 (.node 37886 21 .empty .empty) .empty) (.node 37905 17 .empty .empty)))))) (.node 38699 21 (.node 38059 21 (.node 38027 7 (.node 38014 7 (.node 37911 8 (.node 37910 8 (.node 37907 17 .empty .empty) .empty) (.node 38013 7 .empty .empty)) (.node 38019 7 (.node 38018 7 (.node 38017 7 .empty .empty) .empty) (.node 38026 7 .empty .empty))) (.node 38047 7 (.node 38045 7 (.node 38042 7 (.node 38041 7 .empty .empty) .empty) (.node 38046 7 .empty .empty)) (.node 38054 21 (.node 38051 7 (.node 38050 7 .empty .empty) .empty) (.node 38055 21 .empty .empty)))) (.node 38661 7 (.node 38079 8 (.node 38075 17 (.node 38074 17 (.node 38073 17 .empty .empty) .empty) (.node 38078 8 .empty .empty)) (.node 38658 7 (.node 38657 7 (.node 38656 7 .empty .empty) .empty) (.node 38659 7 .empty .empty))) (.node 38686 7 (.node 38684 7 (.node 38663 7 (.node 38662 7 .empty .empty) .empty) (.node 38685 7 .empty .empty)) (.node 38691 7 (.node 38690 7 (.node 38689 7 .empty .empty) .empty) (.node 38698 21 .empty .empty))))) (.node 38854 7 (.node 38745 17 (.node 38717 17 (.node 38714 17 (.node 38713 17 (.node 38712 17 .empty .empty) .empty) (.node 38715 17 .empty .empty)) (.node 38726 21 (.node 38719 17 (.node 38718 17 .empty .empty) .empty) (.node 38727 21 .empty .empty))) (.node 38826 7 (.node 38824 7 (.node 38747 17 (.node 38746 17 .empty .empty) .empty) (.node 38825 7 .empty .empty)) (.node 38852 7 (.node 38830 7 (.node 38829 7 .empty .empty) .empty) (.node 38853 7 .empty .empty)))) (.node 38883 17 (.node 38866 21 (.node 38858 7 (.node 38857 7 (.node 38855 7 .empty .empty) .empty) (.node 38859 7 .empty .empty)) (.node 38881 17 (.node 38880 17 (.node 38867 21 .empty .empty) .empty) (.node 38882 17 .empty .empty))) (.node 38895 21 (.node 38887 17 (.node 38886 17 (.node 38885 17 .empty .empty) .empty) (.node 38894 21 .empty .empty)) (.node 38914 17 (.node 38913 17 .empty .empty) (.node 38915 17 .empty .empty)))))))) (.node 56461 17 (.node 54686 11 (.node 53809 7 (.node 39553 17 (.node 39054 17 (.node 39034 21 (.node 39025 7 (.node 39022 7 (.node 39021 7 .empty .empty) .empty) (.node 39026 7 .empty .empty)) (.node 39050 17 (.node 39049 17 (.node 39048 17 .empty .empty) .empty) (.node 39053 17 .empty .empty))) (.node 39497 7 (.node 39082 17 (.node 39081 17 (.node 39062 21 .empty .empty) .empty) (.node 39496 7 .empty .empty)) (.node 39525 17 (.node 39524 17 (.node 39498 7 .empty .empty) .empty) (.node 39526 17 .empty .empty)))) (.node 39860 17 (.node 39693 17 (.node 39665 7 (.node 39664 7 (.node 39554 17 .empty .empty) .empty) (.node 39666 7 .empty .empty)) (.node 39721 17 (.node 39720 17 (.node 39694 17 .empty .empty) .empty) (.node 39722 17 .empty .empty))) (.node 39890 17 (.node 39888 17 (.node 39862 17 (.node 39861 17 .empty .empty) .empty) (.node 39889 17 .empty .empty)) (.node 53805 7 (.node 53778 7 (.node 53777 7 .empty .empty) .empty) (.node 53806 7 .empty .empty))))) (.node 54612 7 (.node 54005 8 (.node 53865 8 (.node 53846 11 (.node 53811 7 (.node 53810 7 .empty .empty) .empty) (.node 53847 21 .empty .empty)) (.node 53973 7 (.node 53867 8 (.node 53866 8 .empty .empty) .empty) (.node 53974 7 .empty .empty))) (.node 54033 8 (.node 54014 11 (.node 54007 8 (.node 54006 8 .empty .empty) .empty) (.node 54015 21 .empty .empty)) (.node 54136 7 (.node 54035 8 (.node 54034 8 .empty .empty) .empty) (.node 54137 7 .empty .empty)))) (.node 54647 17 (.node 54618 7 (.node 54616 7 (.node 54614 7 (.node 54613 7 .empty .empty) .empty) (.node 54617 7 .empty .empty)) (.node 54645 17 (.node 54644 17 (.node 54619 7 .empty .empty) .empty) (.node 54646 17 .empty .empty))) (.node 54673 12 (.node 54651 8 (.node 54650 8 (.node 54649 8 .empty .empty) .empty) (.node 54672 12 .empty .empty)) (.node 54677 8 (.node 54675 12 (.node 54674 12 .empty .empty) .empty) (.node 54678 8 .empty .empty)))))) (.node 55457 17 (.node 54845 8 (.node 54781 7 (.node 54703 12 (.node 54701 12 (.node 54700 12 (.node 54687 21 .empty .empty) .empty) (.node 54702 12 .empty .empty)) (.node 54707 8 (.node 54706 8 (.node 54705 8 .empty .empty) .empty) (.node 54780 7 .empty .empty))) (.node 54813 17 (.node 54786 7 (.node 54785 7 (.node 54784 7 .empty .empty) .empty) (.node 54812 17 .empty .empty)) (.node 54817 8 (.node 54815 17 (.node 54814 17 .empty .empty) .empty) (.node 54818 8 .empty .empty)))) (.node 54982 17 (.node 54873 8 (.node 54854 18 (.node 54847 8 (.node 54846 8 .empty .empty) .empty) (.node 54855 21 .empty .empty)) (.node 54980 17 (.node 54875 8 (.node 54874 8 .empty .empty) .empty) (.node 54981 17 .empty .empty))) (.node 55042 8 (.node 55022 18 (.node 55014 8 (.node 55013 8 .empty .empty) .empty) (.node 55041 8 .empty .empty)) (.node 55454 17 (.node 55453 17 (.node 55452 17 .empty .empty) .empty) (.node 55456 17 .empty .empty))))) (.node 55625 17 (.node 55510 12 (.node 55484 17 (.node 55481 12 (.node 55480 12 (.node 55458 17 .empty .empty) .empty) (.node 55482 12 .empty .empty)) (.node 55508 12 (.node 55486 17 (.node 55485 17 .empty .empty) .empty) (.node 55509 12 .empty .empty))) (.node 55542 12 (.node 55514 12 (.node 55513 12 (.node 55512 12 .empty .empty) .empty) (.node 55541 12 .empty .empty)) (.node 55622 17 (.node 55621 17 (.node 55620 17 .empty .empty) .empty) (.node 55624 17 .empty .empty)))) (.node 55710 12 (.node 55680 12 (.node 55653 17 (.node 55652 17 (.node 55626 17 .empty .empty) .empty) (.node 55654 17 .empty .empty)) (.node 55708 12 (.node 55682 12 (.node 55681 12 .empty .empty) .empty) (.node 55709 12 .empty .empty))) (.node 56293 15 (.node 55822 17 (.node 55821 17 (.node 55820 17 .empty .empty) .empty) (.node 56292 15 .empty .empty)) (.node 56321 15 (.node 56320 15 .empty .empty) (.node 56460 17 .empty .empty))))))) (.node 81050 7 (.node 65775 21 (.node 65571 7 (.node 64281 7 (.node 64253 7 (.node 56656 25 (.node 56517 12 (.node 56516 12 .empty .empty) .empty) (.node 56657 25 .empty .empty)) (.node 64262 7 (.node 64255 7 (.node 64254 7 .empty .empty) .empty) (.node 64263 7 .empty .empty))) (.node 64430 7 (.node 64421 7 (.node 64283 7 (.node 64282 7 .empty .empty) .empty) (.node 64422 7 .empty .empty)) (.node 65569 7 (.node 64450 7 (.node 64449 7 .empty .empty) .empty) (.node 65570 7 .empty .empty)))) (.node 65630 17 (.node 65598 7 (.node 65579 7 (.node 65575 7 (.node 65574 7 .empty .empty) .empty) (.node 65597 7 .empty .empty)) (.node 65603 7 (.node 65602 7 (.node 65599 7 .empty .empty) .empty) (.node 65607 21 .empty .empty))) (.node 65742 7 (.node 65738 7 (.node 65737 7 (.node 65631 17 .empty .empty) .empty) (.node 65739 7 .empty .empty)) (.node 65771 7 (.node 65770 7 (.node 65743 7 .empty .empty) .empty) (.node 65774 11 .empty .empty))))) (.node 66437 17 (.node 65938 7 (.node 65807 11 (.node 65799 17 (.node 65798 17 (.node 65779 11 .empty .empty) .empty) (.node 65802 11 .empty .empty)) (.node 65934 7 (.node 65933 7 (.node 65915 7 .empty .empty) .empty) (.node 65935 7 .empty .empty))) (.node 65967 17 (.node 65943 21 (.node 65942 11 (.node 65939 7 .empty .empty) .empty) (.node 65966 17 .empty .empty)) (.node 66410 7 (.node 66409 7 (.node 65970 11 .empty .empty) .empty) (.node 66411 7 .empty .empty)))) (.node 66745 7 (.node 66579 7 (.node 66577 7 (.node 66439 17 (.node 66438 17 .empty .empty) .empty) (.node 66578 7 .empty .empty)) (.node 66614 11 (.node 66606 17 (.node 66605 17 .empty .empty) .empty) (.node 66615 21 .empty .empty))) (.node 66783 21 (.node 66774 17 (.node 66773 17 (.node 66746 7 .empty .empty) .empty) (.node 66775 17 .empty .empty)) (.node 66942 17 (.node 66941 17 .empty .empty) (.node 81049 7 .empty .empty)))))) (.node 82603 18 (.node 81731 17 (.node 81563 17 (.node 81526 7 (.node 81218 7 (.node 81217 7 (.node 81216 7 .empty .empty) .empty) (.node 81525 7 .empty .empty)) (.node 81531 7 (.node 81530 7 (.node 81529 7 .empty .empty) .empty) (.node 81562 17 .empty .empty))) (.node 81694 7 (.node 81591 12 (.node 81590 12 (.node 81567 11 .empty .empty) .empty) (.node 81693 7 .empty .empty)) (.node 81699 7 (.node 81698 7 (.node 81697 7 .empty .empty) .empty) (.node 81730 17 .empty .empty)))) (.node 82398 12 (.node 81931 18 (.node 81762 11 (.node 81735 11 (.node 81734 11 .empty .empty) .empty) (.node 81763 11 .empty .empty)) (.node 82371 17 (.node 82370 17 (.node 82369 17 .empty .empty) .empty) (.node 82397 12 .empty .empty))) (.node 82537 17 (.node 82426 12 (.node 82425 12 (.node 82399 12 .empty .empty) .empty) (.node 82427 12 .empty .empty)) (.node 82575 9 (.node 82539 17 (.node 82538 17 .empty .empty) .empty) (.node 82602 9 .empty .empty))))) (.node 93690 11 (.node 91335 7 (.node 83206 12 (.node 82771 18 (.node 82706 17 (.node 82705 17 .empty .empty) .empty) (.node 83205 12 .empty .empty)) (.node 91311 7 (.node 83234 12 (.node 83233 12 .empty .empty) .empty) (.node 91334 7 .empty .empty))) (.node 93490 7 (.node 91362 7 (.node 91343 7 (.node 91338 7 .empty .empty) .empty) (.node 91363 7 .empty .empty)) (.node 93658 7 (.node 93495 11 (.node 93491 7 .empty .empty) .empty) (.node 93659 7 .empty .empty)))) (.node 109483 11 (.node 108138 11 (.node 108130 7 (.node 108129 7 (.node 107634 11 .empty .empty) .empty) (.node 108131 7 .empty .empty)) (.node 108298 7 (.node 108297 7 (.node 108139 11 .empty .empty) .empty) (.node 109455 11 .empty .empty))) (.node 135187 7 (.node 134542 11 (.node 134427 7 (.node 134426 7 .empty .empty) .empty) (.node 134547 11 .empty .empty)) (.node 135211 7 (.node 135210 7 .empty .empty) (.node 135214 11 .empty .empty)))))))))
end MacdonaldReducedData

namespace MacdonaldReducedPacked
open MacdonaldFlow MacdonaldReducedData
noncomputable def wordDivisor : ℕ → ℕ → ℕ
  | 0,0 => 0x1
  | 0,1 => 0x4000000000000
  | 0,2 => 0x10000000000000000000000000
  | 0,3 => 0x40000000000000000000000000000000000000
  | 0,4 => 0x100000000000000000000000000000000000000000000000000
  | 0,5 => 0x400000000000000000000000000000000000000000000000000000000000000
  | 0,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,7 => 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,0 => 0x1
  | 1,1 => 0x1000000000000000
  | 1,2 => 0x1000000000000000000000000000000
  | 1,3 => 0x1000000000000000000000000000000000000000000000
  | 1,4 => 0x1000000000000000000000000000000000000000000000000000000000000
  | 1,5 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,7 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,0 => 0x1
  | 2,1 => 0x400000000000000000
  | 2,2 => 0x100000000000000000000000000000000000
  | 2,3 => 0x40000000000000000000000000000000000000000000000000000
  | 2,4 => 0x10000000000000000000000000000000000000000000000000000000000000000000000
  | 2,5 => 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,7 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,0 => 0x1
  | 3,1 => 0x100000000000000000000
  | 3,2 => 0x10000000000000000000000000000000000000000
  | 3,3 => 0x1000000000000000000000000000000000000000000000000000000000000
  | 3,4 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,5 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,7 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,0 => 0x1
  | 4,1 => 0x40000000000000000000000
  | 4,2 => 0x1000000000000000000000000000000000000000000000
  | 4,3 => 0x40000000000000000000000000000000000000000000000000000000000000000000
  | 4,4 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,5 => 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,7 => 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5,0 => 0x1
  | 5,1 => 0x10000000000000000000000000
  | 5,2 => 0x100000000000000000000000000000000000000000000000000
  | 5,3 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5,4 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5,5 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5,6 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5,7 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _,_ => 1
noncomputable def wordModulus : ℕ → ℕ
  | 0 => 0x4000000000000
  | 1 => 0x1000000000000000
  | 2 => 0x400000000000000000
  | 3 => 0x100000000000000000000
  | 4 => 0x40000000000000000000000
  | 5 => 0x10000000000000000000000000
  | _ => 1
noncomputable def maskDivisor : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | _ => 1
noncomputable def refDivisor : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x400
  | 2 => 0x100000
  | 3 => 0x40000000
  | 4 => 0x10000000000
  | 5 => 0x4000000000000
  | 6 => 0x1000000000000000
  | _ => 1
noncomputable def depthOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 5
  | 4 => 9
  | 5 => 18
  | 6 => 33
  | 7 => 58
  | 8 => 113
  | 9 => 212
  | 10 => 348
  | 11 => 640
  | 12 => 1027
  | 13 => 1385
  | 14 => 2078
  | 15 => 2696
  | 16 => 3254
  | 17 => 3766
  | 18 => 4380
  | 19 => 5016
  | 20 => 5637
  | 21 => 6395
  | 22 => 6866
  | 23 => 7309
  | _ => 0
noncomputable def N : ℕ := 7651
noncomputable def stateBase : ℕ := 141120
noncomputable def valueBase : ℕ := 2048
noncomputable def readRecord (i : ℕ) : ℕ := forceNat i fun j =>
  match lookupCode codeData j with
  | ⟨start,cnt,word⟩ => word / wordDivisor cnt (j-start) % wordModulus cnt
noncomputable def weights : Fin 7 → ℕ := ![23520,3360,840,168,28,4,1]
noncomputable def bases : Fin 7 → ℕ := ![6,7,4,5,6,7,4]
noncomputable def encode (s : State) : ℕ := ∑ c,(s c).toNat*weights c
noncomputable def decodeState (u : ℕ) : State := fun c => ((u/weights c%bases c : ℕ) : ℤ)
noncomputable def lowerCount : ℕ → ℕ → ℕ
  | _,0 => 0
  | u,k+1 => u%2+lowerCount (u/2) k
noncomputable def decode (u : ℕ) : Row := forceNat u fun u =>
  forceNat (u/128%8589934592) fun dat =>
  forceNat (dat/valueBase) fun key =>
  forceNat (key/stateBase) fun n =>
  forceNat (key%stateBase) fun st =>
  forceNat (u%128) fun mask =>
  forceNat (u/1125899906842624) fun dc =>
  { depth := n,state := decodeState st,value := ((dat%valueBase : ℕ) : ℤ),
    deps := fun k =>
      if mask/(maskDivisor k.val)%2=0 then 0 else
        let rank := lowerCount mask k.val
        depthOffset (n-1)+(dc/(refDivisor rank)%1024)+1 }
noncomputable def table : Fin N → Row := fun i => decode (readRecord i.val)
noncomputable def findIndex (key : ℕ) : ℕ := forceNat key (fun key => lookupKey keyTree key)
noncomputable def rowHints (i : Fin N) : ℕ × ℕ :=
  forceNat (readRecord i.val) fun u => (u/1099511627776%32,u/35184372088832%32)
noncomputable def checkAt (i : ℕ) : Bool :=
  if h : i  <  N then rowCheckAffine stepVec guards table rowHints ⟨i,h⟩ else false
end MacdonaldReducedPacked

namespace MacdonaldReducedPacked
open MacdonaldFlow MacdonaldReducedData

noncomputable def queryHint (s : State) : ℕ :=
  if s 0  <  0 then 0 else if s 1  <  0 then 1 else if s 2  <  0 then 2 else
  if s 3  <  0 then 3 else if s 4  <  0 then 4 else if s 5  <  0 then 5 else
  if s 6  <  0 then 6 else lookupKey queryHintTree (encode s)

noncomputable def rowMatch (s : State) (j : ℕ) : Bool :=
  if h : j  <  N then decide ((table ⟨j,h⟩).depth=23) && eq7 (table ⟨j,h⟩).state s else false

noncomputable def queryGuard (s : State) : Bool :=
  forceNat (queryHint s) fun g => guardHint guards 23 s g

noncomputable def queryCheckCore (s : State) : Bool :=
  queryGuard s || forceNat (findIndex (23*stateBase+encode s)) (rowMatch s)

noncomputable def queryValueCore (s : State) : ℤ :=
  if queryGuard s then 0 else
    forceNat (findIndex (23*stateBase+encode s)) fun j => (fetched table j).value

noncomputable def queryCheck (s : State) : Bool := forceState s queryCheckCore
noncomputable def queryValue (s : State) : ℤ := forceState s queryValueCore

theorem rowMatch_sound (s : State) (j : ℕ) (h : rowMatch s j=true) :
    ∃ hj : j  <  N,(table ⟨j,hj⟩).depth=23 ∧ (table ⟨j,hj⟩).state=s := by
  unfold rowMatch at h
  split_ifs at h with hj
  · exact ⟨hj,by simpa only [Bool.and_eq_true,decide_eq_true_eq,eq7_iff] using h⟩

theorem queryGuard_zero (s : State) (h : queryGuard s=true) : eval stepVec 23 s=0 := by
  have hg : ∃ l ∈ guards 23,dot l s  <  0 := by
    apply guardHint_negative guards 23 s (queryHint s)
    simpa only [queryGuard,forceNat_eq] using h
  obtain ⟨l,hl,hneg⟩ := hg
  exact eval_zero_of_dot_neg stepVec l 23 s (guard_valid 23 l hl) hneg

theorem query_sound (hall : ∀ i : Fin N,eval stepVec (table i).depth (table i).state=(table i).value)
    (s : State) (h : queryCheck s=true) : eval stepVec 23 s=queryValue s := by
  simp only [queryCheck,forceState_eq,queryCheckCore,forceNat_eq,Bool.or_eq_true] at h
  by_cases hg : queryGuard s=true
  · simpa only [queryValue,forceState_eq,queryValueCore,if_pos hg] using queryGuard_zero s hg
  · have hr := h.resolve_left hg
    obtain ⟨hj,hd,hs⟩ := rowMatch_sound s _ hr
    have he := hall ⟨findIndex (23*stateBase+encode s),hj⟩
    rw [hd,hs] at he
    simpa only [queryValue,forceState_eq,queryValueCore,if_neg hg,forceNat_eq,
      fetched,dif_pos hj] using he

end MacdonaldReducedPacked

namespace MacdonaldReducedWitness
open MacdonaldFlow MacdonaldReducedPacked MacdonaldWitness
open scoped BigOperators

theorem inf_bool_sound {A : Type*} (S : Finset A) (f : A → Bool)
    (h : S.inf f=true) (a : A) (ha : a ∈ S) : f a=true := by
  have hh := Finset.inf_le (f := f) ha
  rw [h] at hh
  exact Bool.eq_true_of_true_le hh

noncomputable def queryFamily : Bool := MacdonaldReduced.goodSets.inf (fun s => goodPerms.inf (fun p =>
  queryCheck (queryState s p)))

noncomputable def denominatorOrder : Fin 23 ≃ Fin 23 where
  toFun := fun i => ![18,20,22,21,19,17,12,10,8,0,2,1,5,4,16,7,6,13,11,14,15,3,9] i
  invFun := fun i => ![9,11,10,21,13,12,16,15,8,22,7,18,6,17,19,20,14,5,0,4,1,3,2] i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reduced_step_eq : ∀ j : Fin 23,
    stepVec j.val=cancelledVec (denominatorOrder j).val := by decide +kernel

theorem eval_reduced_eq (s : State) : eval stepVec 23 s=eval cancelledVec 23 s :=
  eval_reindex denominatorOrder cancelledVec stepVec reduced_step_eq s

theorem checked_coefficient (hall : ∀ i : Fin N,eval stepVec (table i).depth (table i).state=(table i).value)
    (h : queryFamily=true) : MacdonaldModel.coefficient rows box nu 5 5=
    ∑ s ∈ MacdonaldReduced.goodSets,(-1 : ℤ)^s.card * ∑ p ∈ goodPerms,
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*queryValue (queryState s p) := by
  rw [MacdonaldReduced.coefficient_eq_good]
  apply Finset.sum_congr rfl
  intro s hs
  apply congrArg (fun z : ℤ => (-1 : ℤ)^s.card*z)
  apply Finset.sum_congr rfl
  intro p hp
  rw [← eval_reduced_eq,query_sound hall _ (inf_bool_sound goodPerms _
    (inf_bool_sound MacdonaldReduced.goodSets _ h s hs) p hp)]

end MacdonaldReducedWitness

namespace MacdonaldReducedWitness
open MacdonaldFlow MacdonaldReducedPacked MacdonaldModel MacdonaldWitness
open scoped BigOperators

noncomputable def setTag (s : Finset (Root 6)) : ℕ :=
  (if qr 1 ∈ s then 1 else 0)+(if qr 2 ∈ s then 2 else 0)+
  (if qr 3 ∈ s then 4 else 0)+(if qr 4 ∈ s then 8 else 0)+
  (if qr 6 ∈ s then 16 else 0)+(if qr 7 ∈ s then 32 else 0)

theorem setTag_lt (s : Finset (Root 6)) : setTag s  <  64 := by
  unfold setTag
  split_ifs <;> omega

noncomputable def tagFin (s : Finset (Root 6)) : Fin 64 := ⟨setTag s,setTag_lt s⟩
noncomputable def blockSets (k : Fin 64) : Finset (Finset (Root 6)) :=
  MacdonaldReduced.goodSets.filter (fun s => tagFin s=k)

noncomputable def queryBlock (k : Fin 64) : Bool :=
  (blockSets k).inf (fun s => goodPerms.inf (fun p => queryCheck (queryState s p)))

noncomputable def valueBlock (k : Fin 64) : ℤ :=
  ∑ s ∈ blockSets k,(-1 : ℤ)^s.card * ∑ p ∈ goodPerms,
    ((Equiv.Perm.sign p : ℤˣ) : ℤ)*queryValue (queryState s p)

noncomputable def blockValues : Fin 64 → ℤ := ![48,-22,-11,2,-10,3,0,0,-23,7,4,0,5,-1,0,0,-4,2,-1,0,0,0,0,0,2,0,0,0,0,0,0,0,-19,7,2,0,2,0,1,0,10,-2,-1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem queries_from_blocks (h : ∀ k : Fin 64,queryBlock k=true) : queryFamily=true := by
  unfold queryFamily
  apply Bool.eq_true_of_true_le
  apply Finset.le_inf
  intro s hs
  apply Finset.le_inf
  intro p hp
  have hbs : s ∈ blockSets (tagFin s) := by simp [blockSets,hs]
  have hc := inf_bool_sound goodPerms _
    (inf_bool_sound (blockSets (tagFin s)) _ (h (tagFin s)) s hbs) p hp
  rw [hc]

theorem checked_coefficient_blocks
    (hall : ∀ i : Fin N,eval stepVec (table i).depth (table i).state=(table i).value)
    (h : ∀ k : Fin 64,queryBlock k=true) :
    coefficient rows box nu 5 5=∑ k : Fin 64,valueBlock k := by
  rw [checked_coefficient hall (queries_from_blocks h)]
  exact (Finset.sum_fiberwise MacdonaldReduced.goodSets tagFin (fun s =>
    (-1 : ℤ)^s.card * ∑ p ∈ goodPerms,
      ((Equiv.Perm.sign p : ℤˣ) : ℤ)*queryValue (queryState s p))).symm

theorem coefficient_value
    (hall : ∀ i : Fin N,eval stepVec (table i).depth (table i).state=(table i).value)
    (hq : ∀ k : Fin 64,queryBlock k=true)
    (hv : ∀ k : Fin 64,valueBlock k=blockValues k) : coefficient rows box nu 5 5= -1 := by
  rw [checked_coefficient_blocks hall hq]
  calc
    _ = ∑ k : Fin 64,blockValues k := Finset.sum_congr rfl (fun k hk => hv k)
    _ = -1 := by decide +kernel

end MacdonaldReducedWitness

namespace MacdonaldWitnessFast
open MacdonaldWitness
noncomputable def perm0 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,2,3,4,5], invFun := ![0,1,2,3,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm1 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,2,3,5,4], invFun := ![0,1,2,3,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm2 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,2,4,3,5], invFun := ![0,1,2,4,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm3 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,2,5,3,4], invFun := ![0,1,2,4,5,3],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm4 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,3,2,4,5], invFun := ![0,1,3,2,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm5 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,3,2,5,4], invFun := ![0,1,3,2,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm6 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,1,3,4,2,5], invFun := ![0,1,4,2,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm7 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,1,3,4,5], invFun := ![0,2,1,3,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm8 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,1,3,5,4], invFun := ![0,2,1,3,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm9 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,1,4,3,5], invFun := ![0,2,1,4,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm10 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,1,5,3,4], invFun := ![0,2,1,4,5,3],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm11 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,3,1,4,5], invFun := ![0,3,1,2,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm12 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,2,3,1,5,4], invFun := ![0,3,1,2,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm13 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,3,1,2,4,5], invFun := ![0,2,3,1,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm14 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,3,1,2,5,4], invFun := ![0,2,3,1,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm15 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,3,1,4,2,5], invFun := ![0,2,4,1,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm16 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,3,2,1,4,5], invFun := ![0,3,2,1,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm17 : Equiv.Perm (Fin 6) :=
  { toFun := ![0,3,2,1,5,4], invFun := ![0,3,2,1,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm18 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,2,3,4,5], invFun := ![1,0,2,3,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm19 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,2,3,5,4], invFun := ![1,0,2,3,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm20 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,2,4,3,5], invFun := ![1,0,2,4,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm21 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,2,5,3,4], invFun := ![1,0,2,4,5,3],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm22 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,3,2,4,5], invFun := ![1,0,3,2,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm23 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,3,2,5,4], invFun := ![1,0,3,2,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm24 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,0,3,4,2,5], invFun := ![1,0,4,2,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm25 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,0,3,4,5], invFun := ![2,0,1,3,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm26 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,0,3,5,4], invFun := ![2,0,1,3,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm27 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,0,4,3,5], invFun := ![2,0,1,4,3,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm28 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,0,5,3,4], invFun := ![2,0,1,4,5,3],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm29 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,3,0,4,5], invFun := ![3,0,1,2,4,5],
    left_inv := by decide +kernel, right_inv := by decide +kernel }
noncomputable def perm30 : Equiv.Perm (Fin 6) :=
  { toFun := ![1,2,3,0,5,4], invFun := ![3,0,1,2,5,4],
    left_inv := by decide +kernel, right_inv := by decide +kernel }

noncomputable def permsFast : Finset (Equiv.Perm (Fin 6)) :=
  {perm0, perm1, perm2, perm3, perm4, perm5, perm6, perm7, perm8, perm9, perm10, perm11, perm12, perm13, perm14, perm15, perm16, perm17, perm18, perm19, perm20, perm21, perm22, perm23, perm24, perm25, perm26, perm27, perm28, perm29, perm30}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fast_valid : ∀ p ∈ permsFast,∀ c : Fin 7,
    0 ≤ MacdonaldFlow.pack 0 0 (targetWeight p) c := by
  intro p hp
  simp only [permsFast,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def good_card : goodPerms.card=31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fast_card : permsFast.card=31 := by decide +kernel

theorem permsFast_eq : permsFast=goodPerms := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,fast_valid p hp⟩
  · rw [fast_card,good_card]

end MacdonaldWitnessFast

namespace MacdonaldReducedWitness
open MacdonaldFlow MacdonaldReducedPacked MacdonaldModel MacdonaldWitness

-- Logical wrappers keep collection of independently checked blocks inexpensive.
structure CheckedChunk (c : Fin 60) : Prop where
  ok : allFrom checkAt (c.val*128) (min 128 (N-c.val*128))=true

structure CheckedQueries (k : Fin 64) : Prop where
  ok : queryBlock k=true

structure CheckedValue (k : Fin 64) : Prop where
  ok : valueBlock k=blockValues k

theorem rows_of_chunks (hc : ∀ c : Fin 60,CheckedChunk c) :
    ∀ i : Fin N,strictRowOK stepVec guards table i := by
  intro i
  have hi : i.val  <  7651 := i.isLt
  let c : Fin 60 := ⟨i.val/128,by omega⟩
  have hlo : c.val*128 ≤ i.val := by dsimp only [c]; omega
  have hhi : i.val < c.val*128+min 128 (N-c.val*128) := by
    dsimp only [c,N]
    omega
  have hb := allFrom_sound checkAt (c.val*128) (min 128 (N-c.val*128))
    (hc c).ok i.val hlo hhi
  change (if h : i.val < N then rowCheckAffine stepVec guards table rowHints ⟨i.val,h⟩ else false)=true at hb
  rw [dif_pos i.isLt] at hb
  exact rowCheckAffine_sound stepVec guards table rowHints i hb

theorem values_of_chunks (hc : ∀ c : Fin 60,CheckedChunk c) :
    ∀ i : Fin N,eval stepVec (table i).depth (table i).state=(table i).value := by
  intro i
  exact strict_certificate_sound stepVec guards guard_valid table (rows_of_chunks hc) i

theorem counter_from_checks (hc : ∀ c : Fin 60,CheckedChunk c)
    (hq : ∀ k : Fin 64,CheckedQueries k) (hv : ∀ k : Fin 64,CheckedValue k) :
    ¬Target := by
  apply MacdonaldWitness.disproof_of_value
  exact MacdonaldReducedWitness.coefficient_value (MacdonaldReducedWitness.values_of_chunks hc) (fun k => (hq k).ok) (fun k => (hv k).ok)

end MacdonaldReducedWitness

open scoped BigOperators
namespace MacdonaldCertified

theorem sum_sound {A : Type*} (s : Finset A) (C : A → WithTop ℤ) (F : A → ℤ) (z : ℤ)
    (hf : ∀ a ∈ s,∀ c : ℤ,C a=(c : WithTop ℤ) → F a=c)
    (h : ∑ a ∈ s,C a=(z : WithTop ℤ)) : ∑ a ∈ s,F a=z := by
  have hn : ∑ a ∈ s,C a ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  have hi := WithTop.sum_ne_top.mp hn
  have he (a) (ha : a ∈ s) : C a=(F a : WithTop ℤ) := by
    obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (hi a ha)
    rw [hf a ha c hc.symm]
    exact hc.symm
  apply WithTop.coe_injective
  rw [WithTop.coe_sum]
  exact (Finset.sum_congr rfl (fun a ha => (he a ha).symm)).trans h

end MacdonaldCertified

namespace MacdonaldReducedPacked
open MacdonaldFlow

noncomputable def certifiedTermCore (w : ℤ) (s : State) : WithTop ℤ :=
  if queryGuard s then (0 : ℤ) else
    forceNat (findIndex (23*stateBase+encode s)) fun j =>
      if rowMatch s j then ((w*(fetched table j).value : ℤ) : WithTop ℤ) else ⊤

noncomputable def certifiedTerm (w : ℤ) (s : State) : WithTop ℤ :=
  forceState s (certifiedTermCore w)

theorem certifiedTerm_spec (w : ℤ) (s : State) (z : ℤ)
    (h : certifiedTerm w s=(z : WithTop ℤ)) :
    queryCheck s=true ∧ w*queryValue s=z := by
  simp only [certifiedTerm,forceState_eq,certifiedTermCore,forceNat_eq] at h
  by_cases hg : queryGuard s=true
  · have hz : (0 : ℤ)=z := WithTop.coe_injective (by simpa only [if_pos hg] using h)
    constructor
    · simp only [queryCheck,forceState_eq,queryCheckCore,hg,Bool.true_or]
    · simpa only [queryValue,forceState_eq,queryValueCore,if_pos hg,mul_zero] using hz
  · by_cases hr : rowMatch s (findIndex (23*stateBase+encode s))=true
    · have hz : w*(fetched table (findIndex (23*stateBase+encode s))).value=z :=
        WithTop.coe_injective (by simpa only [if_neg hg,if_pos hr] using h)
      constructor
      · simp only [queryCheck,forceState_eq,queryCheckCore,forceNat_eq,hr,Bool.or_true]
      · simpa only [queryValue,forceState_eq,queryValueCore,if_neg hg,forceNat_eq] using hz
    · have hh : (⊤ : WithTop ℤ)=(z : WithTop ℤ) := by
        simpa only [if_neg hg,if_neg hr] using h
      exact (WithTop.top_ne_coe hh).elim

end MacdonaldReducedPacked

namespace MacdonaldReducedWitness
open MacdonaldFlow MacdonaldReducedPacked MacdonaldModel MacdonaldWitness
open scoped BigOperators

noncomputable def certifiedBlock (k : Fin 64) : WithTop ℤ :=
  ∑ s ∈ blockSets k,∑ p ∈ goodPerms,
    certifiedTerm (((-1 : ℤ)^s.card)*((Equiv.Perm.sign p : ℤˣ) : ℤ)) (queryState s p)

theorem certifiedBlock_queries (k : Fin 64) (z : ℤ)
    (h : certifiedBlock k=(z : WithTop ℤ)) : queryBlock k=true := by
  have hn : certifiedBlock k ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  unfold certifiedBlock at hn
  have hs := WithTop.sum_ne_top.mp hn
  unfold queryBlock
  apply Bool.eq_true_of_true_le
  apply Finset.le_inf
  intro s hsm
  apply Finset.le_inf
  intro p hpm
  have hp := WithTop.sum_ne_top.mp (hs s hsm) p hpm
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hp
  rw [(certifiedTerm_spec _ _ _ hv.symm).1]

theorem certifiedBlock_value (k : Fin 64) (z : ℤ)
    (h : certifiedBlock k=(z : WithTop ℤ)) : valueBlock k=z := by
  unfold valueBlock
  apply MacdonaldCertified.sum_sound (blockSets k)
    (fun s => ∑ p ∈ goodPerms,
      certifiedTerm (((-1 : ℤ)^s.card)*((Equiv.Perm.sign p : ℤˣ) : ℤ)) (queryState s p))
  · intro s hs c hc
    rw [Finset.mul_sum]
    apply MacdonaldCertified.sum_sound goodPerms
      (fun p => certifiedTerm (((-1 : ℤ)^s.card)*((Equiv.Perm.sign p : ℤˣ) : ℤ))
        (queryState s p))
    · intro p hp v hv
      simpa only [mul_assoc] using (certifiedTerm_spec _ _ _ hv).2
    · exact hc
  · exact h

end MacdonaldReducedWitness

namespace MacdonaldWitness
open MacdonaldFlow MacdonaldModel
noncomputable def queryStateForced (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6)) : State :=
  forceInt (5-(numQ s : ℤ)) fun a => forceInt (5-numT s) fun b =>
  forceInt (targetWeight p 0-numW s 0) fun w0 =>
  forceInt (targetWeight p 1-numW s 1) fun w1 =>
  forceInt (targetWeight p 2-numW s 2) fun w2 =>
  forceInt (targetWeight p 3-numW s 3) fun w3 =>
  forceInt (targetWeight p 4-numW s 4) fun w4 =>
  ![a,b,w0,w0+w1,w0+w1+w2,w0+w1+w2+w3,w0+w1+w2+w3+w4]

theorem queryStateForced_eq (s : Finset (Root 6)) (p : Equiv.Perm (Fin 6)) :
    queryStateForced s p=queryState s p := by
  simp only [queryStateForced,forceInt_eq,queryState,pack,Pi.sub_apply]

end MacdonaldWitness

namespace MacdonaldReducedWitness
open MacdonaldFlow MacdonaldReducedPacked MacdonaldModel
structure CheckedFused (k : Fin 64) : Prop where
  ok : certifiedBlock k=(blockValues k : WithTop ℤ)
theorem counter_from_fused (hc : ∀ c : Fin 60,CheckedChunk c)
    (hf : ∀ k : Fin 64,CheckedFused k) : ¬Target := by
  apply counter_from_checks hc
  · intro k
    exact ⟨certifiedBlock_queries k (blockValues k) (hf k).ok⟩
  · intro k
    exact ⟨certifiedBlock_value k (blockValues k) (hf k).ok⟩
end MacdonaldReducedWitness

namespace MacdonaldReducedWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canonical_disproof_of_fused (hc : ∀ c : Fin 60,CheckedChunk c)
    (hf : ∀ k : Fin 64,CheckedFused k) :
    ¬ (type_of% @OMA.S_arxiv_2307_06517.main) := by
  change ¬MacdonaldModel.Target
  exact counter_from_fused hc hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof0 : CheckedChunk (⟨0,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof1 : CheckedChunk (⟨1,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof2 : CheckedChunk (⟨2,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof3 : CheckedChunk (⟨3,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof4 : CheckedChunk (⟨4,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof5 : CheckedChunk (⟨5,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof6 : CheckedChunk (⟨6,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof7 : CheckedChunk (⟨7,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof8 : CheckedChunk (⟨8,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof9 : CheckedChunk (⟨9,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof10 : CheckedChunk (⟨10,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof11 : CheckedChunk (⟨11,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof12 : CheckedChunk (⟨12,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof13 : CheckedChunk (⟨13,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof14 : CheckedChunk (⟨14,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof15 : CheckedChunk (⟨15,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof16 : CheckedChunk (⟨16,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof17 : CheckedChunk (⟨17,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof18 : CheckedChunk (⟨18,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof19 : CheckedChunk (⟨19,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof20 : CheckedChunk (⟨20,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof21 : CheckedChunk (⟨21,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof22 : CheckedChunk (⟨22,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof23 : CheckedChunk (⟨23,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof24 : CheckedChunk (⟨24,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof25 : CheckedChunk (⟨25,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof26 : CheckedChunk (⟨26,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof27 : CheckedChunk (⟨27,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof28 : CheckedChunk (⟨28,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof29 : CheckedChunk (⟨29,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof30 : CheckedChunk (⟨30,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof31 : CheckedChunk (⟨31,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof32 : CheckedChunk (⟨32,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof33 : CheckedChunk (⟨33,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof34 : CheckedChunk (⟨34,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof35 : CheckedChunk (⟨35,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof36 : CheckedChunk (⟨36,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof37 : CheckedChunk (⟨37,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof38 : CheckedChunk (⟨38,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof39 : CheckedChunk (⟨39,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof40 : CheckedChunk (⟨40,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof41 : CheckedChunk (⟨41,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof42 : CheckedChunk (⟨42,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof43 : CheckedChunk (⟨43,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof44 : CheckedChunk (⟨44,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof45 : CheckedChunk (⟨45,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof46 : CheckedChunk (⟨46,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof47 : CheckedChunk (⟨47,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof48 : CheckedChunk (⟨48,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof49 : CheckedChunk (⟨49,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof50 : CheckedChunk (⟨50,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof51 : CheckedChunk (⟨51,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof52 : CheckedChunk (⟨52,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof53 : CheckedChunk (⟨53,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof54 : CheckedChunk (⟨54,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof55 : CheckedChunk (⟨55,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof56 : CheckedChunk (⟨56,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof57 : CheckedChunk (⟨57,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof58 : CheckedChunk (⟨58,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rowProof59 : CheckedChunk (⟨59,by decide⟩ : Fin 60) := by
  constructor
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof0 : CheckedFused (⟨0,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof1 : CheckedFused (⟨1,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof2 : CheckedFused (⟨2,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof3 : CheckedFused (⟨3,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof4 : CheckedFused (⟨4,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof5 : CheckedFused (⟨5,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof6 : CheckedFused (⟨6,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof7 : CheckedFused (⟨7,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof8 : CheckedFused (⟨8,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof9 : CheckedFused (⟨9,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof10 : CheckedFused (⟨10,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof11 : CheckedFused (⟨11,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof12 : CheckedFused (⟨12,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof13 : CheckedFused (⟨13,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof14 : CheckedFused (⟨14,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof15 : CheckedFused (⟨15,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof16 : CheckedFused (⟨16,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof17 : CheckedFused (⟨17,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof18 : CheckedFused (⟨18,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof19 : CheckedFused (⟨19,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof20 : CheckedFused (⟨20,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof21 : CheckedFused (⟨21,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof22 : CheckedFused (⟨22,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof23 : CheckedFused (⟨23,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof24 : CheckedFused (⟨24,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof25 : CheckedFused (⟨25,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof26 : CheckedFused (⟨26,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof27 : CheckedFused (⟨27,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof28 : CheckedFused (⟨28,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof29 : CheckedFused (⟨29,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof30 : CheckedFused (⟨30,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof31 : CheckedFused (⟨31,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof32 : CheckedFused (⟨32,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof33 : CheckedFused (⟨33,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof34 : CheckedFused (⟨34,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof35 : CheckedFused (⟨35,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof36 : CheckedFused (⟨36,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof37 : CheckedFused (⟨37,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof38 : CheckedFused (⟨38,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof39 : CheckedFused (⟨39,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof40 : CheckedFused (⟨40,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof41 : CheckedFused (⟨41,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof42 : CheckedFused (⟨42,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof43 : CheckedFused (⟨43,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof44 : CheckedFused (⟨44,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof45 : CheckedFused (⟨45,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof46 : CheckedFused (⟨46,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof47 : CheckedFused (⟨47,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof48 : CheckedFused (⟨48,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof49 : CheckedFused (⟨49,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof50 : CheckedFused (⟨50,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof51 : CheckedFused (⟨51,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof52 : CheckedFused (⟨52,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof53 : CheckedFused (⟨53,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof54 : CheckedFused (⟨54,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof55 : CheckedFused (⟨55,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof56 : CheckedFused (⟨56,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof57 : CheckedFused (⟨57,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof58 : CheckedFused (⟨58,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof59 : CheckedFused (⟨59,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof60 : CheckedFused (⟨60,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof61 : CheckedFused (⟨61,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof62 : CheckedFused (⟨62,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fusedProof63 : CheckedFused (⟨63,by decide⟩ : Fin 64) := by
  constructor
  unfold certifiedBlock
  rw [← MacdonaldWitnessFast.permsFast_eq]
  simp_rw [← MacdonaldWitness.queryStateForced_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRows : ∀ c : Fin 60,CheckedChunk c := by
  intro c
  fin_cases c
  · exact rowProof0
  · exact rowProof1
  · exact rowProof2
  · exact rowProof3
  · exact rowProof4
  · exact rowProof5
  · exact rowProof6
  · exact rowProof7
  · exact rowProof8
  · exact rowProof9
  · exact rowProof10
  · exact rowProof11
  · exact rowProof12
  · exact rowProof13
  · exact rowProof14
  · exact rowProof15
  · exact rowProof16
  · exact rowProof17
  · exact rowProof18
  · exact rowProof19
  · exact rowProof20
  · exact rowProof21
  · exact rowProof22
  · exact rowProof23
  · exact rowProof24
  · exact rowProof25
  · exact rowProof26
  · exact rowProof27
  · exact rowProof28
  · exact rowProof29
  · exact rowProof30
  · exact rowProof31
  · exact rowProof32
  · exact rowProof33
  · exact rowProof34
  · exact rowProof35
  · exact rowProof36
  · exact rowProof37
  · exact rowProof38
  · exact rowProof39
  · exact rowProof40
  · exact rowProof41
  · exact rowProof42
  · exact rowProof43
  · exact rowProof44
  · exact rowProof45
  · exact rowProof46
  · exact rowProof47
  · exact rowProof48
  · exact rowProof49
  · exact rowProof50
  · exact rowProof51
  · exact rowProof52
  · exact rowProof53
  · exact rowProof54
  · exact rowProof55
  · exact rowProof56
  · exact rowProof57
  · exact rowProof58
  · exact rowProof59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allFused : ∀ c : Fin 64,CheckedFused c := by
  intro c
  fin_cases c
  · exact fusedProof0
  · exact fusedProof1
  · exact fusedProof2
  · exact fusedProof3
  · exact fusedProof4
  · exact fusedProof5
  · exact fusedProof6
  · exact fusedProof7
  · exact fusedProof8
  · exact fusedProof9
  · exact fusedProof10
  · exact fusedProof11
  · exact fusedProof12
  · exact fusedProof13
  · exact fusedProof14
  · exact fusedProof15
  · exact fusedProof16
  · exact fusedProof17
  · exact fusedProof18
  · exact fusedProof19
  · exact fusedProof20
  · exact fusedProof21
  · exact fusedProof22
  · exact fusedProof23
  · exact fusedProof24
  · exact fusedProof25
  · exact fusedProof26
  · exact fusedProof27
  · exact fusedProof28
  · exact fusedProof29
  · exact fusedProof30
  · exact fusedProof31
  · exact fusedProof32
  · exact fusedProof33
  · exact fusedProof34
  · exact fusedProof35
  · exact fusedProof36
  · exact fusedProof37
  · exact fusedProof38
  · exact fusedProof39
  · exact fusedProof40
  · exact fusedProof41
  · exact fusedProof42
  · exact fusedProof43
  · exact fusedProof44
  · exact fusedProof45
  · exact fusedProof46
  · exact fusedProof47
  · exact fusedProof48
  · exact fusedProof49
  · exact fusedProof50
  · exact fusedProof51
  · exact fusedProof52
  · exact fusedProof53
  · exact fusedProof54
  · exact fusedProof55
  · exact fusedProof56
  · exact fusedProof57
  · exact fusedProof58
  · exact fusedProof59
  · exact fusedProof60
  · exact fusedProof61
  · exact fusedProof62
  · exact fusedProof63

theorem model_disproof : ¬MacdonaldModel.Target := counter_from_fused allRows allFused
end MacdonaldReducedWitness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_06517.main) := by
  exact MacdonaldReducedWitness.canonical_disproof_of_fused
    MacdonaldReducedWitness.allRows MacdonaldReducedWitness.allFused
