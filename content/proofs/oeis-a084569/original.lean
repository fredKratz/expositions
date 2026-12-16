import OMAStatements.S_oeis_a084569
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
Counting hollow magic squares by their four corners and by the rotations
that fix them. The conjecture was proposed by R. J. Mathar (OEIS A084569).
Credit: @jatin6
-/
namespace OMA.S_oeis_a084569.Counting
open Finset
noncomputable section
open scoped Classical

structure Corners where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

abbrev Board (n : ℕ) := { x : Corners // max x.a x.c + max x.b x.d ≤ n }

def turn {n : ℕ} (x : Board n) : Board n :=
  ⟨⟨x.1.b,x.1.c,x.1.d,x.1.a⟩, by
    simpa [Nat.max_comm, Nat.add_comm, Nat.max_left_comm] using x.2⟩

def act {n : ℕ} (k : Fin 4) (x : Board n) : Board n :=
  ![x, turn x, turn (turn x), turn (turn (turn x))] k

instance (n : ℕ) : AddAction (Fin 4) (Board n) where
  vadd := act
  zero_vadd := by intro x; rfl
  add_vadd := by intro i j x; fin_cases i <;> fin_cases j <;> rfl

def entries {n : ℕ} (x : Board n) : Fin 8 → ℕ :=
  let u := x.1
  ![u.a, n-(u.a+u.b), u.b, n-(u.b+u.c), u.c, n-(u.c+u.d), u.d, n-(u.d+u.a)]

def paint {n : ℕ} (x : Board n) : Pt (n+3) := fun i =>
  ⟨entries x i, by
    have hx := x.2
    fin_cases i <;> simp [entries] <;> omega⟩

theorem paint_valid {n : ℕ} (x : Board n) : valid (n+3) (paint x) := by
  have hx := x.2
  simp [valid,entry,paint,entries]
  omega

theorem paint_inj {n : ℕ} : Function.Injective (@paint n) := by
  intro x y h
  have h0 := congrArg (fun (v : Pt (n+3)) => (v 0).val) h
  have h2 := congrArg (fun (v : Pt (n+3)) => (v 2).val) h
  have h4 := congrArg (fun (v : Pt (n+3)) => (v 4).val) h
  have h6 := congrArg (fun (v : Pt (n+3)) => (v 6).val) h
  apply Subtype.ext
  cases x with | mk x hx =>
    cases y with | mk y hy =>
      cases x; cases y
      simpa [paint,entries,Corners.mk.injEq] using And.intro h0 (And.intro h2 (And.intro h4 h6))

theorem paint_surj {n : ℕ} {v : Pt (n+3)} (hv : valid (n+3) v) :
    ∃ x : Board n, paint x = v := by
  simp only [valid,entry] at hv
  let x : Board n := ⟨⟨(v 0).val,(v 2).val,(v 4).val,(v 6).val⟩, by dsimp; omega⟩
  refine ⟨x, funext fun i => Fin.ext ?_⟩
  fin_cases i <;> simp [paint,entries,x] <;> omega

theorem paint_rot {n : ℕ} (x : Board n) (k : Fin 4) :
    paint (act k x) = rot (n+3) (2*k.val) (paint x) := by
  funext i
  apply Fin.ext
  fin_cases k <;> fin_cases i <;> rfl

theorem key_inj {n : ℕ} : Function.Injective (key (n+3)) := by
  intro x y h
  let digits := fun (v : Pt (n+3)) => List.ofFn (entry (n+3) v)
  have decode (v : Pt (n+3)) : Nat.ofDigits (n+3) (digits v) = key (n+3) v := by
    simp [digits, List.ofFn_succ, Nat.ofDigits_cons, key, Fin.sum_univ_succ]
    ring
  have bound (v : Pt (n+3)) : ∀ k ∈ digits v, k < n+3 := by
    intro k hk
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    have := (v i).isLt
    simp only [entry]; omega
  have eq := Nat.ofDigits_inj_of_len_eq (by omega : 1 < n+3)
    (L1 := digits x) (L2 := digits y) (by simp [digits]) (bound x) (bound y)
    (by rwa [decode,decode])
  have e := List.ofFn_injective eq
  funext i
  exact Fin.ext (Nat.add_left_cancel (congrFun e i))

/-- Fix the larger of the first and third corners. Exactly 2p+1 ordered
pairs have maximum p, and each of the other corners is at most n-p. -/
abbrev Shell (n : ℕ) := Σ p : Fin (n+1), Fin (2*p.val+1) × Fin (n-p.val+1) × Fin (n-p.val+1)

def pack {n : ℕ} (x : Board n) : Shell n :=
  let u := x.1
  let p := max u.a u.c
  have h := x.2
  ⟨⟨p,by dsimp [p,u]; omega⟩,
   ⟨if u.c = p then u.a else p+1+u.c, by dsimp [p,u]; split <;> omega⟩,
   ⟨u.b,by dsimp [p,u]; omega⟩, ⟨u.d,by dsimp [p,u]; omega⟩⟩

def unpack {n : ℕ} (s : Shell n) : Board n :=
  let p := s.1.val
  let i := s.2.1.val
  let a := if i ≤ p then i else p
  let c := if i ≤ p then p else i-(p+1)
  ⟨⟨a,s.2.2.1.val,c,s.2.2.2.val⟩, by
    have := s.1.isLt; have := s.2.1.isLt
    have := s.2.2.1.isLt; have := s.2.2.2.isLt
    dsimp [a,c,p,i]; split <;> omega⟩

private theorem shell_ext {n} (s t : Shell n)
    (h1 : s.1.val = t.1.val) (h2 : s.2.1.val = t.2.1.val)
    (h3 : s.2.2.1.val = t.2.2.1.val) (h4 : s.2.2.2.val = t.2.2.2.val) : s = t := by
  rcases s with ⟨⟨p,hp⟩,⟨i,hi⟩,⟨b,hb⟩,⟨d,hd⟩⟩
  rcases t with ⟨⟨q,hq⟩,⟨j,hj⟩,⟨e,he⟩,⟨f,hf⟩⟩
  dsimp at h1 h2 h3 h4
  subst_vars; rfl

def shells (n : ℕ) : Board n ≃ Shell n where
  toFun := pack
  invFun := unpack
  left_inv := by
    rintro ⟨⟨a,b,c,d⟩,h⟩
    apply Subtype.ext
    by_cases hac : a ≤ c
    · simp [pack,unpack,hac]
    · have hc : c ≤ a := by omega
      have hne : c ≠ a := by omega
      simp [pack,unpack,max_eq_left hc,hne]
      omega
  right_inv := by
    rintro ⟨⟨p,hp⟩,⟨i,hi⟩,⟨b,hb⟩,⟨d,hd⟩⟩
    dsimp at hi hb hd
    apply shell_ext
    all_goals
      by_cases h : i ≤ p
      · simp [pack,unpack,h]
      · have hl : i-(p+1) < p := by omega
        have hn : i-(p+1) ≠ p := by omega
        simp [pack,unpack,h,max_eq_left hl.le,hn] <;> omega

instance (n : ℕ) : Fintype (Board n) := Fintype.ofEquiv (Shell n) (shells n).symm

abbrev Half (n : ℕ) := Σ a : Fin (n+1), Fin (n-a.val+1)

def halfBoards (n : ℕ) : Half n ≃ AddAction.fixedBy (Board n) (2 : Fin 4) where
  toFun := fun ⟨a,b⟩ =>
    ⟨⟨⟨a.val,b.val,a.val,b.val⟩, by have := a.isLt; have := b.isLt; simp; omega⟩,rfl⟩
  invFun := fun ⟨x,h⟩ =>
    ⟨⟨x.1.a,by have := x.2; omega⟩,⟨x.1.b,by dsimp; have := x.2; omega⟩⟩
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨a,b,c,d⟩,hm⟩,hf⟩
    apply Subtype.ext; apply Subtype.ext
    have he : Corners.mk c d a b = ⟨a,b,c,d⟩ := congrArg Subtype.val hf
    obtain ⟨h1,h2,h3,h4⟩ := Corners.mk.inj he
    change Corners.mk a b a b = ⟨a,b,c,d⟩
    congr 1

def diag (n : ℕ) (q : Fin (n/2+1)) : Board n :=
  ⟨⟨q.val,q.val,q.val,q.val⟩,by have := q.isLt; simp; omega⟩

def quarterBoards (n : ℕ) (k : Fin 4) (hk : k=1 ∨ k=3) :
    Fin (n/2+1) ≃ AddAction.fixedBy (Board n) k where
  toFun q := ⟨diag n q,by rcases hk with rfl|rfl <;> rfl⟩
  invFun x := ⟨x.1.1.a,by
    rcases x with ⟨⟨⟨a,b,c,d⟩,hm⟩,hf⟩
    change max a c + max b d ≤ n at hm
    rcases hk with rfl|rfl
    · have he : Corners.mk b c d a = ⟨a,b,c,d⟩ := congrArg Subtype.val hf
      simp only [Corners.mk.injEq] at he; dsimp; omega
    · have he : Corners.mk d a b c = ⟨a,b,c,d⟩ := congrArg Subtype.val hf
      simp only [Corners.mk.injEq] at he; dsimp; omega⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨⟨a,b,c,d⟩,hm⟩,hf⟩
    apply Subtype.ext; apply Subtype.ext
    rcases hk with rfl|rfl
    · have he : Corners.mk b c d a = ⟨a,b,c,d⟩ := congrArg Subtype.val hf
      obtain ⟨h1,h2,h3,h4⟩ := Corners.mk.inj he; change Corners.mk a a a a = ⟨a,b,c,d⟩; congr 1 <;> omega
    · have he : Corners.mk d a b c = ⟨a,b,c,d⟩ := congrArg Subtype.val hf
      obtain ⟨h1,h2,h3,h4⟩ := Corners.mk.inj he; change Corners.mk a a a a = ⟨a,b,c,d⟩; congr 1 <;> omega

def score {n : ℕ} (x : Board n) := key (n+3) (paint x)
def canonical {n : ℕ} (x : Board n) := minKey (n+3) (paint x)

private theorem four_scores {n : ℕ} (x : Board n) :
    canonical x = min (min (score x) (score (turn x)))
      (min (score (turn (turn x))) (score (turn (turn (turn x))))) := by
  unfold canonical minKey score
  rw [show rot (n+3) 2 (paint x) = paint (turn x) from (paint_rot x 1).symm,
    show rot (n+3) 4 (paint x) = paint (turn (turn x)) from (paint_rot x 2).symm,
    show rot (n+3) 6 (paint x) = paint (turn (turn (turn x))) from (paint_rot x 3).symm]

private theorem rotate_canonical {n : ℕ} (x : Board n) : canonical (turn x) = canonical x := by
  rw [four_scores, four_scores x]
  change min (min (score (turn x)) (score (turn (turn x))))
    (min (score (turn (turn (turn x)))) (score x)) = _
  omega

private theorem same_score {n : ℕ} (x : Board n) (k : Fin 4) :
    canonical (k +ᵥ x) = canonical x := by
  fin_cases k
  · rfl
  · exact rotate_canonical x
  · exact (rotate_canonical (turn x)).trans (rotate_canonical x)
  · exact (rotate_canonical (turn (turn x))).trans
      ((rotate_canonical (turn x)).trans (rotate_canonical x))

private theorem attains {n : ℕ} (x : Board n) : ∃ k : Fin 4, score (k +ᵥ x) = canonical x := by
  rw [four_scores]
  rcases le_total (score x) (score (turn x)) with h|h <;>
    rcases le_total (score (turn (turn x))) (score (turn (turn (turn x)))) with j|j
  all_goals by_cases l : min (score x) (score (turn x)) ≤ min (score (turn (turn x))) (score (turn (turn (turn x))))
  all_goals first | exact ⟨0,by change score x = _; omega⟩
                  | exact ⟨1,by change score (turn x) = _; omega⟩
                  | exact ⟨2,by change score (turn (turn x)) = _; omega⟩
                  | exact ⟨3,by change score (turn (turn (turn x))) = _; omega⟩

abbrev Classes (n : ℕ) := AddAction.orbitRel.Quotient (Fin 4) (Board n)
abbrev Codes (n : ℕ) := ↥((allValid (n+3)).image (minKey (n+3)))

def classify (n : ℕ) : Classes n → Codes n :=
  Quotient.lift (fun x : Board n => ⟨canonical x,
    mem_image.mpr ⟨paint x,mem_filter.mpr ⟨mem_univ _,paint_valid x⟩,rfl⟩⟩)
    (by
      intro x y h
      obtain ⟨k,rfl⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp h)
      exact Subtype.ext (same_score y k))

private theorem same_class {n : ℕ} (x y : Board n) (he : canonical x = canonical y) :
    Quotient.mk (AddAction.orbitRel (Fin 4) (Board n)) x = Quotient.mk _ y := by
  obtain ⟨i,hi⟩ := attains x
  obtain ⟨j,hj⟩ := attains y
  have hscore : score (i +ᵥ x) = score (j +ᵥ y) := hi.trans (he.trans hj.symm)
  have hp := @key_inj n (paint (i +ᵥ x)) (paint (j +ᵥ y)) hscore
  have hxy := @paint_inj n (i +ᵥ x) (j +ᵥ y) hp
  let q := Quotient.mk (AddAction.orbitRel (Fin 4) (Board n))
  have rel (b : Board n) (k : Fin 4) : q (k +ᵥ b) = q b :=
    Quotient.sound (AddAction.mem_orbit b k)
  exact (rel x i).symm.trans ((congrArg q hxy).trans (rel y j))

private theorem read_class {n : ℕ} (x : Board n) :
    (classify n (Quotient.mk (AddAction.orbitRel (Fin 4) (Board n)) x)).val = canonical x := rfl

theorem classes_codes (n : ℕ) : Function.Bijective (classify n) := by
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro x y h
    have e := congrArg (fun w : Codes n => w.val) h
    rw [read_class,read_class] at e
    exact same_class x y e
  · rintro ⟨z,hz⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨x,rfl⟩ := paint_surj (mem_filter.mp hv).2
    exact ⟨Quotient.mk _ x,rfl⟩

/-- The finite sums used for marked boards and half-turn symmetric boards. -/
private theorem square_sum (m : ℕ) (v : ℤ) :
  6 * ∑ p ∈ range m, (2*(p:ℤ)+1)*(v-p)^2 =
    6*v^2*(m:ℤ)^2 - 2*v*m*((m:ℤ)-1)*(4*m+1) +
      m*((m:ℤ)-1)*(3*(m:ℤ)^2-m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem linear_sum (m : ℕ) (v : ℤ) :
    2 * ∑ p ∈ range m, (v-p) = (m:ℤ)*(2*v-m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem marked_count (n : ℕ) : 6 * (Fintype.card (Board n) : ℤ) =
    ((n:ℤ)+1)*(n+2)*((n:ℤ)^2+3*n+3) := by
  rw [Fintype.card_congr (shells n)]
  simp only [Shell,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.sum_fin_eq_sum_range]
  push_cast
  simp only [dite_eq_ite] at *
  have h := square_sum (n+1) ((n:ℤ)+1)
  calc
    _ = 6 * ∑ p ∈ range (n+1), (2*(p:ℤ)+1)*(((n:ℤ)+1)-p)^2 := by
      congr 1
      apply sum_congr rfl
      intro p hp
      have hpn := Nat.le_of_lt_succ (mem_range.mp hp)
      simp [mem_range.mp hp,Nat.cast_sub hpn]
      ring_nf
      simp
    _ = _ := by rw [h]; push_cast; ring

theorem half_count (n : ℕ) : 2 * (Fintype.card (Half n) : ℤ) = ((n:ℤ)+1)*(n+2) := by
  simp only [Half,Fintype.card_sigma,Fintype.card_fin,Finset.sum_fin_eq_sum_range]
  push_cast
  simp only [dite_eq_ite] at *
  have h := linear_sum (n+1) ((n:ℤ)+1)
  have hc : (∑ p ∈ range (n+1), ((if p < n+1 then n-p+1 else 0 : ℕ):ℤ)) =
      ∑ p ∈ range (n+1), (((n:ℤ)+1)-p) := by
    apply sum_congr rfl
    intro p hp
    have hpn : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp)
    rw [if_pos (mem_range.mp hp)]
    push_cast [Nat.cast_sub hpn]; ring
  push_cast at h
  rw [hc,h]
  ring

private theorem burn (n : ℕ) :
    Fintype.card (Board n) + (n/2+1) + Fintype.card (Half n) + (n/2+1) =
      numSquares (n+3) * 4 := by
  classical
  let : Fintype (Classes n) := Fintype.ofFinite _
  let (k : Fin 4) : Fintype (AddAction.fixedBy (Board n) k) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin 4) (Board n)
  let zeroBoard : Board n ≃ AddAction.fixedBy (Board n) (0 : Fin 4) :=
    { toFun := fun x => ⟨x,rfl⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h0 := Fintype.card_congr zeroBoard
  have h1 := Fintype.card_congr (quarterBoards n 1 (Or.inl rfl))
  have h2 := Fintype.card_congr (halfBoards n)
  have h3 := Fintype.card_congr (quarterBoards n 3 (Or.inr rfl))
  have hq := Fintype.card_congr (Equiv.ofBijective (classify n) (classes_codes n))
  have cards : Fintype.card (Codes n) = numSquares (n+3) := Fintype.card_coe _
  rw [cards] at hq
  rw [show Fintype.card (Fin 4) = 4 from Fintype.card_fin _] at h
  change _ = Fintype.card (Classes n) * 4 at h
  rw [hq] at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  let f (k : Fin 4) := Fintype.card (AddAction.fixedBy (Board n) k)
  change f 0 + (f 1 + (f 2 + f 3)) = numSquares (n+3)*4 at h
  change Fintype.card (Board n) = f 0 at h0
  change Fintype.card (Half n) = f 2 at h2
  change Fintype.card (Fin (n/2+1)) = f 1 at h1
  change Fintype.card (Fin (n/2+1)) = f 3 at h3
  simp only [Fintype.card_fin] at h1 h3
  rw [← h0,← h1,← h2,← h3] at h
  omega

theorem count_all (n : ℕ) : numSquares (n+3) = a084569Formula n := by
  have h := burn n
  have hz : (Fintype.card (Board n) : ℤ) + ((n/2:ℕ) : ℤ) + 1 +
      Fintype.card (Half n) + ((n/2:ℕ) : ℤ) + 1 = (numSquares (n+3) : ℤ) * 4 := by
    exact_mod_cast (show Fintype.card (Board n) + n/2 + 1 + Fintype.card (Half n) +
      n/2 + 1 = numSquares (n+3)*4 by omega)
  have marked := marked_count n
  have half := half_count n
  have total : 24*(numSquares (n+3):ℤ) =
      (n:ℤ)^4 + 6*(n:ℤ)^3 + 17*(n:ℤ)^2 + 24*n + 24 + 12*((n/2:ℕ):ℤ) := by
    linear_combination marked + 3*half - 6*hz
  have natTotal : 24*numSquares (n+3) =
      n^4 + 6*n^3 + 17*n^2 + 24*n + 24 + 12*(n/2) := by exact_mod_cast total
  unfold a084569Formula
  split <;> omega

end
end OMA.S_oeis_a084569.Counting

theorem OMA.solution : type_of% @OMA.S_oeis_a084569.main := by
  intro n _
  exact OMA.S_oeis_a084569.Counting.count_all n
