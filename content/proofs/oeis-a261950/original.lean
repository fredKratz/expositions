import OMAStatements.S_oeis_a261950

-- Problem: A261950: Equilateral triangle growth alternating S-V (odd) and V-V (even)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a261950.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A261950

open OMA.S_oeis_a261950

/- The two integer coordinates are divided into blocks of side seven.  The three
   coarse coordinates sum to zero.  A table entry is an arrival time relative
   to four times the block radius; an absent entry describes an empty site. -/
def tile (i j k : ℤ) (p : Bool) (r s : ℤ) : Option ℤ :=
  match p, r.toNat, s.toNat with
  | false, 0, 0 => (if k ≤ (-1) then some (-1) else none)
  | false, 0, 2 => (if i ≤ (0) then (if j ≤ (-1) then some (2) else (if k ≤ (-1) then some (2) else none)) else none)
  | false, 0, 4 => (if j ≤ (-1) then some (-1) else none)
  | false, 2, 0 => (if j ≤ (0) then (if i ≤ (-1) then some (2) else (if k ≤ (-1) then some (2) else none)) else none)
  | false, 2, 2 => (if k ≤ (0) then (if i ≤ (-1) then some (2) else (if j ≤ (-1) then some (2) else none)) else none)
  | false, 2, 3 => (if i ≤ (-1) then (if j ≤ (-1) then some (-2) else none) else some (2))
  | false, 2, 6 => (if i ≤ (-1) then (if k ≤ (0) then some (2) else none) else (if j ≤ (-1) then (if k ≤ (0) then some (2) else some (-2)) else some (6)))
  | false, 3, 2 => (if j ≤ (-1) then (if i ≤ (-1) then some (-2) else none) else some (2))
  | false, 3, 4 => (if i ≤ (-1) then none else (if j ≤ (-1) then (if k ≤ (0) then none else some (-1)) else some (3)))
  | false, 3, 6 => (if i ≤ (-1) then (if j ≤ (-1) then some (-2) else some (2)) else (if k ≤ (0) then none else some (-2)))
  | false, 4, 0 => (if i ≤ (-1) then some (-1) else none)
  | false, 4, 3 => (if j ≤ (-1) then none else (if i ≤ (-1) then (if k ≤ (0) then none else some (-1)) else some (3)))
  | false, 4, 4 => (if k ≤ (0) then none else (if i ≤ (-1) then (if j ≤ (-1) then none else some (-1)) else some (-1)))
  | false, 6, 2 => (if j ≤ (-1) then (if k ≤ (0) then some (2) else none) else (if i ≤ (-1) then (if k ≤ (0) then some (2) else some (-2)) else some (6)))
  | false, 6, 3 => (if i ≤ (-1) then (if k ≤ (0) then none else some (-2)) else (if j ≤ (-1) then some (2) else none))
  | false, 6, 6 => (if i ≤ (-1) then (if j ≤ (-1) then some (-6) else (if k ≤ (0) then some (2) else some (-2))) else (if j ≤ (-1) then (if k ≤ (0) then some (2) else some (-2)) else some (6)))
  | true, 0, 0 => some (0)
  | true, 0, 3 => (if j ≤ (-1) then (if k ≤ (0) then some (0) else none) else (if k ≤ (0) then some (4) else some (0)))
  | true, 0, 4 => (if j ≤ (-1) then some (0) else (if k ≤ (0) then none else some (0)))
  | true, 2, 2 => (if k ≤ (0) then (if i ≤ (-1) then some (1) else (if j ≤ (-1) then some (1) else none)) else none)
  | true, 2, 3 => (if j ≤ (-1) then (if i ≤ (-1) then some (-3) else (if k ≤ (0) then some (1) else none)) else none)
  | true, 2, 6 => (if i ≤ (-1) then none else (if j ≤ (-1) then (if k ≤ (0) then some (1) else some (-3)) else some (5)))
  | true, 3, 0 => (if i ≤ (-1) then (if k ≤ (0) then some (0) else none) else (if k ≤ (0) then some (4) else some (0)))
  | true, 3, 2 => (if i ≤ (-1) then (if j ≤ (-1) then some (-3) else (if k ≤ (0) then some (1) else none)) else none)
  | true, 3, 4 => (if i ≤ (-1) then (if j ≤ (-1) then some (-4) else none) else (if k ≤ (0) then some (4) else some (0)))
  | true, 4, 0 => (if i ≤ (-1) then some (0) else (if k ≤ (0) then none else some (0)))
  | true, 4, 3 => (if j ≤ (-1) then (if i ≤ (-1) then some (-4) else none) else (if k ≤ (0) then some (4) else some (0)))
  | true, 4, 4 => (if k ≤ (0) then none else (if i ≤ (-1) then (if j ≤ (-1) then none else some (0)) else some (0)))
  | true, 4, 6 => (if j ≤ (-2) then none else (if i ≤ (-1) then (if j ≤ (-1) then some (-4) else (if k ≤ (1) then none else some (0))) else (if j ≤ (-1) then (if i ≤ (0) then some (0) else some (4)) else some (8))))
  | true, 6, 2 => (if j ≤ (-1) then none else (if i ≤ (-1) then (if k ≤ (0) then some (1) else some (-3)) else some (5)))
  | true, 6, 4 => (if i ≤ (-2) then none else (if i ≤ (-1) then (if j ≤ (-1) then some (-4) else (if j ≤ (0) then some (0) else some (4))) else (if j ≤ (-1) then (if k ≤ (1) then none else some (0)) else some (8))))
  | true, 6, 6 => (if k ≤ (1) then none else (if i ≤ (-1) then (if j ≤ (-1) then some (-7) else some (-3)) else some (-3)))
  | _, _, _ => none

def cap (z : ℤ) : ℤ := max (-2) (min 2 z)
def rad (i j : ℤ) : ℤ := max 0 i + max 0 j + max 0 (-i-j)

def born (t : Tri) : Option ℤ :=
  let i := t.x / 7
  let j := t.y / 7
  (tile (cap i) (cap j) (cap (-i-j)) t.up (t.x % 7) (t.y % 7)).map
    (fun h => h + 4 * rad i j)

abbrev Window := Bool → Fin 9 → Fin 9 → Option ℤ

def nearWindow (i j r s : ℤ) : Window := fun p a b =>
  let x := r + (a.val : ℤ) - 4
  let y := s + (b.val : ℤ) - 4
  let I := i + x / 7
  let J := j + y / 7
  (tile (cap I) (cap J) (cap (-I-J)) p (x % 7) (y % 7)).map
    (fun h => h + 4 * (rad I J - rad i j))

def svParents {α : Type} (w : Bool → Fin 9 → Fin 9 → α) (p : Bool) : List α :=
  if p then [w true 5 2, w true 5 5, w true 2 5]
  else [w false 3 6, w false 3 3, w false 6 3]

def vvParents {α : Type} (w : Bool → Fin 9 → Fin 9 → α) (p : Bool) : List α :=
  if p then [w false 4 4, w false 8 4, w false 4 8]
  else [w true 4 4, w true 0 4, w true 4 0]

def barriers {α : Type} (w : Bool → Fin 9 → Fin 9 → α) (p : Bool) : List α :=
  [w p 4 4, w p 3 4, w p 5 4, w p 4 3, w p 4 5, w p 5 3, w p 3 5] ++
  (if p then [w false 5 5, w false 6 5, w false 5 6]
   else [w true 3 3, w true 2 3, w true 3 2])

def candidates (l : List (Option ℤ)) (parity : ℤ) : List ℤ :=
  ((l.filterMap id).filter (fun v => v % 2 == parity)).map (fun v => v+1)

def events (w : Window) (p : Bool) : List ℤ :=
  (candidates (svParents w p) 0 ++ candidates (vvParents w p) 1).filter
    (fun n => (barriers w p).all (fun v => v.all (fun k => decide (n ≤ k))))

def seed (i j r s : ℤ) (p : Bool) : Bool :=
  p && i == 0 && j == 0 && r == 0 && s == 0

def testSite (i j r s : ℤ) (p : Bool) : Bool :=
  let w := nearWindow i j r s
  let v := w p 4 4
  let ts := (if seed i j r s p then [0] else []) ++ events w p
  ts.all (fun k => v == some k) &&
    v.all (fun k => ts.contains k && decide (0 ≤ k + 4 * rad i j))

def testBlock (i j : ℤ) : Bool :=
  (List.range 7).all (fun r => (List.range 7).all (fun s =>
    testSite i j r s false && testSite i j r s true))


def close (a b : ℤ) : Prop := a = b ∨ (4 ≤ b ∧ b ≤ a) ∨ (a ≤ b ∧ b ≤ -4)

theorem close_pair (a b : ℤ) (h : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0) :
    ∃ A B : ℤ, -4 ≤ A ∧ A ≤ 4 ∧ -4 ≤ B ∧ B ≤ 4 ∧
      close a A ∧ close b B ∧ close (-a-b) (-A-B) := by
  refine ⟨max (-4) (min 4 a), max (-4) (min 4 b), ?_⟩
  unfold close
  omega

def smallPair (a b : ℤ) : Prop :=
  (0 ≤ a ∧ a ≤ 4 ∧ 0 ≤ b ∧ b ≤ 4) ∨ (-4 ≤ a ∧ a ≤ 0 ∧ -4 ≤ b ∧ b ≤ 0)

def relevant (i j : ℤ) : Prop :=
  smallPair i j ∨ smallPair i (-i-j) ∨ smallPair j (-i-j)

instance (i j : ℤ) : Decidable (relevant i j) := by
  unfold relevant smallPair
  infer_instance

theorem close_small {a b A B : ℤ} (h : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0)
    (h₁ : -4 ≤ A) (h₂ : A ≤ 4) (h₃ : -4 ≤ B) (h₄ : B ≤ 4)
    (ha : close a A) (hb : close b B) : smallPair A B := by
  unfold smallPair
  unfold close at ha hb
  omega

theorem representatives (i j : ℤ) :
    ∃ I J : ℤ, -8 ≤ I ∧ I ≤ 8 ∧ -8 ≤ J ∧ J ≤ 8 ∧ relevant I J ∧
      close i I ∧ close j J ∧ close (-i-j) (-I-J) := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j ∨ i ≤ 0 ∧ j ≤ 0
  · obtain ⟨I,J,h₁,h₂,h₃,h₄,hi,hj,hk⟩ := close_pair i j h
    exact ⟨I,J,by omega,by omega,by omega,by omega,Or.inl (close_small h h₁ h₂ h₃ h₄ hi hj),hi,hj,hk⟩
  by_cases h' : 0 ≤ i ∧ 0 ≤ -i-j ∨ i ≤ 0 ∧ -i-j ≤ 0
  · obtain ⟨I,K,h₁,h₂,h₃,h₄,hi,hk,hj⟩ := close_pair i (-i-j) h'
    refine ⟨I,-I-K,by omega,by omega,by omega,by omega,?_,hi,?_,?_⟩
    · apply Or.inr ∘ Or.inl
      convert close_small h' h₁ h₂ h₃ h₄ hi hk using 1 <;> omega
    · convert hj using 1 <;> omega
    · convert hk using 1 <;> omega
  have h'' : 0 ≤ j ∧ 0 ≤ -i-j ∨ j ≤ 0 ∧ -i-j ≤ 0 := by omega
  obtain ⟨J,K,h₁,h₂,h₃,h₄,hj,hk,hi⟩ := close_pair j (-i-j) h''
  refine ⟨-J-K,J,by omega,by omega,by omega,by omega,?_,?_,hj,?_⟩
  · apply Or.inr ∘ Or.inr
    convert close_small h'' h₁ h₂ h₃ h₄ hj hk using 1 <;> omega
  · convert hi using 1 <;> omega
  · convert hk using 1 <;> omega

theorem close_shift {a b : ℤ} (h : close a b) {d : ℤ} (hd : -2 ≤ d ∧ d ≤ 2) :
    cap (a+d) = cap (b+d) ∧ max 0 (a+d) - max 0 a = max 0 (b+d) - max 0 b ∧
    max 0 b ≤ max 0 a := by
  unfold close at h
  unfold cap
  omega

theorem same_window {i j I J r s : ℤ}
    (hi : close i I) (hj : close j J) (hk : close (-i-j) (-I-J))
    (hr : 0 ≤ r ∧ r < 7) (hs : 0 ≤ s ∧ s < 7) :
    nearWindow i j r s = nearWindow I J r s := by
  funext p a b
  let u := (r + (a.val : ℤ) - 4) / 7
  let v := (s + (b.val : ℤ) - 4) / 7
  have hu : -1 ≤ u ∧ u ≤ 1 := by dsimp [u]; have := a.isLt; omega
  have hv : -1 ≤ v ∧ v ≤ 1 := by dsimp [v]; have := b.isLt; omega
  obtain ⟨h₁,g₁,_⟩ := close_shift hi (d := u) (by omega)
  obtain ⟨h₂,g₂,_⟩ := close_shift hj (d := v) (by omega)
  obtain ⟨h₃,g₃,_⟩ := close_shift hk (d := -u-v) (by omega)
  have k₁ : -(i+u)-(j+v) = -i-j+(-u-v) := by omega
  have k₂ : -(I+u)-(J+v) = -I-J+(-u-v) := by omega
  have H : rad (i+u) (j+v) - rad i j = rad (I+u) (J+v) - rad I J := by
    unfold rad
    rw [k₁,k₂]
    omega
  unfold nearWindow
  change (tile (cap (i+u)) (cap (j+v)) (cap (-(i+u)-(j+v))) _ _ _).map _ =
         (tile (cap (I+u)) (cap (J+v)) (cap (-(I+u)-(J+v))) _ _ _).map _
  simp only [h₁,h₂,k₁,k₂,h₃]
  congr 1
  funext z
  exact congrArg (fun d => z+4*d) H


/- An earlier triangle blocks a candidate exactly when its arrival time is
   strictly smaller.  The finite checks below use the kernel's decision
   procedure on representatives of all possible neighborhoods. -/
def testRow (i : ℤ) : Bool :=
  (List.range 17).all (fun q =>
    let j : ℤ := (q : ℤ)-8
    if relevant i j then testBlock i j else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row0 : testRow (0-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row1 : testRow (1-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row2 : testRow (2-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row3 : testRow (3-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row4 : testRow (4-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row5 : testRow (5-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row6 : testRow (6-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row7 : testRow (7-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row8 : testRow (8-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row9 : testRow (9-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row10 : testRow (10-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row11 : testRow (11-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row12 : testRow (12-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row13 : testRow (13-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row14 : testRow (14-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row15 : testRow (15-8) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem row16 : testRow (16-8) = true := by decide

set_option maxHeartbeats 4000000 in
theorem rows_checked (i : Fin 17) : testRow ((i.val : ℤ)-8) = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16

theorem bounded_test {i j r s : ℤ} (hi : -8 ≤ i ∧ i ≤ 8) (hj : -8 ≤ j ∧ j ≤ 8)
    (re : relevant i j) (hr : 0 ≤ r ∧ r < 7) (hs : 0 ≤ s ∧ s < 7) (p : Bool) :
    testSite i j r s p = true := by
  let a : Fin 17 := ⟨(i+8).toNat, by omega⟩
  have ha : (a.val : ℤ)-8 = i := by dsimp [a]; omega
  have H := rows_checked a
  rw [ha] at H
  simp only [testRow,List.all_eq_true,List.mem_range] at H
  specialize H (j+8).toNat (by omega)
  have hj' : (((j+8).toNat : ℤ)-8) = j := by omega
  rw [hj',if_pos re] at H
  simp only [testBlock,List.all_eq_true,List.mem_range,Bool.and_eq_true] at H
  specialize H r.toNat (by omega) s.toNat (by omega)
  have hr' : (r.toNat : ℤ) = r := by omega
  have hs' : (s.toNat : ℤ) = s := by omega
  rw [hr',hs'] at H
  cases p <;> tauto


theorem candidate_iff (l : List (Option ℤ)) (p n : ℤ) :
    n ∈ candidates l p ↔ some (n-1) ∈ l ∧ (n-1)%2 = p := by
  simp only [candidates, List.mem_map, List.mem_filter, List.mem_filterMap,
    id_eq, beq_iff_eq]
  constructor
  · rintro ⟨v,⟨⟨q,hq,h⟩,hp⟩,rfl⟩
    simpa using And.intro (h ▸ hq) hp
  · rintro ⟨h,hp⟩
    exact ⟨n-1, ⟨⟨some (n-1),h,rfl⟩,hp⟩,by omega⟩

theorem barriers_iff (l : List (Option ℤ)) (n : ℤ) :
    l.all (fun v => v.all (fun k => decide (n ≤ k))) = true ↔
    ∀ k, some k ∈ l → n ≤ k := by
  simp only [List.all_eq_true]
  constructor
  · intro h k hk
    simpa using h _ hk
  · intro h v hv
    cases v with
    | none => rfl
    | some k => simpa using h k hv

theorem events_iff (w : Window) (p : Bool) (n : ℤ) :
    n ∈ events w p ↔
      ((some (n-1) ∈ svParents w p ∧ (n-1)%2 = 0) ∨
       (some (n-1) ∈ vvParents w p ∧ (n-1)%2 = 1)) ∧
      ∀ k, some k ∈ barriers w p → n ≤ k := by
  simp only [events, List.mem_filter, List.mem_append, candidate_iff, barriers_iff]

def translate (w : Window) (d : ℤ) : Window :=
  fun p a b => (w p a b).map (· + d)

theorem sv_translate (w : Window) (d : ℤ) (p : Bool) :
    svParents (translate w d) p = (svParents w p).map (Option.map (· + d)) := by
  cases p <;> rfl

theorem vv_translate (w : Window) (d : ℤ) (p : Bool) :
    vvParents (translate w d) p = (vvParents w p).map (Option.map (· + d)) := by
  cases p <;> rfl

theorem barriers_translate (w : Window) (d : ℤ) (p : Bool) :
    barriers (translate w d) p = (barriers w p).map (Option.map (· + d)) := by
  cases p <;> rfl

theorem some_shift (v : Option ℤ) (k d : ℤ) :
    v.map (· + d) = some k ↔ v = some (k-d) := by
  cases v <;> simp <;> omega

theorem list_shift (l : List (Option ℤ)) (k d : ℤ) :
    some k ∈ l.map (Option.map (· + d)) ↔ some (k-d) ∈ l := by
  simp only [List.mem_map, some_shift]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro h; exact ⟨_,h,rfl⟩

theorem events_translate (w : Window) (p : Bool) (k d : ℤ) (hd : d % 2 = 0) :
    k ∈ events (translate w d) p ↔ k-d ∈ events w p := by
  simp only [events_iff, sv_translate, vv_translate, barriers_translate, list_shift]
  have h : k-1-d = k-d-1 := by omega
  have hm : (k-1)%2 = (k-d-1)%2 := by omega
  rw [h,hm]
  apply and_congr_right
  intro _
  constructor
  · intro H v hv
    have := H (v+d) (by simpa using hv)
    omega
  · intro H v hv
    have := H (v-d) hv
    omega

theorem results_of_test (v : Option ℤ) (ts : List ℤ) (d : ℤ)
    (h : (ts.all (fun k => v == some k) &&
      v.all (fun k => ts.contains k && decide (0 ≤ k + d))) = true) :
    (∀ k, v = some k ↔ k ∈ ts) ∧ (∀ k, v = some k → 0 ≤ k+d) := by
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  cases v with
  | none =>
    constructor
    · intro k
      constructor
      · intro h'; cases h'
      · exact h.1 k
    · intro k hk; cases hk
  | some u =>
    have hu : u ∈ ts ∧ 0 ≤ u+d := by simpa using h.2
    constructor
    · intro k
      exact ⟨fun hk => by cases hk; exact hu.1, h.1 k⟩
    · intro k hk; cases hk; exact hu.2


def meet (t s : Tri) : Bool :=
  if t.up == s.up then
    decide (t.x < s.x + 2 ∧ s.x < t.x + 2 ∧ t.y < s.y + 2 ∧ s.y < t.y + 2 ∧
      t.x + t.y < s.x + s.y + 2 ∧ s.x + s.y < t.x + t.y + 2)
  else if t.up then
    decide (t.x < s.x ∧ t.y < s.y ∧ s.x + s.y < t.x + t.y + 4)
  else
    decide (s.x < t.x ∧ s.y < t.y ∧ t.x + t.y < s.x + s.y + 4)

theorem overlaps_iff_meet (t s : Tri) : overlaps t s ↔ meet t s = true := by
  obtain ⟨p,x,y⟩ := t
  obtain ⟨q,a,b⟩ := s
  cases p <;> cases q <;> simp [overlaps, inOpen, meet]
  all_goals constructor
  all_goals try
    rintro ⟨u,v,⟨h1,h2,h3⟩,h4,h5,h6⟩
    rify
    exact ⟨by linarith, by linarith, by linarith⟩
  all_goals try
    rintro ⟨u,v,⟨h1,h2,h3⟩,h4,h5,h6⟩
    rify
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  all_goals try
    rintro ⟨h1,h2,h3⟩
    refine ⟨((x : ℝ) + (a : ℝ))/2, ((y : ℝ) + (b : ℝ))/2, ?_⟩
    rify at h1 h2 h3
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  all_goals
    rintro ⟨h1,h2,h3,h4,h5,h6⟩
    have H : x ≤ a+1 ∧ a ≤ x+1 ∧ y ≤ b+1 ∧ b ≤ y+1 ∧ x+y ≤ a+b+1 ∧ a+b ≤ x+y+1 := by omega
    obtain ⟨H1,H2,H3,H4,H5,H6⟩ := H
    rify at H1 H2 H3 H4 H5 H6
  · refine ⟨((x : ℝ) + (a : ℝ))/2 - 2/3, ((y : ℝ) + (b : ℝ))/2 - 2/3, ?_⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · refine ⟨((x : ℝ) + (a : ℝ))/2 + 2/3, ((y : ℝ) + (b : ℝ))/2 + 2/3, ?_⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩



theorem close_zero {a b : ℤ} (h : close a b) : a = 0 ↔ b = 0 := by
  unfold close at h
  omega

theorem site_test {i j r s : ℤ} (hr : 0 ≤ r ∧ r < 7) (hs : 0 ≤ s ∧ s < 7) (p : Bool) :
    testSite i j r s p = true := by
  obtain ⟨I,J,h₁,h₂,h₃,h₄,re,hi,hj,hk⟩ := representatives i j
  have T := bounded_test ⟨h₁,h₂⟩ ⟨h₃,h₄⟩ re hr hs p
  have he : seed i j r s p = seed I J r s p := by
    apply Bool.eq_iff_iff.mpr
    simp only [seed,Bool.and_eq_true,beq_iff_eq,close_zero hi,close_zero hj]
  have hrad : rad I J ≤ rad i j := by
    have hi' := (close_shift hi (d := 0) (by decide)).2.2
    have hj' := (close_shift hj (d := 0) (by decide)).2.2
    have hk' := (close_shift hk (d := 0) (by decide)).2.2
    unfold rad
    omega
  simp only [testSite, Bool.and_eq_true] at T ⊢
  rw [same_window hi hj hk hr hs,he]
  refine ⟨T.1,?_⟩
  obtain ⟨_,H⟩ := T
  cases hv : nearWindow I J r s p 4 4 with
  | none => rfl
  | some v =>
    rw [hv] at H
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at H ⊢
    exact ⟨H.1,by omega⟩

def absoluteWin (x y : ℤ) : Window := fun p a b =>
  born ⟨p,x+(a.val : ℤ)-4,y+(b.val : ℤ)-4⟩

theorem absolute_as_near (i j r s : ℤ) :
    absoluteWin (7*i+r) (7*j+s) = translate (nearWindow i j r s) (4*rad i j) := by
  funext p a b
  let x := r + (a.val : ℤ) - 4
  let y := s + (b.val : ℤ) - 4
  have h₁ : (7*i+r+(a.val : ℤ)-4)/7 = i+x/7 := by dsimp [x]; omega
  have h₂ : (7*j+s+(b.val : ℤ)-4)/7 = j+y/7 := by dsimp [y]; omega
  have h₃ : (7*i+r+(a.val : ℤ)-4)%7 = x%7 := by dsimp [x]; omega
  have h₄ : (7*j+s+(b.val : ℤ)-4)%7 = y%7 := by dsimp [y]; omega
  unfold absoluteWin born translate nearWindow
  simp only [h₁,h₂,h₃,h₄,Option.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  change v+4*rad (i+x/7) (j+y/7) = v+4*(rad (i+x/7) (j+y/7)-rad i j)+4*rad i j
  omega

theorem at_center (p : Bool) (x y : ℤ) : absoluteWin x y p 4 4 = born ⟨p,x,y⟩ := by
  simp [absoluteWin]

theorem birth_rule (t : Tri) :
    (∀ k, born t = some k ↔ (t = ⟨true,0,0⟩ ∧ k = 0) ∨ k ∈ events (absoluteWin t.x t.y) t.up) ∧
    (∀ k, born t = some k → 0 ≤ k) := by
  obtain ⟨p,x,y⟩ := t
  let i := x/7
  let j := y/7
  let r := x%7
  let s := y%7
  have hr : 0 ≤ r ∧ r < 7 := by dsimp [r]; omega
  have hs : 0 ≤ s ∧ s < 7 := by dsimp [s]; omega
  have hx : 7*i+r = x := by dsimp [i,r]; omega
  have hy : 7*j+s = y := by dsimp [j,s]; omega
  have hw := absolute_as_near i j r s
  rw [hx,hy] at hw
  have hh := site_test (i := i) (j := j) hr hs p
  unfold testSite at hh
  obtain ⟨mem,pos⟩ := results_of_test _ _ (4*rad i j) hh
  have hc (k : ℤ) : born ⟨p,x,y⟩ = some k ↔ nearWindow i j r s p 4 4 = some (k-4*rad i j) := by
    rw [← at_center, hw]
    exact some_shift _ _ _
  have hz : seed i j r s p = true ↔ (⟨p,x,y⟩ : Tri) = ⟨true,0,0⟩ := by
    simp only [seed,Bool.and_eq_true,beq_iff_eq,Tri.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hp,hi⟩,hj⟩,hr⟩,hs⟩
      exact ⟨hp,by omega,by omega⟩
    · rintro ⟨hp,hx',hy'⟩
      exact ⟨⟨⟨⟨hp,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  constructor
  · intro k
    change born ⟨p,x,y⟩ = some k ↔ _ ∨ k ∈ events (absoluteWin x y) p
    rw [hc,hw,events_translate _ _ _ _ (by omega),mem,List.mem_append]
    by_cases h : seed i j r s p = true
    · have H := hz.mp h
      have hi : i = 0 := by simp only [seed,Bool.and_eq_true,beq_iff_eq] at h; tauto
      have hj : j = 0 := by simp only [seed,Bool.and_eq_true,beq_iff_eq] at h; tauto
      have hR : rad i j = 0 := by simp [hi,hj,rad]
      rw [if_pos h]
      simp [H,hR]
    · rw [if_neg h]
      have hn := mt hz.mpr h
      simp only [List.not_mem_nil,false_or,hn,false_and]
  · intro k hk
    have := pos _ ((hc k).mp hk)
    omega


def point (x y : ℤ) (p : Bool) (a b : Fin 9) : Tri :=
  ⟨p, x+(a.val : ℤ)-4, y+(b.val : ℤ)-4⟩

theorem sv_point (t s : Tri) :
    s ∈ svParents (point t.x t.y) t.up ↔ t ∈ expandSV s := by
  obtain ⟨p,x,y⟩ := t
  obtain ⟨q,a,b⟩ := s
  cases p <;> cases q <;> simp [svParents,point,expandSV,Tri.mk.injEq] <;> omega

theorem vv_point (t s : Tri) :
    s ∈ vvParents (point t.x t.y) t.up ↔ t ∈ expandVV s := by
  obtain ⟨p,x,y⟩ := t
  obtain ⟨q,a,b⟩ := s
  cases p <;> cases q <;> simp [vvParents,point,expandVV,Tri.mk.injEq] <;> omega

theorem barrier_point (t s : Tri) :
    s ∈ barriers (point t.x t.y) t.up ↔ overlaps t s := by
  rw [overlaps_iff_meet]
  obtain ⟨p,x,y⟩ := t
  obtain ⟨q,a,b⟩ := s
  cases p <;> cases q <;> simp [barriers,point,meet,Tri.mk.injEq] <;> omega

theorem sv_map (t : Tri) : svParents (absoluteWin t.x t.y) t.up =
    (svParents (point t.x t.y) t.up).map born := by
  obtain ⟨p,x,y⟩ := t
  cases p <;> rfl

theorem vv_map (t : Tri) : vvParents (absoluteWin t.x t.y) t.up =
    (vvParents (point t.x t.y) t.up).map born := by
  obtain ⟨p,x,y⟩ := t
  cases p <;> rfl

theorem barrier_map (t : Tri) : barriers (absoluteWin t.x t.y) t.up =
    (barriers (point t.x t.y) t.up).map born := by
  obtain ⟨p,x,y⟩ := t
  cases p <;> rfl

theorem event_rule (t : Tri) (k : ℤ) :
    k ∈ events (absoluteWin t.x t.y) t.up ↔
    (∃ s, born s = some (k-1) ∧ t ∈ (if (k-1)%2 = 0 then expandSV else expandVV) s) ∧
    ∀ s, overlaps t s → ∀ b, born s = some b → k ≤ b := by
  rw [events_iff,sv_map,vv_map,barrier_map]
  simp only [List.mem_map,sv_point,vv_point,barrier_point]
  by_cases hp : (k-1)%2 = 0 <;> simp [hp, show (k-1)%2 = 1 ↔ ¬ (k-1)%2 = 0 by omega] <;> aesop


theorem initial_birth (t : Tri) : born t = some 0 ↔ t = ⟨true,0,0⟩ := by
  rw [(birth_rule t).1, event_rule]
  constructor
  · rintro (⟨h,_⟩ | ⟨⟨s,hs,_⟩,_⟩)
    · exact h
    · have := (birth_rule s).2 _ hs
      omega
  · intro h; exact Or.inl ⟨h,rfl⟩

theorem mem_succ_gen (n : ℕ) (t : Tri) :
    t ∈ (state (n+1)).1 ↔
      (∃ s ∈ (state n).1, t ∈ (if n%2=0 then expandSV else expandVV) s) ∧
      ∀ s ∈ (state n).2, ¬ overlaps t s := by
  classical
  simp [state]

theorem mem_succ_occ (n : ℕ) (t : Tri) :
    t ∈ (state (n+1)).2 ↔ t ∈ (state n).2 ∨ t ∈ (state (n+1)).1 := by
  classical
  simp only [state,Finset.mem_union]

/- Both components of the original state are needed in the induction:
   the first records equality to an arrival time and the second records the
   existence of an arrival no later than the current generation. -/
theorem state_birth (n : ℕ) :
    (∀ t, t ∈ (state n).1 ↔ born t = some (n : ℤ)) ∧
    (∀ t, t ∈ (state n).2 ↔ ∃ k : ℤ, born t = some k ∧ k ≤ n) := by
  induction n with
  | zero =>
    constructor
    · intro t; simp [state,initial_birth]
    · intro t
      simp only [state,Finset.mem_singleton,Nat.cast_zero]
      constructor
      · intro h; exact ⟨0,(initial_birth _).mpr h,by omega⟩
      · rintro ⟨k,h,hk⟩
        have := (birth_rule t).2 _ h
        have he : k=0 := by omega
        exact (initial_birth _).mp (he ▸ h)
  | succ n ih =>
    have gen (t : Tri) : t ∈ (state (n+1)).1 ↔ born t = some ((n : ℤ)+1) := by
      rw [mem_succ_gen,(birth_rule t).1,event_rule]
      have hp : ((n : ℤ)+1-1)%2=0 ↔ n%2=0 := by omega
      simp only [add_sub_cancel_right,hp,show (n : ℤ)+1 ≠ 0 by omega,and_false,false_or]
      have hp' : (n : ℤ)%2=0 ↔ n%2=0 := by omega
      simp only [hp',ih.1,ih.2]
      apply and_congr_right
      intro _
      constructor
      · intro H s hs b hb
        by_contra! hh
        exact H s ⟨b,hb,by omega⟩ hs
      · intro H s hs ho
        obtain ⟨b,hb,hb'⟩ := hs
        have := H s ho b hb
        omega
    constructor
    · simpa using gen
    · intro t
      rw [mem_succ_occ,ih.2,gen]
      push_cast
      constructor
      · rintro (⟨k,h,hk⟩|h)
        · exact ⟨k,h,by omega⟩
        · exact ⟨_,h,le_rfl⟩
      · rintro ⟨k,h,hk⟩
        by_cases hl : k ≤ n
        · exact Or.inl ⟨k,h,hl⟩
        · have he : k=(n : ℤ)+1 := by omega
          exact Or.inr (he ▸ h)


end A261950

namespace A261950

open PowerSeries OMA.S_oeis_a261950

theorem recurrence_of_counts
    (h₁ : ∀ k : ℕ, a (4*k+1) = 15*k+3)
    (h₂ : ∀ k : ℕ, a (4*k+2) = 36*k+9)
    (h₃ : ∀ k : ℕ, a (4*k+3) = 15*k+12)
    (h₄ : ∀ k : ℕ, a (4*k+4) = 36*k+30)
    (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = a (n-2) + a (n-4) - a (n-6) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4*k+7 ∨ n = 4*k+8 ∨
      n = 4*k+9 ∨ n = 4*k+10 := ⟨(n-7)/4, by omega⟩
  rcases hk with rfl | rfl | rfl | rfl
  · change (a (4*(k+1)+3) : ℤ) = a (4*(k+1)+1) + a (4*k+3) - a (4*k+1)
    rw [h₃, h₁, h₃, h₁]
    push_cast
    ring
  · change (a (4*(k+1)+4) : ℤ) = a (4*(k+1)+2) + a (4*k+4) - a (4*k+2)
    rw [h₄, h₂, h₄, h₂]
    push_cast
    ring
  · change (a (4*(k+2)+1) : ℤ) = a (4*(k+1)+3) + a (4*(k+1)+1) - a (4*k+3)
    rw [h₁, h₃, h₁, h₃]
    push_cast
    ring
  · change (a (4*(k+2)+2) : ℤ) = a (4*(k+1)+4) + a (4*(k+1)+2) - a (4*k+4)
    rw [h₂, h₄, h₂, h₄]
    push_cast
    ring

private theorem coeff_zero_shift (F : PowerSeries ℤ) :
    coeff 0 (X * F) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply]

private theorem coeff_succ_const (n : ℕ) (z : ℤ) :
    coeff (n+1) (C z) = 0 := by
  rw [coeff_C]
  simp

private theorem coeff_zero_const (z : ℤ) : coeff 0 (C z) = z := by
  simp

theorem series_of_recurrence (u : ℕ → ℤ)
    (h : ∀ n : ℕ, 6 < n → u n = u (n-2) + u (n-4) - u (n-6))
    (h₀ : u 0 = 1) (h₁ : u 1 = 3) (h₂ : u 2 = 9)
    (h₃ : u 3 = 12) (h₄ : u 4 = 30) (h₅ : u 5 = 18) (h₆ : u 6 = 45) :
    mk u * ((X-1)^2 * (X+1)^2 * (X^2+1)) =
      (7*X^6 + 3*X^5 + 20*X^4 + 9*X^3 + 8*X^2 + 3*X + 1 : PowerSeries ℤ) := by
  let F : PowerSeries ℤ := mk u
  have hd : F * ((X-1)^2 * (X+1)^2 * (X^2+1)) =
      F - X*(X*F) - X*(X*(X*(X*F))) + X*(X*(X*(X*(X*(X*F))))) := by ring
  have hp : (7*X^6 + 3*X^5 + 20*X^4 + 9*X^3 + 8*X^2 + 3*X + 1 : PowerSeries ℤ) =
      C 1 + X*(C 3 + X*(C 8 + X*(C 9 + X*(C 20 + X*(C 3 + X*C 7))))) := by
    norm_num
    ring
  change F * _ = _
  rw [hd, hp]
  ext n
  by_cases hn : n ≤ 6
  · interval_cases n <;>
      norm_num only [map_add, map_sub, coeff_succ_X_mul, coeff_zero_shift,
        coeff_succ_const, coeff_zero_const, F, coeff_mk, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+7 := ⟨n-7, by omega⟩
    have hk : u (k+7) = u (k+5) + u (k+3) - u (k+1) := h (k+7) (by omega)
    simp only [map_add, map_sub, coeff_succ_X_mul, coeff_succ_const, F, coeff_mk]
    linarith

theorem conclusions_of_counts
    (h₀ : a 0 = 1)
    (h₁ : ∀ k : ℕ, a (4*k+1) = 15*k+3)
    (h₂ : ∀ k : ℕ, a (4*k+2) = 36*k+9)
    (h₃ : ∀ k : ℕ, a (4*k+3) = 15*k+12)
    (h₄ : ∀ k : ℕ, a (4*k+4) = 36*k+30) :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = a (n-2) + a (n-4) - a (n-6)) ∧
      mk (fun n => (a n : ℤ)) * ((X-1)^2 * (X+1)^2 * (X^2+1)) =
        (7*X^6 + 3*X^5 + 20*X^4 + 9*X^3 + 8*X^2 + 3*X + 1 : PowerSeries ℤ) := by
  have hr := recurrence_of_counts h₁ h₂ h₃ h₄
  refine ⟨hr, series_of_recurrence _ hr ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact_mod_cast h₀
  · exact_mod_cast h₁ 0
  · exact_mod_cast h₂ 0
  · exact_mod_cast h₃ 0
  · exact_mod_cast h₄ 0
  · exact_mod_cast h₁ 1
  · exact_mod_cast h₂ 1

end A261950

namespace A261950

open OMA.S_oeis_a261950

structure CountKey where
  sector : Fin 7
  uc : Fin 3
  vc : Fin 3
  face : Bool
  rx : Fin 7
  ry : Fin 7
  deriving DecidableEq, Fintype

def sectorCoords (d : Fin 7) (u v : ℕ) : ℤ × ℤ :=
  let a : ℤ := u + 1
  let b : ℤ := v
  match d.val with
  | 0 => (a, b)
  | 1 => (-b, a+b)
  | 2 => (-a-b, a)
  | 3 => (-a, -b)
  | 4 => (b, -a-b)
  | 5 => (a+b, -a)
  | _ => (0, 0)

def sectorFrom (x y : ℤ) : Fin 7 × ℕ × ℕ :=
  if 0 < x ∧ 0 ≤ y then (0, (x-1).toNat, y.toNat)
  else if x ≤ 0 ∧ 0 < x+y then (1, (x+y-1).toNat, (-x).toNat)
  else if 0 < y ∧ x+y ≤ 0 then (2, (y-1).toNat, (-x-y).toNat)
  else if x < 0 ∧ y ≤ 0 then (3, (-x-1).toNat, (-y).toNat)
  else if 0 ≤ x ∧ x+y < 0 then (4, (-x-y-1).toNat, x.toNat)
  else if y < 0 ∧ 0 ≤ x+y then (5, (-y-1).toNat, (x+y).toNat)
  else (6, 0, 0)

theorem sector_to_from (x y : ℤ) :
    let s := sectorFrom x y
    sectorCoords s.1 s.2.1 s.2.2 = (x,y) ∧ (s.1 = 6 → s.2 = (0,0)) := by
  simp only [sectorFrom]
  repeat' split
  all_goals norm_num [sectorCoords, Prod.ext_iff] <;> omega

theorem sector_from_to (d : Fin 7) (u v : ℕ) (hd : d = 6 → u = 0 ∧ v = 0) :
    let z := sectorCoords d u v
    sectorFrom z.1 z.2 = (d,u,v) := by
  fin_cases d <;> simp only [sectorCoords, sectorFrom]
  all_goals repeat' split
  all_goals norm_num [Prod.ext_iff, Fin.ext_iff, Fin.val_mk] at * <;> omega

def triangleAt (b : CountKey) (u v : ℕ) : Tri :=
  let ij := sectorCoords b.sector (b.uc+u) (b.vc+v)
  ⟨b.face, 7*ij.1+b.rx.val, 7*ij.2+b.ry.val⟩

def countKeyValid (b : CountKey) : Prop := b.sector ≠ 6 ∨ (b.uc = 0 ∧ b.vc = 0)

instance (b : CountKey) : Decidable (countKeyValid b) := by
  unfold countKeyValid
  infer_instance

def extrasValid (b : CountKey) (u v : ℕ) : Prop :=
  (b.uc ≠ 2 → u = 0) ∧ (b.vc ≠ 2 → v = 0)

def chopAxis (i : ℕ) : Fin 3 := ⟨min i 2, by omega⟩

def residueSeven (x : ℤ) : Fin 7 := ⟨(x % 7).toNat, by omega⟩

def triangleCode (t : Tri) : CountKey × ℕ × ℕ :=
  let d := sectorFrom (t.x / 7) (t.y / 7)
  (⟨d.1, chopAxis d.2.1, chopAxis d.2.2, t.up, residueSeven t.x, residueSeven t.y⟩,
    d.2.1 - 2, d.2.2 - 2)

theorem triangle_recovered (t : Tri) :
    let c := triangleCode t
    triangleAt c.1 c.2.1 c.2.2 = t ∧ countKeyValid c.1 ∧ extrasValid c.1 c.2.1 c.2.2 := by
  obtain ⟨p,x,y⟩ := t
  obtain ⟨e, eo⟩ := sector_to_from (x/7) (y/7)
  simp only [triangleCode, triangleAt, countKeyValid, extrasValid, chopAxis, residueSeven]
  generalize hg : sectorFrom (x/7) (y/7) = q at *
  obtain ⟨d,u,v⟩ := q
  simp only at *
  rw [show min u 2 + (u-2) = u by omega, show min v 2 + (v-2) = v by omega, e]
  have cut (m : ℕ) : (⟨min m 2, by omega⟩ : Fin 3) ≠ 2 → m-2 = 0 := by
    intro hn
    by_contra hc
    apply hn
    apply Fin.ext
    change min m 2 = 2
    omega
  refine ⟨?_, ?_, cut u, cut v⟩
  · simp only [Tri.mk.injEq, true_and]
    omega
  · by_cases he : d = 6
    · have hu : u = 0 := congrArg Prod.fst (eo he)
      have hv : v = 0 := congrArg Prod.snd (eo he)
      right
      subst u v
      exact ⟨rfl,rfl⟩
    · exact Or.inl he

theorem triangle_code_at (b : CountKey) (u v : ℕ) (hb : countKeyValid b)
    (hx : extrasValid b u v) : triangleCode (triangleAt b u v) = (b,u,v) := by
  obtain ⟨d,i,j,p,r,s⟩ := b
  let ij := sectorCoords d (i.val+u) (j.val+v)
  have er : (7*ij.1+(r.val : ℤ))/7 = ij.1 := by omega
  have es : (7*ij.2+(s.val : ℤ))/7 = ij.2 := by omega
  have fr : residueSeven (7*ij.1+r.val) = r := by apply Fin.ext; simp [residueSeven]; omega
  have fs : residueSeven (7*ij.2+s.val) = s := by apply Fin.ext; simp [residueSeven]; omega
  have hd : d = 6 → i.val+u = 0 ∧ j.val+v = 0 := by
    simp only [countKeyValid, extrasValid, Fin.ext_iff, Fin.val_zero, Fin.reduceFinMk] at hb hx
    intro he
    omega
  have ec := sector_from_to d (i.val+u) (j.val+v) hd
  change sectorFrom ij.1 ij.2 = _ at ec
  change ((⟨(sectorFrom ((7*ij.1+r.val)/7) ((7*ij.2+s.val)/7)).1,
      chopAxis (sectorFrom ((7*ij.1+r.val)/7) ((7*ij.2+s.val)/7)).2.1,
      chopAxis (sectorFrom ((7*ij.1+r.val)/7) ((7*ij.2+s.val)/7)).2.2,
      p, residueSeven (7*ij.1+r.val), residueSeven (7*ij.2+s.val)⟩ : CountKey),
    (sectorFrom ((7*ij.1+r.val)/7) ((7*ij.2+s.val)/7)).2.1 - 2,
    (sectorFrom ((7*ij.1+r.val)/7) ((7*ij.2+s.val)/7)).2.2 - 2) = _
  rw [er, es, ec, fr, fs]
  simp only [Prod.mk.injEq, CountKey.mk.injEq, chopAxis, Fin.ext_iff, extrasValid,
    Fin.val_mk, Fin.reduceFinMk] at *
  norm_num at *
  omega

theorem sector_growth (d : Fin 7) (i j : Fin 3) (u v : ℕ)
    (h : (i ≠ 2 → u = 0) ∧ (j ≠ 2 → v = 0))
    (hd : d = 6 → u = 0 ∧ v = 0) :
    let b := sectorCoords d i j
    let t := sectorCoords d (i+u) (j+v)
    cap t.1 = cap b.1 ∧ cap t.2 = cap b.2 ∧
      cap (-t.1-t.2) = cap (-b.1-b.2) ∧ rad t.1 t.2 = rad b.1 b.2 + u+v := by
  have hi : i.val ≠ 2 → u = 0 := fun he => h.1 (fun hi => he (by subst i; decide))
  have hj : j.val ≠ 2 → v = 0 := fun he => h.2 (fun hj => he (by subst j; decide))
  by_cases he : d = 6
  · obtain ⟨rfl,rfl⟩ := hd he
    simp
  · have hdv : d.val ≠ 6 := fun e => he (Fin.ext e)
    clear he hd
    fin_cases d <;> first | exact (hdv rfl).elim | (norm_num [sectorCoords, cap, rad, Nat.cast_add] <;> omega)

theorem born_at (b : CountKey) (u v : ℕ) (hb : countKeyValid b) (hv : extrasValid b u v) :
    born (triangleAt b u v) =
      (born (triangleAt b 0 0)).map (fun h : ℤ => h + 4 * ((u : ℤ)+v)) := by
  let z := sectorCoords b.sector (b.uc+u) (b.vc+v)
  let w := sectorCoords b.sector b.uc b.vc
  have atCoords (a c : ℤ) :
      born ⟨b.face,7*a+b.rx.val,7*c+b.ry.val⟩ =
        (tile (cap a) (cap c) (cap (-a-c)) b.face b.rx.val b.ry.val).map
          (fun k => k+4*rad a c) := by
    simp only [born]
    rw [show (7*a+(b.rx.val : ℤ))/7 = a by omega,
      show (7*c+(b.ry.val : ℤ))/7 = c by omega,
      show (7*a+(b.rx.val : ℤ))%7 = b.rx.val by omega,
      show (7*c+(b.ry.val : ℤ))%7 = b.ry.val by omega]
  have hd : b.sector = 6 → u = 0 ∧ v = 0 := by
    rcases hb with hh|⟨hi,hj⟩
    · exact fun e => (hh e).elim
    · exact fun _ => ⟨hv.1 (by simp [hi]), hv.2 (by simp [hj])⟩
  obtain ⟨ec,ed,ee,ef⟩ := sector_growth b.sector b.uc b.vc u v hv hd
  change cap z.1 = cap w.1 at ec
  change cap z.2 = cap w.2 at ed
  change cap (-z.1-z.2) = cap (-w.1-w.2) at ee
  change rad z.1 z.2 = rad w.1 w.2 + u+v at ef
  change born ⟨_,7*z.1+_,7*z.2+_⟩ = (born ⟨_,7*w.1+_,7*w.2+_⟩).map _
  rw [atCoords, atCoords, ec, ed, ee, ef]
  cases tile (cap w.1) (cap w.2) (cap (-w.1-w.2)) b.face b.rx.val b.ry.val <;>
    simp <;> ring

end A261950

namespace A261950

open OMA.S_oeis_a261950

def countSlices (i j : Fin 3) (d : ℤ) : ℕ :=
  if 0 ≤ d ∧ d % 4 = 0 then
    if i = 2 ∧ j = 2 then (d/4).toNat + 1
    else if i = 2 ∨ j = 2 ∨ d = 0 then 1 else 0
  else 0

def sliceOffsets (i j : Fin 3) (d : ℤ) (k : ℕ) : ℕ × ℕ :=
  let e := (d/4).toNat
  if i = 2 then (if j = 2 then (k,e-k) else (e,0))
  else (if j = 2 then (0,e) else (0,0))

def sliceRank (i j : Fin 3) (u : ℕ) : ℕ := if i = 2 ∧ j = 2 then u else 0

theorem slice_decode (i j : Fin 3) (d : ℤ) (k : ℕ) (hk : k < countSlices i j d) :
    let e := sliceOffsets i j d k
    (i ≠ 2 → e.1 = 0) ∧ (j ≠ 2 → e.2 = 0) ∧ d = 4*((e.1 : ℤ)+e.2) ∧
      sliceRank i j e.1 = k := by
  by_cases h₁ : i = 2 <;> by_cases h₂ : j = 2 <;>
    simp [sliceOffsets, sliceRank, countSlices, h₁, h₂] at * <;>
    (repeat' split_ifs at *) <;> omega

theorem slice_encode (i j : Fin 3) (u v : ℕ) (d : ℤ)
    (hx : (i ≠ 2 → u = 0) ∧ (j ≠ 2 → v = 0)) (he : d = 4*((u : ℤ)+v)) :
    sliceRank i j u < countSlices i j d ∧
      sliceOffsets i j d (sliceRank i j u) = (u,v) := by
  by_cases h₁ : i = 2 <;> by_cases h₂ : j = 2 <;>
    simp [sliceOffsets, sliceRank, countSlices, h₁, h₂] at * <;>
    (repeat' split_ifs at *) <;> omega

def keyStart (b : CountKey) : Option ℤ :=
  if countKeyValid b then born (triangleAt b 0 0) else none

def keySlices (b : CountKey) (n : ℕ) : ℕ :=
  match keyStart b with
  | none => 0
  | some h => countSlices b.uc b.vc ((n : ℤ)-h)

def keyOffsets (b : CountKey) (n k : ℕ) : ℕ × ℕ :=
  sliceOffsets b.uc b.vc ((n : ℤ)-(keyStart b).getD 0) k

def trianglePick (b : CountKey) (n k : ℕ) : Tri :=
  let e := keyOffsets b n k
  triangleAt b e.1 e.2

theorem pick_spec (b : CountKey) (n k : ℕ) (hk : k < keySlices b n) :
    let t := trianglePick b n k
    born t = some (n : ℤ) ∧ (triangleCode t).1 = b ∧
      sliceRank b.uc b.vc (triangleCode t).2.1 = k := by
  have hb : countKeyValid b := by
    by_contra hb
    simp [keySlices, keyStart, hb] at hk
  cases ha : born (triangleAt b 0 0) with
  | none => simp [keySlices, keyStart, hb, ha] at hk
  | some a =>
    have hs : keyStart b = some a := by simp [keyStart,hb,ha]
    simp only [keySlices, hs] at hk
    obtain ⟨h₁,h₂,he,hk'⟩ := slice_decode b.uc b.vc ((n : ℤ)-a) k hk
    let e := sliceOffsets b.uc b.vc ((n : ℤ)-a) k
    have hx : extrasValid b e.1 e.2 := ⟨h₁,h₂⟩
    change (n : ℤ)-a = 4*((e.1 : ℤ)+e.2) at he
    change sliceRank b.uc b.vc e.1 = k at hk'
    have ht : trianglePick b n k = triangleAt b e.1 e.2 := by simp [trianglePick,keyOffsets,hs,e]
    dsimp only
    rw [ht, triangle_code_at b e.1 e.2 hb hx, born_at b e.1 e.2 hb hx, ha]
    simp only [Option.map_some, Option.some.injEq, true_and]
    exact ⟨by omega, hk'⟩

theorem pick_surj (t : Tri) (n : ℕ) (ht : born t = some (n : ℤ)) :
    ∃ (b : CountKey) (k : Fin (keySlices b n)), trianglePick b n k.val = t := by
  have hc := triangle_recovered t
  generalize ha : triangleCode t = c at hc
  obtain ⟨b,u,v⟩ := c
  obtain ⟨ht',hb,hx⟩ := hc
  rw [← ht', born_at b u v hb hx] at ht
  cases he : born (triangleAt b 0 0) with
  | none => simp [he] at ht
  | some a =>
    simp only [he, Option.map_some, Option.some.injEq] at ht
    have hstart : keyStart b = some a := by simp [keyStart,hb,he]
    obtain ⟨hk,hv⟩ := slice_encode b.uc b.vc u v ((n : ℤ)-a) hx (by omega)
    refine ⟨b, ⟨sliceRank b.uc b.vc u, by simpa [keySlices,hstart] using hk⟩, ?_⟩
    simpa [trianglePick, keyOffsets, hstart, hv] using ht'

theorem generation_card_of_birth
    (hg : ∀ n t, t ∈ (state n).1 ↔ born t = some (n : ℤ)) (n : ℕ) :
    a n = ∑ b : CountKey, keySlices b n := by
  let f (x : (b : CountKey) × Fin (keySlices b n)) : ↥((state n).1) :=
    ⟨trianglePick x.1 n x.2.val, (hg n _).2 (pick_spec x.1 n x.2.val x.2.isLt).1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b,k⟩ ⟨c,l⟩ he
      have eqt : trianglePick b n k.val = trianglePick c n l.val := congrArg Subtype.val he
      obtain ⟨_,hb,hk⟩ := pick_spec b n k.val k.isLt
      obtain ⟨_,hc,hl⟩ := pick_spec c n l.val l.isLt
      obtain rfl : b = c := hb.symm.trans ((congrArg (fun t => (triangleCode t).1) eqt).trans hc)
      congr 1
      apply Fin.ext
      exact hk.symm.trans ((congrArg (fun t => sliceRank b.uc b.vc (triangleCode t).2.1) eqt).trans hl)
    · rintro ⟨t,ht⟩
      obtain ⟨b,k,hk⟩ := pick_surj t n ((hg n t).1 ht)
      exact ⟨⟨b,k⟩, Subtype.ext hk⟩
  simpa [a, Fintype.card_sigma] using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

end A261950

namespace A261950

open OMA.S_oeis_a261950

def unpackCount (m : ℕ) : CountKey :=
  ⟨⟨(m/882)%7, by omega⟩, ⟨(m/294)%3, by omega⟩, ⟨(m/98)%3, by omega⟩,
    decide ((m/49)%2 = 1), ⟨(m/7)%7, by omega⟩, ⟨m%7, by omega⟩⟩

def packCount (b : CountKey) : Fin 6174 :=
  ⟨882*b.sector.val + 294*b.uc.val + 98*b.vc.val +
    49*(if b.face then 1 else 0) + 7*b.rx.val + b.ry.val, by split <;> omega⟩

def countIndex : Fin 6174 ≃ CountKey where
  toFun k := unpackCount k.val
  invFun := packCount
  left_inv k := by
    apply Fin.ext
    simp only [packCount, unpackCount]
    by_cases h : k.val/49%2 = 1 <;> simp [h] <;> omega
  right_inv b := by
    obtain ⟨d,i,j,p,r,s⟩ := b
    cases p <;> simp [packCount, unpackCount, CountKey.mk.injEq, Fin.ext_iff] <;> omega

def birthTag (b : CountKey) : ℤ :=
  match keyStart b with
  | none => 0
  | some h => 4*h + if b.uc = 2 ∧ b.vc = 2 then 3 else if b.uc = 2 ∨ b.vc = 2 then 2 else 1

def tagWeight (n : ℕ) (c : ℤ) : ℕ :=
  let d := (n : ℤ)-c/4
  if c % 4 = 0 then 0
  else if 0 ≤ d ∧ d % 4 = 0 then
    if c % 4 = 3 then (d/4).toNat+1 else if c % 4 = 2 ∨ d = 0 then 1 else 0
  else 0

theorem tag_weight_eq (b : CountKey) (n : ℕ) :
    keySlices b n = tagWeight n (birthTag b) := by
  cases e : keyStart b with
  | none => simp [keySlices, e, birthTag, tagWeight]
  | some h =>
    by_cases h₁ : b.uc = 2 <;> by_cases h₂ : b.vc = 2 <;>
      simp [keySlices, e, birthTag, tagWeight, countSlices, h₁, h₂, Int.add_emod,
        Int.add_ediv_of_dvd_left]

def tagList : List ℤ := (List.range 6174).map (fun i => birthTag (unpackCount i))

theorem sum_on_list (g : ℕ → ℕ) (k : ℕ) :
    (∑ i : Fin k, g i.val) = ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp [List.range_succ, ih]

theorem count_as_list (n : ℕ) :
    (∑ b : CountKey, keySlices b n) = (tagList.map (tagWeight n)).sum := by
  simp_rw [tag_weight_eq]
  rw [← countIndex.sum_comp]
  simpa [tagList, List.map_map, Function.comp_def, countIndex] using
    (sum_on_list (fun i => tagWeight n (birthTag (unpackCount i))) 6174)

end A261950

namespace A261950

open OMA.S_oeis_a261950

def tagRows : List (ℤ × ℕ) :=
  [(0,5240),(1,1),(5,3),(9,9),(13,12),(17,30),(21,17),(22,1),(25,44),(26,1),
   (29,27),(33,63),(34,3),(37,21),(38,11),(41,62),(42,18),(45,19),(46,23),
   (49,49),(50,50),(53,12),(54,23),(55,1),(57,31),(58,66),(59,1),(61,2),
   (62,32),(65,15),(66,68),(67,2),(69,2),(70,18),(71,6),(73,3),(74,53),
   (75,10),(78,4),(79,13),(81,2),(82,23),(83,24),(86,4),(87,6),(90,6),
   (91,22),(95,2),(98,4),(99,8),(103,2),(107,3),(115,2)]

def addBirthRow (t : ℤ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [(t,1)]
  | (s,k)::rs =>
    if t = s then (s,k+1)::rs
    else if t < s then (t,1)::(s,k)::rs else (s,k)::addBirthRow t rs

def tallyBirthRows : List ℤ → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], rows => rows
  | t::ts, rows => tallyBirthRows ts (addBirthRow t rows)

def rowValue (f : ℤ → ℕ) (rows : List (ℤ × ℕ)) : ℕ :=
  (rows.map (fun p => p.2 * f p.1)).sum

theorem add_row_value (f : ℤ → ℕ) (t : ℤ) (rs : List (ℤ × ℕ)) :
    rowValue f (addBirthRow t rs) = f t + rowValue f rs := by
  induction rs with
  | nil => simp [addBirthRow, rowValue]
  | cons p rs ih =>
    obtain ⟨s,k⟩ := p
    by_cases he : t = s
    · subst s
      simp [rowValue, addBirthRow, Nat.add_mul]
      omega
    · by_cases hl : t < s
      · simp [addBirthRow, he, hl, rowValue]
      · simp [addBirthRow, he, hl, rowValue] at ih ⊢
        omega

theorem tally_rows_value (f : ℤ → ℕ) (ls : List ℤ) (rs : List (ℤ × ℕ)) :
    rowValue f (tallyBirthRows ls rs) = (ls.map f).sum + rowValue f rs := by
  induction ls generalizing rs with
  | nil => simp [tallyBirthRows]
  | cons t ls ih => simp [tallyBirthRows, ih, add_row_value, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem tally_tag_rows : tallyBirthRows tagList [] = tagRows := by decide +kernel

def profileTotal (n : ℕ) : ℕ := rowValue (tagWeight n) tagRows

theorem total_of_birth (hg : ∀ n t, t ∈ (state n).1 ↔ born t = some (n : ℤ)) (n : ℕ) :
    a n = profileTotal n := by
  rw [generation_card_of_birth hg, count_as_list]
  have hv := tally_rows_value (tagWeight n) tagList []
  rw [tally_tag_rows] at hv
  simpa [profileTotal, rowValue] using hv.symm

def tagSlope (r : ℕ) (c : ℤ) : ℕ :=
  if c%4 = 3 ∧ ((r : ℤ)-c/4)%4 = 0 then 1 else 0

theorem weight_step (m r : ℕ) (c : ℤ) (hc : c ≤ 115) (hn : 28 < 4*m+r) :
    tagWeight (4*(m+1)+r) c = tagWeight (4*m+r) c + tagSlope r c := by
  let x : ℤ := 4*(m : ℤ)+(r : ℤ)-c/4
  have h : 0 < x := by dsimp [x] <;> omega
  have h' : 0 < x+4 := by omega
  have e : (x+4)%4 = x%4 := by omega
  have e' : ((r : ℤ)-c/4)%4 = x%4 := by dsimp [x] <;> omega
  have f : ((x+4)/4).toNat = (x/4).toNat + 1 := by omega
  have a : ((4*(m+1)+r : ℕ) : ℤ)-c/4 = x+4 := by dsimp [x] <;> omega
  have b : ((4*m+r : ℕ) : ℤ)-c/4 = x := by dsimp [x] <;> omega
  unfold tagWeight tagSlope
  simp only [a,b,show 0 ≤ x+4 by omega,show 0 ≤ x by omega,
    true_and,show x+4 ≠ 0 by omega,ne_of_gt h,or_false,e,e',f]
  by_cases h₀ : c%4=0 <;> by_cases h₁ : c%4=3 <;> by_cases h₂ : x%4=0 <;>
    simp_all <;> omega

def profileSlope (r : ℕ) : ℕ :=
  (tagRows.map (fun p => p.2 * tagSlope r p.1)).sum

theorem total_step (m r : ℕ) (hn : 28 < 4*m+r) :
    profileTotal (4*(m+1)+r) = profileTotal (4*m+r) + profileSlope r := by
  have lift (l : List (ℤ × ℕ)) (hl : ∀ p ∈ l, p.1 ≤ 115) :
      (l.map (fun p => p.2 * tagWeight (4*(m+1)+r) p.1)).sum =
      (l.map (fun p => p.2 * tagWeight (4*m+r) p.1)).sum +
      (l.map (fun p => p.2 * tagSlope r p.1)).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [weight_step m r p.1 (hl p (by simp)) hn, Nat.mul_add,
        ih (fun q hq => hl q (by simp [hq]))]
      omega
  apply lift
  have h : tagRows.all (fun p => decide (p.1 ≤ 115)) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem total_formulas (m : ℕ) :
    profileTotal (4*m+1) = 15*m+3 ∧ profileTotal (4*m+2) = 36*m+9 ∧
    profileTotal (4*m+3) = 15*m+12 ∧ profileTotal (4*m+4) = 36*m+30 := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases hm : m < 7
    · interval_cases m <;> decide
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
      have hs : profileSlope 1 = 15 ∧ profileSlope 2 = 36 ∧
          profileSlope 3 = 15 ∧ profileSlope 4 = 36 := by decide
      rw [total_step m 1 (by omega), total_step m 2 (by omega),
          total_step m 3 (by omega), total_step m 4 (by omega)]
      omega

theorem conclusions_of_birth (hg : ∀ n t, t ∈ (state n).1 ↔ born t = some (n : ℤ)) :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = a (n-2) + a (n-4) - a (n-6)) ∧
      PowerSeries.mk (fun n => (a n : ℤ)) *
          ((PowerSeries.X-1)^2 * (PowerSeries.X+1)^2 * (PowerSeries.X^2+1)) =
        (7*PowerSeries.X^6 + 3*PowerSeries.X^5 + 20*PowerSeries.X^4 + 9*PowerSeries.X^3 +
          8*PowerSeries.X^2 + 3*PowerSeries.X + 1 : PowerSeries ℤ) := by
  apply conclusions_of_counts
  · rw [total_of_birth hg]
    decide
  · exact fun m => (total_of_birth hg _).trans (total_formulas m).1
  · exact fun m => (total_of_birth hg _).trans (total_formulas m).2.1
  · exact fun m => (total_of_birth hg _).trans (total_formulas m).2.2.1
  · exact fun m => (total_of_birth hg _).trans (total_formulas m).2.2.2

end A261950

theorem OMA.solution : type_of% @OMA.S_oeis_a261950.main :=
  A261950.conclusions_of_birth (fun n t => (A261950.state_birth n).1 t)
