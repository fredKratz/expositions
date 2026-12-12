import OMAStatements.S_oeis_a251419
-- Wagon (OEIS A251419); Huchala generating function. Proof and certificates by the Hermes research project.
namespace WagonTail
def demands (k : Nat) : List Nat := (if k < 27 then (if k < 13 then (if k < 6 then (if k < 3 then (if k < 1 then [0] else (if k < 2 then [0, 1] else [0, 1, 2, 3])) else (if k < 4 then [0, 1, 2, 3, 4, 6, 7] else (if k < 5 then [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15] else [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 24, 25, 28, 30, 31]))) else (if k < 9 then (if k < 7 then [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 48, 49, 50, 51, 56, 57, 60, 62, 63] else (if k < 8 then [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 48, 49, 50, 51, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 76, 78, 79, 96, 97, 98, 99, 100, 102, 103, 112, 113, 114, 115, 120, 121, 124, 126, 127] else [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 48, 49, 50, 51, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 76, 78, 79, 96, 97, 98, 99, 100, 102, 103, 112, 113, 114, 115, 120, 121, 124, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 140, 142, 143, 144, 145, 146, 147, 152, 153, 156, 158, 159, 192, 193, 194, 195, 196, 198, 199, 200, 201, 204, 206, 207, 224, 225, 226, 227, 228, 230, 231, 240, 241, 242, 243, 248, 249, 252, 254, 255])) else (if k < 11 then (if k < 10 then [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 128, 129, 130, 131, 132, 134, 135, 136, 137, 140, 142, 143] else [0, 1, 2, 3, 4, 6, 7, 64, 65, 66, 67, 68, 70, 71]) else (if k < 12 then [0, 1, 2, 3, 4, 6, 7, 64, 65, 66, 67, 68, 70, 71, 128, 129, 130, 131, 132, 134, 135, 192, 193, 194, 195, 196, 198, 199] else [0, 1, 2, 3, 4, 6, 7, 128, 129, 130, 131, 132, 134, 135])))) else (if k < 20 then (if k < 16 then (if k < 14 then [0, 1, 2, 3, 32, 33, 34, 35] else (if k < 15 then [0, 1, 2, 3, 32, 33, 34, 35, 64, 65, 66, 67, 96, 97, 98, 99] else [0, 1, 2, 3, 32, 33, 34, 35, 64, 65, 66, 67, 96, 97, 98, 99, 128, 129, 130, 131, 192, 193, 194, 195, 224, 225, 226, 227])) else (if k < 18 then (if k < 17 then [0, 1, 2, 3, 64, 65, 66, 67] else [0, 1, 2, 3, 64, 65, 66, 67, 128, 129, 130, 131, 192, 193, 194, 195]) else (if k < 19 then [0, 1, 2, 3, 128, 129, 130, 131] else [0, 1, 16, 17]))) else (if k < 23 then (if k < 21 then [0, 1, 16, 17, 32, 33, 48, 49] else (if k < 22 then [0, 1, 16, 17, 32, 33, 48, 49, 64, 65, 96, 97, 112, 113] else [0, 1, 16, 17, 32, 33, 48, 49, 64, 65, 96, 97, 112, 113, 128, 129, 144, 145, 192, 193, 224, 225, 240, 241])) else (if k < 25 then (if k < 24 then [0, 1, 32, 33] else [0, 1, 32, 33, 64, 65, 96, 97]) else (if k < 26 then [0, 1, 32, 33, 64, 65, 96, 97, 128, 129, 192, 193, 224, 225] else [0, 1, 64, 65]))))) else (if k < 41 then (if k < 34 then (if k < 30 then (if k < 28 then [0, 1, 64, 65, 128, 129, 192, 193] else (if k < 29 then [0, 1, 128, 129] else [0, 4])) else (if k < 32 then (if k < 31 then [0, 4, 8, 12] else [0, 4, 8, 12, 16, 24, 28]) else (if k < 33 then [0, 4, 8, 12, 16, 24, 28, 32, 36, 48, 56, 60] else [0, 4, 8, 12, 16, 24, 28, 32, 36, 48, 56, 60, 64, 68, 72, 76, 96, 100, 112, 120, 124]))) else (if k < 37 then (if k < 35 then [0, 4, 8, 12, 16, 24, 28, 32, 36, 48, 56, 60, 64, 68, 72, 76, 96, 100, 112, 120, 124, 128, 132, 136, 140, 144, 152, 156, 192, 196, 200, 204, 224, 228, 240, 248, 252] else (if k < 36 then [0, 4, 8, 12, 128, 132, 136, 140] else [0, 4, 64, 68])) else (if k < 39 then (if k < 38 then [0, 4, 64, 68, 128, 132, 192, 196] else [0, 4, 128, 132]) else (if k < 40 then [0, 8] else [0, 8, 16, 24])))) else (if k < 48 then (if k < 44 then (if k < 42 then [0, 8, 16, 24, 32, 48, 56] else (if k < 43 then [0, 8, 16, 24, 32, 48, 56, 64, 72, 96, 112, 120] else [0, 8, 16, 24, 32, 48, 56, 64, 72, 96, 112, 120, 128, 136, 144, 152, 192, 200, 224, 240, 248])) else (if k < 46 then (if k < 45 then [0, 8, 128, 136] else [0, 16]) else (if k < 47 then [0, 16, 32, 48] else [0, 16, 32, 48, 64, 96, 112]))) else (if k < 51 then (if k < 49 then [0, 16, 32, 48, 64, 96, 112, 128, 144, 192, 224, 240] else (if k < 50 then [0, 32] else [0, 32, 64, 96])) else (if k < 53 then (if k < 52 then [0, 32, 64, 96, 128, 192, 224] else [0, 64]) else (if k < 54 then [0, 64, 128, 192] else [0, 128]))))))
def trow8 (x : Nat) : Nat :=
 let i := min x 510
 let t := i/511
 ((0x10000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784000001000002000001000743c71c57c71c4dbaeb94a698060000010000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784d34d1ad34d10d34d1ad3490acb2c98cb2c8ebefbd5aaa8470000010000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784000001000002000001000743c71c57c71c4dbaeb94a698060000010000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c5db6d9cdb6d92db6d9cdb698cdb6d9cdb6d92db6d9cb2c8c9d75d5bd75d51d75d5bd7594bcf3cd9cf3ccfc30c16aeb888 : Nat) >>> (6*(i%511))) % (2^6)
end WagonTail
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
section
namespace WagonUpper
def key (x : Nat) := if x < 9 then x else 9 + (x-9)%7
def rep (x : Nat) := if x < 10 then x else 10 + (x-10)%7
def row : Nat → Nat
  | 0 => 0x48806e000000bb420000122200020000ffff00000000ffff00000000ffff0000
  | 1 => 0x10079000d224400350000eddc000100000000000000000000000000000000
  | 2 => 0x244200000000dda0000000000000244000000000ffff00000000ffff0000
  | 3 => 0x50000dbb4000000000001448800040000dbb6000000000000000000000000
  | 4 => 0xbb750000000400034891000d0000bb74000100000000489100000000ffff0000
  | 5 => 0x891000000000b768000000000000891200000002b76e000000000000
  | 6 => 0x91220001000076ed00000002000091220000000076ed000000000000ffff0000
  | 7 => 0x6edd0000000100001224000100006edc0003000000021220000200000000
  | 8 => 0x224400000000eddb000100000000224400000000edda00010000
  | 9 => 0x244800010000ddbb000000000000244800010000ddba000200020000fe42
  | 10 => 0xdbb7000000000000448900000000dbb60002000000004488000000da
  | 11 => 0xbb76000100000000489100000000bb7600010000000048900002001abb408802
  | 12 => 0x891200000000b76e000100000000891200000002b76a000000010088
  | 13 => 0x91220000000076ed00010000000091220000000076ed0000000000109100001a
  | 14 => 0x6edd0001000000001224000000006edc0003000000021220000200016ed0
  | 15 => 0x100000000224400010000eddb000100000000224400000000edda00010010
  | _ => 0
def selectedKey (a b c : Nat) := (row a).testBit (16*b+c)
def sel (a b c : Nat) := selectedKey (key a) (key b) (key c)
def covers (a b c : Nat) := sel a b c ||
 (decide (0<a) && (sel (a-1) (b+1) c || sel (a-1) b (c+1))) ||
 (decide (0<b) && (sel (a+1) (b-1) c || sel a (b-1) (c+1))) ||
 (decide (0<c) && (sel (a+1) b (c-1) || sel a (b+1) (c-1)))
private theorem rep_lt (x : Nat) : rep x < 17 := by unfold rep; split <;> omega
private theorem hzero (x : Nat) : 0 < rep x ↔ 0 < x := by unfold rep; split <;> omega
private theorem still (x : Nat) (d : Nat) (hd : d≤2) : key (rep x+d-1)=key (x+d-1) := by
  unfold rep key; split_ifs <;> omega
private theorem small (x : Nat) : rep x<10 → rep x=x := by unfold rep; split <;> omega
private theorem finite_cover : ∀ a b c : Fin 17, (10≤a.val ∨ 10≤b.val ∨ 10≤c.val ∨ 21≤a.val+b.val+c.val+1) → covers a b c=true := by decide +kernel
theorem cover_all (a b c : Nat) (hn : 21≤a+b+c+1) : covers a b c = true := by
 have hsize : 10 ≤ rep a ∨ 10 ≤ rep b ∨ 10 ≤ rep c ∨ 21 ≤ rep a+rep b+rep c+1 := by
  have := small a; have := small b; have := small c; omega
 have hv := finite_cover ⟨rep a,rep_lt a⟩ ⟨rep b,rep_lt b⟩ ⟨rep c,rep_lt c⟩ hsize
 have h0 (x : Nat) : key (rep x)=key x := by simpa using still x 1 (by decide)
 have hm (x : Nat) : key (rep x-1)=key (x-1) := still x 0 (by decide)
 have hp (x : Nat) : key (rep x+1)=key (x+1) := by simpa using still x 2 (by decide)
 simpa only [Nat.add_zero,covers,sel,hzero,hp,h0,hm] using hv
end WagonUpper
end
section
namespace WagonGeom
noncomputable section
open Finset
abbrev Pt := ℤ × ℤ
def board (n : ℕ) : Finset Pt :=
  (((Ico (0:ℤ) n) ×ˢ (Ico (0:ℤ) n)).filter (fun v => v.1+v.2<n))
@[simp] theorem mem_board {n : ℕ} {x y : ℤ} :
    (x,y) ∈ board n ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+y<n := by
  simp [board]; omega
def hit (v w : Pt) : ℤ := if v=w then 1 else 0
def slots (u v : Pt) : ℤ :=
  hit v u + hit v (u.1+1,u.2) + hit v (u.1-1,u.2) +
  hit v (u.1,u.2+1) + hit v (u.1,u.2-1) +
  hit v (u.1+1,u.2-1) + hit v (u.1-1,u.2+1)
def mult (D : Finset Pt) (v : Pt) : ℤ := ∑ u ∈ D, slots u v
def Dominates (n : ℕ) (D : Finset Pt) : Prop :=
  D ⊆ board n ∧ ∀ v ∈ board n, 1 ≤ mult D v
def missing (n : ℕ) (u : Pt) : ℤ :=
  (if u.1=0 then 2 else 0)+(if u.2=0 then 2 else 0)+
  (if u.1+u.2+1=n then 2 else 0)
private theorem sum_hit (A : Finset Pt) (u : Pt) :
    ∑ v ∈ A, hit v u = if u ∈ A then 1 else 0 := by classical simp [hit]
theorem slots_conserve {n : ℕ} {u : Pt} (hu : u ∈ board n) :
    (∑ v ∈ board n, slots u v) + missing n u = 7 := by
  rcases u with ⟨x,y⟩
  rw [mem_board] at hu
  simp only [slots, sum_add_distrib, sum_hit, mem_board, missing]
  split_ifs <;> omega
theorem board_step (n : ℕ) : (board (n+1)).card = (board n).card + (n+1) := by
  classical
  let f : ℤ ↪ Pt := ⟨fun x => (x,(n:ℤ)-x), fun x y h => congrArg Prod.fst h⟩
  let diag := (Ico (0:ℤ) ((n:ℤ)+1)).map f
  have dm (x y : ℤ) : (x,y) ∈ diag ↔ 0 ≤ x ∧ x ≤ n ∧ x+y=n := by
    simp only [diag, mem_map, mem_Ico]
    change (∃ a : ℤ, (0 ≤ a ∧ a < (n:ℤ)+1) ∧ (a,(n:ℤ)-a)=(x,y)) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨a,ha,hx,hy⟩; omega
    · intro h; exact ⟨x,by omega,rfl,by omega⟩
  have union_eq : board (n+1) = board n ∪ diag := by
    ext ⟨x,y⟩; simp only [mem_union,mem_board,dm,Nat.cast_add,Nat.cast_one]; omega
  have dj : Disjoint (board n) diag := by
    rw [Finset.disjoint_left]; rintro ⟨x,y⟩ h k
    rw [mem_board] at h; rw [dm] at k; omega
  rw [union_eq, card_union_of_disjoint dj]
  simp [diag]
theorem twice_board_card (n : ℕ) : 2*(board n).card = n*(n+1) := by
  induction n with
  | zero => have he : board 0 = ∅ := by ext ⟨x,y⟩; simp; omega
            simp [he]
  | succ n ih => rw [board_step]; nlinarith
def loss (n : ℕ) (D : Finset Pt) (v : Pt) : ℤ :=
  mult D v - 1 + if v ∈ D then missing n v else 0
theorem loss_identity {n : ℕ} {D : Finset Pt} (hD : D ⊆ board n) :
    (∑ v ∈ board n, loss n D v) = 7 * D.card - (board n).card := by
  classical
  have wall : (∑ v ∈ board n, (if v ∈ D then missing n v else 0)) =
      ∑ v ∈ D, missing n v := by
    rw [← sum_filter]; congr 1; ext v; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hD h)
  simp only [loss, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, wall, mult]
  rw [sum_comm]
  have eq := calc
    (∑ u ∈ D, ∑ v ∈ board n, slots u v) + ∑ u ∈ D, missing n u =
        ∑ u ∈ D, ((∑ v ∈ board n, slots u v) + missing n u) := sum_add_distrib.symm
    _ = ∑ _u ∈ D, (7:ℤ) := sum_congr rfl (fun u hu => slots_conserve (hD hu))
    _ = (D.card:ℤ)*7 := by simp
  omega
theorem loss_nonneg {n : ℕ} {D : Finset Pt} (hd : Dominates n D)
    {v : Pt} (hv : v ∈ board n) : 0 ≤ loss n D v := by
  have h := hd.2 v hv
  have w : 0 ≤ missing n v := by unfold missing; split_ifs <;> decide
  unfold loss; split <;> omega
def stripCharge (n : ℕ) (D : Finset Pt) (i : Fin 3) : ℤ :=
  ∑ v ∈ board n,
    let x := v.1; let y := v.2; let z := (n:ℤ)-1-x-y
    match i.val with
    | 0 => if y < 8 ∧ 8 ≤ z then loss n D v else 0
    | 1 => if z < 8 ∧ 8 ≤ x then loss n D v else 0
    | _ => if x < 8 ∧ 8 ≤ y then loss n D v else 0
theorem three_strip_bound {n : ℕ} {D : Finset Pt} (hd : Dominates n D) :
    stripCharge n D 0 + stripCharge n D 1 + stripCharge n D 2 ≤
    7 * D.card - (board n).card := by
  rw [← loss_identity hd.1]
  unfold stripCharge
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have := loss_nonneg hd hv
  let z := (n:ℤ)-1-v.1-v.2
  change (if v.2<8 ∧ 8≤z then loss n D v else 0) + (if z<8 ∧ 8≤v.1 then loss n D v else 0) + (if v.1<8 ∧ 8≤v.2 then loss n D v else 0) ≤ _
  split_ifs <;> omega
def near (u v : Pt) : Prop :=
  v=u ∨ v=(u.1+1,u.2) ∨ v=(u.1-1,u.2) ∨ v=(u.1,u.2+1) ∨
  v=(u.1,u.2-1) ∨ v=(u.1+1,u.2-1) ∨ v=(u.1-1,u.2+1)
private theorem slots_nonneg (u v : Pt) : 0 ≤ slots u v := by
  simp only [slots,hit]; split_ifs <;> decide
private theorem near_iff (u v : Pt) : near u v ↔ 1 ≤ slots u v := by
  simp only [near,slots,hit]; split_ifs <;> simp_all
theorem dominates_iff {n : ℕ} {D : Finset Pt} : Dominates n D ↔
    D ⊆ board n ∧ ∀ v ∈ board n, ∃ u ∈ D, near u v := by
  classical
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h v hv
    by_contra! bad
    have z : mult D v = 0 := by
      apply sum_eq_zero; intro u hu
      have hn := slots_nonneg u v
      have hb := bad u hu; rw [near_iff] at hb; omega
    have := h v hv; omega
  · rintro h v hv
    obtain ⟨u,hu,hituv⟩ := h v hv
    exact (near_iff u v).mp hituv |>.trans (single_le_sum (fun w _ => slots_nonneg w v) hu)
def claimed (n : ℕ) : ℕ := (n*n+7*n-23)/14
def budget (n : ℕ) : ℤ := 7*((claimed n:ℤ)-1) - ((n*(n+1)/2:ℕ):ℤ) - 3*((n:ℤ)-8)
theorem counterexample_budget {n : ℕ} {D : Finset Pt} (hd : Dominates n D)
    (hsmall : D.card < claimed n) :
    stripCharge n D 0 + stripCharge n D 1 + stripCharge n D 2 - 3*((n:ℤ)-8) ≤ budget n := by
  have hc := twice_board_card n
  have hc' : n*(n+1)/2 = (board n).card := by omega
  have h := three_strip_bound hd
  rw [budget,hc']; omega
end
end WagonGeom
end
set_option maxHeartbeats 2000000 in
section
namespace WagonGF
open WagonGeom PowerSeries
open scoped PowerSeries
def value (n : ℕ) : ℤ := if n<14 then ([0,1,1,2,3,3,5,6,7,9,10,13,15,17] : List ℤ)[n]! else claimed n
theorem rec7 {n : ℕ} (hn : 14≤n) : value (n+7) = value n + n + 7 := by
  have pos : 23≤n*n+7*n := by nlinarith
  have E : (n+7)*(n+7)+7*(n+7)-23 = n*n+7*n-23+14*(n+7) := by
    have H : (n+7)*(n+7)+7*(n+7) = n*n+7*n+14*(n+7) := by ring
    rw [H]; omega
  simp [value,show ¬n+7<14 by omega,show ¬n<14 by omega,claimed,E,Nat.add_mul_div_left,add_assoc]
def delay (n k : ℕ) := if k≤n then value (n-k) else 0
def coeffD (n : ℕ) : ℤ := delay n 9 - 2*delay n 8 + delay n 7 - delay n 2 + 2*delay n 1 - value n
noncomputable def numerator (X : ℤ⟦X⟧) := X^22-X^21-X^19+X^18+X^18-X^17-X^14+X^13+X^13-X^11-X^11+X^10+X^10-X^9-X^9+X^8+X^7-X^6-X^6+X^5-X^3+X^2-X^1
theorem retreat (n k : ℕ) (hk : k+21≤n) : value (n-k)=value (n-(k+7)) + (↑(n-k) : ℤ) := by
  have h := rec7 (n:=n-(k+7)) (by omega); rw [show n-(k+7)+7=n-k by omega] at h; omega
private theorem zeroCoeff {n : ℕ} (hn : 23≤n) : coeffD n=0 := by
  have h0 := retreat n 0 (by omega); have h1 := retreat n 1 (by omega); have h2 := retreat n 2 (by omega)
  norm_num at h0 h1 h2; simp [coeffD,delay,show 9≤n by omega,show 8≤n by omega,show 7≤n by omega,show 2≤n by omega,show 1≤n by omega]; omega
theorem generating_function : ((X:ℤ⟦X⟧)-1)^2*(X^7-1)*mk value = numerator X := by
  let x : ℤ⟦X⟧ := X; let f : ℤ⟦X⟧ := mk value
  change (x-1)^2*(x^7-1)*f = numerator x
  have ex : (x-1)^2*(x^7-1)*f = x^9*f - x^8*f - x^8*f + x^7*f - x^2*f + x^1*f + x^1*f - f := by ring
  rw [ex]; apply PowerSeries.ext; intro n
  have sh (k : ℕ) : coeff n (x^k*f) = delay n k := by simp only [x,f,coeff_X_pow_mul',coeff_mk,delay]
  simp only [map_add,map_sub,sh,f,coeff_mk,numerator,x,coeff_X_pow]
  have e : delay n 9 - delay n 8 - delay n 8 + delay n 7 - delay n 2 + delay n 1 + delay n 1 - value n = coeffD n := by unfold coeffD; ring
  rw [e]
  by_cases h : n≤22
  · interval_cases n <;> decide
  · rw [zeroCoeff (by omega)]; simp (disch := omega) only [if_neg]; norm_num
end WagonGF
end
section
namespace WagonCount
open WagonGeom WagonUpper Finset
abbrev Fn := ℤ → ℤ → ℤ → ℤ
noncomputable def I (n : ℕ) (f : Fn) : ℤ := ∑ v∈board n, f v.1 v.2 ((n:ℤ)-1-v.1-v.2)
def shift (dx dy dz : ℤ) (f : Fn) : Fn := fun a b c =>
  if dx≤a ∧ dy≤b ∧ dz≤c then f (a-dx) (b-dy) (c-dz) else 0
def delta (dx dy dz : ℤ) (f : Fn) : Fn := fun a b c => f a b c - shift dx dy dz f a b c
theorem shift_sum (n : ℕ) (f : Fn) {x y z : ℤ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (s : x+y+z=7) : I (n+7) (shift x y z f) = I n f := by
  unfold I shift; rw [←sum_filter]; apply sum_bij (fun v _ => (v.1-x,v.2-y))
  · rintro ⟨a,b⟩ h; simp only [mem_filter,mem_board,Nat.cast_add,Nat.cast_ofNat] at h; rw [mem_board]; omega
  · rintro ⟨a,b⟩ _ ⟨u,v⟩ _ h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
  · rintro ⟨a,b⟩ h; rw [mem_board] at h; refine ⟨(a+x,b+y),?_,?_⟩
    · simp only [mem_filter,mem_board,Nat.cast_add,Nat.cast_ofNat]; omega
    · simp
  · rintro ⟨a,b⟩ _; simp only [Nat.cast_add,Nat.cast_ofNat]; congr 1; omega
theorem delta_sum (n : ℕ) (f : Fn) {x y z : ℤ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (s : x+y+z=7) : I (n+7) (delta x y z f) = I (n+7) f - I n f := by
  rw [←shift_sum n f hx hy hz s]; unfold I delta; rw [sum_sub_distrib]
def selected : Fn := fun a b c => if sel a.toNat b.toNat c.toNat then 1 else 0
noncomputable def D (n : ℕ) := (board n).filter fun v => sel v.1.toNat v.2.toNat ((n:ℤ)-1-v.1-v.2).toNat
theorem selected_card (n : ℕ) : I n selected = (D n).card := by
  unfold I selected D; simp [sum_boole]
theorem key_shift (a : ℤ) (h : 16≤a) : key (a-7).toNat = key a.toNat := by unfold key; split_ifs <;> omega
private theorem dp (a b c : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hg : 46≤a+b+c) :
    delta 7 0 0 (delta 0 7 0 (delta 0 0 7 selected)) a b c=0 := by
  unfold delta shift; simp only [ha,hb,hc,true_and,and_true,sub_zero]
  by_cases A : 7≤a <;> by_cases B' : 7≤b <;> by_cases C : 7≤c
  all_goals simp only [A,B',C,if_pos,if_false,if_true,not_false_eq_true,and_true,true_and,false_and,and_false]
  all_goals try simp only [show 0≤a-7 ↔ 7≤a by omega,show 0≤b-7 ↔ 7≤b by omega,A,B',true_and,false_and,and_true,and_false,if_false,if_true]
  all_goals have or : 16≤a ∨ 16≤b ∨ 16≤c := by omega
  all_goals rcases or with H|H|H <;> first | omega | (unfold selected sel; simp only [key_shift _ H]; ring)
theorem third (n : ℕ) (hn : 47≤n+21) : I (n+21) selected - 3*I (n+14) selected + 3*I (n+7) selected - I n selected = 0 := by
  let A := delta 0 0 7 selected; let B := delta 0 7 0 A
  have h : I (n+21) (delta 7 0 0 B)=0 := by
    unfold I; apply sum_eq_zero; rintro ⟨a,b⟩ hv; rw [mem_board] at hv
    apply dp <;> push_cast at * <;> omega
  have H1 := delta_sum (n+14) B (x:=7) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide)
  have H2 (i : ℕ) := delta_sum i A (x:=0) (y:=7) (z:=0) (by decide) (by decide) (by decide) (by decide)
  have H3 (i : ℕ) := delta_sum i selected (x:=0) (y:=0) (z:=7) (by decide) (by decide) (by decide) (by decide)
  change I (n+21) (delta 7 0 0 B) = I (n+21) B-I (n+14) B at H1
  rw [H1] at h; dsimp only [B] at h; rw [H2 (n+14),H2 (n+7)] at h
  dsimp only [A] at h; rw [H3 (n+14),H3 (n+7),H3 n] at h; linarith
end WagonCount
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
section
namespace WagonUpperProof
open WagonCount WagonUpper WagonGeom WagonGF Finset
theorem count_all {n : ℕ} (hn : 21≤n) : I n selected = (claimed n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤46
    · interval_cases n <;> decide +kernel
    · have H := third (n-21) (by omega)
      rw [show n-21+21=n by omega,show n-21+14=n-7 by omega,show n-21+7=n-14 by omega] at H
      rw [ih (n-7) (by omega) (by omega),ih (n-14) (by omega) (by omega),ih (n-21) (by omega) (by omega)] at H
      have h0 := retreat n 0 (by omega); have h7 := retreat n 7 (by omega); have h14 := retreat n 14 (by omega)
      norm_num [value,if_neg (by omega : ¬n<14)] at h0 h7 h14
      simp (disch := omega) only [if_neg] at h0 h7 h14; omega
end WagonUpperProof
end
set_option maxHeartbeats 2000000 in
section
namespace WagonConstruct
open WagonCount WagonUpper WagonUpperProof WagonGeom Finset
theorem dominates {n : ℕ} (hn : 21≤n) : Dominates n (D n) := by
  rw [dominates_iff]; refine ⟨filter_subset _ _,?_⟩
  rintro ⟨a,b⟩ hv; rw [mem_board] at hv
  let x := a.toNat; let y := b.toNat; let z := ((n:ℤ)-1-a-b).toNat
  have H : x+y+z+1=n := by dsimp [x,y,z]; omega
  have cov := cover_all x y z (by omega)
  simp only [covers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cov
  have witness (i j k : ℕ) (h : i+j+k+1=n) (s : sel i j k=true) (w : near (i,j) (a,b)) : ∃ u∈D n, near u (a,b) := by
    refine ⟨(i,j),mem_filter.mpr ⟨mem_board.mpr ⟨by positivity,by positivity,by omega⟩,?_⟩,w⟩
    simp only [Int.toNat_natCast]; convert s using 2 <;> omega
  rcases cov with ((s|⟨hx,s|s⟩)|⟨hy,s|s⟩)|⟨hz,s|s⟩
  all_goals apply witness _ _ _ (by omega) s; simp only [near,Prod.mk.injEq]; dsimp only [x,y,z] at *; omega
theorem upper {n : ℕ} (hn : 21≤n) : ∃ S : Finset Pt, Dominates n S ∧ S.card=claimed n := by
  refine ⟨D n,dominates hn,?_⟩
  exact_mod_cast ((selected_card n).symm.trans (count_all hn))
end WagonConstruct
end
section
namespace WagonSmall
open WagonGeom Finset
def ball (v : Pt) : Finset Pt := let (a,b):=v; {(a,b),(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a+1,b-1),(a-1,b+1)}
theorem in_ball (u v : Pt) : v ∈ ball u ↔ near u v := by rcases u with ⟨a,b⟩; simp [ball,near]
def cost (w : Pt → ℕ) (p : Pt) := ∑ v ∈ ball p, w v
theorem weak_dual {n : ℕ} {S : Finset Pt} (hd : Dominates n S) (w : Pt→ℕ) :
    ∑ v∈board n, w v ≤ ∑ p∈S, cost w p := by
  have cov := (dominates_iff.mp hd).2
  calc
    _ ≤ ∑ v∈board n, ∑ p∈S, if v∈ball p then w v else 0 := by
      apply sum_le_sum; intro v hv; obtain ⟨p,hp,hm⟩ := cov v hv
      have le := single_le_sum (f:=fun p => if v∈ball p then w v else 0) (fun p _ => Nat.zero_le _) hp
      simpa only [if_pos (in_ball p v |>.2 hm)] using le
    _ = ∑ p∈S, ∑ v∈(board n).filter (·∈ball p), w v := by rw [sum_comm]; simp only [sum_filter]
    _ ≤ _ := by apply sum_le_sum; intro p _; apply sum_le_sum_of_subset_of_nonneg; exact fun v h => (mem_filter.mp h).2; intros; omega
def Dead (n k : ℕ) (Y N : Finset Pt) := ∀ S, Dominates n S → S.card≤k → Y⊆S → Disjoint N S → False
theorem branch {n k : ℕ} {Y N : Finset Pt} (p : Pt) (l : Dead n k Y (insert p N)) (r : Dead n k (insert p Y) N) : Dead n k Y N := by
  intro S hd sm hy hn; by_cases h : p∈S
  · exact r S hd sm (insert_subset h hy) hn
  · exact l S hd sm hy (disjoint_insert_left.mpr ⟨h,hn⟩)
def weight (n width word : ℕ) (p : Pt) : ℕ := if 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2<n then
 (word >>> (width*(n*p.1.toNat+p.2.toNat)))%2^width else 0
noncomputable def leafOK (n k : ℕ) (Y N : Finset Pt) (M width word : ℕ) :=
 let w := weight n width word
 decide (M*(k-Y.card) < ∑ v∈board n, w v) && decide (∀ d∈board n, d∈N ∨ cost w d ≤ if d∈Y then 0 else M)
theorem leaf {n k : ℕ} {Y N : Finset Pt} (M width word : ℕ) (h : leafOK n k Y N M width word = true) : Dead n k Y N := by
  intro S hd sm hy hn; let w := weight n width word
  obtain ⟨total,caps⟩ := Bool.and_eq_true_iff.mp h
  have total' := of_decide_eq_true total
  have upper (p : Pt) (hp : p∈S) : cost w p ≤ if p∈Y then 0 else M := by
    have H := (of_decide_eq_true caps) p (hd.1 hp)
    exact H.resolve_left (fun h => Finset.disjoint_left.mp hn h hp)
  have le := (weak_dual hd w).trans (sum_le_sum upper)
  have eq : (∑ p∈S, if p∈Y then 0 else M) = (S.card-Y.card)*M := by
    have e : S.filter (fun p => p∉Y) = S\Y := by ext; simp
    rw [←card_sdiff_of_subset hy,←e]; simp [←Finset.sum_boole,ite_not,Finset.sum_ite]
  rw [eq] at le; have h' := Nat.mul_le_mul_left M (Nat.sub_le_sub_right sm Y.card)
  rw [Nat.mul_comm] at le; exact (Nat.not_lt_of_ge (le.trans h')) total'
end WagonSmall
end
set_option maxRecDepth 20000 in
section
namespace ShortDual
open WagonGeom WagonSmall Finset
def sites (N : ℕ) := (List.range N).flatMap fun a => (List.range (N-a)).map fun b => 23+22*a+b
def pt (i : ℕ) : Pt := (((i/22:ℕ):ℤ)-1,((i%22:ℕ):ℤ)-1) -- casts specified below
def ix (p : Pt) : ℕ := (23+22*p.1+p.2).toNat
theorem inv (i : ℕ) : ix (pt i)=i := by unfold ix pt; dsimp; omega
theorem pt_inj : Function.Injective pt := fun a b h => by simpa only [inv] using congrArg ix h
def pts (l : List ℕ) := (l.map pt).toFinset
def D (N K : ℕ) (y n : List ℕ) := Dead N K (pts y) (pts n)
theorem fork {N K} (j : ℕ) {y n} (l : D N K y (j::n)) (r : D N K (j::y) n) : D N K y n := by
 apply branch (pt j)
 · simpa [D,pts] using l
 · simpa [D,pts] using r
def seven (f : ℕ → ℕ) (i : ℕ) := f i+f (i+22)+f (i-22)+f (i+1)+f (i-1)+f (i+21)+f (i-21)
theorem sev (f : ℕ → ℕ) (i : ℕ) : cost (fun p => f (ix p)) (pt i) = seven f i := by
 have e0 : ix ((pt i).1+1,(pt i).2) = i+22 := by unfold ix pt; dsimp; omega
 have e1 : ix ((pt i).1-1,(pt i).2) = i-22 := by unfold ix pt; dsimp; omega
 have e2 : ix ((pt i).1,(pt i).2+1) = i+1 := by unfold ix pt; dsimp; omega
 have e3 : ix ((pt i).1,(pt i).2-1) = i-1 := by unfold ix pt; dsimp; omega
 have e4 : ix ((pt i).1+1,(pt i).2-1) = i+21 := by unfold ix pt; dsimp; omega
 have e5 : ix ((pt i).1-1,(pt i).2+1) = i-21 := by unfold ix pt; dsimp; omega
 unfold cost ball seven
 simp (disch := (simp [Prod.ext_iff] <;> omega)) only [sum_insert, sum_singleton,Prod.mk.eta,inv,e0,e1,e2,e3,e4,e5]
 ac_rfl

def ok (N K : ℕ) (y n : List ℕ) (M : ℕ) (f : ℕ → ℕ) :=
 decide (M*(K-(pts y).card) < ((sites N).map f).sum) && (sites N).all (fun i => n.contains i || decide (seven f i ≤ if y.contains i then 0 else M))
theorem cert {N K y n M f} (full : pts (sites N) = board N) (nod : ((sites N).map pt).Nodup) (h : ok N K y n M f = true) : D N K y n := by
 intro S hd sm hy hn
 obtain ⟨total,caps⟩ := Bool.and_eq_true_iff.mp h
 let w := fun p => f (ix p)
 have mass : ∑ p ∈ board N, w p = ((sites N).map f).sum := by
  rw [← full,pts,List.sum_toFinset _ nod,List.map_map]; simp [Function.comp_def,w,inv]
 have upper (p : Pt) (hp : p∈S) : cost w p ≤ if p∈pts y then 0 else M := by
  have hmem := hd.1 hp; rw [←full] at hmem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have ni : i ∉ n := fun H => Finset.disjoint_left.mp hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,H,rfl⟩)) hp
  have H := List.all_eq_true.mp caps i hi
  simpa [w,sev,ni,pts,pt_inj.eq_iff] using H
 have le := (weak_dual hd w).trans (sum_le_sum upper)
 have eq : (∑ p∈S, if p∈pts y then 0 else M) = (S.card-(pts y).card)*M := by
  have e : S.filter (fun p => p∉pts y) = S \ pts y := by ext; simp
  rw [←card_sdiff_of_subset hy,←e]; simp [Finset.sum_ite]
 rw [mass,eq,Nat.mul_comm] at le
 exact (Nat.not_lt_of_ge (le.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right sm _)))) (of_decide_eq_true total)
def val (w word i : ℕ) := (word >>> (w*i)) % (2^w)
theorem grid {n : ℕ} (cap : n ≤ 21) : pts (sites n) = board n := by
 ext ⟨x,y⟩
 simp only [pts,sites,List.mem_toFinset,List.mem_map,List.mem_flatMap,List.mem_range,mem_board]
 constructor
 · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,e⟩
   simp only [pt,Prod.mk.injEq] at e
   omega
 · intro h
   refine ⟨23+22*x.toNat+y.toNat,⟨x.toNat,by omega,y.toNat,by omega,rfl⟩,?_⟩
   simp only [pt,Prod.mk.injEq]; constructor <;> omega
theorem grid_nod {n : ℕ} (cap : n ≤ 21) : ((sites n).map pt).Nodup := by
 apply List.Nodup.map pt_inj
 apply List.nodup_flatMap.mpr
 constructor
 · intro a _; exact List.nodup_range.map (by intro x y h; dsimp at h; omega)
 · apply List.Pairwise.imp _ List.nodup_range
   intro a b h x hx hy
   obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
   obtain ⟨j,hj,eq⟩ := List.mem_map.mp hy
   simp only [List.mem_range] at hi hj
   exact h (by omega)
def digit (N w v i : Nat) : Nat :=
 let a := i/22; let b := i%22
 if 0<a ∧ 0<b ∧ a+b≤N+1 then val w v ((a-1)*(2*N+2-a)/2+(b-1)) else 0
inductive Trace where
 | leaf (M w v : Nat)
 | forkAt (i : Nat) (left right : Trace)
def Trace.check (N K : Nat) : Trace → List Nat → List Nat → Bool
 | .leaf M w v,y,z => ok N K y z M (digit N w v)
 | .forkAt i l r,y,z => l.check N K y (i::z) && r.check N K (i::y) z
theorem Trace.valid {N K} (full : pts (sites N) = board N) (nod : ((sites N).map pt).Nodup) (t : Trace) (y z) (h : t.check N K y z = true) : D N K y z := by
 induction t generalizing y z with
 | leaf M w v => exact cert full nod h
 | forkAt i l r il ir =>
   have p := Bool.and_eq_true_iff.mp h
   exact fork i (il y (i::z) p.1) (ir (i::y) z p.2)
structure Checked (N K : Nat) where
 trace : Trace
 checked : trace.check N K [] [] = true
end ShortDual
namespace WagonLP01
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 1 0 := ⟨(.leaf 1 1 0x1), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 1 S) : 1 ≤ S.card := by
 have f : pts (sites 1) = board 1 := grid (by decide)
 have nd : ((sites 1).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP01
namespace WagonLP02
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 2 0 := ⟨(.leaf 1 1 0x4), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 2 S) : 1 ≤ S.card := by
 have f : pts (sites 2) = board 2 := grid (by decide)
 have nd : ((sites 2).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP02
namespace WagonLP03
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 3 1 := ⟨(.leaf 2 1 0x25), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 3 S) : 2 ≤ S.card := by
 have f : pts (sites 3) = board 3 := grid (by decide)
 have nd : ((sites 3).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP03
namespace WagonLP04
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 4 2 := ⟨(.leaf 1 1 0x209), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 4 S) : 3 ≤ S.card := by
 have f : pts (sites 4) = board 4 := grid (by decide)
 have nd : ((sites 4).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP04
namespace WagonLP05
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 5 2 := ⟨(.leaf 1 1 0x411), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 5 S) : 3 ≤ S.card := by
 have f : pts (sites 5) = board 5 := grid (by decide)
 have nd : ((sites 5).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP05
namespace WagonLP06
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 6 4 := ⟨(.leaf 2 1 0x12c82d), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 6 S) : 5 ≤ S.card := by
 have f : pts (sites 6) = board 6 := grid (by decide)
 have nd : ((sites 6).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP06
namespace WagonLP07
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 7 5 := ⟨(.leaf 1 1 0x8240049), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 7 S) : 6 ≤ S.card := by
 have f : pts (sites 7) = board 7 := grid (by decide)
 have nd : ((sites 7).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP07
namespace WagonLP08
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 8 6 := ⟨(.leaf 4 2 0x822414461480008962), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 8 S) : 7 ≤ S.card := by
 have f : pts (sites 8) = board 8 := grid (by decide)
 have nd : ((sites 8).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP08
namespace WagonLP09
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 9 8 := ⟨(.leaf 7 3 0x40104c964005848344205004020329968b), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 9 S) : 9 ≤ S.card := by
 have f : pts (sites 9) = board 9 := grid (by decide)
 have nd : ((sites 9).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP09
namespace WagonLP10
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 10 9 := ⟨(.leaf 1 1 0x40818040110211), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 10 S) : 10 ≤ S.card := by
 have f : pts (sites 10) = board 10 := grid (by decide)
 have nd : ((sites 10).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP10
namespace WagonLP11
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 11 12 := ⟨(.forkAt 114 (.forkAt 92 (.forkAt 71 (.leaf 8 3 0x280c364b2003036230000411530cb2430590800081812e16c5) (.leaf 3 2 0x840554050051914001100101004245543)) (.leaf 2 2 0x411410011440014400410100004114502)) (.leaf 2 2 0x800144050040004411411040000114451)), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 11 S) : 13 ≤ S.card := by
 have f : pts (sites 11) = board 11 := grid (by decide)
 have nd : ((sites 11).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP11
namespace WagonLP12
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 12 14 := ⟨(.forkAt 75 (.leaf 20 4 0xe00606d10d00001706606760806700000010c1590850c520511602600700400000e1562862c60e) (.leaf 14 4 0x910404523530002513316502511440000103005707407000200200200000500500c02c0270720c)), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 12 S) : 15 ≤ S.card := by
 have f : pts (sites 12) = board 12 := grid (by decide)
 have nd : ((sites 12).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP12
namespace WagonLP13
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 13 16 := ⟨(.forkAt 161 (.forkAt 29 (.forkAt 119 (.forkAt 50 (.leaf 6 3 0x1004124100028120880805080104004800a82804822010100000006008050682a0406) (.leaf 10 4 0x8002022602000068020200004202602200172200200006004008101200240010812020000000006026040081109)) (.leaf 501 9 0x604000039800e69a002b5a8ad1d000000039800e62626b515a26004340073300015a002680000002680000130026800d40021c00006a1813413399340120601cd5a00098e8004d000009a00000000000003500000438010f340030027206004da800901340120)) (.forkAt 48 (.leaf 9 4 0x6003033213100025033043003003501001020002233044040200003410012030200000400404005041400023009) (.leaf 60 6 0x2a00048049238a48a00000e7c049005b4800000800e100928e6c07800006030c00006c06c00c001e01e6c60001986c000078000001b00000000002101b6c600000001e01e))) (.forkAt 155 (.forkAt 93 (.leaf 20 4 0xc0080880484000008080c00400050080830c484003003800081550580080441075004000040300c0880c447550f) (.leaf 4 2 0x20880a002220008220a4000410224182082000021128a2)) (.leaf 10 3 0x140a2d028000140a00a280000000a430c8a0009004802452020082010406120860906))), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 13 S) : 17 ≤ S.card := by
 have f : pts (sites 13) = board 13 := grid (by decide)
 have nd : ((sites 13).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP13
namespace WagonLP14
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 14 18 := ⟨(.leaf 8 3 0x50186c96400606c44020120804140a08842000000586840986c86120c16010000010286cc4a16c5), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 14 S) : 19 ≤ S.card := by
 have f : pts (sites 14) = board 14 := grid (by decide)
 have nd : ((sites 14).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP14
namespace WagonLP15
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 15 20 := ⟨(.leaf 5 3 0x60905128800a0484806022080414090484812492110002000502c12190890412410480400000080c9452291444), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 15 S) : 21 ≤ S.card := by
 have f : pts (sites 15) = board 15 := grid (by decide)
 have nd : ((sites 15).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP15
namespace WagonLP16
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 16 23 := ⟨(.forkAt 119 (.forkAt 161 (.leaf 501 9 0xa400000ac002b15832352b0d4000000064dc012a954028aa7000024e00800323e000f200002a800ad6d008c2dd002b0066756a48003b000f45c340009818880012e16632498506ad004555c2c3180000002e0284a0000109240017b70585a4198820844e8013a5a2d000b400491680099149d000774e80000ae0000000000e8000029001080000cd000b45a48c24b492759496c774ea740157) (.leaf 101 7 0x760002900a549200a4000000093b00a4f0b3c00000002c017520149200640305248000521410236000000000c822800bbb00a4000360169b00c8000002591700000000039480522470000c8297480122924009091214b920a8000e4800000005c7000a00005003800076014a92448da9366d68e4890040)) (.leaf 61 6 0x84001b01b3c01cf4803003170cc3c084700328000b7805c83100101400010cc3066d901930e18000019914000940a51601c00500000500800208478064001e01408560069e00078564015901a00468000000000000000000400078079e01915e64578469a022)), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 16 S) : 24 ≤ S.card := by
 have f : pts (sites 16) = board 16 := grid (by decide)
 have nd : ((sites 16).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP16
namespace WagonLP17
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 17 26 := ⟨(.forkAt 32 (.forkAt 57 (.leaf 1001 10 0x224048784e8004e9c41e0727107200000000786c8004e92f02da14188a00174000944bca5000a502c001e00020df9110c96782672ced0f1fa374290009804c281a8120c0963a400294d60013906873368004a5672ec986ac29415560edcb23891660dd00045000000ac0000000020000208e690002915b001e9298a46cc0062129001ba290c3001a4000a4228003aca600130000704c000000dd000450001d03c000008a000002380022b44000a4690c34f5a43ae48298fa6f8706e9300022e) (.leaf 201 8 0x7a12003c003c4e241a4e1a0000002460013b3b01543c12015100133b1a0019010024002659192d5d0052300068080e000c180021000b2f5900401a003c0024270027670008580b3a390b5121185b00000000040e000e00000e000f6100615f054f21185f004839005f61060000030f330023210039002139000000000030001700002500000f00006700610000582f116d213948215f39008f)) (.leaf 501 9 0x160000191a0046a50ec5e4a1780000001d9fa054423400eb4403000da0280506630015c0000400010ab32b14186004a9ac00ec1f89c222333838cc0e0020db400398c82a84001c8f00042b68003f688d4d47c07220e800760fc000000024660c38000000e0020db4006d368009b2f001ba116c1dc00856d000003f000fcfe3c000005c58001d4ee00000fc00004d80000da000003e00418001d1a00369b4008d00000004a215b475429dc016f)), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 17 S) : 27 ≤ S.card := by
 have f : pts (sites 17) = board 17 := grid (by decide)
 have nd : ((sites 17).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP17
namespace WagonLP18
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 18 29 := ⟨(.forkAt 100 (.forkAt 24 (.forkAt 111 (.forkAt 155 (.forkAt 163 (.leaf 501 9 0x5a40006428010a803a9bd007a0002c00807d000f47a003d10000003d000063d1e8007a058010000403e800802f070b2003aa150000000c886d3161e800002989ca6a1000c8161640002ded30029c649c002700ca70300000ce00000bc850022d160056001017427000a63800058641100045160000001b20042a58ea4e6100138ac002b00000fa21490004294c2248298013800002f4000000000004e0000000001c08422000022c000000002de0042b6490d35e991389c45af558005652001f4) (.leaf 30 5 0x4c00581680210b00c03488c32b900120051b4091a0204080000140698c933c6618c0331c0030100102ab0000030582200ad0180088064280192000b0106008980001a0681a2209e502805cb40069007300e001c0000004000003000003000002206b40d690eb61d600781e)) (.forkAt 207 (.leaf 1001 10 0x280000d22540025568474ce5a0ce000000011d6cc0025495001633389a001eb348005a0ce000ce000000004b349d71d8654bc004ad6300163338001a4a837c4b43c00011ae0ed094240218c8500000000d2001d7000ce278cc28c536d8a041c00001d7000001ac3b4ec032d08b0016f00000000000edd7000004000000c031112e000008440075c005b0005c838106620010400044e91d70000075c3b1ac9f27c064103b0017200000000000000000000000003302d000000013700000000008440075e11001d75b0a64293f5c9374fc00003e8003e8) (.leaf 1001 10 0x2e30000041400415052e5264152600000000b92e505000572b97d41400415882b8004162b00021000570000b570000009838c005717d0007c00000001264980b2b8570c5df8f80000021000ae0000000105000002d4f57bcb206cd36b90234c00000f5000000880e3f09e000650010e0000016800524d300013580001946f0c5d5001e18f800540006a88f370000c67f00065000317555000000540dc000c1128d3000650017d000000005a0005a0000004c003a44500000001a200000000008f8005423e001aa540dc34cc981d1832400003e8003e8))) (.forkAt 177 (.forkAt 268 (.leaf 1001 10 0x25a000006380063a37090008dc0000000000246940c6098e0018e5e018274302a4006c4b20000957982000002a4f232cd10c8000c18e000705dc01298d7298002a439336025f800030c10015b4343b1c0002a4f3000e6638100f89b0014d00000cfd77000912600053059138007bc0000000040003b04b00067084fc03451134a900000984005d4125d5290849f3c94e000b2900000017500c005d4ec0005e464000014a00000001a80000000010000000000049c000005e000f600000000009cc005d66100d845dcec1794a90000529a800240003e8) (.leaf 1001 10 0x2bf268002380023872409300a1302d800405024088e00000239302d87200000000174494c1c8be00000144b137d7400044808e4408df001464a0001c8000000034c33001c34583728c7f2c052378242b00037d74000d152c58289660013500024b995e00057000520886512c0079000000001b0002fd08070f505cf71183e000df00000874005786c50c3b3548928580000e8888000015e00000578bf0706836c000014300000001c6000000006c000000000051c0000084000df0000000000a280057a1d001cb50cdb211438880050dc600222003e8)) (.leaf 501 9 0x5a8000742001088a3e9a5146900000007d800010884003b50807003b40007421a4006900000fa003ebd000974f001140002bbd2e0000154004b5100108002e034b80034934604d3e80000f40025d0059480d000582780000a4000004e0011001683826002b2001f000b8b500228005b0019000000000200005a8b51c0013b183e2a680451400002d400005a92c707d002280077071ecee7800000003e00000000000000006a0004c0000000027e005ac0000f43ea11e87745228d0ef00414ef7d))) (.forkAt 92 (.forkAt 98 (.forkAt 155 (.forkAt 50 (.leaf 1000001 20 0xb1ad809d4c0000038a1b0000038a1b4276835f814313c427684313c00000000000000035f81697af051ed3382e32628063f37576442768000000ef3a7a2c304ea60b299374ce42aae0587b2e9880000000347310db000003c374685a9000003ae273c3740000043cb52f1b9154d06b52d491e90000008b464035b0e3c11d49e32b120831500000182b125e411cc6d1d2fb24751016f04ac20075f921b135327c0000070a61671ff000004a59242aae257b3000001c5df13f832910d182b1000006b52d671ff000000000000000000006619d0000071ac4000002a16f0000000000849e5000000000025e41671ff0000025e4100000000001b57d0000088d130432e000000432e8d04100000671ff00000671ff00000671ff00000671ff0000025e4100000671ff0000000000671ff0000000000671ff25e4100000671ff0000025e414bc8300000456ec479550000000000eff1200000000000000000000000000000000000000000000000000000001b57d00000000000432e00000000008d04100000671ff8d04100000671ff671ff25e41671ff671ff1b57d71ac44bc8300000a85bd000000000000000) (.leaf 501 9 0x5b426003a000e886471ace66b00004268f7d020d6730037d0c000dbc80000431bc084d048011e0047b3800ae49000d60f20a796c000297c009b289683c6937800d651001a46a001a801a0cc00191a0053017000df3480178b9001540000371747c4618800013834000346403aa8361530000000000001a6005c9a1224e28001943145ce178005e2e400005c868505d1a9d81c000000000009c00000680000000004e80000000000000000000276005cb4c0121489090800b80000000fa0000000)) (.leaf 1000001 20 0xbe28e000000000035fb20000035fb235fb25232b35fb235fb235fb20000000000000005232b882dd0000035fb235fb2000006bf6335fb20000000000882dd000000000035fb235fb20000035fb2000000000034c101d71b34c106bf6303ae34e84835fb2000003735337353000006abc24e848000000000035fb203ae31d71b3386f000000000054a6e2608313a12225a0225a013a12536cd14db31fe5d0000034c10000005d3d600000499c4486221d71b13a12174f50274234c106abc2000000000070de80000013a12000000000044b3f000005e777126711fe5d0000000000000000eb8e00000126714e84800000499c400000260832c2a900000126713d578a32b613a12748cb000006225a1d71b4862213a123fcbb000003112d0000083458013a10000000000000006225a0eb8e000006225a1267119c38571b0000005d3d613a12000005d3d6126710000000000e082e0eb8e000000eb8e000000000000000000000000000000000000000000000000000000013a1200000000007f97503ae36225a748cb0eb8e70de8571b02c2a970de8260835d3d670de82608300000ce1bd000000000000000)) (.forkAt 58 (.leaf 201 8 0x8b00003d003d3d26273d270000002650132a3d00642713004d00003d3d002a00132600266003233d00423e005f1904003a03000f0500434b00481c0e4035001c05216400191c0007281d4743005f190000002f4b0007000500004833004b6400004600441425051b057d00001900000037002323285a0000001900641900004b002b00212500447f33003300330000001b00003700000500007d19007d19007d4b006121462b217d000000) (.leaf 501 9 0x5ac00004480112892d221128800000005a4416c5e8900444b4002da1c000044c48005c168b8b4002d220002c2e001727621338b20116b8c00290a854008a24b24365a01228e600228013876001b412001516cbcb5448019d3600001346f71000280009804008a00090487600000f0005504124074982534003b30000000026448004a8018e00002698000002f8000055050f0095a9e00000f5800000000000ec0000000000014800000900002b4004d0000016552f918aa5f2310200b98000000))) (.forkAt 163 (.forkAt 97 (.leaf 501 9 0x53c0000528014aa52f9294a4a00000005f820014aa5003c14a00002a4000052928004a00000be002fbb82ea4461d4ee1e399f54c0000018007c0321c00013080094bf001c428413e002ecd4002908e9e102343c770080000bf000017e23010dcbe1e419f4007e30800c228000ad60000017c00007c9f5a80039ab400bf1aa2848f4000000000001cc98003998400d4158d438610000000618b000006100000000000000000041800007d00003020039b5098d45f985290030a50fa618b0000000) (.leaf 16 4 0xa0060641345020370440930060034240240470322205350041514022226023120b7051300410107001247008400002250050300b5807060003500000710721003050000b0000007500060050081781603085050b000)) (.leaf 1001 10 0x2bb000004b4004b52d0c15d4b55d000000003028cba1ccd316a314b4002e85a0005a22a18000a30018e1e80034ca300000000a3390006dcd32cc7a2ce92040101248a000252cd650000024c007e0292bc00bc11d00000000002cc8a1140009400001f508c9000000860001b820a188e114000000008d653e08e094000008e00000c548e7cc006b400360250011d860b30000000000001ad120006b48e00165238000008e0000000045c54000000000000000b3000250008e860000948e000008ec006b5f3121655088e23aa6238252391d8600000000)))) (.forkAt 61 (.forkAt 158 (.forkAt 205 (.forkAt 95 (.leaf 10001 13 0x6b880a40005ee00017b8c2e3eb9cbd85c72f00000000007d79cb0075780bdc0004c2d85c0000373ba400001d6089d300006c10000074fae0003eb9e657fa0d941222dcefab350004ca04780005ab0001d360001da0374000c11e9d8000bd08fd1551234000fce37d0000fae00006c8365456000420936944e19061700016208fd0002091a4e00047ea70430053087c057cd38d8e47ed45800000036080000005b70f307280001ee2448d380000000000000001328215a9c5382d380004400cfe0008d6784c0008fd00000011fa0002a68ec13c4286244a46400070e58423f400000000000012ee174000000000000000007b800034e0000003c260000004e8d4e28fd515a3f64e8b9f47ec6b18ce70e8d62c20d49564) (.leaf 501 9 0x59c0000468011a9a3399d34670000000677a0011a8d003d11a0d00368000d4019c006700000e60039a01000d400cce680004006600400019a002d0000080a080080a7398001a9a199006600200001a0d001354e1a668016600001cde80019b344c0d4d000010d59d040000400cd00000019c0033000cc000000000004d2000000000030100004050400000000166005980000b30020000c04000000b300000000000000008d00000003300003e8000050400b346acd1ab35980166c0402000174)) (.leaf 501 9 0x4a000006600198cc2e001980000000005c9400198a6132987800000004c006624000902e000560b3c2413000004207c7a00298003c000000008000c400d794001200000240010223800f00000001a8903d000b41b2f80116901e2400000001686c47810c4c49048260000048001205a000000000238c478000000000d400000f4a3042e4ae00714a0009000001200048000fa521f27800444f240000000001200000000000000000003100002503c00351209022241a890482559e44712788912)) (.forkAt 53 (.leaf 1001 10 0x2d20000045800458de5346f378a7000380018598c003786f1bd1629c00001851bc00378de000de29c00458007d0de6140029c3800000000001bc0029c3853516379f4001f4a6c001bd160006f00000000007d06f1bc006140029c6f00000000000006f0006f378000026300000001f4001f437a2c000004586f1bc00459f400000000000000000000001851bc00000de000007d0007d30a000de000001bc00459f400000001f4000007d0de0000061400614001bc0037800458000000000000c280000185000de4586f7d116001f4378007d1f4001f4) (.leaf 501 9 0x4dc00005e8017ab43d0017a0004800007a649b89ea20da88dc1e062001e005ea7c002534000d6004a90d4a0024a48001b0d8b8dc00371d0301861a3cd6aba1800623d3a000dc000001956000900000313120000000000130000027e2443370014a00002ac00b158d0c0000000000000002ad3e0000260000000000009f52ac53e0600001560055d0c0000000016200000013e064f83000065580000b100000000000000000c0027c009800003e8000050c00b1492c40000a18014a0655aac0149))) (.forkAt 202 (.forkAt 95 (.forkAt 205 (.leaf 10001 13 0x702000000058400016111ac1a71c3a35870e000000000034e63387b923267f244b639b643fa244c4003dc0008d623f400028600000002be0003ebae7c0009e269c072a1f0c2e00030464e80001d827043cc5300c81be800132847e8000a9aa712db860144efce06e8000faea2b0ba00008560004e093680003b459a80017b88fd4bba3f665000047ea10491a0003be9f5c0a530b538800000000036080000002aa74da2dc03a0000001f5e7460000000000000d27515a3f40008240003ba57b800061700011fa00000000010480d92f42d581b26c10372f0000072f5ee00000008fd00054580000d900000017fa00000000740007d70000148000000a8b00011fa8fd00074ec4787993a630ba72c72f6172f70001ae2) (.leaf 501 9 0x5d000004000100b319a35668d000000033598010080004351a0000000660059acc00b360000000019acc00000020100cd20200008d00000000d0d0cc0100598016600000994e9a00000e68d000008080669341a5a4000100b3002cc9a33198000000399cc1af4068000000400000073668cc00000019c01340000000f40d2cc0080003691a004d0009a6700000ce0019a001a6700234006746800000006b34004d0000100000680000670000000009a001666706cd0808033a35e8674d2340167)) (.leaf 501 9 0x43890004f0013cdd18901cc40040000031678013c5723a5d28011fae400624224000520400062003c240007d51802045f0035cfa57001e800470d91c00a64800120002d0d8b50218800f0d40000000902200000003d02d989000241a8000024120081f0ac00a64800000004800120000042000261317000d40000000006a00000002e0014c006600120000000120004800000900033000006600000541e260000000001300000000005c0000000006a00120901e4a07890480f25000663300128)) (.forkAt 207 (.leaf 1002 10 0x22c000006f0006f22c000008b0000000000000458006f1bc001bc6f1160006f000001bc0000000000006f0006f11637838459bc00000001bc7d0006f00037800000001bc001bc6f4580000038000006f0006f1160000029c6f98c6f0e0de00000378de6146f5346f0006f0e1160014d0014d1bc0000000458000e03853438000380e185615160000000116458de0e0a729d8529c0037800378000000029c0029ca7000de000de000a737800000000030a000380e0006140000000001850000000000c280037800002d2000de378a798ca7378de0030a) (.leaf 501 9 0x52400005580156ab4c019560600000009852a7c18ab002c400004f800000035d0c18060027d562e55800009f032ac0000032ac0000001b8620000000d62ea180000b10029400004786d2a0000001aa00002acdcc30d80162b1002c4dc00370dc0018001ac18a20024800000010c62740c248000f0d9e800b1000000112000f4e8493420144005e8016200000013e00189b800250613c00005e8000092002940012000014a000f1b8127a00000000058801629f0050cdc434f9b992005a2f40137))))), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 18 S) : 30 ≤ S.card := by
 have f : pts (sites 18) = board 18 := grid (by decide)
 have nd : ((sites 18).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP18
namespace WagonLP19
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 19 32 := ⟨(.forkAt 161 (.forkAt 24 (.forkAt 54 (.forkAt 47 (.forkAt 71 (.forkAt 155 (.forkAt 230 (.leaf 60 6 0xa8001201248c31230000031e01248078d0005c000f44044000f00f7803540163c078d0000c720000001e0114405803de01e3400140c83c03c001e44044300c00f00000001e00d44348f3cf3de01e78a0000073000000000000005005140d200f3cf3c078001e50a01100c00f3c03cf01e01e00000a0030c03c000000000000002801450a6cf3cf3de3cf78079e03c) (.leaf 201 8 0x8507003d003d432f1943190000002f412a132c11452300312f0314186400052700430057003c003d002c020059000028222315421500180000330f0f22002d4200576c243826073c220002180059020000130e32004800400000185a003623252222510d17580057591613130f1f1e0000000c01180000004500332b04311334203734005602006f45280045003b092937062c25005800580000001600000000170001070000180000000083004545285b323b4432513d335800587000c8)) (.leaf 10001 14 0x64400000000e000000e00380048a1a18e001a180000000000122928a0000e002e1027c4828c7900000002c3c00009f07062034000203400009f09080000b84483c00029f4e120d98d1706347753444478000027605ec19311c827615e400018150880000e1223f00003860000302870c00013fa38483fe0000c100000cee18140001fc0000181400011e000011e03f2000051600006051c304fe344400000014860000c1030406862880aec33b870c18140003bec00000004780000202000000019a0000000000000000000000b04000000038480003040cee0000e1207c08301c1853353302712a8000009c59ff30408760000c100000c1012543e0482809e15b45330000efb0000aa0000020200004780000000080800009c4000054c000074c00035d0000000000000018fe0000c103848876422087626092a721d8aa04a9c7f52a800002a81c700002710)) (.leaf 1000001 20 0x99ae3029f40000057d690000057d695a75d28a44193365a75d1933600000000000000028a4478e7b079325043757d69000007109f3de8c0a326000004476e00000029f44018233213000002b8e100000079324062b000004062b73a930f70e3de8c72eec099d35e1a21fc1810e5c62c370f70e0000000000084da05d3a0c173189e30c61c13f4e2c2347109f0000061991352b4000005d5fa0484040ad43400f00000514884d7ee11a04006fe55121000005377d2cddb0000055f1d000002ec2747f5d23faf00000238b107ddc00000166ed0000011ead1a3870f4b92c23400000117af82aa3000004d7ee637de0fbb77109f1933644e6c563c60c8710000000000000009ab340db160000000000000000803000000010510d8c12056a000002c234800af47f5d000000000063c870000063c872c9320e9126a569000005b5590bcc90977f3b6ed0000000000117af000005970c63c871ee1c00000553750000046a6304a9528c9855a7300000831a10000000000000008938500000117af00000000000db16000000e9120e9120000015b460000000000061e40000000000000000000000000000005970c905b90000063c8763c871ee1c62e8b2d72e553755bc572d72e6aebb000006aebb89385000006aebb893850000089385)) (.forkAt 221 (.forkAt 158 (.leaf 1000001 20 0xade830000000000463bd00000463bd4dcd93d0902170a4f6e92311a0000000000000003d0908344d00000463bd463bd0000067ac7454680791d0000067ac7000000932d463bd2406f000002406f00000000003d090000003d09070df319f76454685be360c8d542e141d3960000070df319f76000000000014fbe0d6a11c7522dfdf2902700000463bd694d7000004f56130944000004cd85000002093e14069000007db624f5612189300000504b50aec54965434074083d85718e1c2b9000000b4e719f760000019f7619021000001ef2e0000021a1b1e90c1de514ef3f000006b1f88ad69000004f5614e60c227e7377a54965454519235b3135ae6b1f8000002ec234ef3f19f7600000000000000000f5531d320000000000117050d07f08d0b000000b4e700000000004f561000004f5615577e00000507c616e671d51e27ab03653f5fd11000006b1f84ef3f00000a53014f5613b809000004f561000004d3a70cbe630ddd6762d0000017dbc2062d000002ec23000000000000000021ba0000017dbc0000000000021ba0000001ea90000016e670000025c07000000000000000000000000000000a2b25000004f5615171b3b8096731c3d9c34d3a76762d3d9c3383e96762d2ec23383e98d234000000000000000f4240) (.leaf 502 9 0x238000036000d86c08844d8110000000113e402d86c001f42100004840000089b4006c00002d800361b0210035c02d811001f4070008400440008400001145400d3480a160006d36002fa2881400480012050220000000d8448011249002b000b300000002200b4492426d0016e490d37800006c089b049038000a000d0b800000f934440000089a40044b4800da0e02dbc0055ab400d8003e92248002440439560018449020b4004d000000000001240a0013834000000000d60000000000000488849166921b4ac18c2d70318593401a70000001f4)) (.leaf 501 9 0x28000002d000b45a0e4a6b42980000001caf45e85291894a58000bcb262000f1bc0040000664e0044d3c1f0f1d488740015c0058000e89e4e23145140000368488044800b0002f98c0000448183061001d9241411a14e6fc45800a072002500080001d8000042b3824784e078e07a34990c67300000e6790004400002c0001a002200000fc000015a004533c00e2038f18e0f6d0010a730060514440022800443781daa00002540000000000000001e4000011800a21400000ec00000000000005a8008a56912068a22354ec957480001f40000001f4))) (.forkAt 49 (.forkAt 293 (.leaf 501 9 0x2c60000244009148a6870911c00000004d4ac0091488019238000015400001ce34004889c00b8002e1460008a3c066808801923800098745f2f984c4002fac064c24a800d4002c9a800cc65040123d00170e0003697c00c9348005e50042f800be0019000002fa38664e7d8b0ea5d3119000c3321a0c851199240000000000400001a0006400001c4003318800995c999985f6480000000064132270014124661d8000000001900190001900000001440049000000000001a000000000000000056c00997109d4200a980001283200320640064001f4) (.leaf 101 7 0x1f8000940252600ca5580000000012804a01d80004c384004c0004a01113005d517481000f00a098e0000017322098026b00152848f00440023b48187230c10080324c0131c000040048c29005c0002e98620560d1012e2c02216c058d0800684120000000800080001700441811a308559744007820165304005cb9b1200000002404b0024004003400e00000000088000000000000d82265c1120080000391202d89016c064)) (.leaf 1001 10 0x9e000001700017060c981758317400000002620500d6e568166dc4a0001638429000a26640060400001500018f6ac5a0ad700018e188066c44a0001f13c7e1b03c104000fdc30c14a588004d00043db1001f852862000cf000863f0002ac00000e11e8001286e00132001320007d43c0043d7a2a8cf8006246118219181dd3b1ac7d5e84915825000000000000000288000fc760000073c00400f4001863a0d05e82e000bd3417a0026e5587a00131278d02a800001700ba1c000000000000049000490002500000000000000000000000005e800002490015673c7a5e8009b8000024a0019e000000026e003e8))) (.forkAt 222 (.forkAt 68 (.forkAt 167 (.forkAt 224 (.forkAt 155 (.leaf 1001 10 0x8bc0025d2200122598971a9c5320000000025db90012248800634ec0b816634002892242c0a3d400000970009779c0031110001c520c6a714dc068004540a4280027c004890b0010b3a40c2906c3857b088df80400370a90a8be3b8002044a001c53700000045001620012c000c22f81a4aa01034fe5ccac308dc3a0e60e16508000a0c5e00000000860f00000012290002a80000000624005f0f10010724d7c1bcf538c006e165001655f0850017c0016a088753d8003a882080002a8738400d0005e000000340013400000a40004c00000594000025f0017c62485768975a99925db8288ea840735940000000) (.leaf 501 9 0x2323d00278009e6d8f47adb1e80000001eb70009e3e089725f000f53a001f27572003e000003d0017db8002fa78011a1e001f05f00000f4001e000c0004ea7000b93086d0a196ba00005f7c0007e45001e4422101000f0002f8004056002e800851d8fd76000046078404f170867e3c9e4768200000000e0000000440e8000000040f000b79e8019a0048b48006c44204f2823d1e40000002dd2287002440072168d87a3c1d8018a00000027a000003800000f854004c001140001000016e000058c009166a1d3eaf392f8f072629e16e009e8000000)) (.leaf 501 9 0x232000036c00db6d8007edb1f8000000002c454b16d802327e000a82a00000018c003900054db0036d62001f8fdb6000002a207b000fc002a0000000000032000897688120000044000e4588004e18000b4e84a3c80000a53d800a83f0028c00790e000d60035c106a3f7d89d1c97139e444d13c801c81e00000000000014004427870000015801a4004eae800d234189143639888d6e4003093a68002740068298011a001695506001100264000007800001a800004a0018800380000184000055c009d691a1749d343c05a8d6b801c800880000000)) (.leaf 1001 10 0x9400500193001937946b015e501400000001adfe0019364c006605f1480030400148db4e4004e4000012300102644bf019542656a140467145f000590f45c0d02722c0036df8000e0670004b8005215800148000860acd6000864600025c001b558000004fc410a8c70acf2000b136c0036c000014b1acb14bd182bd041a15d1b4006d497668f200000000000000011029000003ac006dc00000104bd9c1ad363ad06424ac5214800148668000014b1aca10409a304002a8162b0001b400a801c000970004f00000254000008c000c70003f52000002310019a6dc00788aa5714d2a9f1304aa6d4815cc0000000)) (.forkAt 32 (.forkAt 95 (.leaf 1000001 20 0xa4cdf00000000004f561000004f5614f5613b80919f764f56119f760000000000000003b8098ad69000004f5614f56100000694d719f7600000000005577e00000000003d9c34f561000004f56100000000004d3a7000004d3a7694d72189319f764e60c00f55507c60cbe601ea96762d19f76000000000019021227e731d3216e6730ddd000003d9c370df3000004f561504b500000377a5000001d51e6762d16e67383e92406f19f7600000309440aec51ef2e496540000027ab000000000006762d43a58000004546814fbe00000496540000054519117053653f17dbc25c072ec238344d0932d2406f5be360d6a14cd853407421a1b235b30d07f5fd112062d00000383e92170a0000000000000000c8d51c75200000083d81e90c135ae08d0b000000000012e047a4314f6e900000463bd67ac70000042e142dfdf2093e5718e1de516b1f8000006b1f82ec230000000000463bd3d09000000463bd000003d0901d396290271406923bd5476220000012e04476220000000000000000932d000002170a00000000000932d0000000000000000000000000000002ec230000000000000000000000000a4b5700000463bd4f6e93d09067ac7463bd3d09070df3463bd7624512e046b1f84762200000acc1e000000000000000) (.leaf 501 9 0x2c6000024400916912092d2248000000243440e8948801b48924801a40213ab0a2002101400390688e2a0544b6800da5603616070000092000d07000005c36000d3240016e2e05b0800316d0844290002b092006f124010b10800000014120001a00000086b26be400d86b911602859b783eab168000022008040001000004400001355a000069db0006c10802d801be0000000000444d00001b0220036000d811001b00000001b0000000000000008800000000000000080044fa0000000000047000d86c089f4226c3e844fa6c0040022e90000000)) (.leaf 501 9 0x28e0011a28008a56910f2ad3c800000022338008a45002068b090459e0011a2912003c000004400111b4062827000e237945aa5812060e41e2c01c0e143b278008030800e0001e35400956f07c748900250f40d6380000e92c0003c4f001d800690003c0076002f400803a938b0924019088da4a8000053178bc0044230002800318000000007d168004296466742897c4676398010a0000001683900148c44e00228c68500001f8730000000000014c006200000ae00001cc00000000000000050000b45a0e54a3c8980000007e214e600c08000000))) (.forkAt 112 (.forkAt 167 (.leaf 501 9 0x224590022400897109cc2e2308000000139f466560c9c0f4692192496ca000459400270004e2f005a5800017bac008925800003819024a03d082e400000028c00c21e820c8002b000018c8d0004c95002f8da0266000d0001c000223a0017000620017c0000004ac00914797cd4705f19000c9320032038000004e032f8000000001a0000000191220048aa8006830964da6461800019000001229a0024400b808988d45f00190c800000032000000e0000000000000000000006800000c8000058c009148a6992735c324becc6497cc800c80000000) (.leaf 101 7 0x1b0408980265c106ae1a0000008982222e3920e18003170001200403411b010160600ac21a120000e0038203126000000a80154601100420005b005c0140c48080560000900012002410c17005c0000000025085cf01522c0221202da84a5c000320000000800000024b80000910f1088c9744007cb00012800094213004c013002c402003a684005400000014000800030000048000ec0255201d932e4c9bb265c58c9a00000)) (.leaf 1001 10 0xa4800001560015673c7a125cf12400000001e97a159004c4255e87a2a8253d09e000005280033c00000d00026e70c6212a00001862a8000004a0c0001b862000e800000001ab0014a33c0046000340000024a6645a07d6200132460005e97000000128000ac4f00086000860002e0b80067a05001815c07e4d0fc4c91828800870000005d00c16000001b000000001dc002f4000000060c005b8e10018e0f10f2ac7d4ec3f34000000005c0980015a0a550188416c40043c6b1d97a0017a9b8130005d000160000001800000000007d0000000000002650017060c986dca263db10fdf83850f5e8009b80000000)))) (.forkAt 271 (.forkAt 290 (.forkAt 164 (.leaf 501 9 0x230000037000dc6e03c5adc16800000007bac00dc6e00212dc000007a00003705a0016a8d360f0003cd2826c130006a6f86956bb0001000000000080002d340004a261aa7a4c0f25400ef348003eef00000004c3483c0ea45200138002700000003e80096002d398004a778016e000030800b552001ec5a0783c0000000e1f4220000056000014948004aaac01050002c2c0088014d6ad002b54851002541e345580142164b068607d001255a0000168000f000001e0000078000018000a4000054000a452145dea132354deb03cab59c4956ab40147) (.leaf 30 5 0x2400300c600cc300000300c6024c000c0018c0300c6019806300c3198000000000003308e111c44180c7000050004408861000000000100c04380e002800400c3020800002000400000001500420c802104509490250602006418c23200911560020000004000000000600580841a083210e421c74ac13)) (.leaf 1001 10 0xbd851000a2000a2144d95ec005eca2000f2364d928800000a25ecf20000000000000f2874005ec00000d90017b364003c97b0020f288005b4f2000000000017c0017c00400cd53ccd1cce749c5309d1c0017b364000305a59800001e702c3f048e453800398322a000000001cc004e000535bf000db704005300000183001f21b4006dcdb000000d000000a87cc70000000003c0f0a85380053918001f300000008007d800535120014d538720011a0d0745300052838520690f112000a553400000db00034000000d00000009000000f0002a0000029a0014e538727d5173718b3797e3854d6e8a55354d0029b)) (.forkAt 266 (.leaf 10001 13 0x35600000003180000c60630393c000c600000000000000727eac0000c6063000018c000000000018c0000000318000000000007bc000e4f000393ed320000006304000a7163007bd4e200000023cc0001ef000000000000063041dc0007841b680018c0e4f0f7a24000103e41d855c42c0009960000000a711e80784000a7168380015e200036e80000000004480f78d5e1ef4c7c7380005869960001a0e0000003180000e4153880022426e10ad856c000000000189a7c86c500000007a00000002659a0e0005d6340c0013e4000000000e0009f584512f4c590003165a0e6220002eb02b64cf633827d8c000062c87f459498f10c8ab9ce60000001b8400015b00000002ae000000133c0000001650000efa0000006824000d07683988a51acff3c244bcf16e563c9316664a4c762cb9cc00189d) (.forkAt 397 (.leaf 201 8 0xc800000000646400640000000000006400640000c80000006400000000000000000000004a000064006400004a350044000000004400354a0005200064002005004a3515201a440000441a20153535001500250000002500150035540b2a54004400004400542a0b54250b0005000b1564150b0005000b2544003a440064000000006400443a0044441a003f051544004f004415053f001a44000025000500000b00000b00000500250000840044441a6444205915592044641a44440084) (.leaf 201 8 0x640000006400640000000000c800006400640000006400000000000000000000003a000064006400004a202544000000004400354a0005200064002005004a3515201a440000441a20153535001500250000002500150035540b2a54004400004400542a0b54250b0005000b1564150b0005000b2544003a440064000000006400443a0044441a003f051544004f004415053f001a44000025000500000b00000b00000500250000840044441a6444205915592044641a44440084))))), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 19 S) : 33 ≤ S.card := by
 have f : pts (sites 19) = board 19 := grid (by decide)
 have nd : ((sites 19).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP19
namespace WagonLP20
open ShortDual WagonGeom WagonSmall Finset
private def data : Checked 20 35 := ⟨(.forkAt 63 (.forkAt 24 (.forkAt 99 (.forkAt 315 (.forkAt 139 (.leaf 1001 10 0x88c002612d0012d8088b086020b40003400261b80012148400538e9388005d0262f1474c4001940d000720009873c00221e8069b62e82279ce9000423441b020e40008d2e931000ef0ec0f3880023098000ba73c003819d0017856c326b88a315af3a40002420088230000008439068162913100128314267006a21d9e0013c28000601cf0004f690092a8a81acee2d0006e4233acd913c9a00000000a7000003d49903c3000081000a443c004c5cf0558043ce03fc011b1f00015b1b4009adca3000013c850009e2f0273ac023806d0019f0006d0004f0004f000004c4000003b000bd03c00000810000000000b64c0002d91c49e6548573cfc38d4d3b59f56c6d0037b003e8) (.leaf 1001 10 0xb38000011a0011a724c1111c91100000000305db0011a3743d4851a2bc004e016358f354c00110a3000aa000fe5f000221c90014d1dc007dd100288827c110017a0007d1dd021447a0005f440002a8d00b8d0614004098a17cf406c001b8772c1c358400038840006e2752c620000000029102000f3328003a0a2000000ed3f2c41f58585000926280e2755300000000e53600044c591e0cf00000000a317c0f000001d83b000fc0011b0000046d6c001ad2385970c942517a001d9000009d37000000248cf0010a28c2d3f00033c5900113000590000000078000001880000000000432c400000a30011b00000fa000002de0010a6b4cf5b1ad33d293f1137645900274003e8)) (.leaf 501 9 0x1f67a001fc007f7c800f8f93e000000000000fe002b8a1a60000354907f001e800002b8000000002a1cc753d13862fb3d001a6680f800c0440013800003d21c0011368706c0018aa000a04c1b4d0ce002499a195a0cc00db34000004000030700e0d8008e003d3384a613f001b6430024c00ac1780140980006daa001c24800d7308a5521d47134804e000004a4306000520000054285c00000d000672f800b64394d4a3f29be000a811853271c180001c5b00138d20049800d22a002e4002a000000040000012c000000000500a80000690008c0000c616c1d4c2d9396c5b71aa0d29349ae5502a0069c01f4)) (.forkAt 315 (.leaf 501 9 0x24a390025800966b9386ad71c800080029390009249001969222001960022249c8001c810005200148fa00003b000d33c80220920024878300095400193cb9000520480136002914800523000056a1152e8dc057b104c6c6580010a51290000e250a000103024b581c51000010c204030000a1128016a6000038c46b3027404660a9a978084c9743aa20000190000014000370c8000041001241c006b1b89c00000020a00382d400ef070029bc900038006207000007017864cc50002d8005000074000e200019000071400037000000000000e40057eb8000197000753e706b140feef282d9de505b2d8019d) (.leaf 502 9 0x26241002080082618015ec35780000000000104003187e26000030c98590398c0000318045000001e144ad528a460f52c96580a5000002c7c00134000a2cab40000460200a002c9e000732d1209e8005af95a0b65934b2cf52800ac8703840c2180000016002cbd400571486166000030c00d02a801985a0000cd0172134000b83080186003d15406a200001e400000bc001800000125900164b4007a851060000001ea003c41000cf1e8028d9700000006801800006138000c2180021400181e800000316001e400000941425000004c62001640000fa000015a3580d286b7a9c0c2f53d2159e182acb8319f))) (.forkAt 419 (.forkAt 48 (.leaf 10001 14 0x87bc000148400000014e55aa05210000d0a171c2bf000000014847e200002c1357c7863428c08357c5c739a80000000d5f171c00000002bf00003c00584b4646803a11104cea0cd4ef122000ca31005ff18241be2ac054100008aa042c3d52bac968000040910d80001bfc00017ac82e0838a0340107a517c9118052ca9f40c414b37e0412000101517c800d000045908900000fd800006c43f11b6400033e501503e4870262800038c46760754cb715d03160ca4000280d011000035342f40001394b6004f8b3d18883863430ceb0001015113029e000000004146de00000e6179c00000000100d100000038ceb11b4000405510a01e0df731442b7424833628b932b00009c5280c000280de580000000008455804e433400006910cd00001a083260038ff70d10000408844c000044c00000003b700000000a0300009830000010288000000009a800000008a8c00000862a3000046d34d86914d203341a453c80cd100526a034468940000000000) (.leaf 10001 14 0x9c400000000000000195f657c2a62c2c000219000000000000a9854c00002a635e09703608b0b35e094236080000000d782508000000002f00002a60000c174b100001530adc15091771d4404334fcabd0134571354c42404a0538189c00035e094200003d10000000114c17f01085ef0000c593b6c4362af4eb30724f7d31d402b4f586e201b8cd12af4000000059a09b4000140801f12ec14200006961b88d78000094216680002d982f50c20cf4000065c3164000331cedb000059a4a6c0002028e3e09b49ca21c055437140000001367166852300000000000562000000009b40000a3814200000001b8800028e800035e0edb0000f132a440d54a205e427dcb851289367331c000000129b1284000066c9220000735000092209000002488000090000000000009c4059a000059a00000001e9800000007da000000021c800000000000000000000000073584a10001cd60c147353c4c9222d88ab2248933c0900000934000000000000000000)) (.forkAt 60 (.leaf 10001 14 0x1f2e000000000002c11485f2e148400000000000000d0a1e18d5f0b040001f88d5f000000039a85c7357cc082d181610f000000afc00000005c731000ca2200ef10cd4cea11043a14680aeb0f5410b22a80001504ab006f860917fca03083882e17ac0001bfc00010d8409000096840540001048df8052d0312a7c14b44605f21e9500433e40001b643f106c40000fd80000890459000000d17c8a0300003290c5857432dc1d519d8e31000098a21c00f940550150000ceb34303861888b3d04f8b60139400042f4353000101133ac00e0000344004000000005e703980001b7810500000000a7844c280c000280c9c5000132b28b833642482b73144df701e110a4054000000102200003443fdc00e0c9868200003341a440000cd0139156002100000008b10ceb00009a80000000288001000009830000a0300000003b70000000044c0000000672805b0001a250d109a840143344f206910cd13481a44d3611b40008a8c0000000000) (.leaf 10001 14 0x21c4000000000002a60a9a1c40a9800000000000000d8225c0d780a980001530d780000000360894235e0b0b305c0000a9800000bc000000094234fc0431d451771508adc15300004b10d78000062714e01281090d5315c404d2af4c5900005ef010817f114c00000003d10000942334406e1b893d600acc753df41c93accabd10d8edb1b88696000014212ec01f140800009b459a00000002af4cc70000c59197000033d03080bd4b66000059a250800035e13670000000371455421c09ca09b4e3e20280004a6c59a0000edb00006e20000000050828e000026d000000015880000000000148c59a331c000331d3671288b8527dc5e44a200d52a44f130000edb35e000010793a91a8000000002400000922000024024880001cd4000248819b0000abd4a6c00000000000000000000000013d434200007de00000001e98000000059a00000006924000331c000000186c31902404ddc9221cd4edb2488f131cd49225ae40000000000)))) (.forkAt 419 (.forkAt 24 (.forkAt 61 (.leaf 10001 14 0x6f043a2159c24600012b86f045670e88b4f0e880000000000159c7ad000024635f053b3bc8f2b1c6485c3bc80000000d7c2480000031000000005670000aa23b140001ba0efe00012b8262c0003bc86e821080002c2c55a000056700003f1262c920000092003100001eb4000159caa20000aa252c42560b252210000e3a2f3c2b33bb842800a12bb0b24420000065807a82b30a9c00004fc000158c000262cb760000920279000027e82d41360fd00000d5814fc0002b28d402e440002cfc27521e8d2a003ccdd113045d2ae400035f053f0b240000b2445708044fd000048e01a00c703cc563000098b000082a4ac045700012b00000e081a041604e040e515411a40000d690a7c000669c000350000035000000000b8a028467f17546561c9c29f0000d7c000029f0a7c00000002c900007200000000197411500000000000000000098b000082a000000000000005c20d4000012b035007203150c2a35f0d6930a8d7c35a429f0a7d9a70002471) (.leaf 10002 14 0x789000011d8476000141578904760000e850000000000000011d88ec00004763a144a63dbcaf92a104a63dbc0000000e85229c00010040000000476000091c4dc000013acefa000132b27440003dbc4eb183800028fc4eb000059e00004b527448a700008a7100400023b000011d891c000091c4b9869810c50290000af939002df44043c90a2d1991218064015418b120c358064807900001d610301fc1f50f3f0000851314c00036005290d28e580000c6514400002e9899d26b40e8422c0000164c330000e3a1aec3c32fdc000322470c00000000e7c00003e48e010903b701e4000000043606ac7d400006576eb01c62674f3f071886114804a937806c520d10280000d630e901ab60080000000000233800032c013f1a8c0e922a01151b683a40000c8900003680e900000000000000000000004fd00000ed0d9c45e0c840000000980000000000000000000000000000079080002338b5537bccdf1fbca7e3490c4d367c3681c31c9c0da2004)) (.forkAt 356 (.leaf 10001 14 0x9c400000000000000102268949a80000a030d100000d1000033ac9a80000ff7280c00e4055005288000e27140000000a030cd00100c980000d10ceb0000cf94f200001a0932b0040d0c0ca40004054691260c00028b80000e183161b64000280c33400003340cd800018885740fc44120838aeb4d20a031a45092179cb3d32dc1b137e082e0f54c401a4400000002b7039813e0754000052c5eb042c0ca2d18d36000033431440002d806760fd903100008aa2200161357c46d3b7013937dc6de1394e310000a9f1bfc0003bc43c00000d0a0000000156007804140000000224052c000150433500000001e1852188ac078008510a00010bd262845944604362ac0cea0afce6a357c0000000000113000040540000d4c87000005f210241be1104000171c2c1040000087bc0000000000000029e00000f900347a500006090e84000357c0000000421000000000000004acd011113101140545f2401096817fd1a0171cc081f880007cb80000000000) (.leaf 10001 14 0x9c40000000000000013a900000004d9c0000000000000000000011940000000331c6e24d9c7b52e1c2404d9c0000000cc7090000000004a2000000000006e24cf08722488b850508dc531646963344922000000027dc28e155065c000006e3164ab20000240179000021c000005086e20000d783b6c461248928809b49ca33d04bb4f585ef0000d3f248800000000d5000026d0c2001f00ac042189c043305cf1300007352a4400038f82f51408c7505fc5381d4400035e07351e980003c4c5622028b660000f7d114c12845dc2a60000d82000000024880000000000000026d07240001090542000000025c02a67f6c000066cedb000129b166859a3acc000354cadc00bcd8235e000035e0000166800035e000016689420000abd0f44571153000025082a6000000a5ba0000000019b000052300000000000436000004d000000035e000000bc2a6000000000000007f6c0001668edb35e0abd3b6c9422af52c42508b0b153000086540000000000))) (.forkAt 165 (.forkAt 353 (.forkAt 205 (.leaf 501 9 0x7d000000000001f4000000000002c0c4e200001aecf000013a6615a30ea000a0001e00001992a1b4140836c7460a9b077268008400001d800004626c00800a068f60015198009066854008041a19b2007714044b639800ee5c000f032020009412332cad0002850800b03e003441c79438016228528016877143e4209c3b801700017ae80000398000000020400000010f0003f0d0ff980007b3400c9438558240412bc00c139001c0000c8014a000ca28008226098b8290f98c0a43488000000001a000000006c00000c000be29000ec000c00003b6000cb354a8266a2904e938a09444870244910f) (.leaf 502 9 0x54400004108401d300000000010c08e08200003a68200002040000000e00000000e02100085505a1e9a830215e310a63d2300122a51e8c800005e32800700c00000a80008400817700000dc0000000cf1525800b71a81c6a730f0000053001104e005e328009429000d25c3f94c22b81d801029c2c801a23d35a9814692a09cbc7c002dc6a001a80000290a000005a2880000220f27e46001cbb800bd248961614152903cd92f00102003100130001ca2c006724820bc59001f000593e000006f000d40029000301015318000a000027c000000002460031315306f62ad0cebc2c9f23659409f00178)) (.leaf 501 9 0x3c800000000204008100000000002d2e5051000005000000d6972843542674d800000000139380000b244ac42480132682780050420027c907c48284009c448dc540000018004e758000070002856255589e034fb2a800d05f0007846001a8e80e112ead0004c460c8ca61001fc005434801164c4f80168580d30c52a74d061ba42282f0aa002a800200013800000b08800000d0793ea60012b6c00d839801c0382fb1c00c93f001b600138013e00139c8206a38800f44410a00003e46800007a0014c000000074000008800740d0013c000000001e46113b6d3e7a6da08f4f8389e99e3e6da347d2a)) (.forkAt 29 (.leaf 501 9 0x4cc0000001c89f33280000000323bc00b607000bab600001de4157214a0002800000080d925de00332d400bc128c1b67f1b864e01935284104e29140002f000dc2a000010400796b140e1050019980147b14833103803800002800900250294800002927c0000000013a20039b800553c801241d6403800002ca3400ba4d805a6522232c00003116590720014854001800000000014afc590018c00620012d42091e3b008cb49001ae000e801ac0007129182b2924800390024808354b0000000002a0000e00000000000000880000138000000002fc590e965acb72cb91247d72249c8396ba58015e) (.leaf 502 9 0x39c00002fa5831460c00000002cbd4c4851e800aa85000019e593d330f4000c000120000165ea0030c1000c32a8019e6112800f000003401600661c0147000060c2000013400597a894c2f5002e18600659e014c03580000001780000180596400593c0dcba0000001a00030ab4004d2c800c64c549300000212cc20be02801ea0012bd400000fa0de4170c01c16083e0c050590f8024a8324850006814a1d008c0b0a4024c31801c20001801ea000195cac4f000014a6361800009241000003000288000000120000056800008200000000000003820001969eaa52d2b54aa200000009270a08bf13))))), by decide +kernel⟩
theorem lower (S : Finset Pt) (hd : Dominates 20 S) : 36 ≤ S.card := by
 have f : pts (sites 20) = board 20 := grid (by decide)
 have nd : ((sites 20).map pt).Nodup := grid_nod (by decide)
 by_contra! h
 exact data.trace.valid f nd [] [] data.checked S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP20
end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
section
namespace WagonLP21
open ShortDual WagonSmall WagonGeom Finset
def rebuild (m w : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
 | [], top, acc, _ => acc <<< (w*top)
 | i::is, top, acc, s =>
  let v := acc <<< (w*(top-i-1))
  let digit := val w v
  let raw := s%8=3
  let len := if s%2=0 then 1 else if s%4=1 then 2 else if raw then 3+w else if s%16=7 then 4 else 5
  let a := if s%2=0 then 0 else if raw then val w (s>>>3) 0 else
   let rem := if s%4=1 then 1 else if s%16=7 then 0 else if s%32=15 then 2 else 3
   m-(rem+digit 21+digit 43+digit 20+digit 22+digit 0+digit 42)
  rebuild m w is i ((v <<< w)+a) (s >>> len)
def unpack (m w : ℕ) (s : ℕ) := rebuild m w (sites 21).reverse 464 0 s
inductive Steps where
 | leaf (M w v : Nat)
 | branch (i : Nat) (l r : Steps)
def Steps.ok : Steps → List Nat → List Nat → Bool
 | .leaf m w v,y,z => ShortDual.ok 21 39 y z m (val w (unpack m w v))
 | .branch i l r,y,z => l.ok y (i::z) && r.ok (i::y) z
theorem Steps.sound (t : Steps) (y z : List Nat) (h : t.ok y z=true) : D 21 39 y z := by
 induction t generalizing y z with
 | leaf M w v => exact cert (grid (by decide)) (grid_nod (by decide)) h
 | branch i l r il ir =>
   have p := Bool.and_eq_true_iff.mp h
   exact fork i (il y (i::z) p.1) (ir (i::y) z p.2)
theorem applyLeaf {y z} (M w v : Nat) (h : ShortDual.ok 21 39 y z M (val w (unpack M w v))=true) : D 21 39 y z := cert (grid (by decide)) (grid_nod (by decide)) h
structure Block (y z : List Nat) where
 trace : Steps
 fact : trace.ok y z=true
private def bq16 : Block [] [181,161,29,291,274,95,228,271,37,268,100] := ⟨.branch 442 (.branch 163 (.branch 224 (.branch 266 (.leaf 16385 14 0x555dd5dd5af6bbbaaa3b58640b07de622e30076603f062aa310aa8d492129bdea41ab77251bf694e1b37bc59c6b8d16dca5c4da0746b79398dac0c6b6ab90eb1a9d83557ae4134720b710cda030b79eaf237ed12884def3d69a29434635b40b36f7f4d9312c2626f446d88a86e8755af4527b4c256d2688a8685546f15b4aac1b07209a52e78ada0e1551abc4351c826835168756de2b61d5b00d4b41a9637e35cb99016b5c823) (.leaf 4097 13 0x4abdebbbaaaa927cc25db04bcd027ec039cc41ce6a790de35ef4398d4927a34f4af0e0b7aa51b0992ed8318c478821590d15bdeaa2c56f1dcb52ee5f96f0aa1a0cc6f277193b71389975581c1bde245b7a843ad0e25a2151a2066904daf7a7966213c0dab50431410dc4d66692619032d830e0a561e57a6292bd316c1a00c818a1cc1a16c3398319032d83034a1811)) (.leaf 15 4 0xe773bbbbbbbbbb9ddf1c00071b71ce8ddddc5bb9ce6dcee77bbbbddcee67f016e0e06dcee716ab773bbb371ce739dc6dcf9c77cfb99899974b70773870e36ee6d9b9d18b0568e7799b808d5a3778ac2ecc0e394c7)) (.leaf 1025 10 0x9ddddddd7b46d777777540c701f01c7724a46def199a7ac2a673ac0d2dd3240345534941696068274c120c1a6822edba65e56331350d312d198d075a092c0d1089a890edc7235365a2c7b4eedeb5459848413720068b56e96ad8e6fe323658276d3d298e6f079377003011a89db462b4edbd8e6031346264eda98986276cb)) (.branch 94 (.branch 232 (.branch 224 (.leaf 4098 12 0x3df5197ffffff5d749fdeaaa8b984331c4b05d9813768089b5ffef8b2991cbfbd47bdbde793656f249b74367bde424d7bde7bcba4de086620266f3de06cafe7a028b7fc1bdbcaf6c97f03f6936d1306be250def36568d95bc797ffff12561b2b78815b1b379e912dea04de9376ab2def3c305bcf0aa5bdef8a26f07a355a649bb79e1446f1b56954b4206f2acb79ef34eb7856980ab378f1566f80d6d66c559b4eb78b2dbc0ab33c569df03be060) (.leaf 4097 12 0x2777777756c76aaaa8a98e00023b9c54ad18daa8f1b525759a75557bce7bcbacd051831c345c18f1e3606c6d3fe1fa1bc3fdbcffbdb1da178def1cc697a9b1b78d8dabe311ad94863b1ab61b1b4b30c566269e335272d048e98a458436d08731a49cb7486426ac85fb52b19903124b6c46a484d0f4d2905fb40885b63b3a46baeb732cb40e91856dcd3bb0160)) (.leaf 4097 12 0x4aaaab21b7757775e9b0de98164c1e038a71bd337a6f7bde164d645a4e85ad2957bdbd5a9bd5a42d68321b438164c2c9bb7ab55c290b59c42d690b5a10cdc937db842d68a2198590c742d6f4edc69cd04337b21b4f4ec74f4db8b21bca282cb5ea68859bd3b24e0b267937ad216b8b267bc85ad016b410b344859be6f5a2cb4596e42dc590d090d90b300b5c6fbfd360)) (.branch 273 (.leaf 1025 10 0x4aaaf7bd5775779958c9b068626b1e0283102ed4f0a04d41b6a4a98d3de1caf0d4c0b4cdb409c40e06f7958def788ed54ab0adef1f5848caaf2e4cd958c553c47b0e06ba4eddcec0b7a66debdad066c777408da420d156dc45b585a42db4ebe0d194dea60b3dad3de2230f1e7c26ce96f7c1bc80b42a98e961f1ca8e9b60) (.leaf 1026 10 0xf3def7bfff7aa1b57bd5574c64983130a9be293000d88036f790f790d5bd25436f3de12d233ce9466f01cc247812651d6f7938def44b6aa7bdec6378eec7f612cc945b6f262de3d518cc5b349737bd1b6f034d519bc296f342de151880b78ac601b1e135afade269ca6c97dbdef034cf0f168e7e67bc78f1a6378785a37c62de2d18462cf236f4c60))), by decide +kernel⟩
theorem q16 : D 21 39 [] [181,161,29,291,274,95,228,271,37,268,100] := (bq16).trace.sound _ _ (bq16).fact
theorem q22 : D 21 39 [] [161,29,291,274,95,228,271,37,268,100] := fork 181 (q16) (fork 246 (fork 33 (applyLeaf 65537 16 0x10d1a6f79ef7a3e3b5ddddd5560ccc48dd61a34c1808c062531a1b60415b08887786d48ee7b77253e69a52375aa9de1b577293e69a8cb2300341823360d0983ed51b6a65946d5a4f6544f29aac88ed221e98abd5260fb45946c2270f623ed69307da9de1b06d8ed1199a457cdef67c269845b691b0b341950d131cb24e5e6f718c1860ddec9af113296a3b0b7bab4422ede5e7ba56f3de7830c1bdef5a8e63c1537bc6185bcf74ade3c30c1bc1537a72f32d4768b51d92b8dc3eb3 (by decide +kernel)) (applyLeaf 513 9 0x4af7bdf106155534d9e30fcc78f10f0c452791dbd512534d3db4cf7bc28ca951267e63630eade0b351fb10a9bc4edef1ab1ddbc8ab11bcbc18d86e5ea33343561c69616b134d5e1d26de346f401a7c1da49a6898d0fd9235b6583ed68d54b6c2e1688cd29d0d1e41f6ebd74c7cb747cd5d0d0076f960769b6f968caccdb (by decide +kernel))) (applyLeaf 4097 12 0x129ef7bd251aaaaaa7c615931070111e1593551d46e9e5611a7b6bb24379aa9e9611bc1095a12430b86242d0828def506f60dec379bbbbba99a1a62e988bfb77774828cac981bd848891a5847174c564c78bddbc99a1a12b494b1e7a065303c631bdd306538ce680106f2acf34c8cb3d38bb0226eca05a020c9d4c5a531694c581f434fa19b9da5316567b (by decide +kernel)))
private def bq33 : Block [161] [29,291,274,95,228,271,37,268,100] := ⟨.branch 97 (.branch 98 (.branch 232 (.branch 159 (.leaf 16385 14 0x95558eb6f7bd77755302b100025f310cf8d4f0a50d3c36f3c2593c2de316b41a76a6feca6fed2aaad2552bd6f4a6feccfdb402785a138de048b40f216948f5ca30e35b91a293da4d1b0bba93df689a36b7c0c4cc66e71ab0ec6680f8c9d34a9928569782dd5b6a808764809b081e6986d1b91226e9d5b694973697b50ed294dfc3780dc6205c1bc9016b50ecc530de43c9bcd4ab7805c1c7f4c1706f8fe9a43c9817076cf3) (.leaf 128 7 0x73bbbbbab6eeeeeee756d558e0f31c0a31c772724dc334adce38adb8eb7226eeeeadbb9dcfdb8326798a649b8059b9d63072b677756ceb4560773b9531ec0773859b9dce5d98654dcab80dc0e2adc05b8b1b95b7177772ac1ddc3373ba0373b838c6e758eee69ba037080cf01b98b27b)) (.leaf 513 9 0x13bbbbaabaf5557363804047739d56c676806889a928d6956d25ef4ab77399a46b403964766769c118d3de5ab1125aa269ced21d8bac2aa6a108da896186a66f719682ed5d28b51f622d6813bb15773797cd24f788dbc385a38b79e9b0de11b023b7bd446cd86a716bdc2d0236d86236716d86928cb63)) (.leaf 513 9 0x13babbbbaadbbbbb91bade69131c00e58158055a3b9caad956c55b1b59dd6f372adb919d8749f1960dc039686d68c4c94db9dce38e58bdee96e3931c9873c68de43370e59c8c3a246f799db80adca7c69e6cb7770290cd4e96f26da0ab5034a3e69cc568eed2ab686b42f6385ed56a33b15a3bb7391b817b717b36b77347766d68e3)) (.branch 158 (.leaf 1025 10 0x25325abdebab7bdef57bdeae9a0c1804c6780f14f192cf1e36b7a4f519a3e5bdef13187bdefbca3344c611f31e4144691f30795797569c264230b46f6946688f985e6eb495b41ea74d0f9bd63db84d4f25e41581b36a1bc8f340cb4ada5259a79b669d2f40cdc366e3c21b72cdaef33db66e411ab68dc050dc286663825a411998d183) (.leaf 257 8 0x12aa94aaeee98600038e456a90d234d12e41cc8da481ea5e68690c7665d98911b34b8c44973131a6001d90b499a686a2264d1268d9a853016749981dbac4c91b015b9cd1939a66db8e9a07696d21916b4303552c0d32d22076a4b034a6d3cb403b8060ed80694d81dd33)), by decide +kernel⟩
theorem q33 : D 21 39 [161] [29,291,274,95,228,271,37,268,100] := (bq33).trace.sound _ _ (bq33).fact
theorem q34 : D 21 39 [] [29,291,274,95,228,271,37,268,100] := fork 161 (q22) (q33)
private def bq47 : Block [29] [291,274,95,228,271,37,268,100] := ⟨.branch 163 (.branch 137 (.branch 90 (.branch 334 (.leaf 4097 13 0x450e1cf69389aaaaa925807100d5621486c5c950ca27133924e26f24a862af5d28b6ecf0a02fe6e001b11b5bcf78105bc94b9aeeea5dc6f0c21bcf52e40d689cade9787e9883c0d11b5ae33b694a38dc2e0d79ab5a26161c1688bbcd06a5a2075a8a5199c1801ecdaed0c95b8959a470b65696a92f631f1da0933097b012e6a92f584b98e16d1289a3e3b403459da1ba7686e25130fb3068b44c3) (.leaf 513 10 0x1142f4926aaaaa0b005231e02d6202594962e4933de239a9c924d24931d554066e8bf6424230a122da5099a72e5a552c1a1e1a54ba87365bb40c6a3331dc156e245a94ede15da2fb054d1f8d4aee74213431b42db857674302acc2682cdc4cb09ced3abece8ef6ee102addc0fb6ee3978c2f6eee04b1a99125a1258bb67e3)) (.branch 190 (.leaf 16385 14 0x14000d43bba07cd55503e6bf09823880ccd89000309d0e62861af3c19bd3940f984979ef4e81f326e2c52000d4044604ddb8020b31bad1e55dc86e7749d934bde60935dd589d61ba30dd1a6e2d4a83eb48b9262ad2de51f84c62468be30378de87e9bde5a8b4bcf7889d6f095ed2f26a648b83ed81bc6ab4b797343983c0cde92dcd2f033407cd0da0c01bc6ab606c7819a472dac07cd0781997819a472d9876d0fd3) (.leaf 513 9 0x2803508edbbbbbbbb9b5b26c11e001006116cdc67a71b2739b5849e9d4e9c6c53c8cce1d99b9822576fb472dd36b3b38eb0ead105beae30b1114b54b29f5bb8dc63cb5ef4c6c5a673b9c58f4e748b479b44d6e2f9aa26301cdd56d3d774cb3eda08b4039a166b9deeddd20ddddcd122d35eb4a165a682b))) (.leaf 4097 12 0x941775ef555a5c6081c0fd61fac441800654535bc4a53b483cabdbdef794b48c220606f3c12e1a0781634996af7aad23800678bd3a686de4a7618337a73309765dc309bc970dc0d4d3de75ad35f6bda85b92f7940da1b1697aa6a90ed9d582adb3ab7bd48ad85cbdbdea5cbd9dadbc260c02adbdea3f537952dabb5b783f533dfa9a54b655ab)) (.branch 187 (.leaf 16386 14 0x1e6135bde3ff7bdeaaaabe183c1f013ef17542186436f0c86d4a8432a8436135979d788c56f2af2a10cf4805bc1be3403f66ccd9304d053bdbc05537a9bc963cbc1996b04b78dc86943162c88161f5adef2f40d9bcf9e5825bc5f03789aa6f5825fc1887f7b494def1c29809d3f82a761e13f9bfeefe4511fc22039449bdef1354de796ae6f79a06de7a7d6d128378ae463c381b7bcf3d6ae6f2952de7e35bc0e06d9706f2b91b2e0de52a584c773483) (.leaf 513 9 0x129118555555556088808a2aad949461769caada4d8cf29b1a4ab6956cf5155a30580556f071a4467d655b200ca8033331f5bb9c0956de3baf1a0155ac1906dc5b6b49b88035c7ec1559dd3334ba5a44b41b24866ce51cd54ee74b782ec71c9bc22d5dd4adea0daaf1a0a0da4dc72da4dca56173973)), by decide +kernel⟩
theorem q47 : D 21 39 [29] [291,274,95,228,271,37,268,100] := (bq47).trace.sound _ _ (bq47).fact
theorem q48 : D 21 39 [] [291,274,95,228,271,37,268,100] := fork 29 (q34) (q47)
private def bq59 : Block [291] [274,95,228,271,37,268,100] := ⟨.branch 250 (.branch 118 (.branch 24 (.leaf 16385 14 0x426b6ae7ad56356eeeeeaaaa91d608210c1dc07a9881ea649d25b6eeee46eb7a7729f2d2cb3b39de36247b75d5daf5dca79b720e1ad3baf12c2ac5de6944016f527a53e5a2c35af8f6015bccb062848d0f7bc8a96f1e5b8da2454b52b4dbcf54f96b7eb57846098ada172991852da766714da85e4de5768e38c76b7d1596fd61cfa2b26f99c705d98f9cdc70fa36e773e8adc2230cfa36e7d1b3e8da3e8d982eb) (.leaf 16385 14 0x3cee4b106e92ab55774955bd6f8c27618e3ce03fe638f1e2762d7ae6b9b53ce92ab79efbcb396d86f3298d7ffef2ca6de05e4b73debc35160e1b1351aa94b79ef0435bbaa2a8b0b795a1666b377775c036a538c5019bc086b38ad4dc1b368e18eb6131bcee525f5bcba124d6ae6af2cc0f0285885c68ec8c817b5bc1a01f6f4f903463858f4c42b7f8596f061e611d91e2def1e3cd5a3c3fc1a7bd00fb783fc19fe0de817b3fc1a3fc198083)) (.leaf 513 9 0x4b6def7bdebbab266b6aaaab30a4cf2930008611ef2f7a01825b69851a396895537a6e69e92630564a5535dc04b0905235ddc8a94b2694accad5796da59a51955a52340f0166954d29ef4434ab2694ac2db21cd121a16db25980d480df0d28062201a9594ac28032db22403444034a8034201a01a806806900cc03)) (.branch 92 (.branch 93 (.leaf 1026 10 0x79557ab3b57aaaea19859307a0f9bc18588616a311964de6137abc66648349469bcabdef341bdfff9ef2f4de2c9a2c5bc05a7f7c8d3789e7bd33645b16dfdef5b1a5ef7a3db7bfe7bb794a6a00b7bcd66f3c03bf91a6bef1f5af64d9f6d627f7b3ad767f3a9bc2ed8f1ccdff78d8cbe685b0469bcf73181eeeb222c3d0033bd9e3c78f1006f3de801bc200d006f401a00de4019803) (.leaf 129 7 0x1294f7aaeeeaab3008f015882b446ad5ef38d54a56a030eef55366953028169d44f34f7926099ea3d97bdbb4cc918ab629aa61bde91aea996251d6e5e4dd866c5abd6ea2618b1216a9067d986075a5cb02e58fb09f3544443ed2a1341f67da8d9f68fb30b)) (.leaf 4097 12 0x255fb6bd78dbbaaaaaaab6058b04bb7bce244d0112fdb1e2beddc918332569e5555a84e238d4e55569555a881c34a0264355e2b6def5e1ced321bba5e36ee2bd6f7a19b7bde99c321d65556e5084b1e771e3370a46a60ade5bc646ed555badc8d47e1a2aab121d346e9900186734ee6078cd2c88c0b22320030a001a4444400695000d0800d001a800d001a40066003)), by decide +kernel⟩
theorem q59 : D 21 39 [291] [274,95,228,271,37,268,100] := (bq59).trace.sound _ _ (bq59).fact
theorem q60 : D 21 39 [] [274,95,228,271,37,268,100] := fork 291 (q48) (q59)
private def bq71 : Block [274] [190,120,334,95,228,271,37,268,100] := ⟨.branch 265 (.branch 102 (.branch 53 (.branch 35 (.leaf 4097 12 0x3c7fdbdea978df288d7bd57777700983fec780a862706007b1c7bcf3ce25baa172b1f7b39f7b4f612645e8de2aed21d8ddc7fcc7fd81d58a78d959007b356b5ea39e6a921372e5566f209b7bd1ddded9a01ecff9bc7bd71e8b434f378c75bc90add301a91b0d209b7bc2361b4f308a663adc8ead7731687015b72bc7383345aede870c394c1ca6f11f9a7bd228b4940d398b40cfb731633ed73169281867dce0b) (.leaf 16385 14 0x12aa5b6d8d5da4e730f7b8da9ee4d847306de604eda44784524dbd6a4f1c9ee4d282cd5538d99e7ef59cf726705d8dbcc823a3158f7681ee4d549496d64f72694776801b2172deaa759d169c1765c7b10eb0d541ee4d2874d2a0f8d4c498d101cd5489319ee4c5056a1d349b634d0134af16223239a89489333404c3b830848ccddb37121951004d224cd3890d0123342466591385c9a44999644d1dc3)) (.leaf 513 9 0x4eeb51a72625555c73098c1760005311dcab3188bcc1463430299a1b8ecdceea396954726ab804c0cac0d6224d490ddd2e976145a3e347a6af5d577b0e59c99d5a4a506b1b2d2b5a40b580d71dcd109901d6ee6d96396bd6920d349bc227bd17d105a9d609307ed0fed4ded4926900d3bda024d09337b7fb48066f688b)) (.leaf 1025 10 0x257bd777777753ba1760f6c0010c0714f7aacb241bbbcf4b1c7a5a52770edbcd661cf4b1eda142ab35ad1c17b552a85cdd346b3557bd321aa8d1aed1a63de6eb7bdef45c1a4bdbca7cb041885dbc60b4c96772b831e5a5ede461b99668f2c789d3458f3e0dc883507607d8747434af250d220de7c1bc03edf060fb7be0de44181f7683)) (.branch 291 (.leaf 1025 10 0x12942d5dd55f6aa7755ec28581361bb38e038bcaa64ddddc0968e2a2de4e5a549e60b37257db951650b7826c0e9a156682bedef53972758f7951693662735d425b56da8cde09b545a3dea77452da3cf507682aca71a6ccbc70737a9538d4b60c30446301301b10cf06ac8c2048d034301b40c9340d340d340c08a6819303) (.leaf 129 7 0x5524febaf57b553deb0c24c09a080f14e53b04ddd04d14314349dbcf5cbb2fabca1bc809ae2f60562f6f7a9777474a1bca18e6aee7ead82b50de3c99b94286f1e49bbb4625a536a192715809a536a18562797641a020e3b21b4208813d9065485a041a10b50b20e7b0b83)), by decide +kernel⟩
theorem q71 : D 21 39 [274] [190,120,334,95,228,271,37,268,100] := (bq71).trace.sound _ _ (bq71).fact
theorem q75 : D 21 39 [274] [120,334,95,228,271,37,268,100] := fork 190 (q71) (fork 291 (applyLeaf 513 9 0x255541ed5548b1b8ac38b01982591fb003d803da952cb25e2c3c5a8b1a525243ad50067168198a46a3007b7bd4aa0f68b8dbc5bc9dd943add2f162118f1035076c58c3de966f2a0dba1175a6a6a21b3176b97ad181b87989799db90bad4e37932ca36417b44acbd6c8648f6d321a643022990c9c3 (by decide +kernel)) (applyLeaf 513 10 0x4a1bb7aee20b5d54eea20c0dd82260bb0047016d79eb938ddd4af6872b3816def98ad57135866de4366b8f06f7822c5578a46016357bcbaf11586cd272b395b88e63bb5c5272b1c435b7872c27b2394bc476998c1b3223d840d99946a20d91ec6067730c0c430323d847b7888f61e106c03b9bcaf046de07737808d9dcc2367733b981 (by decide +kernel)))
theorem q81 : D 21 39 [274] [334,95,228,271,37,268,100] := fork 120 (q75) (fork 250 (fork 29 (applyLeaf 4097 12 0x2555577557775ba311518026d001c49759e5105ba2a30386e918c0bace748c69e954e963b9ba5b9231bc0a0981231834636fb6f52f789ef274b48ccd55ef476d98bb1176574d231a208c6358c7a1e8b4a5e3dadef2466645461c86a2b0d1e8b7db6a974b29e684a6e266c4ae4a8ddc48ccdcee6c4c82d6dc4b16d04cee9335b9335b9a09b839e5f9b93358db34bf3 (by decide +kernel)) (applyLeaf 513 9 0x9dd7cc3066aaaeeea7304d31e0071d1ef8331570c1b673ac9a2bb45d6f7be98a4eb72c99528208268ac4644f799ad0ac83d955115945819ac9bb9e3cf50f6d0ac666f3de1b6790c370f19ef7969a1867b6be6e484ca2cf469d58e77718377122c976e774bb38719ad3aceee4bb497693ad0b1b363692ecb4b (by decide +kernel))) (applyLeaf 257 8 0x4a34dd77554f1a3ed520c4161b60016620f6a7a736ee4adad9e327ab0b57bc95662f2d529351330d346984131a53d44a1ed89a1b6aaaa633d690da5b1f34818db003ed0a34cda526a4f347cc24f31f686d4b8c812a4ca4c112e3249218b8d49951293548d05c6571a526573 (by decide +kernel)))
private def bq96 : Block [334,274] [95,228,271,37,268,100] := ⟨.branch 315 (.branch 165 (.branch 29 (.leaf 16385 14 0x13babbbbbbaabbbab9963807006bb1c06bb7739424daeee5753539d3906e5435a7bd755035dbbba720cd7f6027b37856ccf20a33b4a7aa9a40cb973368cb56f79760d1df9ae5ccd8598ca33b43018f79d1ad179cddc519daa216d231ad493582e66d18d4c571b38ea33b519da318ed2e66dd4676255031a9aae66c76d68acad206518a8cd631434e8d847398acad4783d7406a4739a35858dfe7250b) (.leaf 513 9 0x256350979aaaaa71ac8c1110096228aa26516330b1db49c6538d28dacbbaaa9c652b2a24b41bb3c14ad115aa79953832e5b34636e5496cc24ca56b669d3435f514ad2fda552b05b340e63435152b52b4a65a5b352b52b12502d351cd9accad241962b3b212873649e8d00db6c806918cba3)) (.leaf 64 6 0xe55dddddddddddddd830d600560ec38a5dd56bfd09bb9ce8372e77772ba06e41fc016e0b2b325820ddddceee88c7206e39b946b0e41b8e59a7041b906efa3b77386fe7870368381bbbb8dcfb35a6c73b8e116781a9ce0ed1bb873b8e38fbfb8c6e5595b)) (.branch 310 (.branch 222 (.branch 142 (.leaf 1025 11 0x4aaaaabbbbbbaabd835981f30001b638a54a8b55e1b1a93936687cb4e42135ef45e5b8a8b1acdc1f303fb440b02a613586c6388ab4f78856944334ee336d3d09169ef094c7a3142c545a80b63698446a00d68455b9d29b7640cedc9e7419d9156a119db64d58f0b22ac15cc58311391db1001d9c5615ccb00042e81a05d0301) (.leaf 129 8 0x4eeaebdef286abbbb981820c020430e3a79c51bdea40cf27206881a5ef11269440d41583309b1269730b981334a4e1ddc74d12b015bb821636c1586b7bca22d53a640c346f016f79e02641e6f03cdea1e668cb994b3164aca589b05994b0088d805d612000050101)) (.leaf 1025 11 0x957bdef7bdeaa793f6582c09ec009d9e010b1e22f99528edef7bc07b4784fda7947675e1e1bdea7bc58184f60161fc3234321a3c581a2d1a95ca5e27ed04f6890c63e1bc5b3304c2c0c813081347333de78581aaf62a204de4098451811e0d114658198b62166355a020976300f53228c2a166000050101)) (.branch 57 (.leaf 4097 13 0x4bbaaaa5806bdea46f65c8b059cc056623c02fb010b114bd24437bdef0b2371e48ded1145977593c5b2def237d9ef12458b39b81598216680256441681a85bba9d5ef4bde4ce68736c53cddd212b54d42c100c46f68888d891d820f6e86a16849cde50ce37427831e23111b2beb0164d09e0cd42c8ded0d16cf1b0b1813130304e4ec796bd8db261a2d82c9a30980000820101) (.leaf 513 10 0x17775291a86ace5b1dddcd16a50c11d803680d300a0c71dc922d9ea24e68b729e7844d54226f791b623b006c09dbc4b611e113039af7bc94f2a5ab435b125a87d6f7a86b10984968a50308068295a0bda7bc2f6b889b1ada70b02f6f7913652b125bc36dbc5f30bd82699e63312f989b310a63d980000822024018803))), by decide +kernel⟩
theorem q96 : D 21 39 [334,274] [95,228,271,37,268,100] := (bq96).trace.sound _ _ (bq96).fact
theorem q97 : D 21 39 [274] [95,228,271,37,268,100] := fork 334 (q81) (q96)
theorem q98 : D 21 39 [] [95,228,271,37,268,100] := fork 274 (q60) (q97)
private def bq111 : Block [95] [229,228,271,37,268,100] := ⟨.branch 249 (.branch 265 (.branch 250 (.branch 227 (.leaf 513 9 0x4eeeaa59ad757775ad8e01f3fa065871dce70b1c3635274ab4b9682fdba166972558a18b8e0f1ae128d171bbba43b9b0d0e980f19d1ae916466e876bbb92da87124d049b918c1ec48b736da25b2a09dbd92ab4a372b5ee46546c35a0f5a9e0298d06e2e379dcf369e15b43d6f792d06f4f4d341a23d6f363d62b6c8694acadb) (.leaf 1024 10 0x72bbbbb9feeef3ab3a24d773000833d1b804c0a6c717a97e639c6c6e3889348ab410616367770a5a74dcc5b1e18b890b0e76e3852d63689b6eeaeee7771d2d39c3bbc40c58d936d7756d58a6dcee6d1a934dc94319969ce9687567857289c0ed76adb8bc14b45ddc6a9a4b5aaccebb22d691dc296952ce7401b9006e559b834dba2b375da4018acc80714b)) (.leaf 4097 12 0x4abdef79eb44debb95776a89620698c4cd8a8b403c311497018f1275882b1c5776939dbde1e4e5136e5ee684acfbc782a2d424db48aed5552136f7a0f0d5dda40c89baf43f6544caeed15dabce2cd0213116a3484adef78ef1a8f6ade241ab11b56aeee671bd87d6a07b088fb448577694f5751647ec8f10cb53deabbb484ad3c1b410cb664699c36646909591fb4ce3)) (.branch 291 (.leaf 4097 12 0x9ef554b2b3552a9058198c05418af31b16362c047bde9aa58881cc9218f16fdbc7a2c60ac32eb25ef4b7ec699bca05bb8849ecf0045a41344ea8e8323e6f7aeb5cd5dd96198e48d6aa06b080648268bbb8eee53f681b26ee79acf95a14b732036526bc4a0dd181a72976904c78803746d9a154312b0b056164e5cfeed1ce2a86804ce428c5506ee406dd012dc15435506e572d541a55065583) (.leaf 513 10 0x9d5794adeaf57bce4ab2d6c1a5800d8a8c1d6010d8e2bb8a5624b5606b1392ac5e61799fac1ce4a3e9a055a8e02cd0358141a0edbcaa39b0bdaa96cc736f2d9936de3d535da251bc7941c28b78f141b8a564cb446da02c50657301c2364a313a3b34e17b1269852b094641190d22948d0c8d5c6864681b4d13098c8cc266d310181))) (.branch 136 (.leaf 1000001 20 0x25d4a7a8b0ab5ef797a62c3180080a11e620a11e6b88b82b742237b1e4f3de1a3c516156e5e6cd6e0f24a2c2ad4585596dcd188b82b097689a23de08e9eedc96dc8d7bd32e5968f3de31e9458559237731c6c5b4f57a384b37b2c2930a11e65b734696dc8c02048cf7bc828479a474f76e4946c6e7b7ee8b319d5656c86ca74ce0ddc96509828d3ac8446f6e516156e76f66f6653f2c2474f76e5ef12db9a33b0036329f96f7b3d4234a2c2ad169a131e2f7a469601556f2503ab539c976f7bd513b41305234a0756e7ae42d281d5b91a81980d9c1d50e5b) (.leaf 4098 12 0x3df7fffffcf85467bde7bd4e6c32f67acc197bf803cf91f58f1e2c6b4458d67acc5c1b0f3ca5e0dcb1afe47d60580c45d9ebca9ccfe1f79f2379eeb79ff1cc3ffcf8bd555ac68c29d9635fffff913360425a6db63e05b6846deba6cf1b73f8899fcf16dd8b6efe4b5655563e6db644cfe2f0cf02497f124b44d6ffcdb6fef8f124bf9f1249fdffa495fc124b4927f4926924de49265b73)), by decide +kernel⟩
theorem q111 : D 21 39 [95] [229,228,271,37,268,100] := (bq111).trace.sound _ _ (bq111).fact
theorem q119 : D 21 39 [95] [228,271,37,268,100] := fork 229 (q111) (fork 160 (fork 334 (applyLeaf 16385 14 0x9ff7a52e3933def7bdeaaad838e301c71801e27bce39311c7261c719e7aaaad2aaad0492aaad2aaad14038e3781c72d1c72d38e4de7be566dbce39355558e3967871c6fffff78e7f6e57a448d0231aa1ec71c6a87b150f6c4f30690ca4d6555558af0b7b8e4dcafcb243ce75155aacacc7abc2d097cd55e8691a2d3b7bc41ab7825ec6906f091e6f169c6ff8fdcde9b426f22a4de3889bc13e0de4f831fb9b99ede45498fdcd35fb (by decide +kernel)) (applyLeaf 26 5 0x1ceeee773b9dddddd16000071c56be38d64e74b4862b0e739ee4b705bb80ee08ddf735b9ce3b735b9c0e3b8ccadc6feeee3b7ad876e33725b9d8e6b2b38703377a5b5b96c73b7077773b71c461cb639adc1cee3adb9cb62609b9ac6b (by decide +kernel))) (fork 34 (applyLeaf 1025 10 0x12929ec937bd8c5bdeaab556c0a581f300f980f11389e43d679eaab4c7b384f2555bcc930a5a4833eec464980db6f00ad25589ef3def649a048c2bdef79556a78e36d9e8c7a61b6d47c6f5dcb063dee7b508b638d817bc9b6bc24c5926f1e219af462def379bc83b78f1ef1626f2d1bdef324def169bde85b782c5b24de153649a6499373 (by decide +kernel)) (applyLeaf 257 8 0x4f79ab7bd95bde15555ede19603c023de79958f6565764e545bc66dff09dd2fb4a2c65bcc991102c3459989e295da3c3c96ca356bcf114335678c7463deaf31666ac4b6abb7bc013c98cc1aa9612d98311e9c5bd525b488d033471b901b96b233731377206eebcdc1bb626e0cd89a6264f3 (by decide +kernel))))
theorem q120 : D 21 39 [] [228,271,37,268,100] := fork 95 (q98) (q119)
private def bq133 : Block [228] [224,376,271,37,268,100] := ⟨.branch 139 (.branch 39 (.branch 232 (.branch 92 (.leaf 513 10 0x4eebdeaa5db5525032c0c099807801dc54b7bd2f41f64e3117152def5dd5525032c0c2667bc02b0d9872c06da047aeeea42b24a0688a68ab683f68bb6503180d570bd83630d180ac1035a90b752162295c4961180d286342301a4aa201a5004c301a4460352a40343e660304068301a00cc0620340181) (.leaf 257 8 0x12b7b77606bd4c6aaa98d68c0198b3420055a63ca489953494c683d77754a6353351e83b066102bb832eeee7cc95a62adc69bad2d103498d2d34ee079903413b6b346c4543da90b0969a16d9460969a4aa2d68b5a0f2d04b4d152d696b42d685a6a5ade58531c3b)) (.leaf 4097 12 0x12aaaf56e1bdef54a81b58185bcc8ef30403760297bde4296a28cd4e4a81a43d6f3c729a9ce5b86540d61ed4571bc304c8121bb8e3954aeeee278b7255b182661a689c0ddc3b9981dbba877314a66e1de6806d425a6021980b63aa0313938661c4f016c1c4a992552b234a254c1adb402d19d05a83fb46f6aac8d3866b5cc0b4687416ba0b602d85d05c05b)) (.branch 148 (.leaf 1025 10 0x25351aaaaaeab0ecfd854c57322e302ac0a22955527ac9865216303182d1e0d2a85ad521ac181a8b4d201b15d80cc35b0adf6aaeeeea5935460b491b72e2dc4635131898cfb357704db209a46ab4156efab7795d8fb313569ce4db09f669e306878d569caa1cc9ab44db413b0fb69c73a0dc5dd356e4db709b6e1d06ee4db65984fb7353) (.leaf 1025 11 0xf1416f5dd5dd2a0d3aec1506560c30b09560c2c3c300f18205caa770d96114419bcbba7742a0cac1abc070321fd8083c6f79ddd5288a0b13ac6e5a0f0d41e3c0e8603d91782569ed6f7a7b604b6f2b06f390b4c3c79d2b343c541bce55e184de1d0d02561ed6806962a0ddcf5184dc34b3dac0d2d0541a476541869691d81))) (.branch 163 (.leaf 4097 12 0x12aaaaeeeeea736dad763263006d901b615861c45253d54a58e736c9cdb4a4ccd999b6666aa775ce5a01b6199b042d8814b34666d43fa318b62eea52d4721af1dd35a37210b516b67a3c9679cd108614b3406d8f1b2fe62133174a534f1c8670761210b4b4735114b3516640a1951e334a15062c23406819ad9a97bcf19a44cd8258340de1ad9bde340dea585825c2bb) (.leaf 1025 11 0x9dd45135e775554b358e08a260cd92b6023b9c8846986f6e49336e212d24ad91a68a334d1336e2188c256d0031aac0601a1eedc8d302514d6425bc623204335a4cda0d132204035c555868988601ab809003249ad084032aac1504d6946cd86cda41003366c5426b4805400c80181)), by decide +kernel⟩
theorem q133 : D 21 39 [228] [224,376,271,37,268,100] := (bq133).trace.sound _ _ (bq133).fact
theorem q139 : D 21 39 [228] [376,271,37,268,100] := fork 224 (q133) (fork 94 (fork 122 (applyLeaf 4097 12 0x4aaaabbaa7bd556c40155b01e29caaad3ce556caad8f1555a6f7694266f7925556f2aab1096084cc098d099902aab4a4a7bdef2aab4892fb4bdd8aaac71dbd555af6b12136f1c737b46792fb1c735000c7897b1e2aab03b430f38e34211c73484c3491cb1c73085558d56d152e3b49c73538e65c767b4c2396a2e3b571d91cb80061697b (by decide +kernel)) (applyLeaf 1025 10 0x4aaaaaaaaa0062000053c9c34b93218b8cd23500349c34aba00624d233218051948ca643022e3478b75ef7bde2a8534e3de79401a2b99e2d2c2b5451b48d0a934766bb31c9f62a006838457343872a4e0067234cb86c60a30f6d9a60e1921b474ae6549a2b99ccd46c69aed52615cd0a93801aa4d80183573 (by decide +kernel))) (applyLeaf 513 9 0xaaac76eeeeb16eeeeeeeb5b0430a191433b8038bc9c18e52a3539d2ade5c3954d7692adeb87120876b821bbb8a9baf3e37bd391a4030e896066f7909bc956786f3016a176556a90ed3dd8f30b1739181e1255a1e121dbdd92159c86c7261eec306365a086d2d5b8436a7265ab7086dc2d5bad5bc25875ab84b (by decide +kernel)))
private def bq156 : Block [376,228] [271,37,268,100] := ⟨.branch 273 (.branch 148 (.branch 155 (.branch 293 (.leaf 1025 10 0x955557aeaee88b5dec402133c0c580ac714f2af3c41689d1169166957bd53c8dc8b34016694cc9e6906a5c58c2fb7bd55cd064ea135211a3bd85fb7298d426ad1a16db9e2d4db613b40e36ba5806254c6a4bb46db0a0069531a0b462254c6962d95319d96400d14ec052b0fd919d58a00600a8019003) (.leaf 257 8 0x9dd7bce5bdef7aaaac5609b05d81acf011dce53def3c6a49db728b4d0cd5bdef7aa29a3b6e000d871bc0d86a70cdc4dbdea32d3ce2de7a5e1ee05957fea4688530c18bb8f622de01674dd4c4313cc9a88b43660d02db4456188c02d063036ec61e3cd58d0c468a9a0058f9e76f598bf09804f1a3c6623)) (.leaf 513 9 0x4f4915bbab11aa958361f9906ac008f1ef7bcae3868c621f5bc78a5bdef5dddd0668fae28d30d1ef0546e1066297ae9c19c44a6c636a3d6914cfad836123b530b1e34930498c46d1c8c49f5a3eb11b21391aac1684fb112a540cf9693ec8e34676008e658a38c02e469c8c8e3)) (.branch 270 (.leaf 1025 10 0x97aeeaeaaa52ca52d6bb11f6125864c4cb182c1176052eee74a131f58f1482379496ba7bde7a52d6bb5e24b1e3d59e1198d0c1e355bdebbaf795cdef115ad56d6242d4794aa47314d90b96940ddcaeac5e4a5aee9c2875aa98322ec57d88c06aa92c595c695f6510d266c011b358a886015e1a5e19443) (.leaf 257 8 0x9ddddd5656f7bdeaccab35530c99c69875835822303b9d5ef7a6561e2e3569ef7a54f566aa6ee3ad19b7a0b2560418395555ccda8a4d5169462d0132410d516a8b2267406243438d2b8c7486566a78c2461cc4d2b8d0c2c58621308ca0c4c1041fc6280600a806403))) (.branch 127 (.branch 61 (.leaf 4097 12 0x13bbbbaf7a8a2b548863ec14ac0d980a4c409d75bb9ef5298618a2b10e3d86f3d524ebac5782934a108def3c15775dd4f1456f7a28da2d96e3ab6206b561860fd5b8a9371a4693b310c64e4d1eebad18fb4f5ff6318b1d75a31f608630895ff6a10c1146d3ba41d7b2286a3ec6888d1f61f63773051872e1601da41a69064b83) (.leaf 513 9 0x12bdef7bdef55b5788c4db61b980c6456c456005e551034f3c0a3db72abfff7969aa4ad426c783cc04c78f93bbdeaf7979aa92b78cedef32b15cd1fda40b7bc50de796a4161e6804d48cb4d125b96232e6c40b4786e20b089d88ce0c17f6952112b5231a22368d82c8c6a2cd8498c02da69b4c933)) (.branch 266 (.leaf 513 10 0x4aaaaeeaabde4e1836b2173036cf880a4abd47264f1c98decc8688e6e57e48e4de643102ec0c58426120dc32678955ddc3ab23218a56261ae938aa62931cad034d195bf131962dc38b1e7a45f60eac46dbde3830546110dda453770395a41cb58660cc64530c1a204330c288468601331a33189a3) (.leaf 513 9 0x277555dddddd556660c58070e6c05dd2f2a706ee7881b31a69a52706f4aeea698a27b740cedcf6c8aba6c6f75b43e6726d90a45a51a5a7fb403500cb87ccced2658900d01b799b0ccc80b0896c260188f641fec223640a2205b98b76a5258524c02b7696eca4b))), by decide +kernel⟩
theorem q156 : D 21 39 [376,228] [271,37,268,100] := (bq156).trace.sound _ _ (bq156).fact
theorem q157 : D 21 39 [228] [271,37,268,100] := fork 376 (q139) (q156)
theorem q158 : D 21 39 [] [271,37,268,100] := fork 228 (q120) (q157)
private def bq173 : Block [271] [269,232,123,331,37,268,100] := ⟨.branch 202 (.branch 163 (.branch 180 (.branch 166 (.leaf 513 9 0x25d5d55ddddf6cf4eb415861607b046c026b1e2eb52bbaaeb96113ad2955b357a0302b4bb505661683d89e4b85cd2eb537b470d7fc9cd015aa99691c345cc36dea096a5198ed2cc31b4f2a3243401a3134fb6a906bb482f3600cb1dbed8fb60568a00d20028c01c018263b404a803022a00c803) (.leaf 1025 10 0x27bd557bd2a774c4c21d881469e02005bde7297bd9d61799d6f2ded2598679e013559b643b005180ed3c0268b3211831daa2cd55459a133ad217b455590311a2cc3eda7aa19d69f66aa0b375311b3ec227ccf964330a76d828d55639a269f6670e0ee1a2705307344d1c2f5a77344c0bd6ee689a68992f3)) (.leaf 257 8 0x9ddd54e1bbaa9dd48c700e0118e046ee72ba9735861c586955a4b1b3aa19dcb8d00b612def4b0c135a5fd9ef539b8ee16d61fcaec49ce24ca2d0495ae26d3588cd0a88b1166d2d2f06daa2c3b654c598a2e098f34b4f7bc0b593de1a5c2b0f7bda5a09309ef34b02d6f79a5a6964bb)) (.branch 166 (.leaf 16 4 0x1ceeeeeeeeeeeeef3ba98e01c071dce773bb9b4719b973bb9f533b99a015bee08dcee8670773373dc261ce66e231c430e7771c1dcf7071ef721bc743777001de1e183a1b80e7743038ee8643) (.leaf 12 4 0x73bbbbbbbbbbbbb9dd0c700f01c7739dce726e3c46e5ce71cf7bb91fc026f4602373b999c71c8dcf001ce231c70f73bb84c73371c79304ddc4d1bc733777001de1d98399b80e7733038ee6633))) (.branch 178 (.branch 229 (.leaf 4097 12 0x4eeeeaaaaa5400315a984318804fcc44fcddceeeeabd1edbc58262c137395bb7754a9f9aa8006ee03ed0c837a2db52827e6e7a5acd557955826848acfa1b8bc16594db28e64df6ab12c5d86e454cf29b68bd1a774c38248dea0b580bcf3989bed510cc1fda793144334df6cf007f61ef16fb6ef4d09beda3c07f69510cd00fedbeda316dbeda6fb6482b) (.leaf 513 9 0x9ef554b6d7557774c186560a00e2a94829945b19a1064ed069d532da748197341a959959905302b006fe0516f3c7569482d3b9c0de02b32b2043428b7145bd2063d1b8d0d90da0c6837995871798e416e0603c987083490327d8381a4872c30a7d8eb972060e58647020d3b9c0c082ddce069c0c903)) (.leaf 4098 13 0x79ef3def78ed9bfef7bdef95559556c1cfb0ea1bc18463c01d19f1e08698f3d78be5bcf8555669f6f91ed86119f7589a98f79556c5557f1725bc79ff8b71bdf0270b073ede3deaf7fff2aab630b0ec4cb84d1c554de45960b87f2aab028b71af24eb093ac09e034bf8b92de1e188332eb24eb0b32cf80d1870992759f1725be3c7c93afe3c7c93ad65cc3ff24ebffcf01f8de793498b92c0acade691626937893ac5b1b)), by decide +kernel⟩
theorem q173 : D 21 39 [271] [269,232,123,331,37,268,100] := (bq173).trace.sound _ _ (bq173).fact
theorem q177 : D 21 39 [271] [232,123,331,37,268,100] := fork 269 (q173) (fork 334 (applyLeaf 1025 10 0x95557bd776bdef7bd5e6a8983cc6cb3c41464065878c78a7bd54e993479eaf3487b79ef46367512cf799a66cb40f6162c42377059a07735435aaaa0bb28e0d7768876979d76b9acdc95352bde21b0c061acd5256e51676e44b801a443b1a9aced9668230a268810034bcb02443b04bcb2006840a5400c08a8019003 (by decide +kernel)) (applyLeaf 16385 15 0x955553064d555225660d5660376c1746c2ecb200f5619b5883e735cab97bcaee34a4aee34e81b06eebcf27ce62890d1daa63559a002d827c9a230dfc17b302c2dce0360c512345cd5aaf7bd1d4b4134b84c6370c34d1f1cc27358a7c691fb6aa771c62ab06db3528b6d5d40761a4000d21114c70a5945b6273584929a50003048001a2ec0c008a061114c0977664000c4800180414200065000301 (by decide +kernel)))
theorem q187 : D 21 39 [271] [123,331,37,268,100] := fork 232 (q177) (fork 334 (fork 92 (fork 163 (applyLeaf 4097 12 0x257575555551e0d0a1300801ec0b183fac058d4c1ad7aa1a16dc8c25b91a60d6ef7ae9e0ce3ed21ac0b6662e6284c28cd2e53bb1732386e5bed0d637bd551f68e70c66f3def78e1da88e18af0cbc5bc0a1bc5b8cf059ef58b9863390d6f27db7bde3c748c79e1ef34def159dbcdc1ab3b79d4b1f25686f7878c630f0f5677530c5686f7959da3c53069ef2b43052f6f795a1a568654c3 (by decide +kernel)) (applyLeaf 513 9 0x1557bd5eaaaaaccc01b0198658075808a66b7bdef7ae846bcf29a695ef7bd399ac666f26980d826de3c2cc6ace6d34dc666a666a1c6f7bcc060599c4d372e99e0709a62f69e7a24d34d366b485693a4481ab66b2158ba603371b75730e4ba670e4ee0e36c0638dbb9c6ddc1360eda7738d87143450ce369c6c8eb (by decide +kernel))) (applyLeaf 514 9 0x1e3dc4fff7bdef5c37bdef7bdeae31733cf8205187878f865bde508def291858d48cf1f3cf2cf4c18f291bc014c0537be7bde5e6e267bb99f6d53def0e4d0899ef059bf4291a3c716f570c352339375355ab56b7bc1d68e6c40697166a305a226c1699184f3059083184182e7ec60b2b05bc439b794c1607f6a60b7982c9fb (by decide +kernel))) (fork 227 (applyLeaf 16385 14 0x95555653dbd5777594ec4018b60fcb20becc38a72928943526b2c55734d65a54c5a55e743f2c49acb401f96185dbd772a09ac98669ef1155baa544b55a4525845530dd0d6a35a11ac654c34baa546b1a5aadb7f687ced6dd692b958ed8c4408c06cdd0c883fed8ff5934361253fd8076c3141581ff65f6b43230dd316a288c798106f01180de0c0837bdef7cbd871f62604193f83 (by decide +kernel)) (applyLeaf 1025 11 0x12aaaaaabdef2aa620101e2929ea3b5a8ab33cab34699a4f4933379e2acc2d30028b08b6412b254de3b5931694801bd70d66508b6856b11dd18ac22cd4b91664ed83d6e19a601da5f6aa2e4c7116621028db854d8ad62b59e168701cc862b172606e583f2c092355ade2558ee491804142dc6492301 (by decide +kernel))))
private def bq198 : Block [123,271] [331,37,268,100] := ⟨.branch 97 (.branch 200 (.branch 92 (.branch 232 (.leaf 1025 10 0x4f7940def7bde557b5a8f4dc332418b1600216023de43dbde8a068e3d3523d3797bdebaaa3b11e9a58b2c5a42563380c0b9b726d96ed53d7a3cb434aeaf4ed95ef495984c2c625b4bdef5316084d426d51098bd09b4184d884daa6354d81661362458e84da4f007a3bdaded6824dea7b5a126c27bd09b781f9adcde52b5b9a5b99493) (.leaf 257 8 0x255555edaeeae48db8c2160330086038a5c651b37a7773b9234abaf79ab76263848c85885253048d2ad4d9bbafb9c723b4bbaba73106a1234758eb72534e2468ec91cab4baf3b827c8ad1d9237714d9d4d8c18724823b051bc0d867734c08deba3b536f0cd879ef29b785f69cde08d39a4e6593)) (.leaf 513 9 0x1ceeeeeaeebd6eeaab04d0ec15b3800472f58e924d11c3393f3705548e8fcd002da8f6c0cc6abc86d3de472d9a15ef53311b5727b3f34f4c76f7bdeb56e3f379b0d7408deae4ab7bcb9b5b15945ae77355cac6063b9f9a42761ca2c8ac60694585eb71b0775eb4706cd3b97ac10eddcbd697aca1b)) (.leaf 16386 14 0x3cf7bdef4005bfff8a91fdeaf7ab5ad85a33000b73011f78def3def790016f004ee27d616d35216d379ef3def797decd4131ea16d32d19bdef0f45bd9968605ff1a1b41bcf2a8f2adec8a262d19a11cc7a93631aa595e94ab9525890b327b2de55ff1a4a55843e1b10ab7b0924d6d6b32c69ae16d35ff1bc6e7587c3629f78de78a5361159d87941ac3b5ee5ef60849bc8aceda117f0a53605b4fe5ff9fcd08b79e37c5affcd2ffcde684592f7b)) (.branch 161 (.leaf 4098 12 0xf3def7bdef7bdef5557e7530bf58056b3db665ccbf5808f79e65cdef25063c7b6cc59a598c966379ef3de1e21ec5e316662cfe18ac784a0984d7ede2e4cd1dbcbf59a39abde398adbcf4f07bb3aa65fafef4d8198b37bc97bef4887f1b0379975bcbfe7bc972de3c1eed5f9997353f3b79f094c6c0c7bcd81bc68ec8f9bc3159631668275384a63dff3786940de1b030bf5bdff9281835fbffc940de4a065b03) (.leaf 513 9 0x12aaaaaaaabfb000eb0eb6230114e623205883ad02c940b44cc9ad3ca2c2d762902c920ec701c2d4902c7224f34996e80532816981a05945b88b8759205a3c35777b34b040b400ac0ac0ad79fcddec30d83b2418a8168dcc64607c6830d07f3b13127c686687c61290cc1e8d486690ccbd3)), by decide +kernel⟩
theorem q198 : D 21 39 [123,271] [331,37,268,100] := (bq198).trace.sound _ _ (bq198).fact
theorem q199 : D 21 39 [271] [331,37,268,100] := fork 123 (q187) (q198)
private def bq210 : Block [331,271] [123,92,37,268,100] := ⟨.branch 103 (.branch 96 (.branch 207 (.branch 26 (.leaf 4097 12 0x25557bd554a800600af6200736207368c5cd51236978d611e35c0032a87b7bd739f41fdea001823ad1e1a2c4058bd2cf40e6d2e7bd75ef5cf1ad2e90bb7aa9cbd2ca5da44cd281b787ddb959b72bb6516d43bda7bd028b49a4d1b0341e36b20d329bc138d6a584758e1b49e98f7d4935da639c6301ddb54f6deec386c55558736cf795798f3c3cf5513782aab3d555a5556555b) (.leaf 513 10 0x20bd5577527eb206c01000cc0493b3de15351b2dc451e5246ab490363d3de27b12b58d16033113d95ef7bd7547eb4ea3a3554086f10cd713da189a0d9a2b37948c7d6e07dbd5413378596e8a0d05664032bd828b4896d0d98e5558decbcc7601a9992c83612d8e55b05f67455b1c0e72aadc0ab672ada2ad8aab)) (.leaf 257 8 0x4aa8cd4a54a806013620014b0d44ad2018453d5494034a018b949590b10190f786349421a406a01bc68d21ab4d2bb4862406f78c37959a70c44068a9a2140342dbd15d8901a1d326b1203466166f5c605769ad198e9840665403102500d080d01a80d01a406603)) (.leaf 513 9 0x4a52aaa95006089818198180046f3140c4ca6f114aa458259ab2694019118e0d31c969909dcf5d25401aed9d04c46c2865937999d8eedca06eee3567869bd889a26b72ee3922d17dbb58886736ed61e62bb4a21aa663bc65aad84b30245ae9ad5910c55ec1733b976c7035873a8adc15eceaf6952cabb)) (.branch 98 (.leaf 16386 14 0xf29ef7bd6116bdef7b8dadef3f2aa60d7cc068a623c6ab63c463f9a7bd0e49a355b151ec2c7ac957ffef28c6181aacde1af9bc1fbb13c18e9c6f3de3d63d6ffbefffef7bcf7bd63d6f7de111b7bdef641180d56c6be6f3b95a28f9bcf7ac7ade71b5bc205375e35f58f39d0de3559a1aacde39330f22e5b7908ac7be31868b033de78bb0f2714d07c6f0b96c1c99b7e4c2ffd979c6d6204a3936838dacb8dade4729971b3) (.leaf 1025 10 0x252d6b255ce73377670c4104d89ecf560c86388d6b1296c5798e660e666434bbabcc7ab0b08c0c86533116b58bde3d296f170d3caf131ef1799ccde301bd226007b40d2def13dbdef79dd0062f341edef1a5a50698988690f6a7b10f6e4430696887b45d9ccc507b41eac087b3b5c08ce2f8b074f8b1c0e741edc1d2d086e843421a42197c3)), by decide +kernel⟩
theorem q210 : D 21 39 [331,271] [123,92,37,268,100] := (bq210).trace.sound _ _ (bq210).fact
theorem q214 : D 21 39 [331,271] [92,37,268,100] := fork 123 (q210) (fork 232 (applyLeaf 1025 10 0x4a55dd555dcbf6d05800cd80b301c46e1a55e808d5265fb797ece5fb49aa6af7bcf5b12fd9166120d281ade341811668ae7bde1166755a52cd81ad78c6c926f522cc906972de531bcf7924c249bc2e378f7a52c378a36f133663188b3785437af8c74b0cff65e6e30266d2567fb150c76a18543774d431c0e74b0dc1a8676a1a545957b (by decide +kernel)) (applyLeaf 257 8 0x94bd5ef7bdeabbb2d801360e301c56d1d1aaabf3666ac9c29a72aa06d0ec51ab065a5ea787985b893def789a9b905a60d5e02def2b61ab19695b438d27b53356c2d54e3f682216842d2dae2c49037566124b29f301cb41688184396a9b98e0861ca49b80f6becafb5516503 (by decide +kernel)))
theorem q222 : D 21 39 [331,271] [37,268,100] := fork 92 (q214) (fork 202 (fork 230 (applyLeaf 4097 12 0x2555eaa6335ef7bdef59fb02c8ca04a3315603c56bd63aa72e66e9e7a60b41d4cd9bbbb9e9305bc3898b45598c3b4e040c2c937bddcaa4f796b5bc09edca332b4839875b260b796bd6a880b7091b4b24de5ef2ee72d6b08562866f78cc59c1236f0a19aabcc779316d78c60cc938c050cceddb5e3198b16b060bbb2e6cf62010612f262d06c065b01a4a865ac3 (by decide +kernel)) (applyLeaf 257 8 0x557c6eeaaaf7bd4f9b098080b6081889f1888b5ca335e49f341131aa939a5f6874b98db16614b1d62ad55daa949a5551ab40db089a8d98bed2c2d09700c32658d5b1a522b4c2c408c9ad95844db586c6866d616100d092c24d69bb19b109ac8012500d00a806403 (by decide +kernel))) (fork 226 (applyLeaf 1025 10 0x25785aaaa66d55559ac00d6420227858ab92a1a9299b41ceea4a4cda8e1790f60a3357ae9ff2530ec0f16f787cc7d6f4676266d356c5ff7a6c34546a3321d76f7bc9336a232d936db268716910dbd4962cb8c67608e613dcc8cb6282d2e612acf796663c06309534d05999599a54d956b (by decide +kernel)) (applyLeaf 96 7 0x39ddeeee91bbbbaaaa1b1d30260008ee1dceef38d493ac0e773bb971d6e09839e65586d8160a373a35a7708dc71a5ec0465191639d6e451be61ac5aceb70fb43b3ace0712761db81c9b00b73b860add8e614304567829d8972762049cb413b29db8e3223 (by decide +kernel))))
theorem q223 : D 21 39 [271] [37,268,100] := fork 331 (q199) (q222)
theorem q224 : D 21 39 [] [37,268,100] := fork 271 (q158) (q223)
private def bq237 : Block [37] [226,158,80,105,166,268,100] := ⟨.branch 45 (.branch 133 (.branch 27 (.leaf 513 9 0x1ae6929355550a614c0f066620143e352a544526548c876bcb2d430c53d9901518e06849206ebdea71340a349277b713d9a2cb55431c0d7ab4f66848d381af009a0a348e1a5f57b34b31a8118b5a7835232a40a3498694fc6890c450695a30232d1aa51abf1a098d68d3435a349860e3a63) (.leaf 513 10 0x1fe600984ee50a22004c1d980040134876447bde204732b8ecdef0358f78f468bb73b8e3c1e73a08d774f79bad0176e18d92f375bc78f4693a5bc8761cede7a378f46a0ce6f780d6f02ed22837bde37587a343632ad9044de3d1920d7bd57802c17688e6f2f1e6d08ec78536a976c096f2e5a928d79ded020b2f5a32b2f5a2758206a1b)) (.leaf 1026 10 0x9f1bdef7ae7cb5ef7bc3de7c30c081898f00f79e48b1a1affbde7bde3c79b245bde7bde5333de3de7a18078f78787bc8c986f7bde1bb370de060cf1e7bd656f1e7a1bc793b6f370defe379e87f276c5fdbde3c183261bc496a79e0a37bd0de570651fdbcea33219ef540c1bc88bf95efe378b063c48b7bdef025bd686f7a72dff7c9bc112d7c6f2e5af8de509874d423)) (.branch 114 (.branch 225 (.branch 200 (.leaf 513 9 0xa2daef6eaea8530f60e0556200bb94ea5449e2ac646f7989a8658a78b4a0f2c75b7097835b05bfff7a351b81e6f3c636aa8e78b7831bd2818d26bb9e2d1ad84eda0c5cc01303cd2e7556375e2d446dd2dd0ad2937325a4205314373b2abbc15a1b31c5e694e94694edddbcd04a6c564a64a6c5694ecacb) (.leaf 513 9 0x86adc82dd550a606c1ce1c588039c73a2a271faccf6a596f7fc53f5b9ce79658e46f09c2e6fd611b7bd3dc8de061b3d80ed490f3f5bf58f2098eb6a9d6c3c30e04c30d1c1863def2ecd6eefd69ecf6f5c5ad3958f0e06b0f35a324daeea56f78343b622834a564d299ab85a052d9cd31b6734a66286993)) (.leaf 513 9 0x13bf5bbbbba8530360e082600139dca95124719d79ed918b14fd6387a398e09dcf76ef7bc62c4accc68066e37b70acc9a6e0fd6e744337b4d334b3ba39a7eb70dec4750337bb20984cc6766344338862dcd2625652530e183868c6d2af76904da2b3576c306355ad4d2d5a4d02b6d862b6756d86910cbc3)) (.leaf 32 5 0xe7777777770ee7830071b1c01ce26eeeeee7771ce6b1dee46ee874183eee3b873b8eeeeee7370e77739c39e059598c7bbb9cd0db98ddc04dce26773b9eee6b5cf739b9fa4137bef5dd06e131c6694ea694d76b7036d6ffb5b96cab)), by decide +kernel⟩
theorem q237 : D 21 39 [37] [226,158,80,105,166,268,100] := (bq237).trace.sound _ _ (bq237).fact
theorem q241 : D 21 39 [37] [158,80,105,166,268,100] := fork 226 (q237) (fork 155 (applyLeaf 4097 13 0x27aa8fb9aeea144166c24d6004980d93001ef28df5aab9d4488e2d2bc82cce3b0628c28d028e0911ed4e6cd549c4c214d0ec3421e34a00c345230a34a13c65a862e76f7ae8b60d4512c32263c17468878d156b50f1853530a34a2358f143b443c68644def78a1d843c686098469bc09b6f1e21a788878d1e8878d0d2dbc7886f043c643c6f21e321e3434b6078b5e23 (by decide +kernel)) (applyLeaf 4097 13 0x129577542881a98788c20a60ef19c00452eebc55ad77122ebd5e87e18ee31831e232f4b106b1794c59770e1c4e8ddef09f59425b8291a7217b1dd3cf50e2d8b44c90ca59a19bcf5c5a26f0a45a24263c0f26810592f5bcb87972b0b7a329b113db442d69ddd0b230a1ac2c8d10cb70899a3633547885ad29bf6f0e29a8519aa125b8e41c638a641c663562f46844cc6ed3 (by decide +kernel)))
theorem q249 : D 21 39 [37] [80,105,166,268,100] := fork 158 (q241) (fork 265 (fork 139 (applyLeaf 1025 11 0x9d5d7abd70a2000e01dc523547ab1d0cf4ea24829357bce04d8a396c52307431d0c29acee848ef31cf78126e581bc0d4c0e0cdbd478e5b7703d5ef1cb69481c6bc05b7835300498a461fde72da2261de60cda8a36f18e6e77504ec0d4c94b0e468973481db910f16e019bde05ec84370ff6a761a05eb294de3e994a6f0ff612995b3 (by decide +kernel)) (applyLeaf 257 9 0x27bd501b773b374288f01c67360807bc912544f28d2c6e68f60cb4771c582980366b62960a1cf1ad81c2ec5369c3cde03865871c5bde26b69d4a6c716f79ada015817607d81771a3538b4533d14cc6c1237159a47bd06b0fb4eef33b78fcd0418f0d1a046eea4e6f13da979a83266b63261266d689ec58b (by decide +kernel))) (fork 155 (applyLeaf 1025 11 0x957ffef78cb6f42888098c08053cf465b3fe5dc49ef27180dff0a2c771a761c18278c53b51ef0e4a8c4f18a8a7678a5682cda0f3c3ab78e34ed0f18acfbd71a764f19ef7bdef0cc6ee2cd8706911bc495b78606a5618f25ad3de889b1e443d84059e5222de3d8de076c444da7384dd202d70f4d4d8b40fe64f18fe63f993c6864319c3 (by decide +kernel)) (applyLeaf 513 10 0x4a5dd7bd4288018583662010a469552a240fad04ad502d8a33d902765735dca108f3b91b1a0c4c0f3bb88cf6478bed5d7a33d8a8c4aa0437a3134219153d3398f20b0d10ac48569063648c06f230d024de787463933ca06f78e8d41068cc681d1980c7463a3301a1618d43 (by decide +kernel))))
private def bq260 : Block [80,37] [105,166,268,100] := ⟨.branch 442 (.branch 32 (.branch 121 (.leaf 1025 11 0x2aaf1aedef4f3321083c5802d8236c3ccc029d51c027886373bbba4b5a291f37a05987064c5412aaa88a218c5eb55cc93782a648f98f7651156e5e6fda21e0d4b837708f61bf687c3005b4ba303ede384d25c9a781c6f182c3fb43a9af3c1fcd0fe6f1886f17d683c611a055bde0fe683fb7bcbeb20ac07f67f5a1fd8fe620469813) (.leaf 513 10 0x94f13daa86b610a0d983db01ac0e31466011e50f1827b01229da552f9828ff61b3058c8420aa5381530a105a4196a2edd3c7fb5d40156405bc7094d74426f4086202dc38371ef14dfc6bb70b06ebcf784edcae79259968cb8be68be68224d960c966e5f30b0685831ad97cc0276a0ecb1)) (.leaf 1025 10 0x255770b6ec2980184633c71c4d6008a86f4445bb6ec02454b5516bce54b745400d45ef5c505555dc0f9a2bf44fb4a8cb2801a269da0f9aa9b43e652dda541536aa8a969e0dce1346e9a46315addcec6e9b2aa1c4d7665306ce26ee13412a2d1cda8713456b728db9cca36083716b7720d8d833beb)) (.branch 225 (.branch 265 (.leaf 4097 13 0x27775ef7bc952c8420b86156b0170c249607bb0952c03b93d13032013978375aee8851a8a42e3156b47aa852ad4146aede7bd4024c395314f79e0e96a968992171a8065a201b0a8a41b6e0a06a81e91a1a630a02568f48c8fad2205bc3c0b8683de049639b34f79e9024d01258f02e1bc781b99cd99cd99f25bcefed0371a0736609360496f2467ee60) (.leaf 513 10 0x97bdef54e36428846b7c0361ad90e36014f2ea80487e6f00da917da8a419a144764423504a7abde035a23f348963fb20934ca6a483347a3cb014ce6bb40d64782adce03586bb2a98d8de439623342968ed63c4c6808350f189c5db257b224188668eb69d783237143c658b7241842d15edc0b1840c216129a0ad9660)) (.leaf 257 9 0x4aaaabcdac21058c02ac1361198052fa2d6f4024356abfff12b7714656a0f60b5bfe02611320aa186af50bda2888d035ba586a4656a4596427345ec93eb1785ec2734276128d8caec1d621a344669ef78a4c58d27341032e343486ed119a571ab2930c37ee1a3426b14322e6586a560)), by decide +kernel⟩
theorem q260 : D 21 39 [80,37] [105,166,268,100] := (bq260).trace.sound _ _ (bq260).fact
theorem q261 : D 21 39 [37] [105,166,268,100] := fork 80 (q249) (q260)
private def bq274 : Block [105,37] [95,97,158,166,268,100] := ⟨.branch 400 (.branch 54 (.branch 228 (.branch 120 (.branch 169 (.leaf 513 10 0x970f9baa6735424b3480306e6e07300e20a5d309a1fb78e2598401a1b5a5479b4b0686a61dc3f6018c856f79470b0ee9a0ddcf51558b56287c63137149af5d065a208da23189493b5145b9c763483c6826d500da265bb93ad014ca06f448b70f0d3def0bcce28b2c98706f180dc91b425310f0d26435199a974d16cd03c33499349a33189a3) (.leaf 513 9 0x25555a4d50ba5a803132c20601200c14ab49a816885da200d1d1a495ade95d81440c11b579e386e8bb1556b55ea1fb2718abd2a1d9dc9ac4f402dd2de54e33960c5769e6eb47ec61b7bd486cf02b52c9a13b5eb54b4d518d2724863735e91695cde7ab7838c49d6f0adad5a9b9bdeb16f21dbc275b719edc69b8c923)) (.leaf 513 9 0x9555edf6ba14d350061f1852ce21601053d2fd8c4e62c42cc6d2200d169a77498c7719985e296109a8728f7bd6ad36b1e98e1269a66f7bde8f7a925a20937ae36f05a6a5a68b6de72a1928c44b49b7bd7244b4c06f3e0add40cd2ddbca885a8d8de40349e6f371bcf1e5137bc1ad7edef40b559347d6e144dc2cee169c2c8fb)) (.leaf 513 9 0x4a566f5d563542806a00c33302d8618088295d30d2637891006f1b9a7b35e55c8061ef78f787d8728f2e56a2f6f569b1034031f4de5508de94da16b7974cf0c1069149931aa931bc7f688b8f2d5aca6a30984d1b5a219e3cc66941adef45f693ad0398d4688beccd6a226cd6f797daa7585f6866b6a32d4699ac99b)) (.leaf 4097 13 0x4f7bde3bc6f545b1029000c1b9b1e0041ef3cf1a4378242001a1de34f7bd777067b0f45841e46045183b9454bd2d484899c61cc85ec32b34a83bdba56d681d1ba31734a0ab65a063ca8df1a10ab7ae5e41260ac9a5ebaf186b474d6af395350305a300b4aaa13eb444268b1ed1e09a40f931805a090b360b513eb7a5a16a33e682bab360b26c168d80c4a03)) (.branch 101 (.leaf 4097 12 0x2278d789e37775c099415000c3f760ee6700414f5db1187b1a47f322001a7bcee9ddd18d3081fb0f8601fb798bb1d5455665bde7aee3d465e1b4616def1f7695510d988a5bcac6de7a8d8d21eb44d4d2f7844da42c690b1b8095a5eb555da79769d681bb890f5b4b3079339c42c69aecbdda9735ae333cbb7882a3650ec7298ba345c668b8cca8dbcbb0280d1d3) (.leaf 513 9 0x13b89da686f8fb3859054019698ecce840c396c41dce4d0c35682200d215b7d9f6deaf1ab00894c1032518f14574b3748aa9a4d5a7754e751141a65b3b9d596d09da4810c21349f995c3596dcdf69443139876dcdf6856d5421367b54c067a6b7da08cad2b35ccc3d345ab15390b4150b08cdb)), by decide +kernel⟩
theorem q274 : D 21 39 [105,37] [95,97,158,166,268,100] := (bq274).trace.sound _ _ (bq274).fact
theorem q278 : D 21 39 [105,37] [97,158,166,268,100] := fork 95 (q274) (fork 136 (applyLeaf 1025 10 0x4baf7ba2d777705400c00e3882eee7458bab4a58e781cc801b9186e0f55210c385d378f015bd5969e8e5186f5011a46568332c468c33c7860398baf785d3082d6296f5076555aa78d10cdcf270f0690a653b298b75cdbbb24d2a8b5dc8cc6c833debba3c1a7a4c66911a06988cc6f03dac737a78353fdaaf8d04d349a64f36e1a44193cd293 (by decide +kernel)) (applyLeaf 513 9 0x11153575b55427a6a00d3ad80888108ce688f4c401a22ac277486613ad83ca8c12d3933d105e4c6f012de5f9b873d5ebfe3bbb9452cdade7f6f7a09b853de0331f1b94aad5ab21b925b28eda40b0f355e43e352f37996d40da17b1181baf7aa75bb9edab79b82bb61372bb613491618b9f3 (by decide +kernel)))
theorem q286 : D 21 39 [105,37] [158,166,268,100] := fork 97 (q278) (fork 155 (fork 225 (applyLeaf 4097 12 0x12a802de9c90dbde11d76a0018219dda823024188295005890d8f3c3aec4003491ed543def314b0022f78801a5a43528ec671ba8ebb4520d02d986ad1f035058627744aa543295c1ba796d0258cd98089a71276b57bc1ecc5c9bad2356ac69f068c7a5ae4658dc044cb843313b5b803b5cee8dcfcedc52ec71963773a4ed6eea3ed3f3b414bb582694bb58269541819353f3 (by decide +kernel)) (applyLeaf 4097 12 0x155554e4dbd091335000c1038cca59a3f303f31052a3f31c9b1e444cc40034912d543c97698011ea52789aaa7618ad74899a1cd6f3599a753b98a33def12900b4636ee3b2de682def29a68b3986631c512034896f28b61cd96d5865bc8a4b6d30c33e765173678480d15630a967bd7a869e1736f12db57af1b3d229a9d737bdf09a0711af1b1c46670d78da521656fb (by decide +kernel))) (fork 273 (applyLeaf 4097 12 0x1295ef7bfef094835000c40e642d96082dedd94bb020b10452124dc59000d12d96e92ec3bb95c1840e6bf2d0e3a7b37104c81abbbb81eda5b8b1d45221bba872504ca4195d4c1b923da0336923169d24f34801b08cdab2cd5b4da810b6e46f7bc0c19833119b4af7ae49e691eda5de4bda1776220b6861b7b923293cd1f33799b1a3c82dbc4b20b650cdb45a3e6660d3 (by decide +kernel)) (applyLeaf 513 9 0x27bcbde7bde8506d4018536785364d70060803078f41b2066253b51006f1e536a126b42460a6dacd1e8441b4141b2cb2bcb2c7d692a63af0b3650497d9359e906cb59a1234995ae7d60a9a418d2a9da2aee6a32b3acd2ab5984a44b440662b8b4776a2995aa3da0a6db8d3eb53b4896536923 (by decide +kernel))))
private def bq299 : Block [158,105,37] [166,268,100] := ⟨.branch 34 (.branch 265 (.branch 334 (.leaf 16385 14 0x25dd7bdeaa151b9a800188ceb00b6c4c1d80414af2ee928dcc4000d29ae8de77551724c233ac04f6d30760cc593a6de52db144eb231e7bde1211a58a4d039cd8350cf7a7953450a2337bde1a69aa75cd5dcf7bdea5be1815598a9c1b54175bce8c7591a852c92969224cd0a94d7752df0d92a65c677b55f89a1876dd1528d2a2b8b5be1a4ee5a640da08896a2a5379d1a4ee58a94c57170c63) (.leaf 513 9 0x275ebbbaa8536d401801984b6010772ee775e7936c401a773957bd19580736c467f62d342263b8988c5551c3471b039d5cd502dc656ee2606e1833ceb96988d3af7bd245801edef2c35ccae78ca637bde586920d3def54916ce67b299dda358e06f79b98a906a13f34120d5544ce4d42328340c6673933)) (.branch 147 (.leaf 257 8 0x957336ee5428cd4030758380411635d3b873c4034a3ed2aaeacf092c0d640d89817b3367ba31e6b625059919a318a5872bdebade596873763c22d46dbcee52d5e4c2b306d4d15469c372b3086d21ece44c54a5964e90b4acd1c945bcea2d2cb50c6aacd070d65a2cd65a59653b) (.leaf 513 9 0x2525b4ced5542036a00c5ab04020896d533b2897eb200d2a9554fd61140c2ad0503006c24cb12920ceccec255d44280232bb01b639a2766aaa375a65a213695993930f4c46d06adc8163caf72a593c816e6bb73de7205a246f7ab4a26a1e69bcd0816a26816796a268c8cce3))) (.branch 265 (.branch 81 (.leaf 513 9 0x4aaf2b350141b5006029820c4363c78829547bca80d90069414d339fde2f3eb00a6019ab1885af3ddc44c062bd00b0b5a56580e2c9545127b5542b553b4c0697af859603d23b510de4e80ca037965bce8d0b5a79ef19b09cd205aaa1a87343262523577071939a5a379e4d1e326dc63263e6cf6968ca63) (.leaf 65537 17 0x13def7aa808005dad85806c1d603100f780cedbdeb8a02d46814f780ceda3956b220019db02ed6cc710c0b1ab292e099788d3fcc552056d0604810f597717c5dbde3c4778d547d94dd250c3469fe69e0ff3680fb29803fcc69c035a998a1a5809896026f7a1d13686286de780d1fb43eca6f3def34ff3547f9b782b34c42c036f0acd3214e5b1f653455ce68d6d0d014ff67f99614ff6159a67f9968ab9cc55193)) (.leaf 4097 12 0x2777775402a001810cc010c1e220e2356eeee3de51c64400373b9ca4ad7a409e0c23d68dcc30d93d5ea39a8d8eebc28232b6d95db012ae3877555496ba92b71d29da3f8d053167d0da8da270cd45d6aa8ac47f1a90d5ae55ec4629a70ead92a3b37782168451a4642d2b14c9d5b51df6e7df6e0c85a803321686ad401a3ab662ab)), by decide +kernel⟩
theorem q299 : D 21 39 [158,105,37] [166,268,100] := (bq299).trace.sound _ _ (bq299).fact
theorem q300 : D 21 39 [105,37] [166,268,100] := fork 158 (q286) (q299)
theorem q301 : D 21 39 [37] [166,268,100] := fork 105 (q261) (q300)
private def bq312 : Block [166,37] [97,202,102,268,100] := ⟨.branch 334 (.branch 274 (.branch 336 (.leaf 4097 12 0x95ef7abdc91a85754c302fd8026c071003ad4f29c91bc0e6dd531a3aa634dfcd5d2daf7a87658e54c617ede005f623b2d54c600eb7826355e11bba5be63d530de17e61d1666f03de072d735b8cb35ef0f5686f2f7357bde7a568636edef78f22066e6c3c4966f1e7634862f4acc74def3c86595a1a2206f3de87f681a4de690c4f46469220631d6f43fb783c0b3de05a31d6671b) (.leaf 513 9 0x4aaaac66a1ddd5562000d88e0a7298cd155b71d56d315a63b761b75e10b12ad8ed808d9c1ecf0db755b09490db23aaad1dd8520444b7945923aadc01906def289652ad9dda836f2a21610d0d76c08d44b3ab555a54af60d9a25ae16902d109ca6816ae5628aca05fda8902cbfb)) (.leaf 1025 10 0x2555556dbb85549aae62003558829e52b6d10ed365a2a934b5349ddd012c3659d564b301c529904dea930f2c95003521d8d9626c9a4ad83cabb090d569cf45d568d56bbbba8adb495b1dcdd66c9baac79686ab44e6e845db5c576a256d515a2859217ede1aade662edbd2bede57dbce6378468cf8d1a57d950b)) (.branch 290 (.branch 169 (.leaf 1025 11 0x25d554d0321440b4c0318176018c100a4a328d0981a24699a55500d030b4c805d9c180ca12e9dd6ee8d030681a606859b0bc0ab40535806326cd10acf0b4d1496de338dd022de94681bceea5b1a278063226c90030dab79c10b4a352c32305960d99a9612d82899a7636ac46d5a0096d036ad1400c25b400cdab01) (.leaf 513 10 0x4aaaf795ed412ad95562002302bd8829150d4a66895561469349ddff015561730011a83db2a9956c956c94af7bc2f62217180ab550148c2918c2c6e6112389aaa285913983ccaaaa28ceca06a9c8c43da40a69451b1d981e6946c2d609cd1e2c3c590f60105087b278b01)) (.leaf 257 8 0x2555552361553b1002204629e52eb4529a2b2d2cb495412532760226c82356583d89b4a5dc11ab2c528d26b0725300f666c3369ac71bbba2bad2937aaea87b4e68b98a62c8984525a1b6a51a4a60db21165cd0e56da8736320e592b5136688437869b3396929973443)), by decide +kernel⟩
theorem q312 : D 21 39 [166,37] [97,202,102,268,100] := (bq312).trace.sound _ _ (bq312).fact
theorem q316 : D 21 39 [166,37] [202,102,268,100] := fork 97 (q312) (fork 121 (applyLeaf 1025 10 0x25dd5cacec85537b0816401993762cec229841da9ef3b596260795a2453493b7aa299645229902cf7a67b4541daf2b0f78fed2a308c537b494b0791560520ed09d917da2c8b459b5747d65322d228b1d0414362daa9db537b4f24626225a52c5d3557d9421a32994b534163503d912d74b9abfcdc0f4d5a6e7b34d9a5699533 (by decide +kernel)) (applyLeaf 1025 10 0x9775ef290eee9b1878b0a2c43d82fcc705228b2819af6282c8a4dc7651a43da28b7bc0e1b2cca343def03b28c5db23c5bd5ef41cd8b487b70205db3c589837511d9468fb6abc7c652ed9b2d28f7958d26d91676f15da5eb4abb4e43668653415b9cad2bad5df6a57311b4de526d379056afab782b9a62de8db4c5a415858d67b (by decide +kernel)))
theorem q320 : D 21 39 [166,37] [102,268,100] := fork 202 (q316) (fork 161 (applyLeaf 16386 14 0x79ef7bdef7bd5e3ff4b95ad1b616c329eccf0f466479f07fcf7bdef7a882cfe972bf9f4b95bcf4f4e49bd7fc251b3ef5395bd27a59ef7bcf8aa0de972b0f2bde2a937bde68c31ef972da43cc19ab4f4593762d41f7a014c53a3d8366782ebde68d5bde7fef15558464fe3cf5f9598d2cffd2d6b34898148efef0ef8d5ef7a172cf4b5da1a258f306cdef578aac6f7a5aedef7479bc111ed8b26f20a9b164de5a55843ad3a73 (by decide +kernel)) (applyLeaf 4097 12 0x4f5ddd55076f787bdea8461d43092b715f3092b0ea18af8c1ef22496bdef0afb7a83b78f57c6f3c6dcda85bcf7bc492c3a8657c6750c45076db6c07567b6db0ea33ca3a863cf8ac7a2c18afb0db9ba8301d461e78ea183def1eaf8def0f78f4750def11e0ea31d46f7b076cf7924b41d68b06f01d46f7857dbca57c67af8b78ccd897c5a0eb1e0afb79ef45837815f6be2de57cd7c5a5f16507b (by decide +kernel)))
private def bq331 : Block [102,166,37] [268,100] := ⟨.branch 97 (.branch 334 (.branch 155 (.leaf 16385 14 0x955555094000c40088292ac6d2ac6d10295636a9d32ac6d548500032a7580a5563608001955e104b49ad314000d07ccc37067bd4a9d604f3c4ae6f544000d1f3637a5a22ab7a28d354ed83525e5b9521e8b0941a728f19e66cbd385ed76262f89ae7bc98bb5485da40d5bd42eda1477834a93176903569df9681039bbf2c40e66e2377e5a40d597e5b) (.leaf 26 5 0x39dce46eeeeee1ce6b10c8e0e01c77771db8e38ee3ffeee738735a1a5b83b9d4c03bbaee198e6b3eeebbb9580e71cb8772e73ab9adc66e77707395bcea6b79ddca3b719b9533702dc3373bb8edc76e6b706b3b5b8ec9b)) (.leaf 513 9 0x25555542500612580110524c34986e23340a54b557bb90a00c92d04b0530ca518155501378b6c50068a4d2a9b1812ed504b24b4a14a96bde22b5500690a4d41452dd2c38d52ed401a544936406205abf61b5a5731401a02935157352ae655cc8a4cd73)) (.branch 29 (.branch 95 (.leaf 513 9 0x4eeeee95296128030d8c0293020ee41b646bb205c9a6bba498782803711b0a3c2ce66c0eeee2a0a00d16daa13cc084bb57742a756ba93195006a8e181ec90b325e2d7bd3cde753491d342d34bb269a5335ebb688cc49069653440cb4d502d3d9a0bed56d38355b4866256aab) (.leaf 257 8 0x27777777141500c7023b736003b9ce022291d9cd810500d080e6c08b18d355434c500d1d903d01635d076bcf428bda7bcb59500d28f790c64efccb586b521a746f390a6e8d5a534a5a4f6e3ed5da31625569516b5436afcd056d35a76d35a4d659b)) (.leaf 513 9 0x9ef783446784a00c11050b107a2785132051559b1a0414019c1ad7a8abcc094eea0ab1401a5d9ef015640f7891bd96cf2dca14156f28e995006af014d485d9cf7db7925aee74b3cb3cf0e318b074d7965a563776f346f6257b4eb552b7874d7a85bd176f0316b76f35b5bb4ac605ba4b)), by decide +kernel⟩
theorem q331 : D 21 39 [102,166,37] [268,100] := (bq331).trace.sound _ _ (bq331).fact
theorem q332 : D 21 39 [166,37] [268,100] := fork 102 (q320) (q331)
theorem q333 : D 21 39 [37] [268,100] := fork 166 (q301) (q332)
theorem q334 : D 21 39 [] [268,100] := fork 37 (q224) (q333)
private def bq345 : Block [268] [334,337,114,26,161,158,100] := ⟨.branch 271 (.branch 34 (.branch 157 (.branch 32 (.leaf 4097 12 0x4aff927b55518f6b42353c26c3e626cb10e18023d8468c4457bcf7bc235aa93c269729646c6f7927b7bdef40cd2ed3f6b41b5a03de97a584dc3c4e94dbd5b46aaaaa2cda2197a730cae52b635476af034e86a18135bc09197eb412513531db3835dcda60018a2b2bd628289aabb322819af58ebcd005135000d435db4144d228ad1d798a2b0295000c08a80064003) (.leaf 257 8 0x4affbd0fd777776658a4c20c44138f01b3d0995129d49bceaec24d096552e676f4718e950ee50de39740c55965aa54d5549aa33bbb954b9a3d6e0cf6d288b216e70f68ed0464dd29badad310c159fb7281dab731cd6c796801da806a1cda076a86b4796029500c08a806403)) (.leaf 4098 12 0x7bfffffffffdef792abffdef45f6ba1603ab0b1187c110b1e7c7ffeffdff03d7f7bde7a2fb7906c37a5fb79fffbccb0de69560ead362673adef0ffbc0ea6f2b7689e31e5306e00edea8ed57b4fb787863b74f106b794d5bcf94475bcf08db2cb6f7c79ef6956f7b72b39d67d18d864b1ef079379b018f0a46ebcc70e67802737a001bde1d79bc1e4de78a0376263873140607bcf7a00181e3de80064003)) (.leaf 16385 14 0x2775ef5349a8555545ac212584ae3444791c07bb2a9549563ca68655d369edee3551c0587aa0134ae9b5e3373208d06ffbc72c51945ad30d7b471fb7fd3c7661a37aaa76341fcb2bdefbdef17d0d56ec695ef1058c0dab571da452cedbccc46f7b938dae5623653449187894869b80622f5b6e01a6199909cf28b50dc03418d348634de5163d2ac62f6062ac5e7bd0d7b783ca2cf7945a794590d7b)) (.branch 37 (.leaf 513 9 0x13debbaabbac45a9f9b04c4330ccc1c04d88f0ee606f7ae796a49f9a5b8caf7aa94eb6a86678f05320b496c5cc42649b479b79bed2954136e309dbc72d392c18bd958d2f5bcc0d815b8a6d29da789d256b434cf1cb0eb2cb22b1bca7623dea76f1cb01e046a214ed23c6a8032cb40b2dc6ca803022a00c803) (.leaf 513 9 0x2366aabaa75a87a45bd24622d8d985cc04410aaa97a3db8d2d865eab8e1abb944d516ce51d510dd06c74de3f5a72b45cd7976c34d50b6c32f5cea51e9a026c16f3aed871af39b565b4f1c426f243374b1e1764963262969461e9bce562395a00de1760036d44395a436d436e00c36c04a803022a00c803)), by decide +kernel⟩
theorem q345 : D 21 39 [268] [334,337,114,26,161,158,100] := (bq345).trace.sound _ _ (bq345).fact
theorem q349 : D 21 39 [268] [337,114,26,161,158,100] := fork 334 (q345) (fork 270 (applyLeaf 4097 12 0x255d5555556911870ec41c6e03934f12215dd5e468d54a46b4bab32e91f355c97432de353666794122d714c39a7c19b4bf6d54eeac8375661e96755e9dc87ad2e134bc2a5ae55ac4b4694f274b46ee20deb1844dbc730a166a2c463617234d40c78e6b3eb2e46392d2d1a00d40d0a0e9356a061a81bc732120f1cd39a81889b077b1d269a818e933c73 (by decide +kernel)) (applyLeaf 4097 12 0x12aeebdef7aeaaaacd8856c40960aac1ca6f38904a343baa83d9bba94b96ce2c0c1ad42cbaab4791bde4a54d6a7f6c83d41198ab14e45a5e15aa073486eb2ac88dc3192470d740e69484ad30d348892d3476237b48a8a69abb6344489a3a342b643ed4566d5a4d8225cb405128d022b36ed8d84b624b960105276c60943276c644a3 (by decide +kernel)))
private def bq360 : Block [337,268] [114,26,161,158,100] := ⟨.branch 103 (.branch 208 (.branch 313 (.branch 115 (.leaf 4098 12 0x1e57bdefffdef7af7aaf8be6221b0805bc14263c110f7ffff78721bc1a4d2ce0d2be0c0c9bdef2ac6bfef54e84d510d9e07882ed0beb79420de6ef6f5ef190b4e84de022602268f4def0686bdef2ca379739bcf79ad346a0fe018ccadbcf1e57bce6ad7c18f1ad6870c64b6370c514de6ef63d46416422b1673568bab138193819c8328a6f2902b9847a864c9c0c84326b88435e769381884350cb) (.leaf 257 8 0x27757575757776169f6223011071dc87b7446513344cdcec2d2f0c460d7bd7750ed03c1ec84b1e3402d3c56daa8d5b9e1a233d527571eb4499fb79489a06ce1bba5b43d3cee5d69ef0c1198b490373d6acd3f638c345e68392eb517597598b456f7a9011ef3e6483e67cce9995a5d651b)) (.leaf 513 9 0x4eeeeebd555562361ec3fb0cec7c403852f3545e68a4d88cb11b9dc8ca979bde4b6eeea1eddcfec1f607871904d1c81b7395a7bc5d6496bc5b91842d730b730b518b51eda6d34a0f629988f691293d9bed8825a3d9a3db408decc40f6c0a429a08533db3db4800250200d0a00c803)) (.leaf 1025 10 0x255ef7aeeeaaecd5ef83d85b30f56f017605303ac043104cd076b7bdea241a265a5316f3de265f96abd553e2def2d9900f9a9316845690f354bda974471a4f221bc2918dcd22997669686e7bc8a712b156e69c456b0914de267b44c3a67eb0bcc5566d235e46344d52acc84154de461400d0034a0089006408035006801a4019803)) (.branch 208 (.leaf 513 9 0x12ae5af7aeeeebd777765b0f4c1f3080db04b0733fb710ff915bcaede955a92625e34b359ea456f790a1da9e99e0e603d9ef4578de3f9a6c34f7978ddd5cd9ac2864a6ddd4f3805a0d6cd69d0cb402dd2f181d529ab44e32db81ed3d58e1a6e2f181de32dbb8996d78cf4d3a1188ac0448864e110d10d08cf06910cbc3) (.leaf 1025 10 0x4aabd55555400c42589cb0bd8263782d3155a84ced610eee2f9bd24da3231400d2df31b4dbe6942de90884d5e4177285897cd2426a8e35773a97cd3cbba6ad97cd856200d212d3a9eec5003487232080344b4655b356c5006f7b1cc15595401bc2f61063985003400d28022401921006a801a401a00d003)), by decide +kernel⟩
theorem q360 : D 21 39 [337,268] [114,26,161,158,100] := (bq360).trace.sound _ _ (bq360).fact
theorem q361 : D 21 39 [268] [114,26,161,158,100] := fork 337 (q349) (q360)
theorem q369 : D 21 39 [268] [26,161,158,100] := fork 114 (q361) (fork 221 (fork 169 (applyLeaf 4098 12 0xf3def7be001abaaa7ad57561b0051040f6de3def3def78993552986de80063c37d92e993cb79e67b694f581335be3de01ed9343784636cdcdfdef7bfe1eadf85bcf48868b0c5559b2bfbde78694c1bc37fe112defbd0b6e0018f0ee33def7bd16dbc80065116f3cf0d06f2d83131db794419e13cdaadef113f6f05b6836de4791c5928310e3dbcf7a001bc12835b06f2506b60de5b065283 (by decide +kernel)) (applyLeaf 513 9 0x2555775ef7bdd8cbd396000231e13590f1a2a775e256f288a6a00c4abcf518ec0929298c768a6af6849b6baa8f58932b4a1669409b6521eb0f5a00c428c58e5a48d200c73694666948c47761d990e5176a3915b8e6d29c7665c61285a523574b4171a91a5c6a46948cae3 (by decide +kernel))) (fork 42 (applyLeaf 1025 10 0x4aabbbaf7bdef7bdedc2c0057605d83c206d1325914d754736f79e0719400c4576aee79ef5a0c03847346f678df68472abde2834400ddc5765a99e868eb66006285ed038dcbb30209aa219ab3ec5cb62e3275a6fda375909176682a6b5a1191a7e3375aa90f4ccf603cc375a5552d03cb379ae5b379a3799913 (by decide +kernel)) (applyLeaf 4097 12 0x4aaaf7bd755e26400247ec00bb6889dab28f6e380d5ca3da5343cd400311f56a670d2a801150a3d930b420a969e94da2d0bc9b5a5cd35a31f660019ef1bb6354d153b2c20c0c59a73a6a0628a4c72d9a0371e3b463ec84ee640682734435113e6e184cce1a7495fda2930f194b4c02d5d61a2196d805a666d389a60164ffb (by decide +kernel))))
private def bq382 : Block [26,268] [221,161,158,100] := ⟨.branch 273 (.branch 334 (.branch 37 (.leaf 4098 12 0xf07bdef7bdeaf7aafa7e6f0f084d8ab30f7300c0c4006cf3c79ef792437bc95226e20c48d9e5ba6f272b7bdef2960984426cf1ef49401a9c41943e6fffde555fdbc822357fc7cdbdef0bc6a91b02a5bcf7831b789d9bc988df3583cf7894bfbd779bcf8ec313367fdef2697f2d8b1ef8ed37a3437c3df3c4bffc0ee6764def2c57f3cb15a876d8ec309e25bca69d601dad4f14de78a643b3) (.leaf 16386 15 0x3c1e6095fffffbde1ef1aaaccaad83c0202c42731840cf8f03cf026863f5dbff3ef78f1aaacd46b1e34d6c929b7dff13dcc68eb1d5e7f120963de0202c1343f8ff801c3f886861d51bc351afff278cde86bc6f154d61e3a6f3fff0202c01eb5dfffe1880de140cde520561598136242321bc60432b0ac78e9bc4432c106b111adef7fc3101a3102cf9e2c298ac2b23e78f1d353e41c585ba7f1880d3c4cc3ffc203d856763e3c74deffc66d9804317ff8ef3b78ef3b110cb)) (.leaf 4098 13 0xf079e49bdeffbd7bd7bc86ecbc96f0f1e35360278f78129bdf7bff78a09bde8df99e4376f1ef93f99ef79e7bc5ff6f3fff03137bc51ef189b787957ff9241ba8a819ff7968d98359ef80f9ababde1d2b7839ede7a01563c968765845e663160f28bc5a9ff5bc7878edea03c9bc80063c68860f26f35ab008e22de1e0f26077b079379000c7bce1cc03c1ef080067a00180f)) (.branch 379 (.branch 167 (.branch 315 (.leaf 513 9 0x41643557bd77774e3591a104462a63c1c27895e356bba719d38d3433ccf6f1b1a929b0de7a1e2a089915bc14cc867971aae6d3560b4b66a046a126cc6ee19d839a616970f35c0ed3533d369b0483adcb5688ecd38d8f18988c4c4652d800a22c710627bc903c3441a51b4aec9d4c351b4836988c9e3) (.leaf 257 9 0x82796aabdef7bde37664b04484c01e1239ef0cdbd46ecf1bb44e5467fd3cbc6862ee136a2a05ad0ead464d5043191bde6a6902341ad5e4c6416b410694a0e6f19b1bb3930488d0d112da46ec0cc8fcc472624980082123f30011823f3102504c2413)) (.leaf 257 8 0x20a7b75ef7bd561aa2b5db708016009321d4a51db77528adb989c5a4baddc8dac216e28f5a3d656d4564ad1b9ba90d53894b492b4ee4ece095a2169739662c7acaa6e2c139d4c5a25363c31eb26e626e636b001dc7513ba4b24983895a6e66e692c095bb9b9a6e6493)) (.leaf 513 10 0x20f3e1abbbbaba94acadb04461602424a50e4def48364a5665b1196c96643769ef7a321a500ad457911d886d0fb6a2db570f19ef4ae692557bde1a1a0c1a520f581ac1a64cb3418242eb472b4440b440b08d8900623fd88db00016107848035e005112024018803)), by decide +kernel⟩
theorem q382 : D 21 39 [26,268] [221,161,158,100] := (bq382).trace.sound _ _ (bq382).fact
theorem q390 : D 21 39 [26,268] [161,158,100] := fork 221 (q382) (fork 334 (fork 332 (fork 37 (applyLeaf 1025 11 0x412c2ddd7bd5552b160e2034602139797a7724a7b472401bdebba2c4d14f60356ee20699c0541bc82c6804b4e9e8b0b0f6ca7758b06165a5ef06cc53d8ee663993563c7e305ede21cde2a0c78978806f796161d865098e56119b8306bc25d811316f1a06f7879e2a2de1ef788731736f3de340c5a30b4678a8b45cda21cc032b432b22868b9b146b (by decide +kernel)) (applyLeaf 257 9 0x20aaaa11b333b2658222db110272abb951cced1c9a1abb811a748560b9931a238c9856d0f32071a09340c6e70cb175a26d64467388ad0c18b99b59958ee7448def39311ceebc52619d9f584d8d5bbb8306044a68fad07850d293404dbde8bd8f3de2bb43a678a8d179a2ab004b412c9968bcc513 (by decide +kernel))) (applyLeaf 4097 13 0x82af7aaa6fa6a944ec10444842aede74f7705134900d92ecb479c908de15a6a432328bb2c37ac428686f59ef02d5bc82c5b85198bdda10a1bc5b369e9772f530deb27804d8d45a1d83473ed0e6190a1990186f590a1a14a32a5b424a6ee65e604dc625c5d762408e3201b5c730c855124d801de68baec890ef32cb36b631000c6eec008a40034029000c4003 (by decide +kernel))) (applyLeaf 4097 13 0x83d755ef57abde9fe608207909cbbbaf090375ef254168e492cd090b5394602604f1ba09e345dc8481889daee13c6e1463555dd35bb1cee1ec6ab8a71a173b12833c9b26331283543d2dce0383270b01143489f0dc7c8620b7645560356485a2c84296cd64c2b3b4047c86841c320ddb33eb1f2188cfade10361207c86833eb0ddb4f90c376c1722b (by decide +kernel)))
theorem q391 : D 21 39 [268] [161,158,100] := fork 26 (q369) (q390)
private def bq402 : Block [161,268] [166,158,100] := ⟨.branch 229 (.branch 221 (.branch 95 (.leaf 16385 14 0x9dc8076dfeb75555d7bd17d6ba0d8403b1c06f0d040cb1e3b9cea16b7bd123d919bdba2facf45f5b93f66c0ab278e1a35359ad10767119b807d0db5561683123d910560f2479b7facedfeb014ec4265da9a2569bfd67877402f69c4661e1c01d65132ae403625715b98878cb0c8d1f7461f43029d9ddcd4e34dfeb12636dc4cbb00ade73771d117695cb69dce38e187737fad323cddd5cb670ae66ee6ff5a647985bed201b) (.leaf 257 8 0x253e6eeee40d5d7bd77ac98040c1d8f35e660c0234e2bb979840eddc9d39a436e10c25dccad283402d726d88adc45cd2baccac4356ee826bacc0c6ec273941a226e11d8cac81a5cd718971031562e345961cd0d95d6169598989bba133c0ee9cdef1506ab4d3d05ccb187559a776ab6d00eddda16ddda77644b)) (.branch 137 (.leaf 4098 12 0xf2aabde35ed5d57a83b57cb0fb1801030dc31bf60751bcf14f55ef7bcbcf3d41da1766f3de05cde7bde5f16f2f8b53ec60f7614373e2df35561e2846f1785fcd4d9f3c675bde78b6f1f1f7a797c5af0b4bd6ac4fe111d8c2b2ed378a118f3dff7871dbcbdcc787f31d663c9c9bcf1ccf1f240b78a11bc24983e5ee68fa6337bd7d1a7fcf15c319163e6b96f2a2bf823b68f6f3c3e4d5158dacde73864643) (.leaf 4097 12 0x9ff7aab08b777757bd52daad58768c23e8c3fedc01fb4f11143787fda3b9793d52da43bed7f183a95a9bcad4d18998df1b27bcc3c54ad2043e8c7fdaf3f833fd604960492b535dd64e3832cdc54ac1ce8ffb717c98e178d899b1332bbbb4b382f967156e178c7fdb8029b370af8ced1a7dc6eea45dcc24f64431a9b35e9a2d368348551bee31f71a6d064983))) (.branch 378 (.leaf 25 5 0x1ceeeeeeeeeeeeeeee76933e011b871c772777382dd7739db8adddc72ee74b6eeeee76308dc38db9d4c5639c8d6ddd4d0cef8739c76e2b770666308dc3bbe39cdd7fa189b8713772b1dc7337707773370e560dbbbbaefbbc10dce86e26e06d0ddd0dc561b8b) (.leaf 1025 10 0x12aaaaeeabba44d6f3100b5834cc8657301031c5236da54346ea9d22695f6912a52eccbe6061d679c2c346126da5e369b6c499cda96bdbc69210c248ee66db074d01a336da0360d199cd27722841a10c4bb239a5ec55b0169a2ad63d845966044db6836d965992495a4d581b6c50032cb60428019003)), by decide +kernel⟩
theorem q402 : D 21 39 [161,268] [166,158,100] := (bq402).trace.sound _ _ (bq402).fact
theorem q412 : D 21 39 [161,268] [158,100] := fork 166 (q402) (fork 226 (fork 208 (fork 37 (applyLeaf 1025 10 0x12aaa953555553bb0e960c18123102f6114a6b3492a66bb7bc8934c4b47bb794276e4f1dda9126a3a3111869b6a59bedc953106c595b9ef632a2c47d31312d6b678c26106181dcd1b8de0ce6a34c312de1d58c9b4aac4b7bc416aeb441921551625758bb814eedc21634775059a625818c20b1a625ac96d2059b12c613625a67d930b (by decide +kernel)) (applyLeaf 257 8 0x95555ddc2a036030b9801b05638c03620a79e9d0d8cda4501bc86de28d47428c406806f78a30c8d7d854658d0184f00c66c49ac500d5d9c9ac2021a6855c6179e19b79ef500de1ecf66679e87b299b13331c5bb81ce2dc394b72463eddddc93582b08a5b9c5bb14dc1c59dc5a71647b (by decide +kernel))) (applyLeaf 513 9 0x9ef7aeea05aabd62d54998656024616b01f614307bcf1c9bba841965a93ed5b4d265ab8f3cd76263b50a30ef662860a193da6981369decdceac7962c52669c89609d607ac7960c631682c5853ad22c5bd08a1a75838d3ad62c0965aa5589544b4078b2d0965bcf66aa7962c1e4465969ecd0a358b0229ecc853 (by decide +kernel))) (fork 97 (applyLeaf 4097 12 0x4af7aaeaebd551b8c457602e605cc312c000bb0522cd68bf1b9215bbaa7cd5c91a7bd5e06a51cf3725556bc8ad90a30e48d2158387670ec1cf694576e5f8c58dc628dc68dcc5caca20c20341334cb4245c91828831e53923469961e0915d87a1437a3719c279c35bb918ac05dbd2cd80bb48aedca850d441809dd2cedc006368e6e5b2da39a68e64b93 (by decide +kernel)) (applyLeaf 9 3 0xe77777777bbbbbbbbbbe00209c773be713ba99fee38e1cf739b39cf8e259f71b38ef8eafef9c0073671ce3a1f1cee8dcf87077c3aef9c382dc396eedb9dce4dc0f73bbee1f3fdcd9f (by decide +kernel))))
theorem q413 : D 21 39 [268] [158,100] := fork 161 (q391) (q412)
private def bq424 : Block [158,268] [226,334,139,100] := ⟨.branch 103 (.branch 97 (.branch 203 (.leaf 4097 12 0x4aaaabdeaab3eb4c1b0000766014885aaa00c37d938343f2dc3f2d2cfad2100695775ef50ecc8858842d00183a4c5719dc9f2de26df62539ef3c534128ae37527cb5023834356d30d66fad55042dc749a66ad51f5a08034e4906f265b4175e6a46a02ecd24832245d9a65b28006c0ec010b0295000c08a80064003) (.leaf 16385 14 0x4aad90b555555b326933980004f0c0295d7899cde1d19bc26734b664d239ef5577500030af90c62e98ab0ce93ed6e2800189ef2502ca800182ab061081aeebc9f6b40b314d0b5ed79826d2139be0c4186f41e581153665a80018918046073419aad9ad0751ff1a47686e1da2c14000d3130d225ec07686a8001a6261876870003)) (.branch 37 (.leaf 128 7 0x39ddddddce37777773ba9310c49821824c4301c7739c8e71c5cdce34ddc273b97324c5cc132e6241829891b9b31ddddddddcb981c3ba4696b77110b47256e728c432ad0ed12ddd73054b1dc2db9b33e46dcd18112ce3416ee261a8b6e728dd1d60a0b73b90b028ddcd9b9b3253) (.leaf 1025 10 0x13def7bd2f33215496c50c021601a31107bc4f6f7bcf331e5219a54969e13d84261e4ee8a189ec171ab6deceb1ef43c3713f2c7942f6ae3c33b0c0f0e279a345bde3c5dc6069a2d5769e114d0cb6907602e693ade4249a7618f2a6767878cb641dbde3d0c6a49348acd1bd95d610b090769d2699c601ab43567e5a7499173))) (.branch 227 (.leaf 1025 10 0x2755dd55775f9bbab80c16188060fcc144f621307729550cda90b1ce034ee73ba1d6438586100da76e71158c75f9a69d8e405aaae5f9b859ac3365ef15d861b7703a84cde701aaf1dd8eedcb6eea4a18499a0c31976ea30d0eec7a3b37322d01250d47bd1b9a90d5629bd008c1e801a53f8c0026afa7fd900b) (.leaf 4098 12 0x79ef7bdef7aafffdf95bdef7f2b00422c22d67c036cf1e2486f7abcf7bef92c3c06dbcf075379ef7bcf001b6490c248699cc78b60eac8eacf1efcade80063cf7a6e0cf79f9581e0f01b600db780921c48322d69b83fa001bcf78cc98f0ac7f3f2b080063ef80db78cc987fef4b36f078603125dbde3c79b4b7bde852cf1b4b0f125dbcf7a001bc052b75b6f0a56eb6de75b6452b)), by decide +kernel⟩
theorem q424 : D 21 39 [158,268] [226,334,139,100] := (bq424).trace.sound _ _ (bq424).fact
theorem q432 : D 21 39 [158,268] [334,139,100] := fork 226 (q424) (fork 271 (fork 103 (applyLeaf 65537 16 0x4aaf7af7aab1283562506c3b83100026cc00a4f5d5ca341bde2520d2c4a0d257fb795557a51a0d43b8328ab612e11a47aaca92d9335b264db0d741a3c94f2c794c416c7e20d5e2419e1e72f2a06697b95bde129e582ae3740169ef457edbcf7a53cb143fd379cea994983196c58009b34bdcade4a79626b858bf530b5c5bc100c36f39d537bc0bf53790469bca0eeb4328f65260c5e8c5669671da411a68328f6a73aa69671d8cf1b462b3 (by decide +kernel)) (applyLeaf 4097 12 0x27bdef7bdeaf55e11a88f00f0084c4212def3cf7bdebc109aee6c24f1e553c04258b6b115dad9b0f4989e1e11c5fb2ea313b9e134ec6212d4ee6d043b914c6212d40e8616d69b8dce2f2b5d2ea31324b73a0b0ba8c08b69bba2bb0ea4c7c58bcadc107469d05bb81f1689d9b92ea68996c2158999aa2fda4dc689d981f1b4f8d9d05a4dc65923 (by decide +kernel))) (fork 166 (applyLeaf 257 8 0x25206b03555ef55506b061030bb021841d6914aa9dc0dae9db2a0d2954e46d2d34c2c8182ed818233031795246965894a5bca786425186930b50b2c8d8d0e64ed259623cd4c9d89cc2533c6f13692d2cb0224ce59004ed44565a59652cb27602769500c08a806403 (by decide +kernel)) (applyLeaf 32 5 0x39ddddddddddddddddd8b000038e3373bbbbb91bbba99d4dce39dddca6e5339998ea6263686159e6609b94c73bba58e833870760771d4c6dcf0ee775304c741998861cac396c0e833802b771c75b73959dd6cac073ba0c0e3ba0c83 (by decide +kernel))))
private def bq445 : Block [334,158,268] [139,100] := ⟨.branch 34 (.branch 121 (.branch 229 (.branch 103 (.leaf 257 9 0x2555d7bcc6dc14d54c6c9d6006ac32c088848d389daf780add3c98da473f7a59bd5ff1f1891897188993de8c6d05da2e312503186d6822a30233ba3e350b2c773a046176954e2365868b2c48c0d5a019c8c6d201893ad10d800b2d098d931b4806289d80414201940301) (.leaf 44 5 0x39dddddddddddddedddedd638382602c0ee73bb99bb85bc58eef6e7739ceb3871188b1b2723707b7458e777777745b839eee0998ddcf8a6eeee7b777777773da83016975677735baac73bbbd801eddc7f9dadd563ba181ce106e75d95b8add062bbb)) (.leaf 16 5 0x39dddd77775ddddddc96000071cf7aeeeee3859cef7285b9c4b3971d8d9f231c89802dc8639c73b90c0ff738e1370e399bbc7b9cf4f1c86056f230390c38700e4370e0e431c8601c1dc219d0c07)) (.branch 123 (.leaf 513 9 0x2555554aad56d5555620002293def797ac8e556d371a3de8032aacab6956c48c3b9a8267802ab4ca63af78b4da8034122dbdef07e6a24186cc1ade5562826a9494cd504c0d9969ad188500624409401a200c2d32803154cc020a50060a00c803) (.leaf 4 2 0x73b9ce773bbbbbb9000038e39ce39e9cef73839e0ee7838005cf1ce072073bbbbb9ee1c391739dce39053bb9ee78e7881ce5c21ee78eff039c1777273ddf4f))) (.branch 265 (.leaf 16385 15 0x4f7bd7543c67db75ef30b66003658a7f3042731e278f79ebb80d967bc8c9328a0f678f4a69e2bde14e5eb787a530f2a28c4273062b6f78c926f1ef1f3ad151463cf50e26cf79045303c2bde1e94def1e783826e8f6167902b69ef0a077dbc796582876ca8a32d60d0af0d7818563d29aaec62a28c48435d8078ef834264d61db5bc3b6b2270ca8a319b363de25a99e044e1bc0cd9b78f2a28c89c32a28ccd9b01) (.leaf 1025 11 0x2f7bd57bde1eb8ae68fe6604c22315560ccc55b0f1123de7bcf1e92168256873647f379ef3dea794a6378a1b7819991a60ecdcf7bc4445a19ac4ea9e8d63509ce7bc50da121d2dc66b088b4bbb20adbcee222de6b1889633582859cb61c37d888136a61b888b0090832206fb439989876445804142ef6488b01)), by decide +kernel⟩
theorem q445 : D 21 39 [334,158,268] [139,100] := (bq445).trace.sound _ _ (bq445).fact
theorem q446 : D 21 39 [158,268] [139,100] := fork 334 (q432) (q445)
theorem q456 : D 21 39 [158,268] [100] := fork 139 (q446) (fork 163 (fork 292 (fork 42 (applyLeaf 48 6 0xe7777777777759bb8cddde7601b11a0dc09bbc783bfdce7738cce7388dcee196833ddce234cc267d66b31c33471c9b024dc77729b80e73b8b6ee3bb88d416e4dbbb8ac15c93005b9eddddcb6e618e35b8e6005bb926e1cb6e0b41b9c71ac02db9dcc3038ee618c3 (by decide +kernel)) (applyLeaf 1025 10 0x25549e6b11b552b9ba00e602d82362020324ac453c31694f3a9aa233305b5783bad856f7a9436b02d8f79db9ec79423434fab0366d03594c6b404e52b0d450f0d468691b6902d814c6b02d8109abf37bcd8619b561a8018f14ad1d0c021352d4d0a30d35cd2826d1d0c0461a5400d009b7b5a09b7b5a7b5909b (by decide +kernel))) (applyLeaf 1025 10 0x4aaaf7bdef49dbd186a7d360cc15583b6429b00c07a4521db4a601976d521993e9a50bcb731bbba5382c556076dab708b103cd149269ab606ada3e358460f35766809549bb514556b56c0c96a8aac1465a8018140a006392c88050034012841400d002a80183003 (by decide +kernel))) (fork 98 (applyLeaf 1025 10 0x4af5c96aeb57920ddd5ddd4ab002533c02069c53cff69386241bc256e94b675ada5079e49534b5b0369d90c575920c9568206106d3b4c026b5bd093001c8e56a244286bd0869050c1a6c9850a4d5a76989da691960127ad44e969aa6947569196149b34b2b56c9a460b595a595a7699133 (by decide +kernel)) (applyLeaf 513 9 0x2552336eb56eb555557983664c2c00126452a23758e1aee544d2891b0985996ca6d4f31b30c2d84dbac14416452d1f1804a73320093da5135122278690a9546cf8c4f8c3a9f1a7c313e1aa41804a46a264694ad28c9a5b30474698cd5acd22136334c669f0c843 (by decide +kernel))))
theorem q457 : D 21 39 [268] [100] := fork 158 (q413) (q456)
theorem q458 : D 21 39 [] [100] := fork 268 (q334) (q457)
private def bq469 : Block [100] [210,274,103,48,95,161,265] := ⟨.branch 273 (.branch 115 (.branch 164 (.leaf 257 8 0x3baf6d056aaab8d53ba01ac330b21ac024c91838a49b9a44e2849a4a4984e80697bd442805abde04d4e6a8ed7bc7a249e94036164e6e55ef116b8d0169dc063792db7869aaa6de4ac806f6d18693c031064ad54eee521356e65ad6adef7947bcceca5b54769b5a079bab1e64add5a4865c3) (.leaf 513 9 0xf1eb7c69bcb999dddddd55306f2519e1c02c9066f614611ef3de2239cb41a0a37851bd0764165ba6834636f7a1462418ad18166a316f106c7763c1c68d3479c87bcca69469dda3bb5062d74d0e37195b85536db85ed3bb2c340d6329bf9a48ca64365b694a930d2821a65911a50d52880d4d46530d241a6c34480d2032437034906486943)) (.leaf 513 10 0x10806aa4a34806f3a5952d4a4018807804c176009100c806bde34b122888fcc8130f2401a20184b8994c100c81b9bbbba3930d990064032854d383c67465342234a1b586d664b4366942a8e064530cad0a5904c9560ed86532e9bc286ee93118aec5669dcaee44b4ee98ec3665c9a86eca3de491cde239a391bc834674353a1a2f584cc34674b)) (.branch 115 (.branch 102 (.leaf 16385 14 0x260006955554a80018c0e32164300500c548616430148523570c8a0b21a49d386128001a40e1aa116ae1851f91a1ae0d5454861521a00068923b31a1ab86c0e32602d3d1275b8bec6d5c345486945c82db06a4687296f242d9d98dce8b31a919ab86e9e378d70d0935b8bec63d48d0822dc72b6709d20cedc7161cc2fb1a6c96ee19db51c714b759376828ddb2aeca376724b655da38a598ebb) (.leaf 1025 10 0x27c02d2aaa1ed52a00630ccd23041800b0e0678b21ed07bcf0f83481e2c503ad27a11605003486b5784114796e222d06ad547c3473ce72d8210d8664adb94046aa10d003434b70f396d1f0d2baf210c0eb421b28de31b549631e36af4c067841462f34a4b447331e8b1a46d149a8a96375d4680d5b4ac3566eb695a52595bb)) (.leaf 1025 10 0x55006aaaa35006b12d0a6bdef7a05620108d8e4c029200d006923989e7bf6d30031401a87bd3f6d10cc250af6a6309067b5ddcb96f7a05680328c0de408b70a6345934f4896e7685bcaf6952e431b85a689c6ab9a16253342d866241aa429902b4a45321188d274d11a8c732cdc1ab5c35b77465bbbfedc0fed4e6e84b539a4ad8237593)), by decide +kernel⟩
theorem q469 : D 21 39 [100] [210,274,103,48,95,161,265] := (bq469).trace.sound _ _ (bq469).fact
theorem q473 : D 21 39 [100] [274,103,48,95,161,265] := fork 210 (q469) (fork 271 (applyLeaf 16385 14 0x25ad46925ed557b214debbb49ed9e86bbe6c6159911156d8904c114a8c1ed4f1019da33d0d0320d2a84d184a273690b764dff688a6183074ad5437f9aaa6a0b1643685376f364ac8185b223441bca43e34b6eb29bd69ef14ccab0923b1b5cdef5a75a3e3986159879f6f7a287b5b75904b77dab47864d6e8925d6c02b394a2d381b49dc2fdb4975b8200d858674c09b93026e63f5b817edb8bf6de1096e4c098bf6c5fb7084b (by decide +kernel)) (applyLeaf 1025 10 0x13dd0690ad7555766f4b0ad2ab1e4090ec6262c308266f7900ec7e6a479a0dc615bc03b72f484e955ac4c72b2f445dc26613354b068dd6aa8fec57da551bcc25625b4726afb30ada36271a5b9af788e623ad258c8412c25e20360f643b5a58721a7a96b17f4d4d86101811b0d4289c62019a4da60f992e8d49cd06c996c9a5d19463 (by decide +kernel)))
theorem q479 : D 21 39 [100] [103,48,95,161,265] := fork 274 (q473) (fork 145 (fork 337 (applyLeaf 1025 11 0x441cd136d5dd4a2b284d4a400c48007307ec5db004826dbba4d18914493c3c900328cc2ad9504bb069b4289e6f0a1b158dea8d3690034039a4f026d9926324d09a68b037bd7124c0dcd0af6a0716a0ef695114ceeb7877b0dcd51b292dca86198ee4510a86f108cd3b0a199830b1514068c5b43eb1a6d25968038cc5b4753316d16f607193ab (by decide +kernel)) (applyLeaf 513 9 0x97e3464d5558cd30d4a8031200e98e9805245cd54c3122808d2ab84a00d02c53679fda384c687fca2def181ac5aa931a80379ef55e44b2c1a5a37804de5e136f2131bca260cdaa9006866d4eb390064c6b46a46e4ee07b1c4e1831b0cd66566e243bd32223383d894607b7711759c717acd8d7ace768bacd1b (by decide +kernel))) (applyLeaf 514 9 0x3cc0d006f21b7bdef7bd86d00def3de8031e7805063d60f2019ef8436f3d00c201bc40378a3679e7879e80378b6fe4a6436f3e0f201bde446f0f4de807ff81e57def3d10c79b1a8187cde5b37a466f7bd006abfe026a82d84456bd4f3634a380357340ed2f2318f2904fef1baca16bce2c6c678d8df79e6de3de43b790edea1da10ed0ed36343b790ecbcb (by decide +kernel)))
theorem q485 : D 21 39 [100] [48,95,161,265] := fork 103 (q479) (fork 115 (fork 47 (applyLeaf 4097 12 0x2108739ccb6a37577773bbba085890a560010d809b01360ee210d25560436d24d223bbefb470636936a301cc64c8a0dd53d611e3be635dd0a562e46baf3de80f6e3977070b409f6026ddcb4db94f5bb9e3b3bae7ed26e373aa176dc11ad1ca49986b4938c051bba9385162d369e5407345ea895b08d70a2c9b8d2b4b563b68b4d89109a942799c134996d3cf34172357e6969b57e6932d859b5413 (by decide +kernel)) (applyLeaf 4098 13 0xf0f3dea8225bde7bc3c0788044b0f03c9ef3c7879e7bc9e78001bc679155bc78f0f7bdef01130cf1bd5e7bc86f6f1ef82f1bc0676f0262b1155fc4dd6f4724fff7bcf22deffc7af019b00aade0a937bc58cd13f98155bce78cecade0636f3ce9034de01a34154de250683298155bc42e68af6def363b797be1c8b7bc014dff0a8b2003788b0def38eb78173b2d3378c6d9699bc458614e652d3 (by decide +kernel))) (applyLeaf 513 10 0x10856aaa42b4e1694220101090f6c856929188488a3858021ed84a211ed9042b551200de5091aa01e185a5069948ca401bc18b38a4013797071af4a267cd1684ed5e5200d54ae04b009a211a5dcf56f3d04984ac2d37bcbb91ed11eddcc3681059c8c416263391a23d8b8b (by decide +kernel)))
private def bq496 : Block [48,100] [268,32,95,161,265] := ⟨.branch 337 (.branch 52 (.branch 103 (.leaf 4097 12 0x4ba8c50a86a949525ac000cfd823a29846150c448da6d3d24f0f3cda6cf0a86280d30369b25a625a689523728a6f7bd4e4d88f0d3d1a533c122c122dccfec545bc2bc69ced2771ca6a12d7ae334e044d777157b4150dcee1ca6e59a70d6d44134616ee030dcf70d3b802dae2af6970cb6ee6c59a684f189ee1a924ab2af699f1a7b86278c038b41c5a3b37d768d09a3b34243) (.leaf 257 9 0x8bcc40a69294200026608e8912c14c4424ff9c9003c14c0d340e1788b5a1e6ba814dc6d6f229679238d1828d03ecacde0fb2ee5f6b95db9ef7bc68d099a05b47a2961c9a11a026746f40968d0d12bd1334a46378ccc18c266234353c8c5a33318b231a018cd0fe2666868ccc4d3)) (.branch 117 (.leaf 1025 11 0x477d8445554acd800084c08a0088a6b2535a5277da3bec24535802130f1e249a165892688401bd5ef218d1c869084cf7a701f688630050c5bb7aeebd258d295543418069a2f0cad15d677da40ed53d3a6d3c9785033bac6e5a9f7615d6111a0f58f20269348cf140d1a462819013404266f184261799bc68d2312e3) (.leaf 513 10 0x1200c221dca86ee53b2b2c081038800a8638a76729da00c954d4758f04a54301d60079e063005a50e58aaf12dbca1344734a5a3221558acc1cb0716a951a59c6ce8aa853683f6935184268ec66cb454352a60b49e543069469b0aa6a13311c8d0899239345531c98e4680a99e4c2a61d33c9a2a98ab3))) (.branch 224 (.leaf 4097 12 0x4af4c57b595292a84d8002133047a0bdac225ed62f6b4ceeb7bd48725ed64169884738d0b42669ef43f590a35ef5c571b9131a7a783516dbde786d58b04d7817307f9a7bd776326bdf30ec57bd15534f7bc80cb55569725b3632969bc6dda4f1cd050aa9a53b1934056b92c073b722d623b88a219c0fa6ddf4d9699a28866bc3) (.leaf 257 8 0xa018ba37aa772eee9c600032c1c412b273256239919d91a555c8739918031a0710614b4a496dd452dce8d2a904b1c84cf984aca5a5b7bd77725b500c7bd7106213027166e74700c277496d28864d71971bc28dd184b836bef797b19d82dbd11c320b76a1168e194dbab)), by decide +kernel⟩
theorem q496 : D 21 39 [48,100] [268,32,95,161,265] := (bq496).trace.sound _ _ (bq496).fact
theorem q502 : D 21 39 [48,100] [32,95,161,265] := fork 268 (q496) (fork 103 (fork 442 (applyLeaf 1025 11 0x119863cd737bd4f7a9ef252600040b248c1e3d1e2fcc1831e3cf0d734aae79590db0f3c6b990a4c7711e695bc28da7770756eebde205bc42da7182d571e065bc921a9549ef0ac690a8c29246f790b63e5812b350c37b49834353051b3e2c3b98e236de3d4dc1c4737bcb9370e1d981e1b8e47a98fd6e3b9833cc25c98786a181b21c431 (by decide +kernel)) (applyLeaf 1025 11 0x11c462741aa954a460c000e3650d82288b9b0bac448741a555e448c391d06439300537889c46830372a0acd7288268b83738de644cb71c9123777dd3b9d056c3634ee8241a50da94563ed80231a2c733541d3430d9c66394c061b474d908e468b5342061b481ca61b18394c61b2e6ce532366008a3660 (by decide +kernel))) (applyLeaf 257 9 0x11698e676eeee528400e05582288cec388494432a7002016280d9c42f3dea55021a42379e066a256800f379545cc62de959a7c6f293de04684cc1ec0e64a64b68a2b34bb16d8e7b908c0e086e0c62668703344a69dc8ccc1c5068b6ddc94c096ddc5b68b6c52b (by decide +kernel)))
private def bq513 : Block [32,48,100] [95,161,265] := ⟨.branch 59 (.branch 268 (.branch 92 (.leaf 1025 10 0x50031386786621a774f0c03733801c420b1a34d426218c438019f86bd446981cc43221b14479a4d1b99e2de7bc3b62a5a77357a8ade3edbcf4e482a32c8de0edaf1634f54d0b78b868a51f6de528cf6964679b094db66f285a5234d0b7903ed5152dbd65eae2d5b6684a6162cb8b41db51b9970d23ed569682b9b5ccae642b6b9a47d970b) (.leaf 513 9 0x4ea624c30c6d98cd58cdaad2b601007d878a130ca855355a0f0f0933991e216f113c20cbad7be3d18f1aa8f9bc786842de10126d496d3baaa46f3d1a4fb7240f6f1e1a39ef1f1bc936f46779b2933eb7fde7a3fa1ef010d29cadef81b44d623d34703d9e9a58373f5b822b5fb726b5fb4b060f6a0b)) (.branch 37 (.leaf 513 9 0x4ef624289ef5b18040878f4773a879e251a762377141aede4a3386595110d76942fb7aa9e4a349098299e8f3c946a406bdef57bde6bb483de486928d46c306ab65d6bb69e8aada0d6431d7bd176073c946872a348acaad2871b9a2c1151a72356db4071b91a1c6e469c8c8e3) (.leaf 1025 10 0x27298904254c30085d585a1828ee3ada842b434a74f3ad812d0c151e3d44a1bedef57a60c9b672da71498526a00ecf19ad43c6aaa5a1a75b5a1a411f0d1c0d27621da24cc76c0b46030c16bcb58e62aa5f6048e0684d86361982d2860de61d82361a741ab42d0183741a183741a7419183))) (.branch 40 (.leaf 16385 15 0x24000c481124000c02200421875830eb00148a686af7814f5db200060ebdea224bba1507aed8a68655ef4e0b718c0d3200065661a295da159cc3b237771ef8d0d44c0a2b710e46f01de5944ac9b8ffa945b5da0246e23d1bca1b1da96776ee79ef431e5b9ef16076f4cddb427559ef14d96f79431e5bd2448d4f5734089665e39889662755978e68b03b14fcb) (.leaf 16385 14 0x5000313c0810078878a6014fd90e88c8c78c61e29817892cf1bba81e23df60aaa3c0a7ed2bc38b60a796e1659e32bdef79c4689a3df6a62372c55a2ac5bdeee9463429fb470bb70845668fdb6e3baf299886f0db71ca9b947376ab4eb53951362d3a622dbade9344c731ca1bb77570b499362d74a61abe8ed0286b6975a56eb6975a56e58948d2d1b)), by decide +kernel⟩
theorem q513 : D 21 39 [32,48,100] [95,161,265] := (bq513).trace.sound _ _ (bq513).fact
theorem q514 : D 21 39 [48,100] [95,161,265] := fork 32 (q502) (q513)
theorem q515 : D 21 39 [100] [95,161,265] := fork 48 (q485) (q514)
private def bq526 : Block [95,100] [334,202,210,161,265] := ⟨.branch 273 (.branch 136 (.branch 189 (.leaf 513 9 0x25252a955006000ad6ad6022445363ca8035006050f343498608a8f0686992def7c8d9999d02def7a8169e3c85ec1b34ccd58037aa6f6f499894dc9e1546d006e1bb4a2f33ad9b75897bad9a1f6e16b781d69dadcecc07f1d5a75bdc2d085999bc05b57bc16d76b4d66a06d00b6f260b62d6f269acc953) (.leaf 256 8 0xe773bbb9dd61bbc033ba018002604c1430714371ce39618e7161ba0181dc141ac3403071ce38286f3937704710c77730650cb0dc1cc77478806ee786e64d4e9bb130e7086e06b20671e106ee3ad454372639c99aa18e392772c326654daa19c5ad0ee73ac372c373f3708267826e586543)) (.leaf 1025 10 0xa2955651aaaa1f6360c298cac600e30818b2104626518e651ab60d1050e45b41c6d4b48230544038d057862eb218b5786f4826a224819ef360d3c1aeab2e105a6c1bc1c62e3437645167a4e7347834745c5694b07acf538ac7720dad296e655b1ecd3e68c9a4ff6853cb9cd354d3ced08659865a6a992b3)) (.branch 184 (.branch 112 (.leaf 16385 14 0x2553b954f7bde9531857ab023bd83568d1c661e293712c71386c4f3dab46970ab18743c98152ed3568d45866477441386d7126dbad168d214a3726e258936ddc44e1b2419b8e5ec3568ddcf78b49241adc2e6e4e1b4a8ccd6877661094d0d72de0f1a321299c2e6d9533ef87eda906b1b896f0eb0da0de85fc613040d288d89b60259087b7bc59513626d3de2d0843d9843da6c4d9276b) (.leaf 513 10 0x8954a403555200c0178cbc608060021118e2018f290068810f12da2d5851c196f1025b0046a9f0d22fb5480354437b1ad914c0a1623c349d1a59beca162fb5101ba77122d042d10355814c3318606a70b72418efb500da863613a51c2fd964c0a64b19a8dd51192d1a8d04b194b1a32589bb)) (.leaf 1026 10 0x3caf7bdef3de8a37bde547ec1fd8164c34612b608f298d63c8a31e4705bcacb46861ef082ed382cb26f0d19e3de8947f6f1c0d7bde703275e565bc03fb1dd1c16f7be066451872b5b82d426733fbe5935e0a2c96602efe3df7ae0b78fa3256de22983467d2fe171bdef5218f94f78f06861a32f767035ef78f79b0de425bc0e0e876383025d0ede4019803)), by decide +kernel⟩
theorem q526 : D 21 39 [95,100] [334,202,210,161,265] := (bq526).trace.sound _ _ (bq526).fact
theorem q534 : D 21 39 [95,100] [202,210,161,265] := fork 334 (q526) (fork 379 (fork 136 (applyLeaf 1025 10 0x1292954aa8018001becdf60224490b1ca801a8018102fd97ed282c112382fda6d9bddded62a10b500344383501416db37bdc86eeeaf7a82d2fda5dc5ea2fd84ac12b772fda2fd9505c4ac3f355e6fb5575b80e6844f372e1b071bc8d3c8dc46312fcd3868104d080192bf32fda80186006bf3 (by decide +kernel)) (applyLeaf 1026 11 0xf79e085bde5adbdef3def7bdef2ad66f99003012ac0ad62b583c3c16b622a6c49e54dbc787461d02b6de2a6de2d6c15e3c0ad6f78796367ff78a56f2006f40f8c5f02a6cb5b042d442cf781162f98ad7f2a6de2b5bde14d9e1ff7856bf9ef0a56f022c56b3ca9b3dec211bcff8a56f1536339a78056b4f3decf15ac801a032c78a9b3aec5f303c1e0f7953655ac0f (by decide +kernel))) (fork 145 (applyLeaf 513 10 0x13ba9dd5321aaeee4998e06461db008d838ee7162c4643139cda6e2c5bb850135b8da61db0e3a875b009370ecdddcda60635e7135b9156e03c23635310e0dddcb161db57de8bcd1f1b8e0f0bda235b83b6e75e2932383455a1db1d9ba179a265a00a4c29646b443b6858b1d9876d4f6002a7b010101 (by decide +kernel)) (applyLeaf 129 8 0x2554c9aaaa64d440014b1668452d48c988718848c9a08cb084b0a5822a0f1934aa86c21943c95a0913e38d46599311616d066f23cd1c68a1e0cdc16c65839a445a3eddcd1a7346588b51c52c0394b0b6890919232e30106024698d02e30101 (by decide +kernel))))
theorem q540 : D 21 39 [95,100] [210,161,265] := fork 202 (q534) (fork 103 (fork 288 (applyLeaf 1025 10 0x9dd5d856eaeee4ee895802c513005828581dcca361c773985624e18e71db6e3898acdc14361dd3b6d728d9c1a5bd1db5684b68e8a2667b2eeee6d5a144d1332271b9d003511ac231dd79d5e6e25b03954643425cb71c4c2c6801d78ca5085a4e1818601cd7bd321a5254de4a1a4418f7a70c186549535471aa50d0d034a9a0634a9a4a996b3 (by decide +kernel)) (applyLeaf 513 9 0x12a949dd4a90b084c084c139a4582394df6248b1237da7590ade5a6107a9bed796991514eb084d2a4eb15355537da31d8a9a73c4df6ee9d62f7a15fded369098a9b878f36344e6e1e4e6786921ab7d9d3ade5257b42b0d8c493987976d37d83c6257b442a34a7eb4109b05a3c6c16982c9fb (by decide +kernel))) (applyLeaf 513 9 0x25555ad5294a46c3b303b30233045244dd6226eb4766533084d8028dd9e3af10a1fb1fd948c3adef4a719bad128c7ed2043b2ab58a596af32b74e3413a166882d08e3069dae28d56b4a686e69b008640ed105a5cb86f3b5a4a31339961a74456966d3b1a080da8d1cb6a34b36216963 (by decide +kernel)))
private def bq551 : Block [210,95,100] [334,161,265] := ⟨.branch 92 (.branch 183 (.branch 39 (.branch 376 (.leaf 1024 10 0x73b9ceeee773bb8fedc0b01d96ecb0007200609d8e8018e1fd9c7f6e8019c394cc388018771dc39c7f6704ecee53309d9dc1816e774cd8e1dc09db8b8dcee27307f64feddce3c19dd8161c92b45c137623335cef11b48c683415377123cc886d43c69d1e681537b980a9b18b7065bb97a6015370a9a5c6e5e99433) (.leaf 1025 10 0x94a67354a55600601326000900319cc500312500692104400c3cce6244a00c8ce67a56b1d4200d1e6fb0a6d074d75da19cd401bca46333006a25344eb552961108d1532627c62b7cd2d09a21f193006401a2f9a97cc284c091d098a00600a8019003)) (.leaf 257 8 0x13def5b1a9337ec4d42ef60133626d8c0e23de6c602626261c89822d2ee1e96c1045870262f0f445c2b6a6e02654d654a6c3951052c809a12d28133c232d5a91db2e56c38ddb8a0a4dc51a98d41a76337093424ce38f5874ddce9b93d68506229512d07765dda77644b)) (.leaf 257 8 0x27bcee4edddceeebdef53b1e0d4c0933360f1e37b13b1cbcc4f3d65b7b3c8770f3cb2c85885a0ac770f0469ad359bb702b3bbe33bba14d11372ee15584ec7184ed4a6ee1cc0cde6a513d308459ddc28d1a5a20dee08ceeb06ebde571c18fe4160ad506e27638def1c35865492d2f34fed0816605a5e6513)) (.branch 32 (.leaf 45 6 0x1ceeee77773b9dddcf3010c4602d838ee6b1c722c739cf6701dc383db873e71c26ef35b8d6e7558eee13026877388c2d84cf7725b9dce3d8f3708dddcee530e05bb9c5b7186773bbba06631c38e41bbeee6bfbe437704fee4a4dcf72edc02d56f556e4d8d3) (.leaf 96 7 0x739dc6d8777777774762a610c70cb2ace01b636c26c732c38cb39960007065bb8e3bb8e732ce36dceb99967705cce380ee39ee777b8cb19370b63832c3823770adc65b88d9dcee498766ac7b73b8e1edc55b8e37738dc498b6ee30dc707b73b9cb704ece9db93b1cb)), by decide +kernel⟩
theorem q551 : D 21 39 [210,95,100] [334,161,265] := (bq551).trace.sound _ _ (bq551).fact
theorem q555 : D 21 39 [210,95,100] [161,265] := fork 334 (q551) (fork 169 (applyLeaf 4096 13 0x1ca3bc6a5376aaa552b258001698202914dd88a6ec453764a6edca0b840b4dc537608e29bb0a6ec1c3aac6c4d5cecec77729bb1d00b4c39c48363a8755bbbb82d18d89a5ec62b25b831adce422f61c7117b71d534482dc471370eab77747e4c996c8f46e71238090ce3cc28ace18c036670c66d663aab1c71e6e00c6b703aab71ce3cc31ace3cceaac07 (by decide +kernel)) (applyLeaf 16385 15 0x13de4f793de5ef7957031e052058148160f1e3c56fd8f15bf63cf3ca90378adfb783c10930f05481bc3c7bd115bf6548195206f14816f7bc9a1b091ccf3718d078027c6782a41614816f5c56fdbde2409bca9030f105d6ee2335ec3c478fb5075a689d69bc212355130ed534334891035065f498d0c655c1806a32ae0ca40b72fa4c717d26e0e70314cddc2fa4c5f4998a663e2581 (by decide +kernel)))
theorem q556 : D 21 39 [95,100] [161,265] := fork 210 (q540) (q555)
theorem q557 : D 21 39 [100] [161,265] := fork 95 (q515) (q556)
private def bq570 : Block [161,100] [208,92,265] := ⟨.branch 334 (.branch 32 (.branch 331 (.leaf 4097 12 0x13def7bdfb7bd73bbaaa1598001cb64ecc11ef3dfb2f09662f03134ab4f54d3dfb515b6543c9a5584425688acbb9a278dc31c168369a4d662a3796abe4d3a878729cb0da6e068d478b01ba41f6a542ddd5e8afb4d50d0d4b706d9666aca72d789aee77083ed1f4373942370326d50d15db715421add31a8db911b6d46dc0c9bb9ef5a6a369a8d80d0346819ef5a6a364aeb) (.leaf 257 8 0x4a52a555500c001632c601201885462774034915a18425b9dd84359a19e30424612d04462a90b7571a7bd5183c602a679cb22186aab35056eeaaa566e376e10cd15383639dc09a24e01a39156911dcb23b17bc7186ecf1318e38d2232737b416d9e45a4565db)) (.leaf 257 8 0x253def0bd35554db03183d31e98088dcde3d424b2b4dcd45d84085a65618c2edcb03276a242ad29ad893b476ca99c5a7bc9d8793ca0c65bcc59e3d376a9fb42edef7bd7146e6b68a181a9b941b735ef7bd39199fb4a1a4858d35ada3e61535a3734216e2ca9b9a6e69c5a098f69b981b47b)) (.branch 32 (.branch 221 (.branch 134 (.leaf 513 9 0x12aaaa55ef7bd1b600008c10c1e29fccaa7d3127b95a7f35450f39cac228167961e442c3ad1f5bc8562a3a34c9690ac87056648b0b2c3edc71e5bd54ce04de0a6eae0c69299a217b0133f9941a9175b63db5772a85b9dce36b289bc66b153772e5a9599ac7295b99d871137066b71d4ad1edd9acdac1b8b) (.leaf 513 9 0x4a4e0dddddddc9ef44588005cc1ac3c46db28d6ce362f8ef636dbde4a6e384e77b92b11b6ccacd6c2716310b08d6c548a6eb1186b6f784135956d0f11f9aa84686655554936a70958e192cb556d0cc6b6eeb953ad3b9ca8b72163058e9b45b982d4acc16394adcfec3a69b8305b9dd4ad36c1c601694acadb)) (.leaf 257 8 0x4eeeaeea55ff7a8460006d91b078ee736bd461627269f1a75016aa139c9812dcd834c6d9ab0812c49a2b13151eb573686a601d824658612d7361a63919b937bcb18f3d616a8a0c786984769619e096af046ab0de3a90537b6056cec8ecd59d8a0190853516c695b18a3029a806403)) (.leaf 513 9 0x94bb858ed5553e60258388088f268159c84c26584d3c9bd09b061909309bc0968e46136a3c839815bde10b3c98a942de9334b8ad847ca660969b9917aadae5bde34685add50e33d271a08b704b1c99e94ce00dc62dd510b55f34a48bedf6c63b1f346d34c76263b2109b418ed163b39358ecbec2c73)), by decide +kernel⟩
theorem q570 : D 21 39 [161,100] [208,92,265] := (bq570).trace.sound _ _ (bq570).fact
theorem q576 : D 21 39 [161,100] [92,265] := fork 208 (q570) (fork 313 (fork 56 (applyLeaf 30 5 0x1cee773b8e3bbba4c0077c1c71ec70f638cdcc6e738e0738cc383819bbb1b838e77392dcf67006c330071cf6e53777380ac5600ee7739dcf6e7701c56e71dcee73db9d4c298adcf6e72995b9595b94ca3 (by decide +kernel)) (applyLeaf 513 9 0x94ae9139194735c981960900e1911ced05352115988e69ced78c5a3b6a12723419689460c34470d0e3473450f62a91c9b9d2eb09598c4c4730cb494dd13b31401a33b554eb03c296085c6de3f6af3a9a8037878d3c4f14da046f2ee6f3aa7737862d5ed049b3d8bed401a128cd8d50b36345f606bca3 (by decide +kernel))) (applyLeaf 34 5 0xe773bbbbb9dceab4c0382182391655cd6390ca1b9cea387390c38a636a61cadd6370dba2c7777392dce3b1f230b1b10c6c70e963a2dca6e72980ec76773875319b973a2dceea6b60760b231d16e40160773ba2c0e3ba2c8b (by decide +kernel)))
theorem q586 : D 21 39 [161,100] [265] := fork 92 (q576) (fork 202 (fork 97 (fork 169 (applyLeaf 16385 15 0x2157bd5e5385bd5eb908d310104c78054330042f4f5d37945f63c6689bd3dccd03e78c7efd90f3c6689a0082b00ae343c3bc302a1b7fde8f73317bde3e79bc84699e03de06689bc04132041603658f11fedef7908d3497bc52db08ff682a1b0104c478addb08d4d3344cfdfb452db54a34f8d2887d6a05c6c2a1b432418b3462868d4eaf3488673b4a0416104cc648343039a9e63681668ca86b49d8b2a1ad0c0e611fed579b (by decide +kernel)) (applyLeaf 513 9 0x9294a526ea775498002b982958a00c48032958a56715cc09210a568043ca56ae6ae6980340189ef20016d8b6c88e56f1452652b24f24b4cacf45b6136c7892ca4cf7700632b3d412de573478a3765b6936d195a6034f28eed492e12cb25a24b7752b50dcd37332b72b44966e6a4b (by decide +kernel))) (applyLeaf 513 9 0x49494a5dd44980001c5006401911e55dcc000f3cb968111e47696591da54018b947b794ec0073c8f690061770335eca692a06670c34cac21834a9adc0186cd265353bb4a6561e30d6d36c65636647b580346b651ada18353b26b68cad401a0d6d2ad4db4ab4656306b5b (by decide +kernel))) (fork 97 (applyLeaf 21 4 0x39cee749dce776305820b1b071d4c725a18e73e0739c3ee96e1c2c5bb8e0da711ddc6dd2c2d870e66ea60eeeee66e0eee3a1b871ddcce9bbb9dd9bbbb39d738db9ee7bbee71d2c98e0b73badb816f77ee9663 (by decide +kernel)) (applyLeaf 64 7 0x1c3b9cee773bbb94b1c00070e1ce38e2ece5d8001ce2edc39031c7384b7381cee15b8bb040c0e70e6e40c1ddcb371b6070d638bb70e3bb81639b9dce28d1a60ee70c6e0cdc69b8d3738e34c331c0cdcee40dc06669b86669b8d3133 (by decide +kernel))))
theorem q587 : D 21 39 [100] [265] := fork 161 (q557) (q586)
private def bq598 : Block [265,100] [291,334,95] := ⟨.branch 105 (.branch 39 (.branch 156 (.leaf 4097 13 0x970bcb5dd5295111db10399c28ece00f584dcc0295c340d00c34d18c424f5d2a1249bb2073419eda209b9824464b87aee8911a242b443563e06ebde05e61416184b44b268ee2166528bd0d1c32ed50d5da2b3321ab3463550d7b47a2c612c46c62024b4a317311b01a37a68accc9148d8d0e14d442366c0648accd79b01a33bb0024b4092c8ad68e14c47b3) (.leaf 513 10 0x2546f6a043526b32a52a600026300a41bda4d66212151a548492a6036c17d8eec08193322c45574486e291837997220b09ed13ac3b956cbca301a3914dbd1e9b8a4625e15b0e8dc4eb12f7ae301889c6f221b8a46481a6e1fb275a1d8c796e205944ce7128d1d8d1d8c08a3b188a3)) (.branch 200 (.leaf 513 9 0x4eeeebdf016aab6ee1d5561c5852c02b31c71dca9fdbd2ad8770eb2ada586cf2e812399c58e4b34470eb2c769dd7956cf44f6e3886d2137bde43b0e8e6e396bdef3c54d52adb913dbde872de2e338b61b40375e3f69ada6f31ca5cc663984d20b70832e339c3b670667b719ecc0dc976c3673936d33da67b02299ec98b) (.leaf 128 7 0x73bbbbbbbbbbb9061d41b883106010620dc71dcee40d0373c3b8e660dcee72b81c89906ea5881a38e399d7373b97eeee20dc41841b8b8e6e1d13b2c753bbbb98309777388312936de80cf912d5cc18e56d08c31906738c34d1b8dd9768d36acf3896c9b9ab72a6009b8267b9ab25b))) (.branch 147 (.leaf 1025 10 0x4f79f6debba954a8018aac6cb0dac7001b00d807bcf7bc976e2b33fac500320068eb6f7bce4206cb0aac649a02c046a3c326e5b1285eaf3c936c5f34c18a8d5e1fd86acf396d14fa67bcf797ac8095baf23cc53d97cd6b59dd15cde515886a6ebdef5ad89616e92b7bce4648a9a34729a9406b0b3cf1ecd394d394c08a72991b3) (.leaf 1025 10 0xbbaf7aaab78d766a5400c2d184c6096c044601dcf7a58b557662801900347fb7927718114c168c2631526f115d984f47aa4def55d982118d3671b2c1fdef07daa88bde7bcef62868f0f1bdef4d96e1a6d7b6f3de09b4ac620992ac79e9dce2b1e6b9a4d3723acf3c0335d1f6f1b268bb79316d933cf23ad364d364c08a6c99273)), by decide +kernel⟩
theorem q598 : D 21 39 [265,100] [291,334,95] := (bq598).trace.sound _ _ (bq598).fact
theorem q602 : D 21 39 [265,100] [334,95] := fork 291 (q598) (fork 354 (applyLeaf 65538 16 0x1e7bca115af7aaf7bd7ffff433d30a1158db35a276760665993bdb00f363e3de5ef1a746f79e3c898ede79866f2bddb2f9d6f79e43cf2263b2845606c2ed1c78c843f906cdbcf785aa9aaa8ea6379e15dbc649ad78d1fdebca24f4d22fb379f16fa64c98cf7948366de7d757bf99926b58d66950b59926b4db370000c1b7b613510b1e6a2169bea32a0d9b0aefd9c593219e986fa8c826a216825e0c69f2bbed15dfb41a885a1a88595dfb5a88595dfb0f6a20b (by decide +kernel)) (applyLeaf 513 10 0x25049af7bdef7972dcf7ae49d8093150c5c600fb09ec114f40fb53c438b78d968ac646b0b1a465b0f7a1c5824d1ed840378f1e33b0b669dc163555ef78d968ac694b570e5b913dbc38b4013677058def2d9a24b351598d8c8a60e2cac64b340259ef78c2604e5bde198c4be60dade28b1c58087160088c7b001463d82c7b (by decide +kernel)))
private def bq613 : Block [334,265,100] [95] := ⟨.branch 232 (.branch 229 (.branch 189 (.branch 200 (.leaf 513 9 0x94aadebbbbbbbbaf5d06614d880c01b32fb1b3014f7a726e936c46a6f5f4d28dab9df0fb678d4d412dd77288c188f69d11b54cddaee833563215aaf40d9afda6a68a9991ba898819dcbc4869cea4164869066e868660e6215a90335931dd4ac9a30c480926d7132e86932c4e8601052743060c9d0c8c3) (.leaf 1025 10 0x275ef55555552a303d6291804eb24993ac0772872ca86a448d356b1b8416eeee90e63246987add326166d08623c124d2f3ba6496f3d2a30cb6f5d481805b378d56ec5a4624b3de7a25d85116f7bc976de3254623c922ac7059e9455a4e6240470376c99db2696e626c980414e6c984eb26c99273)) (.leaf 1025 10 0x4a47b55ef4aaa9cd61061f2c64b10103022945c340567c1892a73477b579081a0613539944d4e67cb46f67a7ecd262c300ac4a26144de7bcf3caa9cd1e2e5aeecf4463410335e6f2a3ed6b6416642fcc43f65212368634e263159a081be0622ecee769b839c3840c21cc0b6e9e469da62be0c0085a8bc8d0ed32f23085a0859efb)) (.branch 155 (.leaf 1025 10 0x4f7bdf66bde9f8caa5eb68558f0446585cc2e601ef3ca3ad773398deb5eb629436f3c6c972612855966c05c68dcb107d84d68299ef27bd56f5afed679a22fad001f686335e5cc6a398d1e2f37887620fb855a60e0a6633226de7d3006337bc844f54f5b26a5ba0c26610aec500341289dec576877b277b445a445977b) (.leaf 4 3 0x39dc773b9dce773c1c00038ee38e39c770ee4e073d771c0701c73bbb9eeef17777701e00eee2e39ce396f79c000e70e3839e0e0e78e78070770f3bc07))) (.leaf 513 9 0x4a496eeeaae16aaabe30dcc286388a981172b9ddbaaa58928469d0737397ac136dc8466e6e1a61c5b862625d6ee5d69dc2bba84630da01888ddd7ae42608468e9d66e657961b5cb470a32af5cb144d62d2a7627612635305e989321271f0ce3436e335348468d4c54230c307871bde3caec70cf459925bc496940cb03), by decide +kernel⟩
theorem q613 : D 21 39 [334,265,100] [95] := (bq613).trace.sound _ _ (bq613).fact
theorem q614 : D 21 39 [265,100] [95] := fork 334 (q602) (q613)
private def bq625 : Block [95,265,100] [334] := ⟨.branch 210 (.branch 226 (.branch 291 (.branch 313 (.leaf 65538 16 0xf2bde57bd54b86bdeaaad21853e4c0297b29f2607b54c1179e44a970c4954b8692fd18bc85840ad22d2a5c329f26f1c7b644883daa6f0800b4a2a2e1cd36cfb79048d853cb72d9364f054b86f1dcaf7aa970d3daa6f1d65ac63a96dff17ba68f6a9b2f2b48f76a248d7bd7943632a970c4f791db5bcaac8c480aec4adedef3daa6793def4eb46f1f4b59b31b795441b30d3072eb3cb7d0d7b30d3793c2180b8937bce8eede7477645c4b) (.leaf 513 9 0x2525255554262118211808b4ab0444895ac4a5f34a16423083a55a56b50eb23ce212ad12f1dd0cb4be6be6676a160319e426e5b615ad15ef2eab5a3a6a4ad6046a49574263a69ef284655ac5ef4b874c795ac74d2ac4ab24631e9934a5601e3d9cd295a67302299cc993)) (.leaf 22 5 0xe77777fbbb9ddddddce6381d80b2b071dce78e431c8674371198c3fc39c86e3b8e71c15b977747237fbc96ee46eee73bb886e39dce74372b71dd4ddfff71da195a5802ce8639dde7158f330ec3b389871db80869ddc76e076e0edd3b430e7b)) (.leaf 513 9 0x9ef7bde666f7aeee7b3776234f1890607ad20c02ac50c38f4e3331e7131cc467623415694987bc0b6dd026a526789a6f443cc19b40a6948eca3dbf7766333375736bb007311b8e7773ba19b8cdb85731dcf4d2bdb89ab99c5b870ab4c46385d0fb46b132dd747b120c9c08ddcac6f2596ee6232eb2a4834956932d017750617604750692acb5b)) (.branch 92 (.leaf 4098 12 0x7bff3fe2e0fef7bff3ffffaaad9f076e6037ac3e7c721617067ce42cfbefaaab7216721678ffc7c2aab1bd67bc3123ffc78e63faaab3896f0baffdef1cc60e63790535646414d3e258c4766f389678f5ef7caaacaab6f1e1fadeffd8d588df637ad591be7df078e0dffff0846e0b67c97dfc314de1efbc6b19e3eadefa9037bc786d481be785f35246f32db7996d81e3de65b64d2b) (.leaf 257 9 0x214ee4eeaeee533101ab00763c60e1066638bec4e72d3007709c5a687138815a4d6416e28b7287d6ee1260659c2ace205ed26b38e7482ddcb4c4d37043686ad35b05f6516af1e076827bdef1c6c4f03dbc2784acf0eb79e3a6f7874c74cf7bc6668bed17d8091af1f5bc5f60eb41b)), by decide +kernel⟩
theorem q625 : D 21 39 [95,265,100] [334] := (bq625).trace.sound _ _ (bq625).fact
theorem q631 : D 21 39 [95,265,100] [] := fork 334 (q625) (fork 92 (fork 205 (applyLeaf 4097 12 0x253b932b774a4a904620d3ec082182237e32132b37e31237e36fc66fc643b846ada6fc688219bf1881f37120bac821a2bde740cee97fb734fb90464f46bc4180c7283b4ea36379a4b649675745a6472d2362d3d26b69481bd4b1b16888b379283b13babb2d57658e728be5924f32f9686ac5076f21ab14003034b0945b119b130d88c4f1ad88c4f1a13c67623 (by decide +kernel)) (applyLeaf 17 5 0x73b9dc6dddcee7777298e0660160e388678e431ceee7690cf0e07b8cdc16ee39c7fba36e39c3b88dc76e42c25838adcb9c4ee2b421dee3b4b219c72e560eee771b1c01b1f3bbee3b1c7601c1dc1d9d4c07 (by decide +kernel))) (applyLeaf 22 5 0x1c3b9dceff7773b9ac702303b070e1c7198e712c01c2c3bdc96e1c738e391b9ee771ddc4ddcccff070f719b8e16eef77771db8fb9dc4dc96f6b9ee738ac73bb9dbba18e71c46721ffee437198e5300ee1ccc2d9d6c07 (by decide +kernel)))
theorem q632 : D 21 39 [265,100] [] := fork 95 (q614) (q631)
theorem q633 : D 21 39 [100] [] := fork 265 (q587) (q632)
theorem q634 : D 21 39 [] [] := fork 100 (q458) (q633)
theorem lower (S : Finset Pt) (hd : Dominates 21 S) : 40≤S.card := by
 by_contra! h; exact q634 S hd (by omega) (empty_subset _) (by simp [pts])
end WagonLP21
end
set_option maxRecDepth 100000 in
section
namespace WagonTail
def wordP0I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/910
 (((if t<1 then 0x144a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512894492492492492492592c964b2793c9e4f2793c904aa553a9c4e271389c4e271289b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da4d188c46231188d46a351a8d46a351a8d46a61308a45269349148a4532994ca65329944221108847a1940a05022d168b45a5d2e974ba5d2e8e472391c8e47225128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512853c1e0f0783c1e0f07c3e1f0f884422110884421d8ec763d9ed067a4120904824120904793c9d5028140a05028140a05028140a05028140a05028140a04e472399cce673399cce673399cce6733f1f8e0804020100773b9dcee773f9fcfe7f3f9b8dc6c439c4e27d3e9f4e8743a1acde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379a8ba5d2e974c46231188c462311a4d26934980b65b30984be68341a0d0682f178ce673399cce673399cce673399cce673399cce582c160b0582c164b2592c964b2592c990c85633170ca6532994ca542a150a8542a148da6d3695cae572b98cb45a2d144a2552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954884422124924924924a0502390884482313c9e4f2793c8a45271389c4e271389c4e271389c4e270fc80402010080402012c963d26934864326130763b1d8e8a6531f0f87c3e1f0f8944a2510482411c8f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c178bc5e2f178c060301c0b46e36160d46a351a8d46a351a8d46a351a8a05028140a45229148a452321a0b86633130984c2b1589462311509c4e271389c4e271389c4e271389c4e271389c4e271389c3c1e0f0783c1e0f87c3e1f1207446230e08844221108844220c06030180c86432190c884361b10080401a0d05c2e170b85c2e170b85c2e170b85c2e170b85c26130985028110b0582a150a8542a150a83824100783c1e0d068341a09048241608040281407060180c05028140a050280c0602010100201000000000 else (if t<2 then 0x279399cce673399cce673399cce6733299cce6d359acd66130984c6633797cbe5f34974ba5d2e974ba5d2e974ba532a954b2592b95cae4d269349a4f2791c8e472196c964b25944a2492492492492492492492492492492492492491c8ec82411f8fc7e3f1f8cc66331b8f45a2d168a48a31188d46a35178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f0d87c3e190e89c4e25128944a2512894261309854460d0683456110884442170b83c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1df8ff7fbedfd0481c0e06fd8140a05028140a04f87c3e1f3017abd5eaf582c15eef77bc0200fa7b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3cdd4ea753add6f2743c5e0f0783c1deef77bbddeef77b95cae573399cce6733b9d2ed76b89c4f472391c8e4763b1d8e771b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b81aed76cb65b2d96cb65bedf6ab55b0de6f379bcdd6eb75badd6eb75badd6eb75a4d269349a4d369b4da6d369b69b4d06e359acdb6db399cce66385c2d168b45a2d46a351a8cb67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d82c160b0d86c361b2994ca652fd7ec264b2592c964b2190c86432190c86432190c86432190c86432190c85e2f17abd5eb158ac562b1d8ec7603018cc65cae572b95cadd9acd5daed76bb623117cbe5f2f96cba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba55aad56ab55aad56ad56ab55ab55aad56aa954aa558ac5a2cd66b359ac964b2592c964b2592c964b2592c964b2592c964b2592954aa552a994ca6532994ca657abd5ea351ac562b1552a954aa582c160a150a8542a15427d70b85229148a4572b95cae572b94ea753a9d44a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2 else 0xb4da2cf66b2d92c762b0d7ebd60aed6eb959ad562ad57aad52a753a8d4a9f4fa75429b4da6d369b4da6d2a9748a45229947a3d268d46a351a8d44a150a853fa2d068343a05028140a050281409ecfa7d3e9dcee713a)) : Nat) >>> (9*(i%910))) % (2^9)
def wordP0D (x : Nat) : Nat :=
 let i := min x 361
 let t := i/143
 (((if t<1 then 0x1d0781d0741d074e83a1003a0f83a741d0742007c1d3a0e83a1003a0e9d0741d0741f074e83a0e83a0e83a681f0801d0781d340f8340e8340d1a078200741e074d03a0e83a0e83a681c0741d07c1a340e03a0e83c0d1a0701d0741d068d0380e83a0e034681c0741d06c1a340e03a0d0360d1a0701a0681c068d0380d0340d034681b0801d07c1a340d8400e83c0d1a06c1d0741e068d0360e83a0e834681b0741d06c1d340d83a0e8360d1a06c1d0681f068d0360e8340e834681b0681a0681a340d03a0d0380d1a0681a0741c068d0340d03a0d034681a0681a0701a340d0340d0340d170701d0681b068b8380b8340b82e5c1b0741a06c1a2e0d8340d0340d170681a0681a068b8320d0340e02e5c190681a068172e0c8340d0320b970641a0681805cb8320d02e0c02e5c1905c17064172e0c82e0b82e0b970601d0681c05cb8300e8340d82e5c180681a070172e0c0340d0360b970601a0681a05cb8300d0340c0345c180681a060172e0c0340b8380b970601705c1705cb82e0d02e0c82e5c1705c1a064172e0b82e0d02e0b9705c1705c1905cb82e0b82e0b82e50190681706017280c8280b8280a140601a05c1805ca0300b82e0b82e501605c1706414280b02e0b82e0a140581705c16050a02c0b82e0a828501605c1405414280b0280a02c0a140581405014050a02a0d02e0c82850150681706014280a82e0b8320a140541705c18050a02a0b82e0b828501505c1705417280a82e0b82a0a140541705019050a02a0a0280a028501405c1405814280a0280b82c0a140501405c14050a0280a0280b02850140501405014220b02e0a02a0a110541705015050882a0a0280a0284413050140581122098280a02a089104c140501404488260a0280982244130501404811220982808824089104c110441304488260882208822441205c140581122090280a0240a11048140501204488240a0220b022441205011050112209028088240891048110441104488220a0220982244110441404c11220882208822088e04c140441204470240a0220902238100441104c0e1c0802208822070e04011044100387020088220781c38100380e0380e1c0782808826070e03c110440f044701e0881c0981c380f0440e0440e1c078220701e070e03c0e0380e038701c0881c0801c380e038110400e1c0701c0701c070b0340e0380e02c581a0701c068162c0c0440e0400b160601c07018070b0300e0380c02c581807016080162c0c0380b0300b160601605816058b02c0e02c0d02c58160581605816200d0200b0200810050160581604080280b02c0a02040120701606810200902c0b02c0810040160401404080200802c0802040100401004010140a01408014050a030160401402850180802008014280a028100280a14050140501405 else (if t<2 then 0x320cc380d4370c990661a86a1986ac8330d4350cc3264198641906419320c8320d4340c990641906a19064c8320c8320c8325e1a06a19066192f0d02f0c82f0bd78661a86419864bc310c8320c82f5e188641906217af0c4320bc300bd78621785e1785ebc300d4320d02f5e1806a1906617af0c0320c8300c978601905e1a05ebc300bc2f0bc2f5e178641786217af0bc2f0c8310bd785e178641785ebc2f0bc2f0bc2f58188641786017ac0c42c0bc2c0b1605c1785e18058b02e0bc2f0bc2c581705e1785c162c0b82f0b02d0b1605c1605816058b02d0c82f0c42c581686417860162c0b42f0bc2f0b1605a1785e1685eb02d0bc2c0c42c581685816058162c0b02f0b02e0b160581605e17058b02c0b02f0b02c58160581605816290b82f0b02d0b1485c1485814852a42c0b02c0b02c52158581605c14a90ac2c0b02d0a548561605816052a42b0b02c0ac2952158581605414a90ac2c0a42a0a548561485214852a42a0bc2c0b82952150581605416290a82c0b02a0a548541605217052a42a0a4290a42952148581485614a90a4290b02b0a548521485814852a4290a4290a4294c158581485414a60ac260a4260993052148521485298280a4290ac264c140521485213260a0290a4280993050148521384c98280a42609c264c1404c13050132609c2c0a42b099304e160521504c98270a42909c294c138521484e132609c290982b099304e1304c1304c98260a4260a0264c1304c148501326098260a426099304c1304c1404c9826098260982646140521304e13230a0230982308d184e1484c1384c8c270982609826461284c1305011a3094260982608d184a1304c128468c250982609023461284c1184811a30942308c2508d184a11846118468c240a4260a02346120521304e11a3090260982409918481304c120468c24098230a02346120461184611a308c2608c2508d18461184c128468c2308c2608c2346118461184611a00942608c2408d004a10046100408024098230902340120461184611a00882308c2508100441184612040802208c2308c2040110461184410200882308c21081004411840108408022080200882040110401004010200842608c2508100421304612040802108c230842340108461184210200842308025081004211840108408021080200802040100461004410200802008c220810040100461004080200802008820401004010040101d0882308021080e8440e8400e83a742108c20084203a0f840100440e9d07c2008021074e83e100401003a741f0802007c1d3a0f8401003c0e9d07c200741e074e83e0e83a0f83a741f0741d0741d3a0f046100440e9d0782308021074e83c100401003a741e0802007c1d3a0f0401003c101d078200801e074e83c1003a1103a741e0801d0781d else 0xbe2f8be310be2fdc1705c17c5c172b0ae2e0b22d8ad58561585915856a62a0b22b0b029d314c531585314e80a0280a6290a1405014053140509a270a6280a426cd1384d1344d136689a268a02789b344d134501344d9a2689a2689a26ca1304d1344c12a50962809a27895284b1284a1284a942509426894254a1284a1284a12a3892250942488f1c481344a130478e2388e2509223c711c471284711e388e2388e2388f104611c47118448822894238922244114441104411220882208e23089104411047110448822088220882241118411104110608862208821883044211c441184182210822088220c1104411104310608822088820883044110441104417c2187c2087c1f3e0fc44104430f9f07e1f07c1f07cf83e0f8411003e7c1f07c2087c1f3e0f83e0f83e0f9d8802087c1f87cec3d0f83e0f43b761e0821f0801dbb0f03b0ec3b0edd8761d87c1e876ec3b0ec3e0ec3b761d8761d8761db80f43e0ec3c0edc07a1c0761c070e03a0ec3b0ec38701d0761d8741c380e8380e0380e1c0721f0761e870e0390ec3b0e43b701c0761c0741c380e0380ec3a0e1c0701c0761c070e0380e0380e0386a1d06a1c06a1ab50dc380e0380d5a86e1c0701b86ad4360ec380e8356a1b0701c06c1c350d8350d4350d5a86a1c06a1b86ad4350d4380dc356a1a86a1c06a1ab50d4350d4350d5906e1c06a1b06ac8370c8350c832641b0701a86c1ab20d0350d4350c990681a86a1a064c8340d4320cc32)) : Nat) >>> (57*(i%143))) % (2^57)
def wordP0 (x : Nat) := wordP0D (wordP0I x)
def wordP6I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1170
 (((if t<1 then 0x204079060c182f5ebd810204080fdcbd7af5ebd7b0a142850a14284f1e3c78f1c408101c3f7ef1e3c78f1e3c78f5cbc78f1fbf78f214278f1e3c78e5cbc810204080ede3c78f1e3c76eddbb7efdfbf78f1e3c78f1e3c78f1e3c72e5cb972e5f3e7cf9f3e7cf9f3b76eddbb76eddbb76eddbb76e1c3870e1c3870e1c3870e1c3870d5ab56ae9d3a6eddbb76eddbb468d1a3468d1a3468d1a3462c5b366ccd9b366cd9b366c183060c183060c16ad64c97af5ebd7af58b162c58b162c52a572e56ad5ab56ad5a850a142850a12a554a93a74e9d3a4489122448850a64c8d1a3468d1a0408101d3a8911f3e7cf9c3870e1c3264f1e366cd983060a9a345cb9728508962c4c990203878f1a2c60c14204870c14203040403c78eddbb76f1e3c70f5ebd78f1cb978f1e3d7af1dbb76d5e3972e5cb972e5cb972f9f3e7cf9f3b76e1c3870e1e3c78d1a3b76e1c3870e1c3870e1c356ae1c3b70e1f3e7ceddb870e1c386ae1e3c78f1e3c6ee1c3870e1c376eddbb76eeddbb76edc3870e1c3870e1ab56ad5aba74e9d3a74e9d3a74e9d3a6eddbb76eddbb76ed1a3468d1a3468d1a3468c58b16cd9b3666cd9b366c183060c16ad64c992f5ebd7ac58b16295cb95ab56ad428509552a4e9d3a448910a6468d1a0407511f3e70e193c6cc18345ca142c4c8101e3463870e1bb76eddbb870e1a3972e5cb870d5ab570e1c3872e5c376eddbb768d1ab56ad5ab56ad5d3a74e9bb768d1a3468d1c306eddbb76ed1a3468d1a3468d18b468d1a376ed1a3474ddbb768d1a3470e1c3468d19b366cdbb76eddbb468d1a3468d1a3162c58b16cd9b366cd9b366ccd9b366cd9b360c183060c16ad5ebd62c58b14ae56ad5a85095224428d1a34080e9f3864d982e508901ed1a3366cda3468d1a3460d5ab56ad18b168d1a356ad19b366b58b162c58b162d9b366ccd83060c183468d1a2c58cd9b060c183060c182d60cdb366ccd9b060c183060c1a3468d1a2f5ec17af5ebd7b366cd9b060b593264c993264c993264c97af5ebd7af5ebd7af5eb162c52b95a850a15274e9d22448991a0407cf183450b10243582f5ec183060b18b160b56b060c58b05ebd7a95ab56ad64c992f58b162c58c17af58b162c56b162958b17af64b162c58b183060c183056ad62c58ad5ab56bd7af5eb162c58a54ae5cb972e5cb972e56ad5ab56ad5ab56ad42850a12a748910a33c60b1058ad5ab56b162c5aa562d4aa54a95cb972b50a142850b162448ad42850a142850ad72850a14284aa14284ea142850a152a54a952a549d3a74e9d3a448914274e9d3a450a142852954a842952a5549d22450a1020489122448912214891223469d3a44c993264c99323468d1a340711a340910214a910a142991a040810203e7cfa04088fa0407109f3288f9c408101e3c78d9b3070e1b2a70e1c3468d14 else 0x3af4e5cf8f2dfc77ede1bb76dddbf66cd7b34edd7ab4eacd9b5e8d3a74e7d1a31e6d1a74e3d3a74e5cd9b265c18f366c18f366cd8b2e3c78b162c183061c38ae5cc18efe2c18305dbf7efdcb972cdfc17305dbb7f060b172e60c182ddcb972e59bd6eddbb756ddcb176e59b76ee5ca952c58b162c58b972e57af5eddbb162c58b156d5aaf5ebd7a942857a966cd5af5ea54b162857a952a54a962c58a74e9d7af5ea54a952a51ad4e9d09b3264c96f9c53a9428d4a9528d1ad5a850a152a4ca142850a152a549f427cfa74e9d0a14284d9b4a9529f3e7cf9f3264984f27d09936850a3427d09b366cda54a7d0912264f993264ca142850973264b9f3e7cc99324c9932674e9d3a5cb972e5c8912244891163c4891a1c37af1dbb6ac17a84f3264b973244d93326cc972e4c9933a74b91326449122448912244b912244c99326479122447972e44891162ca952a5478f1e3c78f1e241830e04080f5fbf72d19ac57223c7912244891124c98b1644993223c58b162c5952a3c7891244891020478f122448912241891e24a8912244892244891221c3870e0438f1e3c78912244891224183060c18d1a3468d1a1c3870e1c380f5fbc78e5f3b76e1c386addbb46ccd9b360b56ac58a55ab56a14254aa93a748851a0447cf99305cb94224c68c0e1a243871224481162c58b060c48b162437b060c183060c18d1a346870e040810203c88f21c381020408102040870e34081020407b022448911fbf8101fbf7efdfc3870e1c08102040810203d7af5ebd7b0a142850a1427efdfbf7efde3c78f1e3c72e5cbb76e1c3870e1c3874ddbb76ed1a3462c58305abd7af5eb162c52a572b56a1425549d3a448991a34074e1b3660a97203c5098101fbf7efdfc0) : Nat) >>> (7*(i%1170))) % (2^7)
def wordP6D (x : Nat) : Nat :=
 let i := min x 117
 let t := i/118
 ((0xd035cc34c432c031bc30b82fb42eb42db02db02cac2cac2ba82ba82aa42ba42aa429a02aa029a0289c299c289c279c269828982798269825942794269425942490269025902490238c258c248c238c2288248823882288218423842284218420802280218020801f7c217c207c1f7c1e7820781f781e781d741f741e741d741c701e701d701c701b6c1d6c1c6c1b6c1a681c681b681a6819641b641a64196418601a6019601860175c195c185c175c165818581758165815541754165415541450165015501450134c154c144c134814481348124413441244114012401140103c103c0f380f380e340e340d : Nat) >>> (16*(i%118))) % (2^16)
def wordP6 (x : Nat) := wordP6D (wordP6I x)
def wordP8I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/910
 (((if t<1 then 0x945c25194ca5c2994ca656299289439250e4a6532010080451c8a45240200c060301a8a436301808040250d8482c16090301e0f0602014080301408030100400c46231188c46235daed762b3d9acc66b318ac56bb599acd663319acd662d9aedd6e359acd66b359acd662b75bad66b359acd666359accc65b59bad66b2f97cdd6b3158ac562b158ac562b2d96bc5b31d8ac462311bad66b359acd662b1588c45b3119ecb65b75accb5fb51a2d168b117abd5eaf57abd5eb2d96cb623118ac56231186c361ad588b65aad56ac965b2d96cb65b2d96cb65b2d96c465b1188c4622f97cbe5eaf16cc160b0582bd5aad56ab553ad54ea75eaf57ab55aab55aad56ac964b253a614e9856ab55a9f4fa7d3ea45226108844fa7d188c462312693421b9188c3a9d4ea7d3e9b8b67532190c8692d924c852291549238290fc88381f8bc68281787c481a0a8441cc45aad56ab55aad56ac862b156cbf5fafd7cbf5f2ed6cb662b117ec45faf97cbf5faf97cc45b2d988c46231188c4622d98cc46231188be6231188c45f2f588ad6231188c4622ed6cb65b2d96cb65eaf54ebb5cae16cb55aad56ab56231188c4622d56ab55eb1588c160b0558ac562b17abd5ead56abb5dad96ab45a2d168b553a994ca65eaf57abd5eaf57abd5eaf56ab55aab55aad53ac558a65325d2e97532793c974ba5d069e45a2d1683419b4da6d2d18cc6632d1689051240dc7c371709c32190a2d54ca6532996cb65b2d96cb653ab95cae56ab94ea75b2d56aae56ab55cad5aa5d6ab55aad56ab55aadd6ab55aad56ab55aad55ab55aad56a9e4f2d56aa753a9d4ea753ab1589753a996eb55aad56aa953a9d4ca65329958ac562d56a9f4fac53a9d4ea753aac562b14ca75325958ac562b158ac562b158ac532994ca6532994ca6532993c9e4f28d46964127514924920914823a1d0f87c3a1d0c46834140a0431e8cc5a230f0612c964b29d4ea753a5d3e9e4fa5d2ea74f27d3c9e4fa794c82532994ca6532994ca6532994c9e4ea994ca64ba5d2e974ba753a824ba5d2c96532992e964b2593a9d54a9d4ca645a2d46a351a25128944a753a9d4b25d2c954aa05029d4ea753a9d4ea753a964ea592c964b2592c9645229148940a04d8813d9b0b26127908582240a05028140a5d2e9745a09168b362592c964b2592c964b2592c9640a592c7339a590482412090289412052c9641205028136205229139209048040201128944a25128940a25028140a04e67a359acd66b359acd66b4120904823a1b0e8732c2050281409cd027340a04c060361b0d86c359b0d6583d1e8f45f2f9c8e46b391c8e472391c8d66b359acd6602b91cae572b9b0b05830980d66b359acc06b30160ae572613098582b97cae582c11c9c571b15c9a472615c984c261308c3c1b11c8e46130f08c3c1e0f07826 else (if t<2 then 0x2452893c9e4b209449a4d2290482372093c8647269348e4d258ec8643229348a3d2490c823f1a9148a41209045635218dc763b2090476411f8bc5e371b8dc6a351a8e48239188b45a391c8dc6a33198cc52391c8e46a351a8a43a1d148ac622f1a8d45e35168d46621148d45629148a45a351687c3e1f168b45a2b1489c4e270d8b45a290d8342e0d0681389a70d8ac3a1d1588c4229148a452291487c522708874521d0d86c3e290f84c4a0f0787c3e1b0e86432190682c3e1f0f87c361b0d86c1e0aff7939a0b0e8341a1d0984c22110e86c361b0d86c36110d80c060d0d8341a0b0583c1e1b078142a150083c1e0b06834120aff7f3fa0f0783c1e0f0582c160b0381c01fcfe7bbddf4f77bbe9e2f16cb659cce5d2ad44883cc15fcfe7f419ff027fc0a050180c060b0582c160b0182c1608fa7fbfdfeff7fbfdfd0582bf9fd008341600fb81c0e06f980401fefe7ebd9ed008040201007f3f9fcfa7d3e9f8ea753d9d4ea75361c2e163ae5609c483f9ecf67fbfdfeff7fbddf6fa7bbddfefb7d3e9f4fe7f3f9fcfe7f3f9fcfa7f3f9fcfe7ebc1e0fe7f3ddeef77bbe5f2ea7bbd9ecfe7f3ddecf67b3e5f2fe7f3e5e2ef77bbdd2ef7cbe5f2f67bbddeef67abd5eaea74ba5d2e97cbe5f2f97cbe5f2f67b3d9e0f074b5daed76bb5dc0d766b358cc65c30170b8602e15eaf57aa9369b43a1d368f47a3d0e8738a3cf0782f178ce5e33950a83b1d8c8642b0e88426100481dd2e974bddeef7753cde2f1783a9d4f778bc1e0f16bbe1ecf67b3d9ecf67c3d9ecf67b3c1ecf6783a9ded77b381ecf6753bddeef77ba9d4ea74ba5ecf6773a9d2e96bba5deef7b3bdc2e17a3d1bedf6fb7dbeef77bbdd2ec753a9d4e9743a1d0e96bb59acd66b3bddeef77bbddeef77ba5d2e970381aee56fb59acd662b158acc62b4998c562b158ac5663157ebf5fafd6eb75baa5529a4d2a542a150a85349a4d219428e47218e070471dcee7f381dccc662e92c9641208e854310e05c1a0b6f359bcd66b359acee753a9aee471b85c2de6bb5dd4e970b85c0e162bb9d2e974ba5d2ee773b5d6e974ba5d2e974ba5aedf62bb9d2e9663b9d2de6bb5daed77237dbed065379b4d76b359acd6773a5d2dd6bb59acc562b59c8df773a5becd73b95cae56b32d96cb65b2dc8df6fb59bcde6db6daed76b355aad56ab11bcc56231188c472391bcdf6fb7dbedf6fb79a0d06fb59acd66b35998cc6632d88ca653158ad168b4596cb6231188c4622f96cc45b2d96ccb65b1188c45f2f97cbe5b30984be5f2f96cb65b2d96cb65b2a16ca85f2f96cb6572b95cae572b950b359ab950a8542a15099542655cae5428140a0502654aa55026532994ca15328550281328d46a351a8d42a51288d42a150a6f429bd1a8d429d8ec763b1f8fc76379bcb86f2e1d8ec6f32994ca65329a8ca5c else 0xa4d228d47a25168543a04fe833ea0cf67f3e9dcfa753c9c4ee73399b4e267339bcca6d359a4c26f35964c667359a4ba6535994b6612f95cca4f2c984be532c96cc25b2896cb2552d95cae512693cae572991c8e4f28)) : Nat) >>> (9*(i%910))) % (2^9)
def wordP8D (x : Nat) : Nat :=
 let i := min x 329
 let t := i/315
 (((if t<1 then 0x290a82fa42a0ba80a82ea02a0b680a42ea0290b680a42c9c290b670a42c9c280b670a02c9c280ae60a02c98280ae609c2c98270ae609c2a94270ae509c2a94260ae50982a94260a6409c2990260aa40982990250aa40942990250a230942a8c250a63094288c240a63090288c2409e20902988240a220902788230a2208c27882309a10902684230a2108c27842309a108827842209a108825802309a008c25802209e008826802209600842680210960084247c22091f084267c21095f084247c20095f080247c2008de084237820095e08024782008de07ca0781f091e07c23781f089d08022741f281d07c25741f091d07c23741f089d078a0741e27dd07827741e091d07823741e089d07821701f281c07c25701f085c078a0701e27dc07826701e08dc07822701e085c074a0701d27dc0749e701d099c07425701d091c07423701d089c07421701d081b0789f6c1e099b078216c1e081b074a06c1d27db074246c1d089b074216c1d081b070a06c1c27db0709e6c1c08db070226c1c085b070206c1c07da07420681d07da07022681c085a07020681c07da06c9f681b279a06c24681b08da06c22681b085a06c20681b07da06c1e641c08190701f641c079906c23641b089906c20641b07d906c1e641a091906822641a085906820641a07d90681e601b081806c1f601b075806824601a085806820601a07d80681e601a0758064236019089806421601908180641f601907980641d60190717068205c1a07d70681d5c1a0717064235c190897064215c1908170641f5c1907970641d5c190717060245c180897060215c1808170601f5c1807970601d5c1807170601b5819085606420581907d60641d581907160641b58180916060225818085606020581807d60601d581807160601b5817089605c215817081605c1f5817079605c1c581706d506020541807d50601d5417089505c215417081505c1f5417079505c1d5417071505c1b54170695058225416085505820541607d50581e541607150581b5416069405c20501707d405822501608140581f501607940581d501607140581b50160694058195015085405420501507d40541e50150694054194c1608130581f4c1607530581c4c150853054204c1507d30541e4c150753054184c140893050214c1408130501f4c14079305019481508120541f48150752050224814085205020481407d20501e481407520501c4813089204c214813081204c1f4813079204c18441408110501f441407510501c4413089104c20441307d104c1d4412089104821441208110481f4412079004c1d4012085004820401207d00481e4011089004420401107cf044223c11080f0441f3c10084f040203810084e04020380f088e03c20340f088d03c20340e080c03820300d080b034202c0c080a03020 else 0x310cc36c0320d6e0c033b82f0d2d0bc32b42e0cec0b831ac2d0c6b0b430ac2c0c6a0b030a82c0bea0ac30a42b0be90ac2e) : Nat) >>> (26*(i%315))) % (2^26)
def wordP8 (x : Nat) := wordP8D (wordP8I x)
def wordP11I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1365
 (((if t<1 then 0x249249249249249249249249242a328a28a2892c924a24a24924924924924924924b24928924924924928a28a28a24924b2c924924924924924928a28a28a28a2c924924a28924a2c924924924a24b2cb24d28a28a28926328a28a28b8e38ca8ca2a38e32e32cb2898e38e32e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e32498a224924924926220a20924824920820820920820822224820a28820820820820924924926228a24924920926228a24924924820820820820824924924924924926288b28824920888928928822228822224888a20888924c24924926224922228924924926288924926288a8898a22492628a288c2628a28a28a28a28a28a288a8a28a28892228a28a28a28a28a288a8a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28882082082082082091c71c71c72081c71c71c71c72081c71c71c71c71c92092471c71c71c71c72082082082092492082071c81c82092482082081c81c71c71c71c720820820820820820886130a2491c82072072471c72471e12072491c884c2ca2082082082081c920820820884822184b2482082088618488612e186186186184a8618618613618618618618618618618618618618618618618618618618618618618618618618618618618618618618471c71c71c71c71c71c81861861871c61c71871861861881871c61861861861861881861861861861861c71c71c71c82081c71861c61c82082071871861871c61861861c71c71c72081861c71871881c61882061871882062ca2471c71c71c61c71c71c71ca1e01e08073602202088208202208208208208208208208208208208208061861861861861861871451451851861851451471861451451451471c51461451451461861861861871c61851461461c51861461851451451451861861861861c71451461851451457c91861861861851861c71c618618518619f24619f7df7c87c87df7df7df7df7df7df7df7df7df14514514514510410510510410410614510410418610510410410514518618518410518410410410410414514514514514515e10410514410410410610514514514510510614514510414514514511e78579e79e79e1041041041040c30c30c30c31450c40c30c30c41041041451441031430c30c30c30c31040c50c50c31041041031031041031061040c30c30c30c30c30820820820820820820c30c31041030c40820c30c40c30831c60c30c30c30c30830c20820820810410410410410420410c30830830810410010400010410440810410400000000000c1000 else 0x1d71b6da6996586186575d65d85965565965955155555945545145545135145145145534d34d34d34d34934d35135124944d34d24514524914934934514514d24924924514504104114514514514514504504114114514504103cf3d03d041041040f3cf3d04104113d03cf40f3cf3d340f41041040f3cf38e38f38e38f3cf38e38e38e3cf3d038e3cf38e38e38e39238f3cfa0f3a8a2838e38d38d34d34f34d34d38e38e34d34d38e38e3a73ce34d3cf34d34d44e38d3ce38e38e3a79cd34d30d30c30c34c30c30e30c34d34d30c30c30d34d34d34d38d30c38c30d30e31140d34c38d34d40e34d36636698c9a69a69a69a69a69a630c30c30c2cc2cb2cd2cb2cb34b2cb30c30d34c30c34c2cb2cb30c30c30c30c34c30b30b34b40f30c2cc30c30c30f94c4a530b9659659659652cb2cb2cb2cb2ca28b28b28a28c28a28a28c28b28a28b2cb2cb2cb30b2cb28a2cc28b28a28a28a2cb2cb2cb30a28c28b2ca28c28a2ca28a28c30c28e2cb2cb28a2cb2cb2cb2e42ca924924924924924924924924924924924924924924924924) : Nat) >>> (6*(i%1365))) % (2^6)
def wordP11D (x : Nat) : Nat :=
 let i := min x 40
 let t := i/41
 ((0xa6a5a4a3a2a1a09f9e9d9c35343231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817 : Nat) >>> (8*(i%41))) % (2^8)
def wordP11 (x : Nat) := wordP11D (wordP11I x)
def wordP12I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1170
 (((if t<1 then 0x162c52b162c58a952a58b162c58b13ac58b162c58b162c58b162c58b162c54a932b56ad4ad5aa952a54a952a54a53a952a54a952a562c58a54a9529d3a952a55ab52a552a54a952652a54a952a54a952a54a952a54a850a1428529d3264c9952952a952952a54aa4e994aa54a95294e993264c9d3264c9d3a74e9d3a64e9d3234a99224489d3264e9d324468d1a4489922648911a3448d1a2468522346911a3428102340850a14285020407d01e42810a03c74e9d3c78f1e3c74e9c3a6cf1d3c74e9b3468d1b366cd9a3464d183668d9a305cb983060c172c5ca982e60b972a50a152a549942454a1524448922448890223c9111e3870f1e3460f1c3058b183050c162848a142040710183050c10204060c102020402850993264ca54a94ca54a952a53a752a54a952a54a952914a952a54a952a54a94ea54a952a54a952a54a94ea5428509932a549d3a74e9d3a74e9d3a448993264c994a952a54a94c9932648993264ca14264c9d3a74e9d1a64c993264c993264c993264c992a54a95324468d1a64e9d3a74e9d3a64c993264c9d3a74c911a346911a448912244891224448d0a1488d223488d0a040850a1427d01e42810a03c74e9e3c78e1b3c74e9b3468d9b3660d9a3460b983060a982e54a152a48a92224890f243c78f1e3060c182850a10203264a951a3468d1a64c991a64c993264c912244c993264c993264c9932646913264c993264c913264c993264c993264c912a34e9d3a74c91224489122448910a3468d1a3468d1a34c993264c8d1a346952a448911a3468d1a3468d1a3468d1a24489123428102048912244891223468d224468502040850a0427cf1e427501e3a70d9d3668e9a3460c172a5ca942a50912223c88f182c50a108d12040811a3468d1a3408d1a3468d0a1468d1a3468d1a346791a3468d1a3468d1a3468d1a3468d0224489120409122142850a1428509e40811a3468d1a040810204081020408912040850204081020408102040750a142850a1408102140810a142850a04080f1d3a78f1e3678e9b366cd9b3460c183060b952a5090f1e3060a1420f9d3a8102040750204078f204081020408101b40810204081020408101d3c7d0a13c78f1e3c78f1b3a74e9d4080e9d3a74e9d3e7cf9f3a74f1e3c74e9d3a74e9d3a74e9c3868d1e3c78f1d3a74f1d3a78f1e3a74f1d3668d9b366cc1b305ca97243c60a3868d1a3474e9d3a6ce9d3074e9d3a74e9d3a74e9d3670e1a3478d9b366cd9b3468e9d3468d1a3068d9b3468d193264d9a3468d1b3468d9b346cb983060c972e5cb973468d1a3460d1a2a68d1a3468d173264b973060c18305cb953060c172e5cb973060c183060b98305cc142a44a14285ca152e5cb972e5cb972854a142850a142854a942844a141e50a12224c89224489111e44891183880e1e3c78c else 0x2b55a9529d3a54a8d1a3468d0a3428509d4274e9d3e64e993264c99325ca99363ca992e5ca952e54a95263ca891e4c98f1e3c98f1e3c78d1e4488b162478f1e244891224489121c189162c28509fc1890624489121c3830a14187060c2830603e850614282f1f417d060c183060407cf9fbf7cf9f3e7d01f3e7cf9f3e7cf9ebd7aedfbf7cfdfbe78e1c3b76f9f3e7cf9f3c7af5dbb7ceddbb76edebb76eddbb76eddbb74e9d3878ede396cd9ab56aa93b876e1cbb76eddbb76eddbb72e9d3872edc3870e1d3870e5c3870e1c386eddbb66ae5c3870e5cb970d9b335aa9ab86ad9c3870e1c3870e1c3870e1c376ad5b386ad5ab56ad5bb56ad9b356ad5ab56ad1ab364c9b366ad5ab66cd9ab366cd9b362c17b05ebd6ac54a93a64884f1b30d5a3264d593566d5ab56ad5ab56ad5ab56ad1a3266cd9b366c99356ac993268d193266cd9b264c993262bd7b366cd93266cd9305ebd82d5ac16ac58a95294e9109e36c97af64c993264bd93260c193264c993264c993264c993264c98b162bd7b364c183060c182d5ebd7b264bd7af5ebd7b162bd7af5ebd6af5ebd7af5ebd7af5cb972d58b162c60c182f5ec17b060bd62c5aa94a952a54aa4c9d3a6488d1a346911a04280f1d386cf1a346cd9a3068c172c54a15284888f1e3058c1428406080d72c58bd7af58bd7af5eb56af5ebd7af54bd7af5ebd7af5ebd7af5ebd7af5eb56a95cb182f5ab56ad5ab162c58b17af58b162c54b162c5cb162c5ab562c58b162c58b162c58b162c56ad5ac54a54a952b56ad58b162d58b56ad52a54aa54a94aa4e9d3a64c9d4a64c953264c9d3234c911a3468501f3c8501d3a78f1d3a6ce9b3468c983668b98305ca94284890f1c3c60c142030456ad4a952a54ac) : Nat) >>> (7*(i%1170))) % (2^7)
def wordP12D (x : Nat) : Nat :=
 let i := min x 86
 let t := i/87
 ((0xc833c432bc30b82fb42eb02dac2ca82ca82ba42ba42aa429a029a0289c299c289c279828982798269427942694259026902590248c258c248c238824882388228423842284218022802180207c217c207c1f7820781f781e741f741e741d701e701d701c6c1d6c1c6c1b681c681b681a641b641a6419601a601960185c195c185c175818581758165417541654155016501550144c154c144814481344134412401240113c113810340f300e2c0d : Nat) >>> (16*(i%87))) % (2^16)
def wordP12 (x : Nat) := wordP12D (wordP12I x)
def wordP14I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1365
 (((if t<1 then 0x28a28a28a28a28a28a28a28a282ca28c30c32628a2a728c28a28a2a634c2cb2cb98d34c30a2cb34b2cb2cb2cb2a72cb2ca28a28a2cb98a28a28a9cc2cb9cb2cb2cb2cb2a738a2a728a28a2ca2a728c30b28a28a9cc30a30a28a9ca9ca9e79cc9ce2a79e79e79e79ca9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e798a2492492662cb2c99492669892ca24924926630b2ca2a69a594c2cc2ca28a28a2a698a2a62892492499a62a698924924924998a2a524924924998b98a28a9a628a2a698c28a98d24926626624926698a2669899a62892669892662cb2c99a62c92492499a62669a69a63269899a69a628a9a69a69a62669a69a69a69a69a69a69a69a69a69a62669a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a698a24820820a2892882082082082892082082082082659242c924924926594b28b2492092482499652652652482082082082252659482082089652492492c82082089652a524926594924996540b24924d30820820820894822594894a22520820820820b28a2882882082259489659659652e528a2499659489652a59659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659659489091c71c71e42492471c71c71e49072481c81c71c71c71c82072892082082088c92882072082081c82082082082071c71c71c79089071c71c71c71c72082082071c726420b20820820790b1c71c79071e42871e41e42471c71c71c71e42491c71e49079249242249079249249249249249249249249249249249249249249249249072061862082082082061861868c62071c61861861c78892071c71c92492081c71c71e32881ca1c71c61861861a31e31868e31c71c92462461868cd2081c81c71c71c61a32861861861861861868c82068c61861861861862081a38c71a38e38e38e38e38e38e38e38e38e38e38e38e31851471c71c71451621471451451451862061862072071861861a21861451451461a21451451861451458878a28868868861a21861622451451461481451451471c71451c51451451458858a21c71628a28a28a28a21441041061861041041051451c61c61451451611611451041041051041451041041041451441211441211861841061041041211861030c30c31451450c30c30c61041831048048040c30c30c30c380410410a0c30c30c30c30c30c30c31430820841020821430c50830c20820c30c20820830c30420840410c2081041041042081042041000000 else 0x1f79d71c6da69a65965a6576186585975d65975705965955555575555945555565555545145945545144d55145174d35534ef5145534ae4d24d3592492494492b944d24534d15124524924514d24925514514514d145145049241045241146d450410410412451451454410411410410412410412b503d13cf4913d04104103d03cf3cf450410410b133cf3d03cf3cf44f44fb2c3ecb2c39040e40e39141044f3cf3cf3ce3ce38e40f3cfaeb3d238e3ab3ce38e39041038e38eacf3abacd3cf34f34d34d3a940e38f40d3aa38d39034d36a3ce38e38e39134d34d36a34f34d34f3cf34d34da90a8f3aa36aa8daaaaaaaaaaaaaaaaaa36930c38e32930c30c30f34d38f30d34d34c30c30c30c34d30c3a934d35034d36940c30c38c30c32938c30ca69329a4ca69a4ca69a69a69a6930b2cd34d34d34b2e82cd2cb2cb38c30c30e38d2cc32830ca0c30c2cb2cb30ca0b2cb30c2cb2cb48d34c30c30c30c2e83cb2cb2cb2cc2cb2cd34c2cb2cb34d2cd2cb2cd2cd2e8a0ba28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28) : Nat) >>> (6*(i%1365))) % (2^6)
def wordP14D (x : Nat) : Nat :=
 let i := min x 48
 let t := i/49
 ((0xacaaa9a7a6a5a4a3a2a1a09f9e9d9c9b9a363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817 : Nat) >>> (8*(i%49))) % (2^8)
def wordP14 (x : Nat) := wordP14D (wordP14I x)
def wordP15I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1024
 (((if t<1 then 0x38343939393d3c3c39383b39393738343333343335333433333434332f3438373733383634343238332f2e2f302e302f322e2a2f33322e312f2f2d2e2a292a2b292b2a29252a2e2d292e2c2a2a282925242526252824202529282427252523201f2021211f1b2024231f242220201e1b1b1c1a171b1f1e1a1b1b19171718181613171a191717151314121316151313110f100f12110f0f0c0d0c0c0c0b0a0a0a09080807060504030201003d3d3d3d3d3c3f3f3f394242423e3e3e3e3e3d4242423d423e3d393d393939393939393939394141414141413d3d39393939393d3d3d33333e3e3a3a393a3a393939393939393e3e3d3d3d4141414141393c3c3c3839384141413d3d3d3d38383838383c3b3b3b3b3b373c3c3c3c3c38383c383838383834383838383c3d3d3d3c3d3c3c3c3c3c3c3c3838383838393939373535343334343433333333332f34343837383734363434322f2e2f302e2a2f333233312f2f2d2a292b292a2e2d2c2a2a28252426252928272525201f2120242220201b1c1b1f1b1b1718171a17131416130f10120f0c0d0c0b0a38383838383837373a3a3a343d3d3d3d393939393939383d383d3d383d39383838343934343434343434343c3c3c3c3838343434343434382e3939393839353534353434343434343939393938383838343c3c3c3c343733333c383833333336363236373737373733333333333333332f3333333338383738383737373733333333343434302f2f322e2e2f2f2f2d292b29292a2d2a2a2e2628252121202420201c1e1b1b18171a1413100f0d0c33333333323535353534342f383838383434343433333838333833332f2f2f2f2f2f2f2f37373737332f2f2f2f2f3333333329293433302f302f2f2f2f2f2f3433373737373332323232322e32373737333333332e31312d312d323232322e322e3333333332323232323232322e2e2e2e2e2e2e2e2f2f2f2a29292a2e2c25242629242725201f2024221b1a1d1a13160f120c0e0a2e2e2e30302f2f2a33332f2f2f2f2e33332e332e2e2a2a2a2a2a3232322e2a2a2a2a2a2e2f2e2b2b2b2b292a2a2a2f2f2e2e322a2d2d292d32322e2e2e2e2e2e2929292c2828282d2d2d2d292d292929292e2e2d2d2d2d2d2d2d29292929292929292a2a2525242425251f2020221a13120c29292929292b2b2a2e2a2e2e252525252d2d2d29252525252429291f1f292626262624252a292d25282824292528242423242424242428282828282829242424242925201f1f24242424241f2626252529252924202020202828202024241a1a212121211f2524201f1f1f222223231f242423232323241f1f1f24201a171f1f1a211b20241f1b1b1b23231b1b1c1b1b1d1d1d1a1a1f1a1c1b171f1a171e1a181e1a1a1a1a1a1615161817161319161616161612 else 0x8a89878885868084817d8382807e80807f7d7b7d767d7a7a777c72727a787676767676766f737976766e79767674727272726a6f7272697175727270716e6e6e6e6e6a696a6a6a6e65656d6e6c6d6969696969696966656566696b666966666969696067666d6969696565656565686565656561656761696561656865655b5b62616464606468656565635f64646060606060606564606060605b5757605c65655c60645c5c606056605c5f5f5b5f6460605e5a5a5f5f5f5b5b5b5b5b5b605b5b56575152525442395b5d575c5c605b57575f5f5757575b5b5158575a5a565f5b5b5b5659595a5a5a5656565656565b5a5a5656565656525152473e56585257575b5b565656525252525a5a56564c4c535a555555515a5a5656565151545555555151514d5151515656555551515151514d4d4d4c4c4c4d4b49484b4848433f3e3e39302f262551515151534d565256565151514d4d4d5555514d5151474e4e4e4e4d5251554d504c55515151514c4c4c4f50504c4c4c4c4c515150504c4c4c4c4d4d4d484848484443434343433e35342b2a4c4c4c4e4e4e4e4d4851514d4d4d51514c4c484848484850504c5048484c4c4c42424d4d494949484848484d4c4c50484b4b474b50504c4c4c4c4a464646464b4b4b4b4747474747474747474747474c4c4b4b4b4b4747474748484243423e3e39413d3e39383c39373834373338342f2a2f2b292a292a28252620252825251f201e1c1e1b1b17141313100f0f0b0a0706474747494948434c4c4c4c4848484c4c474c43434343434343434b4b4b4b474b43434243433e473d4748444343434348474847474b434646464242464b4b47474747424245414141414646464642424242424242423e4242424242474746464646464242424243433f3e3e3d413d3e3e3e3c3d383839383839393c383b393d3435372f34302e2f2e332f2d2a2b2d252a2d2a2a26242529292320212320201c1b1817171413130d0c0908424242424242424444443e474747474343434342474742473e3e3e3e3e3e3e46464646464646463e3e3e3e3e394242423843423f3f3f3f3f3e3e3e423e4343434242424246463e4141413d3d3e414646424242423d3d3d3d3d414040403c414141413d3d3d3d3d3d413d3d3d3d3d393d3d3d3d3d4241414241414141413d3e3e3d3d3d3d3d3d3e3e3e3c3d3a3a3a3a3938393939383c38383d3c) : Nat) >>> (8*(i%1024))) % (2^8)
def wordP15D (x : Nat) : Nat :=
 let i := min x 138
 let t := i/139
 ((0xc432c031b82fb42fb42eb02eb02dac2cac2aa82ca82ba829a42ba42aa429a02aa029a028a0279c299c289c279c269828982798269825942794269425942490279026902590248c268c258c248c238c2288258824882388228821842484238422842184208023802280218020801f7c227c217c207c1f7c1e78217820781f781e781d7420741f741e741d741c701f701e701d701c701b6c1e6c1d6c1c6c1b6c1a681d681c681b681a6819641c641b641a64196418601b601a6019601860175c1a5c195c185c175c16581958185817581658155418541754165415541450175016501550144c164c154c144c134815481448134812441444134412401340123c123c11381138103410340f300f300e2c0e2c0d280d280c : Nat) >>> (16*(i%139))) % (2^16)
def wordP15 (x : Nat) := wordP15D (wordP15I x)
def wordP17I (x : Nat) : Nat :=
 let i := min x 1895
 let t := i/1365
 (((if t<1 then 0x279e79e79e79e79e79e79e79e72a636634d3652cb2e62ca2cb2cb2e538b38d30b94924924930924c34c30a30c32638b24d34b2c924994924924998a30a98c38c38e2c926634b2e62cb2492cb2662cd2cb2cd34d98d2cb26630a98c98d9a698f98a2a69a69a69a698b9a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a694996530a26594c32590a2a594a24928a28a2a534d28d2c896490820820b2892cc2e594b2652e594e2c99652a596594c28830a94822420820828894994b24b96534b2e594d34894c28a9652a528a2a594a22594a96528a96594c32538c2a596522594b2499652e596596596594c9659652c99659659652659659659659659659659659659659652a596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596596594b20b2482cb28a2e42492492492082492492492492a48e330c2ca2482879071c71c71cc1c72ca9242a42242a434d28820a22426490b2c92c99241c91c71c71c72479242242882a490c28a92430c3092492c92492492499091e490990b2649242cb2cb20e34b2481e428822490a9249249243a434a2889249089249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249078ca2881ca2638ca2a38882082238c81c72072082082082082882c92ca2481c98861861862c91c618a2478cd2492e38cc2472478c88e38ca2881882061892061861861e324e2c92c82068ca2082238c82232c81a32232888ca28a20a1e32862471e38c98e38e31e38c78e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38c62491c888d2c92472628471c78871861871c71c718784a2212881851451452881852622cb20b1a220f3481881a21e22458a21471c514514514588918920920a2871c51622471c71c788924624788b1c78893cd2081881872492228861a28a28a28a28a28a28a28a28a28a28a28a28a21481a12081881861a11851461861861462491c610410424710826184784a2078491a12061841041041048458618478478491e124612120618618610b18814818a2061881211c51c51868478618481618618618618611071851071861451451481850c30c32071851601a01062471861851c30c30c30c51432061451601431e02471451031841051a01c60c61440c61851851041041071c50821867c57c32061451461047c714414b1042062061430c50c31051441431451430c31861010451440c31831030c50841040820800030430441040430830c10400800c30c1 else 0x1e75e6dd69965b6187176965db59955659761852f5556565945945d65d35965145946134d54d55955534935535d65124ae56e4d559446d4914965534d14d1b54b544924945125534134d14d14534536124904944134514514d345148f3d24ac41240f3cf3d04904943d345145144f4534cf490415b114924104ce39149144f40e38e38e3d13d34cead241039040e41239150faeb42baeb45144f38f3d23cd35039141039034d34d390390aaa4913cf3ea3cd3cf4513cda9038ea8e3aaa8e41038d38e38e3e84513cc30c3e934f30c30c32934f34f44f45038e38e3293903a941038ca4f34da53a4f369369a4ea69a69a69a69a69a693283cd3cf9e834d34d35040e2cb2ce38e32844e30c3cf2cb2cb32838c39340e4283cd34b3cda0f3e82ce30ca283a8a0ca28a0da28a28a28a282ce32749038e38c32730b30c30c3cf38d30a28a28d2a734d9cb9cd40d2cb30a9ce28e28a28a28a38b38d2cd3cc28c2a738c30c30a30c30a30e30c30e38e38c30a34b2ce3502e79cc9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e7) : Nat) >>> (6*(i%1365))) % (2^6)
def wordP17D (x : Nat) : Nat :=
 let i := min x 47
 let t := i/48
 ((0xacaaa9a7a6a5a4a3a2a1a09f9e9d9c9b9a363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918 : Nat) >>> (8*(i%48))) % (2^8)
def wordP17 (x : Nat) := wordP17D (wordP17I x)
def word (x : Nat) := (wordP0 x <<< 0) + (wordP6 x <<< 60) + (wordP8 x <<< 80) + (wordP11 x <<< 110) + (wordP12 x <<< 120) + (wordP14 x <<< 140) + (wordP15 x <<< 150) + (wordP17 x <<< 170)
def nWords : Nat := 1896
def flags : Nat := 0x802008020080200802008020080200802008020080200
def coef : Nat := 0x401004010040100401004010040100c0300c0300c03
def comp (i : Nat) := flags - 16*coef - word i
def rows0 (x : Nat) : Nat := (if x < 1 then 0x35736535b37236536f37237e35b3723613873723843873993653933723b438f3b03ae3cc3723b43873db3ae3d63d43fd35b37236138737238438739936138736a3a33873a03a33ba3723b43873db3ae3d63d43fd3873db3a341b3d440a40748a3643923713b33923af3b33953713b33863da3b33d53da3b63733b83893e03b83f83e03e73893e03a64243e04554244303713b33863da3b33d53da3b63863da3a241a3da40941a3dd3793c53913f23c54403f23ee3913f23b243b3bd4613e942935836735c37736737437738135c37736338e37738a38e39c36739d3773c03963b93b73d13773c038e3eb3b73e13de40d35c37736338e37738a38e39c36338e36e3ad38e3a73ad3be3773c038e3eb3b73e13de40d38e3eb3ad4663de42541c49236238b36d3a838b3a43a83ab36d3a837e3cc3a83c83cc3cf3803ce39b3ff3c43f83f13e839b3ff3bc4993f147a49743736d3a837e3cc3a83c83cc3cf37e3cc3993fd3cc3f53fd40438c3e33a942b3e347942b4363a942b3cd5303d248e40545c else 0x35536135936a36136836a37835936a35d37b36a37837b39036138736a3a33833a039e3c336a3a337b3c739e3c33c13e235936a35d37b36a37837b39035d37b36539337b3903933b036a3a337b3c739e3c33c13f037b3c73933f43c13f03ed45d3603863693a238639f3a23c23693a237a3c63a23c23c63ef36b3a637c3ca3a63df3ca42337c3ca3973f93ca4233f94493693a237a3c63a23c23c63ef37a3c63923f33c63ef3f34453703b23853d93b24003d944b3853d93a14103ac4073d046c35636335a36e36336c36e37d35a36e35f38236e37d38239836338e36e3ad3883a73a53cb36e3ad3823d33a53cb3c93f735a36e35f38236e37d38239835f38236739d38239839d3b936e3ad3823d33a53cb3c93fa3823d339d40e3c93fa3f646835e37e36639937e3943993b53663993753ba3993b53ba3dc3763bc38d3e43b13df3d742338d3e43aa42c3d742340f50d3663993753ba3993b53ba3dc3753ba38b3e23ba3dc3e243f37f3cd39a3fe3cd4233fe52939a3fe3bb4803bf45e3ea53c)
def rows1 (x : Nat) : Nat := (if x < 2 then (if x < 1 then 0x26b27127227a2822912942a427227a27c2882942aa2ad3102812902932a92962d82b22fa2932a92ac2f629d2fd2c332126c27327427d28629729a2af27427d27f28d29a2b32c231c27e28b28e2a02a62d82de45228e2a02a42f02b647833848d1bb1bd1bf1c21c91ce1d31dd1bf1c21c41cb1d31dd1e62561c81c11d21ca1d41d61ec1fc1d21ca1e51d11da1d92051f61bc1be1c01c31cd1d01d81e31c01c31c71cc1d81e322a2601c51c61ce1cf1de1d72672001ce1cf1dd1e01f81ff337220 else 0x49a4a249c4a74a24b84a74c449c4a749e4b24a74c44b24d94a14ba4a64c64a84c94b34e54a64c64b14dd4ab4d24b94ce49b4a349d4a94a34bc4a94c849d4a94a04b74a94c84b74e049f4b44a44c04af4d14be5424a44c04ae4d54b54ee4c14d8) else (if x < 3 then 0x26926d26e27527c28828a29c26e27527628028a29c29f2c027b28728929b28c2b02a230928929b29e2bf2922f12ab31226a26f27027727f28d28f2a327027727928428f2a32a72d72782832852952992b02b732e2852952982ae2a532d2dd34a else 0x54454c54655054c55c55056554655054855755056555757054b55e54f56655156955857354f56655657155356c55d56a54554d54755254d55f55256854755254a55b55256855b57254955954e56355556b56157754e56355456d55a57456456f))
def rows2 (x : Nat) : Nat := (if x < 4 then (if x < 2 then (if x < 1 then 0x3873d43a34073da4204123e938e3de3ad4183cc4963fd40512813512c14213417914117e12913912d15913119613d1ae3873d43a34073da4204123e938e3de3ad4183cc4963fd4050b40b90b60f80bb0eb0e51020b50bc0b71010b81740e21ad else 0x3993fd3ba4893b642f3d842839c40c3be4913cf43540445b) else (if x < 3 then 0x1bf1d31c41e61d21ec1e52051c01d81c72291ce2671dd336 else 0x5d55db5d75e65da5eb5e55f55d65df5d86095d961f5e2661)) else (if x < 6 then (if x < 5 then 0x4a24b84a74c44ba4c94c64d24a34bc4a94c84b44d14c04ee12613012a13c12f14f13b16d12713212b13e12e14f13723d else 0x4a44c04ae4d54ac4cc4bb4cf4a54c34b04db4b64cd4c24f6) else (if x < 7 then 0x26e28a27629f2892a229e2ab27028f2792a72852b72982dd else 0x62162762362b62662c62a62f62262862462e625631629643)))
def rows3 (x : Nat) : Nat := (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 0x3fc3ec40b4340c30de0ff19d0000000000000c10de0fb19d2551f625f21f0c30de0ff19a2551f625f21f0c00ba0ca0bf else 0x2a82fc2b14770000000000000000000000000000000000001e22231f325c) else (if x < 3 then 0x17c18c18625b else 0x5aa5b75b261a)) else (if x < 6 then (if x < 5 then 0x4bd4c54bf4d72822c52862b5 else 0x3b04443b943f) else (if x < 7 then 0x3b04443b943f else 0x66c68466d683))) else (if x < 12 then (if x < 10 then (if x < 9 then 0x2b52e12c12e513615313a1b92b52e12c12e51331531381b8 else 0x29c3082a132c) else (if x < 11 then 0x1d520e1db303 else 0x5dc5fd5e0655)) else (if x < 14 then (if x < 13 then 0x56056756256e3873da38e3cc else 0x4aa4d04ad4c7) else (if x < 15 then 0x4aa4d04ad4c7 else 0x69f6a46a06a1))))
def rows4I (x : Nat) : Nat :=
 let i := min x 31
 let t := i/32
 ((0xcdef8bdab49ca5183dcd6294b52507314a418820 : Nat) >>> (5*(i%32))) % (2^5)
def rows4S (x : Nat) : Nat :=
 let i := min x 26
 let t := i/27
 ((0xb4b2aeacaaa8a09e9c9896948a7a787472706e6664625e4c3a2000 : Nat) >>> (8*(i%27))) % (2^8)
def rows4K (x : Nat) : Nat :=
 let i := min x 179
 let t := i/180
 ((0xe4bc9f1b63fb937473867480d05e09c6557cb5910a2f57cb58d49b5d99b36bb579a314ed6db0eb2b848b02438d74c400000000000000002c09162243e13447400000134474b6a3b134474b6a3b13036b89714bc77ba9c540c698e95e2ca58cc68f11f32f8618f11f323448b51ea699735a3048c3ec87af5e1e0000000000000000000000000000000000000027d5c13d8994000000000000000000000000000000000000001bc6666ecd400000000000000000f62660000000000000000190481000000000000000006f19c5eabbc7517300000073971000000000002f0654400825eabb82b8ab0000002b8ab1da6502b8ab1da6502a881 : Nat) >>> (11*(i%180))) % (2^11)
def rows4Rec (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => rows4K a + (rows4Rec (a+1) k <<< 12)
def rows4 (x : Nat) := let j := rows4I x; let a := rows4S j; rows4Rec a (rows4S (j+1)-a)
def rows5I (x : Nat) : Nat :=
 let i := min x 63
 let t := i/64
 ((0xb6aaacaa99ebaa9a689e69648e18628607de75c71b6996175934d54d24144d249140f38d30a28b2892071851440c2040 : Nat) >>> (6*(i%64))) % (2^6)
def rows5S (x : Nat) : Nat :=
 let i := min x 46
 let t := i/47
 ((0x47a3b1b8bc5a2b1389446190481c0600ff7f3e9f2f87b3b5c8d763b1988c05faf978bb5d2d55aac552a550a751a49026f2b0f44000 : Nat) >>> (9*(i%47))) % (2^9)
def rows5K (x : Nat) : Nat :=
 let i := min x 285
 let t := i/286
 ((0x3a6eb2ca33ea7d4fa5f9ba6da4fa5f96dcc64fa0000000018cbbc378000de640379900dee3f7d683e5963cc8102a0540a3b73ec2f8405e30c8000000000000000000281a5500000000000000000000e78500000000061e00000000802000000001d2f98f08002fc000001e60e0f983e0000f87943e1e5097d276365ca5f4b697b2adb364297b2ab966b296800000000d657921c0008733a21cce870f18c2749f22ae469291521a45213abc0000000000000000000000000000000000000000191a7a00000000000000000000000000000000000000000172c7e4740000000000000000000000000000000000000035421774000000000000000000014e8000000000000000000173c000000000000000000142cda000000000000000000008e80000000000000000000d980000000000000000000785130000000022e000000000000000000011d0000000030e0000000022b0000000030b000000000f19ac5340014b000000c204300000000000304298c104157653000112000000c18425761b00006c27e1b09f823 : Nat) >>> (11*(i%286))) % (2^11)
def rows5Rec (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => rows5K a + (rows5Rec (a+1) k <<< 12)
def rows5 (x : Nat) := let j := rows5I x; let a := rows5S j; rows5Rec a (rows5S (j+1)-a)
def rows6I (x : Nat) : Nat :=
 let i := min x 127
 let t := i/128
 ((0xa7366d29b2e8519b2e5cca1267ce9b2e5cc972a4c88f1a345890e14180f5ebf7af1d3e7af1e3b74e5c376cd1a3568cd93160bd7ae5ab15aa528d1a8468532746850a24c7d2a446850a24280f9e3a70e1b3464c172c4c99526488142648911203c70d182850b14244070c142840608080 : Nat) >>> (7*(i%128))) % (2^7)
def rows6S (x : Nat) : Nat :=
 let i := min x 84
 let t := i/85
 ((0x20480e02801ff7f1f87ddf67d5f47cdf17c1ef7b9e9791dd755d474dd1741cf739cd731c9715c470dc2705c06f9b56b1a3659895e96a5a568599655895e5755c56d5a56557559555514f529434ed3a4e5374d9354d1334c92f4ad1a424f839cd6310ab248791703f08000 : Nat) >>> (10*(i%85))) % (2^10)
def rows6KI (x : Nat) : Nat :=
 let i := min x 515
 let t := i/516
 ((0x75c5c1c06a63004cbf3cbbba71c0623b4ca6a56641b8640000005b3d000000293e003e003e002ea42c00a2a312939273c3b5b46d51b45c2b53002bb217a8a76eb95821358a896c0000000000000059500000000000000022a9000000000000009e550000005400000055000000401a000000190000001a000000084f00380000001b00340033002a0009b115008d00008e8c960f008b9502818074c4bebd655f003fbc32b7b670bd5e313f9b9a613aaf6000000056360000001c37003700370020991f00979807858472c2aead6945ad571e46001eac0b9d9c6f0000000000000000000000000000006bb3000000000000000000000000000000b05a0000000000000000000000000000004d23000000000000000000000000000000132f00000000000000000000000000000027838200000000000000000000000000007b7a68000000000000005d0000000000000067000000000000004e44000000000000002d00000000000000430000000000000014a1000000000000009f00000000000000a00000000000000094520000004b00000000000000470000004a000000490000004a000000391600000011000000000000000c000000100000000e000000100000000448003000000011000000000025000d004200280000001100260024001d0005ab180088000087860000000091037978aa0a007e00007f7d9006007c8f017776 : Nat) >>> (8*(i%516))) % (2^8)
def rows6KD (x : Nat) : Nat :=
 let i := min x 197
 let t := i/198
 ((0x398387f1d6f4dcad4baf19bb45b4568b630cfc8a195194f2a2f0e46301c068a180d13ee328cdb1318b4e60369cc02d22d1da44d3b3caf76445c2c80ae535463a3445143142e861fdcf50f09e83113d036a45997c571708ae2df1451422895a4334328662430c8671a496e34923e68a28ac6c3f98587830b0ef604602c08771729722e50ae5c821eb805717001922d09543a2428742f8fd8311fa0da3f40386b02acd602f1ac05c3560bc690684d207e18b0463140c6628114bd85717b06f2d42d05a8510ad01915a03123a0c64740b48e81591c02d22c2264582486b0310d60361aa038354068003ae000757000e94001ce80039600071b000dfc001be40036e8006dc000da4001b280035a8006b4000d66001aa40034f000694000d14001a080033c00065c000ca60019280031a80061e000c2a0017e4002f68005ec000ba600170c002de0005b8000b46001680002cd000598000b1e001614002c1800541000a5a00149c00291000521000a2e00142c0027f8004fe0009f80013cc002740004de00092a0011d80023a00045000087a0010880020a800332000658000ca800193000307000608000c04001768002ea0005a0000b200015e8002660004ca00094c0012500024100046e00085c0010b0002130004180007c8000f70001e80003720006e0000d38001a0000332000650000c70001880002e00005b0000ae0001580002aa0004840008700010900020c000414000818000fa0001e0000368000648000c800015c0002740003a8000740000c40000c80000e000000 : Nat) >>> (23*(i%198))) % (2^23)
def rows6K (x : Nat) := rows6KD (rows6KI x)
def rows6Rec (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => rows6K a + (rows6Rec (a+1) k <<< 24)
def rows6 (x : Nat) := let j := rows6I x; let a := rows6S j; rows6Rec a (rows6S (j+1)-a)
def rows7I (x : Nat) : Nat :=
 let i := min x 255
 let t := i/256
 ((0x9b8e8e9a8e8b98998e8b8b8d988897968e8b8b8d8b8a888c959494939291908f8e8b8b8d8b8a888c8b8a8a8988878685848282838281807f7e7d7d7c7b7a797877717176716f7475716f6f70746d7372716f6f706f6e6d6c6b6a6a69686766656461616361605e626160605f5e5d5c5b5a585859585756555453535251504f4e4d40404c403d4a4b403d3d3f4a3a4948403d3d3f3d3c3a3e4746464544434241403d3d3f3d3c3a3e3d3c3c3b3a3938373634343534333231302f2f2e2d2c2b2a292323282321262723212122261f25242321212221201f1e1d1c1c1b1a191817161313151312101413121211100f0e0d0c0a0a0b0a0908070605050403020100 : Nat) >>> (8*(i%256))) % (2^8)
def rows7S (x : Nat) : Nat :=
 let i := min x 156
 let t := i/157
 ((0x3aceafaaea7a8e9ba4e8fa2e879ee6f97e4f92e4790e3f8ee378ce2f89e1f86e1784e0f82e077cddf72daf64d7354d4f52d4750d3b4cd2f4ad2748d1f46d1744d0f40cf739cd734ccf32cc730cbf2ecb72bca720c5f0ec16fcbcee6b66ccaf6aea7a8ea368ca2e8aa2286a1684a0e809f6799d6749ce729c6709be6e9b66b9a66899e669966498e5e96654936468fa368d6348ce328c22e8b62c8ae2a8a62889e268962287e1b85e067d5e474dc26c5a063d7d5ad524e52041cee354b826c7e17c4008000 : Nat) >>> (10*(i%157))) % (2^10)
def rows7KI (x : Nat) : Nat :=
 let i := min x 939
 let t := i/910
 (((if t<1 then 0x1da8c16a0c5b449bae1e6921e95e56b00000000934200000001f3b00000003950c00420010c00398980025000980012390fc0035338fc7812a5b40011f9f33e7b1e61bfa9e9f4c1669b485e3d53c582ccbd4869772680088278004e502793867286b49e3abf7d5054c6e722003e650fce238bb0000000000000000a87a00000000000000007325c0000000000000001d08e00000000000000002656000000000000000020968000000000000000852880000002880000002880000001d4c60000000c60000000c6000000028dc0000000da0000000db0000000d74b000c80000000c80038000c80038000a2460002c00000002c00110002c001100010de620002c00002282c92150002c64150b01268d90046c00009342666c90042234c88cc1d88ffa92b94e82a8d39668a7b2ac009b3d800a67c3d9e8bf3c71cee6ac07dd0d5a8174208427110cea58b277a245241902a8000000228f2000000054e70000000df3d800f2003d800be1900060001900018bc2b00090a42b1401a8ecc0044664cb98c4184fda62552044a550974f24a10889254e955d491001f472000d0e8723811c619b1787af80000000000000000000000000000000002f5f00000000000000000000000000000000001ef39000000000000000000000000000000000136528000000000000000000000000000000000501ac000000000000000000000000000000000169c40000000000000000000000000000000001bc6c00000000000000000000000000000000006a078000000000000000000000000000000000069741e00000000000000000000000000000001341b3090800000000000000000000000000000012e872dc0000000000000002b00000000000000002d8000000000000000285e20000000000000001d60000000000000001e00000000000000001c08f00000000000000007e00000000000000008e0000000000000000601880000000000000000e00000000000000001800000000000000000390c0000000000000000b000000000000000010000000000000000003a4800000000000000022400000000000000024600000000000000020ca900000009c00000000000000007f0000000990000000990000000990000000613b80000002a00000000000000000e8000000258000000258000000258000000043840000003740000000000000003600000003540000003480000003500000003391a003c000000036800000000000cc00240011a0026000000026000b80026000b8001d8bc0017000000010000000000000300002000bc00030000000030001400030001400013b1300017000006e170000000001b07836022d9280003000005c031a02400031102414019fb4c0122000022d050000000008a32a270395344010d000022b0494b1c01028631a1701 else 0x18b00aa2d55e8ca9d4172937cac400a343000d08743214e74674d1680c17e525688b) : Nat) >>> (9*(i%910))) % (2^9)
def rows7KD (x : Nat) : Nat :=
 let i := min x 340
 let t := i/174
 (((if t<1 then 0x3788000000006ee000000000dce000000001b98000000003718000000006da000000000d9e000000001b2c000000003648000000006c6000000000d86000000001ae8000000003580000000006a2000000000d3a000000001a700000000034b800000000696000000000d26000000001a3400000000344800000000672000000000cde0000000019b800000000335000000000669000000000cc00000000019780000000032b800000000638000000000c660000000018c80000000031800000000061c000000000c3600000000184c0000000030880000000060d000000000c1000000000181c00000000303000000000605000000000bd0000000001738000000002e60000000005c8000000000b840000000016fc000000002dc8000000005b0000000000b5e0000000016b8000000002d68000000005a3000000000b4400000000165c000000002ca000000000593000000000b2000000000160c000000002be80000000057a000000000af00000000015d4000000002a180000000053f000000000a7a0000000014dc00000000297800000000523000000000a400000000014640000000028b00000000050b000000000a140000000014240000000027c8000000004f80000000009e80000000013980000000026f0000000004dc0000000009a60000000013280000000024800000000048f0000000009160000000012180000000023f80000000047d0000000008e40000000011bc000000002348000000004640000000008c60000000011880000000022f80000000045000000000089e00000000113800000000220800000000432000000000804000000000fec000000001a880000000034e00000000069a000000000d2c000000001a480000000034200000000067a000000000cd40000000019900000000032a00000000063a000000000c640000000018b80000000031600000000062a000000000c50000000001808000000002f20000000005c8000000000b700000000015d0000000002b80000000005680000000009900000000012f00000000025a0000000004980000000009140000000012080000000023b00000000046c00000000089c000000001130000000002120000000003fc0000000007dc000000000d90000000001ac000000000350000000000684000000000ce000000000198000000000326000000000640000000000c10000000001810000000002e00000000005ac000000000b380000000015f0000000002bc000000000570000000000a18000000001250000000002420000000004740000000008c8000000000fc0000000001e00000000003b0000000000730000000000dd0000000001b8000000000368000000000610000000000970000000001140000000002040000000002a000000000000 else 0x1bddbd9bddb5369af40002f46d06cf6d06aad52afa000afba697a1a6979f39b39339b2066757d66757cc7c82a00082b8e58e18e57befb0aa8000aaded2c80002c8bd2bd0bd2b0d71d05571d052cd06900006958558300051bb0a6540006556147a00007a2bf2beabf274d362c85362c7a3ea2ca3e5b543cca943cb7e7f8b28000b24fc1550001509f80b60000b73a139800119e7411d80011dce81490001499be9bc9be84d3683e40003e6438f42438f3c6e45f46e1f58a84768a83f30f482400081a1e84280004243c0d20000cd8780540000550883200003220b20aa0b16cc080900000906a26186a22f6d0c524d0c51d9a19299a0d62ed1650001625da094000092b54b480008b16a884800084ad406a00006a5925905923e8b20928b203dd3210e13207ba630b22630864a61904a618c90c8d090c4751b0a711b030a3505b23505a42e21242e1ae8543e48543610903610903520708500006040e0260000267c87b8000614f90508000509f208e00008e3e20680000687b41f40001e0f680b00000b19818e1980a932019832005e63c0a863c0a4bb8508bb83f17609017607f2e006a2e006858c1280000b8b180300000310e10c10e0992140d42140883381b0338048658098658088a60a40a605614611c1460402880d028807c5000b05000a8790350790050ec00c0ec008000001d41d18000003a239b800000726716000000e26df4000001bddb50000003683550000006c2641000000d7ab94000001a9d9e400000348af800000068c539000000ce6c800000019ad6a40000032fae58000006395ef000000c70a280000018754500000030929d000000601348000000bd2b0c00000174cd00000002dfa428000005a5259000000b086800000015f93a4000002a092780000052d46a000000a5635800000147cb68000002739278000004df42600000092a8980000011f0c7c0000023d88e80000046e1f50000008b03fc000000d48c28000001a90b48000003512e200000069e1e2000000cc02ac0000017384c8000002d31160000004ca4340000009943a0000001328458000002641fd0000004c41160000008dc1840000011b0308000002020560000003e01500000006440bc000000c80178000001060190000001a002400000033c0480000003d80280000007a005000000000eca000000001d8c000000003af80000000075a000000000eaa000000001d3c000000003a1800000000742000000000e6a000000001cd000000000392000000000723000000000e44000000001c8400000000388800000000710000000000e1a000000001c3000000000385000000000709000000000e08000000001c0c0000000037b0000000006f2) : Nat) >>> (47*(i%174))) % (2^47)
def rows7K (x : Nat) := rows7KD (rows7KI x)
def rows7Rec (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => rows7K a + (rows7Rec (a+1) k <<< 48)
def rows7 (x : Nat) := let j := rows7I x; let a := rows7S j; rows7Rec a (rows7S (j+1)-a)
def rows8I (x : Nat) : Nat :=
 let i := min x 511
 let t := i/512
 ((0x8ac020114803ea2513803e9f4ff893f62310803e9f4ff7d3e1fafe85bd1e90f873c61b0c803e9f4ff7d3e1fafe7d3e1f0f97ebd9f8fb85bd1e90a7a3ce130883c1a0d058240e0501803e9f4ff7d3e1fafe7d3e1f0f97ebd9f8fb7d3e1f0f97c3ddecf57a3cde6f278bc1deee76ba9d4ec753a5ceeb753a5d2e873b99cae471b85c2e270b81bede6eb71b8db6d365b0d76b32d96d565b21a6d465b2190ca69b15a4d165b2190ca6431d8ac960afd7ed067b399acc65b2190ca6431d8ac96431d8ec662b1186c260afd7ec05faf97abc5dae974b95c2dd6cb55a2b95cb3572b162b2572b158ad58aa960af572b158ad562ad54a95429d4ea652a9146a250a793ca04f275369f4f2753a9c4da6932984ba552a964aa51269248a41208f47235188b451d4ea893a9bd0e883a9bcde74439c90c853a9bcde74379b4e473401a4d2844199904813a9bcde74379b4e473379b4da6e391ace270401a4d27f349a0fc7d3e1ecf67a3c9e0ee763a9bcde74379b4e473379b4da6e391ace270379b4da6e369b0d66a349a0d06733194c8633117cbe612f978b8602f978bc5d2e16cb4592c158ac572b154a85329144a250279389a4c25900804a200f49049200f47a3f240e88e46200f47a3f1e8f0743e1b0d068452210c8441200f47a3f1e8f0743e1e8f0783b1d0e470371b0d068351a0cc6431180bc5e2e168b0562a1488c4628118844c271188442221307c4a24118844222108803e1e0e870381b0d06430170b04c26150984820140984824110803c1c0d06028140b050241007030140a04018080200 : Nat) >>> (9*(i%512))) % (2^9)
def rows8S (x : Nat) : Nat :=
 let i := min x 278
 let t := i/279
 ((0xc6ec6dc6cc6bc6ac68c66c65c62c5ec5ac59c58c57c56c51c4cc47c40c39c31c29c28c27c26c25c23c21c20c1fc1ec1dc1cc1bc1ac19c18c15c12c0ec0ac09c08c07c06c05c04c03c02c00bfebf5becbe3bdabd1bc8bbbbaeba1b92b83b73b63b62b61b60b5fb5db5bb5ab57b54b50b4cb4bb4ab49b48b47b46b45b44b42b40b3fb3eb3db3cb3bb3ab35b30b2bb24b1db15b0db0cb0bb0ab09b07b05b04b03b02b01b00affafeafdafcaf9af6af2aeeaddaccabbaaaa99a88a77a66a54a42a29a109f79de9c59ac98f9729559369178f78d78d68d58d48d38d18cf8ce8cb8c78c38c28c18c08bf8ba8b58b08a98a289a89289189088f88e88c88a88988888788688588488388288187e87b87787387287187086f86e86d86c86b86986785e85584c84383a83182481780a7fb7ec7dc7cc7cb7ca7c97c87c67c47c37c07bd7b97b57b47b37b27b17b07af7ae7ad7ab7a97a87a77a67a57a47a379e79979478d78677e7767557347136f26d06ae68d66c64b62a6095e85c75a658556253f51b4f74c64954644334023d13a036f33d30b2d22992602271ee1b517813b0fe0bf080040000 : Nat) >>> (12*(i%279))) % (2^12)
def rows8KI (x : Nat) : Nat :=
 let i := min x 3181
 let t := i/819
 (((if t<2 then (if t<1 then 0x2658c400000000000000000000000000000000002668d800000000000000000000000000000000002648616300000000000000000141000000000000000000000000000000000000013b0000000000000000015400000000000000000140000000000000000001540000000000000000013a7640000000000000000073c00000000000000000000000000000000000006b80000000000000000072c0000000000000000072800000000000000000700000000000000000006b525000000000000000000ce00000000000000000000000000000000000000c3000000000000000000fb000000000000000000cd000000000000000000fb000000000000000000bf25800000000000000000090000000000000000000000000000000000000006c000000000000000001200000000000000000008c0000000000000000012000000000000000000060a700000000000000000069000000000000000000000000000000000000002900000000000000000059000000000000000000580000000000000000005700000000000000000028944000000000000000008bc00000000000000000000000000000000000007fc0000000000000000089c0000000000000000089000000000000000000838000000000000000007f9420000000131000000000000000000ce00000000000000000000000000012600000000ce0000000142000000010b000000000000000000ce000000010f0000000109000000010f00000000c134c00000002a40000000000000000009000000000000000000000000000025c0000000090000000034c000000017800000000000000000090000000019c000000016c000000019c0000000065a800000001a60000000000000000019a00000000000000000000000000019c000000019800000001a700000001a000000000000000000199000000018c000000018a000000018b0000000188490003500000000350000000000000340001ac00000000000000000000003100029000310001a8003e80034c000000029400000000000033c001ac003e8001a000000001a0001e80019c001e800124940002b000000002b00000000000002600006000000000000000000000001c0000f0001c00004000470002a00000000100000000000000250000600047000030000000003000080000200008000013e8ad0002b000002302b0000000000178550e406000000000000000000002544f0000f1404f0e405344680002b00000180120000000000174550e40625067000030000009c03194210000313821080019fd9d0023d000009420a0000000000935879320600000000000000000000961850020c8558584e059f9890020f00000875fc000000000086d86869fb901890020700000871fa8fd83001fd85183849f9 else 0x1071c8000000000000000000000000000000000000000000000000000000000000000000000000000001587400000000000000000000000000000000000000000000000000000000000000000000000000000059938000000000000000000000000000000000000000000000000000000000000000000000000000008a1180000000000000000000000000000000000000000000000000000000000000000000000000000010b1cc00000000000000000000000000000000000000000000000000000000000000000000000000000179b9000000000000000000000000000000000000000000000000000000000000000000000000000001b047000330000000000000000000000000000000000000000000000000000000000000000000000000430002b87c0002200000000000000000000000000000000000000000000000000000000000000000000000005f000111f07c1f031000000000000000000000000000000000000000000000000000000000000000000000018862184138a9968a62600000000000000000000000000000000000000000000000000000000000000000000008798d876175cc00000000000000000000000000000000000005b000000000000000000000000000000000000005cc0000000000000000000000000000000000000581e400000000000000000000000000000000000001df00000000000000000000000000000000000001e300000000000000000000000000000000000001de9bc000000000000000000000000000000000000098000000000000000000000000000000000000009b8000000000000000000000000000000000000097d3f0000000000000000000000000000000000000136000000000000000000000000000000000000013f000000000000000000000000000000000000011332400000000000000000000000000000000000002d8000000000000000000000000000000000000032400000000000000000000000000000000000001b9b700000000000000000000000000000000000001ac00000000000000000000000000000000000001b600000000000000000000000000000000000001ab3280000000000000000000000000000000000000308000000000000000000000000000000000000032800000000000000000000000000000000000003081f000000000000000000000000000000000000001a000000000000000000000000000000000000001f000000000000000000000000000000000000001a2dc1f0000000000000000000000000000000000027c1a000000000000000000000000000000000002dc1f000000000000000000000000000000000002381a99a3700000000000000000000) else (if t<3 then 0x47c000000048c0000000398f900000000860000000000000000004000000000910000000083000000009100000000356d400000006bc000000000000000006840000000654000000064c0000000650000000064510000f900000000c70000000000000f40009300110000920000000092000a300091000a30006f1b00011400000000780000000000001040002c001b00002800000000280003800024000380001cf52480011800000890b40000000000851f45302caf2440002800000420288f0f400028750f43c01e8c6480088c000023b80c00000000023963e3880a5664800844000023a80655610008122d6122b801817deb259d684aeb0ab1ea5a8005412f4bd2f3fe9b7569aa5d66798f79dd69000000012a4b80000000271da00000001c44bc004bc004bc003f8a6000a6000a60004a450cb000c6388cb3484ba9da400254a4da4a4a525f5f3a992b4b49da6687595e04a49b276614a89c70d2f000f1298000f8a6298a612e4667a459097579e7851cdd6ecf610cc010e9195d6b0000000000000000015276c000000000000000006f533000000000000000000f62cc0000000000000000010cc50000000000000000004494c000000000000000008253500000001340000000135000000011a2d400000002d000000002d400000001dda300000001a300000001a300000001a24c8003180000000318003a000318003a0002e4af0001d000000001d000370001d00037000142c8b00001d000002201d2c4790001d1e0781d8159b1a5002320000098a199ad8e002208b98e8b2105fdf5ab54a530e3aa29c7594e001203b400210ed3b4ed26a726e2719b5767b68a520e171ce30cceb0ce7091d49740e20c88d8c14d00000000e23b000000000c9bf000000019f3b4003b4003b4002643a0003a0003a0000c2e05a000521cc5a1980da35870020d979879760b5ec000000000000000000000000000000000000000000000000000000000000000000000000000005e9f2000000000000000000000000000000000000000000000000000000000000000000000000000001eea8000000000000000000000000000000000000000000000000000000000000000000000000000000a39190000000000000000000000000000000000000000000000000000000000000000000000000000010846c740000000000000000000000000000000000000000000000000000000000000000000000000003f459a3e73000000000000000000000000000000000000000000000000000000000000000000000000000a2e6358400000000000000000000000000000000000000000000000000000000000000000000000000000571d8000000000000000000000000000000000000000000000000000000000000000000000000000001cc45c000000000000 else 0x1827e2b35bd704e6b1ab9ef5c8005753e4f93e45aa4772a3a856e7ad0ea217100000001384f400000002f5e100000001ce4f8004f8004f800454c8000c8000c8000704a0f0000ea404f03e071aa9b300269a7db3a7a675f9f4aa5394f0bea8a905b5e84dcbc2fa794e0bd7353e0010a32000170c8320c81c65b6a65a965787b289554fc7150d18ce518e9d9a9740000000000000000015e78800000000000000000719440000000000000000010d3680000000000000000018ce9000000000000000000649a0000000000000000008594600000001450000000146000000012c370000000036c00000003700000000281b200000001b200000001b200000001b150c003a800000003a80040c003a80040c00380d60003800000000380005100038000510002f364d700038000002a838360a200038284a127830a05b40024b000009ea35a019b0023e9259b92225601f6abd5856502aaea57755b00130418002a106419062ee8670a85a09797c294559007450213504136849715775d01130ab9295a00000001014140000000131c800000001aa4180041800418002e85400054000540001637c820007b2708224017a5990002219d5909d21f5f1f1a611e44881a567b589d44747e20644484866f922000d521c000b08b22c8a0ba3c65e3b8cd7700000000000000000000000000000000000001647a4000000000000000000000000000000000000079683000000000000000000000000000000000000027653c000000000000000000000000000000000000049cee000000000000000000000000000000000000009870400000000000000000000000000000000000006e8ef00000000000000000000000000000000000000e70ec00000000000000000000000000000000000000d8de0ec00000000000000000000000000000000000ac0da7d93c000000000000000000000000000000000027c8d15f000000000000000001510000000000000000015f0000000000000000014b74c0000000000000000074800000000000000000724000000000000000006f111000000000000000000f200000000000000000111000000000000000000e41b4000000000000000000fc000000000000000001b4000000000000000000d081000000000000000000800000000000000000007f0000000000000000004390c000000000000000009040000000000000000088800000000000000000821530000000121000000000000000000f3000000012300000)) : Nat) >>> (10*(i%819))) % (2^10)
def rows8KD (x : Nat) : Nat :=
 let i := min x 691
 let t := i/174
 (((if t<2 then (if t<1 then 0x26f00000000049800000000092a000000001220000000002420000000004830000000008e60000000011a80000000023380000000045f0000000008b40000000011640000000022b0000000004510000000008a00000000011340000000022500000000044800000000088e00000000110c0000000022100000000043300000000085c0000000010b4000000002138000000004260000000008420000000010540000000020a000000000411000000000806000000000d4c000000001a900000000034c000000000692000000000d1c000000001a3000000000344000000000682000000000d000000000019f80000000033e000000000676000000000cc400000000195000000000329000000000650000000000c9c0000000019200000000031f000000000622000000000c340000000018600000000030a000000000604000000000bfc0000000017f0000000002fb0000000005f2000000000be00000000017a0000000002f30000000005d8000000000b940000000016f8000000002d90000000005a4000000000b44000000001660000000002c800000000058e000000000b100000000015c8000000002650000000004c80000000009680000000012c0000000002570000000004a200000000093c0000000012700000000024d0000000004920000000009000000000011d80000000023a0000000004720000000008e00000000011980000000023100000000044e0000000008880000000010e8000000002190000000004300000000008400000000010780000000020d000000000416000000000828000000001040000000001f90000000003e80000000007a0000000000f38000000001b800000000036e0000000006c8000000000d58000000001a4000000000346000000000688000000000d000000000019e000000000328000000000624000000000c100000000017d0000000002f60000000005e8000000000b900000000016e0000000002d60000000005a4000000000b30000000001630000000002c2000000000554000000000aa00000000015000000000029200000000051c000000000920000000001230000000002420000000004740000000008e00000000011600000000022a000000000450000000000890000000001100000000002120000000004000000000007c8000000000f60000000001ea0000000003d0000000000788000000000ee0000000001c800000000038c000000000700000000000df0000000001a40000000003440000000006680000000009600000000012000000000023c000000000428000000000840000000000fa0000000001d00000000003980000000004e0000000000900000000001000000000001f80000000003e0000000000760000000000e800000000011000000000000 else 0x383800000000706000000000e0a000000001c0800000000380800000000700000000000df8000000001bec0000000037a8000000006f3000000000de0000000001bbc000000003760000000006eb000000000dd4000000001ba0000000003710000000006e1000000000dc0000000001b7c0000000036c0000000006d7000000000dac000000001b540000000036a0000000006ce000000000d90000000001b1c000000003620000000006c1000000000d80000000001afc0000000035f0000000006b9000000000d70000000001adc0000000035b0000000006ae000000000d5a000000001ab0000000003558000000006aa000000000d32000000001a600000000034800000000068f000000000d1c000000001a2c00000000344000000000687000000000d0c000000001a000000000033f00000000067c000000000cf60000000019e400000000338800000000666000000000cca0000000019900000000033180000000065c000000000cb60000000019680000000032c000000000654000000000ca000000000193c0000000032700000000064c000000000c9600000000192000000000323000000000645000000000c880000000019000000000031b80000000061e000000000c3a0000000018600000000030b800000000616000000000c2800000000183c0000000030700000000060c000000000c16000000001828000000003020000000005fe000000000bf80000000017ec000000002fc0000000005f7000000000be60000000017c8000000002f88000000005ef000000000bce000000001790000000002e98000000005d2000000000b98000000001728000000002e30000000005c5000000000b880000000016f8000000002de0000000005ba000000000b6c0000000016d4000000002d98000000005ac000000000b560000000016a4000000002d40000000005a4000000000b46000000001684000000002cf80000000059d000000000b38000000001658000000002c9800000000590000000000b1c000000001634000000002c600000000058b000000000b12000000001620000000002c3800000000586000000000b000000000015f4000000002be00000000057a000000000a7a0000000014e80000000029c800000000535000000000a680000000014cc00000000295000000000527000000000a480000000014740000000028d800000000516000000000a2a00000000144800000000288800000000510000000000a1800000000142c00000000284000000000506000000000a0a000000001410000000002808000000005000000000009f60000000013e00000000027a0000000004f20000000009e20000000013c0000000002778000000004ec0000000009d60000000013a8000000002748000000004e2) else (if t<3 then 0x780780780780f00f00f00af1900141900143140503140505e80a05e8060ac01b0ac01812a12412a02025009825003c4980e04980709101709100b1141141141122282282281a4320048320040530500530030a40280a40041440281440042780382780000000076175b000000ebceac000001d4dd14000003a639b00000073e728000000e62e2a000001c79be00000038c3768000007056d1000000dfecee000001bf5b14000003743540000006e4695000000dc8cec000001b798f40000036cb5e8000006bf675000000d76cba000001aed8f00000035dade8000006af692000000d5ed18000001a6d9580000034dae000000068e63b000000d14c20000001a294a000000342ac10000006805c1000000cd0c040000019a14b0000003312d30000006585ea000000ca6b02000001935390000003242968000006455bb000000c8aa1e000001881438000003052bf8000006004e3000000c008e20000017e907c000002fd20f0000005f3525000000be68a800000175114c000002e6a878000005c8333000000b669c200000168d68c000002d1a3a80000059b2cf000000b3659c00000164ccd0000002c828700000053e454000000a6e4840000014c88d800000285a8580000050b493000000a1665600000142c654000002810f58000004f82430000009e88e00000013d114c0000024820a80000048f1e9000000916332000001220c18000002441308000004821900000008c62ae00000114113c000002281a800000045023c0000008a02160000011185480000021c8cc80000034e34300000069c590000000d387bc000001a58a500000034910e00000068842a000000d106d80000019e0838000003170d40000005ee1a0000000ba04380000012f0648000002541750000004a416000000093027c0000012584f80000024609e00000048221a00000080c298000000d90d38000001b219f0000003642ac0000006c81d4000000d80588000001ac05d0000003540b20000006981a8000000cc05280000012111800000024222200000048434c0000009081e00000011f06b00000023a05800000046c0a00000008b8128000000ad01d0000000cc01a000000001d9c000000003b3000000000764000000000ec4000000001d80000000003ae800000000759000000000eb0000000001d50000000003a9000000000751000000000e9c000000001d2c000000003a4000000000747000000000e82000000001d000000000039f80000000073e000000000e7a000000001cf00000000039d800000000739000000000e70000000001ccc00000000399000000000731000000000e5e000000001cb80000000039680000000072a000000000e52000000001c800000000038e000000000719000000000e2e000000001c3800000000385800000000708 else 0x39f39f39f394731731731715e56d7e000d7fc69a38001a3b82b82b82b68f026bf7026bfdd0dd0dd0d51b85a39b85a3b6db050003056cb439000439d7ed7ed7ecebac56cc0016cf5117400017468e68e68e63bd10c14d10c15a05a000019ff40af20002f268151c00051ccf4bc8cf4b339619619617ab2921c80021c6521e40001e4ca42e00002e19416cd9416cf24b24000323e4957a00057ac928d20008d39159159156ef212bd32127ee2d15e00015ec265c80005c98298298295feff9740001735ff143000143bfe1e00001e17f94717f9472fa18e80018edf35f35f3525bba1b80001b97306bc0006bee10ff0000ff5b35b35b34e1b46b46b468eb68d68d68d076cfa34acfa34d94593000592b288220008236508c00008c2c82c82c828758a41158a2ebaea91e0006475d477c00077e9e92e800123d3d11e00011ea5e2b80002b94b82cc0002ce9317229317251e0aa0000aaa38a38a3883342d42d42ccae85a85a85966d0b49850b195a142bc0002bb4281c40001c68318ea8318ecf94f80004f79f25880005893e461c00061e7a27a27a2384f44f44f44539da5889da40f328d2c0008ca650a00000a0494170494170916862916333221221220c16418f22418c6c7f0da0000da8fa1140001151f41b40001b6398ff2398ff46d0620000628d28d28d25971411411408f2281a9a28085c4f0dc0000db89e0700000711288c11288c21d21c80021c43a1e40001e48543c88542c6f9426c00026da88781a887834b1af0001486960dc0000dcd24b8cd24439a21a21a210a33e14333e1046726446722eecd419c00019d940ae1940a331d31d31d1ea62614a00014ac4c050000051888551888553013013011516003be000164c0029c00021d7d8c397d8c3ae92e80002e65d2286000286b90b90b906497211b172079adc1432dc0e04d04484d01e497447800031d2e81b80001ba500aa2500884900ce4900ca9149040008fd2284900004924501c00001c48821a0002189100980000991d86d11d86d2390da2390c444e15444e0e48982cc8981dd1284911283a222062222062436114436114848848848339090c090904e21114000006c4220dc0000d084417c0001310880b80000ba042030002014081840001847f87f87f8420ff0c80ff0469f70c21f70833b814e3b808e6e85fc6e8230d90570d903a9b11b11b10f33582b63580ba694188694134d10388d102c19c1980001973380a00000a0670028000028cd85280005219b0140000143040c43040726041b46040f4c00280c001d9701701701702de13600006a5bc0dc0000ccb780a00000a16f0070000072920382920384fc17c4fc0849083389081e12012012008d23a1b223a05845c0c045c0908a01c08a0138fd0670fd01e)) : Nat) >>> (47*(i%174))) % (2^47)
def rows8K (x : Nat) := rows8KD (rows8KI x)
def rows8Rec (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => rows8K a + (rows8Rec (a+1) k <<< 48)
def rows8 (x : Nat) := let j := rows8I x; let a := rows8S j; rows8Rec a (rows8S (j+1)-a)
def rows (h b : Nat) := (if h < 4 then (if h < 2 then (if h < 1 then rows0 b else rows1 b) else (if h < 3 then rows2 b else rows3 b)) else (if h < 6 then (if h < 5 then rows4 b else rows5 b) else (if h < 7 then rows6 b else (if h < 8 then rows7 b else rows8 b))))
def count (h : Nat) : Nat := (if h < 4 then (if h < 2 then (if h < 1 then 0x100 else 0x40) else (if h < 3 then 0x10 else 0x4)) else (if h < 6 then (if h < 5 then 0x2 else 0x1) else 0x1))
def width (h : Nat) : Nat := (if h < 4 then (if h < 2 then (if h < 1 then 0x1 else 0x2) else 0x2) else (if h < 6 then 0x1 else 0x0))
def offset (h : Nat) : Nat := (if h < 4 then (if h < 2 then 0x0 else (if h < 3 then 0x1 else 0x2)) else (if h < 6 then (if h < 5 then 0x3 else 0x5) else 0x0))
def push (h b z : Nat) := z*2^width h + (b >>> offset h)%2^width h
def id (h b t z : Nat) := (rows h b >>> (12*(count h*t+z)))%4096
def trow0 (x : Nat) : Nat := 0x0
def trow1 (x : Nat) : Nat :=
 let i := min x 2
 let t := i/3
 ((0x1 : Nat) >>> (1*(i%3))) % (2^1)
def trow2 (x : Nat) : Nat :=
 let i := min x 6
 let t := i/7
 ((0x102 : Nat) >>> (2*(i%7))) % (2^2)
def trow3 (x : Nat) : Nat :=
 let i := min x 14
 let t := i/15
 ((0x10000200001003a3 : Nat) >>> (5*(i%15))) % (2^5)
def trow4 (x : Nat) : Nat :=
 let i := min x 30
 let t := i/31
 ((0x10000020000010007430000010000020000019e7784 : Nat) >>> (6*(i%31))) % (2^6)
def trow5 (x : Nat) : Nat :=
 let i := min x 62
 let t := i/63
 ((0x10000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c5 : Nat) >>> (6*(i%63))) % (2^6)
def trow6 (x : Nat) : Nat :=
 let i := min x 126
 let t := i/127
 ((0x10000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784000001000002000001000743c71c57c71c4dbaeb94a69806 : Nat) >>> (6*(i%127))) % (2^6)
def trow7 (x : Nat) : Nat :=
 let i := min x 254
 let t := i/255
 ((0x10000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784000001000002000001000743c71c57c71c4dbaeb94a698060000010000020000010007430000010000020000019e7784000001000002000001000743000001000002b6db53a287c50000010000020000010007430000010000020000019e7784d34d1ad34d10d34d1ad3490acb2c98cb2c8ebefbd5aaa847 : Nat) >>> (6*(i%255))) % (2^6)
def ts (h b : Nat) := demands ((if h < 4 then (if h < 2 then (if h < 1 then trow0 b else trow1 b) else (if h < 3 then trow2 b else trow3 b)) else (if h < 6 then (if h < 5 then trow4 b else trow5 b) else (if h < 7 then trow6 b else (if h < 8 then trow7 b else trow8 b)))))
def a0 (x : Nat) : Nat := 0x0
def a1 (x : Nat) : Nat :=
 let i := min x 3
 let t := i/4
 ((0x93e2e : Nat) >>> (5*(i%4))) % (2^5)
def a2 (x : Nat) : Nat :=
 let i := min x 7
 let t := i/8
 ((0xb466eac24d : Nat) >>> (5*(i%8))) % (2^5)
def a3 (x : Nat) : Nat :=
 let i := min x 15
 let t := i/16
 ((0xd56b0bca4dcd28fb462c : Nat) >>> (5*(i%16))) % (2^5)
def a4 (x : Nat) : Nat :=
 let i := min x 31
 let t := i/32
 ((0xf6734cd28fddad1b462cee313c4e6ed56b0ac20b : Nat) >>> (5*(i%32))) % (2^5)
def a5 (x : Nat) : Nat :=
 let i := min x 63
 let t := i/64
 ((0x89d7587586137586136134ce7da69569555069555055040b85c7177175d27175d25d248d79965465450f65450f50f3ca : Nat) >>> (6*(i%64))) % (2^6)
def a6 (x : Nat) : Nat :=
 let i := min x 127
 let t := i/128
 ((0x9a185c85c71785c7177175d285c7177175d27175d25d248d8de79979965479965465450f79965465450f65450f50f3ca96081b81b6d681b6d66d659181b6d66d65916d659159144c89d7587586137586136134ce7586136134ce6134ce4ce389 : Nat) >>> (6*(i%128))) % (2^6)
def a7 (x : Nat) : Nat :=
 let i := min x 255
 let t := i/256
 ((0xaa596096081b96081b81b6d696081b81b6d681b6d66d659196081b81b6d681b6d66d659181b6d66d65916d659159144c9e289d89d75889d75875861389d7587586137586136134ce89d7587586137586136134ce7586136134ce6134ce4ce389a6491f91f7da91f7da7da69591f7da7da6957da69569555091f7da7da6957da6956955507da69569555069555055040b9a185c85c71785c7177175d285c7177175d27175d25d248d85c7177175d27175d25d248d7175d25d248d5d248d48d348 : Nat) >>> (6*(i%256))) % (2^6)
def a8 (x : Nat) : Nat :=
 let i := min x 511
 let t := i/512
 ((0xba9a64a6491fa6491f91f7daa6491f91f7da91f7da7da695a6491f91f7da91f7da7da69591f7da7da6957da695695550a6491f91f7da91f7da7da69591f7da7da6957da69569555091f7da7da6957da6956955507da69569555069555055040bae69a19a185c9a185c85c7179a185c85c71785c7177175d29a185c85c71785c7177175d285c7177175d27175d25d248d9a185c85c71785c7177175d285c7177175d27175d25d248d85c7177175d27175d25d248d7175d25d248d5d248d48d348b68a23a238dea238de8de799a238de8de7998de799799654a238de8de7998de7997996548de79979965479965465450fa238de8de7998de7997996548de79979965479965465450f8de79979965479965465450f79965465450f65450f50f3caaa596096081b96081b81b6d696081b81b6d681b6d66d659196081b81b6d681b6d66d659181b6d66d65916d659159144c96081b81b6d681b6d66d659181b6d66d65916d659159144c81b6d66d65916d659159144c6d659159144c59144c44c307 : Nat) >>> (6*(i%512))) % (2^6)
def aVal (h b : Nat) := (if h < 4 then (if h < 2 then (if h < 1 then a0 b else a1 b) else (if h < 3 then a2 b else a3 b)) else (if h < 6 then (if h < 5 then a4 b else a5 b) else (if h < 7 then a6 b else (if h < 8 then a7 b else a8 b))))
def l0 (x : Nat) : Nat := 0x0
def l1 (x : Nat) : Nat :=
 let i := min x 3
 let t := i/4
 ((0xa : Nat) >>> (1*(i%4))) % (2^1)
def l2 (x : Nat) : Nat :=
 let i := min x 7
 let t := i/8
 ((0xd8d8 : Nat) >>> (2*(i%8))) % (2^2)
def l3 (x : Nat) : Nat :=
 let i := min x 15
 let t := i/16
 ((0xad9890ad9890 : Nat) >>> (3*(i%16))) % (2^3)
def l4 (x : Nat) : Nat :=
 let i := min x 31
 let t := i/32
 ((0xf6bad9d22890f6bad9d22890 : Nat) >>> (3*(i%32))) % (2^3)
def l5 (x : Nat) : Nat :=
 let i := min x 63
 let t := i/64
 ((0x9775755375535331866464426442422097757553755353318664644264424220 : Nat) >>> (4*(i%64))) % (2^4)
def l6 (x : Nat) : Nat :=
 let i := min x 127
 let t := i/128
 ((0xb9979775977575539775755375535331a8868664866464428664644264424220b9979775977575539775755375535331a8868664866464428664644264424220 : Nat) >>> (4*(i%128))) % (2^4)
def l7 (x : Nat) : Nat :=
 let i := min x 255
 let t := i/256
 ((0xdbb9b997b9979775b997977597757553b9979775977575539775755375535331caa8a886a8868664a886866486646442a8868664866464428664644264424220dbb9b997b9979775b997977597757553b9979775977575539775755375535331caa8a886a8868664a886866486646442a8868664866464428664644264424220 : Nat) >>> (4*(i%256))) % (2^4)
def l8 (x : Nat) : Nat :=
 let i := min x 511
 let t := i/512
 ((0xfddbdbb9dbb9b997dbb9b997b9979775dbb9b997b9979775b997977597757553dbb9b997b9979775b997977597757553b9979775977575539775755375535331eccacaa8caa8a886caa8a886a8868664caa8a886a8868664a886866486646442caa8a886a8868664a886866486646442a8868664866464428664644264424220fddbdbb9dbb9b997dbb9b997b9979775dbb9b997b9979775b997977597757553dbb9b997b9979775b997977597757553b9979775977575539775755375535331eccacaa8caa8a886caa8a886a8868664caa8a886a8868664a886866486646442caa8a886a8868664a886866486646442a8868664866464428664644264424220 : Nat) >>> (4*(i%512))) % (2^4)
def lVal (h b : Nat) := (if h < 4 then (if h < 2 then (if h < 1 then l0 b else l1 b) else (if h < 3 then l2 b else l3 b)) else (if h < 6 then (if h < 5 then l4 b else l5 b) else (if h < 7 then l6 b else (if h < 8 then l7 b else l8 b))))
end WagonTail
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
namespace WagonTail
def T (h a b : Nat) := let l := 2^h-1; l ^^^ (l &&& (a ||| (a >>> 1) ||| b ||| (b <<< 1) ||| (b >>> 1)))
def cov (c : Nat) := c ||| (c <<< 1)
def ix (h b t z : Nat) := id h b t z % nWords
def edgeTest (h b t c z : Nat) :=
  let v := ix (h-1) c (T (h-1) b c) (push h b z)
  let u := ix h b t z
  (word v + coef*(aVal h b + lVal h c) + comp u) &&& flags == flags
def cell (h b c : Nat) :=
  (ts h b).contains (T h c b) && (decide (2^h≤c) ||
  (decide (aVal h b + lVal h c ≤ 64) &&
  (ts h b).all (fun t => (t &&& cov c != t) || (List.range (count h)).all (edgeTest h b t c))))
def block (h start len : Nat) := (List.range len).all fun i => (List.range (2^(h+1))).all (cell h (start+i))
def Rect (h start len : Nat) := ∀ b c, start≤b → b<start+len → c<2^(h+1) → cell h b c=true
theorem ofBlock {h start len : Nat} (e : block h start len=true) : Rect h start len := by
 intro b c h1 h2 h3
 have t := List.all_eq_true.mp e (b-start) (List.mem_range.mpr (by omega))
 simpa only [Nat.add_sub_of_le h1] using List.all_eq_true.mp t c (List.mem_range.mpr h3)
theorem merge {h lo i j : Nat} (a : Rect h lo i) (b : Rect h (lo+i) j) : Rect h lo (i+j) := by
 intro x c h1 h2 hc; by_cases v : x<lo+i
 · exact a x c h1 v hc
 · exact b x c (by omega) (by omega) hc
end WagonTail
end
section
namespace WagonTail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
structure Walk (h : Nat) where
 stop : Nat
 safe : Rect h 0 stop
def Walk.start (h : Nat) : Walk h := ⟨0,by intro x c hx he; omega⟩
def Walk.step {h} (w : Walk h) (d : Nat) (pass : block h w.stop d = true) : Walk h :=
 ⟨w.stop+d,merge w.safe (show Rect h (0+w.stop) d from by simpa using ofBlock pass)⟩
private def c1_4 : Walk 1 := Walk.step (Walk.start 1) 4 (by decide +kernel)
theorem b_1_0_4 : Rect 1 0 4 := c1_4.safe
private def c2_8 : Walk 2 := Walk.step (Walk.start 2) 8 (by decide +kernel)
theorem b_2_0_8 : Rect 2 0 8 := c2_8.safe
private def c3_8 : Walk 3 := Walk.step (Walk.start 3) 8 (by decide +kernel)
private def c3_16 : Walk 3 := Walk.step (c3_8) 8 (by decide +kernel)
theorem b_3_0_16 : Rect 3 0 16 := c3_16.safe
private def c4_8 : Walk 4 := Walk.step (Walk.start 4) 8 (by decide +kernel)
private def c4_16 : Walk 4 := Walk.step (c4_8) 8 (by decide +kernel)
private def c4_24 : Walk 4 := Walk.step (c4_16) 8 (by decide +kernel)
private def c4_32 : Walk 4 := Walk.step (c4_24) 8 (by decide +kernel)
theorem b_4_0_32 : Rect 4 0 32 := c4_32.safe
private def c5_8 : Walk 5 := Walk.step (Walk.start 5) 8 (by decide +kernel)
private def c5_16 : Walk 5 := Walk.step (c5_8) 8 (by decide +kernel)
private def c5_24 : Walk 5 := Walk.step (c5_16) 8 (by decide +kernel)
private def c5_32 : Walk 5 := Walk.step (c5_24) 8 (by decide +kernel)
private def c5_40 : Walk 5 := Walk.step (c5_32) 8 (by decide +kernel)
private def c5_48 : Walk 5 := Walk.step (c5_40) 8 (by decide +kernel)
private def c5_56 : Walk 5 := Walk.step (c5_48) 8 (by decide +kernel)
private def c5_64 : Walk 5 := Walk.step (c5_56) 8 (by decide +kernel)
theorem b_5_0_64 : Rect 5 0 64 := c5_64.safe
private def c6_8 : Walk 6 := Walk.step (Walk.start 6) 8 (by decide +kernel)
private def c6_16 : Walk 6 := Walk.step (c6_8) 8 (by decide +kernel)
private def c6_24 : Walk 6 := Walk.step (c6_16) 8 (by decide +kernel)
private def c6_32 : Walk 6 := Walk.step (c6_24) 8 (by decide +kernel)
private def c6_40 : Walk 6 := Walk.step (c6_32) 8 (by decide +kernel)
private def c6_48 : Walk 6 := Walk.step (c6_40) 8 (by decide +kernel)
private def c6_56 : Walk 6 := Walk.step (c6_48) 8 (by decide +kernel)
private def c6_64 : Walk 6 := Walk.step (c6_56) 8 (by decide +kernel)
private def c6_72 : Walk 6 := Walk.step (c6_64) 8 (by decide +kernel)
private def c6_80 : Walk 6 := Walk.step (c6_72) 8 (by decide +kernel)
private def c6_88 : Walk 6 := Walk.step (c6_80) 8 (by decide +kernel)
private def c6_96 : Walk 6 := Walk.step (c6_88) 8 (by decide +kernel)
private def c6_104 : Walk 6 := Walk.step (c6_96) 8 (by decide +kernel)
private def c6_112 : Walk 6 := Walk.step (c6_104) 8 (by decide +kernel)
private def c6_120 : Walk 6 := Walk.step (c6_112) 8 (by decide +kernel)
private def c6_128 : Walk 6 := Walk.step (c6_120) 8 (by decide +kernel)
theorem b_6_0_128 : Rect 6 0 128 := c6_128.safe
private def c7_8 : Walk 7 := Walk.step (Walk.start 7) 8 (by decide +kernel)
private def c7_16 : Walk 7 := Walk.step (c7_8) 8 (by decide +kernel)
private def c7_24 : Walk 7 := Walk.step (c7_16) 8 (by decide +kernel)
private def c7_32 : Walk 7 := Walk.step (c7_24) 8 (by decide +kernel)
private def c7_40 : Walk 7 := Walk.step (c7_32) 8 (by decide +kernel)
private def c7_48 : Walk 7 := Walk.step (c7_40) 8 (by decide +kernel)
private def c7_56 : Walk 7 := Walk.step (c7_48) 8 (by decide +kernel)
private def c7_64 : Walk 7 := Walk.step (c7_56) 8 (by decide +kernel)
private def c7_72 : Walk 7 := Walk.step (c7_64) 8 (by decide +kernel)
private def c7_80 : Walk 7 := Walk.step (c7_72) 8 (by decide +kernel)
private def c7_88 : Walk 7 := Walk.step (c7_80) 8 (by decide +kernel)
private def c7_96 : Walk 7 := Walk.step (c7_88) 8 (by decide +kernel)
private def c7_104 : Walk 7 := Walk.step (c7_96) 8 (by decide +kernel)
private def c7_112 : Walk 7 := Walk.step (c7_104) 8 (by decide +kernel)
private def c7_120 : Walk 7 := Walk.step (c7_112) 8 (by decide +kernel)
private def c7_128 : Walk 7 := Walk.step (c7_120) 8 (by decide +kernel)
private def c7_136 : Walk 7 := Walk.step (c7_128) 8 (by decide +kernel)
private def c7_144 : Walk 7 := Walk.step (c7_136) 8 (by decide +kernel)
private def c7_152 : Walk 7 := Walk.step (c7_144) 8 (by decide +kernel)
private def c7_160 : Walk 7 := Walk.step (c7_152) 8 (by decide +kernel)
private def c7_168 : Walk 7 := Walk.step (c7_160) 8 (by decide +kernel)
private def c7_176 : Walk 7 := Walk.step (c7_168) 8 (by decide +kernel)
private def c7_184 : Walk 7 := Walk.step (c7_176) 8 (by decide +kernel)
private def c7_192 : Walk 7 := Walk.step (c7_184) 8 (by decide +kernel)
private def c7_200 : Walk 7 := Walk.step (c7_192) 8 (by decide +kernel)
private def c7_208 : Walk 7 := Walk.step (c7_200) 8 (by decide +kernel)
private def c7_216 : Walk 7 := Walk.step (c7_208) 8 (by decide +kernel)
private def c7_224 : Walk 7 := Walk.step (c7_216) 8 (by decide +kernel)
private def c7_232 : Walk 7 := Walk.step (c7_224) 8 (by decide +kernel)
private def c7_240 : Walk 7 := Walk.step (c7_232) 8 (by decide +kernel)
private def c7_248 : Walk 7 := Walk.step (c7_240) 8 (by decide +kernel)
private def c7_256 : Walk 7 := Walk.step (c7_248) 8 (by decide +kernel)
theorem b_7_0_256 : Rect 7 0 256 := c7_256.safe
private def c8_8 : Walk 8 := Walk.step (Walk.start 8) 8 (by decide +kernel)
private def c8_16 : Walk 8 := Walk.step (c8_8) 8 (by decide +kernel)
private def c8_24 : Walk 8 := Walk.step (c8_16) 8 (by decide +kernel)
private def c8_32 : Walk 8 := Walk.step (c8_24) 8 (by decide +kernel)
private def c8_40 : Walk 8 := Walk.step (c8_32) 8 (by decide +kernel)
private def c8_48 : Walk 8 := Walk.step (c8_40) 8 (by decide +kernel)
private def c8_56 : Walk 8 := Walk.step (c8_48) 8 (by decide +kernel)
private def c8_64 : Walk 8 := Walk.step (c8_56) 8 (by decide +kernel)
private def c8_72 : Walk 8 := Walk.step (c8_64) 8 (by decide +kernel)
private def c8_80 : Walk 8 := Walk.step (c8_72) 8 (by decide +kernel)
private def c8_88 : Walk 8 := Walk.step (c8_80) 8 (by decide +kernel)
private def c8_96 : Walk 8 := Walk.step (c8_88) 8 (by decide +kernel)
private def c8_104 : Walk 8 := Walk.step (c8_96) 8 (by decide +kernel)
private def c8_112 : Walk 8 := Walk.step (c8_104) 8 (by decide +kernel)
private def c8_120 : Walk 8 := Walk.step (c8_112) 8 (by decide +kernel)
private def c8_128 : Walk 8 := Walk.step (c8_120) 8 (by decide +kernel)
private def c8_136 : Walk 8 := Walk.step (c8_128) 8 (by decide +kernel)
private def c8_144 : Walk 8 := Walk.step (c8_136) 8 (by decide +kernel)
private def c8_152 : Walk 8 := Walk.step (c8_144) 8 (by decide +kernel)
private def c8_160 : Walk 8 := Walk.step (c8_152) 8 (by decide +kernel)
private def c8_168 : Walk 8 := Walk.step (c8_160) 8 (by decide +kernel)
private def c8_176 : Walk 8 := Walk.step (c8_168) 8 (by decide +kernel)
private def c8_184 : Walk 8 := Walk.step (c8_176) 8 (by decide +kernel)
private def c8_192 : Walk 8 := Walk.step (c8_184) 8 (by decide +kernel)
private def c8_200 : Walk 8 := Walk.step (c8_192) 8 (by decide +kernel)
private def c8_208 : Walk 8 := Walk.step (c8_200) 8 (by decide +kernel)
private def c8_216 : Walk 8 := Walk.step (c8_208) 8 (by decide +kernel)
private def c8_224 : Walk 8 := Walk.step (c8_216) 8 (by decide +kernel)
private def c8_232 : Walk 8 := Walk.step (c8_224) 8 (by decide +kernel)
private def c8_240 : Walk 8 := Walk.step (c8_232) 8 (by decide +kernel)
private def c8_248 : Walk 8 := Walk.step (c8_240) 8 (by decide +kernel)
private def c8_256 : Walk 8 := Walk.step (c8_248) 8 (by decide +kernel)
private def c8_264 : Walk 8 := Walk.step (c8_256) 8 (by decide +kernel)
private def c8_272 : Walk 8 := Walk.step (c8_264) 8 (by decide +kernel)
private def c8_280 : Walk 8 := Walk.step (c8_272) 8 (by decide +kernel)
private def c8_288 : Walk 8 := Walk.step (c8_280) 8 (by decide +kernel)
private def c8_296 : Walk 8 := Walk.step (c8_288) 8 (by decide +kernel)
private def c8_304 : Walk 8 := Walk.step (c8_296) 8 (by decide +kernel)
private def c8_312 : Walk 8 := Walk.step (c8_304) 8 (by decide +kernel)
private def c8_320 : Walk 8 := Walk.step (c8_312) 8 (by decide +kernel)
private def c8_328 : Walk 8 := Walk.step (c8_320) 8 (by decide +kernel)
private def c8_336 : Walk 8 := Walk.step (c8_328) 8 (by decide +kernel)
private def c8_344 : Walk 8 := Walk.step (c8_336) 8 (by decide +kernel)
private def c8_352 : Walk 8 := Walk.step (c8_344) 8 (by decide +kernel)
private def c8_360 : Walk 8 := Walk.step (c8_352) 8 (by decide +kernel)
private def c8_368 : Walk 8 := Walk.step (c8_360) 8 (by decide +kernel)
private def c8_376 : Walk 8 := Walk.step (c8_368) 8 (by decide +kernel)
private def c8_384 : Walk 8 := Walk.step (c8_376) 8 (by decide +kernel)
private def c8_392 : Walk 8 := Walk.step (c8_384) 8 (by decide +kernel)
private def c8_400 : Walk 8 := Walk.step (c8_392) 8 (by decide +kernel)
private def c8_408 : Walk 8 := Walk.step (c8_400) 8 (by decide +kernel)
private def c8_416 : Walk 8 := Walk.step (c8_408) 8 (by decide +kernel)
private def c8_424 : Walk 8 := Walk.step (c8_416) 8 (by decide +kernel)
private def c8_432 : Walk 8 := Walk.step (c8_424) 8 (by decide +kernel)
private def c8_440 : Walk 8 := Walk.step (c8_432) 8 (by decide +kernel)
private def c8_448 : Walk 8 := Walk.step (c8_440) 8 (by decide +kernel)
private def c8_456 : Walk 8 := Walk.step (c8_448) 8 (by decide +kernel)
private def c8_464 : Walk 8 := Walk.step (c8_456) 8 (by decide +kernel)
private def c8_472 : Walk 8 := Walk.step (c8_464) 8 (by decide +kernel)
private def c8_480 : Walk 8 := Walk.step (c8_472) 8 (by decide +kernel)
private def c8_488 : Walk 8 := Walk.step (c8_480) 8 (by decide +kernel)
private def c8_496 : Walk 8 := Walk.step (c8_488) 8 (by decide +kernel)
private def c8_504 : Walk 8 := Walk.step (c8_496) 8 (by decide +kernel)
private def c8_512 : Walk 8 := Walk.step (c8_504) 8 (by decide +kernel)
theorem b_8_0_512 : Rect 8 0 512 := c8_512.safe
end
end WagonTail
end
section
namespace WagonKilo
def digit (x j : ℕ) : ℕ := (x >>> (10*j)) % 1024
@[simp] theorem digit_zero (x : ℕ) : digit x 0 = x%1024 := by simp [digit]
theorem digit_succ (x j : ℕ) : digit x (j+1) = digit (x/1024) j := by
  unfold digit; simp only [Nat.shiftRight_eq_div_pow, Nat.mul_add,Nat.mul_one,pow_add]
  rw [Nat.div_div_eq_div_mul]; congr 2; ring
private theorem decomp (a c b g : ℕ) : a+c*g+b =
  (a/1024 + (c/1024)*g + b/1024)*1024 + (a%1024+(c%1024)*g+b%1024) := by
  calc
    _ = (a%1024+1024*(a/1024)) + (c%1024+1024*(c/1024))*g + (b%1024+1024*(b/1024)) := by
      simp [Nat.mod_add_div]
    _ = _ := by ring
theorem digit_add_mul (a c b g j : ℕ)
    (small : ∀ i≤j, digit a i + digit c i*g + digit b i < 1024) :
    digit (a+c*g+b) j = digit a j + digit c j*g + digit b j := by
  induction j generalizing a c b with
  | zero =>
    have h := small 0 (by omega); simp only [digit_zero] at *
    rw [decomp a c b g]; omega
  | succ j ih =>
    have h := small 0 (by omega); simp only [digit_zero] at h
    have div : (a+c*g+b)/1024 = a/1024+(c/1024)*g+b/1024 := by
      rw [decomp a c b g]; omega
    simp only [digit_succ, div]; apply ih
    intro i hi; simpa only [←digit_succ] using small (i+1) (by omega)
theorem flag_iff (x j : ℕ) : x.testBit (10*j+9) = true ↔ 512 ≤ digit x j := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    pow_add,show 2^9=512 by decide]
  rw [←Nat.div_div_eq_div_mul]; omega
theorem lanes_sound {S C K G M j : ℕ} (gate : (S+C*G+K) &&& M = M)
    (flag : M.testBit (10*j+9)=true)
    (small : ∀ i≤j, digit S i + digit C i*G + digit K i < 1024)
    (dest : ℕ) (comp : digit K j + dest = 512) : dest ≤ digit S j + digit C j*G := by
  have he := congrArg (fun x : ℕ => x.testBit (10*j+9)) gate
  simp only [Nat.testBit_and,flag,Bool.and_true] at he
  have h := (flag_iff _ _).mp he
  rw [digit_add_mul _ _ _ _ _ small] at h; omega
end WagonKilo
end
section
namespace WagonTransfer
theorem pricedCycle {S : Type} (P : S → Int) (s t u : S) (a b c B : Int)
    (h₀ : B+1 ≤ 3*a + P s-P t) (h₁ : B+1 ≤ 3*b + P t-P u)
    (h₂ : B+1 ≤ 3*c + P u-P s) : B < a+b+c := by omega
theorem anchoredCycle {S C : Type} (color : S → C) (P Q : C → S → Int)
    (s t u v : S) (a b c B : Int) (same : color s = color v)
    (h₀ : P (color s) t ≤ a) (h₁ : Q (color s) u ≤ b+P (color s) t)
    (h₂ : B+1 ≤ c+Q (color v) u) : B < a+b+c := by rw [←same] at h₂; omega
theorem scalarPath {S : Type} (legal : S → S → Prop) (cost : S → Int)
    (phi : Nat → S → Int) (st : Nat → S) (prefixCost : Nat → Int)
    (seed : phi 0 (st 0) ≤ prefixCost 0) (k : Nat)
    (edges : ∀ j < k, legal (st j) (st (j+1)))
    (cert : ∀ j < k, ∀ s t, legal s t → phi (j+1) t ≤ phi j s + cost s)
    (add : ∀ j < k, prefixCost (j+1) = prefixCost j + cost (st j)) :
    phi k (st k) ≤ prefixCost k := by
  induction k with
  | zero => exact seed
  | succ k ih =>
    have pre := ih (fun j h => edges j (by omega)) (fun j h => cert j (by omega))
        (fun j h => add j (by omega))
    have step := cert k (by omega) _ _ (edges k (by omega))
    rw [add k (by omega)]; omega
end WagonTransfer
end
section
namespace WagonMask
open WagonGeom Finset
def occ (D : Finset Pt) (x y : ℤ) : Bool := decide ((x,y) ∈ D)
def val (b : Bool) : ℤ := (b.toNat : ℕ)
def mask (D : Finset Pt) (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mask D x k ||| (if occ D x k then 2^k else 0)
theorem bit_mask (D : Finset Pt) (x : ℤ) (d k : ℕ) :
    (mask D x d).testBit k = (decide (k<d) && occ D x k) := by
  induction d with
  | zero => simp [mask]
  | succ d ih =>
    simp only [mask, Nat.testBit_or, ih]
    by_cases e : k=d
    · subst k; cases h : occ D x d <;> simp [h, Nat.testBit_two_pow]
    · have ne : d≠k := Ne.symm e
      have he : (k<d+1) ↔ k<d := by omega
      cases h : occ D x d <;> simp [h,Nat.testBit_two_pow,ne,he]
theorem mask_lt (D : Finset Pt) (x : ℤ) (d : ℕ) : mask D x d < 2^d := by
  apply Nat.lt_pow_two_of_testBit; intro k hk; simp [bit_mask, Nat.not_lt_of_ge hk]
private theorem sum_shift (D : Finset Pt) (x y dx dy : ℤ) :
    (∑ u ∈ D, hit (x,y) (u.1+dx,u.2+dy)) = val (occ D (x-dx) (y-dy)) := by
  classical
  calc
    _ = ∑ u ∈ D, (if u=(x-dx,y-dy) then (1:ℤ) else 0) := by
      apply sum_congr rfl; rintro ⟨a,b⟩ _; unfold hit
      have e : ((x,y)=(a+dx,b+dy)) ↔ ((a,b)=(x-dx,y-dy)) := by
        simp only [Prod.mk.injEq]; omega
      exact if_congr e rfl rfl
    _ = _ := by simp [occ,val]; split <;> simp_all
theorem mult_as_rows (D : Finset Pt) (x y : ℤ) : mult D (x,y) =
    val (occ D (x-1) y) + val (occ D (x-1) (y+1)) +
    val (occ D x y) + val (occ D x (y-1)) + val (occ D x (y+1)) +
    val (occ D (x+1) y) + val (occ D (x+1) (y-1)) := by
  classical
  let T := fun (a b : ℤ) => ∑ u ∈ D, hit (x,y) (u.1+a,u.2+b)
  have eq : mult D (x,y) = T 0 0 + T 1 0 + T (-1) 0 + T 0 1 + T 0 (-1) + T 1 (-1) + T (-1) 1 := by
    simp [T,mult,slots,sub_eq_add_neg,sum_add_distrib]
  simp only [eq,T,sum_shift,sub_zero,sub_neg_eq_add]; ring
theorem neg_row {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (x : ℤ) : occ D x (-1) = false := by
  by_contra! h
  have hm : (x,-1) ∈ D := by simpa [occ] using h
  have := mem_board.mp (hd hm); omega
theorem bit_up {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (x : ℤ) {k d : ℕ} (hk : k<d) :
    ((mask D x d) <<< 1).testBit k = occ D x ((k:ℤ)-1) := by
  cases k with
  | zero => simp [Nat.testBit_shiftLeft,neg_row hd]
  | succ k => simp [Nat.testBit_shiftLeft,bit_mask,show k<d by omega]
theorem bit_down (D : Finset Pt) (x : ℤ) {k d : ℕ} (hk : k+1<d) :
    ((mask D x d) >>> 1).testBit k = occ D x ((k:ℤ)+1) := by
  simp [Nat.testBit_shiftRight,bit_mask,Nat.add_comm 1 k,hk]
def rowCount (a b c k : ℕ) : ℤ := val (a.testBit k) + val ((a >>> 1).testBit k) +
    val (b.testBit k) + val ((b <<< 1).testBit k) + val ((b >>> 1).testBit k) +
    val (c.testBit k) + val ((c <<< 1).testBit k)
theorem physical_row {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (x : ℤ)
    {k da db dc : ℕ} (ha : k+1<da) (hb : k+1<db) (hc : k<dc) :
    rowCount (mask D (x-1) da) (mask D x db) (mask D (x+1) dc) k = mult D (x,k) := by
  simp [rowCount, bit_down _ _ ha, bit_down _ _ hb, bit_up hd _ (show k<db by omega),
    bit_up hd _ hc, bit_mask,show k<da by omega,show k<db by omega,hc,mult_as_rows]
def need (h a b : ℕ) := let l := 2^h-1; l ^^^ (l &&& (a ||| (a >>> 1) ||| b ||| (b <<< 1) ||| (b >>> 1)))
def cover (c : ℕ) := c ||| (c <<< 1)
theorem legal_of_rows {h a b c : ℕ} (hr : ∀ k<h, 1 ≤ rowCount a b c k) :
    need h a b &&& cover c = need h a b := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [need,cover,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  by_cases hk : k<h
  · have HH := hr k hk
    simp only [hk,decide_true,Bool.true_and] at *
    unfold rowCount at HH
    generalize a.testBit k = A at HH ⊢
    generalize (a >>> 1).testBit k = E at HH ⊢
    generalize b.testBit k = F at HH ⊢
    generalize (b <<< 1).testBit k = G at HH ⊢
    generalize (b >>> 1).testBit k = H at HH ⊢
    generalize c.testBit k = I at HH ⊢
    generalize (c <<< 1).testBit k = J at HH ⊢
    revert HH; decide +revert
  · simp [hk]
theorem physical_legal {n : ℕ} {D : Finset Pt} (hd : Dominates n D) (x : ℤ)
    {h da db dc : ℕ} (hx : 0≤x) (hboard : x+h≤n) (ha : h<da) (hb : h<db) (hc : h≤dc) :
    let a := mask D (x-1) da; let b := mask D x db; let c := mask D (x+1) dc
    need h a b &&& cover c = need h a b := by
  apply legal_of_rows; intro k hk
  rw [physical_row hd.1 x (by omega) (by omega) (by omega)]
  exact hd.2 _ (mem_board.mpr ⟨hx,by positivity,by omega⟩)
def pop (h b : ℕ) : ℤ := ∑ k ∈ range h, val (b.testBit k)
def L (h b : ℕ) := pop h b + pop h (b <<< 1)
def R (h b : ℕ) := pop h b + pop h (b >>> 1)
def B (h b : ℕ) := pop h b + pop h (b <<< 1) + pop h (b >>> 1) + 2*val (b.testBit 0) - h - 1
def Q (h b : ℕ) := B h b + L h b + R h b
def column (n : ℕ) (D : Finset Pt) (x : ℤ) (h : ℕ) : ℤ :=
  (∑ k ∈ range h, loss n D (x,k)) - 1
private theorem wall_at {n : ℕ} (D : Finset Pt) (x : ℤ) (k : ℕ) (hz : x+k+1≠n) :
    (if (x,(k:ℤ))∈D then missing n (x,k) else 0) =
    (if x=0 then 2*val (occ D x k) else 0) + (if k=0 then 2*val (occ D x 0) else 0) := by
  by_cases hk : k=0
  · subst k; simp [missing,hz,occ,val] at *; split_ifs <;> simp_all
  · have hk' : (k:ℤ)≠0 := by exact_mod_cast hk
    simp [missing,hz,hk,hk',val,occ]; split_ifs <;> simp_all
theorem column_exact {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (x : ℤ)
    {h da db dc : ℕ} (hh : 0<h) (hz : x+h<n) (ha : h<da) (hb : h<db) (hc : h≤dc) :
    let a := mask D (x-1) da; let b := mask D x db; let c := mask D (x+1) dc
    column n D x h = B h b + R h a + L h c + (if x=0 then 2*pop h b else 0) := by
  classical
  let a := mask D (x-1) da; let b := mask D x db; let c := mask D (x+1) dc
  change column n D x h = B h b + R h a + L h c + _
  have cell (k : ℕ) (hk : k<h) : loss n D (x,k) = rowCount a b c k - 1 +
      (if x=0 then 2*val (b.testBit k) else 0) + (if k=0 then 2*val (b.testBit 0) else 0) := by
    rw [physical_row hd x (by omega) (by omega) (by omega)]
    simp only [loss,wall_at (n:=n) D x k (by omega),b,bit_mask,show k<db by omega,
      show 0<db by omega,decide_true,Bool.true_and,Nat.cast_zero]; ring
  unfold column
  rw [sum_congr rfl (fun k hk => cell k (mem_range.mp hk))]
  simp only [rowCount,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    card_range,sum_ite_eq',mem_range,hh,if_true]
  unfold B R L pop
  change _ = _ + (if x=0 then 2*(∑ k ∈ range h, val (b.testBit k)) else 0)
  by_cases hx : x=0 <;> simp only [hx,if_true,if_false,sum_const_zero,←mul_sum] <;> ring
theorem flat_step {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (x : ℤ) (hz : x+8<n) :
    let a := mask D (x-1) 9; let b := mask D x 9; let c := mask D (x+1) 9
    column n D x 8 + R 8 b - L 8 c - (if x=0 then 2*pop 8 b else 0) =
      R 8 a - L 8 b + Q 8 b := by
  dsimp only
  rw [column_exact hd x (by decide) hz (da:=9) (db:=9) (dc:=9) (by decide) (by decide) (by decide)]
  unfold Q; ring
end WagonMask
end
section
namespace WagonStrip
open WagonGeom WagonMask Finset
def height (n j : ℕ) : ℕ := min 8 (n-8-j)
def masks (n : ℕ) (D : Finset Pt) (x : ℤ) := mask D x (height n x.toNat + 1)
theorem strip_columns (n : ℕ) (D : Finset Pt) :
    stripCharge n D 0 - (n-8 : ℕ) = ∑ j ∈ range (n-8), column n D j (height n j) := by
  classical
  let rect := (range (n-8)).sigma (fun j => range (height n j))
  let S := (board n).filter fun v => v.2<8 ∧ 8≤(n:ℤ)-1-v.1-v.2
  have e : (∑ p ∈ rect, loss n D ((p.1:ℕ),(p.2:ℕ))) = ∑ v ∈ S, loss n D v := by
    apply sum_bij (fun p _ => ((p.1:ℤ),(p.2:ℤ)))
    · rintro ⟨x,y⟩ hp; simp [rect,height] at hp; simp [S]; omega
    · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he; simp at he; obtain ⟨rfl,rfl⟩ := he; rfl
    · rintro ⟨x,y⟩ hv; simp [S] at hv
      refine ⟨⟨x.toNat,y.toNat⟩,?_,?_⟩
      · simp [rect,height]; omega
      · simp; omega
    · intro p _; rfl
  have st : stripCharge n D 0 = ∑ v ∈ S, loss n D v := by
    simp only [S,sum_filter,stripCharge]; rfl
  rw [st,←e]; simp only [rect,sum_sigma,column,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
private theorem sizes (n j : ℕ) :
    height n j < height n ((j:ℤ)-1).toNat + 1 ∧ height n j ≤ height n ((j:ℤ)+1).toNat + 1 := by
  unfold height; omega
theorem side_column {n : ℕ} {D : Finset Pt} (hd : Dominates n D) {j : ℕ} (hj : j<n-8) :
    let h := height n j; let a := masks n D (j-1:ℤ); let b := masks n D j; let c := masks n D (j+1:ℤ)
    (need h a b &&& cover c = need h a b) ∧
      column n D j h = B h b + R h a + L h c + (if j=0 then 2*pop h b else 0) := by
  dsimp only
  have he := sizes n j
  have hp : 0 < height n j := by unfold height; omega
  have hz : (j:ℤ)+height n j < n := by unfold height; omega
  constructor
  · simpa [masks] using physical_legal hd (j:ℤ) (h:=height n j) (db:=height n j+1)
      (by positivity) (le_of_lt hz) he.1 (by omega) he.2
  · simpa [masks] using column_exact hd.1 (j:ℤ) (h:=height n j) (db:=height n j+1)
      hp hz he.1 (by omega) he.2
theorem truncate_need (h a b : ℕ) : need h (a % (2^(h+1))) b = need h a b := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [need,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases hk : k<h
  · simp [hk,show k<h+1 by omega,show 1+k<h+1 by omega]
  · simp [hk]
def full (D : Finset Pt) (x : ℤ) := mask D x 9
def st (D : Finset Pt) (j : ℕ) : ℕ × ℕ :=
  (full D j,need 8 (full D ((j:ℤ)-1)) (full D j))
def legal (s t : ℕ × ℕ) := s.1<512 ∧ t.1<512 ∧ t.2=need 8 s.1 t.1 ∧ s.2 &&& cover t.1 = s.2
theorem path_edges {n : ℕ} {D : Finset Pt} (hd : Dominates n D) {j : ℕ} (hj : j+8≤n) :
    legal (st D j) (st D (j+1)) := by
  have e : (((j+1:ℕ):ℤ)-1)=(j:ℤ) := by omega
  refine ⟨mask_lt _ _ 9,mask_lt _ _ 9,?_,?_⟩
  · simp only [st,e]
  · simpa only [st,full,Nat.cast_add,Nat.cast_one] using physical_legal hd (j:ℤ) (h:=8)
      (da:=9) (db:=9) (dc:=9) (by positivity) (by omega) (by decide) (by decide) (by decide)
def leftWall (D : Finset Pt) := 2*pop 8 (full D 0)
def prefixCost (n : ℕ) (D : Finset Pt) (j : ℕ) : ℤ :=
  leftWall D + (∑ k ∈ range j, (column n D k 8 - if k=0 then leftWall D else 0)) +
    R 8 (full D ((j:ℤ)-1)) - L 8 (full D j)
theorem prefix_add {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) {j : ℕ} (hj : j+8<n) :
    prefixCost n D (j+1) = prefixCost n D j + Q 8 (st D j).1 := by
  have h := flat_step hd (j:ℤ) (by omega)
  simp only [prefixCost,sum_range_succ,st,full,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  simp only [leftWall,full]
  by_cases e : j=0
  · subst j; norm_num at h ⊢; linarith
  · have e' : (j:ℤ)≠0 := by exact_mod_cast e
    simp only [e,e',if_false] at *; linarith
theorem physical_scalarPath {n : ℕ} {D : Finset Pt} (hd : Dominates n D)
    (scale price : ℤ) (phi : ℕ → ℕ × ℕ → ℤ) (k : ℕ) (hk : k+8≤n)
    (seed : phi 0 (st D 0) ≤ scale * prefixCost n D 0 + price)
    (cert : ∀ j<k, ∀ s t, legal s t → phi (j+1) t ≤ phi j s + scale*Q 8 s.1) :
    phi k (st D k) ≤ scale * prefixCost n D k + price := by
  apply WagonTransfer.scalarPath legal (fun s => scale*Q 8 s.1) phi (st D)
      (fun j => scale*prefixCost n D j + price) seed k
  · intro j hj; exact path_edges hd (by omega)
  · exact cert
  · intro j hj; rw [prefix_add hd.1 (by omega)]; ring
end WagonStrip
end
section
namespace PhaseProfiles
def tight (x : Nat) : Nat :=
 let i := min x 309
 let t := i/16
 (((if t<10 then (if t<5 then (if t<2 then (if t<1 then 0xbbbbaab8a99a9a999888999aa99a78888896677877aabbbbb99aa99a88888878898889778776866776766699696668857636666666699666467764666996669bacbca89aaaaa98a99998a9aa9978898886777786abbbbaa8a9aa998889887788999857888777767667696966647596643669663396966617696656969666bbbaabba99a9a899888999aa99a988888976778776abbbbba9aa99a98888878898889878776876776766699696668857666666663699666667764646996666aabacbb9b9aaaa9aa999999a9a9988888886777768abbbbaa99a9a997888988889898978888777676666669666645756663666666669666656766666696666acacbbbb9baab9a9999999a9a9a988888888778676bbbbaba9a9a9a98989888898989888887876766767696666659566666666666696666667666666966666acacabba9baab9a9999999a999a988888887778676bbbaaba9a999a98988788898989888877876766767696666659564666666366696666667665666966666cacabba9baab9a999999aa999a9988888887786767bbaababa999a999887888989898888778787667676966666695646656663666966666676656669666666cabbabaaab9a9a9999a9999a998988888778676776aabab9a99a99898788878989888877878686767676666666664665456366636666663665666466666666cabbabaaaa9a9a9998a9999a998988888778676776aabab9a99a998987888789898888778786867676766666666646654563666366666636656664666666669cabbab9aab9a999999a9899a998788888768676779aabab9899a9986878877798988867787866676767666666616466540636663366666326566643666666abbab9caa9a99a998a9999a9988988887786767768abab99a9a998897887768898887978786677676766666666646654163666306666633656664266666636cbcbccaaaabab9a8a8a99bababb9a9a99a88788886cbcbccabababb9a9999a8a8a8a9788898878778686c99c6c6a89a6c596996c396996c3a89a6a5c6996c3bbcacaaaa9aa9998a89999aa999988888876777776abbbaaa99a99988878888889898778877677776676699669668956756666663669666368766456696693bbbbacaa9aa9a899889999aaa9a788998968788778abbbbb89aaa9a78889896998889777776857777766999996378997616699660699966077774619999963bbbbacaa9a99a889889999aa89a788978968788777abb9bb89aa89a78887896898889777766857776766999696378947616693660699366077744619996963cabbab9aaa9a999998a9999a998888888778676776aabab9999a99888788776989888777878666767676666666664665416366630666663365666426666663 else 0xbcacbcbb9babbaaaaa999aa9aaa998899888788786cbbbbbaaa9aaa98889898998a99898888877767768996996689597669669666996996697698669969966bcacbbbb9aaabaaaaa999aa9aaa988899887778786bbbbbbaaa9aaa98989898998a99898788877767768996996689597669669666996996697698669969966bbacbcba9babaaaaaa999aa9aa9998899888787786bbbbbaaaa9aa997889888998999888888777767767996996687597669669666996996697698669969966bbabacba9aa9a999889999a9a9a988898887788776abbbbba9a9a9a97989898998889878786877767766996996678597666669666696966677694669969966acbbbbb9a9a9a999999889aa9aa889988977788778bbbabb99aa9aa88988987899998868778767667777966999676678846666663666696346677749669966bcbbbababaa9ba999a8a9aa9aa9a98898887768787bbacbbbaa9aa997988889998988888788886667767666996966688586669666666996666697686669966bbbbbaaa9a99a99999889aa9aa9998888887767787bbabbbbaa9aa997888888998988887787766667767666996966688576666666666996666677646669966bbbbaaba9aa99989889999aaa99a88998898787778abbbbbb9aaa99a8989898898888977786677776766999696678967666696666699666677764469996966bbbbacaa8a99a8998899999aa9a988988988787776aabbbba99a99a98788798988889877786877777766999996677987646396663669666374774659996966bbbbacaa8a99a7998899999aa9a888988978787776aabbbb999a99a88788796988889777786867777766999996677987646396660669666374774619996966abbacbcaa9aaaa998a9999aa9aa988889886777778abbbbba9aa9aa97888988898899978788877776766699696648759663966966699696659769666996966bbbbbacaaaaa9a9aa9a99aaa9a9988979787776768bbbabaa9aa9a899788788899897987778877776776999696688968666996966699696687769666996966bbbbbacabaaa9aaaa9a99aaa9a9988989787777768bbbabaa9aa9a899788788899897988778677776776999696688968666996966699696689769466996966bbabacba9aa9a999889999a999a988878887786776abbabba9a999a97889798998889877786877766766996696678567666666666696666677664669966966abbacacaa9a9aa998a9999a99a9988888886767778ababbba9a99a997888888898898978788877676766666696646659563666666666696656667666666966bbbacbb9aa9a9a9888999aaa9aa988989987777788bbbbbbaaaa9aa99888988988899977868777777666999966689976666996666999666677946669999666) else (if t<3 then 0xcbbbabaa9a9aa99999889a99a9a988888987677787baabbbba99a9a97888888989988887787866667677666969966685976666696666969666676946669696ababbab8a8a8998898899999a99a88897886877677aaabaab999a99a8878888888888977677686776676699669647766763636366366666657464466996696bbbbacba9aa9a9998899a9aaa9aa88998998788778abbbbbb9aaa9aa8989898998889978786877777766999996678997666699666699966677794669999966bbbbacba9aa9a9998899a9aaa9a988998988788778abbbbba9aaa9a98989898998889978786877777766999996678997666699666699966677794669999966bbbbacba9aa9a999889999aaa9aa88998998788778abbbbbb9aaa9aa8989898998889977786877777766999996678997666699666699966677794669999966bbbbacba9aa9a999889999aaa9aa88998998787778abbbbbb9aaa9aa8989898998889977786877777766999996678997666699666699966677794669999966bbbbaaba9aa999998899a9aaa99a88998898788778abbbbbb9aaa99a8989898998888978786677777766999996678997666699666699966677794469999966bbbbacba9aa9a8998899a9aaa9a988998978788776abbbbba9aaa9a98889898998889878776877777766999996678997666699663699966677774649999966bbbbacba9aa9a8998899a9aa99a988988978788776abbabba9aa99a98888898998889878776877777766999996678877666696663699666677774649999966bbbbacba9aa9a8998899a9aa99a888988978788776abbabb99aa99a88888897998889878776867777766999996678977646696663699666377774649999966bbbbacba9aa9a899888999aaa9a988998978788776abbbbba9aaa9a98889878998889878776876777766699996668997666699663699966667774646999966bbbbbac9a9aa9aa998899a9aaa9a98889897877877babbbbba9aaa9a8898887999888977878686677776669999666889766669966669996666779466699966ccbbbcbbaaaaaa9a8a9aaaa9aaaa99898987788787bbacbbbaa9a9a9798888999898a888787887867767996996999688689969966996996699697689969966bcacbcbb9babbaaaaa999aa9aaa998899888788786cbbbbbaaa9aaa98989898998a99898888877767768996996689597669669666996996697698669969966bcacbcbb9babbaaaaa999aa9aaa988899887788786bbbbbbaaa9aaa98989898998a99898888877767768996996689597669669666996996697698669969966bcacbcba9babbaaaaa999aa9aaa998899888788786cbbbbbaaa9aaa97989898998a99898888877767768996996689597669669666996996697698669969966 else (if t<4 then 0xcbcabbaabaab9a9999aaaaa99aa999888887786777bbaabbbaa99aa99887888999899888778887767776996699697648759663966996699698659769966996cbcbbcaabaab9aa9999a8aaa9a9999888888786777bbbabaaaaa9a999898887a99899888879777768776996699697668749666963996696698669759966996bacbbbb99a9a9a899999889aa9aa789988987788779bbbabb89aa9aa7898898889999866877877766777696699947667883666666366669644667776966996cbcbbbaaabaa9b9999a8aaaa9aa999889888786878bbbacbbaaa9aa99898898999898888879887667776966699696668959666966966699696669769666996bbcbbbaaabaa9b9999a8aaaa9aa989889887786878bbbacbb9aa9aa99898898899898888879887667776966699696668959666966966699696669769666996abbbbba9a9a99a99999889aa9aa989888887776778bbbabbb9aa9aa98788888899898868778777666776966699676668856666666666699646667766666996bbbbbaa9a9aa999898899a9aaa9998899888878777babbbbba9aaa998898989989888877778666777676699969667896766669666669966667776446999696abbbbac8a9a99a999889979aa89a688978988788778abb9bb79aa89a6888789799888957776686777776399969617894760669366069936617774463999696cbcccbababbaa9aaaa9b9baaa9a9a8998978777886cbbbacab9aa9a88979898a89999798887887778677999969698996869699696969969698996969699696cbcbcbababaaa9aaaa9b9baaa9a9a8998978777886cbbbacab9aa9a88979898a89999788877887778677999969698996869699696969969698976969699696cbcccb9babbaa8aaaa9baaaaa9a898998978777886bbbbacaa9aa9a88979888a89999788887857778677999969698996849699693969969398996919699696cabbacbaab9aab99aaa9999aa9aa88888998677777aabbbbb99aa9aa8788898989989977888886777676669969664875966396696669969665976966699696cabbacbaaa9aaa9998a9999aa9aa88888988677777aabbbbb99aa9aa8788898989889977878886777676669969664875966396696669969665976966699696cbbbbbaaabaaa99aaa9a99aaa9a988898978777776abbbaba99aa9a88978878989989778877866777677699969668896866699696669969668976946699696accb9bb9aaa8ba9a99a8a9a9a8aa89897987788687bbacabb9a9a8a97988889899978868785887667777966969976684986669396666939646691989669696cbbbacbaaa9aaa999a8a9a99a9aa88888987677787baabbbba99a9a9788888898998a887787886867677666969966685976666696666969666676986669696 else 0xbbcbcccaababaa9aaaaa9aab9aa998a79888786778cbcabbaaab9aa9988979899a899987988877776776999699688969969996996999699697969969996996bbcbcbcaababaa9aaaaa9aab9aa998a79888786778cbcabbaaab9a99988979899a898987888877776776999699688969969996996999699697969969996996bbbbcacabaab9abaaaaa9aaaaa9998989888787778cbcbbbaaaa9a999889798999898988788677777786999999688989769996966999696699789469996996bbcacbcab9babb9aaaa999aa9aaa89889986878878acbbbbb9aa9aaa88989898998a9979888888776776699699668959766966966699699669769866996996bbcacbbab9aaab9aaaa999aa9aaa88889986777878abbbbbb9aa9aaa88989898998a9979878888776776699699668959766966966699699669769866996996bbcacbcab9aaba9aaaa999aa9aaa88889986778778abbbbbb9aa9aaa8898989899899979878887776776699699668959766966966699699669769866996996bbbabac9a9aa9a999889999a9a9a88889886778877aabbbbb99a9a9a8898989899888977878686776776699699667859766666966669696667769466996996cbcbbcaabbab9ba999aaaaaa9aa999889888786878bbbacbbaaa9aa99898898a99899888879887768776996699697668959666966996699698669769966996cbcbbcaabbab9ba999a9aaaa9aa999889888786878bbbacbbaaa9aa99898898a99899888879887768776996699697668959666966996699698669769966996cbbbbcaaaaaa9aa998a9aaaa9aa999889888786877bbbacbbaaa9aa99898898a99899888879887768776996699697668959666966996699698669769966996cbcbbcaabbab9ba999aaaaaa9aa999888888786778bbbabbbaaa9aa99898898a99899888879887768776996699697668959666966996699698669769966996cbcbbcaabaab9ba9999a8aaa9aa999888888786778bbbabbbaaa9aa99898888a99899888879887768776996699697668959666966996699698669769966996cbcbbcaabbab9aa999aaaaaa9aa999888888786778bbbabbbaaa9aa99898898a99899888879877768776996699697668959666966996699698669769966996cbcbbcaabaab9aa9999a8aaa9aa999888888786778bbbabbbaaa9aa99898888a99899888879877768776996699697668959666966996699698669769966996cbcbbbaabaab9aa9999a8aaa9aa999888887786777bbbabbbaaa9aa99888888999899888878777767776996699697668959666966996699698669769966996bbcbbcaabbab9ba999a9aaaa9aa999889888786878bbbacbbaaa9aa99898898999899878879887768776996699697668959666966996699678669769966996))) else (if t<7 then (if t<6 then 0xabbbbac7a8a99a9998899899aa9a788988968787779aabbbb899a99a6878889798888967778686777776699999647799760639666366996617477466999996bbbbbaa9a9aa99a998899a9aaa9998899888878877babbbbba9aaa998898989999888877878666777776699999667899766669966669996667779446999996abbbbac8a9aa9aa99889979aaa9a688998988788778abbbbb79aaa9a6888989799888957877686777776399999617899760669966069996617777463999996bbbbbac8a9aa9a999888999aaa9a78899896878877aabbbbb99aaa9a8888987899888977877686677776669999666899763669966669996646777466699996cccbbcbbbaabbaaa9baaaaa9aaba99898a87788787bbacbcbaa9aab9798988999999a888788987867777996999999688989969996996999699699989969996cccbbcbbbaabbaaa9baaaaa9aaaa99898987788787bbacbbbaa9aaa9798888999999a888788887867777996999999688989969996996999699699989969996cccbbcbabaabbaaa9b8a9aa9aaba99898a87788787bbacbcbaa9aab9798988999998a888788986867777696999969688986969996696999669699986969996cbbbbbaa9a9aa99999888aa9aaa999889987887887bbabbbbaa9aaa97888898999988887787766667777666999966689976666996666999666677746669996cbbbbbaa9a9aa99a99889aa9aaa999888987787787bbabbbbaa9aaa97888888999988887787766667777666999966688976666996666999666677746669996cbbbbbaa9a8a999a99889aa99aa999888887787777bbaabbbaa99a997887888999888887777866667777666999966678976663966666699666647746669996cccbcccbbaaaba99a8a9abbbabbbaaa9aa98887988cccbcccbbbabbbaaa99a999a8a9a89989988787786c9c99c6c9a89b6c996996c996996a9b89b6c9c6996ccbbbccbaaa9b999a8a9abbaaaaaa9999998887788cccbbbbbaaaaaa9989998999899989788888787786c9c99c6c9a87a6c996696c996696a9788a6c9c6996cccbcbcbaaaaba99a8a8abbbababa9a9a998887888cccbcbcbbbababa9a999999a8a8a88889988687786c6c99c6c6a89a6c696996c696996a6a89a6c6c6996bbcbcccabbabbabaaaaa9aabaaa998a89988787778cbcbbbaaab9aa9988979899a899988988877777786999999688989969996996999699699989969996996bbbbccbaababbabaaaaa9aaaaaa998989988787777cbcbbbaaaa9aa99889798999899988988877777776999999688889969996996999699699989969996996bbcbcccabbabaabaaaaa9aab9aa998a79888786778cbcabbaaab9aa9988979899a899988988877776776999699688969969996996999699699969969996996 else 0xbccbcccbbababaa9a8a9aaabaaab98a99999788798cbcbbbcaabaaab9a8999899a899a8999888778778699c99c689a99a69999996999999699b99a699c99c6bccbcccbbabaaaa9a8a9aaabaaab98a99999788788cbcbbbcaabaaab9a8999899a899a8998888778778699c99c689a99a69999996999999699b99a699c99c6cbcbccc9bababaa8a8a99aabaabb99a99a98888998bbcbbccaabaabb89999a998a8a9989998888778686c99c6c6a99a6c669996c699996c6799a6a6c99c6c6cbcbcccaaabab9a8a8a99bababbaa9a99a98788888cbcbccbbababbaa9999a8a8a8a9988998888778686c99c6c6a89a6c696996c696996c6a89a6a6c6996c6ccbbcccbaababaa9b8a9abbaabba9999a998888897cccbccbbbaabba9a999a9a998a9989999988778776c99c996b98a996c999996c999996a99a996c99c996cccbdccbbbabbbbabaaabbabaabaa8a89988787988cbcbbcbbab9aaa99899a8a9a8a9988998988788786c9c99c6c9b99b6c9c9996c9c9996a9c99b6c9c9996bccbcccbbbabbabaaaaabaabaaba98a89988787788cbcbbcbaab9aaa998999899a89998899898778778699c99c689a99b6999999699c999699b99b699c9996bccbcccabaaaaaa998a9aaabaaaa98a99988788798cbcbbbbaabaaaa998999999989998897888778777699c999689a99969999996999999699b799699c9996bccbcbcbabaaba9aa9a8aaabaaaa98a89988787788cbcbbbbaab9aaa998999899a89898889898768778696c99c686a99a6969999696c999696a99a696c9996ccbbcccbaababaa9b8a9abbaabbaa999a999888897dccbccbbbaabba9a999a9a998a9989999988778776c99c996b98a996c999996c999996a99a996c999996bbbbbac9a9aa9aa998899a9aaa9a98899898878877babbbbba9aaa9a8898989999888977878686777776699999667899766669966669996667779466999996bbbbbac8a9aa9aa99889999aaa9a78899896878877aabbbbb99aaa9a8888989899888977877686777776699999667899763669966669996647777466999996bbbbbac8a9aa9aa99889999aa99a78898896878877aabbabb99aa99a8888889899888977877686777776699999667887763669666669966647777466999996bbbbbac9a8a99aa998899a99aa9a98898898878777baabbbba99a99a8878889998888977778686777776699999667799766639666666996667477466999996bbbbbac9a8a99a9998899a99aa9a98898898878777baabbbba99a99a8878889998888977778686777776699999667799766639666666996667477466999996abbbbac8a8a99a9998899999aa9a88898896878777aaabbbb999a99a8878889898888977778686777776699999647799763639666366996657477466999996) else (if t<8 then 0x9abbbbb8aa9baaaaa999a89aaa9a78898886777767abbbbab899aa9a8897988788998957888777677667669966945876683666669366966916876676669669abbcaca9aa9aa9998a89999aa99978888886677777aabbbaa899a9998887888788989877887766777667669966956895673666666366966656876643669669acbbbacbaab9b999999aa9a9a99a88888887868687bbababb9a9a99a8988889898988988787886676767666666956666596666666666666966666676666669acabbacaaab9a999999a9999a99a78888886867677aaababb999a99a8878889898988987787886676767666666956466596636666666666966566676666669bbbacab9aa9a8a9889999aaa9a7989989687887788bbbbb8aaaa9a798898968988897977768577777667999963989976176996606999660677746179999639cccbcccbbabbbaa9b8a9abbbabbbaaa9aa99888999dccbdccbbbabbbbaa9aa9a9a8a9a89999988788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9c6cccbcccbbababaa9b8a9abbbabbbaaa9aa99888999dccbcccbbbabbbbaa99a9a9a8a9a89999988788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9c6cccbcccbbababaa9b8a9abbbabbaaaa9aa99888999dccbccbbbbabbabaa99a9a9a8a9a89999988788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9c6cccbcccbbababaa9b8a9abbbabba9aa9aa98888999cccbccbbbbabbabaa99a9a9a8a9a89999988788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9c6cccbcccbbabbbaa9b8a9aabbabbb9aa9aa99888999bccbdccabbabbb9aa9aa9a9a8a9a89999988788796c9cc9f6a9aa9d699999c699999c6a9ba9d6c9cc9c6dcdddcccbcbbbbbbbbaabcabbabab8a99a89788998dbccbdbcabbaba9a8a9a9b9aaaa9a9998988788786c9cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9c6dcdcdcbcbcbbbabbbbaabcabbab9b8a99a79788996dbccbdacabaab99a8a9a9b9a9aa899998988788786c9cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9c6cccbcccababbbaa9b8a9abbbabbb9aa9aa98888999cccbdccbbbabbbaaa9aa9a9a8a9a89999888788796c9cc9f6c9aa9d699999c6c9999c6a9ba9a6c9cc9c6bcccbcb9baaaaaa9a99a88abbaba79999a997888879bccccb8abbaba799a9a989a99a868888987868787696c9c9496c8a83969996396c996496a9b8696c9c6ccbbcccbbababa99a8a9abbaababaa99a999888998cccbcbcbbaabab9a999999998a9a89798888787786c9c99c6c9a99a6c999996c999996a9799a6c9c99c6bccdccccbcbbbabbaaaabaabbaba98a99a89788798cbccbdbaabbaba9a8a99999aa9a99999898778778699c99c689a99b699999c699c99c699b99c699c99c6 else (if t<9 then 0xbbbacbb9aa9a9a9889999aaa9a9989989887887788bbbbbaaaaa9a999898988988899987868777777667999966989976676996666999666677946679999669bbbacbb9aa9a9a9889999aaa9aa989989987887788bbbbbbaaaa9aa99898988988899977868777777667999966989976676996666999666677946679999669bbbacbb9aa9a9a9889999aaa9aa989989987877788bbbbbbaaaa9aa99898988988899977868777777667999966989976676996666999666677946679999669cacbcbb9babbabaaa999aa9aaa9a88998897887868bbbbbaca9aaa9a989898898a998988888797677687969966995976686696669969966976986699699669cacbcbb9babbabaaa999aa9aaa9a88998887887867bbbbbaba9aaa9a989898898a998988888797677687969966995976686696669969966976986699699669cacbcbb9babbabaaa999aa9aaa9a88998897887868bbbbbaca9aaa9a889898898a998988888797677687969966995976686696669969966976986699699669cacbcbb9babaabaa9999aa9aaa9a88998887877867bbbbbaba9aaa9a9898988989998988888797677677969966995976686696669969966976986699699669cacbcbb9babbaaaaa999aa9aaa9988998887887868bbbbbaaa9aaa99989898898a998988888777677687969966995976676696666969966676986679699669bacbbbb9aa9baaaaa999aa9aaa9a88998887787867bbbbbaba9aaa9a989898898a998977888777677687969966995976686696669969966976976679699669cacbcbb9aa9aaaaaa999aa9aaa9a88998887777867bbbbbaba9aaa9a8898888989998988888777677677969966995976686696669969966976976679699669bacbcbb9babbaaaaa999a89aaa9a789988978878689bbbbac89aaa9a789898788a998968888797677687669966945976683696669369966946986696699669bacbcbb9babaaaaaa999a89aa99a789988978778689bbbaab89aa99a7898887889998968887787677677669966945976683696669369966946986696699669bbbabba99a8a899889889aa99a9989889787887767bbaabaaaa99a998887888988888887767766677667669966966776676663636666666666746446699669bbbabba99a9a8998898899a99a8989889787887767ababb9a9a99a898888878988888877767666677667669966966776476666636666663666746446699669bbbacab8a99a8a98899999aa9a9989889887877768abbbbaa9a99a997887988888898977868777777667999966979876473966636696663647746579969669bbbcacbaaa9aaa998a999a9aa99988888887677787babbbaaa99a9998887888988989987887776777667669966966895676666666666966666876676669669 else 0xbcbbcacbbab9ba999aaaaaa9aa9a98888897867788bbabbbbaa9aa9a8988989998998a88798887687767966996976689596669669966996986697699669969bcbbcacbbab9aa999aaaaaa9aa9a98888897867788bbabbbbaa9aa9a8988989998998a88798787687767966996976689596669669966996986697699669969bcbbcacaaab9aa9999a8aaa9aa9a88888897867788bbabbbb9a9aa9a8988889898998a88798787687767966996976689596669669966996986697699669969acbbcac9aab9aa9999a8a9a9aa9a88888897867788ababbbb9a9aa9a8988889898998a68798787687767966996976689596669669666996946697699669969acbbcac9aab9aa9999a8a9a9a99a88888897867778bbabaab9a9a99a8988879898998a68797787687767966996976687496669639666966946697599669969bcbbcababab9ba999a9aaaa9aa9a98898897868788bbacbbbaa9aa9a8988989998998988798877687767966996976689596669669966996986697679669969bcbbbababaa9ba999a8a9aa9aa9a98898887868787bbacbbbaa9aa998988989998988888798886677767666996966689596669669666996966697696669969bcabbacbaab9aa999aaa9a99aa9a98888897867777baabbbba99aa9a8878889998998987788886677767666996966487596639669666996966597696669969bcabbacbaab9aa999aaa9a99aa9a88888897867777baabbbba99aa9a8878889998998987788886677767666996966487596639669666996966597696669969bcabbacbaab9aa9999aa9a99aa9a88888897867777baabbbba99aa9a8878889998998987787886677767666996966487596639669666996966597696669969acbbbac8aab9aa9999a8a7a9aa9a688888978677778babbbb7a9aa9a6888889798998958787786677767366996916689590669669066996916697693669969bcccb9cabbaa8baaa9baaaaa9a8a89989797778868bbbacab9aa9a8a9798888899997a88878587786777999696989968496996939699693989969196996969bbbcacbbaaa9aa8a9aa9baaaa99a89898897877788bcbbbacaa9a99a8897989898989987886787776867999696989867689966669996666997864699966969acbbbac9aaa9aa899998a8a9999a788888957677789baaabb8a9999a7788888798998a68777787686767366696936667593666669366666936667693666969bbbacbb9aa9a9a98899a9aaa9aa989989987887788bbbbbbaaaa9aa99898988988899987868777777667999966989976676996666999666677946679999669bbbabbb9aa9a9a9889999aaa9aa989989987787788bbbbbbaaaa9aa99898988988899987868777777667999966989976676996666999666677946679999669)))) else (if t<15 then (if t<12 then (if t<11 then 0xbbbcaccaaba9ab9b8a99a9aab9ab899a8998888778acbcbbc9aab9aa8999999998a89979896887777768999996c789976b69996696999669799946a9999969ccbbcbcbaabbaba9baaaaa9aabaa9898a897887877bacbcbba9aab9a98988979999a8987889888677777969999996889899699969969996996999899699969ccbbcbcaaabbaba9baaaaa9aabaa9898a897887877bacbcbba9aab9a98988979999a8987889888677777969999996889899699969969996996999899699969ccbbcbcaaabbaba9baaaaa9aab9a8898a797887867bacbcaba9aab9a98988979999a8987889887677767969996996889699699969969996996999699699969acbbcbb9aabbaba9baaaa99aabaa88989897887877bacbcbb99aab9a98988978999a8967889888677777969999976889876699966669996946999889699969cbbbbbaa9a9a999999889aa9aa8999889787887887bbabb9baa9aa899889878999988887777666677777669996966789476666936666993666777446699969ccbccccbaaabab9a8a9a9bbabbbbaa9a9998879888ccbccccbbabbba8a9999a9a8a9a9998998878778689c99c6c9a89b6b996996999699699b89b6a9c69969bcbcccbbbabbaaaaaaa9babaaa9a8a899897877788bcbbbacab9aa9a88979899a8999989888787777867999996989899689969969996996999899699969969bcbcccbbaaabaa9a8a999abaaa998a899887877788bcbbbaaab9aa9988979889a8999989888777777867999996989899679969966996996699899679969969bcbcbcbbaaabaa9a8a999aaaaa9989899887777788bbbbbaaaa9aa998897988998999988888777777767999996989898679969966996996699899679969969acbcccb9babbaa9aaaa9b9baaa9a7a899896877788acbbbac8b9aa9a88979897a8999989888787777867699996969899686969969696996969899696969969abbcccb9baabaa9aaaa9b9aaaa9a79899896877778acbbbac8a9aa9a88979897989999888887877777676999969688996869699696969969698996969699699cbcccb8babbaaaaaaa9b8baaa9a7a899896877788acbbbac8b9aa9a88979897a8999959888787777867699996949899683969969396996919899696969969acbcbcb9babaaa9aaaa9b9baaa9a7a899896877788acbbbac8b9aa9a88979897a89999888877877778676999969698996869699696969969698976969699699cbcacb8bab9aaaaaaa9b8baa99a7a898896877788acbbbac8b9a99a88979897a8989959886787777867699996949897683969669396966919894696969969bcbbcacbbab9ba999aaaaaa9aa9a98898897868788bbacbbbaa9aa9a8988989998998a88798887687767966996976689596669669966996986697699669969 else 0xcbbbabaa9a9aa99999889a99a9a988888987677887baabbbba99a9a99889898989988887787866677677669969966785976666696666969666776946699699bbacbbbaa9a9a98899a99aa9aa9a99899888877887bbbbbabaa9aa9a8989889888999978687787776677999669999766789966666996666979466779996699bbacbbbaa9a9a98899999aa9aa9a99899888877887bbbbbabaa9aa9a8989889888999978687787776677999669999766789966666996666979466779996699bbabbbbaa9a9a98899999aa9aa9a99899887877887bbbbbabaa9aa9a8989889888999978687787776677999669999766789966666996666979466779996699acbcbbcbabbab9aa999aa9aaa9aa89988988878687bbbbacb9aaa9aa89898898a9989988887986776877699669959766896966696699669969866976996699acbcbbcbabbab9aa999aa9aaa9aa89988988877687bbbbacb9aaa9aa89898898a9989988887986776877699669959766896966696699669969866976996699acbcbbcbabbab9aa999aa9aaa9aa89988888878677bbbbabb9aaa9aa89898898a9989988887986776877699669959766896966696699669969866976996699acbcbbcbabaab98a9999a9aaa9aa89988888878677bbbbabb9aaa9aa89898888a9989988887986776877699669959766896966696699669969866976996699acbcbbcaabbab9aa999aa9aaa9aa89988888878677bbbbabb9aaa9aa89898898a9989978887986776877699669959766896966696699669969866976996699acbcbbcaabaab98a9999a9aaa9aa89988888878677bbbbabb9aaa9aa89898888a9989978887986776877699669959766896966696699669969866976996699acbcbbcbabaab9a9999aa9aaa9aa89988888778677bbbbabb9aaa9aa8989889899989988887986776777699669959766896966696699669969866976996699acbcabbaabaab9a9999aa9aa99aa89988887778677bbbaabb9aa99aa8988788899989988877886776777699669959764876966396699669969865976996699acbcbbcbabbaa9aa999aa9aaa99a89988888878687bbbbaab9aaa99a89898898a9989988887786776877699669959766796966666699666969866776996699acbcbbcaa9aaa9aa999aa9aa99aa89988887778677bbbaabb9aa99aa8788888899989988877786776777699669959766896966696699669969766776996699bbacabba99a8a88899999aa9a99998898888777687bbbbaaaa99a9998879887888989878687777776677999669998764779666363966636677465749696699cccccbcbabbaaa9a99a8abbbbbaba9aaa9a8988879cccccbcbbbbbaba9aaa999a99a8a98899898687877c6c9c99b6c9a8996c996996c9969b6a9b8996c9c69) else (if t<13 then 0xbacbbbb99a9a8a899a998a9aa99a88998897778878bbbbaab99aa99a8898878889998886877777766777996699997667796666639966666974667479966999bacbbbba9a9a9a8999988a9aa9aa98998898778878bbbbabba9aa9aa9898898889998886877877666777966699996667899666669966669994667779666999ccccbccabbaaaba99a8a9bbbbabb9aaa9aa8888798ccccbccbbbbabb9aaa99aa99a8a9889989968787786c9c99c6c9a89b6c996996c996996a9b89b6c9c699ccccbcbabaaaaba99a8a8bbbbaba9a9a9a98888788ccccbcbbbbbaba9a9a999a99a8a8888889968687786c6c99c6c6a89a6c696996c696996a6a89a6c6c699bbcccccabababab8a9aa9aabbabb99a99998888788cbccbccaabbaab999999898a99999899889777768799996c989996b99999699999969999996a99999699cbcccbbbabbaabaaaa9babaaaaaaa8998988777887cbbbbcbb9aaaaa8999898a89999999888887778677999969999996889999699999969999996999999699cbbcbccaabbabb9baaaaa9aabaaa898a8998878777acbcbbb9aab9aa8988979999a89978898886777778699999968898996999699699969969998996999699cbbcbccaabbaba9baaaaa9aab9aa898a7988878677acbcabb9aab9aa8988979999a89978898886777677699969968896996999699699969969996996999699cbbbbcaaabaab99baaaaa9aaaaa989898988878777acbcbbb9aaa9a98988979999989878878866777778699999968898976999696699969669978946999699cbcccbbbabbaabaaaa9babaaa9aaa8998988777887cbbbacbb9aa9aa8979898a89999998887887778677999969998996889699699969969998996999699699cbcccbbaaabaaba8a9999baaa99aa8998888777887cbbbaabb9aa99a8979888a89999998887787778677999969998996789699669969966998996799699699cbcbcbbaaabaaba8a9999aaaa99a98998887777887bbbbaaba9aa99a8979888989999988887787777677999969998986789699669969966998996799699699cbcccbbbabbaaaaaaa9baaaaa9aa98998988777887bbbbacba9aa9aa8979888a89999988887877778677999969998996889699699969969998996979699699cbbcacbbab9bab99aaaa9a9aa9aa88988998687887bacbbbba9aa9aa988989898998a987988886877677669969966895976696696669969966976986699699cbbcacbbab9aab99aaaa9a9aa9aa88888998677887babbbbba9aa9aa988989898998a987987886877677669969966895976696696669969966976986699699cbbcacbaab9aab99aaaa9a9aa9aa88888998677877babbbbba9aa9aa9889898989989987987886777677669969966895976696696669969966976986699699 else (if t<14 then 0xcccbbccabaababaa9b8a9abbaabb9a999a97988889bdccbccabbaabb99a999a9a998a9889999968778776c99c996b98a996c999996c999996a99a996c99999cbbbbbaa9a9aa99a99889aa9aaa999889987887887bbabbbbaa9aaa99889898999988887787866677777669999966789976666996666999666777946699999cbbbbbaa9a9aa99a99889aa9aaa999889987887887bbabbbbaa9aaa99888898999988887787766677777669999966789976666996666999666777746699999cbbbbbaa9a8a999a99889aa99aa999889887887877bbaabbbaa99a999887888999888887777866677777669999966779976663966666699666747746699999cbbbbbaa9a8a999999889aa99aa999889887887877bbaabbbaa99a999887888999888887777866677777669999966779976663966666699666747746699999bccbcbbababaaba99a9a8abaabaa99999997878888bcbcccbabaabaa7999899999999889889987767777996999979689896969999996999989699999969999acbbbbb9a9a9aa99a99889aa9aaa89988997788788bbbabbb9aa9aaa8988989899998868778787667777966999976678996666699666699946677799669999acbbbbb9a9a9aa99a99889aa9aaa89988997788788bbbabbb9aa9aaa8988889899998868778777667777966999976678996666699666699946677779669999acbbbbb9a9a8a999a99889aa99aa89988987788787bbbaabb9aa99a98988788899988868777787667777966999976677996666396666669946674779669999acbbbbb9a9a8a999998889aa99aa89988987788787bbbaabb9aa99a98988788899988868777786667777666999966677996666396666669946674776669999bbccbcbbababaa8a99a9aaabaaba99999998787888bbcbcccaabaaba9899989899999988988997776777999699997968989696999999699998969999996999bcccbbcabbaabbaaa9baaaaa9aab899898a7778878bbbacbc9aa9aab9798988899999a88878897786777999699989968896996999699699989969996996999bcccbbcabbaaabaaa9baaaaa9aaa89989897778878bbbacbb9aa9aaa9798888899999a88878787786777999699989968896996999699699989969796996999bacbbbba9a9a9a899a998a9aa9aa98998898778878bbbbabba9aa9aa9898898889999886877877766777996699997667899666669966669994667779966999bacbbbba9a9a9a8999998a9aa9aa98998898778878bbbbabba9aa9aa9898898889999886877877766777996699997667899666669966669994667779966999bacbbbba9a9a9a899a998a9aa9aa98998898778878bbbbabba9aa9aa9898888889999876877877766777996699997667899666669966669974667779966999 else 0xcccccbcbabbaba9aa9b8abbbbbaba9aaa9a9998889ccdccbcbbbbbaba9baa999aa9a8a98899999687887f6c9cc9d6c9aa9c6c9999c6c9999d6a9ba9c6c9c99cccccbcbabbaba9aa9b8aabbbbab99aaa8a8998879bcdccbcabbbbab99baa999aa9a8a88899998687877c6c9c99a6c9a9996c999996c9999a6a9b99c6c9c99cccccbcbabbaab9a99a8abbbbbaba9aaa9a8998889cccccbdbbbbbaba9aaa9a9a99a8a98899998687877c6c9c99b6c9a9996c999996c9999b6a9b9996c9c99cbccbbbb9b9aa99a99a89aabaaaa99a89999887887bbcbbbbaabaaaa9899899999998987887988677877c699c99a699a9796969969699996a697798c699c99bcccbbcbabaaaa8a99a9babbaaab99a999a8899888bccbcccabbaaab99999a98a9999a89887788786877c9c6c99a9c6a9999c699999c6999a9a6779c9c6c99bccccbcabaabaa8a9999aaabbbab9999a9a8989988bbcccccaabbbab99a9a9a8a9999a8898879778687799c6c9999b6c999996c9999c6c9999a6a7999c6c99bbccccbbababaa8a9aa99aabaaba99999998887988bccbbccaabaaba99a99a98999a9997988888776877c996c99a996a9899969999996999a796a999996c99bbccccbbababaa8a9aa99aabaaba99999998887988bccbbccaabaaba99a99998999a9997988888776877c996c99a996a9899969999996999a796a999996c99bcccbbbbabaaa98a9999aabbaa9a99999888897887bccbcababbaa9a99999898a99999898877877768779996c999996a789996966999696999967779996c99bccccbcaabaaba8a9998aabbbbab99a9a9a7988888bccccbcabbbbab99a9a9a8a9998a8888899768687796c6c9986b6a996696999669699986a6a996696c99ccccbdcbbbbabbbbabaaaababaab8a8a8998878798bcbcbbcabab9aa899899a9a9a8a9888998968788786c9c99c6c9b99b6c9c9996c9c9996a9c99b6c9c999cbcbbccabbababa99aaaaaaaaaaa89899998778888bbbccbbaaaaaaa989899999999aa88979886878777699c999679a899669999969999996897999699c999cbccbccaabaaaaaa998a9aaabaaa898a9998878879bcbcbbbaaabaaa9998999999989988897886778777699c999689a99969999996999999699b799699c999ccccbcbbaabaaaa9999a8abbbaba999a9a99899888bcccccbabbbaba9a9a9a9a9999a8898879878687779c6c9999b6c999996c9999c6c9999a6a7999c6c999bccbcbcaaaaaab9999a8aabbabaa9999a997888889bccccbbabbabaa8999a999999a8a8887988868777796c999976a8999669999996c999986a799996c9999bcccbbc9aaaaaa9aa998a8abbaab799999a87888889bcccbc8abbaab799999889a998a6888879768778766c99c946b98a9369999936c999946a997966c9999))) else (if t<17 then (if t<16 then 0xccccccbbbabbaaa9a99a8bbbbbbaaa9aaa99899888dcccccbbbbbbbaaa9aaa9a9a99a8998899978687879c6c9c99b6c9a9996c999996c9999b6a9b9996c9c9cccccbcbabbaba99a9b8aaabbbaa99aaa999998889bbdccbbaabbbaa99aaa9799a9a8a88899989687787c6c99c9a6c99a996c999996c9999a6a99a9c6c99c9bccccbc9aabaaa99a998a8abbbaa799aa9999888889bcccbb8abbbaa7999a9789a998a6888878768778766c99c946b99a9369999936c999946a997966c99c9cbcccccabbbabbb8a9aa9babbbbba9aa9aa8899998cbdccdcbabbbbba9aa9baa8a9aa999998898879687cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6c9cbcccccabababbb8a9aa9babbabba9aa9aa8899998cbccbdcbabbabba99a9baa8a9aa999998898879687cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6c9cbcccccabababbb8a9aa9babbabba9aa9aa8899998cbccbdcbabbabba99a9b9a8a9aa999998898879687cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6c9cbccccc9bbbabbb8a9aa9aabbbbb99aa9aa8899998bbdccdcaabbbbb89aa9ba98a9aa989998898879687cc9f6c9aa9d6c9699c6c9999c6c97a9d6a9cc9c6c9cbcccccababaabb8a99a9babbbbb999a9aa8889988cbcccccbabbbbb99a99aaa8a99a9899888978796879c9f6c99a9d6a9999c699999c6999a9a6a99c9c6c9cbcccbbababaaab8a99a9babbaaaa99a9998889988cbccbccbabbaaa999999aa8a9999889887778786879c9c6c99a9c6a9999c699999c6999a9a6779c9c6c9cbcccccabababba8a9a99babbabba9aa9aa8899998cbccbccbabbabba99a9a8a8a9a9999998898778687c99c6c9a99c6c9999c6c9999c6c9b99c6a9c99c6c9bbbccccabababa98a9aa9aaabaab99999998888798cbccbbcaaabaab999a99a98999a9897988878776879c996c98a996a9999969999996999a796a999996c9bbbccccabababa98a9aa9aaabaab99999998888798cbccbbcaaabaab999a99998999a9897988878776879c996c98a996a9999969999996999a796a999996c9bbcccbb9babaaaa8a9999aabbaa989999987889788bbccbcaaabbaa9999999898a99998898877777768799996c989996a769996969999696799967799996c9cbcccccaaababba8a9a99babbbbba9aa9aa8798888cbcccccbabbbbba99a9aaa8a9a9998998898778687c99c6c9a89b6c996996c996996c9b89b6a9c6996c9cbcccccaaababba8a9a99babbbbba9aa9aa8798888cbcccccbabbbbaa99a9a8a8a9a9998898898778687c99c6c9a89b6c996996c996996c9b89b6a9c6996c9cbcccccaaababaa8a9a99babbbbba9aa9aa8798888cbcccccbabbbbba99a9aaa8a9a9998898888778687c99c6c9a89b6c996996c996996c9b89b6a9c6996c9 else 0xcbbcbccaabaaab9b8a9aabaabaab999a99a8888879ccbccbdbaabaab9999a99998a99a8999788778776899c996c98a996b999996c999996c99a976a999996cabbbbccaabaaab798a9aa9aaaaaa89999998888879acbccbb9aaaaaa9999a99798999a8897788778776899c996c78a996a6999969699996979a776a999996c9bbcccc8ababab9a8a9a98aabaab799a99a6888979acbcbbc8aabaab8999999798a99959988887777768699996c489996b399996c399996c199996a699996cccbccccbaaabab9a8a9a9bbabbbbaa9aa9a8879888ccbccccbbabbbbaa99a9a9a8a9a9998998878778689c99c6c9a89b6c996996c996996c9b89b6a9c6996cccbccccaaaabab9a8a9a9bbabbbbaa9aa9a8879888ccbccccbbabbbbaa99a9a9a8a9a9998998878778689c99c6c9a89b6c996996c996996c9b89b6a9c6996cccbccccaaaabab9a8a9a9bbabbbbaa9aa9a8879888ccbccccbbabbbb9a99a9a9a8a9a9998998878778689c99c6c9a89b6c996996c996996c9b89b6a9c6996cccbccccbaaabab9a8a9a9bbabbbbaa9aa9a8879888ccbccccababbbb8a99a9a9a8a9a9998898878778689c99c6c9a89b6c996996c996996c9b89b6a9c6996cccbccccaaaabab9a8a9a9bbabbbbaa9aa9a8879888ccbccccbbabbbbaa99a9a9a8a9a9898898878778689c99c6c9a89b6c996996c996996c9b89b6a9c6996cccbcbcc9aaabab9a8a8a9abababb9a9a99a8878888bcbcbccabababb8a9999a9a8a8a9888998868778686c99c6c6a89a6c696996c696996c6a89a6a6c6996cccbcbcc9aaaaab9a8a8a9ababaab9a9a99a8878888bcbcbbcababaab899899a9a8a8a9888978868778686c99c6c6a89a6b696996c696996c6a8976a6c6996cacbcbcc9aaabab9a8a8a99bababb8a9a99a6878888acbcbcc9bababb8a9999a7a8a8a9788898868778686c99c6c5a89a6c396996c396996c5a89a6a3c6996ccccccbcbabbabb9aa9b8abbbbbaba9aaa9a9998889ccdccbdbbbbbaba9baa9a9aa9a8a98899999687887f6c9cc9d6c9aa9c6c9999c6c9999d6a9ba9c6c9cc9cccccbcbabbaba9aa9b8abbbbbaba9aaa9a9998889ccdccbcbbbbbaba9baa999aa9a8a98899999687887f6c9cc9d6c9aa9c6c9999c6c9999d6a9ba9c6c9cc9cccccbcbabbabb9aa9b8abbbbbaba9a9a999898889ccdccbcbbbababa99aa999aa9a8a98899998687887c6c9cc9b6c9aa9c6c9999c6c9999c6a9ba9c6c9cc9cccccbcbabbaba9aa9b8aabbbbab99aaa9a9998889bcdccbcabbbbab99baa999aa9a8a88899999687887c6c9cc9a6c9aa996c999996c9999a6a9ba9c6c9cc9cccccbbaa9baaa9aa998abaabbaaa99a9999988888cbbccbcbaabaaa99899999a999898888977768788796c9cc996a9aa9966999996999999679a7796c9cc9) else (if t<18 then 0xbccbbbc9b9aa9ba99a899abaaaaa9a899998878879bcbbbbbabaaaaa8998999999989978879886778778699c99c699a97a69699696999969697798a699c99cccccccbababbaba99a9b8ababbba9a9aaa99999888bcbdccbababbba7a9aaa9a99a9a8898899979687789f6c99c9d6c99a9c6c9999c6c9999d6a99a9c6c99ccdddccdbcbbbbcbbbaabbabbabac8a99a8b7889989bccbdbdabbabaca8a9a999aaaa9b999898a78878689cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9c6ccdddccdbcbbbbb9baaaababbabac8a99a8b7889989bccbdbdabbabaca8a9a999aaaa9b999898a78878689cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9c6ccdcdcbdacbbbacbbbaaababbab9c8a99a7b7889969bccbdadabaab9ca8a9a999a9aa8b999898978878689cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9c6cccbccccbabbbab9b8a9aabbabbbbaa9aa9a8889999ccbdccdbbabbbbaa9aa9b9a8a9aa999998878879689cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6cccbccccbababab9b8a9aabbabbabaa9aa9a8889999ccbccbdbbabbabaa99a9b9a8a9aa999998878879689cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6cccbccccbababab9b8a9aabbabbabaa9aa9a8889999ccbccbdbbabbab9a99a9b9a8a9aa999998878879689cc9f6c9aa9d6c9999c6c9999c6c9ba9d6a9cc9c6ccdcdcbdabbbbababbaa9b9bbab9c8a99a7b7889969accbdad9baab9c88a9a999a9aa8b7998989778786899c9c6c79c9b6c69c9c6c69c9c6c79c9c6c99c9c6cbcbccccbababa98a8a99aabaabba9a99a998889988bcbbccbabaabba9999a988a8a9999998888778686899c6c6c99a6c6a9996c669996c6999a6a6799c6c6cccbdcccbbababa99aaaaaabaabab8a99a897888988bccbcbcabaabab9899999999aa9a897888978877689cc996c9ca996b9c999699c9996c9c7996a9cc996cbcbccccbaabaaa998a9aaababaab9a999998888798ccbcbbcababaab9a9a99a998a9aa897988878877689cc996c8aa996b9999969999996c9b7996a9cc996ccbbccccaababab9b8a9aabaabbab999a9998888978ccbccbcbaabbaba999a99998a99a9999988778776899c996c98a996b999996c999996c99a996a99c996cbcbdcccbbabbbaabaaabbabaaaab8a899897879788bcbbbbcab9aaab88999899a8a99a899888878878689c9996c8b9996c9c999699c9996c9c9996a9c9996ccbbccccaababab9b8a9aabaabbab999a99a8888979ccbccbdbaabbaba999a99998a99a8999988778776899c996c98a996b999996c999996c99a996a999996cbbbccccaababab9b8a9aa9aabbab899a99a8888979acbccbd9aabbab8999a99998a99a7999988778776899c996c78a996b699996c699996c79a996a999996c else (if t<19 then 0xccccbccabbababaa9b8a9abbbabb9aaa9aa9988899bdccbccabbbabb9baa99aaa9a8a9889999968788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9ccdcdddcbcbcbbbbbbbbaaacabbab8b8a99a8978899bdbccbdacabbab99a8a9a9b9aaaa8a9998968788786c9cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9cbdcdcdcacbcbbbbbbbbaa9cabbab7b8a99a6978899adbccbd9cabaab99a8a9a8b9a9aa899998968788786c9cc9c6c9cc9b6c9cc9c6c9cc9c6c9cc9c6c9cc9cccccbccabbabbbaa9b8a9bbbbabb9aaa9aa9988899cdccbdcbbbbabb9aa99aaaa9a8a9889999868788796c9cc9f6c9aa9d6c9999c6c9999c6a9aa9a6c9cc9cbccccccbbbabba8a9aa9babbbbbb9aa9aaa8999988bdccdccabbbbbb9aa9baa8a9aa9a99988998796878c9f6c9ca9d6c9a99c6c9999c6c99a9d6a9bc9c6c9cbccccccbababba8a9aa9babbabbb9aa9aaa8999988bccbdccabbabbb99a9baa8a9aa9a99988998796878c9f6c9ca9d6c9a99c6c9999c6c99a9d6a9bc9c6c9cbccccccbbbabba8a9aa9babbbbab9aa9a8a8999978bdccdbcabbbbab99a9baa8a9aa9a99988998796878c9f6c9ca9d6c9a99c6c9999c6c99a9d6a9bc9c6c9cbccccccbababba8a9aa9babbabbb9aa9aaa8999988bccbdccabbabbb99a9b9a8a9aa9a99988998796878c9f6c9ca9d6c9a99c6c9999c6c99a9d6a9bc9c6c9cbccccccbababba8a9aa9babbabbb9aa9aaa8999988bccbdccabbabbb99a9b9a8a9aa9a99988998796878c9f6c9ca9d6c9a99c6c9999c6c99a9d6a9b99c6c9cbccccccbababba8a9a99aabbabbb9aa9aaa8999988bccbcccabbabbb99a9a8a8a9a99a9998899778687899c6c9c99c6c9a99c6c9999c6c9999c6a9b99c6c9cbccccccbababba8a9a99aabbabbb9aa9aaa8999988bccbcccabbabbb99a9a8a8a9a99a9998889778687899c6c9c99c6c9a99c6c9999c6c9999c6a9b99c6c9cbbcccccbababaa8a9aa99aabaabb99a999a8889988bccbbccaabaabb99a9999899aa9997988988776878c996c9ca996a9a99969999996999a796a9ac996c9cbccccbcaabaaaa8a9a99aababbab999999a7978888bcbccccababbab9999a9a8a9a99a888888977868789996c9c8996c8a69969996996c998996a9b6996c9ccccbdccabbababa99aaaabbaabaa9a899998978899ccbccbbbbaabaa89a8a99a999aaa889798868787786c9c99c6c9a99a6c999996c999996a9799a6c9c99ccbccbccabbababaa9a8a9baabaaa998a9998978879ccbcbbbbaabaaa89a8999a99a89988999886778778699c99c689a99a69999996999999699b99a699c99ccbccbccabbabaaaa9a8a9baabaaa998a9998978878ccbcbbbbaabaaa89a8999a99a89988998886778778699c99c689a99a69999996999999699b99a699c99c else 0xccccccbbbabbaba9aa9b8bbbbbbaaa9aaa99999888dccdccbbbbbbbaaa9baa9a9aa9a8998899979687889f6c9cc9d6c9aa9c6c9999c6c9999d6a9ba9c6c9ccccccccbababbaba9aa9b8bbbbbbaaa9aaa99999888cccdccbbbbbbba9a9baa9a9aa9a8998899979687889f6c9cc9d6c9aa9c6c9999c6c9999d6a9ba9c6c9ccbcccccbababbaba9aa9b8ababbba9a9aaa98999888ccbdccbababbba9a9a9a999aa9a8798899979687889f6c9cc9d6c9aa9c6c9999c6c9997d6a9ba9c6c9ccbcccccbaaa9baaa9aa998abaabba9a99a998998888ccbbccbabaabaa999899999a999878888977768788996c9cc996a9aa9966999996999979679a7996c9ccccccbccabbabbbaa9b8a9bbbbabb9aaa9aa9988899cdccbdcbbbbabb9baa9aaaa9a8a9889999968788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9cccccbccabbababaa9b8a9bbbbabb9aaa9aa9988899cdccbccbbbbabb9baa99aaa9a8a9889999968788796c9cc9f6c9aa9d6c9999c6c9999c6a9ba9d6c9cc9c))))) : Nat) >>> (504*(i%16))) % (2^504)
def src (i : Nat) :=
 let z := tight i
 let z := (z ||| (z <<< 256)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
 let z := (z ||| (z <<< 128)) &&& 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
 let z := (z ||| (z <<< 64)) &&& 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
 let z := (z ||| (z <<< 32)) &&& 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
 let z := (z ||| (z <<< 16)) &&& 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
 let z := (z ||| (z <<< 8)) &&& 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
 let z := (z ||| (z <<< 4)) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
 z
def coef : Nat := 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303030303030303030303030303030303030303030303
def flags : Nat := 0x808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080
def compNext (a : Nat) := let z := src a; flags - (((z >>> 8) &&& 0xffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff) ||| ((z <<< 48) &&& 0xff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000))
end PhaseProfiles
end
section
namespace WagonLanes
def digit (x j : ℕ) : ℕ := (x >>> (8*j)) % 256
@[simp] theorem digit_zero (x : ℕ) : digit x 0 = x%256 := by simp [digit]
theorem digit_succ (x j : ℕ) : digit x (j+1) = digit (x/256) j := by
  unfold digit; simp only [Nat.shiftRight_eq_div_pow, Nat.mul_add,Nat.mul_one,pow_add]
  rw [Nat.div_div_eq_div_mul]; congr 2; ring
private theorem decomp (a c b g : ℕ) : a+c*g+b =
  (a/256 + (c/256)*g + b/256)*256 + (a%256+(c%256)*g+b%256) := by
  calc
    _ = (a%256+256*(a/256)) + (c%256+256*(c/256))*g + (b%256+256*(b/256)) := by
      simp [Nat.mod_add_div]
    _ = _ := by ring
theorem digit_add_mul (a c b g j : ℕ)
    (small : ∀ i≤j, digit a i + digit c i*g + digit b i < 256) :
    digit (a+c*g+b) j = digit a j + digit c j*g + digit b j := by
  induction j generalizing a c b with
  | zero =>
    have h := small 0 (by omega); simp only [digit_zero] at *
    rw [decomp a c b g]; omega
  | succ j ih =>
    have h := small 0 (by omega); simp only [digit_zero] at h
    have div : (a+c*g+b)/256 = a/256+(c/256)*g+b/256 := by
      rw [decomp a c b g]; omega
    simp only [digit_succ, div]; apply ih
    intro i hi; simpa only [←digit_succ] using small (i+1) (by omega)
theorem flag_iff (x j : ℕ) : x.testBit (8*j+7) = true ↔ 128 ≤ digit x j := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    pow_add,show 2^7=128 by decide]
  rw [←Nat.div_div_eq_div_mul]; omega
theorem lanes_sound {S C K G M j : ℕ} (gate : (S+C*G+K) &&& M = M)
    (flag : M.testBit (8*j+7)=true)
    (small : ∀ i≤j, digit S i + digit C i*G + digit K i < 256)
    (dest : ℕ) (comp : digit K j + dest = 128) : dest ≤ digit S j + digit C j*G := by
  have he := congrArg (fun x : ℕ => x.testBit (8*j+7)) gate
  simp only [Nat.testBit_and,flag,Bool.and_true] at he
  have h := (flag_iff _ _).mp he
  rw [digit_add_mul _ _ _ _ _ small] at h; omega
end WagonLanes
end
section
namespace WagonProfiles
open PhaseProfiles WagonLanes
def next (i : ℕ) := 7*(i/7)+(i+1)%7
def sc (i : ℕ) := if i<42 then 3 else 1
def v (a i : ℕ) : ℤ := (digit (src a) i : ℤ)-6
def atDigit (a i : ℕ) : Bool := decide (
  digit (src a) i ≤ 15 ∧ digit (compNext a) i ≤ 128 ∧
  digit (compNext a) i + digit (src a) (next i) = 128 ∧ digit coef i = sc i ∧
  flags.testBit (8*i+7) = true)
def rect (f : ℕ → ℕ → Bool) (lo n w : ℕ) :=
  (List.range n).all fun j => (List.range w).all (f (lo+j))
theorem of_rect {f : ℕ → ℕ → Bool} {lo n w a i : ℕ}
  (e : rect f lo n w = true) (ha : lo≤a) (hb : a<lo+n) (hi : i<w) : f a i = true := by
  simp only [rect,List.all_eq_true,List.mem_range] at e
  have h := e (a-lo) (by omega) i hi
  simpa [show lo+(a-lo)=a by omega] using h
def pairOK (g : ℕ → ℕ → ℕ) (a b : ℕ) := decide ((src a + coef * g a b + compNext b) &&& flags = flags)
theorem profile_step (g : ℕ → ℕ → ℕ) (a b j : ℕ) (hj : j<126) (bound : g a b ≤ 31)
    (da : ∀ i<126, atDigit a i=true) (db : ∀ i<126, atDigit b i=true)
    (pair : pairOK g a b=true) : v b (next j) ≤ v a j + (sc j:ℤ)*g a b := by
  simp only [atDigit,decide_eq_true_eq] at da db
  have he := lanes_sound (of_decide_eq_true pair) (da j hj).2.2.2.2 (j:=j) (dest:=digit (src b) (next j))
  have sm (i : ℕ) (hi : i≤j) : digit (src a) i + digit coef i*g a b + digit (compNext b) i < 256 := by
    have hh : i<126 := by omega
    have h1 := (da i hh).1; have h2 := (db i hh).2.1
    rw [(da i hh).2.2.2.1]; unfold sc; split <;> omega
  have zz := he sm (db j hj).2.2.1
  rw [(da j hj).2.2.2.1] at zz
  have zz' : (digit (src b) (next j) : ℤ) ≤ (digit (src a) j : ℤ) + (sc j:ℤ)*g a b := by exact_mod_cast zz
  unfold v; omega
end WagonProfiles
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
section
namespace WagonProfiles
open PhaseProfiles WagonLanes
private def lowM : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def fwdM : Nat := 0xffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff00ffffffffffff
private def bwdM : Nat := 0xff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000ff000000000000
private def rot (x : ℕ) := (x >>> 8 &&& fwdM) ||| (x <<< 48 &&& bwdM)
private abbrev shape (i : ℕ) := digit lowM i = 15 ∧ digit flags i = 128 ∧ digit coef i = sc i ∧
 flags.testBit (8*i+7) = true ∧ next i < 126 ∧
 ((next i = i+1 ∧ digit fwdM i = 255 ∧ digit bwdM i = 0) ∨
  (i = next i+6 ∧ digit fwdM i = 0 ∧ digit bwdM i = 255))
private theorem shapeOK {i : ℕ} (hi : i<126) : shape i := by
 have e : (List.range 126).all (fun j => decide (shape j)) = true := by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp e i (List.mem_range.mpr hi))
private theorem wordsOK {a : ℕ} (ha : a < 310) :
 src a &&& lowM = src a ∧ rot (src a) + compNext a = flags := by
 have e : (List.range 310).all (fun j => decide (src j &&& lowM = src j ∧ rot (src j) + compNext j = flags)) = true := by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp e a (List.mem_range.mpr ha))
private theorem digAnd (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
 unfold digit; rw [Nat.shiftRight_and_distrib]; exact Nat.and_mod_two_pow (n:=8)
private theorem digOr (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
 unfold digit; rw [Nat.shiftRight_or_distrib]; exact Nat.or_mod_two_pow (n:=8)
private theorem fullByte (x i : ℕ) : digit x i &&& 255 = digit x i :=
 Nat.and_two_pow_sub_one_of_lt_two_pow (n:=8) (Nat.mod_lt _ (by decide : 0<256))
private theorem rotDig (x i : ℕ) (hi : i<126) : digit (rot x) i = digit x (next i) := by
 rcases (shapeOK hi).2.2.2.2.2 with ⟨e,f,b⟩ | ⟨e,f,b⟩
 · rw [rot,digOr,digAnd,digAnd,f,b,fullByte,Nat.and_zero,Nat.or_zero,e]
   unfold digit; rw [← Nat.shiftRight_add,show 8+8*i = 8*(i+1) by omega]
 · rw [rot,digOr,digAnd,digAnd,f,b,Nat.and_zero,fullByte,Nat.zero_or]
   unfold digit; rw [show 8*i = 48+8*next i by omega,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
private theorem byteSum (i x y z : ℕ) (e : x+y=z)
 (hx : ∀ j ≤ i, digit x j ≤ 15) (hz : ∀ j ≤ i, digit z j = 128) : digit x i + digit y i = 128 := by
 induction i generalizing x y z with
 | zero =>
   have u := hx 0 (by omega); have v := hz 0 (by omega)
   simp only [digit_zero] at *; omega
 | succ i ih =>
   rw [digit_succ,digit_succ]; apply ih (z:=z/256)
   · have u := hx 0 (Nat.zero_le _); have v := hz 0 (Nat.zero_le _); simp only [digit_zero] at u v; omega
   · intro j hj; rw [← digit_succ]; exact hx _ (by omega)
   · intro j hj; rw [← digit_succ]; exact hz _ (by omega)
private theorem srcBound {a i : ℕ} (ha : a<310) (hi : i<126) : digit (src a) i ≤ 15 := by
 have e := congrArg (fun t => digit t i) (wordsOK ha).1
 change digit (src a &&& lowM) i = digit (src a) i at e
 rw [digAnd, (shapeOK hi).1] at e; rw [← e]; exact Nat.and_le_right
private theorem classWord {a i : ℕ} (ha : a<310) (hi : i<126) :
 digit (compNext a) i + digit (src a) (next i) = 128 := by
 have h := byteSum i _ _ _ (wordsOK ha).2 (fun j hj => by
    rw [rotDig _ _ (by omega)]; exact srcBound ha (shapeOK (lt_of_le_of_lt hj hi)).2.2.2.2.1)
    (fun j hj => (shapeOK (lt_of_le_of_lt hj hi)).2.1)
 rwa [rotDig _ _ hi,Nat.add_comm] at h
theorem class_digits {a i : ℕ} (ha : a < 310) (hi : i < 126) : atDigit a i = true := by
 have h := classWord ha hi; have s := shapeOK hi
 exact decide_eq_true ⟨srcBound ha hi, by omega, h, s.2.2.1, s.2.2.2.1⟩
end WagonProfiles
end
section
namespace A251Phase
open WagonProfiles WagonLanes
def Adeq (a b q : ℕ) : Prop := ∀ i<126, v b (next i) ≤ v a i + (sc i : ℤ)*q
private theorem exq (a b : ℕ) : ∃ q, Adeq a b q := by
  refine ⟨256,?_⟩; intro i _
  have ha := Nat.mod_lt (PhaseProfiles.src a >>> (8*i)) (show 0<256 by decide)
  have hb := Nat.mod_lt (PhaseProfiles.src b >>> (8*next i)) (show 0<256 by decide)
  unfold v digit sc; split <;> push_cast <;> omega
noncomputable def g (a b : ℕ) : ℕ := by classical exact Nat.find (exq a b)
theorem adequate (a b : ℕ) : Adeq a b (g a b) := by classical exact Nat.find_spec (exq a b)
theorem gle {a b q : ℕ} (h : Adeq a b q) : g a b ≤ q := by classical exact Nat.find_min' (exq a b) h
end A251Phase
end
section
namespace WagonProfiles
theorem all_profile_steps {a b i : ℕ} (_ha : a<310) (_hb : b<310) (hi : i<126) :
    v b (next i) ≤ v a i + (sc i:ℤ)*A251Phase.g a b := A251Phase.adequate _ _ i hi
end WagonProfiles
end
section
namespace WagonMiddle
open WagonGeom WagonMask WagonStrip WagonProfiles
def idx (r j : ℕ) := 7*r + j%7
theorem idx_next (r j : ℕ) : next (idx r j) = idx r (j+1) := by unfold next idx; omega
theorem idx_sc {r : ℕ} (j : ℕ) : sc (idx r j) = (if r<6 then 3 else 1) := by
  unfold sc idx; split_ifs <;> omega
def phi (lab : ℕ × ℕ → ℕ) (d : ℕ × ℕ → ℤ) (r j : ℕ) (s : ℕ × ℕ) : ℤ :=
  v (lab s) (idx r j) + (if r<6 then 3 else 1)*d s
theorem all_middle {n : ℕ} {D : Finset Pt} (hd : Dominates n D)
    (lab : ℕ × ℕ → ℕ) (d : ℕ × ℕ → ℤ)
    (lookup : ∀ j, j+8≤n → let s := st D j; let t := st D (j+1)
      lab s<310 ∧ lab t<310 ∧ (A251Phase.g (lab s) (lab t) : ℤ) ≤ Q 8 s.1 + d s - d t)
    {r : ℕ} (hr : r<18) (price : ℤ) (k : ℕ) (hk : k+14≤n)
    (seed : phi lab d r 6 (st D 6) ≤ (if r<6 then 3 else 1)*prefixCost n D 6 + price) :
    phi lab d r (6+k) (st D (6+k)) ≤ (if r<6 then 3 else 1)*prefixCost n D (6+k) + price := by
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    have ii := ih (by omega)
    let j := 6+k
    have hn : j+8<n := by dsimp [j]; omega
    have le := lookup j (le_of_lt hn)
    have he := all_profile_steps le.1 le.2.1 (i:=idx r j) (by unfold idx; omega)
    rw [idx_next,idx_sc] at he
    have ad := prefix_add hd.1 hn
    change phi lab d r (j+1) (st D (j+1)) ≤ _
    change phi lab d r j (st D j) ≤ _ at ii
    unfold phi at *; dsimp only at le
    have el := le.2.2
    change _ ≤ (if r<6 then 3 else 1)*prefixCost n D (j+1) + price
    change _ ≤ (if r<6 then 3 else 1)*prefixCost n D j + price at ii
    rw [ad]; by_cases h : r<6 <;> simp only [h,if_true,if_false,Nat.cast_ofNat,Nat.cast_one] at * <;> linarith
end WagonMiddle
end
section
namespace A251Phase
def ts (b : Nat) : List Nat := WagonTail.demands (WagonTail.trow8 b)
def codeR (i : Nat) : Nat :=
 let t := i/292
 (((if t<1 then 0xddb766bcfa33e6cfa3569cfa33e6cb931e2c17f061c17ef5db772ddab362bd66cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dba6cddb356cddcb86cddb3568cd9315eb97b05eb96ac54ad529509d3256cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dbaa54e951a54ead4a54e951a13e74d972a5cc972a4c88d1e345890e1416cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dba6cddb356cddcb86cddb3568cd9315eb97b05eb96ac54ad529509d3253e78fa03e78e9c3e78fa0488d1213e78fa03e78e9c346cd19305cb1522488902248a1322488901e3868c142450b14244070a182840608080 else 0x6cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dba6cddb356cddcb86cddb3568cd9315eb97b05eb96ac54ad529509d3256cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dbaa54e951a54ead4a54e951a13e74d972a5cc972a4c88d1e345890e1416cddb356cddcb86cddb3568cd9316cddb356cddcb87f01fbe7af1dba6cddb356cddcb86cddb3568cd9315eb97b05eb96ac54ad529509d325ebd3af6ebd39f2ebd3af6f5e7c77ebd3af6ebd39f2e1c786f) : Nat) >>> (7*(i%292))) % 2^7
def codeIT (i : Nat) : Nat :=
 let t := i/256
 (((if t<2 then (if t<1 then 0x50505800505057f0505057e0505057d0505057c0505057b0505057a050505790505057805050577050505760505057505050574050505730505057205050571050505700505056f0505056e0505056d0505056c0505056b056a053c0569056805670535056605650564054105630562056105450560055f055e054a055d055c055b055a0559055805570556055505540553055205510550054f054e054d054c4b22054a491f4847462905454426434240290541402d3f3e3b3d053c3b3a393837360535343332313029052f2e2d2c2b2a2905282726252423220521201f1e1d1c1b051a19181716151405131211100f0e0d050c0b0a09080706050403020100 else 0x5050505050505a505050505050505a405050505050505a305050505050505a205050505050505a105050505050505a0050505050505059f050505050505059e050505050505059d050505050505059c050505050505059b050505050505059a0505050505050599050505050505059805050505050505970505050505050596050505050505059505050505050505940505050505050593050505050505059205050505050505910505050505050590050505050505058f050505050505058e050505050505058d050505050505058c050505050505058b0505058a050505890505058805050587050505860505058505050584050505830505058205050581) else (if t<3 then 0x505050540293f41050505053b3d393c05050505373632350505050530292ccd050505052a2925cc0505050523221ecb050505051c1b17ca05050505151410c9050505050e0d09c805050505070601c705050505050505c605050505050505c505050505050505c405050505050505c305050505050505c205050505050505c105050505050505c005050505050505bf05050505050505be050505050505bdbc050505050505bbba050505050505b929050505050505b8b7050505050505b6b5050505050505b4b3050505050505b2b1050505050505b0af050505050505aead050505050505acab050505050505aaa9050505050505a8a705050505050505a6 else 0x50505050505058a05050505050505880505050505050586050505050505058405050505050505820505050505050580050505050505057e050505050505057c050505050505057a05050505050505780505050505050576050505050505057405050505050505720505050505050570050505050505056e050505050505056c05050505056a056805050505056705d3050505050564056205050505056105d205050505055e05d105050505055b05d0050505050557055405050505055305cf05050505054f05ce050505054b22484a0505050546294345)) : Nat) >>> (8*(i%256))) % 2^8
def codeIB (i : Nat) : Nat :=
 let t := i/28
 (((if t<4 then (if t<2 then (if t<1 then 0x28140a05029940a40029900a3d0298c0a62029840a37028140a60028140a05028d00a31028c00a2e028140a5f029780a29029740a5c0296c0a5a028140a59028140a05029600a57029580a55029500a53029480a37028140a51028140a05029400a4f029380a4d028140a4c0292c0a4a029240a48239180a45028148843028140a05211044c401f8f80a3d1e0ec74391c0bc0a37028146c35028140a051a0cc6431180bc0a2e028145a2c158a80a291409c4c251208c0a22028144220028140a050f878021d028140a05028140a050e06c0a1a0c8602e160a8500a13028142411028140a050803c1c0d0602c0a0a028141208038180a04018080200 else 0x28140a05028140a89028140a05028140a88028140a05028140a87028140a05028140a86028140a05028140a85028140a05028140a84028140a05028140a83028140a82028140a59028140a81028140a53028140a80028140a51028140a05028140a7f028140a7e028140a4c028140a7d028140a7c028140a7b028140a66028140a05028140a7a028140a79028140a62028140a78028140a60028140a05028140a77028140a76028140a5f028140a75028140a74028140a73028140a72028140a05028140a71028140a70028140a6f028140a6e028140a6d028140a05028140a6c028140a6b028140a6a028140a69028140a680299c0a45028140a66) else (if t<3 then 0x28140a050281552a8028140a05028151aa7028140a05028154ca5028140a050281548a3028140a050281544a1028140a0502815409f028140a05028153c9d028140a0502815389b028140a05028140a9a028140a05028140a99028140a05028140a98028140a05028140a97028140a05028140a96028140a05028140a95028140a05028140a94028140a05028140a93028140a05028140a76028140a05028140a92028140a05028140a91028140a05028140a90028140a05028140a7e028140a05028140a8f028140a05028140a8e028140a05028140a8d028140a05028140a8c028140a05028140a34028140a05028140a8b028140a05028140a8a else 0x28140a0502b3c0ace028140a0566b3196ca028140a0564b2116c7028140a056331588c3028140a056130580bf028140a05028140abe028140a05028140abd028140a05028140abc028140a05028140abb028140a05028140aba028140a05028140ab9028140a05028140ab8028140a05028140ab7028140a05028140ab6028140a05028140ab5028140a05028140ab4028140a05028140ab3028140a05028140ab2028140a05028140ab1028140a05028140ab0028140a05028140aaf028140a05028140aae028140a05028140aad028140a05028140aa4028140a05028140aa8028140a05028140aac028140a05028140aab028140a05028140aaa)) else (if t<6 then (if t<5 then 0x7abd00af3793c5e0ef028140a05028140aee028140a05028140aed028140a05028140aec028140a05028140acf028140a0502815d6ea028140a0502815d2e8028140a0502815cee6028140a0502815cae4028140a05028140ae3028140a05028140ae2028140a05028140ae1028140a05028140ae0028140a05028140adf028140a05028140ade028140a05028140add028140a05028140adc028140a05028140adb028140a05028140ada028140a05028140ad9028140a05028140ad8028140a05028140ad7028140a05028140ad6028140a05028140ad5028140a05028140ad4028140a0502b4c0ad2028140a0502b440a8b028140a0502b3c0ad0 else 0xe06c0a1a793c42f22028140a05028140b21028140a05028140b20028140a05028140b1f028140a0502c780af7028140a0502c440b1d028140a058e3edef1b028140a058d465e118028140a05028140b17028140a05028140b16028140a05028140b15028140a05028140b14028140a05028140b13028140a05028140b12028140a05028140b11028140a0502816210f028140a05028161d0d028140a05028140b0c028140a05028140b0b028140a05028140b0a028140a05028140b09028140a05028140b08028140b07028140b06028140b05028140b04028140b03028140b0202c040afa02be40af702c000aff02bf80afd7e3ec0afa7cbe1eef6) else (if t<7 then 0x28140a05028140b44028140a05028140b43028140a05028140b42028140a05028140b41028140a0502816813f028140a05028167d3d028140a05028140b3c028140a05028140b3b028140a05028140b3a028140a05028140b39028140a05028140b38028140a05028140b37028140a05028140af9028140a05028140b36028140a05028140b35028140b34028140a59028140a81028140a7a028140b33028140a66028140a79028140b32028140b31028140a72028140a70028140b3002cbc0b2a028140a66029900a3d02be40b2e02cb40b2a028140a59029580a5502bf80b2c959180b2a0281652431f8f80a3d7cbe0752893c980b25028164923 else 0x28140a05028140b51028140a05028140b50028140a05028140b4f028140a05028140b4e028140a0502815494d028140a0502815394c028140a81028140a7c028140a79028140b4b028140a70028140b4a029900a3d029740a62029580a55029240a531f8f80a3d1409c75490e06c0a1a018082f48028140a05028140b47028140a05028140b46028140a05028140b45))) : Nat) >>> (72*(i%28))) % 2^72
def codeB (i : Nat) : Nat :=
 let t := i/36
 (((if t<5 then (if t<2 then (if t<1 then 0x4c11a85494d67673a5a09513586f00014fc61e5ef160a5ec549496740001a190000000589dc365999c048b9de425079ada000165b00000006459ebc5b5dc2e8095cc8714a07400024190000000809e6366a51eb30001b34819a6047b9e6035a55a9b000148b00000005bb5e84495567a73a5a3f604dc6e00018fc71e62f170622c449496750001ade000000058b5cc67b4e46800020f959e1cf08bade434a798150001913000000054a1c495c11c658ba1e8c5b51e8d0001d1f806e5006c9a24a6079eda0001a5b0000000745a2bc000000000000006b5e02e90960c86149c7400020190000000709e2367a522b30001f34719a2048b9e442 else 0xb1000000000000c8c0000000000104000000000000eaa0000000000124500000000000cdd000000000011350000000000160000000000000d1e0000000000148a000000000012e5000000000016dd00000000001b350000000000147b00000000001a4400000000000f0d00000000001048000000000012820000000000164500000000000cde000000000014e20000000000188f0000000000163300000000000b190000000000108c000000000014a80000000000108e000000000018c90000000000111e0000000000188a000000000016e5000000000012dd000000000017350000000000187b00000000001c004a71805000148b) else (if t<3 then 0x3994e6500000005ac9862000000052f54bd0000000408973500000000000aaf00000000000a3400000000000c570000000000085b000000000016570000000000120800000000000c3100000000000e3400000000000f2200000000000c5b000000000012570000000000160800000000000cef0000000000104700000000000ec20000000000121600000000001646000000000010be000000000016d600000000001c160000000000142100000000000d03000000000012c20000000000121700000000001677000000000011230000000000163c00000000001512000000000014be00000000001ad60000000000181600000000001821 else (if t<4 then 0x100a00000000000c5800000000000931000000000008db00000000000a9100000000000d31393926743450d049454bb589d13542ed0bb48a12cd393d26943450d2494967058b553543516e1549148152ed4bb58a16cc00000000000b1700000000000f1500000000000cee00000000000e2200000000000b1d0000000000131500000000001022000000000006a300000000000a220000000000085a00000000000aa100000000000cbf000000000006a800000000000c5a0000000000102000000003380e5d00000003b090f200000002889135000000042f50bd0000000508986c0000000340523800000004b094f2000000038892fa else 0x6a700000001b2c6fb000000022b8af6000000022e4e5e00000000000459000000000008590000000000085600000000000f1400000000000cec00000000000b1a0000000000052c00000000000a2d0000000000120d000000000008dc00000000000e2a0000000000070c00000000000f2132e90c600010ca42c54be28b50c642ed699000161a5b5dc2e48a1837394126a0001486495167138ad4c63a612a000012a04b6586150058c7000000022b8cfd000000032d4ef5000000022b8cfe00000003890e650000000402d2f50000000000067f000000000008300000000000068700000000000c3000000000000cb4000000000008ae))) else (if t<7 then (if t<6 then 0xa8000000000004a200000001ba886500000001cacc6300000000000423000000000008e40000000000069300000000000cd90000000000072b0000000000103a0000000000051800000000000a8a00000000000a8e0000000000092e0000000000090e00000000000a8c00000000000d2d32792110000e4c00000003c9d649435181000014f8336526054952c9424929f0000e4c0000000439980c43518910001891436165f54a96c90000000000033300000000000732000000000007092870cbb28b4c7238490bb38ad03d3a6127d5004f300000000000060e000000000008ab000000000008b9000000000000c1000000000004c0 else 0x68c00000000000c3b000000000008de000000000010e200000000000691000000000010d5327520500010890000000341148c341127363a548c394927500016de000000048b58c63351491000149149e18f044a984b0000000000010a000000000005060000000000051a0000000000010b000000000008e30000000000050700000000000a88225cca00000ca0336526028b10c331f109a0000e4c436165f380943500000000ae46f700000001ae0af3000000000000800000000000047e000000000002b7000000000006b600000000000108000000000005052258c7d28b092f3018cbb3808cdf0000000000051c00000000000729) else (if t<8 then 0xcac8630000000000029300000000000c3a0000000000050e0000000000092d3248e9f0000a4c0000000339940c336125f44a92c90000000000010520188bb28088df000000000002b60000000000007e00000000ae06f3000000000001060000000000032b000000000001070000000000068821f0c9a0000a4c336125f2809035000000012b485c000000000000a4000000000004ac000000000004832850d023338ccf0000000000051b00000000000a1f000000000000a5000000000006900000000203c8640000000287ce6d0000000000050f000000000008b000000000000c3c00000000000e1700000000000cd400000000000511 else (if t<9 then 0x12b86f600000000000456000000000008ec000000000004dc00000000000a2a2940e6a0001086395127128ad0c6000000012b88fe00000002888ef4000000000002870000000000082f000000000004ae000000000004db293ce693344cd239490bb48a1135000000000008ee000000000006a1000000000008bf00000002404e3800000002888efa0000000000083100000000001207000000000009030000000000126b00000000000b0d00000000000c4800000000000e82000000000012334a5569b000108b00000004bb5a84395527a63a563f504d86e00014fc61e5ef16061ec449e18f07b9da4300000000000329000000000000a2 else 0x3a610bb4898f30000000000006a6000000022e4e39000000000006a900000000000f204b6586148998320000000000101d000000040896ff00000000001a3e719a2047b9e441000000000003322848cbb28acc3d000000000004ab000000000000c0)))) : Nat) >>> (56*(i%36))) % 2^56
def code (b t : Nat) : Nat := if t≥256 then 0 else
 let j := codeR (b%512)*64+t/4
 (codeB (((codeIB (codeIT (j/8)) >>> (9*(j%8))) % 2^9)) >>> (14*(t%4))) % 16384
def label (b t : Nat) := code b t % 512
def d (b t : Nat) : Int := (code b t / 512 : Nat) - (5 : Int)
end A251Phase
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
namespace A251Phase
def openBits (b : Nat) := 255 ^^^ (255 &&& (b ||| (b <<< 1) ||| (b >>> 1)))
def need (a b : Nat) := openBits b &&& (255 ^^^ (255 &&& (a ||| (a >>> 1))))
def cover (c : Nat) := c ||| (c <<< 1)
def pop8 (n : Nat) := ((n >>> 0) % 2) + ((n >>> 1) % 2) + ((n >>> 2) % 2) + ((n >>> 3) % 2) + ((n >>> 4) % 2) + ((n >>> 5) % 2) + ((n >>> 6) % 2) + ((n >>> 7) % 2)
def Q8 (b : Nat) : Int := 3*(pop8 b : Int) + 2*(pop8 (b <<< 1) : Int) + 2*(pop8 (b >>> 1) : Int) + 2*(b%2 : Nat) - 9
open WagonProfiles
private def offsetLo (i : Nat) := ((0x800040004000000000000011545501550004015555555544050008955555a5555555555958000100000055599015000055555555556095955555515555564556555696a : Nat) >>> (2*i)) % 4
private def offsetHi (i : Nat) := ((0x3ffbffffffffb6df6dffffffbedfffb6db6db7ffeff7ffedb6db6ffedb6dbedb6fb6db6db6db6db6db6db6db6db5db6db6db6db6db6db6db6db6db6db6db5db6db6db6b76bb6dffdfffb7db6df6df6db6d76db6db6db6db6db6db6db6db6d6edb6db6d76daedb6db6db6daddb6db6baedb6db6db6 : Nat) >>> (3*i)) % 8
private def unrank (i : Nat) := ((0x4030080010060210e05024110824098040100200803c14220d03410c00de0d060f03607028106813006019f0e86c32188b85426118863c1a0b048220e050038178386c25060f0560a1908410883815c8e270b1948a250a22c8623091848221087028110843814090278798a1ce251228e452250e854258698218903c1a0b03c1a0bfc7a3c5e1ec71b71a8d1687238ec561f0b78b458ac358a34861f0d85be1d0e270b618cb8542894291472290e853c1a0c4612c1187834188b04619f27334992c7e371789b2532632491c7a351672331489247a3516893213064260f87436170a84ff9f4f8fb3c7dcea74779b4d8eb3479cca5f2e971b658eb954a8cf269329649a3f1d8dc662f1589bf1e8f17638db8d468af168b15628d38943e1d0e26c31970a8511f0e86c2e157cbcdd2e772b8fc5d969b3d9acb64ee566a953a9547a2bc9ccd2673298ec5592993c9a4b24ce466291389447228fc7a3b1c8dc6a33178b4562913897fdfafb7bbd5deed75b93bedd6db5daaccdfaf576b75aabd5aab5267d3a9b4ba54fe7d3d9dcea6f369acc95f2e96cae55264fc7a3b1b8d45e2d15893fffefeff3f7fafcfdfedf5fa7cfe5eff77b7d9ebf57a7cfe6f2f7fbdddee76fb5d9ebf5babd4e9f4b9fcee6f2f95bfdf6f779bbdd6e76fb6daed367b2d7ebb5bacd5eab53a7d36973f9ecee73379acce5f2d95ca64f257fbf5f6f97bbd5e6ef76badd2e772b7dbadb6cb5daad367b3596bf5eaed72b75aacd5ead55aa54ea54fa7536974a9fcfa7b3c9dcea73379b4d66933994be5d2d964ae552993c9a4b : Nat) >>> (9*i)) % 512
private def rank (i : Nat) := ((0x46305173545301138b442fd0f34433da67d842af9093241af5058a40bd5015798e2711e43faf0fd303eaecf9873dae8f52f3cbd25dd73c3ccef563b3c973b878e19e1b7d0edb8bf73aae0e92d39adce58538ad8e12c37bbe57d6372d4db2a362d0d784353b8d35594e0f05e3343b4cf28333b167a032bacc9277555303d5a9e02a5b5a8dfea1d4bf712fbc3f17afc3fd31ac8c52630ac4c17c2fac0bd252eba649d32e2bcb7232d2b8b37b2c3a0af4f915eaf3e02b2b4ab212a2b0a778292aca3202839e3fd227b989d4e26b9555b4725ddc7b3cfecb85f6262a4971e252a0939e2429c8f1d234729bd122a98891b21a94859d20c68814ca5e72edf58cd2a319b8bd262dd08ad22299a89e6763f4bae62e9cfb9e5f2deae0fa781f3f47cbf3fe1fa907d121ea8c79721da8875111cb8a21ce1c2846f0f1b2806b711a3846747875c2dfdf1927c630d182785f6e172745b0c1638217cd15b7c554614b7939b06edb5b9afcaebb7ff11426c4f0a132684b6c1226447091136e11cc10a6041070fa5c3d6b0eb683945835aad3de0db6435050cb612d940c35c2f046b512d1cba1d9e85ada0d9a81cab2efac9bdeef9fb9fc0b2542b030a25027630924c23020835603c907a481d0006a44196205b50153f7fd86c1db04a4010fe03a3c0d5f02a3808fd01b4df9c801348033e003451bac685799fabc9eab79f0673ed9b5d663e997a9653e5935c644f6b7e663be18d5a62bdd89a861cf18592ace9f4def9de4675a59ce42b1da9c63e6fa49b68f77f8c76eb1bd9c66e745eee3f978dedf67eff5ff : Nat) >>> (9*i)) % 512
private def ceilingCode (i : Nat) := ((0x91d6da6585d75965955545145134d3492492451451451451 : Nat) >>> (6*i)) % 64
private def floorV (a : Nat) := -(offsetLo a : Int)
private def ceiling (j : Nat) := (ceilingCode j : Int)-16
private abbrev Bounds (a i : Nat) := (sc i : Int)*floorV a ≤ v a i ∧ v a (next i) ≤ (sc i : Int)*offsetHi a
private structure Boxes where
 stop : Nat
 sound : ∀ a<stop, ∀ i<126, Bounds a i
private def Boxes.start : Boxes := ⟨0,by intro a h; omega⟩
private def Boxes.plus (s : Boxes) (n : Nat) (h : WagonProfiles.rect (fun a i => decide (Bounds a i)) s.stop n 126=true) : Boxes := ⟨s.stop+n,by
 intro a ha i hi; by_cases e : a<s.stop
 · exact s.sound a e i hi
 · exact of_decide_eq_true (WagonProfiles.of_rect h (by omega) ha hi)⟩
private def box8 : Boxes := Boxes.plus Boxes.start 8 (by decide +kernel)
private def box16 : Boxes := Boxes.plus box8 8 (by decide +kernel)
private def box24 : Boxes := Boxes.plus box16 8 (by decide +kernel)
private def box32 : Boxes := Boxes.plus box24 8 (by decide +kernel)
private def box40 : Boxes := Boxes.plus box32 8 (by decide +kernel)
private def box48 : Boxes := Boxes.plus box40 8 (by decide +kernel)
private def box56 : Boxes := Boxes.plus box48 8 (by decide +kernel)
private def box64 : Boxes := Boxes.plus box56 8 (by decide +kernel)
private def box72 : Boxes := Boxes.plus box64 8 (by decide +kernel)
private def box80 : Boxes := Boxes.plus box72 8 (by decide +kernel)
private def box88 : Boxes := Boxes.plus box80 8 (by decide +kernel)
private def box96 : Boxes := Boxes.plus box88 8 (by decide +kernel)
private def box104 : Boxes := Boxes.plus box96 8 (by decide +kernel)
private def box112 : Boxes := Boxes.plus box104 8 (by decide +kernel)
private def box120 : Boxes := Boxes.plus box112 8 (by decide +kernel)
private def box128 : Boxes := Boxes.plus box120 8 (by decide +kernel)
private def box136 : Boxes := Boxes.plus box128 8 (by decide +kernel)
private def box144 : Boxes := Boxes.plus box136 8 (by decide +kernel)
private def box152 : Boxes := Boxes.plus box144 8 (by decide +kernel)
private def box160 : Boxes := Boxes.plus box152 8 (by decide +kernel)
private def box168 : Boxes := Boxes.plus box160 8 (by decide +kernel)
private def box176 : Boxes := Boxes.plus box168 8 (by decide +kernel)
private def box184 : Boxes := Boxes.plus box176 8 (by decide +kernel)
private def box192 : Boxes := Boxes.plus box184 8 (by decide +kernel)
private def box200 : Boxes := Boxes.plus box192 8 (by decide +kernel)
private def box208 : Boxes := Boxes.plus box200 8 (by decide +kernel)
private def box216 : Boxes := Boxes.plus box208 8 (by decide +kernel)
private def box224 : Boxes := Boxes.plus box216 8 (by decide +kernel)
private def box232 : Boxes := Boxes.plus box224 8 (by decide +kernel)
private def box240 : Boxes := Boxes.plus box232 8 (by decide +kernel)
private def box248 : Boxes := Boxes.plus box240 8 (by decide +kernel)
private def box256 : Boxes := Boxes.plus box248 8 (by decide +kernel)
private def box264 : Boxes := Boxes.plus box256 8 (by decide +kernel)
private def box272 : Boxes := Boxes.plus box264 8 (by decide +kernel)
private def box280 : Boxes := Boxes.plus box272 8 (by decide +kernel)
private def box288 : Boxes := Boxes.plus box280 8 (by decide +kernel)
private def box296 : Boxes := Boxes.plus box288 8 (by decide +kernel)
private def box304 : Boxes := Boxes.plus box296 8 (by decide +kernel)
private def box310 : Boxes := Boxes.plus box304 6 (by decide +kernel)
private theorem box {a i : Nat} (ha : a<310) (hi : i<126) : Bounds a i := box310.sound a ha i hi
private theorem positions {c : Nat} (hc : c<512) : rank c < 512 ∧ unrank (rank c)=c := by
 have e : (List.range 512).all (fun c => decide (rank c < 512 ∧ unrank (rank c)=c)) = true := by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp e c (List.mem_range.mpr hc))
private theorem envelope {c u : Nat} (hc : c<512) (hu : u∈ts c) : (offsetHi (label c u) : Int)+d c u ≤ ceiling (rank c/16) := by
 have e : (List.range 512).all (fun c => (ts c).all fun u => decide ((offsetHi (label c u) : Int)+d c u ≤ ceiling (rank c/16))) = true := by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e c (List.mem_range.mpr hc)) u hu)
def edge (b t c : Nat) : Bool := (t &&& cover c != t) ||
  (let u := need b c; let q := Q8 b + d b t - d c u
   decide (0≤q) && WagonProfiles.pairOK (fun _ _ => min 31 q.toNat) (label b t) (label c u))
private def ample (b t j : Nat) := decide (ceiling j ≤ Q8 b + d b t + floorV (label b t))
private def batch (b t j : Nat) := ample b t j || (List.range 16).all fun k => edge b t (unrank (16*j+k))
private def row (b : Nat) := (ts b).all fun t => (List.range 32).all (batch b t)
private theorem batch_sound {b c t : Nat} (hc : c<512) (ht : t∈ts b) (h : row b=true) :
 ample b t (rank c/16)=true ∨ edge b t c=true := by
 have hr := (positions hc).1
 have p := List.all_eq_true.mp (List.all_eq_true.mp h t ht) (rank c/16) (List.mem_range.mpr (by omega))
 rcases Bool.or_eq_true_iff.mp p with p|p
 · exact Or.inl p
 · right; have e := List.all_eq_true.mp p (rank c%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
   rwa [show 16*(rank c/16)+rank c%16=rank c by omega,(positions hc).2] at e
private structure Sweep where
 stop : Nat
 valid : ∀ i<stop, row i=true
private def Sweep.start : Sweep := ⟨0,by intro i hi; omega⟩
private def Sweep.step (s : Sweep) (n : Nat) (h : (List.range n).all (fun k => row (s.stop+k))=true) : Sweep := ⟨s.stop+n,by
 intro i hi; by_cases e : i<s.stop
 · exact s.valid i e
 · have p := List.all_eq_true.mp h (i-s.stop) (List.mem_range.mpr (by omega)); rwa [Nat.add_sub_of_le (by omega)] at p⟩
private def sweep4 : Sweep := Sweep.step Sweep.start 4 (by decide +kernel)
private def sweep8 : Sweep := Sweep.step sweep4 4 (by decide +kernel)
private def sweep12 : Sweep := Sweep.step sweep8 4 (by decide +kernel)
private def sweep16 : Sweep := Sweep.step sweep12 4 (by decide +kernel)
private def sweep20 : Sweep := Sweep.step sweep16 4 (by decide +kernel)
private def sweep24 : Sweep := Sweep.step sweep20 4 (by decide +kernel)
private def sweep28 : Sweep := Sweep.step sweep24 4 (by decide +kernel)
private def sweep32 : Sweep := Sweep.step sweep28 4 (by decide +kernel)
private def sweep36 : Sweep := Sweep.step sweep32 4 (by decide +kernel)
private def sweep40 : Sweep := Sweep.step sweep36 4 (by decide +kernel)
private def sweep44 : Sweep := Sweep.step sweep40 4 (by decide +kernel)
private def sweep48 : Sweep := Sweep.step sweep44 4 (by decide +kernel)
private def sweep52 : Sweep := Sweep.step sweep48 4 (by decide +kernel)
private def sweep56 : Sweep := Sweep.step sweep52 4 (by decide +kernel)
private def sweep60 : Sweep := Sweep.step sweep56 4 (by decide +kernel)
private def sweep64 : Sweep := Sweep.step sweep60 4 (by decide +kernel)
private def sweep68 : Sweep := Sweep.step sweep64 4 (by decide +kernel)
private def sweep72 : Sweep := Sweep.step sweep68 4 (by decide +kernel)
private def sweep76 : Sweep := Sweep.step sweep72 4 (by decide +kernel)
private def sweep80 : Sweep := Sweep.step sweep76 4 (by decide +kernel)
private def sweep84 : Sweep := Sweep.step sweep80 4 (by decide +kernel)
private def sweep88 : Sweep := Sweep.step sweep84 4 (by decide +kernel)
private def sweep92 : Sweep := Sweep.step sweep88 4 (by decide +kernel)
private def sweep96 : Sweep := Sweep.step sweep92 4 (by decide +kernel)
private def sweep100 : Sweep := Sweep.step sweep96 4 (by decide +kernel)
private def sweep104 : Sweep := Sweep.step sweep100 4 (by decide +kernel)
private def sweep108 : Sweep := Sweep.step sweep104 4 (by decide +kernel)
private def sweep112 : Sweep := Sweep.step sweep108 4 (by decide +kernel)
private def sweep116 : Sweep := Sweep.step sweep112 4 (by decide +kernel)
private def sweep120 : Sweep := Sweep.step sweep116 4 (by decide +kernel)
private def sweep124 : Sweep := Sweep.step sweep120 4 (by decide +kernel)
private def sweep128 : Sweep := Sweep.step sweep124 4 (by decide +kernel)
private def sweep132 : Sweep := Sweep.step sweep128 4 (by decide +kernel)
private def sweep136 : Sweep := Sweep.step sweep132 4 (by decide +kernel)
private def sweep140 : Sweep := Sweep.step sweep136 4 (by decide +kernel)
private def sweep144 : Sweep := Sweep.step sweep140 4 (by decide +kernel)
private def sweep148 : Sweep := Sweep.step sweep144 4 (by decide +kernel)
private def sweep152 : Sweep := Sweep.step sweep148 4 (by decide +kernel)
private def sweep156 : Sweep := Sweep.step sweep152 4 (by decide +kernel)
private def sweep160 : Sweep := Sweep.step sweep156 4 (by decide +kernel)
private def sweep164 : Sweep := Sweep.step sweep160 4 (by decide +kernel)
private def sweep168 : Sweep := Sweep.step sweep164 4 (by decide +kernel)
private def sweep172 : Sweep := Sweep.step sweep168 4 (by decide +kernel)
private def sweep176 : Sweep := Sweep.step sweep172 4 (by decide +kernel)
private def sweep180 : Sweep := Sweep.step sweep176 4 (by decide +kernel)
private def sweep184 : Sweep := Sweep.step sweep180 4 (by decide +kernel)
private def sweep188 : Sweep := Sweep.step sweep184 4 (by decide +kernel)
private def sweep192 : Sweep := Sweep.step sweep188 4 (by decide +kernel)
private def sweep196 : Sweep := Sweep.step sweep192 4 (by decide +kernel)
private def sweep200 : Sweep := Sweep.step sweep196 4 (by decide +kernel)
private def sweep204 : Sweep := Sweep.step sweep200 4 (by decide +kernel)
private def sweep208 : Sweep := Sweep.step sweep204 4 (by decide +kernel)
private def sweep212 : Sweep := Sweep.step sweep208 4 (by decide +kernel)
private def sweep216 : Sweep := Sweep.step sweep212 4 (by decide +kernel)
private def sweep220 : Sweep := Sweep.step sweep216 4 (by decide +kernel)
private def sweep224 : Sweep := Sweep.step sweep220 4 (by decide +kernel)
private def sweep228 : Sweep := Sweep.step sweep224 4 (by decide +kernel)
private def sweep232 : Sweep := Sweep.step sweep228 4 (by decide +kernel)
private def sweep236 : Sweep := Sweep.step sweep232 4 (by decide +kernel)
private def sweep240 : Sweep := Sweep.step sweep236 4 (by decide +kernel)
private def sweep244 : Sweep := Sweep.step sweep240 4 (by decide +kernel)
private def sweep248 : Sweep := Sweep.step sweep244 4 (by decide +kernel)
private def sweep252 : Sweep := Sweep.step sweep248 4 (by decide +kernel)
private def sweep256 : Sweep := Sweep.step sweep252 4 (by decide +kernel)
private def sweep260 : Sweep := Sweep.step sweep256 4 (by decide +kernel)
private def sweep264 : Sweep := Sweep.step sweep260 4 (by decide +kernel)
private def sweep268 : Sweep := Sweep.step sweep264 4 (by decide +kernel)
private def sweep272 : Sweep := Sweep.step sweep268 4 (by decide +kernel)
private def sweep276 : Sweep := Sweep.step sweep272 4 (by decide +kernel)
private def sweep280 : Sweep := Sweep.step sweep276 4 (by decide +kernel)
private def sweep284 : Sweep := Sweep.step sweep280 4 (by decide +kernel)
private def sweep288 : Sweep := Sweep.step sweep284 4 (by decide +kernel)
private def sweep292 : Sweep := Sweep.step sweep288 4 (by decide +kernel)
private def sweep296 : Sweep := Sweep.step sweep292 4 (by decide +kernel)
private def sweep300 : Sweep := Sweep.step sweep296 4 (by decide +kernel)
private def sweep304 : Sweep := Sweep.step sweep300 4 (by decide +kernel)
private def sweep308 : Sweep := Sweep.step sweep304 4 (by decide +kernel)
private def sweep312 : Sweep := Sweep.step sweep308 4 (by decide +kernel)
private def sweep316 : Sweep := Sweep.step sweep312 4 (by decide +kernel)
private def sweep320 : Sweep := Sweep.step sweep316 4 (by decide +kernel)
private def sweep324 : Sweep := Sweep.step sweep320 4 (by decide +kernel)
private def sweep328 : Sweep := Sweep.step sweep324 4 (by decide +kernel)
private def sweep332 : Sweep := Sweep.step sweep328 4 (by decide +kernel)
private def sweep336 : Sweep := Sweep.step sweep332 4 (by decide +kernel)
private def sweep340 : Sweep := Sweep.step sweep336 4 (by decide +kernel)
private def sweep344 : Sweep := Sweep.step sweep340 4 (by decide +kernel)
private def sweep348 : Sweep := Sweep.step sweep344 4 (by decide +kernel)
private def sweep352 : Sweep := Sweep.step sweep348 4 (by decide +kernel)
private def sweep356 : Sweep := Sweep.step sweep352 4 (by decide +kernel)
private def sweep360 : Sweep := Sweep.step sweep356 4 (by decide +kernel)
private def sweep364 : Sweep := Sweep.step sweep360 4 (by decide +kernel)
private def sweep368 : Sweep := Sweep.step sweep364 4 (by decide +kernel)
private def sweep372 : Sweep := Sweep.step sweep368 4 (by decide +kernel)
private def sweep376 : Sweep := Sweep.step sweep372 4 (by decide +kernel)
private def sweep380 : Sweep := Sweep.step sweep376 4 (by decide +kernel)
private def sweep384 : Sweep := Sweep.step sweep380 4 (by decide +kernel)
private def sweep388 : Sweep := Sweep.step sweep384 4 (by decide +kernel)
private def sweep392 : Sweep := Sweep.step sweep388 4 (by decide +kernel)
private def sweep396 : Sweep := Sweep.step sweep392 4 (by decide +kernel)
private def sweep400 : Sweep := Sweep.step sweep396 4 (by decide +kernel)
private def sweep404 : Sweep := Sweep.step sweep400 4 (by decide +kernel)
private def sweep408 : Sweep := Sweep.step sweep404 4 (by decide +kernel)
private def sweep412 : Sweep := Sweep.step sweep408 4 (by decide +kernel)
private def sweep416 : Sweep := Sweep.step sweep412 4 (by decide +kernel)
private def sweep420 : Sweep := Sweep.step sweep416 4 (by decide +kernel)
private def sweep424 : Sweep := Sweep.step sweep420 4 (by decide +kernel)
private def sweep428 : Sweep := Sweep.step sweep424 4 (by decide +kernel)
private def sweep432 : Sweep := Sweep.step sweep428 4 (by decide +kernel)
private def sweep436 : Sweep := Sweep.step sweep432 4 (by decide +kernel)
private def sweep440 : Sweep := Sweep.step sweep436 4 (by decide +kernel)
private def sweep444 : Sweep := Sweep.step sweep440 4 (by decide +kernel)
private def sweep448 : Sweep := Sweep.step sweep444 4 (by decide +kernel)
private def sweep452 : Sweep := Sweep.step sweep448 4 (by decide +kernel)
private def sweep456 : Sweep := Sweep.step sweep452 4 (by decide +kernel)
private def sweep460 : Sweep := Sweep.step sweep456 4 (by decide +kernel)
private def sweep464 : Sweep := Sweep.step sweep460 4 (by decide +kernel)
private def sweep468 : Sweep := Sweep.step sweep464 4 (by decide +kernel)
private def sweep472 : Sweep := Sweep.step sweep468 4 (by decide +kernel)
private def sweep476 : Sweep := Sweep.step sweep472 4 (by decide +kernel)
private def sweep480 : Sweep := Sweep.step sweep476 4 (by decide +kernel)
private def sweep484 : Sweep := Sweep.step sweep480 4 (by decide +kernel)
private def sweep488 : Sweep := Sweep.step sweep484 4 (by decide +kernel)
private def sweep492 : Sweep := Sweep.step sweep488 4 (by decide +kernel)
private def sweep496 : Sweep := Sweep.step sweep492 4 (by decide +kernel)
private def sweep500 : Sweep := Sweep.step sweep496 4 (by decide +kernel)
private def sweep504 : Sweep := Sweep.step sweep500 4 (by decide +kernel)
private def sweep508 : Sweep := Sweep.step sweep504 4 (by decide +kernel)
private def sweep512 : Sweep := Sweep.step sweep508 4 (by decide +kernel)
theorem demandMem {a b : Nat} (ha : a<512) (hb : b<512) : need a b ∈ ts b := by
 have e := (Bool.and_eq_true_iff.mp (WagonTail.b_8_0_512 b a (Nat.zero_le _) hb ha)).1
 have h := List.contains_iff_mem.mp e
 have k : need a b = WagonTail.T 8 a b := by
  apply Nat.eq_of_testBit_eq; intro i
  change (need a b).testBit i = (255 ^^^ (255 &&& (a ||| (a >>> 1) ||| b ||| (b <<< 1) ||| (b >>> 1)))).testBit i
  simp only [need,openBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  cases (255:Nat).testBit i <;> cases a.testBit i <;> cases (a >>> 1).testBit i <;> cases b.testBit i <;> cases (b <<< 1).testBit i <;> cases (b >>> 1).testBit i <;> rfl
 rw [k]; exact h
theorem label_lt (a b : Fin 512) : label b (need a b) < 310 := by
 have tab : (List.range 512).all (fun i => (ts i).all (fun t => decide (label i t < 310))) = true := by decide +kernel
 have row := List.all_eq_true.mp tab b.val (List.mem_range.mpr b.isLt)
 exact of_decide_eq_true (List.all_eq_true.mp row (need a b) (demandMem a.isLt b.isLt))
theorem actualEdge (a b c : Fin 512) (h : need a b &&& cover c = need a b) :
    (g (label b (need a b)) (label c (need b c)) : Int) ≤ Q8 b + d b (need a b) - d c (need b c) := by
 rcases batch_sound c.isLt (demandMem a.isLt b.isLt) (sweep512.valid _ b.isLt) with ea|hit
 · have ba : ceiling (rank c/16) ≤ Q8 b + d b (need a b) + floorV (label b (need a b)) := of_decide_eq_true ea
   have bb := envelope c.isLt (demandMem b.isLt c.isLt)
   let q := Q8 b + d b (need a b) - d c (need b c)
   have lnon : floorV (label b (need a b)) ≤ 0 := by unfold floorV; omega
   have pos : 0 ≤ q := by dsimp [q]; omega
   have eq : (q.toNat : Int)=q := Int.toNat_of_nonneg pos
   have ade : Adeq (label b (need a b)) (label c (need b c)) q.toNat := by
    intro i hi
    have x := (box (label_lt a b) hi).1; have y := (box (label_lt b c) hi).2
    have z : (offsetHi (label c (need b c)) : Int) ≤ floorV (label b (need a b)) + q := by dsimp [q]; omega
    rw [eq]; by_cases smallScale : i<42 <;> simp [sc,smallScale] at x y ⊢ <;> omega
   have z := gle ade; change (_:Int) ≤ q; omega
 · simp only [edge,h,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hit
   let q := Q8 b + d b (need a b) - d c (need b c)
   have p : Adeq (label b (need a b)) (label c (need b c)) (min 31 q.toNat) := by
     intro i hi
     exact WagonProfiles.profile_step (fun _ _ => min 31 q.toNat) _ _ _ hi (Nat.min_le_left ..)
       (fun _ => WagonProfiles.class_digits (label_lt a b)) (fun _ => WagonProfiles.class_digits (label_lt b c)) hit.2
   have l := gle p
   have hn : 0≤q := hit.1
   change (_:ℤ) ≤ q; omega
end A251Phase
end
section
namespace WagonCore
open WagonGeom WagonMask WagonStrip WagonMiddle
def lab (s : ℕ × ℕ) := A251Phase.label s.1 s.2
def base (s : ℕ × ℕ) := A251Phase.d s.1 s.2
theorem need_eq (a b : ℕ) : A251Phase.need a b = need 8 a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (A251Phase.need a b).testBit i = (255 ^^^ (255 &&& (a ||| (a >>> 1) ||| b ||| (b <<< 1) ||| (b >>> 1)))).testBit i
  simp only [A251Phase.need,A251Phase.openBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  cases (255:Nat).testBit i <;> cases a.testBit i <;> cases (a >>> 1).testBit i <;> cases b.testBit i <;> cases (b <<< 1).testBit i <;> cases (b >>> 1).testBit i <;> rfl
theorem pop_eq (b : ℕ) : pop 8 b = (A251Phase.pop8 b : ℤ) := by
  unfold pop val A251Phase.pop8
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.toNat_testBit,Nat.shiftRight_eq_div_pow,Nat.cast_add]; norm_num
theorem q_eq (b : ℕ) : A251Phase.Q8 b = Q 8 b := by
  unfold A251Phase.Q8 Q B L R
  rw [pop_eq,pop_eq,pop_eq]; simp only [val,Nat.toNat_testBit,pow_zero,Nat.div_one]; push_cast; ring
theorem lookup {n : ℕ} {D : Finset Pt} (hd : Dominates n D) (j : ℕ) (hj : j+8≤n) :
    let s := st D j; let t := st D (j+1)
    lab s<310 ∧ lab t<310 ∧ (A251Phase.g (lab s) (lab t) : ℤ) ≤ Q 8 s.1 + base s - base t := by
  let a : Fin 512 := ⟨full D ((j:ℤ)-1), mask_lt _ _ 9⟩
  let b : Fin 512 := ⟨full D j, mask_lt _ _ 9⟩
  let c : Fin 512 := ⟨full D (j+1:ℕ), mask_lt _ _ 9⟩
  have step := path_edges hd hj
  have hl : A251Phase.need a b &&& A251Phase.cover c = A251Phase.need a b := by
    rw [need_eq]; exact step.2.2.2
  have h := A251Phase.actualEdge a b c hl
  have hb := A251Phase.label_lt a b
  have hc := A251Phase.label_lt b c
  simp only [need_eq,q_eq] at h hb hc
  dsimp only; unfold lab base; rw [step.2.2.1]; exact ⟨hb,hc,h⟩
theorem actual_middle {n : ℕ} {D : Finset Pt} (hd : Dominates n D) {r : ℕ} (hr : r<18)
    (p : ℤ) (k : ℕ) (hk : k+14≤n)
    (seed : phi lab base r 6 (st D 6) ≤ (if r<6 then 3 else 1)*prefixCost n D 6 + p) :
    phi lab base r (6+k) (st D (6+k)) ≤ (if r<6 then 3 else 1)*prefixCost n D (6+k) + p :=
  all_middle hd lab base (lookup hd) hr p k hk seed
 theorem middle_gain {n : ℕ} {D : Finset Pt} (hd : Dominates n D) {r : ℕ} (hr : r<18)
    (k : ℕ) (hk : k+14≤n) :
    phi lab base r (6+k) (st D (6+k)) - phi lab base r 6 (st D 6) ≤
      (if r<6 then 3 else 1)*(prefixCost n D (6+k)-prefixCost n D 6) := by
  have h := actual_middle hd hr (phi lab base r 6 (st D 6) - (if r<6 then 3 else 1)*prefixCost n D 6) k hk (by simp)
  rw [mul_sub]; linarith only [h]
end WagonCore
end
section
namespace WagonFrame
open WagonGeom WagonMask WagonStrip Finset
def turn (n : ℕ) (v : Pt) : Pt := (v.2,(n:ℤ)-1-v.1-v.2)
def back (n : ℕ) (v : Pt) : Pt := ((n:ℤ)-1-v.1-v.2,v.1)
@[simp] theorem back_turn (n : ℕ) (v : Pt) : back n (turn n v)=v := by
  rcases v with ⟨x,y⟩; simp [turn,back]
@[simp] theorem turn_back (n : ℕ) (v : Pt) : turn n (back n v)=v := by
  rcases v with ⟨x,y⟩; simp [turn,back]; ring
def emb (n : ℕ) : Pt ↪ Pt := ⟨turn n, fun a b e => by simpa using congrArg (back n) e⟩
def turned (n : ℕ) (D : Finset Pt) := D.map (emb n)
@[simp] theorem mem_turned (n : ℕ) (D : Finset Pt) (v : Pt) : v ∈ turned n D ↔ back n v ∈ D := by
  simp only [turned,mem_map]; constructor
  · rintro ⟨u,hu,e⟩; change turn n u = v at e; subst v; simpa using hu
  · intro h; exact ⟨back n v,h,turn_back _ _⟩
@[simp] theorem board_back (n : ℕ) (v : Pt) : back n v ∈ board n ↔ v ∈ board n := by
  rcases v with ⟨x,y⟩; simp [back]; omega
@[simp] theorem board_turned (n : ℕ) : turned n (board n)=board n := by ext; simp
theorem occ_turned (n : ℕ) (D : Finset Pt) (x y : ℤ) :
    occ (turned n D) x y = occ D ((n:ℤ)-1-x-y) x := by simp [occ,back]
theorem mult_turned (n : ℕ) (D : Finset Pt) (v : Pt) :
    mult (turned n D) v = mult D (back n v) := by
  rcases v with ⟨x,y⟩; simp only [back,mult_as_rows,occ_turned]; ring_nf
theorem dominates_turned {n : ℕ} {D : Finset Pt} (hd : Dominates n D) : Dominates n (turned n D) := by
  constructor
  · intro v hv; exact (board_back _ _).mp (hd.1 ((mem_turned _ _ _).mp hv))
  · intro v hv; rw [mult_turned]; exact hd.2 _ ((board_back _ _).mpr hv)
theorem loss_turned (n : ℕ) (D : Finset Pt) (v : Pt) : loss n (turned n D) v = loss n D (back n v) := by
  rw [loss,loss,mult_turned,if_congr (mem_turned _ _ _) rfl rfl]
  have me : missing n v = missing n (back n v) := by
    rcases v with ⟨x,y⟩; simp only [missing,back]; split_ifs <;> omega
  rw [me]
private theorem sum_turn (n : ℕ) (f : Pt → ℤ) : (∑ v ∈ board n, f v) = ∑ v ∈ board n, f (turn n v) := by
  conv_lhs => rw [←board_turned n]; unfold turned; rw [sum_map]
  rfl
theorem side_turn0 (n : ℕ) (D : Finset Pt) : stripCharge n (turned n D) 0 = stripCharge n D 1 := by
  unfold stripCharge; rw [sum_turn]; apply sum_congr rfl; rintro ⟨x,y⟩ _
  simp only [loss_turned,back_turn]; simp [turn]
theorem side_turn1 (n : ℕ) (D : Finset Pt) : stripCharge n (turned n D) 1 = stripCharge n D 2 := by
  unfold stripCharge; rw [sum_turn]; apply sum_congr rfl; rintro ⟨x,y⟩ _
  simp only [loss_turned,back_turn]; simp [turn]
theorem turned_three (n : ℕ) (D : Finset Pt) : turned n (turned n (turned n D))=D := by
  ext v; simp only [mem_turned]; rcases v with ⟨x,y⟩; simp [back]; ring_nf
theorem matched_bit (n u v : ℕ) (D : Finset Pt) (hn : 19≤n) (hu : u≤5) (obs : u≤n-16)
    (hv : v=7 ∨ v=8) :
    (masks n (turned n D) u).testBit v = (masks n D ((n:ℤ)-1-u-v)).testBit u := by
  have l : v < height n (u:ℤ).toNat + 1 := by unfold height; omega
  have r : u < height n ((n:ℤ)-1-u-v).toNat + 1 := by unfold height; omega
  simp only [masks,bit_mask,l,r,decide_true,Bool.true_and,occ_turned]
end WagonFrame
end
section
namespace WagonEnd
open WagonGeom WagonMask WagonStrip WagonFrame Finset
def cut (n : ℕ) := n-16
def tm (n : ℕ) (D : Finset Pt) (k : ℕ) := masks n D ((cut n:ℤ)+k)
def prev (n : ℕ) (D : Finset Pt) (k : ℕ) := masks n D ((cut n:ℤ)+k-1)
def unitCost (k b c : ℕ) : ℤ := B (8-k) b + L (8-k) c + R (7-k) b
def tailCost (m : ℕ → ℕ) := L 8 (m 0) + ∑ k ∈ range 8, unitCost k (m k) (m (k+1))
theorem height_end {n k : ℕ} (hn : 19≤n) (hk : k≤8) : height n (cut n+k) = 8-k := by
  unfold height cut; omega
theorem tm_lt {n k : ℕ} (D : Finset Pt) (hn : 19≤n) (hk : k≤8) : tm n D k < 2^(8-k+1) := by
  unfold tm masks
  rw [show ((cut n:ℤ)+(k:ℤ)).toNat = cut n+k by omega,height_end hn hk]; exact mask_lt _ _ _
theorem tm_full {n : ℕ} (D : Finset Pt) (hn : 19≤n) : tm n D 0 = full D (cut n) := by
  simp [tm,masks,height,full,cut]; congr 1; omega
theorem prev_full {n : ℕ} (D : Finset Pt) (hn : 19≤n) : prev n D 0 = full D ((cut n:ℤ)-1) := by
  unfold prev masks full; simp only [Nat.cast_zero,add_zero]
  congr 1; unfold height cut; omega
theorem end_edge {n : ℕ} {D : Finset Pt} (hd : Dominates n D) (hn : 19≤n) {k : ℕ} (hk : k<8) :
    let h := 8-k; let a := prev n D k; let b := tm n D k; let c := tm n D (k+1)
    need h a b &&& cover c = need h a b ∧
    column n D (cut n+k:ℕ) h = B h b + R h a + L h c := by
  have hj : cut n+k<n-8 := by unfold cut; omega
  have hz : cut n+k≠0 := by unfold cut; omega
  simpa only [height_end hn (le_of_lt hk),hz,if_false,add_zero,tm,prev,
    Nat.cast_add,Nat.cast_one,add_assoc] using side_column hd hj
theorem prev_succ (n k : ℕ) (D : Finset Pt) : prev n D (k+1) = tm n D k := by
  unfold prev tm; congr 1; omega
private theorem before_cut {n : ℕ} (D : Finset Pt) (hn : 19≤n) :
    (∑ j ∈ range (cut n), column n D j (height n j)) + R 8 (prev n D 0) =
    prefixCost n D (cut n) + L 8 (tm n D 0) := by
  have h : ∀ j∈range (cut n), height n j = 8 := by
    intro j hj; have := mem_range.mp hj; unfold height cut at *; omega
  rw [sum_congr rfl (fun (j : ℕ) hj => congrArg (column n D j) (h j hj)),prefixCost,tm_full D hn,prev_full D hn,sum_sub_distrib]
  simp [show 0<cut n by unfold cut; omega]
theorem cut_identity {n : ℕ} {D : Finset Pt} (hd : Dominates n D) (hn : 19≤n) :
    stripCharge n D 0 - (n-8 : ℕ) = prefixCost n D (cut n) + tailCost (tm n D) := by
  have eq (k : ℕ) (hk : k≤8) :
      (∑ j ∈ range (cut n+k), column n D j (height n j)) + R (8-k) (prev n D k) =
      prefixCost n D (cut n) + L 8 (tm n D 0) + ∑ j ∈ range k, unitCost j (tm n D j) (tm n D (j+1)) := by
    induction k with
    | zero => simpa using before_cut D hn
    | succ k ih =>
      have hh : k<8 := by omega
      have step := (end_edge hd hn hh).2
      have IH := ih (by omega)
      rw [←Nat.add_assoc,sum_range_succ,sum_range_succ,height_end hn (le_of_lt hh),step,prev_succ]
      unfold unitCost at IH ⊢; rw [show 8-(k+1)=7-k by omega]; linarith
  have hh := eq 8 (by decide)
  have e : cut n+8=n-8 := by unfold cut; omega
  rw [strip_columns,←e]
  simpa only [Nat.sub_self,R,pop,range_zero,sum_empty,zero_add,add_zero,tailCost,add_assoc] using hh
end WagonEnd
end
section
namespace WagonPrices
def uniformWord : Nat → Nat
  | 0 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081d82082081d76082082082082082082082082082082082082082082082082082082082082082082082076082082082081d820820820760
  | 1 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082079b82082082082082082082082082082082082082082082082082082082082082082082082082082082082082081f82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081e8207a082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081e82082082079b82082082082082082082082082082082082082082082082082082082082082082082082082082082081f82081e81f72082082082082082082082082082082082082082082082082082082082082082081e8206e082082082079b82079b82061f
  | 2 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082076082082082082082082082082082082082082082082082082082082082082082082082076082082082082082082082076082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081d82082082082082082082082082082082082082082082082082082082082082082082082082082082081d82081d81d76082082082082082082082082082082082082082082082082082082082082082081d8206a082082082075a82081d82069d
  | 3 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081d82082082082082082082082082082082082082082082082082082082082082082082082082082082082082081d82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081d82082082075a82082082082082082082082082082082082082082082082082082082082082082082082082082082081d82081d81d6a082082082082082082082082082082082082082082082082082082082082082081d8206a082082082075a82081d82069d
  | 4 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081f82082082082082082082082082082082082082082082082082082082082082082082082082082082082082081e8208208208208208208208208208208208208208208208208207a082082082082082081e8206e082082082082082081e82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082081f82082082082082082082082082082082082082082082082082082082082082082082082082082082081f82081e81f6e08208208208208208208208208208208208208208208207e082082082082082081e8206e082082082079b82081e8206de
  | 5 => 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082076082082082081d820820820760
  | _ => 0
def uniform (i s : Nat) : Int := Int.ofNat ((uniformWord i >>> (6*s)) % 64) - 32
def firstWord : Nat → Nat
  | 0 => 0xcf2badc70b2bbadb2bb2baa9c70b2bbeeaa9b2baa9aa9a27bada68b2b9e6a689e69e6964b2b9e6aa99649e69649648e2c70b2bbeeaa9b2baa9aa9a27beeaa9b6ca27aa9a27a279a5b2b9e6aa99649e69649648e2aa9964a278e29648e28e2860bada68b2b9e6a689e69e6968b2b9e6aa99649e69649648e6b2b9e6aa99649e69239648a3aa9964a278e29648a18e2821b2b9e6aa99649e69649648e6aa9964a278e29648e28e2864aea9a5a689239a58a1923823a689239e68a19a58a1923821cb1b6cc2faeab6cb2baeaaa9c2faeabada68aeaaa9a68a27b6ca27aea9a5a689e69e6964aea9a5a689239e69649648e2c2faeabada68aeaaa9a68a27bada68b2b9e6a68a279e69a5aea9a5a689239e69649648e2a689239e68a19648e28e2860bada68b2b9e6a68a279e69a6b2b9e6aa99649e69a5964924aa9964a278e29a59239238a3a278e29a58609238a18a1821b2b9e6aa99649e69a5964924aa9964a278e29649238e28a2a689239e68a19238a18a18219e68a196481f96481f8e27a1
  | 1 => 0xd33beecb1b6cbeeb2bb6caaccb1b6cc2faeab6caa9aeaa2abeeaa9b6ca27aa99e6a27967b6ca27aea9a5a279649a59a5cb1b6cc2faeab6caa9aeaa2ac2faeabada68aeaa27a689a8b6ca27aea9a5a279649a58e5aea9a5a689239a58e2923923beeaa9b6ca27aa99e6a27969b6ca27aea9a5a279649a58e7b2b9e6aa99649e69649648e5aa9964a278e29648e28e28a3b6ca27aea9a5a279649a58e7aea9a5a689239a58e2923865b2b9e6aa99649e69239648a4aa9964a278e2a278e29a58a4d33beecb1b6cbeeb2bb6caabcb1b6cc2faeab6caa9aeaa29beeaa9b6ca27aa99e6a27966b6ca27aea9a5a279649a5924cb1b6cc2faeab6caa9aeaa29c2faeabada68aeaa27a689a7b6ca27aea9a5a279649a58e4aea9a5a689239a58e29238a2c70b2bbeeaa9b2ba68aa99e8beeaa9b6ca27aa99e6a27966b6ca27aea9a5a279649a58e5aea9a5a689239a58e29238a3beeaa9b6ca27aa99e6a27966b6ca27aea9a5a279649a58e4aea9a5a689239a58e2923863a689239e68a19e68e2964863
  | 2 => 0xcf2badc70b2bbadb2bb2baaac70b2bbeeaa9b2baa9aa9a28bada68b2b9e6a689e69e6965b2b9e6aa99649e6964964923c70b2bbeeaa9b2baa9aa9a28beeaa9b6ca27aa9a27a279a6b2b9e6aa99649e69649648e3aa9964a278e29648e28e28a1beeaa9b6ca27aa99e6a27968b6ca27aea9a5a279649a58e6b2b9e6aa99649e69239648a5aa9964a278e29648a18e28a3b6ca27aea9a5a279649a58e6aea9a5a689239a58e2923864b2b9e6aa99649e69239648a3aa9964a278e29e68a19648a3cb1b6cc2faeab6caeaaeaa6ac2faeabada68aeaa68a689e8b6ca27aea9a5a279a59a5925aea9a5a689239a59239238a3c2faeabada68aeaa68a689e8bada68b2b9e6a689e69e6966aea9a5a689239a59239238a3a689239e68a19238a18a1821beeaa9b6ca27aa9a27a279a7b6ca27aea9a5a279a59a5925b2b9e6aa99649e69239648a4aa9964a278e29648a18e2862b6ca27aea9a5a279a59a5925aea9a5a689239a59239238a3aa9964a278e29648a18e2822a278e29a58609648a18e2822
  | 3 => 0xd33beecb1b6cbeebadb6cb2bcb1b6cc2faeab6cb2baeaaa9beeaa9b6ca27aeaa68a689e6b6ca27aea9a5a689e69e6964cb1b6cc2faeab6cb2baeaaa9c2faeabada68aeaaa9a68a27b6ca27aea9a5a689e69e6964aea9a5a689239e69649648e2beeaa9b6ca27aa9aa9a27a29b6ca27aea9a5a27a279a59a7bada68b2b9e6a689a59e6926b2b9e6aa99649e69239648e4b6ca27aea9a5a27a279a59a7aea9a5a689239a59a5923925bada68b2b9e6a689649e68e6b2b9e6aa9964a279239a58e4cf2badc70b2bbadb6cb2baeac70b2bbeeaa9b2baeaaa9a68bada68b2b9e6aeaa27a689a5b2b9e6aa9964a689a59e6923c70b2bbeeaa9b2baeaaa9a68beeaa9b6ca27aa9a68a279e6b2b9e6aa9964a689a59e6923aa9964a278e29e69239648a1c2faeabada68aeaaeaa68a69bada68b2b9e6a68a689e69e7b6ca27aea9a5a279a59a5926aea9a5a689239a59239238e4bada68b2b9e6a68a689e69e7b2b9e6aa99649e69e6964965b2b9e6aa99649e69239648a4aa9964a278e2a278e29a5862
  | _ => 0
def first (i s : Nat) : Int := Int.ofNat ((firstWord i >>> (6*s)) % 64) - 32
def secondWord : Nat → Nat
  | 0 => 0xcf2badc70b2bbadb6cb2baebc70b2bbeeaa9b2baeaaa9a69bada68b2b9e6aa9a27a279a6b2b9e6aa9964a279a59a5964c70b2bbeeaa9b2baeaaa9a69beeaa9b6ca27aa9a68a279e7b2b9e6aa9964a279a59a5924aa9964a278e29a59239238e2bada68b2b9e6a68a279e69a8b2b9e6aa99649e69a5964926aea9a5a689239a58e2923864a689239e68a19238608a1862b2b9e6aa99649e69a5964926aa9964a278e29649238e28a4aea9a5a689239a58e2923864a689239e68a19e68e2964863cf2badc70b2bbadaeab2ba6ac70b2bbeeaa9b2ba68aa99e8bada68b2b9e6a689a59e6925b2b9e6aa99649e69239648e3c70b2bbeeaa9b2ba68aa99e8beeaa9b6ca27aa99e6a27966b2b9e6aa99649e69239648a3aa9964a278e29648a18e2861c2faeabada68aeaa27a689a7bada68b2b9e6a689a59e6925aea9a5a689239a58e2923864a689239e68a19238608a1862bada68b2b9e6a689a59e6925b2b9e6aa99649e69239648a3aea9a5a689239a58609237e2a689239e68a19a58a1923822
  | 1 => 0xdb5c70d33beec70beebeeb6dd33beecb1b6cbeeb6cb6caebc70b2bbeeaa9b2baa9aa9a28beeaa9b6ca27aa9a27a279e6d33beecb1b6cbeeb6cb6caebcb1b6cc2faeab6caeaaeaa69beeaa9b6ca27aa9a27a279a6b6ca27aea9a5a279a59a5964c70b2bbeeaa9b2baa9aa9a2bbeeaa9b6ca27aa9a27a279a9bada68b2b9e6a689a59e6926b2b9e6aa99649e69239648e4beeaa9b6ca27aa9a27a279a9b6ca27aea9a5a279a59a5927bada68b2b9e6a689a59e6926b2b9e6aa9964a689649e68e5d74c2fcf2badc2fbadbadb2ccf2badc70b2bbadb2bb2baaac2faeabada68aeaa68a689e7bada68b2b9e6a689e69e6965cf2badc70b2bbadb2bb2baaac70b2bbeeaa9b2baa9aa9a28bada68b2b9e6a689e69e6965b2b9e6aa99649e69649648e3cb1b6cc2faeab6caeaaeaa69c2faeabada68aeaa68a689e7bada68b2b9e6a689a59e6926b2b9e6aa99649e69239648e4c2faeabada68aeaa68a689e7bada68b2b9e6a689e69e6965b2b9e6aa99649e69239648a4aa9964a278e2a279649a58e4
  | 2 => 0xd74c2fcf2badc2fbadbadb2ccf2badc70b2bbadb2bb2baaac2faeabada68aeaa68a689e7bada68b2b9e6a689e69e69a5cf2badc70b2bbadb2bb2baaac70b2bbeeaa9b2baa9aa9a28bada68b2b9e6a689e69e6965b2b9e6aa99649e6964964923c2faeabada68aeaa68a689e9bada68b2b9e6a689e69e6967b6ca27aea9a5a279649a58e5aea9a5a689239a58e29238a3bada68b2b9e6a689e69e6967b2b9e6aa99649e69649648e5b6ca27aea9a5a279649a58e4aea9a5a68923a279239a58a4d33beecb1b6cbeeb6cb6caebcb1b6cc2faeab6caeaaeaa69beeaa9b6ca27aa9a27a279a6b6ca27aea9a5a279a59a5924cb1b6cc2faeab6caeaaeaa69c2faeabada68aeaa68a689e7b6ca27aea9a5a279a59a5924aea9a5a689239a59239238a2c70b2bbeeaa9b2ba68aa99e8beeaa9b6ca27aa99e6a27966b2b9e6aa9964a279649a58e5aa9964a278e29a58e29238a3beeaa9b6ca27aa99e6a27966b6ca27aea9a5a279649a58e4aea9a5a689239a58e2923863a689239e68a19e68e2964863
  | 3 => 0xdb5c70d33beec70c2fbeebadd33beecb1b6cbeebadb6cb2bc70b2bbeeaa9b6caeaaeaa68beeaa9b6ca27aeaa68a689e6d33beecb1b6cbeebadb6cb2bcb1b6cc2faeab6cb2baeaaa9beeaa9b6ca27aeaa68a689e6b6ca27aea9a5a689e69e6964c70b2bbeeaa9b2baeaaa9a6abeeaa9b6ca27aa9a68a279e8bada68b2b9e6a689a59e6927b2b9e6aa99649e6923964925beeaa9b6ca27aa9a68a279e8b6ca27aea9a5a279e69a5966bada68b2b9e6a689649e68e7b2b9e6aa9964aa99a5a27925db5c70d33beec70badbeeb2dd33beecb1b6cbeeb2bb6caabc70b2bbeeaa9b2ba68aa99e8beeaa9b6ca27aa99e6a279a6d33beecb1b6cbeeb2bb6caabcb1b6cc2faeab6caa9aeaa29beeaa9b6ca27aa99e6a27966b6ca27aea9a5a279649a5924cb1b6cc2faeab6caa9aeaa29c2faeabada68aeaa27a689a7bada68b2b9e6a689a59e6927b2b9e6aa99649e69239648e5c2faeabada68aeaa27a689a7bada68b2b9e6a689a59e6925bada68b2b9e6a689239e68a5b2b9e6aa9964a689239e68a4
  | _ => 0
def second (i s : Nat) : Int := Int.ofNat ((secondWord i >>> (6*s)) % 64) - 32
def color (s : Nat) := (0x10005000000000000000000000004000105140000000000010014000000040001010400000000000000000000000000000001000000000000000000000001000602250000000000000000000000040001072600000000000000000001051501050606 >>> (2*s)) % 4
def anchor (h s : Nat) : Int := if color s = h then 0 else 128
def left (r s : Nat) : Int := if r<6 then uniform r s else
  let h := (r-6)/3
  match (r-6)%3 with
  | 0 => anchor h s
  | 1 => first h s
  | _ => second h s
def right (r s : Nat) : Int := if r<6 then -(uniform r s) else
  let h := (r-6)/3
  match (r-6)%3 with
  | 0 => -(first h s)
  | 1 => -(second h s)
  | _ => anchor h s
def scale (r : Nat) : Int := if r<6 then 3 else 1
def res (r : Nat) := if r<6 then r+1 else 0
def target : Nat → Int
  | 0 | 5 => 0
  | 1 | 4 => 2
  | 2 | 3 => 3
  | r => if (r-6)%3=2 then 4 else 0
end WagonPrices
end
section
namespace WagonBoundary
open WagonGeom WagonMask WagonStrip WagonFrame WagonCore WagonMiddle WagonEnd Finset
def U : Fin 9 → ℕ := ![0,0,1,1,2,2,3,3,5]
def V : Fin 9 → ℕ := ![7,8,7,8,7,8,7,8,7]
def sig (x : ℕ) (f : Fin 9 → Bool) := ∑ i : Fin 9, if U i≤x ∧ f i then 2^i.val else 0
def start (x : ℕ) (m : ℕ → ℕ) := sig x fun i => (m (U i)).testBit (V i)
def finish (x : ℕ) (m : ℕ → ℕ) := sig x fun i => (m (15-U i-V i)).testBit (U i)
def fm (D : Finset Pt) (j : ℕ) := full D j
def incoming (m : ℕ → ℕ) (j : ℕ) := if j=0 then 0 else m (j-1)
def state (m : ℕ → ℕ) (j : ℕ) := (m j,need 8 (incoming m j) (m j))
def front (m : ℕ → ℕ) (x : ℕ) : ℤ := 2*pop 8 (m 0)-L 8 (m 0) + ∑ j ∈ range x, Q 8 (m j)
def Admissible (x : ℕ) (m : ℕ → ℕ) : Prop := (∀ j≤x, m j<512) ∧
  ∀ j<x, (state m j).2 &&& cover (m (j+1)) = (state m j).2
theorem neg_mask {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) : full D (-1)=0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have em : ((-1:ℤ),(i:ℤ)) ∉ D := fun h => (by have := mem_board.mp (hd h); omega)
  simp [full,bit_mask,occ,em]
theorem same_state {n : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (j : ℕ) : state (fm D) j = st D j := by
  cases j with
  | zero => simp [state,incoming,fm,st,neg_mask hd]
  | succ j => simp [state,incoming,fm,st]
theorem same_front {n x : ℕ} {D : Finset Pt} (hd : D ⊆ board n) (hx : x+8≤n) :
    front (fm D) x = prefixCost n D x := by
  induction x with
  | zero => simp [front,fm,prefixCost,leftWall,neg_mask hd,R,pop,WagonMask.val]
  | succ x ih => rw [prefix_add hd (by omega),←ih (by omega)]; unfold front; rw [sum_range_succ]; simp [fm,st]; ring
theorem real_start {n x : ℕ} {D : Finset Pt} (hd : Dominates n D) (hx : x+8≤n) : Admissible x (fm D) := by
  refine ⟨fun _ _ => mask_lt _ _ 9,?_⟩
  intro j hj; rw [same_state hd.1]; exact (path_edges hd (by omega)).2.2.2
theorem same_corner {n : ℕ} (D : Finset Pt) (hn : 19≤n) :
    finish (cut n) (tm n D) = start (cut n) (fm (turned n D)) := by
  unfold finish start sig; apply sum_congr rfl; intro i _
  by_cases obs : U i ≤ cut n
  · have hu : U i ≤ 5 := by fin_cases i <;> decide
    have hv : V i=7 ∨ V i=8 := by fin_cases i <;> decide
    have hs : U i+V i≤15 := by omega
    have h := matched_bit n (U i) (V i) D hn hu obs hv
    have e : (cut n:ℤ)+((15-U i-V i:ℕ):ℤ)=(n:ℤ)-1-U i-V i := by unfold cut; omega
    have eq : masks n (turned n D) (U i) = fm (turned n D) (U i) := by
      unfold masks fm full; simp only [Int.toNat_natCast]; congr 1; unfold height cut at *; omega
    rw [eq] at h; simp only [tm,e,h,obs,true_and]
  · simp [obs]
def Seed (r : ℕ) := ∀ m, Admissible 6 m →
  phi lab base r 6 (state m 6) ≤ WagonPrices.scale r * front m 6 + WagonPrices.left r (start 6 m)
end WagonBoundary
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
namespace WagonTailProof
open WagonTail WagonGeom WagonEnd WagonMask WagonBoundary WagonCore WagonMiddle WagonKilo WagonPrices
def table (h b t z r : ℕ) : ℤ := (digit (word (ix h b t z)) r : ℤ) - 32
def All (k : ℕ) (p : ℕ → Prop) [DecidablePred p] := (List.range k).all fun x => decide (p x)
theorem get {k x : ℕ} {p : ℕ → Prop} [DecidablePred p] (h : All k p =true) (hx : x<k) : p x := of_decide_eq_true (List.all_eq_true.mp h x (List.mem_range.mpr hx))
abbrev dataDigit (i r : ℕ) := digit (word i) r ≤ 200 ∧ digit (comp i) r ≤ 512 ∧
  digit (comp i) r + digit (word i) r + digit coef r * 16 = 512 ∧ digit coef r = (if r<6 then 3 else 1) ∧ flags.testBit (10*r+9) = true
private abbrev Domain (a b : Nat) := ∀ (i r : Nat), a ≤ i → i < b → r < 18 → dataDigit i r
private def test (a k : Nat) := (List.range k).all (fun j => All 18 (dataDigit (a+j)))
private theorem soundTest {a k} (h : test a k = true) : Domain a (a+k) := by
 intro i r hi hk hr
 have t := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
 simpa only [Nat.add_sub_of_le hi] using get t hr
private structure DigitSpan where
 stop : Nat
 safe : Domain 0 stop
private def ds0 : DigitSpan := ⟨0, by intro i r hi hk; omega⟩
private def DigitSpan.step (d : DigitSpan) (k : Nat) (h : test d.stop k = true) : DigitSpan := ⟨d.stop+k,by
 intro i r hi hb hr
 by_cases hx : i<d.stop
 · exact d.safe _ _ hi hx hr
 · exact soundTest h _ _ (by omega) hb hr⟩
private def ds48 : DigitSpan := ds0.step 48 (by decide +kernel)
private def ds96 : DigitSpan := ds48.step 48 (by decide +kernel)
private def ds144 : DigitSpan := ds96.step 48 (by decide +kernel)
private def ds192 : DigitSpan := ds144.step 48 (by decide +kernel)
private def ds240 : DigitSpan := ds192.step 48 (by decide +kernel)
private def ds288 : DigitSpan := ds240.step 48 (by decide +kernel)
private def ds336 : DigitSpan := ds288.step 48 (by decide +kernel)
private def ds384 : DigitSpan := ds336.step 48 (by decide +kernel)
private def ds432 : DigitSpan := ds384.step 48 (by decide +kernel)
private def ds480 : DigitSpan := ds432.step 48 (by decide +kernel)
private def ds528 : DigitSpan := ds480.step 48 (by decide +kernel)
private def ds576 : DigitSpan := ds528.step 48 (by decide +kernel)
private def ds624 : DigitSpan := ds576.step 48 (by decide +kernel)
private def ds672 : DigitSpan := ds624.step 48 (by decide +kernel)
private def ds720 : DigitSpan := ds672.step 48 (by decide +kernel)
private def ds768 : DigitSpan := ds720.step 48 (by decide +kernel)
private def ds816 : DigitSpan := ds768.step 48 (by decide +kernel)
private def ds864 : DigitSpan := ds816.step 48 (by decide +kernel)
private def ds912 : DigitSpan := ds864.step 48 (by decide +kernel)
private def ds960 : DigitSpan := ds912.step 48 (by decide +kernel)
private def ds1008 : DigitSpan := ds960.step 48 (by decide +kernel)
private def ds1056 : DigitSpan := ds1008.step 48 (by decide +kernel)
private def ds1104 : DigitSpan := ds1056.step 48 (by decide +kernel)
private def ds1152 : DigitSpan := ds1104.step 48 (by decide +kernel)
private def ds1200 : DigitSpan := ds1152.step 48 (by decide +kernel)
private def ds1248 : DigitSpan := ds1200.step 48 (by decide +kernel)
private def ds1296 : DigitSpan := ds1248.step 48 (by decide +kernel)
private def ds1344 : DigitSpan := ds1296.step 48 (by decide +kernel)
private def ds1392 : DigitSpan := ds1344.step 48 (by decide +kernel)
private def ds1440 : DigitSpan := ds1392.step 48 (by decide +kernel)
private def ds1488 : DigitSpan := ds1440.step 48 (by decide +kernel)
private def ds1536 : DigitSpan := ds1488.step 48 (by decide +kernel)
private def ds1584 : DigitSpan := ds1536.step 48 (by decide +kernel)
private def ds1632 : DigitSpan := ds1584.step 48 (by decide +kernel)
private def ds1680 : DigitSpan := ds1632.step 48 (by decide +kernel)
private def ds1728 : DigitSpan := ds1680.step 48 (by decide +kernel)
private def ds1776 : DigitSpan := ds1728.step 48 (by decide +kernel)
private def ds1824 : DigitSpan := ds1776.step 48 (by decide +kernel)
private def ds1872 : DigitSpan := ds1824.step 48 (by decide +kernel)
private def ds1896 : DigitSpan := ds1872.step 24 (by decide +kernel)
theorem adata (i r : ℕ) (hi : i<nWords) (hr : r<18) : dataDigit i r := ds1896.safe _ _ (by omega) hi hr
theorem alu {i j q r : ℕ} (hi : i<nWords) (hj : j<nWords) (hq : q≤64) (hr : r<18)
    (gate : (word j + coef*q + comp i) &&& flags = flags) :
    (digit (word i) r : ℤ) ≤ (digit (word j) r:ℤ)+scale r *((q:ℤ)-16) := by
  have a := adata i r hi hr; have b := adata j r hj hr
  obtain ⟨_,_,cm,cc,fl⟩ := a
  have sm (k : ℕ) (hk : k≤r) : digit (word j) k + digit coef k*q + digit (comp i) k < 1024 := by
    have h := adata i k hi (by omega); have h' := adata j k hj (by omega)
    obtain ⟨_,hc,_,co,_⟩ := h; have hw := h'.1; rw [co]; split <;> omega
  have ans := lanes_sound gate fl sm (digit (word i) r + digit coef r*16) (by omega)
  rw [cc] at ans; unfold scale; split_ifs at * <;> omega
abbrev costOK (h b : ℕ) := (aVal h b:ℤ) = B h b + R (h-1) b + 16 ∧ (lVal h b:ℤ) = L h b
theorem cost_values {h b : ℕ} (hh : 1≤h ∧ h≤8) (hb : b<2^(h+1)) : costOK h b := by
  have e : All 8 (fun j => All (2^(j+2)) (costOK (j+1))=true)=true := by decide +kernel
  have h1 := get e (x:=h-1) (by omega)
  rw [show h-1+1=h by omega,show h-1+2=h+1 by omega] at h1
  exact get h1 hb
theorem bound_ix (h b t z : ℕ) : ix h b t z<nWords := Nat.mod_lt _ (by decide)
end WagonTailProof
end
section
namespace WagonTailProof
open WagonTail WagonGeom WagonEnd WagonMask WagonBoundary WagonCore WagonMiddle WagonKilo WagonPrices
theorem step {h b a c z r : ℕ} (hh : 1≤h ∧ h≤8) (hb : b<2^(h+1)) (hc : c<2^h)
    (hz : z<count h) (hr : r<18) (legal : need h a b &&& cover c = need h a b)
    (rect : Rect h 0 (2^(h+1))) :
    table h b (need h a b) z r ≤ scale r*(B h b+L h c+R (h-1) b) +
      table (h-1) c (need (h-1) b c) (push h b z) r := by
  have ha := Nat.mod_lt a (Nat.two_pow_pos (h+1))
  have h2 : c<2^(h+1) := by rw [pow_succ]; omega
  have e1 := (Bool.and_eq_true_iff.mp (rect b (a%2^(h+1)) (by omega) (by omega) ha)).1
  have e2 := (Bool.and_eq_true_iff.mp (rect b c (by omega) (by omega) h2)).2
  have hl : need h a b ∈ ts h b := by
    have hm := List.contains_iff_mem.mp e1
    change need h (a%2^(h+1)) b ∈ _ at hm; rwa [WagonStrip.truncate_need] at hm
  simp only [Nat.not_le.mpr hc,decide_false,Bool.false_or,Bool.and_eq_true] at e2
  have et := List.all_eq_true.mp e2.2 _ hl
  change ((need h a b &&& cover c != need h a b) || _) = true at et
  simp only [legal,bne_self_eq_false,Bool.false_or] at et
  have eg := List.all_eq_true.mp et z (List.mem_range.mpr hz)
  have el := alu (bound_ix _ _ _ _) (bound_ix _ _ _ _) (of_decide_eq_true e2.1) hr (eq_of_beq eg)
  have ab := (cost_values hh hb).1; have lc := (cost_values hh h2).2
  simp only [show T = need from rfl] at el
  unfold table; push_cast at el; rw [ab,lc] at el
  unfold scale at *; split_ifs at * <;> linarith
end WagonTailProof
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
namespace WagonTailCuts
open WagonTail WagonTailProof WagonGeom WagonEnd WagonMask WagonBoundary WagonCore WagonMiddle WagonPrices
def j0 (r : ℕ) := (res r+5)%7 
abbrev cutOK (b t r : ℕ) := target r ≤ phi lab base r (j0 r) (b,t) + scale r*(lVal 8 b:ℤ) + table 8 b t 0 r
def cutBlock (lo k : ℕ) := (List.range k).all fun i => (ts 8 (lo+i)).all fun t => All 18 (cutOK (lo+i) t)
theorem cutTable {b t r : ℕ} (hb : b<512) (ht : t∈ts 8 b) (hr : r<18) : cutOK b t r := by
  have read {lo k : ℕ} (e : cutBlock lo k=true) (h1 : lo≤b) (h2 : b<lo+k) : cutOK b t r := by
    have i := List.all_eq_true.mp e (b-lo) (List.mem_range.mpr (by omega)); rw [Nat.add_sub_of_le h1] at i
    exact get (List.all_eq_true.mp i t ht) hr
  by_cases h0 : b<32
  · exact read (lo:=0) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h1 : b<64
  · exact read (lo:=32) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h2 : b<96
  · exact read (lo:=64) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h3 : b<128
  · exact read (lo:=96) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h4 : b<160
  · exact read (lo:=128) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h5 : b<192
  · exact read (lo:=160) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h6 : b<224
  · exact read (lo:=192) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h7 : b<256
  · exact read (lo:=224) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h8 : b<288
  · exact read (lo:=256) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h9 : b<320
  · exact read (lo:=288) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h10 : b<352
  · exact read (lo:=320) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h11 : b<384
  · exact read (lo:=352) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h12 : b<416
  · exact read (lo:=384) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h13 : b<448
  · exact read (lo:=416) (k:=32) (by decide +kernel) (by omega) (by omega)
  by_cases h14 : b<480
  · exact read (lo:=448) (k:=32) (by decide +kernel) (by omega) (by omega)
  exact read (lo:=480) (k:=32) (by decide +kernel) (by omega) (by omega)
abbrev footOK (b z r : ℕ) := table 0 b 0 z r ≤ right r (push 0 b z)
theorem foot {b z r : ℕ} (hb : b<2) (hz : z<count 0) (hr : r<18) : footOK b z r := by
  have e : All 2 (fun b => All (count 0) (fun z => All 18 (footOK b z)=true)=true)=true := by decide +kernel
  exact get (get (get e hb) hz) hr
end WagonTailCuts
end
section
namespace WagonRight
open WagonTail WagonTailProof WagonTailCuts WagonGeom WagonEnd WagonMask WagonStrip WagonBoundary WagonCore WagonMiddle WagonPrices Finset
def accum (m : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => push (8-k) (m k) (accum m k)
theorem tag_bound (m : ℕ → ℕ) {k : ℕ} (hk : k≤8) : accum m k < count (8-k) := by
  induction k with
  | zero => change 0<1; decide
  | succ k ih =>
    have hi := ih (by omega); have h : 1≤8-k ∧ 8-k≤8 := by omega
    have kl : k≤7 := by omega
    have eq : count (8-k) * 2^width (8-k) = count (8-(k+1)) := by interval_cases k <;> decide
    rw [←eq,accum,push]
    calc
      _ < (accum m k+1)*2^width (8-k) := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _
      _ ≤ _ := Nat.mul_le_mul_right _ hi
def bit (b i : ℕ) := if b.testBit i then 1 else 0
def obsVal (h b : ℕ) := match h with
 | 0 => bit b 0
 | 1 => bit b 0 + 2*bit b 1
 | 2 => bit b 1 + 2*bit b 2
 | 3 => bit b 2 + 2*bit b 3
 | 4 => bit b 3
 | 5 => bit b 5
 | _ => 0
theorem pushed (h b z : ℕ) (hh : h≤8) (hb : b<512) : push h b z = z*2^width h + obsVal h b := by
  have e : ∀ i : Fin 9, ∀ a : Fin 512, (a.val >>> offset i.val)%2^width i.val = obsVal i.val a.val := by decide +kernel
  exact congrArg (_ + ·) (e ⟨h,by omega⟩ ⟨b,hb⟩)
set_option maxHeartbeats 2000000 in
theorem decoded {m : ℕ → ℕ} (hb : ∀ k≤8, m k<512) {x : ℕ} (hx : 5≤x) :
    push 0 (m 8) (accum m 8) = finish x m := by
  have hu (i : Fin 9) : U i≤x := by
    have le : U i≤5 := by fin_cases i <;> decide
    omega
  simp only [finish,sig,hu,true_and]
  simp [accum,pushed _ _ _ (by decide : 0≤8) (hb 8 (by decide)),Fin.sum_univ_succ,U,V,Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp only [pushed _ _ _ (by decide : 1≤8) (hb 7 (by decide)),pushed _ _ _ (by decide : 2≤8) (hb 6 (by decide)),
    pushed _ _ _ (by decide : 3≤8) (hb 5 (by decide)),pushed _ _ _ (by decide : 4≤8) (hb 4 (by decide)),
    pushed _ _ _ (by decide : 5≤8) (hb 3 (by decide)),pushed _ _ _ (by decide : 6≤8) (hb 2 (by decide)),
    pushed _ _ _ (by decide : 7≤8) (hb 1 (by decide)),pushed _ _ _ (by decide : 8≤8) (hb 0 (by decide))]
  norm_num [width,obsVal]
  have wk (p : Prop) [Decidable p] (q : ℕ) : (if p then q else 0) = (if p then 1 else 0)*q := by split <;> simp
  unfold bit
  simp only [Nat.testBit_zero,decide_eq_true_eq]
  rw [wk _ 2, wk _ 4, wk _ 8, wk _ 16, wk _ 32, wk _ 64, wk _ 128, wk _ 256]
  ring
theorem right_from_blocks (blocks : ∀ h, 1≤h → h≤8 → Rect h 0 (2^(h+1)))
    {n r : ℕ} {D : Finset Pt} (hd : Dominates n D) (hn : 22≤n) (hr : r<18) (residue : n%7=res r) :
    target r ≤ phi lab base r (cut n) (st D (cut n)) + scale r*tailCost (tm n D) + right r (finish (cut n) (tm n D)) := by
  let m := tm n D
  have bnd (k : ℕ) (hk : k≤8) := tm_lt D (show 19≤n by omega) hk
  have sml (k : ℕ) (hk : k≤8) : m k<512 := by
    have le := bnd k hk; apply lt_of_lt_of_le le; change 2^_ ≤ 2^9; apply Nat.pow_le_pow_right (by decide); omega
  let w := fun k => table (8-k) (m k) (need (8-k) (prev n D k) (m k)) (accum m k) r
  have trace (k : ℕ) (hk : k≤8) : w 0 ≤ scale r * (∑ j ∈ range k, unitCost j (m j) (m (j+1))) + w k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : k<8 := by omega
      have hh1 : 1≤8-k ∧ 8-k≤8 := by omega
      have hc := bnd (k+1) hk; rw [show 8-(k+1)+1=8-k by omega] at hc
      have t := step hh1 (bnd k (by omega)) hc (tag_bound m (show k≤8 by omega)) hr (end_edge hd (by omega) hh).1 (blocks _ hh1.1 hh1.2)
      have aux : w k ≤ scale r * unitCost k (m k) (m (k+1)) + w (k+1) := by
        simpa only [w,unitCost,accum,prev_succ,show 8-k-1=7-k by omega,show 8-(k+1)=7-k by omega,m] using t
      rw [sum_range_succ,mul_add]; linarith [ih (by omega)]
  have footok := foot (bnd 8 (by decide)) (tag_bound m (show 8≤8 by decide)) hr
  have foot' : w 8 ≤ right r (finish (cut n) m) := by
    rw [←decoded sml (show 5≤cut n by unfold cut; omega)]
    simpa only [w,show 8-8=0 by decide,show ∀ x y, need 0 x y = 0 from fun x y => by simp [need]] using footok
  let b := m 0; let a := prev n D 0
  have hm := (Bool.and_eq_true_iff.mp (blocks 8 (by decide) (by decide) b (a%512) (by omega) (by simpa [b] using sml 0 (by decide)) (Nat.mod_lt _ (by decide)))).1
  have ht : need 8 a b ∈ ts 8 b := by
    have ht := List.contains_iff_mem.mp hm; change need 8 (a%2^(8+1)) b ∈ _ at ht; rwa [truncate_need] at ht
  have ct := cutTable (sml 0 (by decide)) ht hr
  have ph : phi lab base r (cut n) (st D (cut n)) = phi lab base r (j0 r) (b,need 8 a b) := by
    have ej : cut n%7 = j0 r%7 := by unfold cut j0; omega
    simp only [phi,idx,ej,b,a,m,tm_full (n:=n) D (by omega),prev_full (n:=n) D (by omega),st]
  rw [ph]; change target r ≤ _ + scale r*(L 8 b+_) + _
  change target r ≤ phi lab base r (j0 r) (b,need 8 a b) + scale r*(lVal 8 b:ℤ) + w 0 at ct
  rw [(cost_values (h:=8) (by decide) (sml 0 (by decide))).2] at ct
  rw [mul_add]; linarith [trace 8 (by decide)]
end WagonRight
end
section
namespace WagonCycle
open WagonTail WagonRight WagonTailCuts WagonGeom WagonEnd WagonMask WagonStrip WagonFrame WagonBoundary WagonCore WagonMiddle WagonPrices
def sign (n : ℕ) (D : Finset Pt) := start (cut n) (fm D)
noncomputable def side (n : ℕ) (D : Finset Pt) := stripCharge n D 0 - (n-8 : ℕ)
def Blocks := ∀ h, 1≤h → h≤8 → Rect h 0 (2^(h+1))
theorem side_record (bl : Blocks) {n r : ℕ} {D : Finset Pt} (hd : Dominates n D)
    (hn : 22≤n) (hr : r<18) (residue : n%7=res r) (sd : Seed r) :
    target r ≤ scale r*side n D + left r (sign n D) + right r (sign n (turned n D)) := by
  have h6 : 6≤cut n := by unfold cut; omega
  have eq : start (cut n) (fm D) = start 6 (fm D) := by
    unfold start sig; apply Finset.sum_congr rfl; intro i _; have h : U i≤5 := by fin_cases i <;> decide
    simp [show U i≤cut n by omega,show U i≤6 by omega]
  have init := sd (fm D) (real_start hd (by omega)); rw [same_front hd.1 (by omega),same_state hd.1] at init
  have gain := middle_gain hd hr (cut n-6) (by unfold cut; omega)
  rw [show 6+(cut n-6)=cut n by omega] at gain
  have final := right_from_blocks bl hd hn hr residue
  rw [same_corner D (by omega)] at final
  unfold side; rw [cut_identity hd (by omega),mul_add]
  unfold sign; rw [eq]; unfold scale at *; split_ifs at * <;> linarith
theorem period {n : ℕ} (hn : 14≤n) : budget (n+7) = budget n := by
  have pos : 23≤n*n+7*n := by nlinarith
  have E : (n+7)*(n+7)+7*(n+7)-23 = n*n+7*n-23+14*(n+7) := by
    have H : (n+7)*(n+7)+7*(n+7) = n*n+7*n+14*(n+7) := by ring
    rw [H]; omega
  have N : (n+7)*(n+7+1) = n*(n+1)+2*(7*n+28) := by ring
  simp only [budget,claimed,E,N,Nat.add_mul_div_left,show 0<14 by decide,show 0<2 by decide,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
theorem budget_value {n : ℕ} (hn : 22≤n) : budget n+1 = ([4,0,2,3,3,2,0] : List ℤ)[n%7]! := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<29
    · interval_cases n <;> decide
    · have he : n-7+7=n := by omega
      have p := period (n:=n-7) (by omega); rw [he] at p; rw [p,ih (n-7) (by omega) (by omega)]
      congr 1; omega
private theorem zeroGlue (h s t u : ℕ) (hc : h<4) (he : color s=h) (X Y Z : ℤ)
    (a : target (6+3*h) ≤ scale (6+3*h)*X + left (6+3*h) s + right (6+3*h) t)
    (b : target (7+3*h) ≤ scale (7+3*h)*Y + left (7+3*h) t + right (7+3*h) u)
    (c : target (8+3*h) ≤ scale (8+3*h)*Z + left (8+3*h) u + right (8+3*h) s) : 4 ≤ X+Y+Z := by
  interval_cases h <;> norm_num [target,scale,left,right,anchor,he] at a b c <;> linarith
private theorem uniformTarget (q : ℕ) (hq : q<7) (hz : q≠0) : target (q-1)=([4,0,2,3,3,2,0]:List ℤ)[q]! := by interval_cases q <;> first | contradiction | decide
theorem lower {n : ℕ} {D : Finset Pt} (bl : Blocks) (sd : ∀ r<18, Seed r) (hd : Dominates n D) (hn : 22≤n) : claimed n ≤ D.card := by
  let E := turned n D; let F := turned n E
  have he := dominates_turned hd; have hf := dominates_turned he
  have endF : turned n F=D := turned_three n D
  have edge {r : ℕ} (hr : r<18) (residue : n%7=res r) := side_record bl hd hn hr residue (sd r hr)
  have edgeE {r : ℕ} (hr : r<18) (residue : n%7=res r) := side_record bl he hn hr residue (sd r hr)
  have edgeF {r : ℕ} (hr : r<18) (residue : n%7=res r) := side_record bl hf hn hr residue (sd r hr)
  by_contra! small
  have budget' : side n D + side n E + side n F ≤ budget n := by
    have z := counterexample_budget hd small
    simp only [side,F,E,side_turn0,side_turn1]; have e : ((n-8:ℕ):ℤ) = (n:ℤ)-8 := by omega
    rw [e]; linarith
  have val := budget_value hn
  let s := sign n D; let t := sign n E; let u := sign n F
  have cyc (r : ℕ) (hr : r<18) (residue : n%7=res r) :
      target r ≤ scale r*side n D + left r s + right r t ∧
      target r ≤ scale r*side n E + left r t + right r u ∧
      target r ≤ scale r*side n F + left r u + right r s := by
    have f := edgeF hr residue
    change target r ≤ scale r*side n F + left r u + right r (sign n (turned n F)) at f
    rw [endF] at f; exact ⟨edge hr residue,edgeE hr residue,f⟩
  let rem := n%7; have hrm : rem<7 := Nat.mod_lt _ (by decide)
  by_cases zero : rem=0
  · let col := color s; have hc : col<4 := Nat.mod_lt _ (by decide)
    have er (q : ℕ) (hq : 6≤q) : n%7=res q := by simpa only [res,if_neg (by omega : ¬q<6)] using zero
    have r0 := (cyc (6+3*col) (by omega) (er _ (by omega))).1
    have r1 := (cyc (7+3*col) (by omega) (er _ (by omega))).2.1
    have r2 := (cyc (8+3*col) (by omega) (er _ (by omega))).2.2
    have g := zeroGlue col s t u hc rfl _ _ _ r0 r1 r2
    change n%7=0 at zero; rw [zero] at val; norm_num at val; omega
  · have h : target (rem-1)=budget n+1 := (uniformTarget rem hrm zero).trans val.symm
    have e := cyc (rem-1) (by omega) (by change rem=res (rem-1); simp [res,show rem-1<6 by omega]; omega)
    obtain ⟨a,b,c⟩ := e; rw [h] at a b c
    simp only [left,right,scale,show rem-1<6 by omega,if_true] at a b c; linarith
end WagonCycle
end
section
namespace WagonLarge
open WagonTail WagonCycle WagonGeom WagonBoundary WagonPrices WagonStrip WagonFrame WagonEnd WagonRight WagonMiddle WagonCore
theorem blocks : Blocks := by
  intro h h1 h2; interval_cases h
  · exact b_1_0_4
  · exact b_2_0_8
  · exact b_3_0_16
  · exact b_4_0_32
  · exact b_5_0_64
  · exact b_6_0_128
  · exact b_7_0_256
  · exact b_8_0_512
theorem actual_right {n r : ℕ} {D : Finset Pt} (hd : Dominates n D) (hn : 22≤n) (hr : r<18) (he : n%7=res r) :
    target r ≤ phi lab base r (cut n) (st D (cut n)) + scale r*tailCost (tm n D) + right r (finish (cut n) (tm n D)) := right_from_blocks blocks hd hn hr he
theorem large_lower (sd : ∀ r<18, Seed r) {n : ℕ} {D : Finset Pt} (hd : Dominates n D) (hn : 22≤n) : claimed n ≤ D.card := lower blocks sd hd hn
theorem uniform_lower {r : ℕ} (hr : r<6) (sd : Seed r) {n : ℕ} {D : Finset Pt} (hn : 22≤n) (hd : Dominates n D) (hnr : n%7=r+1) : claimed n≤D.card := by
  let E := turned n D; let F := turned n E; have he := dominates_turned hd; have hf := dominates_turned he
  have e : n%7=res r := by simpa only [res,hr,if_true] using hnr
  have a := side_record blocks hd hn (by omega) e sd; have b := side_record blocks he hn (by omega) e sd; have c := side_record blocks hf hn (by omega) e sd
  rw [turned_three] at c
  have hval : target r = budget n + 1 := by
    have h := budget_value hn; rw [hnr] at h; interval_cases r <;> norm_num [target] at h ⊢ <;> omega
  simp only [scale,left,right,hr,if_true,hval] at a b c
  by_contra! bad; have z := counterexample_budget hd bad
  have castsub : ((n-8:ℕ):ℤ) = (n:ℤ)-8 := by omega
  simp only [side,side_turn0,side_turn1,castsub] at a b c; linarith
end WagonLarge
end
section
namespace WagonPrimal
open WagonGeom WagonSmall WagonGF Finset
def pts (n : ℕ) : List Pt :=
 let w := ([1,0x200,0x200,0x42a00,0x8a00400,0x8f02e01,0x251148600400,0x4ca3c158140400,0x9e4a03f148680801,0x28d32950563c0d8640601,0x5407a321547e290e0680801,0x2b5469f0ca54218ac78090d0100400,0xb2542903c19cac3e1e0c05a0a038100400,0x2dc5b281227b32960ac401e0a83e1d0d8140400,0xbc592b850a40fe793415ca0461f8b83a180b0501807,0x3056e32d4aa250200fa67329608e421e8b03c1c0a0340c03,0x18cbc1beca5d2d14a8f401e4d45b2a1448a2f160a444200501c0801,0xcb20cf070b2d6aa85328120813d1acc85c2a9187e301488c421a058240801,0x6811b82b89c0dd5bad150a647208fa7836174aa532390c7a311208834180a0301203,0x3549746212f371b759cb85a2a54493421f4f26e33960a24b24908662c148883a110601c0801,0x1b450a591c833d9e0e068b2976b452a612c8f401e4d45f2e96ca851228bc58291309044200501c0801] : List ℕ)[n]?.getD 1
 (List.range (w.log2/9)).map fun j => let v := (w >>> (9*j)) % 512; (↑(v/20),↑(v%20))
end WagonPrimal
end
set_option maxRecDepth 25000 in
set_option maxHeartbeats 1000000 in
section
namespace WagonPrimal
open WagonGeom WagonSmall WagonGF Finset
def choiceSet (n : ℕ) := (pts n).toFinset
private def ring (p : Pt) : List Pt :=
  [p,(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1),(p.1+1,p.2-1),(p.1-1,p.2+1)]
private def code (v : Pt) := 32*v.1.toNat+v.2.toNat
private def word : List Pt → ℕ
  | [] => 0
  | v::vs => (if 0≤v.1 ∧ 0≤v.2 ∧ v.2<32 then 2^(code v) else 0) ||| word vs
private theorem word_mem (vs : List Pt) (v : Pt) (hv : 0≤v.1 ∧ 0≤v.2 ∧ v.2<32)
    (h : (word vs).testBit (code v)=true) : v∈vs := by
  induction vs with
  | nil => simp [word] at h
  | cons u us ih =>
    rw [word,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i hu
        simp only [Nat.testBit_two_pow,decide_eq_true_eq,code] at h
        have a : u.1=v.1 := by omega
        have b : u.2=v.2 := by omega
        exact List.mem_cons.mpr (.inl (Prod.ext a.symm b.symm))
      · simp at h
    · exact List.mem_cons.mpr (.inr (ih h))
private def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => (2^(n+1)-1) ||| (tri n <<< 32)
private theorem tri_hit {n : ℕ} (x y : ℕ) (h : x+y<n) : (tri n).testBit (32*x+y)=true := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [tri,Nat.testBit_or,Bool.or_eq_true]
    cases x with
    | zero => left; simpa [Nat.testBit_two_pow_sub_one] using h
    | succ x => right; rw [Nat.testBit_shiftLeft]; have he : 32*(x+1)+y-32=32*x+y := by omega
                simp [he,show 32≤32*(x+1)+y by omega,ih x (by omega)]
private def pass (n : ℕ) :=
  ((pts n).all fun v => decide (0≤v.1 ∧ 0≤v.2 ∧ v.1+v.2<n)) &&
  ((word ((pts n).flatMap ring) &&& tri n) == tri n) && decide (((choiceSet n).card:ℤ)=value n)
private theorem pass_ok {n : ℕ} (hx : n≤20) (h : pass n=true) : Dominates n (choiceSet n) ∧ ((choiceSet n).card:ℤ)=value n := by
  simp only [pass,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨dominates_iff.mpr ⟨?_,?_⟩,h.2⟩
  · rintro ⟨x,y⟩ hp; apply mem_board.mpr; exact h.1.1 _ (List.mem_toFinset.mp hp)
  · rintro ⟨x,y⟩ hv; rw [mem_board] at hv
    have hit := congrArg (fun k : ℕ => k.testBit (32*x.toNat+y.toNat)) h.1.2
    rw [Nat.testBit_and,tri_hit _ _ (by omega),Bool.and_true] at hit
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp (word_mem _ (x,y) (by change 0≤x ∧ 0≤y ∧ y<32; omega) hit)
    exact ⟨p,List.mem_toFinset.mpr hp,by simpa [near,ring] using hm⟩
theorem small_upper {n : ℕ} (hn : 1≤n) (hx : n≤20) : Dominates n (choiceSet n) ∧ ((choiceSet n).card:ℤ) = value n := by
  apply pass_ok hx
  interval_cases n <;> decide +kernel
theorem all_upper {n : ℕ} (hn : 1≤n) : ∃ D : Finset Pt, Dominates n D ∧ (D.card:ℤ)=value n := by
  by_cases h : n≤20
  · exact ⟨_,small_upper hn h⟩
  · obtain ⟨D,hd,eq⟩ := WagonConstruct.upper (n:=n) (by omega)
    exact ⟨D,hd,by simp [eq,value,show ¬n<14 by omega]⟩
end WagonPrimal
end
section
namespace WagonRoot
open WagonGeom WagonGF WagonBoundary WagonLarge WagonPrimal
noncomputable section
private theorem exists_dom (n : ℕ) : ∃ k : ℕ, ∃ S : Finset Pt, Dominates n S ∧ S.card=k := by
  cases n with
  | zero => refine ⟨0,∅,?_,by simp⟩; apply dominates_iff.mpr; simp [board]
  | succ n => obtain ⟨S,hd,_⟩ := all_upper (n:=n+1) (by omega); exact ⟨S.card,S,hd,rfl⟩
noncomputable def gamma (n : ℕ) : ℕ := by classical exact Nat.find (exists_dom n)
theorem attained (n : ℕ) : ∃ S : Finset Pt, Dominates n S ∧ S.card=gamma n := by
  classical
  exact Nat.find_spec (exists_dom n)
theorem le_card {n : ℕ} {S : Finset Pt} (hd : Dominates n S) : gamma n≤S.card := by
  classical
  exact Nat.find_min' (exists_dom n) ⟨S,hd,rfl⟩
theorem from_lower (small : ∀ n, 1≤n → n≤21 → ∀ S : Finset Pt, Dominates n S → value n ≤ (S.card:ℤ))
    (lefts : ∀ r<18, Seed r) (n : ℕ) : (gamma n:ℤ)=value n := by
  by_cases hz : n=0
  · subst n; have hd : Dominates 0 ∅ := by apply dominates_iff.mpr; simp [board]
    have le := le_card hd; simp at le; rw [le]; decide
  obtain ⟨S,hd,eq⟩ := attained n
  obtain ⟨U,hu,cu⟩ := all_upper (n:=n) (by omega); have le := le_card hu
  by_cases h : n≤21
  · have lo := small n (by omega) h S hd; omega
  · have lo := large_lower lefts hd (by omega); simp only [value,if_neg (by omega : ¬n<14)] at *; omega
theorem series_of_values (h : ∀ n, (gamma n:ℤ)=value n) :
    ((PowerSeries.X:PowerSeries ℤ)-1)^2*(PowerSeries.X^7-1)*PowerSeries.mk (fun n => (gamma n:ℤ)) = numerator PowerSeries.X := by
  rw [funext h]; exact generating_function
end
end WagonRoot
end
section
namespace WagonPrefix
open WagonGeom WagonGF WagonRoot
theorem small (n : ℕ) (hn : 1≤n) (hx : n≤21) (S : Finset Pt) (hd : Dominates n S) : value n ≤ (S.card:ℤ) := by
  interval_cases n
  · have h := WagonLP01.lower S hd; rw [show value 1 = 1 by decide]; exact_mod_cast h
  · have h := WagonLP02.lower S hd; rw [show value 2 = 1 by decide]; exact_mod_cast h
  · have h := WagonLP03.lower S hd; rw [show value 3 = 2 by decide]; exact_mod_cast h
  · have h := WagonLP04.lower S hd; rw [show value 4 = 3 by decide]; exact_mod_cast h
  · have h := WagonLP05.lower S hd; rw [show value 5 = 3 by decide]; exact_mod_cast h
  · have h := WagonLP06.lower S hd; rw [show value 6 = 5 by decide]; exact_mod_cast h
  · have h := WagonLP07.lower S hd; rw [show value 7 = 6 by decide]; exact_mod_cast h
  · have h := WagonLP08.lower S hd; rw [show value 8 = 7 by decide]; exact_mod_cast h
  · have h := WagonLP09.lower S hd; rw [show value 9 = 9 by decide]; exact_mod_cast h
  · have h := WagonLP10.lower S hd; rw [show value 10 = 10 by decide]; exact_mod_cast h
  · have h := WagonLP11.lower S hd; rw [show value 11 = 13 by decide]; exact_mod_cast h
  · have h := WagonLP12.lower S hd; rw [show value 12 = 15 by decide]; exact_mod_cast h
  · have h := WagonLP13.lower S hd; rw [show value 13 = 17 by decide]; exact_mod_cast h
  · have h := WagonLP14.lower S hd; rw [show value 14 = 19 by decide]; exact_mod_cast h
  · have h := WagonLP15.lower S hd; rw [show value 15 = 21 by decide]; exact_mod_cast h
  · have h := WagonLP16.lower S hd; rw [show value 16 = 24 by decide]; exact_mod_cast h
  · have h := WagonLP17.lower S hd; rw [show value 17 = 27 by decide]; exact_mod_cast h
  · have h := WagonLP18.lower S hd; rw [show value 18 = 30 by decide]; exact_mod_cast h
  · have h := WagonLP19.lower S hd; rw [show value 19 = 33 by decide]; exact_mod_cast h
  · have h := WagonLP20.lower S hd; rw [show value 20 = 36 by decide]; exact_mod_cast h
  · have h := WagonLP21.lower S hd; rw [show value 21 = 40 by decide]; exact_mod_cast h
theorem exact_small {n : ℕ} (hn : 1≤n) (hx : n≤21) : (gamma n:ℤ)=value n := by
  obtain ⟨S,hd,eq⟩ := attained n
  obtain ⟨U,hu,cu⟩ := WagonPrimal.all_upper hn
  have lo := small n hn hx S hd
  have hi := le_card hu
  omega
end WagonPrefix
end
section
namespace WagonTriangle
open WagonGeom WagonGF WagonRoot
noncomputable section
abbrev Cell (n : ℕ) := {v : ℕ × ℕ × ℕ // v.1+v.2.1+v.2.2+1=n}
def distance {n : ℕ} (u v : Cell n) : ℤ :=
  |(u.1.1:ℤ)-v.1.1| + |(u.1.2.1:ℤ)-v.1.2.1| + |(u.1.2.2:ℤ)-v.1.2.2|
def triangle (n : ℕ) : SimpleGraph (Cell n) where
  Adj u v := distance u v = 2
  symm := ⟨fun u v h => by simpa only [distance,abs_sub_comm] using h⟩
  loopless := ⟨fun u => by simp [distance]⟩
def Ordinary {n : ℕ} (S : Finset (Cell n)) := ∀ v : Cell n, ∃ u ∈ S, u=v ∨ (triangle n).Adj u v
def point {n : ℕ} : Cell n ↪ Pt where
  toFun v := (v.1.1,v.1.2.1)
  inj' := by rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨x,y,z⟩,g⟩ e; change a+b+c+1=n at h; change x+y+z+1=n at g; change ((a:ℤ),(b:ℤ))=((x:ℤ),(y:ℤ)) at e; simp at e ⊢; omega
theorem point_on {n : ℕ} (v : Cell n) : point v ∈ board n := by
  rcases v with ⟨⟨a,b,c⟩,h⟩; change a+b+c+1=n at h; apply mem_board.mpr; change 0≤(a:ℤ) ∧ 0≤(b:ℤ) ∧ (a:ℤ)+b<n; omega
def triple {n : ℕ} (p : Pt) (hp : p∈board n) : Cell n :=
  ⟨(p.1.toNat,p.2.toNat,n-1-p.1.toNat-p.2.toNat),by rcases p with ⟨x,y⟩; rw [mem_board] at hp; simp; omega⟩
@[simp] theorem point_triple {n : ℕ} (p : Pt) (hp : p∈board n) : point (triple p hp) = p := by
  rcases p with ⟨x,y⟩; have H := mem_board.mp hp; change ((x.toNat:ℤ),(y.toNat:ℤ))=(x,y); rw [Int.toNat_of_nonneg H.1,Int.toNat_of_nonneg H.2.1]
private theorem hex (x y z : ℤ) (s : x+y+z=0) :
 (x=0 ∧ y=0 ∨ x=1 ∧ y=0 ∨ x=(-1) ∧ y=0 ∨ x=0 ∧ y=1 ∨ x=0 ∧ y=(-1) ∨ x=1 ∧ y=(-1) ∨ x=(-1) ∧ y=1) ↔ x=0 ∧ y=0 ∨ |x|+|y|+|z|=2 := by
  simp only [abs_eq_max_neg]; omega
theorem near_eq {n : ℕ} (u v : Cell n) : near (point u) (point v) ↔ u=v ∨ (triangle n).Adj u v := by
  rcases u with ⟨⟨a,b,c⟩,h⟩; rcases v with ⟨⟨x,y,z⟩,g⟩
  change near _ _ ↔ _ ∨ distance _ _ = 2
  change a+b+c+1=n at h; change x+y+z+1=n at g
  have v := hex ((a:ℤ)-x) ((b:ℤ)-y) ((c:ℤ)-z) (by omega)
  change near ((a:ℤ),(b:ℤ)) ((x:ℤ),(y:ℤ)) ↔ _ ∨ |(a:ℤ)-x|+|(b:ℤ)-y|+|(c:ℤ)-z|=2
  have same : (⟨(a,b,c),h⟩:Cell n)=⟨(x,y,z),g⟩ ↔ (a:ℤ)-x=0 ∧ (b:ℤ)-y=0 := by simp only [Subtype.ext_iff, Prod.mk.injEq]; omega
  rw [same,←v]; simp only [near,Prod.mk.injEq]; apply or_congr <;> omega
theorem projected {n : ℕ} (S : Finset (Cell n)) : Dominates n (S.map point) ↔ Ordinary S := by
  rw [dominates_iff]; constructor
  · intro hd v; obtain ⟨_,hu,hv⟩ := hd.2 _ (point_on v); obtain ⟨u,us,rfl⟩ := Finset.mem_map.mp hu; exact ⟨u,us,(near_eq u v).mp hv⟩
  · intro hd; refine ⟨?_,?_⟩
    · intro p hp; obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hp; exact point_on u
    · intro v hv; obtain ⟨u,hu,h⟩ := hd (triple v hv); exact ⟨point u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,by simpa only [point_triple] using (near_eq _ _).mpr h⟩
theorem lift_placement {n : ℕ} {D : Finset Pt} (hd : Dominates n D) : ∃ S : Finset (Cell n), Ordinary S ∧ S.card=D.card := by
  let S := D.preimage (point (n:=n)) point.injective.injOn
  have e : S.map point = D := by
    apply Finset.coe_injective
    rw [Finset.coe_map,Finset.coe_preimage,Set.image_preimage_eq_iff]
    exact fun p hp => ⟨triple p (hd.1 hp),point_triple _ _⟩
  exact ⟨S,(projected S).mp (e.symm ▸ hd),by rw [←e,Finset.card_map]⟩
theorem minimum (n : ℕ) : (∃ S : Finset (Cell n), Ordinary S ∧ S.card=gamma n) ∧ (∀ S : Finset (Cell n), Ordinary S → gamma n≤S.card) := by
  obtain ⟨D,hd,eq⟩ := attained n; obtain ⟨S,hs,c⟩ := lift_placement hd
  exact ⟨⟨S,hs,c.trans eq⟩,fun T h => by simpa using le_card ((projected T).mpr h)⟩
open PowerSeries
open scoped PowerSeries
noncomputable def num (x : ℤ⟦X⟧) := x^22-x^21-x^19+2*x^18-x^17-x^14+2*x^13-2*x^11+2*x^10-2*x^9+x^8+x^7-2*x^6+x^5-x^3+x^2-x
noncomputable def den (x : ℤ⟦X⟧) := x^9-2*x^8+x^7-x^2+2*x-1
theorem quotient (h : ∀ n, (gamma n:ℤ)=value n) :
    mk (fun n => (gamma n:ℤ)) = num X * invOfUnit (den X) (-1) := by
  have h0 : constantCoeff (den (X:ℤ⟦X⟧)) = ((-1:ℤˣ):ℤ) := by simp [den]
  have den_id : den (X:ℤ⟦X⟧)=(X-1)^2*(X^7-1) := by unfold den; ring
  have num_id : num (X:ℤ⟦X⟧)=numerator X := by unfold num numerator; ring
  have f := series_of_values h; rw [←den_id,←num_id] at f
  rw [←f,mul_comm (den X),mul_assoc,mul_invOfUnit _ _ h0,mul_one]
end
end WagonTriangle
end
section
namespace WagonClosure
open WagonGeom WagonBoundary WagonGF WagonRoot WagonTriangle
open PowerSeries
open scoped PowerSeries
theorem value_of_left (seeds : ∀ r<18, Seed r) (n : ℕ) : (gamma n:ℤ)=value n :=
  from_lower WagonPrefix.small seeds n
theorem formula_of_left (seeds : ∀ r<18, Seed r) (n : ℕ) (hn : 14≤n) :
    gamma n=(n^2+7*n-23)/14 := by
  have z := value_of_left seeds n; rw [value,if_neg (by omega),claimed] at z; simpa [pow_two] using (Int.ofNat_inj.mp z)
theorem graph_of_left (seeds : ∀ r<18, Seed r) {n : ℕ} (hn : 14≤n) :
  (∃ S : Finset (Cell n), Ordinary S ∧ S.card=(n^2+7*n-23)/14) ∧
    ∀ S : Finset (Cell n), Ordinary S → (n^2+7*n-23)/14 ≤ S.card :=
  formula_of_left seeds n hn ▸ minimum n
theorem series_of_left (seeds : ∀ r<18, Seed r) :
    mk (fun n => (gamma n:ℤ))=num X * invOfUnit (den X) (-1) := quotient (value_of_left seeds)
end WagonClosure
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
namespace WagonLeft
open WagonBoundary WagonMask WagonCore WagonMiddle WagonProfiles
theorem gain {r j : ℕ} (hr : r<18) {m : ℕ → ℕ} (hm : Admissible 6 m) (hj : j<6) :
    phi lab base r (j+1) (state m (j+1)) ≤ phi lab base r j (state m j) + WagonPrices.scale r * Q 8 (m j) := by
  have ha : incoming m j < 512 := by cases j <;> simp [incoming]; apply hm.1; omega
  let a : Fin 512 := ⟨_,ha⟩
  let b : Fin 512 := ⟨_,hm.1 j (by omega)⟩
  let c : Fin 512 := ⟨_,hm.1 (j+1) (by omega)⟩
  have hl : A251Phase.need a b &&& A251Phase.cover c = A251Phase.need a b := by rw [need_eq]; exact hm.2 j hj
  have h := A251Phase.actualEdge a b c hl
  have he := all_profile_steps (A251Phase.label_lt a b) (A251Phase.label_lt b c) (i:=idx r j) (by unfold idx; omega)
  rw [idx_next,idx_sc] at he
  simp only [need_eq,q_eq] at h he
  change phi lab base r (j+1) (c,need 8 b c) ≤ phi lab base r j (b,need 8 a b) + WagonPrices.scale r * Q 8 b
  unfold phi lab base WagonPrices.scale
  by_cases hh : r<6 <;> simp only [hh,if_true,if_false,Nat.cast_one,Nat.cast_ofNat] at * <;> linarith
def bits (j b : ℕ) := if j<4 then ((b/128)%4)*4^j else if j=5 then ((b/128)%2)*256 else 0
def tag (m : ℕ → ℕ) : ℕ → ℕ | 0 => bits 0 (m 0) | j+1 => tag m j + bits (j+1) (m (j+1))
def width (j : ℕ) := if j<4 then 4^(j+1) else if j<5 then 256 else 512
theorem bitTerm (b : Bool) (w : ℕ) : (if b then w else 0) = b.toNat*w := by cases b <;> simp
theorem tagEnd (m : ℕ → ℕ) : start 6 m = tag m 6 := by
  simp [start,sig,Fin.sum_univ_succ,U,V,tag,bits,bitTerm,Nat.toNat_testBit] ; omega
theorem tagMod {m : ℕ → ℕ} {j : ℕ} (hj : j≤6) : tag m j = start 6 m % width j := by
  rw [tagEnd]; interval_cases j <;> simp [tag,bits,width] <;> omega
def wall (b : ℕ) : ℤ := (A251Phase.pop8 b : ℤ) - A251Phase.pop8 (b <<< 1)
theorem wall_eq (m : ℕ → ℕ) : wall (m 0) = front m 0 := by simp [wall,front,L,pop_eq]; ring
def paid (r j : ℕ) (m : ℕ → ℕ) := phi lab base r j (state m j) ≤ WagonPrices.scale r * front m j + WagonPrices.left r (start 6 m)
theorem payEnd {r j : ℕ} (hr : r<18) {m : ℕ → ℕ} (hm : Admissible 6 m) (hj : j≤6) (p : paid r j m) : paid r 6 m := by
  suffices ∀ k, j+k≤6 → paid r (j+k) m from (by simpa [show j+(6-j)=6 by omega] using this (6-j) (by omega))
  intro k; induction k with
  | zero => simp [p]
  | succ k ih => intro hk; have hh := gain hr hm (j:=j+k) (by omega); have pp := ih (by omega); unfold paid at *; simp only [Nat.add_succ]; unfold front at *; rw [Finset.sum_range_succ]; linarith only [hh,pp]
structure Cert where
  size : ℕ → ℕ
  word : ℕ → ℕ → ℕ
  prices : ℕ → ℕ → ℕ
def mn (C : Cert) (j s : ℕ) : ℤ := ((C.prices j s) % 256 : ℕ) - (64 : ℤ)
def key (b t s : ℕ) := (b*256+t)*512+s
def entry (C : Cert) (j i : ℕ) := (C.word j i) % (2^36)
def valD (e : ℕ) : ℤ := (e % 256 : ℕ) - (64 : ℤ)
def seekCore (row : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi => if hi≤lo then lo else let mid := (lo+hi)/2
                       if row mid /256 < k then seekCore row k fuel (mid+1) hi else seekCore row k fuel lo mid
 def seek (C : Cert) (j k : ℕ) := seekCore (entry C j) k
def Hit (C : Cert) (j b t s : ℕ) (d : ℤ) := ∃ i, i<C.size j ∧
    let e := entry C j i
    e/256/512/256=b ∧ e/256/512%256=t ∧ e/256%512=s ∧ valD e ≤ d
def test (C : Cert) (r j b t s : ℕ) (d : ℤ) : Bool :=
  decide (phi lab base r j (b,t) ≤ WagonPrices.scale r * d + mn C j s) ||
    (let i := seek C j (key b t s) 12 0 (C.size j); let e := entry C j i
     decide (i<C.size j ∧ e/256/512/256=b ∧ e/256/512%256=t ∧ e/256%512=s ∧ valD e ≤ d))
def rowOK (C : Cert) (r j i c : ℕ) := let e := entry C j i
  let b := e/256/512/256; let t := e/256/512%256; let s := e/256%512
  (t &&& cover c != t) || test C r (j+1) c (A251Phase.need b c) (s+bits (j+1) c) (valD e + A251Phase.Q8 b)
def initOK (C : Cert) (r b : ℕ) := test C r 0 b (A251Phase.need 0 b) (bits 0 b) (wall b)
def priceOK (C : Cert) (r j s : ℕ) := decide (mn C j (s % width j) ≤ WagonPrices.left r s)
theorem start_lt (m : ℕ → ℕ) : start 6 m<512 := by rw [tagEnd]; simp [tag,bits]; omega
theorem sound {C : Cert} {r : ℕ} (hr : r<18) (last : C.size 6=0)
    (prices : ∀ j<7, ∀ s<512, priceOK C r j s=true)
    (initial : ∀ b<512, initOK C r b=true)
    (rows : ∀ j<6, ∀ i<C.size j, ∀ c<512, rowOK C r j i c=true) : Seed r := by
  intro m hm
  let H (j : ℕ) := Hit C j (m j) (state m j).2 (tag m j) (front m j)
  have advance {j : ℕ} (hj : j≤6) {d : ℤ} (hd : d ≤ front m j)
      (ht : test C r j (m j) (state m j).2 (tag m j) d = true) : paid r 6 m ∨ H j := by
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with h|⟨hi,hb,ht,hs,hd'⟩
    · left; apply payEnd hr hm hj; unfold paid
      have hp := of_decide_eq_true (prices j (by omega) _ (start_lt m))
      rw [←tagMod hj] at hp
      have hs : 0 ≤ WagonPrices.scale r := by unfold WagonPrices.scale; split <;> decide
      have hmul := mul_le_mul_of_nonneg_left hd hs
      exact le_trans h (add_le_add hmul hp)
    · right; exact ⟨_,hi,hb,ht,hs,hd'.trans hd⟩
  have inv (j : ℕ) (hj : j≤6) : paid r 6 m ∨ H j := by
    induction j with
    | zero =>
      have h := initial _ (hm.1 0 (by omega)); unfold initOK at h; rw [need_eq] at h
      exact advance hj (le_of_eq (wall_eq m)) h
    | succ j ih =>
      rcases ih (by omega) with h|⟨i,hi,hb,ht,hs,hd⟩
      · exact Or.inl h
      · have h := rows j (by omega) i hi _ (hm.1 (j+1) hj)
        simp [rowOK,hb,ht,hs,hm.2 j (by omega),need_eq,q_eq] at h
        apply advance hj _ h
        unfold front; rw [Finset.sum_range_succ]; unfold front at hd; linarith only [hd]
  rcases inv 6 (by omega) with h|⟨i,hi,_⟩
  · exact h
  · omega
end WagonLeft
namespace WagonLeft.Packed
def sz (i : Nat) : Nat := let p := i/372; ((0xfcdaa4a2378ef882 : Nat) >>> (11*(i%372))) % 2^11
def off (i : Nat) : Nat := let p := i/341; ((0xd33b3a59033f261082000 : Nat) >>> (12*(i%341))) % 2^12
def ubt (i : Nat) : Nat := let p := i/240; (((if p<7 then (if p<3 then (if p<1 then 0x2d0016000b00057002b8015c00ac0055002a8015400a8005400288014008a0004700228011000860041082080100107e003f001e800f40078003b001d800e000700037001b800d4006a00340018800c0085e002f0016800b40058002b0015800a0005000230010800840040082002100007e003e001d800e800720038001b800d8006200300017800b80056002a0014800a000460022000f8007a003c001e000d8006a0034001a000c80062002e0016800b000580022001080080003c001d000e40070002c0015000a400500022000e4007000340019000c400320014800a00044002000090002200093c01fc01fd007e04f3007f7007b007d401e90074610a208d0862803f380399004c01e500726009200c88224219200f8e20c610e2883124088a24411e1cc10c6185304258210c707708338415c208e30378813c405f200fef8037803ba00dc218e00f6c01b401d9006c6106208b0c618430c11c600fae00d600ea80350862803d300692004803a208d0e6086304298210c506708238409e200fcf006720038039a00ccc006401318418820c218600f2c0194800a00e4e0026009280090064610220890c608430411c200f8e20c65003087144189a0049022388114408630411e1ec00e6086b00318616c00a6084b00238810c707f003b801bc00ce105f002b8013c008e303f801bc00be004f101fc00be003f800ff else (if p<2 then 0xad8056802b2015800ab8055c02ac015500aa8055002a2015002a80051c028a014400a18050422820140049f804f402760137009a804bc025a012b008f8047c023a011d008d8046c02300118008b8045c022a011500888043c021a010b00840041c820e010520828040c820621011080123fc01fe00fe007e803f401f800fb007d803e801f200f8007b803dc01ec00f5007a803d001e600f10078013c001de00ef0077003b401da00ec0075803ac01d400e900740038c01c200e004700138001be00df006f0037401ba00dc006d8036c01b400d9006c0035c01ae00d6006a8035401a800d300688034009a000c7006280310018600c1086080300117e00bf005f002f4017a00bc005d802ec017400b9005c002dc016e00b6005a802d4016800b30058802c0096000af0057802b8015a00ad0056002ac015600aa0054802a0014600a10050022800940009f004f80274013a009b004d8025c012e0095004a8023c011a008c004580220010e008500420020c4106008110408420401002080043f801fc00fe007e003e801f400fa007c003e001ec00f6007b003d001e000f00077003b801dc00ec0075003a801d400e800740038801c008e0006f0037801bc00dc006d0036801b400d8006c0035801ac00d6006a0034001a000c6006100308018010c00460002f8017c00be005e002e8017400ba005c002e0016c00b6005b00 else 0x1044882204110208610040800c3d001c810d4005a002902128008230410c20000e80066003204150008e204618230810c40822041081a400c2004c0024881044080003c001e000dc006600300016400b00058002980144009c004600218010c00820040001c000e00060002e001300080003f801f000f300730038c01c000cf006700338018c00c3006180304013c0099004c0023c011c008e00438021801060083004080204010000800040001e000e6006600318018c00c00060001f000e4007000380019800c400400020000f000640030000f000700038000e000600018000c000600020000800000001ff00ff807f403fa01fc00fd807ec03f001f700fb807d403ea01f400f8807c00bde01ef00f6807b403d801eb00f5807a003c601e100f0027800bbe01df00ee8077403b801db00ed8076003ae01d700ea8075403a801d100e80171c038a01c400e180704238009bf00df806f4037a01bc00dd806ec037001b700db806d4036a01b400d8806c00b5e01af00d6806b4035801ab00d5806a0034601a100d0026800b1e018d00c580620030e018500c20060c4302218108c0805fc02fe017e00be805f402f8017b00bd805e802f2017800bb805dc02ec017500ba805d002e2017002b8005bc02de016e00b6805b402d8016b00b5805a802d2016800b18058402c0096002b00057c02be015e00ae8057402b8015b00)) else (if p<5 then (if p<4 then 0x1c018de006c00358019c00cc006600318418820c4106208308618420c01c5f002e0016c00ae005400298014800a4005200288314410a00c500627001340098004a0023881184086304218210c10478823c411c200f10078803840121ec00f000730435801a000ce006400318618c30c600610c300618030b6005800298213c0098004710220810c7080383f801dc00e2006f00338018020be005700288013c009c004900238c11c408e004618210c10800822040181fc00ee006f00378019c00c6006200308017c00ae004f101fc00fe007f003c801bc00ce005f0022000fe007f003f801cc00be004f0023800ff007f803f801f800f9007380330013e007f003f801fc00fc0079001f000f00048001f000f60083000d8001b004504028031400ea001d00024411200e9004c8022400d0c4084314218a1087084284114110208010340812040502020100788039c01ce00cd006380304013e009d00468021c010e0083003e801c400ce001f000e80074001a000700018000c00060001000080003c019c010d0066401304018030c01360073000d8000b006500424801200c900344112184108228300410c208010200803e401f200e10070803340132008d004280204010200650030800e40032000d0002800140009c018c0105006240110c40842041102080100608026401120071000c80003006180188a204400208e else 0x718438431c218e00f7007b8039c012df006f8037801ba00dd006d8036c01b400d9006c803600db006d7006b8035801aa00d500698034c01a208d1046803b40199e00ce006700334019600ca006500324019200c802640031c418c20c6106308314418630c318608e30471803ec01f600f300798038c0195f802fc017c00bd005e802ec017600ba005c802e4017006b8035b802dc016c00b5005a802cc016600b10458822c01d600caf0057802b8015a00ad0055802ac015400a90054802a00d5006a7005300298014a00a3085184284314218a00f5007a803940129e004e00a6801320098034c0025801280293004882238811440892044102200d100087304318218410a608338409e204f10238803f401fa00fd007e803f401f200e5004e801f400f1fc00fc007d003d801e800f20079003c019e00cf00677003b001d400e600730038821c410e00e700738031bc00dc006d0035801a800d200690034019a00cd0066600330018c20c218610c30861803cc01e600f300797c00bc005d002d8016800b20059002c019600cb00657002b0015400a6005300288214410a00e50072803138009c004e0027001280094004a00250012400900648002400118408c204610230810c6086304318218c108608238411c208e10470803e401f200f10078803c401c1fc00f8007b003b801d000e600720039001c800e20c71043803) else (if p<6 then 0x390018800840033001180088002600120008800400010000600010000800020000fc007a003c219e00ff007f60039c01ca00e4807200f9001c610e18c708638239c01fe00f700737001a800d0866803f401f9c00cc01e600f30019400c90064403200f8c20c4806208f10418630c318610c706718238c09e604f3007f803fc01fe00ff007d8024bf005f002f4017900bc805e00ef0077803bc005d802e8017300b9805c412e2097100b803dc01ee00d6e00b6005a802d2016900b401da00ed0076800b38059802ca016308b0865803ec01f600faf0057002b4015900ac805600eb0075803ac0055802a8015300a98054412a2095100a803d401ea00d4f00a7005340298014b00a5005240290074800a388518428c214510a18c50c6286314218a08e504728239401fa00fd007a80394019a0084e4027007380299804c412600d300494804a00e5005260090864803e401f1e408e20c6902320118438c20459022883130088a244412208f0f6087304358218c10b608530425821201086384304200e0ee106708310418420ae1047181bc409e20441021080be4047200ff007f803f401f200f3001f7f803fc01fc00fd007e803ec01f600fa007c803e401f006f8037b803dc01ec00f5007a803cc01e600f10478823c01de00cef0077803b801da00ed0075803ac01d400e90074803a00dd006e700730039801ca00e308 else 0x1fc00fc007e003f001f000f6007b003d801e800f4007a003c801e400f00478003c001dc00ee0077003b001d800ec00740038001bc00de006f0037001b800dc006c0035801ac00d6006a0035001a800d200690034011a000d0006006300318010c0005f002f8017c00bc005e002f0017000b6005b002d8016800b4005a002c8016400b00458002c0015c00ae0057002b0015800ac005400280011000840041182003100188008400020000fc007c003e001f000f8007b003d001d800e80074003a001d000e608730039021c800e400720038001b800d8006c0036001b000d6006a00310017800b8005c002e0017000b6005a002b0015000a80054002a0014c10a6005204290014800a4005000228010c408610420c2106108208220410820061002080003f801f800f8007b003d001e000e800700037801b800d8006b0035001a000ce006600320419000c8006400318018800c0106000300017c00bc005c002d8016800b00054002800120008800401820000fc007c003c001e000e8007000380017800b80058002c0015000a0005000270013000900048002300110008400400020000fc007c003c001e000e400700038001b800d0006600310018000c00052002900108007c0038001c000c8005c00280013000900044002000100007100320018400c2006100300012600930049002400120009000480020801040080))) else (if p<11 then (if p<9 then (if p<8 then 0x5001280013e009e004e802700538009b004d0025c012c0095004a00a500120089002479023c011e008f004780234811a008d0046802340118008c0046002300116408b00458022c0116008720438021c010a40850042802108108008400419820c810620830041802084104208130408820401004480134009a004900208010400820041000480003f801fc00fe007f003f801fc00fe007e003e801f400fa007d003e801f400fa007c013e001f000f8007c003e001f000f6007b003d801ec00f6007b003d801e800f20078003b801dc00ee0077003b801dc00ee0076003a801d400ea0075003a801d400ea0074013a001d000e80074003a001d000e600700338011c000de006f0037801bc00de006f0037801b800da006d0036801b400da006d0036801b004d8006c0036001b000d8006c0035801ac00d6006b0035801ac00d6006a0034801a000ce006500320018c20c4006100300198008c0005f002f8017c00be005f002f8017c00bc005d002e8017400ba005d002e8017400b8025c002e0017000b8005c002e0016c00b6005b002d8016c00b6005b002d0016400b00057002b8015c00ae0057002b8015c00ac0055002a8015400aa0055002a8015400a80254002a0015000a80054002a0014c00a0065002280013c009a004c00258011c008e00450022801104488204400220011000862041102080100087f003f80 else 0x7c003dc01ee00f7007b803dc01ee00f7007b003d401ea00f5007a803d401ea00f5007a00bd001e800f4007a003d001e800f3007801bc009e000ef0077803bc01de00ef0077803bc01dc00ed0076803b401da00ed0076803b401d802ec0076003b001d800ec0076003ac01d600eb0075803ac01d600eb0075003a401d000e700728039001c610e20070803800dc004e0006f8037c01be00df006f8037c01be00de006e8037401ba00dd006e8037401ba00dc016e0037001b800dc006e0037001b600db006d8036c01b600db006d8036801b200d8006b8035c01ae00d7006b8035c01ae00d6006a8035401aa00d5006a8035401aa00d4016a0035001a800d4006a0035001a600d0036801340019e00cd00660032c018e00c7006280314018822c4106200310018800c3106088304018004bf005f802fc017e00bf005f802fc017c00bd005e802f4017a00bd005e802f4017802bc005e002f0017800bc005e002ec017600bb005d802ec017600bb005d002e4017000b7005b802dc016e00b7005b802dc016c00b5005a802d4016a00b5005a802d4016802b4005a002d0016800b4005a002cc016006b00258002bc015e00af0057802bc015e00af0057002b4015a00ad0056802b4015a00ad005600ab0015800ac0056002b0015800ab0055802ac015600ab0055802ac015400a900540029c014a00a4005184288014200a003) else (if p<10 then 0xaa8055402aa015500aa8055402aa015401aa0055002a8015400aa0055002a6015003a801540029e014d00a60052c028e014700a2805140288234410a2005100288014310a0885040280053f009f804fc027e013d009e804f4027a013c009e004f00276013b009d804ec026e0137009b804dc026a0135009a804d402680134009a004bc025e012f0097804b4025a012d0096804b00258012c0095804ac0256012b00900647c023e011f008f8047c023c811d008e80474023a011d008e20c710238011c008e004700236011b008d8046c0236011a408b8045c022e0117008b80459022a0115008a80454022a0114418a2045002280114008a0044112208510038801440021ec10f6087a043c021e010e0086b0435821a810d0086804318218810c0186004300218010c0085b042d8216810b008580428021001076083a041c020e01070082b0415020a010500828041182088104208200410020801037081b840d820681034081a040cc2062103008180408420421017080b84050202810140809840482022101008080401ca00c5004880214010a008500428020400ce004700228009c004e002500108008400420021000880014000a0005000080003fc01fe00ff007f803fc01fe00ff007f003f401fa00fd007e803f401fa00fd007e00bf001f800fc007e003f001f800fb007d803ec01f600fb007d803ec01f400f900 else 0xd7806bc035e01af00d7806b8035a01ad00d6806b4035a01ad00d6806b0075801ac00d6006b0035801ac00d5806ac035601ab00d5806ac035601aa00d4806a0034e01a500d20068c234401a100d001e800b40019f00cf006740338039c00cd80668032e019600ca806500728019004c80163c831e018f00c78063c031a418d00c680634031a018c00c6006300318018b20c58062c0316018b00c39061c030e018520c2806140308418400c20060cc306418310c18060c0304218210c0986044302018022c009e004f00258010c0086004300218002c0005fc02fe017f00bf805fc02fe017f00bf005f402fa017d00be805f402fa017d00be00df002f8017c00be005f002f8017b00bd805ec02f6017b00bd805ec02f4017900bc005dc02ee017700bb805dc02ee017700bb005d402ea017500ba805d402ea017500ba00dd002e8017400ba005d002e8017300b801dc00ae0016f00b7805bc02de016f00b7805bc02dc016d00b6805b402da016d00b6805b402d8036c00b6005b002d8016c00b6005ac02d6016b00b5805ac02d6016b00b5005a402d0016700b28059002c6116200b0805800ec0056000af8057c02be015f00af8057c02be015e00ae8057402ba015d00ae8057402ba015c01ae0057002b8015c00ae0057002b6015b00ad8056c02b6015b00ad8056802b2015800ab8055c02ae015700ab8055c02ae015600)) else (if p<13 then (if p<12 then 0x8000400020001000000003fe01ff00ff807fc03fe01ff00ff807f803fa01fd00fe807f403fa01fd00fe807f007f801fc00fe007f003f801fc00fd807ec03f601fb00fd807ec03f601fa00fc807e003ee01f700fb807dc03ee01f700fb807d803ea01f500fa807d403ea01f500fa807d007e801f400fa007d003e801f400f9807c00fe005f000f7807bc03de01ef00f7807bc03de01ee00f6807b403da01ed00f6807b403da01ec01f6007b003d801ec00f6007b003d601eb00f5807ac03d601eb00f5807a803d201e800f38079403c801e308f10078403c007e002f00077c03be01df00ef8077c03be01df00ef0077403ba01dd00ee8077403ba01dd00ee00f7003b801dc00ee0077003b801db00ed8076c03b601db00ed8076c03b401d900ec0075c03ae01d700eb8075c03ae01d700eb0075403aa01d500ea8075403aa01d500ea00f5003a801d400ea0075003a801d300e801f400ba001cf00e680730039601c700e380714038a01c411e208710038801c400e188704438201c002df806fc037e01bf00df806fc037e01be00de806f4037a01bd00de806f4037a01bc01de006f0037801bc00de006f0037601bb00dd806ec037601bb00dd806e8037201b800db806dc036e01b700db806dc036e01b600da806d4036a01b500da806d4036a01b401da006d0036801b400da006d0036601b003d8016c0035e01af00 else 0x5400a803d4012a0084c01a600d200e900748032208d104681244082200fd007c803e401f200e500728039401ca00e1006280314018a00c1004e80214010a008500428020401020081003c8019400ca0061000e80014000a0004e4007006380318024c00252002803140189e004d0025801240092004803210c10400803c40112008900047104328019000c218600c30061441082384112208910448822041022009100086700328019400c408610c2780134009a0049002388118008a204510218e108108238411c208e1046082203f801ec00e4006f00358018820be005b00290013c009c004e00258012c0090004718238811c408e104618230c11020863043102088100608010380019000a00044101f800f2007100308017800b20051002380104007c003c801cc00e6007100318018400c0005900240010c0082003fc01fc00fe007c803e401f000f80079803c801e200f000738038401c000e000700033c019e00ce00660031c018200c100600027801320099004c00244011e008e00460022401100087004180208010200810040802040102008000400020001000080003f801fc00fc007e003c801e400f20078003c001e000e600710038801c000ce006100308018000c000600030001040082003e001c800e000620031001080080003c0019000c800600022000f0007000300012000800038000c00040001) else (if p<14 then 0xe401f20078431c218e10c7007f803dc01ee00f700678031c011e008f00477005b801d9006c01b600db001d8006a00b5003a00fd004e802330079803c803e401f200d8823c411e04930209803fc01f600fb007d8039c01ce00e700738038c018e00c700638030c013e008700438021c010e008300418020c00f6006700338018c003e000700038001b9005c01ae00d6009b000d4802a00d5006a7805340296014900a4805200e84314100a00f50046802340019c014c802600d2802900748026401320099004c8022400320018ca0460062681134088a244512228910478823c40061ec10f6086b04358216c10b6084b04258212c1094084a04218e10c70862843142186108708438411420060e01050081b840d22061102708124408e20411017080b2405320299014480904043202090100803fc01fa00fd0079803cc01e200f100738039401c600e300708033c018600c1006080304013e009f004e80264011e008300418020c0102007d0039801c400c60063002180104007a00330019800c40046001f000e800640026001100078001c000a000300018000c0006000300008000400020000f8027c00bc801e00cf0067800bc001d004e8017007b8025c010d8026c00b4801a00cd0066800b40019006c801610c308618430c01f600f30079803cc019600c300458022c0115c012e0056400b00658032c0056000a802 else 0x7e00bf003f200f8037c01be003f000f4017a007c01fe009f0047600bb003d200e8037401ba003d000)))) : Nat) >>> (17*(i%240))) % 2^17
def usdi (i : Nat) : Nat := let p := i/512; (((if p<3 then (if p<1 then 0x533b3e533b3e3e4343533b3e533b3e533b3e3e3e3e3e434343533b3e533b3e533b3e3e3e533b3e533b3e3e43433e3e433e43434353535353535353534b3e4b3e4b3e4e434b3e4b3e4e3e3e3e434e4e4e4e4e4343503a292b3a292b3a292b2b2b3a292b3a292b2b2b2e2e3a292b3a292b3a292b2b2b2b2b2e2e2e3a292b3a292b3a292b2b2b3a292b3a292b2b2b2e2e2b2b2e2b2e2e2e3a292b3a292b3a292b2b2b3a292b3a292b2b2b2e2e3a292b3a292b3a292b2b2b2b2b2e2e2e382b382b382b382b382b2b2b2e2b2e2b2b2e2e2e2e2e2e34341a0c00021a0c001d021a0c00021d021a0c00021a0c001d020207071a0c00021a0c001d021a0c00021d02021d020707071a0c00021a0c001d021a0c00021d021a0c00021a0c001d02020707020207020707071a0c1a0c1d1a0c1d111a0c1a0c1d1d221a0c1a0c1d1a0c1d111d1d11222222020c020c0711020c0711020c020c07110711021d1d11021d1d110722021d1d11072222071d1111071d111122070722112207222222150a261528282828281d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f04040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404 else (if p<2 then 0x53d803d3d803d1b2c0e053d803d3d1b3d1b0e0541802c1b0e802c1b0e1b054105802c1b0e802c1b0e05802c1b0e41052f1f131f3d803d3d803d8b805d2c41877c3d803d3d8b803d8b805d41417c3d803d3d803d8b805d2c41877c802c80802c802c806b4d412f7c6783832c6b2c2c6b2c5d572c418774672c6b2c2c5d2c5d41672c2c6b2c41832c2c6b2c416b412f412f837e6f832c87572c876b61832c874157412c41876b416157412c41876b83412f2f2f2f2f46138c837889896f6f697e85908f8f83838383837e7c8383837e838c838383898389838383897e8c837e7e7e838385837e8589898989897979898e85798e85795f6d5f5f6d6d5f6d6d685f6d655f5f5f5f5f6d5f6d6d756875685f686868686363636d636d767263062006060606062020060920201443431043202020141431430606060606064343310620060620202043313106432006433120144331312020140609433143313131201409433131141420141414202014252014250909090925090909250925092518095043505048504831315931313639364848483159314848594831364848365c545c54555c54555c545c545555585c545c54555c5455555558585c545c54555c54555c545c545555585555585558585c545c54555c54555c545c545555585c545c54555c5455555558585555555855555858585858533b3e533b3e533b3e3e3e else 0xb97b7b03b5c8b182821e822d1eb9bfb9b9a07b7b03b5c8b11eb9b908b3b3667b1208c89894667b1208c8989460824523ccbfa7a7a08266887d081208b9bfa0b3b6b34508b382887d08b9bfa0a7b3a79b64848d846484450823843323164a274ab3cdc69b96a9b3bbb4bba2b4aea2b4a2d1d1d6d5d1d1d6d6d6d1d1d6d6d1d6d1d7d7d1d1d6d5d1d1d8d1d1d1d1d1d1d1d1d1d1d8d1d1d8d1d8d1dbdad7d1d9d2b7b1b7c2b7bdb5b1b1b7b1c2b7c2b7b1b5b1c4b7b1b7c2b7bdb5b1b1b7b7b7b7b7c8b5b1b7b1b7c2b7bdb5b1b1b7b1c2b7c2b7b1b5b1c4b7b7b7b1b7b7b7b1b1b7bdb7b7bdb7b5b1bdb7b5c4b1b9b9b9b3c2bdc4c2c2c4c4c2bdc4bdbdc8c4bdbdbdcabdc4bdbdcabdcac4bdbdbdc4bdbdbdb1c4c4b9bdbdccb9bdc4bdc4ccb3bdb9cfc4bfbfbfb6aa9c9caa9caa9c9caa9ca397aa9c9caa9caa9caa9c97acaa9c9caa9caa9c9caa9ca3979ca39c9ca39ca39c97929e9eaa9c9caa9caa9c9caa9ca397aa9c9caa9caa9caa9c97ac9ca39c9c9ca39ca39c9e929ca39c979ca39ca39cac92a59e9e9eaa9c9caa9caa9c9caa9ca397aa9c9caa9caa9caa9c97acaa9c9caa9caa9c9caa9ca3979ca39c9ca39ca39c97929e9ea3a3a3a3a392a3a3a3a3a3a3a3929e99a3a39ea3a3a3929eafaca59e92a5a5a599a13d803d3d803d1b2c0e053d803d3d1b3d1b0e05413d803d3d803d1b2c0e05801b1b802c1b7c4d0e)) else (if p<5 then (if p<4 then 0x3c2a0d2abd866a56402a2a402d2d0d0d400d7b4c7b4c404082602d82822d45c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2d0d6a0d6a6a0d6a0d6a0d6a6a606e0db17b4c030db17b4c03b9822d1e0db17b4c03667b4c667b4c60822d8266082d12450882082d64450823843323164584c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2d0d0d400d7b4c7b4c404082602d82822d458a7f77cec291bd8a7f77cec291866abdbda48a7f77cec291bdc48a7f77cec291bd8a7f77cec291866abdbda4c494bfbf8a7f77cec291bd8a7f77cec291866abdbda48a7f77cec291bdc4c4c460c494bfbfa703d0ab9d916a1e03d0ab9d916a6a1e822d1ea403d0ab9d916a1e0803d0ab9d916a1e03d0ab9d916a6a1e822d1ea4b9606e450823ccb394a7a77b7b03b5c8b11e else 0x2d8266082d12450882082d64450823843323164584c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2d0d0d400d7b4c7b4c404082602d82822d45c28a7f77c28a7f77bd866ac28a7f77c28a7f77c28a7f77bd866ac28a7f77c28a7f77bd866ac28a7f7760d0ab9d91036ad0ab9d91036a6aa4822d1ed0ab9d91036ad0ab9d91036ad0ab9d91036a6aa4822d1e606e94a7a7b57b7bb1031eb57b7bb10382821eb9822d1eb57b7bb1031e08667b989412667b9894126082a7a7a045b98266bf887da00812084508b982bf887da0a708a79bb36484c68d8464849b96a945082384332316a2aea24aa24ac28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f77) else (if p<6 then 0xb8810101013f011cc36cbeba216cb8b0b1b8b982b8becbbe9fc9a6606eb04003441eb040031eb0444003b8442d1e120808b00360b00360b00360b0c393400342b8b2a69fbea6441e0830304542604260b2c34442b2be324230b293c393c5444432947042459fa69aa69f9a95b2bababaa6a6d3ad95bea6c5c5c0c0a8c032623251493249494937324937c0715a4932c77a493719a045a79ba7a0459b961608bb2323a7a723d4ae960bc17330304fbc247017336433524a3047474735334735c1735b4a334a35c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2d0d0d400d7b4c7b4c404082602d82822d45c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a40c28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402a2a402d2dc28a7f773c2a0d2ac28a7f773c2a0d2abd866a56402ac28a7f773c2a0d2a2a402a2a402a4040402d2d0d6a0d6a6a0d6a0d6a0d6a6a606e0db17b4c030db17b4c03b9822d1e0db17b4c03667b4c667b4c6082 else 0xe3e3f0f1e3e3e1e3e3e3e3e1e3e3f0f1e3e3e1dce3f4e8e3e3f2e6e1e3e1e5dfdde3e3f0f1e3e3e1e3e3e3e3e1e3dce3dcece3dce9e0eceeebdeeeece4e0ebe5dfddddeeeee5dfddefedeadfe5dfe2dff3e7dfb0b8815e6cb0b8810101013f011cc36cbeba216cb8b0b8b8becbbe9f60c9a66eb044b003b04003b81e44b003b003b003b04003c393b81eb2a69fbea630444242b2c342b2be4230b293c393c5704244329fa69aa69f9a95b2baba23baa6a6d3ad95bea6c5c5c0c0a873c030304fbc24701732623251493047474735324735c0715a4932c77a4935e3e3f0f1e3e3e1e3e3e3e3e1e3e3f0f1e3e3e1dce3f4e8e3e3f2e6e1e3e1e5dfdde3e3f0f1e3e3e1e3e3e3e3e1e3dce3dcece3dce9e0eceeebdeeeece4e0ebe5dfddddeeeee5dfddefedeadfe5dfe2dff3e7dfb0b8815e6cb0))) : Nat) >>> (8*(i%512))) % 2^8
def usdd (i : Nat) : Nat := let p := i/240; (((if p<1 then 0xa425d111e84974244a0a450126808528419225c9112449122469120c8532428b08468224c111e048d023f7021b210d888cc43f6121b08f18280c04d6025b01218082c03f5021a80f1209a90464822240fd128e89424427a2129109088434420a20f1089a844b422321111087e824d41252092104868241411e2051d0280804f4024201190082803f30219213490964843241f920f088a0444e22249111c888c4442221f909348494424621221090c847e423c20a510520828e414320a01012c80924044202110104807a314918250a13050942845141f0a0f0489024461220890fc4498224a11228890c4482223e111e08524428e214210a00813440942043101d061302890144409268493024961249092404918248a12440920848fc2298114908a28450c2284104b082504124208c1044082184108207e0e3906268312c18940c450620830fc187c0c37051c825381298094b04a50251012840940049e8213c109a084c0425821281090084604228211010860841041f820f81078083a041b818e40a9c053d02280113c089c044c022581124089004470223011140888043f021f010f4086e03410127809380498024b01240091c048c02450121809040480023f011e008e402a2015000a7805300296014900a3805140288014200a080500027c013d0026801300094004600228010c00820040001f800f8007a0037 else 0x18841c225e11130483803f) : Nat) >>> (17*(i%240))) % 2^17
def usd (i : Nat) := (usdd (usdi (i/1)) >>> (17*(i%1))) % 2^17
def ew (i : Nat) := ((ubt i <<< 17) + usd i)
def pii (i : Nat) : Nat := let p := i/682; ((0x160000150180140000020000a400001300e3290000030060e60000150193eb0000020050a500001301b36900000000000000000000000000701e0050630040120174670000000000000000000000002e282d2a176c25f72a2176a8000000000000000000000000000000000000000000c6fc2e000000000000000000000000000000000000000000000032000000000000000000000000000000000000000000000010 : Nat) >>> (6*(i%682))) % 2^6
def pid (i : Nat) : Nat := let p := i/36; (((if p<1 then 0x2229000001d00cca1100000000000079000007801e7af600000000000072000007001cb46b0000000000006a000006801bf0e50000000000005c00000620172be3000000000000590000054017a6460000000000005900000540179ec600000000000052000004101553df0000000000004e0000043013944200000000000048000000c01202b800000000000032000005000c9ad600000000000032000005000c9a8000000000000031000003f00c51c20000000000002f000004a012c01500000000000025000000d0094cba00000000000024000002d016c0000000000000001b000000b00807370000000000001a000000a007c73600000000000000000000c01202b8000000000000000000000787008600000000000000000000001607dd000000000000000000000013804200000000000000000000001242b900000000000000000000001240390000000000000000000000003e7d0000000000000000000000003af600000000000000000000000034f10000000000000000000000002be30000000000000000000000000076000000000000000000000000006d000000000000000000000000006b0000000000000000000000000063000000000000000000000000004e000000000000000000000000004700000000000000000000000000460000000000000000000000000000 else 0xf5ded48e7b1592c14d087787009001fc06e01ef3dc01bb4e20172be301f806601ded48019930c012022e01ec05c01d27b10172bbf00c51c201dc04801b1592014d0870070110000006a000325900030d4017a646000005900022290001e9d00cca1100000580002024000002d016cc3e00000520001d9a000138a007c736000004900016130000009014419700000480001593000110801441960000048000159300000080144196000000000026af000004a012d815000000000022aa000001e00d0a11000000000022aa000001e00d0011) : Nat) >>> (112*(i%36))) % 2^112
def pi (i : Nat) := (pid (pii (i/16)) >>> (7*(i%16))) % 2^7
def pd (i : Nat) : Nat := let p := i/23; (((if p<3 then (if p<1 then 0x44108c010c421004410cc010841100400f83d0f43f102208460086209802208620084201802007e1e8801d881104230042100c010c4210041104c0100400f4400f84088211802088060084208802087e6007a1d8741d0761ec4108c01044010042104401043f1003d0ec3a0e83b0f6208260084209802188420082201802007e1d07a1d8811041300421044010c4210041100401003e0e83d0ec40862198021884600882108020880600801d8801e880204310cc010841300431084010440300400ec3a0f43c0f6188660084209802188420080209802007c1e8801f8810c4330042104c010c4210040104401003e0f43d0f840862188021082600862118020082600801f07a1e87c204310c4010841300431084010041300400f83d0f43e1021884600842088022084600821f9802007c1e87a1d8810c42300421044011042100410fcc01003e0f43d0ec4086210802108220086210802007e200801f07a1e8762043104401044010042104401003f1003d0ec3a0e83b0f610846008220180210822007e201801e8761d0741d87b084230041100c0108411003f100400f43b0e83a0ec3d84209802088060086208802007c6007a1d8741d0701ec2104c01044030043104401003e1003d0ec3a0e8380f610826008220180210822007e1f0801e8761d0741c07a00000000000000000000000000000000000000000000 else (if p<2 then 0x4510cc010c41300441084010841300400f8401003e102288660084209802188420084201802007c1e87a1f081144330042104c010c4210042100401003e0f43d0f8408a2118021882200882198021082600802007a2007c2045108c010c411004410c4010841300401003d1003e102208a60086211802288660084210802007e2008020081104430043108c01104310041108c01004010040100408822180218846008821880208842008020080200802044110c010c4230044108401044230040100401004010220886008621180220842008220980200802008020081104430043104c01104110042104401003e10040100408821980218846008a218802108020080200802007c204410cc010c423004410c401044010040100401003e102208660086210802208660082209802007e1e87a1f87b104330043108401104210041104c01003f0f43d0fc3d882198021882200882118020884600802008020080204410cc010c4110044108c010442100401004010040102208660086208802208420082208802007e1e87a1f87b104330042108c01104310041100c01003f0f43d0fc3d882198021084600882108020880600801f87a1e87e1ec410cc01084230043108401044030040100400f44010220866008421180218842008220180200802007a1f081104230043108401104330042104c01003e0f43d0fc40 else 0x4610cc011042300451104010c42100401004010040102288c600882198023088600862188020080200802008114453004410cc01144430043108401004010040100408a22980220866008a22180210862008020080200802045114c0110433004510cc010842100401004010040102288a600882118022884600862108020080200802008114443004410cc01144430043104401004010040100408a22180220846008a21980210862008020080200802045110c0110423004510cc0108421004010040100401022888600862198022886600842088020080200802008114443004310cc01104330042104401004010040100408a22180218846008821880210826008020080200802045110c010c423004410c401084110040100401004010228886008621080220866008420980200802008020081144430043108401104330042104401004010040100408a2218021882600882088021082600801f080200802045110c010c411004410cc0108423004010040100401022888600862088022086600842108020080200802008114433004410cc01144310042108c01004010040100408a21980220866008a2188021084200802008020080204510cc011042300451104010c4130040100401003e10228866008821180228862008421180200802008020081144330043108c0110431004210440100401004010040)) else (if p<4 then 0x47114c01144430046114c011043100401004010040102388a60088219802288860088210802008020080200811c443004510cc0118453004410c401004010040100408c23180228886008c22180218862008020080200802046118c0114433004610cc011043100401004010040102308a6008a221802388a6008822080200802008020081184530045110c0118443004310c401004010040100408c22980228866008c22180218882008020080200802046114c01144330046110c010c43100401004010040102308a6008822180230886008621080200802008020081184530044108c01144430043108401004010040100408c22980220846008a21180218842008020080200802046110c01144430046110c010c4310040100401004010230886008a219802308a600882108020080200802008118443004510cc0118443004310c401004010040100408c22180220846008a22180218862008020080200802046110c0110423004510cc010c4210040100401004010230886008821180228846008621080200802008020081184430043108c01104310043104c01004010040100408c2218021884600882188021882200802008020080204610cc011043300451104010c4230040100401004010230866008821980228882008621080200802008020081184330044108c01144410043108c0100401004010040 else (if p<5 then 0x4a11cc01204630049120c011c4610040100401004010248926009023980248906008e23080200802008020081244830048118c0124473004611c4010040100401004092241802388a60090239802308c200802008020080204911cc0120473004911cc011846100401004010040102488e6009023180248906008e22880200802008020081244730046114c011c46300461104010040100401004092231802388c60090239802308a2008020080200802049118c011c453004811cc01184510040100401004010240906008e229802408a6008c22880200802008020081204730047114c012046300451184010040100401004090231802388c60090231802288a2008020080200802048118c01144430046114c011443100401004010040102408a6008c229802388c6008a22080200802008020081204530046110c011c4630045110401004010040100408e239802308a6008e2318022888200802008020080204711cc01184430047110c011444100401004010040102388c6008c221802388a60088228802008020080200811c4630046110c011c4530044110401004010040100408e23180228886008c22980220862008020080200802047118c01144330046114c011044100401004010040102388c60088219802308860088218802008020080200811c4530046114c011c453004411040100401004010040 else 0x1384c3004d130c01384c3004b12c401004010040100409a2598025092600962518025090200802008020080204d128c012c4a3004c12cc01284910040100401004010260966009624980260946009225080200802008020081304a3004b128c01304a300491244010040100401004098251802489060094249802488e200802008020080204c124c0128483004b128c012448100401004010040102589460094241802589260090248802008020080200812c493004811cc012448300481184010040100401004096241802489060094249802408e200802008020080204a124c0124473004a120c011c4810040100401004010250906009224180250906008e23880200802008020081284830047118c0120473004711440100401004010040))) : Nat) >>> (177*(i%23))) % 2^177
def payWord (j s : Nat) := pd (pi (512*j+s))
def pay (r j s : Nat) := WagonKilo.digit (payWord j s) r
def cert (r : Nat) : Cert := ⟨sz,fun j i => ew (off j+i),pay r⟩
end WagonLeft.Packed
namespace WagonLeft.Vector
open WagonKilo WagonProfiles WagonMiddle WagonCore A251Phase
def coefV : Nat := 0x401004010040100401004010040100c0300c0300c03
def flagsV : Nat := 0x802008020080200802008020080200802008020080200
def cv (j a : Nat) : Nat :=
 let z := (PhaseProfiles.tight a >>> (4*j)) &&& 0xf000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f000000f
 let z := (z ||| (z >>> 18)) &&& 0x3c0f00000000003c0f00000000003c0f00000000003c0f00000000003c0f00000000003c0f00000000003c0f00000000003c0f00000000003c0f
 let z := (z ||| (z >>> 36)) &&& 0x3c0f00000000000000000003c0f03c0f00000000000000000003c0f03c0f00000000000000000003c0f03c0f00000000000000000003c0f03c0f
 let z := (z ||| (z >>> 72)) &&& 0x3c0f00000000000000000000000000000000000003c0f03c0f03c0f03c0f00000000000000000000000000000000000003c0f03c0f03c0f03c0f
 let z := (z ||| (z >>> 144)) &&& 0x3c0f00000000000000000000000000000000000000000000000000000000000000000000000003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f
 let z := (z ||| (z >>> 288)) &&& 0x3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f
 0x619866198661986619866198661986419064190641906 - z
def pw (j s : Nat) : Nat := Packed.payWord j s
abbrev AllN (k : Nat) (p : Nat → Prop) [DecidablePred p] := (List.range k).all fun r => decide (p r)
theorem grab {k i : Nat} {p : Nat → Prop} [DecidablePred p] (h : AllN k p = true) (hi : i<k) : p i := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
abbrev Pr (j s r : Nat) := digit (pw j s) r ≤ 192 ∧ (digit (pw j s) r : ℤ) = mn (Packed.cert r) j s + 64
abbrev Co (j a r : Nat) := digit (cv j a) r ≤ 390 ∧ (digit (cv j a) r : ℤ) + v a (idx r j) + 64 + WagonPrices.scale r * 64 = 512
private theorem cpr {r} (hr : r<18) : digit coefV r = (if r<6 then 3 else 1) ∧ flagsV.testBit (10*r+9)=true := by
 have h : AllN 18 (fun r => digit coefV r = (if r<6 then 3 else 1) ∧ flagsV.testBit (10*r+9)=true)=true := by decide +kernel
 exact grab h hr
private theorem pre {j s r : Nat} (_hj : j<7) (_hs : s<512) (hr : r<18) : Pr j s r := by
 let k := Packed.pi (512*j+s)
 have hk : k<128 := Nat.mod_lt _ (show 0<2^7 by decide)
 have tab : AllN 128 (fun k => AllN 18 (fun r => digit (Packed.pd k) r ≤ 192)=true)=true := by decide +kernel
 have d := grab (grab tab hk) hr
 change digit (Packed.pd k) r ≤ 192 ∧ (digit (Packed.pd k) r : ℤ) = (↑(digit (Packed.pd k) r % 256) : ℤ)-64+64
 exact ⟨d,by rw [Nat.mod_eq_of_lt (by omega : digit (Packed.pd k) r<256)]; ring⟩
private theorem coeV {j a r : Nat} (hj : j<7) (ha : a<310) (hr : r<18) : Co j a r := by
 have all : AllN 7 (fun j => AllN 310 (fun a => AllN 18 (Co j a)=true)=true)=true := by decide +kernel
 exact grab (grab (grab all hj) ha) hr
def paidV (j a s : Nat) (z : ℤ) := let x := z+64
 decide (0≤x ∧ x≤140 ∧ a<310 ∧ s<512) && ((pw j s + coefV*x.toNat + cv j a) &&& flagsV == flagsV)
theorem paidV_ok {j a s r : Nat} {z : ℤ} (hj : j<7) (hr : r<18) (hit : paidV j a s z = true) : v a (idx r j) ≤ WagonPrices.scale r*z + mn (Packed.cert r) j s := by
 simp only [paidV,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
 obtain ⟨⟨lo,hi,ha,hs⟩,w⟩ := hit
 let k := (z+64).toNat
 have hk : k ≤ 140 := by dsimp [k]; omega
 have sm (i : Nat) (h : i≤r) : digit (pw j s) i + digit coefV i*k + digit (cv j a) i < 1024 := by
  have hr' : i<18 := by omega
  have H1 := (pre hj hs hr').1; have H2 := (coeV hj ha hr').1
  rw [(cpr hr').1]; split <;> omega
 have co := coeV hj ha hr; have pr := pre hj hs hr; have cc := cpr hr
 have eq : digit (cv j a) r + (512-digit (cv j a) r) = 512 := by omega
 have h := WagonKilo.lanes_sound w cc.2 sm _ eq
 have zz : (k:ℤ)=z+64 := by dsimp [k]; omega
 rw [cc.1] at h
 obtain ⟨cvlim,eqcv⟩ := co; obtain ⟨plim,eqp⟩ := pr
 unfold WagonPrices.scale at eqcv ⊢; split_ifs at * <;> omega
def found (j c u s : Nat) (z : ℤ) := let C := Packed.cert 0; let i := seek C j (key c u s) 12 0 (C.size j); let e := entry C j i
 decide (i<C.size j ∧ e/256/512/256=c ∧ e/256/512%256=u ∧ e/256%512=s ∧ valD e≤z)
def cell (j i c : Nat) := let e := entry (Packed.cert 0) j i; let b := e/256/512/256; let t := e/256/512%256; let s := e/256%512+bits (j+1) c
 let u := A251Phase.need b c; let f := valD e+A251Phase.Q8 b
 (t &&& A251Phase.cover c != t) || (paidV (j+1) (A251Phase.label c u) s (f-A251Phase.d c u) || found (j+1) c u s f)
theorem cell_ok {j i c r : Nat} (hj : j<6) (hr : r<18) (h : cell j i c=true) : rowOK (Packed.cert r) r j i c=true := by
 let e := entry (Packed.cert 0) j i; let b := e/256/512/256; let t := e/256/512%256; let s := e/256%512+bits (j+1) c; let u := A251Phase.need b c; let f := valD e + A251Phase.Q8 b
 change (_ || (paidV (j+1) (A251Phase.label c u) s (f-A251Phase.d c u) || found (j+1) c u s f))=true at h
 simp only [Bool.or_eq_true] at h
 change (_ || test (Packed.cert r) r (j+1) c u s f)=true
 simp only [Bool.or_eq_true]; rcases h with h|h|h
 · exact Or.inl h
 · right; simp only [test,Bool.or_eq_true,decide_eq_true_eq]; left; have p := paidV_ok (by omega : j+1<7) hr h
   change v (A251Phase.label c u) (idx r (j+1)) + (if r<6 then (3:ℤ) else 1)*A251Phase.d c u ≤ WagonPrices.scale r * f + _
   unfold WagonPrices.scale at *; split_ifs at * <;> omega
 · right; unfold test; rw [Bool.or_eq_true]; right; unfold found at h
   exact h
end WagonLeft.Vector
namespace WagonLeft.Vector
open WagonKilo WagonProfiles WagonCore WagonMiddle A251Phase
def ew8i (i : Nat) : Nat := let p := i/512; ((0x7f5d7f4e7f5d6b197f5d7f4e744b550d7f5d7f4e7f5d6b197c5c7c335a1c39097f5d7f4e7f5d6b197f5d7f4e744b550d7f5d7f4e7f5d6b19693c6932481921017e5a7e417e5a6f1f7e5a7e41704c56107e5a7e417e5a6f1f715a712f602935067e5a7e417e5a6f1f7e5a7e41704c56107e5a7e417e5a6f1f673b672046122705805e8043805e6618805e80436d53570e805e8043805e6618795e792e5f22340a805e8043805e6618805e80436d53570e805e8043805e66186a3d6a244a1623027d587d477d58681a7d587d476c51540f7d587d477d58681a775877375b2538077d587d477d58681a7d587d476c51540f7d587d477d58681a653a652c45131d048161814081616e1b81618140784d59118161814081616e1b7a617a1e632d31088161814081616e1b81618140784d59118161814081616e1b723e721e52142b037b627b447b6276177b627b4473494f0c7b627b447b627617756275305028360b7b627b447b6276177b627b4473494f0c7b627b447b627617644264263f152a00 : Nat) >>> (8*(i%512))) % 2^8
def ew8d (i : Nat) : Nat := let p := i/22; (((if p<3 then (if p<1 then 0x2e6ba2e8ba2eabb2e6ba2eabaaeebb1c4721ca729ce715c9755d5745d9775cd745d5755d977394e53a0e539ce5b92e6baae6ba2ecb92e6baaeabb2ee729ca729ca729cb725cd745d1755d5735d1755d5765d8e2390e5394e438ae0b92e4b8ae6ba2e0b8ae6b92e8ba1b86f1be6f9c26e5c1725c9715cd745c1715cd725cd74370dd37cdc378dcb82e2b9ae2b92e6b82e2b92e6b9ae86e1b86e1b86e9b9705c5725c5725cd705c5735c9745d0dc370dc370de372e0b8ae4b8ae4b9ae0b8ae4b92e6ba1b86f1be6f9ba6e5bd715c9715c9745c1715c9725cd74370dc370dc378dcb72deb7adeb82e2b72deb82e0b92e2699aa6b1ac6c1a76d5bd6f5bd705c56e5bd705c1715c4d3354d9358d834edab7adeb72deb82dab72e0b82e2b91ac6b1ac6b1ac6b5b56e5c16e5c1715b56f5c1705c17134cd5358d6354d3b6adcb82dcb7ae2b6adcb82e0b8ae46b1ac6b1ac6b1ad6d5b96f5bd705c16e5bd705bd715c8d6360d9358d735adab72dcb72deb82dab72deb7ae0b89a66a1ac6b1a86b5b56d5b96e5bd705b56e5bd6f5bd70340d234cd3348d3b62dcb72dab7ae0b62dab7adcb82e2699aa6b1ac6a9a76c5b56e5b56e5c16c5b56f5b9705c4d334cd334cd334ed8b6adcb6adcb82d8b6adcb72e0b81a0691a6699a4685b16d5b56d5b9705b16d5b96f5c170340d0340d0348d0 else (if p<2 then 0x2e8baaecbaaecbc2e8baaecbb2eebc9d6759d6759d675dd1755d9755d9775cd755dd765dd783a0e93a0e83a0e8ba2eabaaeabbaeeba2ecbb2ecbbaf0741d2759d6749d1745d5755d5765e1745d5775d9775e0e83a4e83a0e83a2e8baaeabaaecbc2e8baaecbbaeebc1d0741d0741d4745d1755d5755d9775d1755dd765e1793aceb3aceb3acebba2eabaaeabb2eeba2eabbaecbc2f0741d0741d0751d1745d5755d5765dd745d5765d9775e0e83a0e83a0e83a2e8ba2ecbaaecbc2e8baaeebb2eebc1d0751d6741d2745d1745d5755dd785d1755e1765dd783a0e93a0e83a0e8ba2e8baaeabbaeeba2eabbaecbbaf0759d8759d6759d7745d1755d5765dd745d5775dd775e0e83a0e83a0ea3a2e8ba2eabaaecbbae6baaecbb2ecbc1d0741d0741d0745cd755d9755d9785d1755d9765dd793aceb3aceb3acebb9aeabb2eabb2f0ba2eabb2ecbbaf0741d4759d6751d1735d5765d5765dd745d5775d9785e4eb3aceb3aceb3aee6ba2eaba2ecbb2e6ba2ecbaaeebb9ca739d0741ce72dcd745d5745d5775cd745d5765d977394e63a0e8398e8b9ae8baae8baaeeb9ae8baaeabb2ee729ce741d0731cb735d1755d1755d9735d1755d5765e0e83a0e83a0e83a2e6ba2e8ba2eabbae6ba2eabb2eebb9ca729ca729ce72dcd745d1745d5765cd745d9755dd76388e43a0e539ce2 else 0x2ecbb2eebbaf0bcaecbbaf2bcaf2bd1dc771dc771e0775d5775e1775e17a5d9775e1785e57b3c4f13c4f13c4f1baaeebc2eebc2f2bb2eebc2f0bcaf6789e2789e2789e3755dd785d9785e5755dd785e1785e4eb3acee3aced3aeeabb2eebbaf0bcaecbbaf2bc2f2bc9d6769dc771dc75dd5765dd775e1795d9775e5775e57a3b8ee3b8ee3b8eebaaecbbaeebc2f0bb2eebc2eebcaf2759da771dc769d7755d9775d9775e1755d9785e1795e4eb3aceb3aced3aeeabb2eebb2eebc2eabb2f0bbaf0bc1d6769dc759d875dd5765dd765dd785d1765dd775e5793acec3aceb3b4ebbaaecbbaecbbaf0ba2ecbbaeebcaf0741d4759d6769d1745d9775d9775e1755d9775dd785e4eb3aceb3aceb3aee8bb2eebaaeebc2e8baaeebbaf0bc9d6761dc759da75dd1765dd755dd785d1755dd775e1783a0ea3ace83a8e8ba2ecbb2eabbaf0ba2eabb2ecbc2f0741d2759d0751d1745d9765d5775e1745d5765d9775e0e83a4eb3a0ea3a2e8bb2ecbaaecbc2e8baaecbb2eebc9d6759d6759d675dd1765d9755d9775d1755dd765e1793aceb3aceb3acebba2eabbaeabbaf0ba2eabbaeebc2f0741d0741d0751d1745d5775d5765e1745d5775dd775e0e83a0e83a0e83a2e8baaecbaaeebc2e8bb2eebbaeebc1d0741d6741d4745d1755d9755d9785d1755dd765dd783a0ea3aceb3ace8)) else (if p<4 then 0x2eebc2f2bc2f2bd2eebc2f4bcaf6bd9e2789e2789e678ddd785e5785e57a5dd785e5795e97a3b8f03c4f13c0f1bbaf0bcaf0bcaf4bb2f0bcaf2bd2f6789e67a1e8799e3775e1795e1795e9765e1785e57b5ecf13c4f13c4f33c6eebc2f0bc2f2bd2ecbc2f2bcaf6bd1dc781e2789e6775dd785e1785e57a5d9785e5795e97a3b8f03c4f13c8eebbaeebcaf0bcaf4bbaf0bcaf4bcaf6789e2789e2789e3765e1795e1795ed775e1795e57a5f0f43d0f43d0f43d2ecbc2f0bc2f2bdaeebc2f2bcaf4bd9e2799e87a1e478dd9785e1775e57a5d9775e1785e57a3b8ef3c4ee3c0eebb2f0bc2eebc2f2bb2eebcaf0bd2f6789e2789e2789e3765dd795dd785e9765dd785e5795ecf13c4f13c4f13c6ecbbaf2bbaf0bcaecbbaf2bcaf4bd1dc771dc771e0775d9775e5775e1795d9775e1795e57a3b8ee3b8ee3c0eebb2eebc2f0bcaf2bbaf0bcaf2bd2f4771e0789e2781dd765dd785dd795e5765dd795e17a5e8ee3c0f13c4f03baecbbaf0bbaf0bd2ecbbaf2bc2f2bd1dc781e2789e2775d9775e1775e17a5d9775e1785e97a3b8ee3b8ee3c0eebb2eebc2eebc2f2bb2eebc2f0bcaf4771e0789e2779dd765dd775dd785e5765dd795e17a5ecf13c4f13c4f13c6ecbbaeebbaf0bcaecbbaf0bc2f2bd1dc771dc771dc775d9775d9775e1795d5775e1785e5793aced3b8ee3b8eb else (if p<5 then 0x2f2bd2f8bdaf8bf2f4bdaf8be2fabf1f47e1fa7d1f67d5e57a5f17b5f17d5e97b5f17c5f57f3f4fd3f4fd3f4fdbcaf4be2f4bdaf8bcaf4bdaf8be2fa7b9f07b9ee7b9ef795e97c5e97b5f1795e97b5f17c5f4f73dcf73dcf93def2bd2f6bdaf8be2f4bdaf8bdafabe9ee7c9f47d1f27bde57a5ed7a5f17d5e57b5ed7c5f17e3e8fa3e8fa3e8fabcaf4bdaf4bdaf8bc2f4be2f6beafa7b9f07b9ee7c9ef795e97b5e97b5f1785e97c5ed7d5f4f73dcf73dcf93def2bd2f4bd2f6be2f2bd2f6be2f8be9ee7b9ee7b9f27bde17a5ed7a5ed7d5e57a5ed7b5f17e3e8fa3e8fa3e8fabc2f2bcaf2bd2f6bbaf2bd2f4bdaf6789e67a1e87b1e3785e5785e57a5ed775e57a5e97b5ecf13ccf43d0f43c6eebcaf4bc2f4bdaeebcaf4bd2f4bd9e2789e8789e678ddd795e5785e97b5dd785e5795e97b3c4f23d0f13ccf1bbaf0bd2f0bcaf4bbaf0bd2f4bdaf6789e2789e2799e3775e1795e57a5ed785e57b5e97b5ecf13ccf43d0f43c6eebc2f2bcaf4bdaf0bcaf6bcaf6be1e87a1e87a1e87a5dd785e5795e97b5e1795e9795ed7c3d0f43d0f43d0f4bbaf0bcaf2bd2f4bc2f2bd2f4bdaf6789e67a1e8799e3775e1795e57a5e9785e57a5e57b5ecf13ccf43d0f33c6eebc2f2bc2f2bdaeebc2f2bd2f4bd9e2799e87a1e878ddd785e5785e57a5dd785e97a5ed7b3c4f13c4f13ccf1 else 0xbe2f8beafabf2febdafabf2fcbf2fe7e9fe802007f9fb7b5f17e5f17d5f97b5f17d5f97e5fcfd3f4fd3f4ff3f6f6be2fabeafcbf2f8beafcbeafebf9fa7fa00801fe7eded7c5f57c5f57e5e97c5f97d5fd7f3f4fe3f4fd3fcfdbdaf8be2f8beafcbdaf8beafcbf2fe7e9fa7e9fa7f9fb7b5e97c5f17d5f97a5f17d5f57d5fcfd3f8fd3f4fd3f6f4be2fabe2fabfaf6be2fabeafcc02008020080200805e97c5f17c5f57f5ed7c5f57d5f97e3f4fd3f4fd3f4fdbd2f6be2f8beafcbdaf8beafabf2fc7e9fa7e9fa7e9fb7a5ed7c5f17d5f57b5f17d5f17e5f4fa3f0fd3f4fc3eaf4bd2f8bdafabeaf4bdafabe2fabf9fa7e9fa7e9fa7ede97a5f17b5f17d5e97b5f17d5f17d3dcf93e8fa3e4f7bd2f4bdaf8beafabd2f8beafabeafe7e9fc7e9fa7e9fb7a5e97b5f17d5f57a5f17d5f57d5f8fd3f8fd3f4fd3f6f4bd2f6bdaf8beaf2bdaf8be2f8bf1f47d9f47d1f47d5e97a5ed7b5f17d5e57b5f17c5f17d3dcf93e8fa3e4f7bcaf6be2f6beafabd2f6be2f8beafe7e9fa7e9fa7e9fb795ed7b5ed7c5f57a5ed7c5ed7d5f8fa3e8fa3e8fa3eaf2bdaf6bd2f8beaf2bd2f8bdafabf1f47e1fa7e9fa7d5e57b5e97a5ed7d5e57a5ed7b5f17d3dcf93e8fa3e0f7))) : Nat) >>> (179*(i%22))) % 2^179
def ew8 (i : Nat) := (ew8d (ew8i (i/1)) >>> (179*(i%1))) % 2^179
abbrev EC (j c u r : Nat) := let v := WagonKilo.digit (ew8 (64*j+c/8)) r
  v ≤ 390 ∧ (v:ℤ) + phi lab base r (j+1) (c,u) + 64 + WagonPrices.scale r * 64 ≤ 512
abbrev EB (j g : Nat) := (List.range 8).all fun k => (A251Phase.ts (8*g+k)).all fun u => AllN 18 (EC j (8*g+k) u)
def floorOK (j i g : Nat) := let e := entry (Packed.cert 0) j i; let s := e/256%512+bits (j+1) (8*g); let x := valD e + A251Phase.Q8 (e/256/512/256) +64
 decide (0≤x ∧ x≤140 ∧ s<512) && ((pw (j+1) s + coefV*x.toNat + ew8 (64*j+g)) &&& flagsV == flagsV)
def band (j i g : Nat) := floorOK j i g || (List.range 8).all (fun k => cell j i (8*g+k))
theorem allBnd {j i : Nat} (hj : j<6) (hi : i<Packed.sz j) : entry (Packed.cert 0) j i/256/512/256 < 512 := by
 have H : AllN 6 (fun j => AllN (Packed.sz j) (fun i => entry (Packed.cert 0) j i/256/512/256 < 512)=true)=true := by decide +kernel
 exact grab (i:=i) (p:=fun k => entry (Packed.cert 0) j k/256/512/256 < 512) (grab (i:=j) (p:=fun l => AllN (Packed.sz l) (fun k => entry (Packed.cert 0) l k/256/512/256 < 512)=true) H hj) hi
theorem band_ok {j i c r : Nat} (hj : j<6) (hi : i<Packed.sz j) (hc : c<512) (hr : r<18) (ev : EB j (c/8)=true) (ok : band j i (c/8)=true) : rowOK (Packed.cert r) r j i c = true := by
 have rep : 8*(c/8)+c%8 = c := by omega
 rcases Bool.or_eq_true_iff.mp ok with h|h
 · let e := entry (Packed.cert 0) j i; let b := e/256/512/256; let u := A251Phase.need b c
   let s := e/256%512 + bits (j+1) (8*(c/8)); let f := valD e + A251Phase.Q8 b
   have hh : bits (j+1) (8*(c/8)) = bits (j+1) c := by
     have ha : (8*(c/8))/128=c/128 := by omega
     simp only [bits,ha]
   have hm : u ∈ A251Phase.ts c := A251Phase.demandMem (allBnd (j:=j) (i:=i) hj hi) hc
   have er := List.all_eq_true.mp ev (c%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
   rw [rep] at er
   have ec (x : Nat) (hx : x<18) : EC j c u x := grab (p:=EC j c u) (i:=x) (List.all_eq_true.mp er u hm) hx
   change (decide (0≤f+64 ∧ f+64≤140 ∧ s<512) && ((pw (j+1) s + coefV*(f+64).toNat + ew8 (64*j+c/8)) &&& flagsV == flagsV))=true at h
   simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
   obtain ⟨⟨lo,up,hs⟩,gate⟩ := h
   have jp : j+1<7 := by omega
   have sm (k : Nat) (hk : k≤r) : digit (pw (j+1) s) k + digit coefV k*(f+64).toNat + digit (ew8 (64*j+c/8)) k<1024 := by
     have kr : k<18 := by omega
     have pe := (pre jp hs kr).1; have ce := (ec _ kr).1; rw [(cpr kr).1]; split <;> omega
   obtain ⟨cb,cd⟩ := ec _ hr; obtain ⟨_,pd⟩ := pre jp hs hr
   have x := WagonKilo.lanes_sound gate (cpr hr).2 sm (512-digit (ew8 (64*j+c/8)) r) (by omega)
   rw [(cpr hr).1] at x
   change (_ || test (Packed.cert r) r (j+1) c u _ f)=true; rw [Bool.or_eq_true]; right
   unfold test; simp only [Bool.or_eq_true,decide_eq_true_eq]; left
   have p : phi lab base r (j+1) (c,u) ≤ WagonPrices.scale r*f + mn (Packed.cert r) (j+1) s := by
     unfold WagonPrices.scale at cd ⊢; split_ifs at * <;> omega
   simpa only [s,e,hh,entry,Packed.cert] using p
 · have p := List.all_eq_true.mp h (c%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
   rw [rep] at p; exact cell_ok hj hr p
end WagonLeft.Vector
end
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
section
namespace WagonLeft.Vector
open WagonProfiles
open WagonKilo WagonMiddle WagonCore A251Phase
def ecomp (j g : Nat) := 0x781e0781e0781e0781e0781e0781e0681a0681a0681a0 - ew8 (64*j+g)
abbrev ECmp (j g r : Nat) := digit (ew8 (64*j+g)) r ≤ 390 ∧ digit (ecomp j g) r + digit (ew8 (64*j+g)) r + digit coefV r * 32 = 512
theorem ecomp_spec {j g r : Nat} (hj : j<6) (hg : g<64) (hr : r<18) : ECmp j g r := by
 have h : AllN 6 (fun j => AllN 64 (fun g => AllN 18 (ECmp j g)=true)=true)=true := by decide +kernel
 exact grab (grab (grab h hj) hg) hr
def epCell (j c u : Nat) := let a := A251Phase.label c u; let z := 32 - A251Phase.d c u
 decide (a<310 ∧ 0≤z ∧ z≤38) && ((cv (j+1) a + coefV*z.toNat + ecomp j (c/8)) &&& flagsV == flagsV)
def epBand (j g : Nat) := (List.range 8).all fun k => (A251Phase.ts (8*g+k)).all (epCell j (8*g+k))
theorem epCell_sound {j c u r : Nat} (hj : j<6) (hc : c/8<64) (hr : r<18) (h : epCell j c u = true) : EC j c u r := by
 simp only [epCell,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 obtain ⟨⟨ha,lo,hu⟩,chk⟩ := h
 let z := 32 - A251Phase.d c u; let a := A251Phase.label c u
 have nz : (z.toNat:ℤ)=z := Int.toNat_of_nonneg lo
 have hz : z.toNat ≤ 38 := by omega
 have jp : j+1<7 := by omega
 have sm (k : Nat) (hk : k≤r) : digit (cv (j+1) a) k + digit coefV k *z.toNat + digit (ecomp j (c/8)) k < 1024 := by
   have kr : k<18 := by omega
   have H := (coeV jp ha kr).1; have B := (ecomp_spec hj hc kr).2
   rw [(cpr kr).1] at *; dsimp [a] at *; split_ifs at * <;> omega
 have C := ecomp_spec hj hc hr; obtain ⟨_,HC⟩ := coeV jp ha hr
 have W := WagonKilo.lanes_sound chk (cpr hr).2 sm (digit (ew8 (64*j+c/8)) r + digit coefV r * 32) (by have := C.2; omega)
 rw [(cpr hr).1] at W
 refine ⟨C.1,?_⟩
 change (_:ℤ)+(v a (idx r (j+1))+(if r<6 then (3:ℤ) else 1)*A251Phase.d c u)+64+WagonPrices.scale r*64 ≤ 512
 unfold WagonPrices.scale at HC ⊢; dsimp [a,z] at *; split_ifs at * <;> omega
theorem epBand_sound {j g : Nat} (hj : j<6) (hg : g<64) (h : epBand j g=true) : EB j g=true := by
 apply List.all_eq_true.mpr; intro k hk; apply List.all_eq_true.mpr; intro u hu
 apply List.all_eq_true.mpr; intro r hr; apply decide_eq_true
 have kr := List.mem_range.mp hk
 exact epCell_sound hj (by omega) (List.mem_range.mp hr) (List.all_eq_true.mp (List.all_eq_true.mp h k hk) u hu)
theorem eeFull : (List.range 6).all (fun j => (List.range 64).all (epBand j))=true := by decide +kernel
theorem ee {j g} (hj : j<6) (hg : g<64) : EB j g=true := epBand_sound hj hg (List.all_eq_true.mp (List.all_eq_true.mp eeFull _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr hg))
def qw (j h : Nat) : Nat := match 4*j+h with
 | 0 => 0x5b16d5b56d5b9705b16d5b96f5c170340d0340d0348d0
 | 1 => 0x5bd715c9715c9745c1715c9725cd74370dc370dc378dc
 | 2 => 0x5b96f5bd6f5c1715b96f5c1705c97134cd5358d6360d3
 | 3 => 0x5bd715c9715c9745c1715c9725cd74370dc370dc378dc
 | 4 => 0x5b16e5b96d5bd705b16d5bd6e5c17134cd5358d6354d3
 | 5 => 0x5c1725c9715cd745c1715cd725d174370de37cdf384dc
 | 6 => 0x5b56e5c16e5c1715b56f5c1705c17134cd5358d6354d3
 | 7 => 0x5c1725c9715cd745c1715cd725d174370de37cdf384dc
 | 8 => 0x5b56d5b96e5bd705b56e5bd6f5bd70340d234cd3348d3
 | 9 => 0x5c1715cd715c9735c1715c9735cd74370dc370dc374dc
 | 10 => 0x5b56e5c16e5bd715b56e5c1705c572358d6358d6358d6
 | 11 => 0x5c1715cd715c9735c1715c9735cd74370dc370dc374dc
 | 12 => 0x5b16d5b96d5b9705b16d5bd6e5c17134cd334cd334cd3
 | 13 => 0x5c1715c9715c9735c1715cd725d174370dc370dc378dc
 | 14 => 0x5b56f5bd6f5c1715b96f5c1705c57134cd5364d6360d3
 | 15 => 0x5c1715c9715c9735c1715cd725d174370dc370dc378dc
 | 16 => 0x5b56e5b96e5bd705b56e5bd6f5c17134cd4358d6350d6
 | 17 => 0x5c1725c9715cd745c1715cd725cd74370dd37cdc378dc
 | 18 => 0x5b56e5bd6f5c1705b96f5c16f5c572358d8364d635cd6
 | 19 => 0x5c1725c9715cd745c1715cd725cd74370dd37cdc378dc
 | 20 => 0x5b16d5b96d5b9705b16d5b96e5c170340d234cd3348d0
 | 21 => 0x5c1715c9715c9735c1715c9725cd74370de37cdf374dc
 | 22 => 0x5b56f5bd6e5bd705b56e5c1705c572358d6358d6358d6
 | 23 => 0x5c1715c9715c9735c1715c9725cd74370de37cdf374dc
 | _ => 0
abbrev QC (j g r : Nat) := digit (qw j (g/16)) r ≤ digit (ew8 (64*j+g)) r
theorem qspec {j g r : Nat} (hj : j<6) (hg : g<64) (hr : r<18) : QC j g r := by
 have ok : AllN 6 (fun j => AllN 64 (fun g => AllN 18 (QC j g)=true)=true)=true := by decide +kernel
 exact grab (grab (grab ok hj) hg) hr
def qfloor (j i g : Nat) := let e := entry (Packed.cert 0) j i; let s := e/256%512+bits (j+1) (128*g); let x := valD e + A251Phase.Q8 (e/256/512/256) +64
 decide (0≤x ∧ x≤140 ∧ s<512) && ((pw (j+1) s + coefV*x.toNat + qw j g) &&& flagsV == flagsV)
def quarter (j i g : Nat) := qfloor j i g || (List.range 16).all (fun k => band j i (16*g+k))
theorem quarter_sound {j i c r : Nat} (hj : j<6) (hi : i<Packed.sz j) (hc : c<512) (hr : r<18) (ok : quarter j i (c/128)=true) : rowOK (Packed.cert r) r j i c = true := by
 have rep : 128*(c/128)+c%128 = c := by omega
 rcases Bool.or_eq_true_iff.mp ok with h|h
 · let e := entry (Packed.cert 0) j i; let b := e/256/512/256; let u := A251Phase.need b c
   let s := e/256%512 + bits (j+1) (128*(c/128)); let f := valD e + A251Phase.Q8 b
   have hh : bits (j+1) (128*(c/128)) = bits (j+1) c := by
     have ha : (128*(c/128))/128=c/128 := by omega
     simp only [bits,ha]
   have hm : u ∈ A251Phase.ts c := A251Phase.demandMem (allBnd (j:=j) (i:=i) hj hi) hc
   have er := List.all_eq_true.mp (ee hj (show c/8<64 by omega)) (c%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
   rw [show 8*(c/8)+c%8=c by omega] at er
   have ec (x : Nat) (hx : x<18) : digit (qw j (c/128)) x ≤ 390 ∧ (digit (qw j (c/128)) x:ℤ) + phi lab base x (j+1) (c,u) + 64 + WagonPrices.scale x * 64 ≤ 512 := by
     have ec0 := grab (p:=EC j c u) (i:=x) (List.all_eq_true.mp er u hm) hx
     have cmp := qspec (j:=j) (g:=c/8) (r:=x) hj (by omega) hx
     unfold QC at cmp
     rw [show c/8/16=c/128 by omega] at cmp
     obtain ⟨xx, yy⟩ := ec0; exact ⟨by omega,by omega⟩
   change (decide (0≤f+64 ∧ f+64≤140 ∧ s<512) && ((pw (j+1) s + coefV*(f+64).toNat + qw j (c/128)) &&& flagsV == flagsV))=true at h
   simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
   obtain ⟨⟨lo,up,hs⟩,gate⟩ := h
   have jp : j+1<7 := by omega
   have sm (k : Nat) (hk : k≤r) : digit (pw (j+1) s) k + digit coefV k*(f+64).toNat + digit (qw j (c/128)) k<1024 := by
     have kr : k<18 := by omega
     have pe := (pre jp hs kr).1; have ce := (ec _ kr).1; rw [(cpr kr).1]; split <;> omega
   obtain ⟨cb,cd⟩ := ec _ hr; obtain ⟨_,pd⟩ := pre jp hs hr
   have x := WagonKilo.lanes_sound gate (cpr hr).2 sm (512-digit (qw j (c/128)) r) (by omega)
   rw [(cpr hr).1] at x
   change (_ || test (Packed.cert r) r (j+1) c u _ f)=true; rw [Bool.or_eq_true]; right
   unfold test; simp only [Bool.or_eq_true,decide_eq_true_eq]; left
   have p : phi lab base r (j+1) (c,u) ≤ WagonPrices.scale r*f + mn (Packed.cert r) (j+1) s := by
     unfold WagonPrices.scale at cd ⊢; split_ifs at * <;> omega
   simpa only [s,e,hh,entry,Packed.cert] using p
 · have H := List.all_eq_true.mp h (c/8%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
   rw [show 16*(c/128)+c/8%16=c/8 by omega] at H
   exact band_ok hj hi hc hr (ee hj (by omega)) H
def BR (j a b : Nat) : Prop := ∀ (i g : Nat), a ≤ i → i < b → g < 4 → quarter j i g = true
private def field (i g : Nat) := if i<130 then quarter 0 (i-0) g else if i<609 then quarter 1 (i-130) g else if i<831 then quarter 2 (i-609) g else if i<1424 then quarter 3 (i-831) g else if i<2874 then quarter 4 (i-1424) g else quarter 5 (i-2874) g
private structure Ribbon where
 stop : Nat
 valid : ∀ i<stop, ∀ g<4, field i g=true
private def baseRibbon : Ribbon := ⟨0,by intro i hi; omega⟩
private def march (s : Ribbon) (d : Nat) (h : rect field s.stop d 4=true) : Ribbon := ⟨s.stop+d, by
 intro i hi g hg; by_cases e : i<s.stop
 · exact s.valid i e g hg
 · exact of_rect h (by omega) hi hg⟩
private def atEnd (s : Ribbon) (k : Nat) (h : s.stop=k) : Ribbon := ⟨k, by rw [←h]; exact s.valid⟩
def q12 := march baseRibbon 12 (by decide +kernel)
def q24 := march q12 12 (by decide +kernel)
def q36 := march q24 12 (by decide +kernel)
def q48 := march q36 12 (by decide +kernel)
def q60 := march q48 12 (by decide +kernel)
def q72 := march q60 12 (by decide +kernel)
def q84 := march q72 12 (by decide +kernel)
def q96 := march q84 12 (by decide +kernel)
def q108 := march q96 12 (by decide +kernel)
def q120 := march q108 12 (by decide +kernel)
def q132 := march q120 12 (by decide +kernel)
def q144 := atEnd (march q132 12 (by decide +kernel)) 144 rfl
def q156 := march q144 12 (by decide +kernel)
def q168 := march q156 12 (by decide +kernel)
def q180 := march q168 12 (by decide +kernel)
def q192 := march q180 12 (by decide +kernel)
def q204 := march q192 12 (by decide +kernel)
def q216 := march q204 12 (by decide +kernel)
def q228 := march q216 12 (by decide +kernel)
def q240 := march q228 12 (by decide +kernel)
def q252 := march q240 12 (by decide +kernel)
def q264 := march q252 12 (by decide +kernel)
def q276 := march q264 12 (by decide +kernel)
def q288 := atEnd (march q276 12 (by decide +kernel)) 288 rfl
def q300 := march q288 12 (by decide +kernel)
def q312 := march q300 12 (by decide +kernel)
def q324 := march q312 12 (by decide +kernel)
def q336 := march q324 12 (by decide +kernel)
def q348 := march q336 12 (by decide +kernel)
def q360 := march q348 12 (by decide +kernel)
def q372 := march q360 12 (by decide +kernel)
def q384 := march q372 12 (by decide +kernel)
def q396 := march q384 12 (by decide +kernel)
def q408 := march q396 12 (by decide +kernel)
def q420 := march q408 12 (by decide +kernel)
def q432 := atEnd (march q420 12 (by decide +kernel)) 432 rfl
def q444 := march q432 12 (by decide +kernel)
def q456 := march q444 12 (by decide +kernel)
def q468 := march q456 12 (by decide +kernel)
def q480 := march q468 12 (by decide +kernel)
def q492 := march q480 12 (by decide +kernel)
def q504 := march q492 12 (by decide +kernel)
def q516 := march q504 12 (by decide +kernel)
def q528 := march q516 12 (by decide +kernel)
def q540 := march q528 12 (by decide +kernel)
def q552 := march q540 12 (by decide +kernel)
def q564 := march q552 12 (by decide +kernel)
def q576 := atEnd (march q564 12 (by decide +kernel)) 576 rfl
def q588 := march q576 12 (by decide +kernel)
def q600 := march q588 12 (by decide +kernel)
def q612 := march q600 12 (by decide +kernel)
def q624 := march q612 12 (by decide +kernel)
def q636 := march q624 12 (by decide +kernel)
def q648 := march q636 12 (by decide +kernel)
def q660 := march q648 12 (by decide +kernel)
def q672 := march q660 12 (by decide +kernel)
def q684 := march q672 12 (by decide +kernel)
def q696 := march q684 12 (by decide +kernel)
def q708 := march q696 12 (by decide +kernel)
def q720 := atEnd (march q708 12 (by decide +kernel)) 720 rfl
def q732 := march q720 12 (by decide +kernel)
def q744 := march q732 12 (by decide +kernel)
def q756 := march q744 12 (by decide +kernel)
def q768 := march q756 12 (by decide +kernel)
def q780 := march q768 12 (by decide +kernel)
def q792 := march q780 12 (by decide +kernel)
def q804 := march q792 12 (by decide +kernel)
def q816 := march q804 12 (by decide +kernel)
def q828 := march q816 12 (by decide +kernel)
def q840 := march q828 12 (by decide +kernel)
def q852 := march q840 12 (by decide +kernel)
def q864 := atEnd (march q852 12 (by decide +kernel)) 864 rfl
def q876 := march q864 12 (by decide +kernel)
def q888 := march q876 12 (by decide +kernel)
def q900 := march q888 12 (by decide +kernel)
def q912 := march q900 12 (by decide +kernel)
def q924 := march q912 12 (by decide +kernel)
def q936 := march q924 12 (by decide +kernel)
def q948 := march q936 12 (by decide +kernel)
def q960 := march q948 12 (by decide +kernel)
def q972 := march q960 12 (by decide +kernel)
def q984 := march q972 12 (by decide +kernel)
def q996 := march q984 12 (by decide +kernel)
def q1008 := atEnd (march q996 12 (by decide +kernel)) 1008 rfl
def q1020 := march q1008 12 (by decide +kernel)
def q1032 := march q1020 12 (by decide +kernel)
def q1044 := march q1032 12 (by decide +kernel)
def q1056 := march q1044 12 (by decide +kernel)
def q1068 := march q1056 12 (by decide +kernel)
def q1080 := march q1068 12 (by decide +kernel)
def q1092 := march q1080 12 (by decide +kernel)
def q1104 := march q1092 12 (by decide +kernel)
def q1116 := march q1104 12 (by decide +kernel)
def q1128 := march q1116 12 (by decide +kernel)
def q1140 := march q1128 12 (by decide +kernel)
def q1152 := atEnd (march q1140 12 (by decide +kernel)) 1152 rfl
def q1164 := march q1152 12 (by decide +kernel)
def q1176 := march q1164 12 (by decide +kernel)
def q1188 := march q1176 12 (by decide +kernel)
def q1200 := march q1188 12 (by decide +kernel)
def q1212 := march q1200 12 (by decide +kernel)
def q1224 := march q1212 12 (by decide +kernel)
def q1236 := march q1224 12 (by decide +kernel)
def q1248 := march q1236 12 (by decide +kernel)
def q1260 := march q1248 12 (by decide +kernel)
def q1272 := march q1260 12 (by decide +kernel)
def q1284 := march q1272 12 (by decide +kernel)
def q1296 := atEnd (march q1284 12 (by decide +kernel)) 1296 rfl
def q1308 := march q1296 12 (by decide +kernel)
def q1320 := march q1308 12 (by decide +kernel)
def q1332 := march q1320 12 (by decide +kernel)
def q1344 := march q1332 12 (by decide +kernel)
def q1356 := march q1344 12 (by decide +kernel)
def q1368 := march q1356 12 (by decide +kernel)
def q1380 := march q1368 12 (by decide +kernel)
def q1392 := march q1380 12 (by decide +kernel)
def q1404 := march q1392 12 (by decide +kernel)
def q1416 := march q1404 12 (by decide +kernel)
def q1428 := march q1416 12 (by decide +kernel)
def q1440 := atEnd (march q1428 12 (by decide +kernel)) 1440 rfl
def q1452 := march q1440 12 (by decide +kernel)
def q1464 := march q1452 12 (by decide +kernel)
def q1476 := march q1464 12 (by decide +kernel)
def q1488 := march q1476 12 (by decide +kernel)
def q1500 := march q1488 12 (by decide +kernel)
def q1512 := march q1500 12 (by decide +kernel)
def q1524 := march q1512 12 (by decide +kernel)
def q1536 := march q1524 12 (by decide +kernel)
def q1548 := march q1536 12 (by decide +kernel)
def q1560 := march q1548 12 (by decide +kernel)
def q1572 := march q1560 12 (by decide +kernel)
def q1584 := atEnd (march q1572 12 (by decide +kernel)) 1584 rfl
def q1596 := march q1584 12 (by decide +kernel)
def q1608 := march q1596 12 (by decide +kernel)
def q1620 := march q1608 12 (by decide +kernel)
def q1632 := march q1620 12 (by decide +kernel)
def q1644 := march q1632 12 (by decide +kernel)
def q1656 := march q1644 12 (by decide +kernel)
def q1668 := march q1656 12 (by decide +kernel)
def q1680 := march q1668 12 (by decide +kernel)
def q1692 := march q1680 12 (by decide +kernel)
def q1704 := march q1692 12 (by decide +kernel)
def q1716 := march q1704 12 (by decide +kernel)
def q1728 := atEnd (march q1716 12 (by decide +kernel)) 1728 rfl
def q1740 := march q1728 12 (by decide +kernel)
def q1752 := march q1740 12 (by decide +kernel)
def q1764 := march q1752 12 (by decide +kernel)
def q1776 := march q1764 12 (by decide +kernel)
def q1788 := march q1776 12 (by decide +kernel)
def q1800 := march q1788 12 (by decide +kernel)
def q1812 := march q1800 12 (by decide +kernel)
def q1824 := march q1812 12 (by decide +kernel)
def q1836 := march q1824 12 (by decide +kernel)
def q1848 := march q1836 12 (by decide +kernel)
def q1860 := march q1848 12 (by decide +kernel)
def q1872 := atEnd (march q1860 12 (by decide +kernel)) 1872 rfl
def q1884 := march q1872 12 (by decide +kernel)
def q1896 := march q1884 12 (by decide +kernel)
def q1908 := march q1896 12 (by decide +kernel)
def q1920 := march q1908 12 (by decide +kernel)
def q1932 := march q1920 12 (by decide +kernel)
def q1944 := march q1932 12 (by decide +kernel)
def q1956 := march q1944 12 (by decide +kernel)
def q1968 := march q1956 12 (by decide +kernel)
def q1980 := march q1968 12 (by decide +kernel)
def q1992 := march q1980 12 (by decide +kernel)
def q2004 := march q1992 12 (by decide +kernel)
def q2016 := atEnd (march q2004 12 (by decide +kernel)) 2016 rfl
def q2028 := march q2016 12 (by decide +kernel)
def q2040 := march q2028 12 (by decide +kernel)
def q2052 := march q2040 12 (by decide +kernel)
def q2064 := march q2052 12 (by decide +kernel)
def q2076 := march q2064 12 (by decide +kernel)
def q2088 := march q2076 12 (by decide +kernel)
def q2100 := march q2088 12 (by decide +kernel)
def q2112 := march q2100 12 (by decide +kernel)
def q2124 := march q2112 12 (by decide +kernel)
def q2136 := march q2124 12 (by decide +kernel)
def q2148 := march q2136 12 (by decide +kernel)
def q2160 := atEnd (march q2148 12 (by decide +kernel)) 2160 rfl
def q2172 := march q2160 12 (by decide +kernel)
def q2184 := march q2172 12 (by decide +kernel)
def q2196 := march q2184 12 (by decide +kernel)
def q2208 := march q2196 12 (by decide +kernel)
def q2220 := march q2208 12 (by decide +kernel)
def q2232 := march q2220 12 (by decide +kernel)
def q2244 := march q2232 12 (by decide +kernel)
def q2256 := march q2244 12 (by decide +kernel)
def q2268 := march q2256 12 (by decide +kernel)
def q2280 := march q2268 12 (by decide +kernel)
def q2292 := march q2280 12 (by decide +kernel)
def q2304 := atEnd (march q2292 12 (by decide +kernel)) 2304 rfl
def q2316 := march q2304 12 (by decide +kernel)
def q2328 := march q2316 12 (by decide +kernel)
def q2340 := march q2328 12 (by decide +kernel)
def q2352 := march q2340 12 (by decide +kernel)
def q2364 := march q2352 12 (by decide +kernel)
def q2376 := march q2364 12 (by decide +kernel)
def q2388 := march q2376 12 (by decide +kernel)
def q2400 := march q2388 12 (by decide +kernel)
def q2412 := march q2400 12 (by decide +kernel)
def q2424 := march q2412 12 (by decide +kernel)
def q2436 := march q2424 12 (by decide +kernel)
def q2448 := atEnd (march q2436 12 (by decide +kernel)) 2448 rfl
def q2460 := march q2448 12 (by decide +kernel)
def q2472 := march q2460 12 (by decide +kernel)
def q2484 := march q2472 12 (by decide +kernel)
def q2496 := march q2484 12 (by decide +kernel)
def q2508 := march q2496 12 (by decide +kernel)
def q2520 := march q2508 12 (by decide +kernel)
def q2532 := march q2520 12 (by decide +kernel)
def q2544 := march q2532 12 (by decide +kernel)
def q2556 := march q2544 12 (by decide +kernel)
def q2568 := march q2556 12 (by decide +kernel)
def q2580 := march q2568 12 (by decide +kernel)
def q2592 := atEnd (march q2580 12 (by decide +kernel)) 2592 rfl
def q2604 := march q2592 12 (by decide +kernel)
def q2616 := march q2604 12 (by decide +kernel)
def q2628 := march q2616 12 (by decide +kernel)
def q2640 := march q2628 12 (by decide +kernel)
def q2652 := march q2640 12 (by decide +kernel)
def q2664 := march q2652 12 (by decide +kernel)
def q2676 := march q2664 12 (by decide +kernel)
def q2688 := march q2676 12 (by decide +kernel)
def q2700 := march q2688 12 (by decide +kernel)
def q2712 := march q2700 12 (by decide +kernel)
def q2724 := march q2712 12 (by decide +kernel)
def q2736 := atEnd (march q2724 12 (by decide +kernel)) 2736 rfl
def q2748 := march q2736 12 (by decide +kernel)
def q2760 := march q2748 12 (by decide +kernel)
def q2772 := march q2760 12 (by decide +kernel)
def q2784 := march q2772 12 (by decide +kernel)
def q2796 := march q2784 12 (by decide +kernel)
def q2808 := march q2796 12 (by decide +kernel)
def q2820 := march q2808 12 (by decide +kernel)
def q2832 := march q2820 12 (by decide +kernel)
def q2844 := march q2832 12 (by decide +kernel)
def q2856 := march q2844 12 (by decide +kernel)
def q2868 := march q2856 12 (by decide +kernel)
def q2880 := atEnd (march q2868 12 (by decide +kernel)) 2880 rfl
def q2892 := march q2880 12 (by decide +kernel)
def q2904 := march q2892 12 (by decide +kernel)
def q2916 := march q2904 12 (by decide +kernel)
def q2928 := march q2916 12 (by decide +kernel)
def q2940 := march q2928 12 (by decide +kernel)
def q2952 := march q2940 12 (by decide +kernel)
def q2964 := march q2952 12 (by decide +kernel)
def q2976 := march q2964 12 (by decide +kernel)
def q2988 := march q2976 12 (by decide +kernel)
def q3000 := march q2988 12 (by decide +kernel)
def q3012 := march q3000 12 (by decide +kernel)
def q3024 := atEnd (march q3012 12 (by decide +kernel)) 3024 rfl
def q3036 := march q3024 12 (by decide +kernel)
def q3048 := march q3036 12 (by decide +kernel)
def q3060 := march q3048 12 (by decide +kernel)
def q3072 := march q3060 12 (by decide +kernel)
def q3084 := march q3072 12 (by decide +kernel)
def q3096 := march q3084 12 (by decide +kernel)
def q3108 := march q3096 12 (by decide +kernel)
def q3120 := march q3108 12 (by decide +kernel)
def q3132 := march q3120 12 (by decide +kernel)
def q3144 := march q3132 12 (by decide +kernel)
def q3156 := march q3144 12 (by decide +kernel)
def q3168 := atEnd (march q3156 12 (by decide +kernel)) 3168 rfl
def q3180 := march q3168 12 (by decide +kernel)
def q3192 := march q3180 12 (by decide +kernel)
def q3204 := march q3192 12 (by decide +kernel)
def q3216 := march q3204 12 (by decide +kernel)
def q3228 := march q3216 12 (by decide +kernel)
def q3240 := march q3228 12 (by decide +kernel)
def q3252 := march q3240 12 (by decide +kernel)
def q3264 := march q3252 12 (by decide +kernel)
def q3276 := march q3264 12 (by decide +kernel)
def q3288 := march q3276 12 (by decide +kernel)
def q3300 := march q3288 12 (by decide +kernel)
def q3312 := atEnd (march q3300 12 (by decide +kernel)) 3312 rfl
def q3324 := march q3312 12 (by decide +kernel)
def q3336 := march q3324 12 (by decide +kernel)
def q3348 := march q3336 12 (by decide +kernel)
def q3360 := march q3348 12 (by decide +kernel)
def q3372 := march q3360 12 (by decide +kernel)
def q3379 := atEnd (march q3372 7 (by decide +kernel)) 3379 rfl
theorem V0 : BR 0 0 130 := by
 intro i g _ hi hg
 have p := q3379.valid (0+i) (show 0+i<3379 by omega) g hg
 simpa only [field,if_pos (show  0+i<130 by omega),show 0+i-0=i by omega] using p
theorem V1 : BR 1 0 479 := by
 intro i g _ hi hg
 have p := q3379.valid (130+i) (show 130+i<3379 by omega) g hg
 simpa only [field,if_neg (show ¬ 130+i<130 by omega),if_pos (show  130+i<609 by omega),show 130+i-130=i by omega] using p
theorem V2 : BR 2 0 222 := by
 intro i g _ hi hg
 have p := q3379.valid (609+i) (show 609+i<3379 by omega) g hg
 simpa only [field,if_neg (show ¬ 609+i<130 by omega),if_neg (show ¬ 609+i<609 by omega),if_pos (show  609+i<831 by omega),show 609+i-609=i by omega] using p
theorem V3 : BR 3 0 593 := by
 intro i g _ hi hg
 have p := q3379.valid (831+i) (show 831+i<3379 by omega) g hg
 simpa only [field,if_neg (show ¬ 831+i<130 by omega),if_neg (show ¬ 831+i<609 by omega),if_neg (show ¬ 831+i<831 by omega),if_pos (show  831+i<1424 by omega),show 831+i-831=i by omega] using p
theorem V4 : BR 4 0 1450 := by
 intro i g _ hi hg
 have p := q3379.valid (1424+i) (show 1424+i<3379 by omega) g hg
 simpa only [field,if_neg (show ¬ 1424+i<130 by omega),if_neg (show ¬ 1424+i<609 by omega),if_neg (show ¬ 1424+i<831 by omega),if_neg (show ¬ 1424+i<1424 by omega),if_pos (show  1424+i<2874 by omega),show 1424+i-1424=i by omega] using p
theorem V5 : BR 5 0 505 := by
 intro i g _ hi hg
 have p := q3379.valid (2874+i) (show 2874+i<3379 by omega) g hg
 simpa only [field,if_neg (show ¬ 2874+i<130 by omega),if_neg (show ¬ 2874+i<609 by omega),if_neg (show ¬ 2874+i<831 by omega),if_neg (show ¬ 2874+i<1424 by omega),if_neg (show ¬ 2874+i<2874 by omega),show 2874+i-2874=i by omega] using p
end WagonLeft.Vector
namespace WagonLeft
open Vector
def coverFast (r j : Nat) : Prop := ∀ i<(Packed.cert r).size j, ∀ c<512, rowOK (Packed.cert r) r j i c=true
section
open WagonLeft.Vector WagonKilo WagonMiddle WagonCore WagonBoundary WagonProfiles
private def bootCeil (s : Nat) : Nat := (0xf5fed6ee7ef3dcc1bb4e27973e7df5eed5ce7d27f9c172bf879e7af6f5fad66e7ded6ac19936879bf0e5f5ded6ae7b3259c14f0d4797a64ef5fed6ee7ef3dcc1bb4e27973af6f5eed5ce7d27f2c172bf079cb46df5fad66e7ded59c1993547979ecef5ded59e7b26afc14deca792d815f5fed6ee7ef3dcc1bb4e279734f1f5eed5ce7d27dcc172be27972be3f5fad66e7ded52c19934179553dff5ded52e7b1da5c14d38d7894cbaf5fed6ee7ef3dcc1bb4e27972be3f5eed5ce7d27b2c172bd078c9ad6f5fad66e7ded48c19930c79607ddf5ded58e7b2024c14d12d796cc3ef5fed6ee7ef3dcc1bb4e27973e7df5eed5ce7d27f9c172bf879e7af6f5fad66e7ded6ac19936879bf0e5f5ded6ae7b3259c14f0d4797a647f5fed6ee7ef3dcc1bb4e27973af6f5eed5ce7d27f2c172bf079cb46bf5fad66e7ded59c1993547979ec7f5ded59e7b22aac14de9e78d0a11f5fed6ee7ef3dcc1bb4e279734f1f5eed5ce7d27dcc172be27972be3f5fad66e7ded52c19934179553dff5ded52e7b1d9bc14d38b7880737f5fed6ee7ef3dcc1bb4e27972be3f5eed5ce7d27cec172bc37939442f5fad66e7ded48c19930c79242b9f5ded49e7b1613c14d1097944197 >>> (7*s)) % 128
private def bootLow (j s : Nat) := Packed.pi (512*j + s % width j)
private def bootNeg (x : Nat) := flagsV - Packed.pd x
private abbrev BootDig (x r : Nat) := digit (Packed.pd x) r < 256 ∧ digit (bootNeg x) r + digit (Packed.pd x) r = 512
private theorem bootDig {x r : Nat} (hx : x < 128) (hr : r < 18) : BootDig x r := by
  have z : AllN 128 (fun x => AllN 18 (BootDig x) = true) = true := by decide +kernel
  exact grab (grab z hx) hr
private def bootCmp (j s : Nat) := ((Packed.pd (bootCeil s) + bootNeg (bootLow j s)) &&& flagsV == flagsV)
private theorem bootCmpAll {j s : Nat} (hj : j < 7) (hs : s < 512) : bootCmp j s = true := by
  have z : WagonProfiles.rect bootCmp 0 7 512 = true := by decide +kernel
  exact WagonProfiles.of_rect z (Nat.zero_le _) hj hs
private theorem bootCmpSound {j s r : Nat} (hj : j < 7) (hs : s < 512) (hr : r < 18) :
    mn (Packed.cert r) j (s % width j) ≤ (digit (Packed.pd (bootCeil s)) r : ℤ) - 64 := by
  let l := bootLow j s
  let h := bootCeil s
  have hl : l < 128 := Nat.mod_lt _ (by decide : 0 < 2^7)
  have hh : h < 128 := Nat.mod_lt _ (by decide : 0 < 128)
  have dw := bootDig hl hr
  have cmp := beq_iff_eq.mp (bootCmpAll hj hs)
  have gate : (Packed.pd h + 0*0 + bootNeg l) &&& flagsV = flagsV := by simpa using cmp
  have fl : flagsV.testBit (10*r+9) = true := by
    have z : AllN 18 (fun i => flagsV.testBit (10*i+9) = true) = true := by decide +kernel
    exact grab z hr
  have sm (i : Nat) (hi : i ≤ r) : digit (Packed.pd h) i + digit 0 i * 0 + digit (bootNeg l) i < 1024 := by
    have a := (bootDig hh (show i<18 by omega)).1
    have b := (bootDig hl (show i<18 by omega)).2
    omega
  have H := WagonKilo.lanes_sound gate fl sm _ dw.2
  change (((digit (Packed.pd l) r % 256 : Nat) : ℤ) - 64) ≤ (digit (Packed.pd h) r : ℤ)-64
  rw [Nat.mod_eq_of_lt dw.1]; omega
private abbrev BootBound (s r : Nat) := (digit (Packed.pd (bootCeil s)) r : ℤ) - 64 ≤ WagonPrices.left r s
private def bootInit (b : Nat) := let u := A251Phase.need 0 b; let s := bits 0 b; let z := wall b
  (paidV 0 (A251Phase.label b u) s (z - A251Phase.d b u) || found 0 b u s z)
private theorem bootInitSound {r b : Nat} (hr : r<18) (hb : b<512) : initOK (Packed.cert r) r b = true := by
  have H : (List.range 512).all bootInit = true := by decide +kernel
  have h := List.all_eq_true.mp H b (List.mem_range.mpr hb)
  let u := A251Phase.need 0 b; let s := bits 0 b; let z := wall b
  change (paidV 0 (A251Phase.label b u) s (z-A251Phase.d b u) || found 0 b u s z) = true at h
  rcases Bool.or_eq_true_iff.mp h with p|p
  · have q := paidV_ok (by decide : 0 < 7) hr p
    apply Bool.or_eq_true_iff.mpr; left; apply decide_eq_true
    change v (A251Phase.label b u) (idx r 0) + (if r<6 then (3:ℤ) else 1)*A251Phase.d b u ≤ WagonPrices.scale r * z + mn (Packed.cert r) 0 s
    unfold WagonPrices.scale at *; split_ifs at * <;> omega
  · apply Bool.or_eq_true_iff.mpr; exact Or.inr p
private theorem bootPrice {r j s : Nat} (hr : r < 18) (hj : j < 7) (hs : s < 512) : priceOK (Packed.cert r) r j s = true := by
  have z : AllN 512 (fun s => AllN 18 (BootBound s) = true) = true := by decide +kernel
  apply decide_eq_true
  exact (bootCmpSound hj hs hr).trans (grab (grab z hs) hr)
end
private theorem commonSeed {r} (hr : r<18) (h : ∀ j<6, coverFast r j) : WagonBoundary.Seed r := by
 apply sound (C:=Packed.cert r) hr (show Packed.sz 6=0 by decide +kernel)
 · exact fun j hj s hs => bootPrice hr hj hs
 · exact fun b hb => bootInitSound hr hb
 · exact h
theorem all_records : ∀ r<18, WagonBoundary.Seed r := by
 intro r hr; apply commonSeed hr; intro j hj i hi c hc; have hg : c/128<4 := by omega
 interval_cases j
 · exact quarter_sound (j:=0) (by decide) hi hc hr (V0 _ _ (Nat.zero_le _) hi hg)
 · exact quarter_sound (j:=1) (by decide) hi hc hr (V1 _ _ (Nat.zero_le _) hi hg)
 · exact quarter_sound (j:=2) (by decide) hi hc hr (V2 _ _ (Nat.zero_le _) hi hg)
 · exact quarter_sound (j:=3) (by decide) hi hc hr (V3 _ _ (Nat.zero_le _) hi hg)
 · exact quarter_sound (j:=4) (by decide) hi hc hr (V4 _ _ (Nat.zero_le _) hi hg)
 · exact quarter_sound (j:=5) (by decide) hi hc hr (V5 _ _ (Nat.zero_le _) hi hg)
end WagonLeft
end
end
section
namespace WagonTheorem
open WagonGeom WagonBoundary WagonGF WagonRoot WagonTriangle WagonClosure
open PowerSeries
open scoped PowerSeries
theorem formula (n : ℕ) (hn : 14≤n) : gamma n=(n^2+7*n-23)/14 := formula_of_left WagonLeft.all_records n hn
theorem ordinary {n : ℕ} (hn : 14≤n) :
    (∃ S : Finset (Cell n), Ordinary S ∧ S.card=(n^2+7*n-23)/14) ∧
    ∀ S : Finset (Cell n), Ordinary S → (n^2+7*n-23)/14 ≤ S.card := graph_of_left WagonLeft.all_records hn
theorem all_values (n : ℕ) : (gamma n:ℤ)=value n := value_of_left WagonLeft.all_records n
theorem generating_function : mk (fun n => (gamma n:ℤ))=num X * invOfUnit (den X) (-1) := series_of_left WagonLeft.all_records
end WagonTheorem
end
namespace A251Registered
open OMA.S_oeis_a251419 WagonGeom WagonRoot
noncomputable section
def emb : (ℕ × ℕ) ↪ Pt where
  toFun p := (p.2, (p.1:ℤ)-p.2)
  inj' := by rintro ⟨i,j⟩ ⟨k,l⟩ h; change ((j:ℤ),(i:ℤ)-j)=((l:ℤ),(k:ℤ)-l) at h; simp only [Prod.mk.injEq] at *; omega

theorem on (n : ℕ) (p : ℕ × ℕ) : emb p ∈ board n ↔ p ∈ V n := by
  rcases p with ⟨i,j⟩
  change ((j:ℤ),(i:ℤ)-j) ∈ board n ↔ _
  simp only [mem_board,V,Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega

def inv (p : Pt) : ℕ × ℕ := ((p.1+p.2).toNat,p.1.toNat)
theorem onto {n : ℕ} {p : Pt} (hp : p ∈ board n) : emb (inv p) = p := by
  rcases p with ⟨x,y⟩; rw [mem_board] at hp
  change (((x.toNat:ℕ):ℤ), (((x+y).toNat:ℕ):ℤ) - x.toNat)=(x,y)
  simp only [Prod.mk.injEq];omega

theorem vicinity (u v : ℕ × ℕ) : near (emb u) (emb v) ↔ closedAdj v u := by
  rcases u with ⟨i,j⟩; rcases v with ⟨k,l⟩
  change near ((j:ℤ),(i:ℤ)-j) ((l:ℤ),(k:ℤ)-l) ↔ _
  simp only [near, closedAdj, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem domain {n : ℕ} (D : Finset (ℕ × ℕ)) : IsDom n D ↔ Dominates n (D.map emb) := by
  rw [dominates_iff]; constructor
  · rintro ⟨sub,cover⟩; constructor
    · intro p hp; obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp; exact (on n u).mpr (sub hu)
    · intro v hv; have e := onto hv
      obtain ⟨u,hu,adj⟩ := cover (inv v) ((on n _).mp (by rw [e]; exact hv))
      exact ⟨emb u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,e ▸ (vicinity u _).mpr adj⟩
  · rintro ⟨sub,cover⟩; constructor
    · intro u hu; exact (on n _).mp (sub (Finset.mem_map.mpr ⟨u,hu,rfl⟩))
    · intro v hv; obtain ⟨p,hp,adj⟩ := cover (emb v) ((on n v).mpr hv)
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp; exact ⟨u,hu,(vicinity u v).mp adj⟩

theorem minimum_id (n : ℕ) : a n = gamma n := by
  unfold a; apply IsLeast.csInf_eq; constructor
  · obtain ⟨S,hd,c⟩ := attained n; let D := S.image inv
    have e : D.map emb=S := by
      ext p; constructor
      · intro hp; obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp hu; rw [←ew,onto (hd.1 hw)]; exact hw
      · intro hp; exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩,onto (hd.1 hp)⟩
    exact ⟨D,(domain D).mpr (e ▸ hd),by simpa using (congrArg Finset.card e).trans c⟩
  · rintro k ⟨D,hd,rfl⟩; simpa using le_card ((domain D).mp hd)

open PowerSeries
open scoped PowerSeries
 theorem exact_root : type_of% @OMA.S_oeis_a251419.main := by
  constructor
  · intro n h; rw [minimum_id]; exact WagonTheorem.formula n h
  · let f := Int.castRingHom ℚ
    have h := congrArg (PowerSeries.map f) (series_of_values WagonTheorem.all_values)
    have ser : (PowerSeries.map f) (mk fun n => (gamma n : ℤ)) =
        mk (fun n => if n = 0 then (0:ℚ) else (a n:ℚ)) := by
      apply PowerSeries.ext; intro n; simp only [coeff_map,coeff_mk,minimum_id]
      split_ifs with hn
      · subst n; have z := WagonTheorem.all_values 0; norm_num [WagonGF.value] at z; simp [z,f]
      · simp [f]
    simp only [map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,ser,WagonGF.numerator,map_add] at h
    linear_combination (norm := ring) h
end
end A251Registered
theorem OMA.solution : type_of% @OMA.S_oeis_a251419.main := A251Registered.exact_root
