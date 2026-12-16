import OMAStatements.S_oeis_a363609

-- Credit: @rleshner

/- The finite Loomis–Whitney inequality follows by slicing on the first coordinate
   and applying Cauchy–Schwarz to the slice sizes. -/

namespace DiceProjection
open OMA.S_oeis_a363609
open Finset

private theorem fibers {A B : Type*} [DecidableEq B] (T : Finset A) (V : Finset B) (p : A → B)
    (h : ∀ v ∈ T, p v ∈ V) : ∑ x ∈ V, (T.filter (fun v => p v = x)).card = T.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem h]

theorem lw (S : Finset Cell) : S.card^2 ≤
    (S.image (fun v => (v.1,v.2.1))).card * (S.image (fun v => (v.1,v.2.2))).card *
    (S.image (fun v => v.2)).card := by
  classical
  let X := S.image Prod.fst
  let A := S.image (fun v => (v.1,v.2.1))
  let B := S.image (fun v => (v.1,v.2.2))
  let C := S.image (fun v => v.2)
  let T (x : ℤ) := S.filter (fun v => v.1 = x)
  let U (x : ℤ) := A.filter (fun v => v.1 = x)
  let V (x : ℤ) := B.filter (fun v => v.1 = x)
  have per (x : ℤ) : (T x).card ^ 2 ≤ (U x).card * ((V x).card*C.card) := by
    have hc : (T x).card ≤ C.card := by
      apply Finset.card_le_card_of_injOn (fun v : Cell => v.2)
      · intro v hv; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1
      · intro v hv w hw e
        exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) e
    have huv : (T x).card ≤ (U x).card * (V x).card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun v : Cell => ((v.1,v.2.1),(v.1,v.2.2)))
      · intro v hv
        obtain ⟨hS,hx⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS,hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS,hx⟩⟩
      · intro v hv w hw e
        exact Prod.ext (congrArg (fun q => q.1.1) e)
          (Prod.ext (congrArg (fun q => q.1.2) e) (congrArg (fun q => q.2.2) e))
    simpa [pow_two,mul_assoc] using Nat.mul_le_mul huv hc
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X
    (r := fun x => (T x).card) (f := fun x => (U x).card) (g := fun x => (V x).card*C.card)
    (by intros; positivity) (by intros; positivity) (fun x _ => per x)
  have hs : ∑ x ∈ X, (T x).card = S.card := fibers _ _ _ (fun v hv => Finset.mem_image_of_mem _ hv)
  have hu : ∑ x ∈ X, (U x).card = A.card := fibers _ _ _ (by
    intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_image_of_mem _ hw)
  have hv : ∑ x ∈ X, (V x).card = B.card := fibers _ _ _ (by
    intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_image_of_mem _ hw)
  rw [hs,hu,← Finset.sum_mul,hv,← mul_assoc] at h
  exact h

theorem box (S : Finset Cell) : S.card ≤ (S.image (fun v => v.1)).card *
    (S.image (fun v => v.2.1)).card * (S.image (fun v => v.2.2)).card := by
  rw [mul_assoc,← Finset.card_product,← Finset.card_product]
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hv⟩⟩

theorem geom (a b c k : ℕ) (h : k^3 ≤ a*b*c) : 3*k ≤ a+b+c := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  calc
    (3*k)^3 = 27*k^3 := by ring
    _ ≤ 27*(a*b*c) := by omega
    _ ≤ (a+b+c)^3 := by
      zify
      nlinarith [mul_nonneg (show 0 ≤ (a:ℤ) by positivity) (sq_nonneg ((b:ℤ)-c)),
        mul_nonneg (show 0 ≤ (b:ℤ) by positivity) (sq_nonneg ((a:ℤ)-c)),
        mul_nonneg (show 0 ≤ (c:ℤ) by positivity) (sq_nonneg ((a:ℤ)-b)),
        mul_nonneg (show 0 ≤ (a:ℤ)+b+c by positivity)
          (add_nonneg (add_nonneg (sq_nonneg ((a:ℤ)-b)) (sq_nonneg ((a:ℤ)-c))) (sq_nonneg ((b:ℤ)-c)))]

end DiceProjection

/- Maximizing a signed linear height in each fiber gives exposed faces
   at the ends of coordinate lines and exposed corners in coordinate planes. -/

namespace DiceLower
open OMA.S_oeis_a363609

private theorem extremal {A : Type*} [DecidableEq A] (S : Finset Cell)
    (pr : Cell → A) (h : Cell → ℤ) (d e : Cell)
    (pd : ∀ u, pr (u+d) = pr u) (pe : ∀ u, pr (u+e) = pr u)
    (hd : ∀ u, h u < h (u+d)) (he : ∀ u, h u < h (u+e)) :
    (S.image pr).card ≤ ∑ u ∈ S, bare S u d * bare S u e := by
  classical
  let F := S.filter fun u => u+d ∉ S ∧ u+e ∉ S
  have sub : S.image pr ⊆ F.image pr := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    let T := S.filter fun w => pr w = pr v
    have ht : T.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
    obtain ⟨w,hw,maxw⟩ := T.exists_max_image h ht
    obtain ⟨ws,wv⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨ws,?_,?_⟩,wv⟩
    · intro hws
      exact (hd w).not_ge (maxw _ (Finset.mem_filter.mpr ⟨hws,(pd w).trans wv⟩))
    · intro hws
      exact (he w).not_ge (maxw _ (Finset.mem_filter.mpr ⟨hws,(pe w).trans wv⟩))
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [show F = S.filter (fun u => u+d ∉ S ∧ u+e ∉ S) from rfl, Finset.card_filter] at hcard
  refine hcard.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
  by_cases hd' : u+d ∈ S <;> by_cases he' : u+e ∈ S <;> simp [bare,hd',he']

private theorem bare_square (S : Finset Cell) (u d : Cell) :
    bare S u d * bare S u d = bare S u d := by
  unfold bare
  split <;> decide

private def xv (v : Cell) := v.1
private def yv (v : Cell) := v.2.1
private def zv (v : Cell) := v.2.2
private def xy (v : Cell) := (v.1,v.2.1)
private def xz (v : Cell) := (v.1,v.2.2)
private def yz (v : Cell) := v.2

private def face (S : Finset Cell) (d : Cell) := ∑ v ∈ S, bare S v d
private def corner (S : Finset Cell) (d e : Cell) := ∑ v ∈ S, bare S v d * bare S v e

private theorem faceExt {A : Type*} [DecidableEq A] (S : Finset Cell) (pr : Cell → A)
    (h : Cell → ℤ) (d : Cell) (pd : ∀ u, pr (u+d) = pr u) (hd : ∀ u, h u < h (u+d)) :
    (S.image pr).card ≤ face S d := by
  simpa [face,bare_square] using extremal S pr h d d pd pd hd hd

private theorem local_lower (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) :
    a + b + c + a*b + a*c + b*c ≤ localCost a b c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem geometric (S : Finset Cell) :
    2*((S.image xy).card + (S.image xz).card + (S.image yz).card) +
    4*((S.image xv).card + (S.image yv).card + (S.image zv).card) ≤ score S := by
  have b1 : (S.image yz).card ≤ face S (dx 1) := by
    apply faceExt S yz xv (dx 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yz,xv,dx]
  have b2 : (S.image yz).card ≤ face S (dx (-1)) := by
    apply faceExt S yz (fun v => (-xv v)) (dx (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yz,xv,dx]
  have b3 : (S.image xz).card ≤ face S (dy 1) := by
    apply faceExt S xz yv (dy 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xz,yv,dy]
  have b4 : (S.image xz).card ≤ face S (dy (-1)) := by
    apply faceExt S xz (fun v => (-yv v)) (dy (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xz,yv,dy]
  have b5 : (S.image xy).card ≤ face S (dz 1) := by
    apply faceExt S xy zv (dz 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xy,zv,dz]
  have b6 : (S.image xy).card ≤ face S (dz (-1)) := by
    apply faceExt S xy (fun v => (-zv v)) (dz (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xy,zv,dz]
  have b7 : (S.image zv).card ≤ corner S (dx 1) (dy 1) := by
    apply extremal S zv (fun v => (xv v) + (yv v)) (dx 1) (dy 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [zv,xv,yv,dx,dy]
  have b8 : (S.image zv).card ≤ corner S (dx 1) (dy (-1)) := by
    apply extremal S zv (fun v => (xv v) + (-yv v)) (dx 1) (dy (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [zv,xv,yv,dx,dy]
  have b9 : (S.image zv).card ≤ corner S (dx (-1)) (dy 1) := by
    apply extremal S zv (fun v => (-xv v) + (yv v)) (dx (-1)) (dy 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [zv,xv,yv,dx,dy]
  have b10 : (S.image zv).card ≤ corner S (dx (-1)) (dy (-1)) := by
    apply extremal S zv (fun v => (-xv v) + (-yv v)) (dx (-1)) (dy (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [zv,xv,yv,dx,dy]
  have b11 : (S.image yv).card ≤ corner S (dx 1) (dz 1) := by
    apply extremal S yv (fun v => (xv v) + (zv v)) (dx 1) (dz 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yv,xv,zv,dx,dz]
  have b12 : (S.image yv).card ≤ corner S (dx 1) (dz (-1)) := by
    apply extremal S yv (fun v => (xv v) + (-zv v)) (dx 1) (dz (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yv,xv,zv,dx,dz]
  have b13 : (S.image yv).card ≤ corner S (dx (-1)) (dz 1) := by
    apply extremal S yv (fun v => (-xv v) + (zv v)) (dx (-1)) (dz 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yv,xv,zv,dx,dz]
  have b14 : (S.image yv).card ≤ corner S (dx (-1)) (dz (-1)) := by
    apply extremal S yv (fun v => (-xv v) + (-zv v)) (dx (-1)) (dz (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [yv,xv,zv,dx,dz]
  have b15 : (S.image xv).card ≤ corner S (dy 1) (dz 1) := by
    apply extremal S xv (fun v => (yv v) + (zv v)) (dy 1) (dz 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xv,yv,zv,dy,dz]
  have b16 : (S.image xv).card ≤ corner S (dy 1) (dz (-1)) := by
    apply extremal S xv (fun v => (yv v) + (-zv v)) (dy 1) (dz (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xv,yv,zv,dy,dz]
  have b17 : (S.image xv).card ≤ corner S (dy (-1)) (dz 1) := by
    apply extremal S xv (fun v => (-yv v) + (zv v)) (dy (-1)) (dz 1) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xv,yv,zv,dy,dz]
  have b18 : (S.image xv).card ≤ corner S (dy (-1)) (dz (-1)) := by
    apply extremal S xv (fun v => (-yv v) + (-zv v)) (dy (-1)) (dz (-1)) <;> intro u <;> rcases u with ⟨x,y,z⟩ <;> simp [xv,yv,zv,dy,dz]
  have total :
      face S (dx 1) + face S (dx (-1)) + face S (dy 1) + face S (dy (-1)) + face S (dz 1) + face S (dz (-1)) +
      corner S (dx 1) (dy 1) +
      corner S (dx 1) (dy (-1)) +
      corner S (dx (-1)) (dy 1) +
      corner S (dx (-1)) (dy (-1)) +
      corner S (dx 1) (dz 1) +
      corner S (dx 1) (dz (-1)) +
      corner S (dx (-1)) (dz 1) +
      corner S (dx (-1)) (dz (-1)) +
      corner S (dy 1) (dz 1) +
      corner S (dy 1) (dz (-1)) +
      corner S (dy (-1)) (dz 1) +
      corner S (dy (-1)) (dz (-1)) ≤ score S := by
    unfold face corner score
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have bx : bare S v (dx 1) + bare S v (dx (-1)) ≤ 2 := by unfold bare; split <;> split <;> decide
    have byax : bare S v (dy 1) + bare S v (dy (-1)) ≤ 2 := by unfold bare; split <;> split <;> decide
    have bz : bare S v (dz 1) + bare S v (dz (-1)) ≤ 2 := by unfold bare; split <;> split <;> decide
    have h := local_lower _ _ _ bx byax bz
    refine le_trans ?_ h
    exact le_of_eq (by ring)
  omega

end DiceLower

/- On the cube each axis exposes at most one face per die. The six sheets
   of faces and the twelve edges then account for the exact pip sum. -/

namespace DiceCube
open OMA.S_oeis_a363609
open Finset

private noncomputable def side (k : ℕ) : Finset ℤ := Ico 0 k
private noncomputable def cube (k : ℕ) := side k ×ˢ (side k ×ˢ side k)
private def endpt (k : ℕ) (v : ℤ) : ℕ := (if v = 0 then 1 else 0) + (if v+1 = (k:ℤ) then 1 else 0)

private theorem card_side (k : ℕ) : (side k).card = k := by simp [side]
private theorem card_cube (k : ℕ) : (cube k).card = k^3 := by simp [cube,card_side]; ring

private theorem endpt_le (k : ℕ) (hk : 1 < k) (i : ℤ) : endpt k i ≤ 1 := by
  unfold endpt
  split <;> split <;> omega

private theorem endpt_sum (k : ℕ) (hk : 1 < k) : ∑ i ∈ side k, endpt k i = 2 := by
  have h0 : (0:ℤ) ∈ side k := by simp [side]; omega
  have hlast : (k:ℤ)-1 ∈ side k := by simp [side]; omega
  simp_rw [endpt, show ∀ i : ℤ, i+1 = (k:ℤ) ↔ i = k-1 by omega]
  simp [sum_add_distrib,h0,hlast]

private theorem cost_short (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    localCost a b c = a+b+c+a*b+a*c+b*c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem mask_cost (k : ℕ) (hk : 1 < k) (x y z : ℤ)
    (hx : x ∈ side k) (hy : y ∈ side k) (hz : z ∈ side k) :
    localCost (bare (cube k) (x,y,z) (dx 1) + bare (cube k) (x,y,z) (dx (-1)))
      (bare (cube k) (x,y,z) (dy 1) + bare (cube k) (x,y,z) (dy (-1)))
      (bare (cube k) (x,y,z) (dz 1) + bare (cube k) (x,y,z) (dz (-1))) =
    endpt k x + endpt k y + endpt k z + endpt k x*endpt k y +
      endpt k x*endpt k z + endpt k y*endpt k z := by
  have masks (i : ℤ) (hi : i ∈ side k) :
      (if i+1 ∈ side k then 0 else 1) + (if i+(-1) ∈ side k then 0 else 1) = endpt k i := by
    simp only [side, mem_Ico] at hi ⊢
    unfold endpt
    split <;> split <;> split <;> split <;> omega
  simpa [bare,cube,dx,dy,dz,hx,hy,hz,masks x hx,masks y hy,masks z hz] using
    (show localCost (endpt k x) (endpt k y) (endpt k z) = _ from
      cost_short _ _ _ (endpt_le k hk x) (endpt_le k hk y) (endpt_le k hk z))

theorem score_cube (k : ℕ) (hk : 1 < k) : score (cube k) = 6*(k+2)*k := by
  unfold score
  trans ∑ x ∈ side k, ∑ y ∈ side k, ∑ z ∈ side k,
    (endpt k x + endpt k y + endpt k z + endpt k x*endpt k y +
      endpt k x*endpt k z + endpt k y*endpt k z)
  · simp only [cube,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    exact mask_cost k hk x y z hx hy hz
  · simp [sum_add_distrib,← mul_sum,← sum_mul, endpt_sum k hk,card_side]
    ring

private def step (S : Finset Cell) (a b : Cell) := a ∈ S ∧ b ∈ S ∧ axisNeighbor a b

private theorem step_symm {S : Finset Cell} {a b : Cell} (h : step S a b) : step S b a := by
  obtain ⟨ha,hb,i,hi,hn⟩ := h
  refine ⟨hb,ha,-i,by omega,?_⟩
  obtain rfl | rfl | rfl := hn
  · exact Or.inl (by rcases a with ⟨x,y,z⟩; simp [dx])
  · exact Or.inr (Or.inl (by rcases a with ⟨x,y,z⟩; simp [dy]))
  · exact Or.inr (Or.inr (by rcases a with ⟨x,y,z⟩; simp [dz]))

private theorem reversePath {S : Finset Cell} {a b : Cell}
    (h : Relation.ReflTransGen (step S) a b) : Relation.ReflTransGen (step S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (step_symm h)

private theorem walk {S : Finset Cell} (f : ℕ → Cell) (m : ℕ)
    (h : ∀ j < m, step S (f j) (f (j+1))) : Relation.ReflTransGen (step S) (f 0) (f m) := by
  induction m with
  | zero => exact .refl
  | succ m ih => exact (ih (fun j hj => h j (by omega))).tail (h m (by omega))

private theorem from_zero (k : ℕ) (hk : 1 < k) (v : Cell) (hv : v ∈ cube k) :
    Relation.ReflTransGen (step (cube k)) (0,0,0) v := by
  rcases v with ⟨x,y,z⟩
  simp [cube,side] at hv
  lift x to ℕ using (by omega)
  lift y to ℕ using (by omega)
  lift z to ℕ using (by omega)
  have hx := walk (S:=cube k) (fun j : ℕ => ((j:ℤ),0,0)) x (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inl ?_⟩ <;> simp [cube,side,dx] <;> omega)
  have hy := walk (S:=cube k) (fun j : ℕ => ((x:ℤ),(j:ℤ),0)) y (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inr (Or.inl ?_)⟩ <;> simp [cube,side,dy] <;> omega)
  have hz := walk (S:=cube k) (fun j : ℕ => ((x:ℤ),(y:ℤ),(j:ℤ))) z (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inr (Or.inr ?_)⟩ <;> simp [cube,side,dz] <;> omega)
  exact (hx.trans hy).trans hz

theorem attain (k : ℕ) (hk : 1 < k) :
    ∃ S : Finset Cell, S.card = k^3 ∧ connected S ∧ score S = 6*(k+2)*k := by
  refine ⟨cube k,card_cube k,?_,score_cube k hk⟩
  intro a ha b hb
  exact (reversePath (from_zero k hk a ha)).trans (from_zero k hk b hb)

end DiceCube

theorem OMA.solution : type_of% @OMA.S_oeis_a363609.main := by
  intro k hk
  refine ⟨DiceCube.attain k hk,?_⟩
  rintro _ ⟨S,hs,_,rfl⟩
  have h₁ := DiceProjection.box S
  have h₂ := DiceProjection.lw S
  rw [hs] at h₁ h₂
  have hc : (k^2)^3 = (k^3)^2 := by ring
  rw [← hc] at h₂
  have f := DiceProjection.geom _ _ _ _ h₂
  have e := DiceProjection.geom _ _ _ _ h₁
  have lower := DiceLower.geometric S
  change 2*((S.image (fun v => (v.1,v.2.1))).card + (S.image (fun v => (v.1,v.2.2))).card +
    (S.image (fun v => v.2)).card) + 4*((S.image (fun v => v.1)).card +
    (S.image (fun v => v.2.1)).card + (S.image (fun v => v.2.2)).card) ≤ _ at lower
  change 6*(k+2)*k ≤ OMA.S_oeis_a363609.score S
  nlinarith
