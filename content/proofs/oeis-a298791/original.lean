import OMAStatements.S_oeis_a298791
import Mathlib

/-!
Proof of the conjectures of OEIS A298791 (partial sums of A298789, the coordination sequence of
the bey tiling at a tetravalent node).

The definitions of the A298789 statement and its merged proof in this repository, by
@Aryan-Poonacha, are reproduced below (namespaces `B789`, `BeyMetric`, `BeyColumns`, `BeyBands`,
`BeyCount`): there the tiling is the graph on lines `(r, u)` with horizontal steps in `u` and
vertical steps between lines, the ball of radius n is built by breadth-first steps, and an explicit
depth function gives its exact size. The bey graph of the A298791 statement is the same graph with
the two coordinates swapped. The bridge at the end shows that its graph distance from the origin is
that depth, so each shell of the A298791 statement is a sphere of the A298789 proof, and the
partial-sum identities follow from the generating function and recurrence of A298789.
-/

namespace B789

abbrev Vertex := ℤ × ℤ

def vertical (r u : ℤ) : Prop := r % 2 = 1 ∨ u % 2 = (r/2) % 2

instance (r u : ℤ) : Decidable (vertical r u) := by unfold vertical; infer_instance

def neighbors (v : Vertex) : Finset Vertex :=
  let (r,u) := v
  {(r,u-1),(r,u+1)} ∪
    (if vertical r u then {(r+1,u)} else ∅) ∪
    (if vertical (r-1) u then {(r-1,u)} else ∅)

def ball : ℕ → Finset Vertex
  | 0 => {(0,0)}
  | n+1 => ball n ∪ (ball n).biUnion neighbors

def a : ℕ → ℤ
  | 0 => 1
  | n+1 => ((ball (n+1)).card : ℤ) - (ball n).card

/-- Colin Barker's two conjectures of January 29, 2018. -/
def conjecture : Prop :=
  let A := PowerSeries.mk a
  let X : PowerSeries ℤ := PowerSeries.X
  A*((1-X)^2*(1+X+X^2)^2) = (1+X)^4*(1+X^2) ∧
    ∀ n : ℕ, 6 < n → a n = 2*a (n-3)-a (n-6)

end B789


-- Colin Barker conjectured both identities in January 2018.
-- The proof computes the geodesic distance in Sigrist’s horizontal-line model
-- of the bey net, counts line intersections with each sphere, then sums.

namespace BeyMetric
open B789

/-- Minimum required number of horizontal steps to reach a given line. -/
def gap (r : ℤ) : ℤ := if 0 < r then (r+1)/2-1 else (-r)/2

def depth (v : Vertex) : ℤ :=
  max v.1 (-v.1) + max (max v.2 (-v.2)) (gap v.1 + (v.2 - gap v.1)%2)

theorem depth_zero (v : Vertex) : depth v ≤ 0 ↔ v = (0,0) := by
  obtain ⟨r,u⟩ := v
  simp [depth,gap,Prod.ext_iff]; split_ifs <;> omega

theorem adjacent (r u : ℤ) (w : Vertex) : w ∈ neighbors (r,u) ↔
    w = (r,u-1) ∨ w = (r,u+1) ∨ (vertical r u ∧ w=(r+1,u)) ∨
    (vertical (r-1) u ∧ w=(r-1,u)) := by
  by_cases h : vertical r u <;> by_cases k : vertical (r-1) u <;>
    simp [neighbors,h,k]

set_option maxHeartbeats 5000000 in
theorem next (v : Vertex) :
    (∀ w ∈ neighbors v, depth w ≤ depth v + 1) ∧
    (v ≠ (0,0) → ∃ w ∈ neighbors v, depth w < depth v) := by
  obtain ⟨r,u⟩ := v
  constructor
  · intro w hw
    rcases (adjacent r u w).mp hw with rfl | rfl | ⟨hv,rfl⟩ | ⟨hv,rfl⟩
    all_goals simp only [depth, gap, vertical] at *
    all_goals split_ifs <;> omega
  · intro ne
    have nz : r ≠ 0 ∨ u ≠ 0 := by
      by_contra! he
      exact ne (Prod.ext he.1 he.2)
    have h : depth (r,u-1) < depth (r,u) ∨ depth (r,u+1) < depth (r,u) ∨
        (vertical r u ∧ depth (r+1,u) < depth (r,u)) ∨
        (vertical (r-1) u ∧ depth (r-1,u) < depth (r,u)) := by
      simp only [depth,gap,vertical] at *
      split_ifs <;> omega
    rcases h with h | h | ⟨hv,h⟩ | ⟨hv,h⟩
    · exact ⟨_,(adjacent r u _).mpr (Or.inl rfl),h⟩
    · exact ⟨_,(adjacent r u _).mpr (Or.inr (Or.inl rfl)),h⟩
    · exact ⟨_,(adjacent r u _).mpr (Or.inr (Or.inr (Or.inl ⟨hv,rfl⟩))),h⟩
    · exact ⟨_,(adjacent r u _).mpr (Or.inr (Or.inr (Or.inr ⟨hv,rfl⟩))),h⟩

theorem edge (v w : Vertex) : w ∈ neighbors v ↔ v ∈ neighbors w := by
  suffices forward : ∀ v w : Vertex, w ∈ neighbors v → v ∈ neighbors w from
    ⟨forward v w,forward w v⟩
  rintro ⟨r,u⟩ w h
  rcases (adjacent r u w).mp h with rfl | rfl | ⟨hv,rfl⟩ | ⟨hv,rfl⟩
  all_goals rw [adjacent]
  all_goals simp [*]

theorem ball_depth (n : ℕ) (v : Vertex) : v ∈ ball n ↔ depth v ≤ n := by
  induction n generalizing v with
  | zero => simpa [ball,eq_comm] using (depth_zero v).symm
  | succ n ih =>
    rw [ball,Finset.mem_union,Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨w,hw,e⟩)
      · have := (ih v).mp h; omega
      · have := (ih w).mp hw
        have := (next w).1 v e
        omega
    · intro h
      by_cases old : depth v ≤ n
      · exact Or.inl ((ih v).mpr old)
      · have nz : v ≠ (0,0) := by
          intro he
          have := (depth_zero v).mpr he
          omega
        obtain ⟨w,e,hw⟩ := (next v).2 nz
        exact Or.inr ⟨w,(ih w).mpr (by omega),(edge v w).mp e⟩

end BeyMetric

namespace BeyColumns

noncomputable def cols (g h : ℤ) : Finset ℤ :=
  if h < g then ∅ else if h ≤ g+1 then
    (Finset.Icc 0 h).image (fun i => 2*i-h) else {-h,h}

theorem mem_cols {g h u : ℤ} (hg : 0 ≤ g) :
    u ∈ cols g h ↔ max (max u (-u)) (g+(u-g)%2) = h := by
  unfold cols
  split_ifs with h₁ h₂
  · simp; omega
  · simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨w,⟨lo,hi⟩,rfl⟩
      omega
    · intro hh
      refine ⟨(u+h)/2, ⟨?_,?_⟩,?_⟩ <;> omega
  · simp; omega

theorem card_cols {g h : ℤ} (hg : 0 ≤ g) :
    ((cols g h).card : ℤ) = if h<g then 0 else if h≤g+1 then h+1 else 2 := by
  unfold cols
  split_ifs with h₁ h₂
  · simp
  · rw [Finset.card_image_of_injective _ (by intro a b eq; change 2*a-h=2*b-h at eq; omega), Int.card_Icc]
    omega
  · have : -h ≠ h := by omega
    simp [this]

end BeyColumns

namespace BeyBands

def part (b c n k : ℕ) : ℤ :=
  if 3*k+b=n then (k:ℤ)+c+1 else if 3*k+b+1=n then (k:ℤ)+c+2
  else if 3*k+b+1<n then 2 else 0

def total (b c n : ℕ) : ℤ := ∑ k ∈ Finset.range (n+1), part b c n k

theorem total_value (b c n : ℕ) (hb : b+1 ≤ n) :
    total b c n = 2*((((n-b+1)/3 : ℕ)):ℤ) +
      (if (n-b)%3=0 then ((((n-b)/3 : ℕ)):ℤ)+c+1 else 0) +
      (if (n-b-1)%3=0 then ((((n-b-1)/3 : ℕ)):ℤ)+c+2 else 0) := by
  let cut :=  (n-b+1)/3
  let p := (n-b)/3
  let q := (n-b-1)/3
  have term (k : ℕ) : part b c n k =
      (if k<cut then (2:ℤ) else 0) +
      (if (n-b)%3=0 ∧ k=p then (p:ℤ)+c+1 else 0) +
      (if (n-b-1)%3=0 ∧ k=q then (q:ℤ)+c+2 else 0) := by
    dsimp [part,cut,p,q]; split_ifs <;> omega
  have cutoff : (Finset.range (n+1)).filter (fun k => k<cut) = Finset.range cut := by
    ext k; simp [cut]; omega
  simp only [total,term,Finset.sum_add_distrib]
  rw [← Finset.sum_filter,cutoff]
  have hp : p<n+1 := by dsimp [p]; omega
  have hq : q<n+1 := by dsimp [q]; omega
  by_cases h : (n-b)%3=0 <;> by_cases j : (n-b-1)%3=0 <;>
    simp [h,j,Finset.mem_range,hp,hq,cut,p,q] <;> ring

set_option maxHeartbeats 1500000 in
theorem closed (n : ℕ) (hn : 4 ≤ n) :
    2 + 2 * total 1 0 n + total 3 1 n + total 2 0 n =
    if n%3=0 then 10*((n/3:ℕ):ℤ) else
    11*((n/3:ℕ):ℤ) + (if n%3=1 then 4 else 7) := by
  rw [total_value _ _ _ (by omega),total_value _ _ _ (by omega),total_value _ _ _ (by omega)]
  have cases' : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases cases' with h|h|h <;> simp (disch := omega) only [if_pos,if_neg] <;> omega

end BeyBands

namespace BeyCount
open B789 BeyMetric BeyColumns BeyBands

def sphere (n : ℕ) := (ball n).filter (fun v => depth v=n)

@[simp] theorem mem_sphere (n : ℕ) (v : Vertex) : v ∈ sphere n ↔ depth v = n := by
  simp [sphere,ball_depth]; omega

def key (r : ℤ) : ℕ × Fin 4 :=
  if 0 ≤ r then ((r/2).toNat, if r%2=1 then 0 else 2)
  else (((-r-1)/2).toNat, if r%2=0 then 1 else 3)

def ordinate (k : ℕ) : Fin 4 → ℤ
  | 0 => 2*(k:ℤ)+1
  | 1 => -2*(k:ℤ)-2
  | 2 => 2*(k:ℤ)
  | 3 => -2*(k:ℤ)-1

theorem key_ordinate (k : ℕ) (t : Fin 4) : key (ordinate k t) = (k,t) := by
  fin_cases t <;> simp [key,ordinate] <;> split_ifs <;> simp <;> omega

theorem ordinate_key (r : ℤ) : ordinate (key r).1 (key r).2 = r := by
  by_cases h : 0 ≤ r <;> by_cases hr : r%2=1 <;> by_cases h0 : r%2=0 <;>
    simp [key,ordinate,h,hr,h0] <;> omega

theorem row_bound (n : ℕ) (v : Vertex) (h : v∈sphere n) : (key v.1).1<n+1 := by
  obtain ⟨r,u⟩ := v
  rw [mem_sphere] at h
  simp only [depth,gap] at h
  simp [key]
  split_ifs at * <;> omega

def fiber (n k : ℕ) (t : Fin 4) := (sphere n).filter (fun v => key v.1=(k,t))

theorem fiber_eq (n k : ℕ) (t : Fin 4) :
    fiber n k t = let r := ordinate k t
      (cols (gap r) (n - max r (-r))).image (fun u => (r,u)) := by
  dsimp only
  let r := ordinate k t
  have hg : 0 ≤ gap r := by simp [gap]; split_ifs <;> omega
  ext v
  obtain ⟨s,z⟩ := v
  simp only [fiber,Finset.mem_filter,mem_sphere,Finset.mem_image]
  constructor
  · rintro ⟨hd,hk⟩
    have hs : s=r := by
      have he := ordinate_key s
      change key s = (k,t) at hk
      rw [hk] at he
      exact he.symm
    subst s
    refine ⟨z,(mem_cols hg).mpr ?_,rfl⟩
    unfold depth at hd; dsimp only at hd; omega
  · rintro ⟨i,hi,he⟩
    cases he
    refine ⟨?_,key_ordinate k t⟩
    have d := (mem_cols hg).mp hi
    change max r (-r) + max (max z (-z)) (gap r+(z-gap r)%2)=_
    omega

theorem fiber_card (n k : ℕ) (t : Fin 4) :
    ((fiber n k t).card : ℤ) =
      let r := ordinate k t
      let h := (n:ℤ) - max r (-r)
      if h < gap r then 0 else if h ≤ gap r+1 then h+1 else 2 := by
  rw [fiber_eq]
  dsimp only
  rw [Finset.card_image_of_injective _ (by intro i j eq; exact (Prod.mk.inj eq).2)]
  apply card_cols
  simp [gap]; split_ifs <;> omega

end BeyCount

namespace BeyCount
open B789 BeyMetric BeyColumns BeyBands

set_option maxHeartbeats 2000000 in
theorem group_count (n k : ℕ) (hn : 4 ≤ n) :
    ∑ t : Fin 4, ((fiber n k t).card : ℤ) =
    2*part 1 0 n k + part 3 1 n k + (if k=0 then 2 else part 2 0 n (k-1)) := by
  cases k with
  | zero =>
    simp [Fin.sum_univ_succ,fiber_card,ordinate,gap,part]
    split_ifs <;> omega
  | succ k =>
    have cases' : n<3*k+2 ∨ n=3*k+2 ∨ n=3*k+3 ∨ n=3*k+4 ∨ n=3*k+5 ∨ n=3*k+6 ∨ n=3*k+7 ∨
        3*k+7<n := by omega
    simp [Fin.sum_univ_succ,fiber_card,ordinate,gap,part]
    rcases cases' with h|h|h|h|h|h|h|h <;> simp (disch := omega) <;> omega

theorem sphere_closed (n : ℕ) (hn : 4 ≤ n) :
    ((sphere n).card : ℤ) = if n%3=0 then 10*((n/3:ℕ):ℤ) else
    11*((n/3:ℕ):ℤ) + (if n%3=1 then 4 else 7) := by
  rw [← BeyBands.closed n hn]
  have maps : ((sphere n):Set Vertex).MapsTo (fun v => key v.1)
      ((Finset.range (n+1) ×ˢ (Finset.univ : Finset (Fin 4))) : Finset _) := by
    intro f hf
    simpa using row_bound n f hf
  have sum := Finset.card_eq_sum_card_fiberwise maps
  rw [Finset.sum_product] at sum
  rw [sum]
  push_cast
  change ∑ k ∈ Finset.range (n+1), ∑ t : Fin 4, ((fiber n k t).card : ℤ) = _
  simp only [group_count n _ hn, Finset.sum_add_distrib]
  have shift : ∑ k ∈ Finset.range (n+1), (if k=0 then (2:ℤ) else part 2 0 n (k-1)) =
      total 2 0 n + 2 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true]
    unfold total
    rw [Finset.sum_range_succ]
    simp [part]; split_ifs <;> omega
  rw [shift,← Finset.mul_sum]
  unfold total
  ring

theorem source (n : ℕ) : a n = (sphere n).card := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have sub : ball n ⊆ ball (n+1) := by
      intro f hf
      rw [ball_depth] at *
      omega
    have eq : sphere (n+1) = ball (n+1) \ ball n := by
      ext f
      simp only [mem_sphere,Finset.mem_sdiff,ball_depth]
      omega
    have := Finset.card_sdiff_add_card_eq_card sub
    rw [eq]
    simp only [a]
    omega

theorem recurrence (n : ℕ) (hn : 6 < n) : a n = 2*a (n-3)-a (n-6) := by
  by_cases h : n<10
  · interval_cases n <;> decide +kernel
  · rw [source,source,source,sphere_closed n (by omega),sphere_closed (n-3) (by omega),
      sphere_closed (n-6) (by omega)]
    split_ifs <;> omega

end BeyCount

section
open B789 BeyCount PowerSeries

theorem B789.solved : B789.conjecture := by
  refine ⟨?_,recurrence⟩
  let A : PowerSeries ℤ := mk a
  let X : PowerSeries ℤ := PowerSeries.X
  change A*((1-X)^2*(1+X+X^2)^2) = (1+X)^4*(1+X^2)
  have den : A*((1-X)^2*(1+X+X^2)^2) = A-C (2:ℤ)*(A*X^3)+A*X^6 := by
    simp only [map_ofNat]; ring
  have num : (1+X)^4*(1+X^2) =
      1+C (4:ℤ)*X+C (7:ℤ)*X^2+C (8:ℤ)*X^3+C (7:ℤ)*X^4+C (4:ℤ)*X^5+X^6 := by
    simp only [map_ofNat]; ring
  rw [den,num]
  ext n
  simp only [map_sub,map_add,coeff_C_mul]
  simp only [X,A,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow]
  by_cases h : n≤6
  · interval_cases n <;> norm_num <;> decide +kernel
  · have hn := recurrence n (by omega)
    simp (disch := omega) only [if_pos,if_neg, mul_zero, add_zero]
    linarith

end

namespace OMA.P_oeis_a298791

open OMA.S_oeis_a298791

theorem hup (x y : ℤ) : hasUpEdge x y ↔ B789.vertical y x := by
  unfold hasUpEdge B789.vertical
  constructor
  · rintro (h | ⟨k, rfl, hk⟩)
    · exact Or.inl (Int.odd_iff.mp h)
    · right
      have := Int.even_iff.mp hk
      omega
  · rintro h
    by_cases hy : y % 2 = 1
    · exact Or.inl (Int.odd_iff.mpr hy)
    · right
      refine ⟨y / 2, by omega, Int.even_iff.mpr ?_⟩
      rcases h with h | h
      · omega
      · omega

theorem adj_iff (v w : ℤ × ℤ) :
    beyGraph.Adj v w ↔ (w.2, w.1) ∈ B789.neighbors (v.2, v.1) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  rw [BeyMetric.adjacent]
  change beyAdj (x, y) (x', y') ↔ _
  unfold beyAdj
  simp only [Prod.mk.injEq, hup]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩)
    · right; left; exact ⟨h1.symm, h2⟩
    · left; exact ⟨h1.symm, by omega⟩
    · right; right; left; exact ⟨h3, h2, h1.symm⟩
    · right; right; right
      subst h1
      refine ⟨by rw [show y - 1 = y' by omega]; exact h3, by omega, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩)
    · left; exact ⟨h1.symm, Or.inr (by omega)⟩
    · left; exact ⟨h1.symm, Or.inl h2⟩
    · right; exact ⟨h2.symm, Or.inl ⟨h1, h3⟩⟩
    · right
      refine ⟨h2.symm, Or.inr ⟨by omega, ?_⟩⟩
      rw [show y' = y - 1 by omega, h2]; exact h3

theorem edist_le_iff (n : ℕ) (v : ℤ × ℤ) :
    beyGraph.edist (0, 0) v ≤ n ↔ (v.2, v.1) ∈ B789.ball n := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, B789.ball,
      Finset.mem_singleton]
    obtain ⟨x, y⟩ := v
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [B789.ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro h
      by_cases hn : beyGraph.edist (0, 0) v ≤ n
      · exact Or.inl ((ih v).mp hn)
      · right
        have he : beyGraph.edist (0, 0) v = ((n + 1 : ℕ) : ℕ∞) := by
          refine le_antisymm h ?_
          rw [not_le] at hn
          exact Order.add_one_le_of_lt hn |>.trans_eq' (by push_cast; rfl)
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe he
        cases hq : p.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hq
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          omega
        | cons hadj q =>
          rename_i w
          have hlen : q.length = n := by
            have := congrArg SimpleGraph.Walk.length hq
            simp [hp] at this; omega
          have hw : beyGraph.edist (0, 0) w ≤ n := by
            have := SimpleGraph.edist_le q.reverse
            simpa [hlen] using this
          refine ⟨(w.2, w.1), (ih w).mp hw, ?_⟩
          exact (adj_iff w v).mp hadj.symm
    · rintro (h | ⟨w', hw', hv⟩)
      · exact ((ih v).mpr h).trans (by exact_mod_cast Nat.le_succ n)
      · have hw := (ih (w'.2, w'.1)).mpr (by simpa using hw')
        have hadj : beyGraph.Adj (w'.2, w'.1) v := (adj_iff _ v).mpr (by simpa using hv)
        calc beyGraph.edist (0, 0) v ≤ beyGraph.edist (0, 0) (w'.2, w'.1) +
              beyGraph.edist (w'.2, w'.1) v := SimpleGraph.edist_triangle
          _ ≤ n + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
            exact add_le_add hw le_rfl
          _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl

theorem depth_nonneg (v : ℤ × ℤ) : 0 ≤ BeyMetric.depth v := by
  obtain ⟨r, u⟩ := v
  simp only [BeyMetric.depth, BeyMetric.gap]
  split_ifs <;> omega

theorem edist_eq_iff (k : ℕ) (v : ℤ × ℤ) :
    beyGraph.edist (0, 0) v = (k : ℕ∞) ↔ BeyMetric.depth (v.2, v.1) = k := by
  have key : ∀ m : ℕ, beyGraph.edist (0, 0) v ≤ m ↔ BeyMetric.depth (v.2, v.1) ≤ m :=
    fun m => (edist_le_iff m v).trans (BeyMetric.ball_depth m _)
  have h0 := depth_nonneg (v.2, v.1)
  constructor
  · intro h
    have h1 := (key k).mp h.le
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m : ℕ, BeyMetric.depth (v.2, v.1) = m := ⟨(BeyMetric.depth (v.2, v.1)).toNat, by omega⟩
    have hmk : m < k := by omega
    have := (key m).mpr (by omega)
    rw [h] at this
    exact absurd (by exact_mod_cast this : k ≤ m) (by omega)
  · intro h
    refine le_antisymm ((key k).mpr (by omega)) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, beyGraph.edist (0, 0) v = m := by
      rcases ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt) with ⟨m, hm⟩
      exact ⟨m, hm.symm⟩
    rw [hm] at hlt
    have hmk : m < k := by exact_mod_cast hlt
    have := (key m).mp hm.le
    omega

theorem shell_eq (k : ℕ) : (shell k : ℤ) = B789.a k := by
  rw [BeyCount.source]
  unfold shell
  have hs : {v : ℤ × ℤ | beyGraph.edist (0, 0) v = (k : ℕ∞)} =
      (fun p : ℤ × ℤ => (p.2, p.1)) '' ↑(BeyCount.sphere k) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, BeyCount.mem_sphere,
      edist_eq_iff]
    constructor
    · intro h; exact ⟨(v.2, v.1), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
  rw [hs, Set.ncard_image_of_injective _ (fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1), Set.ncard_coe_finset]

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), B789.a k := by
  unfold a
  exact Finset.sum_congr rfl (fun k _ => shell_eq k)

end OMA.P_oeis_a298791

open OMA.P_oeis_a298791 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a298791.main := by
  obtain ⟨hg, hr⟩ := B789.solved
  have hS : ∀ n, OMA.S_oeis_a298791.a (n + 1) = OMA.S_oeis_a298791.a n + B789.a (n + 1) := by
    intro n; rw [a_eq, a_eq, Finset.sum_range_succ]
  refine ⟨fun n => ?_, ?_⟩
  · have r7 := hr (n + 7) (by omega)
    simp only [show n + 7 - 3 = n + 4 by omega, show n + 7 - 6 = n + 1 by omega] at r7
    have e1 := hS (n + 6)
    have e2 := hS (n + 3)
    have e3 := hS n
    simp only [show n + 6 + 1 = n + 7 by omega, show n + 3 + 1 = n + 4 by omega] at e1 e2
    linarith
  · have h1 : (1 - X) * PowerSeries.mk OMA.S_oeis_a298791.a = PowerSeries.mk B789.a := by
      ext n
      cases n with
      | zero => simp [a_eq]
      | succ m =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, hS m]
        ring
    calc ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ) * PowerSeries.mk OMA.S_oeis_a298791.a
        = PowerSeries.mk B789.a * ((1 - X) ^ 2 * (1 + X + X ^ 2) ^ 2) := by rw [← h1]; ring
      _ = _ := hg
